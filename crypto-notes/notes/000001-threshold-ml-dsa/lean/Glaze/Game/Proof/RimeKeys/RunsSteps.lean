import Glaze.Game.Proof.RimeKeys.RunsWorld
/-! # Honest key generation: the rounds -/
noncomputable section
namespace Glaze.Game.RimeKeys.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Generated.Runs
variable {Γ : Setting} {test : Pair → Prop} {tests : ℕ → Pair → Prop} {hides : Prop} {u α : Type} {k : ℕ → Prop} {i : Party Γ.ρ} {run : ℕ}

/-! ## The calls that a step makes -/
def FineOp (k : ℕ → Prop) : Op₇ Γ → Prop
  | .ora z => Salted z → k 1 ∨ k 3 | .sign (.inr _) => k 3 | .load _ => k 9 | .session .. => False | _ => True
theorem only_operate (x : Op₇ Γ) (s) (h : FineOp k x) : Only (Fine k) (operate₇ test hides i run x s) := by
  cases x with
  | ora z => exact only_map (only_call h)
  | sign x => cases x <;> exact only_map (only_call h)
  | check l x => exact only_map (only_call trivial)
  | toss => exact only_bind only_sample fun _ => only_map (only_call False.elim)
  | hide t s A => exact only_bind only_sample fun _ => only_elim only_pure fun _ => only_bind only_sample fun _ => only_map (only_call False.elim)
  | load x => exact only_elim only_pure fun _ => only_bind (only_each fun _ => only_call h) fun _ => only_pure
  | session => exact h.elim
  | _ => exact only_pure
theorem only_expand (t : Trail Γ.ρ) (h : k 1 ∨ k 3) : Only (FineOp k) (expand t) :=
  only_bind (only_call fun _ => h) fun _ => only_bind (only_call fun _ => h) fun _ => only_pure
theorem only_advance (r : Run Γ.ρ) (es) : Only (FineOp (· = r.trail.length)) (advance hides i r es) := by
  unfold advance; dsimp only
  refine only_ite only_pure ?_
  split <;> rename_i e <;> try simp only [List.length_append, List.length_singleton] at e
  · exact only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => only_pure
  · exact only_bind (only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => only_call False.elim) fun _ =>
      only_ite (only_bind (only_expand _ (.inl (by omega))) fun _ => only_bind (only_call trivial) fun _ => only_elim only_pure fun _ => only_pure) only_pure
  · exact only_bind (only_call trivial) fun _ => only_pure
  · exact only_bind (only_each fun _ => only_call False.elim) fun _ => only_ite (only_bind (only_expand _ (.inr (by omega))) fun _ =>
      only_bind (only_call trivial) fun _ => only_ite (only_bind (only_call (show 3 = _ by omega)) fun _ => only_pure) only_pure) only_pure
  · exact only_pure
theorem only_step {x} {s : (scheme₇ Γ tests hides).State} (h : Only (FineOp k) (control₇ hides i x (s.1 run).1)) :
    Only (Fine k) ((scheme₇ Γ tests hides).step i run x () s) := only_map (only_serve h (fun x s => only_operate x s) _)

/-! ## The frame of a step -/
variable {H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)} {bad : Party Γ.ρ → Prop} {w : Env₇ Γ u}
/-- What code of party `i` gives, from the secrets `s`. -/
abbrev Does (H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)) (test : Pair → Prop) (hides : Prop) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (run : ℕ)
    (c : Code₇ Γ α) (s : Secrets × Stored Γ) (w : Env₇ Γ u) (P : α × Secrets × Stored Γ → Env₇ Γ u → Prop) : Prop :=
  Sat (low H bad i) (c.serve (operate₇ test hides i run) s) w P
variable {s : Secrets × Stored Γ}
theorem does_bind {β} {c : Code₇ Γ α} {f : α → Code₇ Γ β} {P}
    (a : Does H test hides bad i run c s w fun r w' => Does H test hides bad i run (f r.1) r.2 w' P) : Does H test hides bad i run (c >>= f) s w P := by
  rw [Does, serve_seq]; exact sat_bind.2 a
theorem does_op {x : Op₇ Γ} {P} (a : Sat (low H bad i) (operate₇ test hides i run x s) w P) : Does H test hides bad i run (op₇ x) s w P := by
  rwa [Does, op₇, serve_call]
theorem does_checks {x : Party Γ.ρ → Item Γ.ρ} {P} (a : P (fun l => x l ∈ w.1.signed l, s) w) :
    Does H test hides bad i run (each _ fun l => op₇ (.check l (x l))) s w P := by
  rw [Does, serve_each (g := fun l => ask₇ (.check l (x l))) fun l => serve_call ..]
  exact sat_map.2 ((gives_each (f := fun l => ask₇ (.check l (x l))) fun _ => gives_check).sat a)
theorem does_coins {c : Party Γ.ρ → B32} {d : Party Γ.ρ → Dig} {P} (h : ∀ l, w.2.2 (.coin l (c l)) = some (d l)) (a : P (d, s) w) :
    Does H test hides bad i run (each _ fun l => op₇ (.ora (.coin l (c l)))) s w P := by
  rw [Does, serve_each (g := fun l => ora₇ (.coin l (c l))) fun l => serve_call ..]
  exact sat_map.2 ((gives_each (f := fun l => ora₇ (.coin l (c l))) fun l => gives_ora (h l)).sat a)
theorem does_pads {t} {c : Party Γ.ρ → B32} {d : Party Γ.ρ → Dig × Image} {P} (h : ∀ l, w.2.2 (.pad t l (c l)) = some (d l)) (a : P (d, s) w) :
    Does H test hides bad i run (each _ fun l => op₇ (.ora (.pad t l (c l)))) s w P := by
  rw [Does, serve_each (g := fun l => ora₇ (.pad t l (c l))) fun l => serve_call ..]
  exact sat_map.2 ((gives_each (f := fun l => ora₇ (.pad t l (c l))) fun l => gives_ora (h l)).sat a)
theorem does_expand {t : Trail Γ.ρ} {P salt} {a : Rho × Mat} (h : w.2.2 (.salt (t.step 1) fun l => (t.step 2 l).bytes) = some (salt, a.1))
    (h' : w.2.2 (.matrix a.1) = some a.2) (b : P ((salt, a), s) w) : Does H test hides bad i run (expand t) s w P :=
  does_bind (does_op (sat_map.2 ((gives_ora h).sat (does_bind (does_op (sat_map.2 ((gives_ora h').sat (sat_pure.2 b))))))))
theorem sat_turn {x} {s : (scheme₇ Γ tests hides).State} {P : Said₇ Γ → Option (Run Γ.ρ) × Secrets → Stored Γ → Env₇ Γ u → Prop}
    (a : Does H (tests (process run)) hides bad i run (control₇ hides i x (s.1 run).1) ((s.1 run).2, s.2) w fun r w' => P r.1.1 (r.1.2, r.2.1) r.2.2 w') :
    Sat (low H bad i) ((scheme₇ Γ tests hides).step i run x () s) w fun r w' => P r.1.1 (r.2.1 run) r.2.2 w' :=
  sat_map.2 (a.mono fun _ _ c => by simpa using c)
theorem via_turn {γ} {L : PMF γ} {x} {s : (scheme₇ Γ tests hides).State} {P : γ → Said₇ Γ → Option (Run Γ.ρ) × Secrets → Stored Γ → Env₇ Γ u → Prop}
    (a : Via (low H bad i) ((control₇ hides i x (s.1 run).1).serve (operate₇ (tests (process run)) hides i run) ((s.1 run).2, s.2)) w L
      fun c r w' => P c r.1.1 (r.1.2, r.2.1) r.2.2 w') :
    Via (low H bad i) ((scheme₇ Γ tests hides).step i run x () s) w L fun c r w' => P c r.1.1 (r.2.1 run) r.2.2 w' :=
  via_fmap (a.mono fun _ _ _ c => by simpa using c)

/-! ## The states between rounds -/
/-- All steps came in the run 0, and no party was asked to sign. -/
def Logged (w : Log (scheme₇ Γ tests hides)) : Prop := ∀ i run x y n, .step i run x y n ∈ w.events → run = 0 ∧ ∀ q, x ≠ .inl (.sign q)
abbrev empty (Γ : Setting) : Stored Γ := (fun _ => none, fun _ => none)
/-- The parties of `G` sent the entries `es` on the view `t` and hold the secrets `sec`. The runs of the others have ended. -/
structure At (bad G : Party Γ.ρ → Prop) (t : Trail Γ.ρ) (es : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets) (r : Turn Γ tests hides)
    (z : Outer Γ tests hides u) : Prop where
  tied : Tied r.2 z.1
  corrupt : z.1.log.Corrupt = bad
  said : ∀ i, G i → r.1 i = .entry (es i)
  run : ∀ i, G i → (full r.2 z.1 i).1 0 = (some ⟨t, es i⟩, sec i)
  dead : ∀ i, ¬ G i → ((full r.2 z.1 i).1 0).1 = none
  stored : ∀ i, (full r.2 z.1 i).2 = empty Γ
  unsigned : ∀ l x, .inr x ∉ z.1.shared.signed l
  keys : z.1.shared.keys = fun _ => none
  logged : Logged z.1.log
variable {runs : Party Γ.ρ → ℕ} {Qa Qs Qr : ℕ} {z y : Outer Γ tests hides u} {r : Turn Γ tests hides} {t : Trail Γ.ρ}
  {es : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets} {G G' : Party Γ.ρ → Prop} {γ : Type} {L : PMF γ}
theorem At.entry (h : At bad G t es sec r z) (g : G i) : entries r.1 i = es i := by simp only [entries, h.said i g]
theorem At.entries (h : At bad (fun _ => True) t es sec r z) : entries r.1 = es := funext fun _ => h.entry trivial
theorem lets_next {es w} : Lets (model₇ Γ tests hides runs Qa Qs Qr) run (.inr (.next es)) i w := ⟨trivial, nofun⟩
theorem Stepped.logged {x} {z y : Outer Γ tests hides u} {r} (h : Stepped k 0 x z r y) (l : Logged z.1.log) (no : ∀ q, x ≠ .inl (.sign q)) :
    Logged y.1.log := fun i run x' o n m => (h.events _ m).elim (l i run x' o n) fun ⟨_, _, _, e⟩ => by cases e; exact ⟨rfl, no⟩
/-- The step ends with an entry on the view `t` if `g` holds, and else the run ends. -/
def Posted (g : Prop) (t : Trail Γ.ρ) (F : Entry → Secrets → Env₇ Γ u → Prop) (y : Said₇ Γ) (r : Option (Run Γ.ρ) × Secrets) (s : Stored Γ)
    (w : Env₇ Γ u) : Prop := s = empty Γ ∧ (¬ g → r.1 = none) ∧ (g → ∃ b, y = .entry b ∧ r.1 = some ⟨t, b⟩ ∧ F b r.2 w)
theorem Posted.keep {g} {F : Entry → Secrets → Env₇ Γ u → Prop} {y q s w'} (p : Posted g t F y q s w) (keep : ∀ b s, F b s w → F b s w') :
    Posted g t F y q s w' := ⟨p.1, p.2.1, fun c => let ⟨b, e⟩ := p.2.2 c; ⟨b, e.1, e.2.1, keep _ _ e.2.2⟩⟩
theorem Stepped.at {x} {F : Party Γ.ρ → Entry → Secrets → Env₇ Γ u → Prop} (h : Stepped k 0 x z r y) (no : ¬ k 3) (no' : ¬ k 9)
    (un : ∀ l x, .inr x ∉ z.1.shared.signed l) (keys : z.1.shared.keys = fun _ => none) (l : Logged z.1.log) (ns : ∀ q, x ≠ .inl (.sign q))
    (p : ∀ i, Posted (G i) t (F i) (r.1 i) ((full r.2 y.1 i).1 0) (full r.2 y.1 i).2 y.around) :
    ∃ es sec, At z.1.log.Corrupt G t es sec r y ∧ Grows k z.around y.around ∧ ∀ i, G i → F i (es i) (sec i) y.around := by
  have all (i) : ∃ b, G i → r.1 i = .entry b ∧ ((full r.2 y.1 i).1 0).1 = some ⟨t, b⟩ ∧ F i b ((full r.2 y.1 i).1 0).2 y.around := by
    by_cases g : G i
    · exact let ⟨b, e⟩ := (p i).2.2 g; ⟨b, fun _ => e⟩
    · exact ⟨{}, fun c => (g c).elim⟩
  choose es e using all
  exact ⟨es, _, ⟨h.tied, h.corrupt, fun i g => (e i g).1, fun i g => Prod.ext (e i g).2.1 rfl, fun i => (p i).2.1, fun i => (p i).1,
    fun l x m => un l x (h.grows.unsigned no l x m), (h.grows.still no').trans keys, h.logged l ns⟩, h.grows, fun i g => (e i g).2.2⟩
/-- A step on the entries `es'`. -/
theorem At.round (h : At bad G t es sec r z) (es' : Entries Γ.ρ)
    (P : Party Γ.ρ → γ → Said₇ Γ → Option (Run Γ.ρ) × Secrets → Stored Γ → Env₇ Γ u → Prop)
    (keep : ∀ i j a y q s w w', j ≠ i → By (· = t.length) j w w' → P i a y q s w → P i a y q s w')
    (off : ∀ i a q w, ¬ (G i ∧ es' i = es i) → w.1.signed i = z.1.shared.signed i → P i a .quiet (none, q) (empty Γ) w)
    (step : ∀ i bad w, G i → es' i = es i → Grows (· = t.length) z.around w → w.1.signed i = z.1.shared.signed i → Via (low H bad i)
      ((advance hides i ⟨t, es' i⟩ es').serve (operate₇ (tests (process 0)) hides i 0) (sec i, empty Γ)) w L fun a r w' => P i a r.1.1 (r.1.2, r.2.1) r.2.2 w') :
    Via (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next es')) r.2) z (each Γ.ρ.N fun _ => L) fun a r y =>
      Stepped (· = t.length) 0 (.inr (.next es')) z r y ∧ ∀ i, P i (a i) (r.1 i) ((full r.2 y.1 i).1 0) (full r.2 y.1 i).2 y.around := by
  refine round_via _ (fun i a y s => P i a y (s.1 0) s.2) h.tied (fun _ => lets_next) (fun _ _ _ _ _ _ _ => lets_next)
    (fun i => only_step ?_) (fun i j a y s => keep i j a y _ _) fun i bad w g e => via_turn ?_
  · by_cases c : G i
    · rw [h.run i c]; exact only_advance ⟨t, es i⟩ es'
    · rw [h.dead i c]; exact only_pure
  rw [h.stored i]
  by_cases c : G i
  · rw [h.run i c]
    by_cases m : es' i = es i
    · exact m ▸ step i bad w c m g e
    · refine Sat.via (S := fun r w' => ∀ a, P i a r.1.1 (r.1.2, r.2.1) r.2.2 w') ?_ |>.mono fun a _ _ c => c a
      change Sat _ (Prog.serve _ (advance hides i ⟨t, es i⟩ es') _) _ _
      rw [advance, if_pos m]
      exact sat_pure.2 fun a => off i a _ w (fun c => m c.2) e
  · rw [h.dead i c]
    exact Sat.via (S := fun r w' => ∀ a, P i a r.1.1 (r.1.2, r.2.1) r.2.2 w') (sat_pure.2 fun a => off i a _ w (fun b => c b.1) e)
      |>.mono fun a _ _ c => c a
theorem At.round' (h : At bad G t es sec r z) (es' : Entries Γ.ρ) (P : Party Γ.ρ → Said₇ Γ → Option (Run Γ.ρ) × Secrets → Stored Γ → Env₇ Γ u → Prop)
    (keep : ∀ i j y q s w w', j ≠ i → By (· = t.length) j w w' → P i y q s w → P i y q s w')
    (off : ∀ i q w, ¬ (G i ∧ es' i = es i) → w.1.signed i = z.1.shared.signed i → P i .quiet (none, q) (empty Γ) w)
    (step : ∀ i bad w, G i → es' i = es i → Grows (· = t.length) z.around w → w.1.signed i = z.1.shared.signed i →
      Does H (tests (process 0)) hides bad i 0 (advance hides i ⟨t, es' i⟩ es') (sec i, empty Γ) w fun r w' => P i r.1.1 (r.1.2, r.2.1) r.2.2 w') :
    Sat (net H (model₇ Γ tests hides runs Qa Qs Qr)) (everyone 0 (.inr (.next es')) r.2) z fun r y =>
      Stepped (· = t.length) 0 (.inr (.next es')) z r y ∧ ∀ i, P i (r.1 i) ((full r.2 y.1 i).1 0) (full r.2 y.1 i).2 y.around :=
  (h.round (L := .pure ()) es' (fun i _ => P i) (fun i j _ => keep i j) (fun i _ => off i) fun i bad w c m g e => (step i bad w c m g e).via).sat.mono
    fun _ _ ⟨_, h⟩ => h

end Glaze.Game.RimeKeys.Runs
