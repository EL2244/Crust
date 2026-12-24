import Graupel.Adaptive.Whole.Proof.MirrorOuterRare
import Graupel.Proof.Top.OutHash
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies: a move as code of one party, and events of the game on random functions -/
noncomputable section
namespace Graupel.Resets.Upper
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (Game avg via_ite)
open Graupel.Proof.Text (map_twice map_then then_map serve_then via_twice leaves_then)
open Graupel.Out (seat step_keys serve_onto)
open Graupel.Falls.Mirror (pure_le)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count)
  {Q Q' Z Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- An invariant of two hosts, of which the second serves the first, holds at the end of a run. -/
theorem leaves_nested {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (y : Q') → τ → Prog Z V (R' y × τ)} (Inv : σ → τ → Prop)
    (keep : ∀ x s t, Inv s t → Leaves (fun r => Inv r.1.2 r.2) ((h x s).serve h' t)) (p : Prog Q R α) :
    ∀ s t, Inv s t → Leaves (fun r => Inv r.1.2 r.2) ((p.serve h s).serve h' t) := by
  induction p with
  | ret a => exact fun _ _ i => i
  | draw q f ih => exact fun s t i b => ih b s t i
  | ask x f ih =>
    intro s t i
    show Leaves _ ((h x s >>= fun r => (f r.1).serve h r.2).serve h' t)
    rw [serve_then]
    exact leaves_bind (keep x s t i) fun r i' => ih r.1.1 r.1.2 r.2 i'
theorem leaves_both {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask z f ih => exact fun v => ih v (h v) (h' v)

/-! ## A move as code -/
/-- The secrets of the party whose code answers the move. -/
def who : Move → World E → Secrets
  | .start x, w => (w.dealt x.party).secrets
  | .feed p _ _, w => w.procs[p]?.elim (w.dealt 0).secrets (·.state.secrets)
  | _, w => (w.dealt 0).secrets
/-- The code that answers the move. -/
def code : (x : Move) → World E → Code E (x.Reply × World E)
  | .oracle z, w => (·, w) <$> oracle z
  | .start x, w => if x.party ∈ C then pure (.refused, w) else
      (fun y => (y.1, if y.1 = .refused then w else { w with procs := w.procs ++ [⟨x, y.2, []⟩] })) <$> begin (w.dealt x.party) x
  | .copy p, w => pure (w.procs[p]?.elim (.refused, w) fun q => (.done, { w with procs := w.procs ++ [q] }))
  | .feed p r x, w => match w.procs[p]? with
    | some q => if Takes (q.past.map (·.run)) r x then
        (fun y => (y.1, { w with procs := w.procs.set p (q.after r x y) })) <$> step q.state r x
      else pure (.refused, w)
    | none => pure (.refused, w)
section
variable (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
theorem hosting_code (x : Move) (hx : ¬ x.isOracle) (w : World E) (u : σ) : hosting C ora answer x (w, u) =
    (fun y => (y.1.1, y.1.2, y.2)) <$> (code C x w).serve (answer (who x w)) u := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact (hx rfl).elim
  · simp only [hosting, code, who]
    split_ifs
    · rfl
    · rw [Text.serve_map, map_twice]
  · simp only [hosting, code]
    cases w.procs[p]? <;> rfl
  · simp only [hosting, code, who]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs
      · rw [Text.serve_map, map_twice]; rfl
      · rfl
variable (r : (z : Z) → Prog Z' V' (V z))
theorem opening_via : (opening F T N C ora).via r = opening F T N C fun z => (ora z).via r := by
  simp only [opening, Hop.via_map, via_twice]
theorem hosting_via (x g) : (hosting C ora answer x g).via r =
    hosting C (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) x g := by
  by_cases hx : x.isOracle
  · cases x <;> first | exact Hop.via_map .. | cases hx
  · rw [hosting_code C _ _ x hx, hosting_code C _ _ x hx, Hop.via_map, Hop.via_serve]
theorem verdict_via (f w) : (verdict F C ora k f w).via r = verdict F C (fun z => (ora z).via r) k f w := by
  simp only [verdict, accepts, verify, recompute, digest, Hop.via_map, Hop.via_bind, Hop.via_pure]
/-- Answers that keep more than others serve the moves as these do. -/
theorem hosting_onto {answer' : Secrets → (x : Call E) → τ → Prog Z V (x.Ans × τ)} (π : σ → τ)
    (e : ∀ p x u, (fun r => (r.1, π r.2)) <$> answer p x u = answer' p x (π u)) (x w u) :
    (fun r => (r.1, r.2.1, π r.2.2)) <$> hosting C ora answer x (w, u) = hosting C ora answer' x (w, π u) := by
  by_cases hx : x.isOracle
  · cases x <;> first | exact map_twice .. | cases hx
  · rw [hosting_code C _ _ x hx, hosting_code C _ _ x hx, ← serve_onto π (e _), map_twice, map_twice]
end

/-! ## Processes hold the secrets of honest parties -/
theorem step_secrets (s : State E) (r x) : Leaves (·.2.secrets = s.secrets) (step s r x) := by
  rw [show step s r x = seat s.secrets <$> step s r x from step_keys s.secrets.keys s.secrets s.run s.batch r x]
  exact leaves_map _ fun _ => rfl
theorem begin_secrets (s : State E) (x) : Leaves (·.2.secrets = s.secrets) (begin s x) := by
  unfold begin; dsimp only; split_ifs
  exacts [fun _ _ _ => rfl, rfl]
/-- The dealt states are d, and each process holds the secrets of its party, which is honest. -/
structure Tidy (d : Party → State E) (w : World E) : Prop where
  dealt : w.dealt = d
  procs : ∀ q ∈ w.procs, q.start.party ∉ C ∧ q.state.secrets = (d q.start.party).secrets
theorem after_start (q : Process E) (r x y) : (q.after r x y).start = q.start := by unfold Process.after; split_ifs <;> rfl
variable {C} {d : Party → State E} {w : World E}
theorem code_tidy (h : Tidy C d w) (x : Move) : Leaves (fun y => Tidy C d y.2) (code C x w) := by
  have more {q : Process E} (hq : q.start.party ∉ C ∧ q.state.secrets = (d q.start.party).secrets) :
      Tidy C d { w with procs := w.procs ++ [q] } :=
    ⟨h.dealt, fun p m => (List.mem_append.1 m).elim (h.procs p) fun m => List.mem_singleton.1 m ▸ hq⟩
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact fun _ => h
  · simp only [code]
    split_ifs with c
    · exact h
    refine leaves_then (begin_secrets _ x) fun y e => ?_
    dsimp only
    split_ifs
    exacts [h, more ⟨c, h.dealt ▸ e⟩]
  · simp only [code]
    cases e : w.procs[p]? with
    | none => exact h
    | some q => exact more (h.procs q (List.mem_of_getElem? e))
  · simp only [code]
    cases e : w.procs[p]? with
    | none => exact h
    | some q =>
      dsimp only
      split_ifs
      swap; · exact h
      have hq := h.procs q (List.mem_of_getElem? e)
      refine leaves_then (step_secrets q.state r x) fun y e => ⟨h.dealt, fun p' m => ?_⟩
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact h.procs p' m
      · rw [after_start]
        refine ⟨hq.1, Eq.trans ?_ hq.2⟩
        unfold Process.after; split_ifs
        exacts [rfl, e]
/-- Code that makes a call runs on the secrets of an honest party. -/
theorem code_who (h : Tidy C d w) (x : Move) (hx : ¬ x.isOracle) : (∃ y, code C x w = pure y) ∨ ∃ i ∉ C, who x w = (d i).secrets := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact (hx rfl).elim
  · by_cases c : x.party ∈ C
    exacts [.inl ⟨_, if_pos c⟩, .inr ⟨_, c, h.dealt ▸ rfl⟩]
  · exact .inl ⟨_, rfl⟩
  · simp only [code, who]
    cases e : w.procs[p]? with
    | none => exact .inl ⟨_, rfl⟩
    | some q => exact .inr ⟨_, h.procs q (List.mem_of_getElem? e)⟩
variable (C)

/-! ## Events -/
def first : Prog Cell Cell.Ans (Given E × Real E) := (fun y => (y.1, ⟨y.2, ⟨[], [], []⟩, []⟩)) <$> opening F T N C ora
def mu (pk : PK) (m : Bytes) : Prog Cell Cell.Ans Bytes := digest (fun x => ora (.H x)) pk m
/-- What the last step reads: the verdict, μ, and the values μ of the other messages. -/
abbrev Read (E : Evaluator) := ((Bytes × Sig) × Real E) × Bool × Bytes × List Bytes
def closing (f : Bytes × Sig) (s : Real E) : Prog Cell Cell.Ans (Read E) :=
  verdict F C ora k f s.world >>= fun ok => mu s.world.table.pk f.1 >>= fun own =>
    (s.msgs.filter (· ≠ f.1)).mapM (mu s.world.table.pk) >>= fun os => pure ((f, s), ok, own, os)
/-- The game whose verdict is the event P. -/
def event (P : Read E → Prop) : Game (Given E) Move.Reply (Bytes × Sig) :=
  .on Cell.dist (first F T N C) (host F C) fun f s => (fun r => decide (P r)) <$> closing F C k f s
theorem event_split (A : Adversary E) {P P₁ P₂ : Read E → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (event F T N C k P).chance A ≤ (event F T N C k P₁).chance A + (event F T N C k P₂).chance A := by
  have e (P : Read E → Prop) : event F T N C k P = { event F T N C k fun _ => True with
      last := fun f s => (fun r => decide (P r)) <$> lower (closing F C k f s) } := by
    unfold event Game.on; congr 1; funext f s; exact Hop.via_map ..
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event F T N C k fun _ => True) A _ (fun f s => lower (closing F C k f s)) _ _ _
    fun r u => by simpa using h r (by simpa using u)
theorem checked_eq : event F T N C k (fun r => r.2.1 ∧ Apart F r.1.2.notes.hashed ∧ r.1.2.notes.Binding ∧ r.1.2.notes.Distinct ∧
    r.2.2.1 ∉ r.2.2.2) = checked F T N C k := by
  unfold event checked
  congr 1
  funext f s
  simp only [closing, last, mu, then_map]
  refine congrArg _ (funext fun ok => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg Prog.ret ?_)))
  cases ok <;> simp
/-- The last step returns the forgery and the state, and its verdict holds only within the budget and the caps. -/
theorem leaves_closing (f s) : Leaves (fun r => r.1 = (f, s) ∧ (r.2.1 → s.world.Within C)) (closing F C k f s) := by
  have ok : Leaves (fun ok : Bool => ok → s.world.Within C) (verdict F C ora k f s.world) :=
    leaves_map _ fun _ h => by simp only [decide_eq_true_eq] at h; exact h.2.2
  refine leaves_bind ok fun _ h => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
  exact ⟨rfl, h⟩
/-- An event that implies a property of the last state. -/
theorem event_state (g) {P : Read E → Prop} {B : Prop} (f s) (inst : ∀ r, Decidable (P r)) (i : Decidable B)
    (h : ∀ r, r.1 = (f, s) → (r.2.1 → s.world.Within C) → P r → B) :
    fixed g ((fun r => @decide (P r) (inst r)) <$> closing F C k f s) true ≤ PMF.pure (@decide B i) true := by
  rw [fixed_map, show ∀ (p : PMF (Read E)) φ, p.map φ = p.bind fun r => PMF.pure (φ r) from fun _ _ => rfl, bind_true]
  exact (avg_le_avg fun r m => pure_le (h r (Falls.Mirror.leaves_fixed g (leaves_closing F C k f s) r m).1
    (Falls.Mirror.leaves_fixed g (leaves_closing F C k f s) r m).2)).trans (avg_const _ (PMF.pure (@decide B i) true)).le
/-- The messages of all requests to sign, after a move. -/
def listed : Move → List Bytes → List Bytes
  | .feed _ _ (.sign _ _ _ msg), l => msg :: l
  | _, l => l
theorem host_eq (x) (s : Real E) : host F C x s =
    (fun r => (r.1, ⟨r.2.1, r.2.2, listed x s.msgs⟩)) <$> hosting C ora (noting F C) x (s.world, s.notes) := by
  rcases x with _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
theorem host_avg (g) (x) (s : Real E) (G) : avg (fixed g (host F C x s)) G =
    avg (fixed g (hosting C ora (noting F C) x (s.world, s.notes))) fun r => G (r.1, ⟨r.2.1, r.2.2, listed x s.msgs⟩) := by
  rw [host_eq, fixed_map, avg_map]; rfl
end Graupel.Resets.Upper
