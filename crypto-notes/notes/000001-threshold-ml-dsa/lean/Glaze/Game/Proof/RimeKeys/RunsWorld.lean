import Glaze.Game.Statement.RimeKeysRuns
import Glaze.Game.Proof.Generated.RunsTools
/-! # Honest key generation: the resources, and one step of all parties -/
noncomputable section
namespace Glaze.Game.RimeKeys.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Generated.Runs
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {u α : Type}

abbrev Under (Γ : Setting) := Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ
abbrev Cells (Γ : Setting) := Tab (Ora₇.Ans (ρ := Γ.ρ))
abbrev Grown {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := Generated.Runs.Keeps T T'
/-- The resources and the oracles. -/
abbrev Env₇ (Γ : Setting) (u : Type) := Board Γ × u × Cells Γ
/-- How the calls of party `i` are answered. -/
def low (H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) :
    (x : (Under Γ ⊕ Ora₇ Γ.ρ) ⊕ Ask₇ Γ) → Env₇ Γ u → PMF (Two (Hashes₇ Γ) Ask₇.Ans x × Env₇ Γ u) :=
  Common.under (base Ora₇.law H) ((scheme₇ Γ (fun _ _ => True)).link bad i)
variable {H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {w : Env₇ Γ u}

theorem sat_ora {z : Ora₇ Γ.ρ} {P} (a : ∀ r ∈ (ro Ora₇.law z w.2.2).support, P r.1 (w.1, w.2.1, r.2)) : Sat (low H bad i) (ora₇ z) w P :=
  sat_under.2 (sat_map.2 (sat_under.2 (sat_map.2 (sat_call.2 a))))
theorem gives_ora {z : Ora₇ Γ.ρ} {v} (e : w.2.2 z = some v) : Gives (low H bad i) (ora₇ z) w v := sat_ora fun r hr => by
  rw [ro_some _ e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
theorem sat_holds {z : Ora₇ Γ.ρ} : Sat (low H bad i) (ora₇ z) w fun v w' => w'.2.2 z = some v := sat_ora fun _ hr => (ro_keeps hr).2.1
theorem sat_ask {x : Ask₇ Γ} {P} (a : Sat (base Ora₇.law H) (board bad (some i) x w.1) w.2 fun r t => P r.1 (r.2, t)) :
    Sat (low H bad i) (ask₇ x) w P := sat_under.2 a
theorem sat_sign {x P} (a : P () ({ w.1 with signed := update w.1.signed i (insert x (w.1.signed i)) }, w.2)) :
    Sat (low H bad i) (ask₇ (.sign x)) w P := sat_ask (sat_pure.2 a)
theorem gives_check {l x} : Gives (low H bad i) (ask₇ (.check l x)) w (x ∈ w.1.signed l) := sat_ask (sat_pure.2 ⟨rfl, rfl⟩)
theorem sat_key {v l P} (a : ∀ m t, t (v, min i l, max i l) = some m → (∀ p y, w.1.keys p = some y → t p = some y) →
    P m ({ w.1 with keys := t }, w.2)) : Sat (low H bad i) (ask₇ (.key v l)) w P := by
  refine sat_ask (sat_map.2 ?_)
  unfold cell
  rcases e : w.1.keys (v, min i l, max i l) with _ | m
  · refine sat_map.2 (sat_sample fun m => a m _ (by simp) fun p y c => ?_)
    have n : p ≠ (v, min i l, max i l) := fun n => by simp [n, e] at c
    simpa [n] using c
  · exact sat_pure.2 (a m _ e fun _ _ => id)

/-- The points that are read once the coins are open. -/
def Salted : Ora₇ Γ.ρ → Prop | .salt .. | .matrix _ => True | _ => False
def Fresh (T : Cells Γ) : Prop := ∀ z, Salted z → T z = none
/-- Calls of three kinds need the step that makes them. -/
def Fine (k : ℕ → Prop) : (Under Γ ⊕ Ora₇ Γ.ρ) ⊕ Ask₇ Γ → Prop
  | .inl (.inr z) => Salted z → k 1 ∨ k 3 | .inr (.key ..) => k 9 | .inr (.sign (.inr _)) => k 3 | _ => True
/-- What each call keeps. -/
structure Ext (w w' : Env₇ Γ u) : Prop where
  table : Grown w.2.2 w'.2.2
  signed : ∀ l, w.1.signed l ⊆ w'.1.signed l
  keys : ∀ p m, w.1.keys p = some m → w'.1.keys p = some m
structure Grows (k : ℕ → Prop) (w w' : Env₇ Γ u) : Prop extends Ext w w' where
  still : ¬ k 9 → w'.1.keys = w.1.keys
  fresh : ¬ (k 1 ∨ k 3) → Fresh w.2.2 → Fresh w'.2.2
  unsigned : ¬ k 3 → ∀ l x, .inr x ∈ w'.1.signed l → .inr x ∈ w.1.signed l
structure By (k : ℕ → Prop) (i : Party Γ.ρ) (w w' : Env₇ Γ u) : Prop extends Grows k w w' where
  others : ∀ l ≠ i, w'.1.signed l = w.1.signed l
variable {k : ℕ → Prop} {w' w'' : Env₇ Γ u}
theorem Ext.refl (w : Env₇ Γ u) : Ext w w := ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
theorem Ext.trans (a : Ext w w') (b : Ext w' w'') : Ext w w'' :=
  ⟨fun z v e => b.table z v (a.table z v e), fun l => (a.signed l).trans (b.signed l), fun p m e => b.keys p m (a.keys p m e)⟩
theorem Grows.refl (w : Env₇ Γ u) : Grows k w w := ⟨.refl w, fun _ => rfl, fun _ => id, fun _ _ _ => id⟩
theorem Grows.trans (a : Grows k w w') (b : Grows k w' w'') : Grows k w w'' := ⟨a.toExt.trans b.toExt, fun c => (b.still c).trans (a.still c),
  fun c e => b.fresh c (a.fresh c e), fun c l x e => a.unsigned c l x (b.unsigned c l x e)⟩
theorem By.refl (w : Env₇ Γ u) : By k i w w := ⟨.refl w, fun _ _ => rfl⟩
theorem by_call (x) (ok : Fine k x) : Sat (low H bad i) (call x) w fun _ w' => By k i w w' := by
  have same {w' : Env₇ Γ u} (a : w'.1.signed = w.1.signed) (b : ¬ k 9 → w'.1.keys = w.1.keys)
      (c : ∀ p m, w.1.keys p = some m → w'.1.keys p = some m) (d : w'.2.2 = w.2.2) : By k i w w' :=
    ⟨⟨⟨d ▸ fun _ _ => id, fun _ => a ▸ Set.Subset.rfl, c⟩, b, fun _ => d ▸ id, fun _ _ _ => a ▸ id⟩, fun _ _ => by rw [a]⟩
  rcases x with (x | z) | x
  · exact sat_under.2 (sat_map.2 (sat_under.2 (sat_sample fun _ => same rfl (fun _ => rfl) (fun _ _ => id) rfl)))
  · refine sat_ora fun r hr => ⟨⟨⟨(ro_keeps hr).1, fun _ _ => id, fun _ _ => id⟩, fun _ => rfl, fun c f y d => ?_, fun _ _ _ => id⟩,
      fun _ _ => rfl⟩
    exact ((ro_keeps hr).2.2 y fun e => c (ok (e ▸ d))).trans (f y d)
  cases x with
  | sign x =>
    have mem (l y) : y ∈ update w.1.signed i (insert x (w.1.signed i)) l ↔ l = i ∧ y = x ∨ y ∈ w.1.signed l := by
      by_cases e : l = i
      · subst e; simp
      · simp [e]
    refine sat_sign ⟨⟨⟨fun _ _ => id, fun l y e => (mem l y).2 (.inr e), fun _ _ => id⟩, fun _ => rfl, fun _ => id, fun c l y e => ?_⟩,
      fun l e => update_of_ne e ..⟩
    exact ((mem l _).1 e).resolve_left fun e => c (by rw [← e.2] at ok; exact ok)
  | check l x => exact gives_check.sat (.refl w)
  | key v l => exact sat_key fun m t _ c => same rfl (fun n => (n ok).elim) c rfl
  | coins x y =>
    refine sat_ask ?_
    simp only [board]; split <;> exact sat_map.2 (sat_sample fun _ => same rfl (fun _ => rfl) (fun _ _ => id) rfl)
theorem sat_by {p : Calls₇ Γ α} (hp : Only (Fine k) p) : Sat (low H bad i) p w fun _ w' => By k i w w' :=
  sat_only By.refl (fun _ _ _ a b => ⟨a.toGrows.trans b.toGrows, fun l e => (b.others l e).trans (a.others l e)⟩)
    (fun x _ ok => sat_call.1 (by_call x ok)) hp
theorem only_any (p : Calls₇ Γ α) : Only (Fine fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by rcases x with (x | x) | (⟨x | x⟩ | _) <;> simp [Fine], ih⟩
theorem sat_ext (p : Calls₇ Γ α) : Sat (low H bad i) p w fun _ w' => Ext w w' := (sat_by (only_any p)).mono fun _ _ b => b.toExt

/-! ## The game -/
abbrev Outer (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop) (u : Type) := Config (scheme₇ Γ tests hides) × u × Cells Γ
/-- How the moves of a network are answered. -/
def net (H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)) (M : Model (scheme₇ Γ tests hides)) :
    (x : Move (scheme₇ Γ tests hides)) → Outer Γ tests hides u → PMF (x.Reply × Outer Γ tests hides u) := Common.under (base Ora₇.law H) M.answer
abbrev Outer.around (z : Outer Γ tests hides u) : Env₇ Γ u := (z.1.shared, z.2)
variable {M : Model (scheme₇ Γ tests hides)} {z : Outer Γ tests hides u} {run : ℕ}
theorem sat_ideal {x : Ask₇ Γ} {P} (c : z.1.log.Corrupt i) (a : Sat (low H z.1.log.Corrupt i) (ask₇ x) z.around P) :
    Sat (net H M) (call (.ideal (some i) x)) z fun o y => ∃ a, o = some a ∧ y.1.log = z.1.log ∧ y.1.state = z.1.state ∧ P a y.around := by
  refine sat_under.2 ?_
  rw [Model.answer, if_pos (by simpa using c)]
  exact sat_map.2 ((sat_under.1 a).mono fun r t e => ⟨_, rfl, rfl, rfl, e⟩)
theorem mean_obey (p : Calls₇ Γ α) (c : z.1.log.Corrupt i) (φ) : mean (lawWith (net H M) (Rounds.obey i p) z) φ =
    mean (lawWith (low H z.1.log.Corrupt i) p z.around) fun r => φ (some r.1, { z.1 with shared := r.2.1 }, r.2.2) := by
  induction p generalizing z with
  | ret a => simp only [Rounds.obey, lawWith, mean_pure, mean_lawWith_pure]
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b c)).trans (mean_bind ..).symm)
  | ask x k ih =>
    rcases x with x | x
    · simp only [Rounds.obey, lawWith, mean_bind, net, low, Common.under, Model.answer, Scheme.link, mean_map, mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1 (z := (z.1, r.2)) c)
    · rw [Rounds.obey]
      simp only [lawWith, mean_bind, net, low, Common.under, Model.answer, Scheme.link, mean_map]
      rw [if_pos (by simpa using c), mean_lawWith_map]
      exact congrArg _ (funext fun r => ih r.1.1 (z := ({ z.1 with shared := r.1.2 }, r.2)) c)
variable {γ : Type} {L : PMF γ}
theorem via_obey {p : Calls₇ Γ α} {P} (c : z.1.log.Corrupt i) (a : Via (low H z.1.log.Corrupt i) p z.around L P) :
    Via (net H M) (Rounds.obey i p) z L fun b o y => ∃ a, o = some a ∧ y.1.log = z.1.log ∧ y.1.state = z.1.state ∧ P b a y.around :=
  fun φ g e => (mean_obey p c φ).trans_le (a _ g fun b r h => e b _ ⟨r.1, rfl, rfl, rfl, h⟩)
theorem link_eq (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) :
    (scheme₇ Γ tests hides).link bad i = (scheme₇ Γ (fun _ _ => True) True).link bad i := by
  funext x _; cases x <;> simp only [Scheme.link]
/-- The model lets party `i` take the input `x`. -/
def Lets (M : Model (scheme₇ Γ tests hides)) (run : ℕ) (x : Command (types₇ Γ) ⊕ In₇ Γ) (i : Party Γ.ρ) (w : Log (scheme₇ Γ tests hides)) : Prop :=
  M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
theorem via_step {x P} (c : ¬ z.1.log.Corrupt i) (l : Lets M run x i z.1.log)
    (a : Via (low H z.1.log.Corrupt i) ((scheme₇ Γ tests hides).step i run x () (z.1.state i)) z.around L P) :
    Via (net H M) (call (.step i run x)) z L fun b o y => ∃ a, o = some a.1 ∧ y.1.log = z.1.log.add (.step i run x a.1.1 a.1.2) ∧
      (∀ j, y.1.state j = update z.1.state i a.2 j) ∧ P b a y.around := fun φ g h => by
  rw [lawWith_call, net, Common.under, mean_map, Model.answer, if_pos ⟨c, l⟩, mean_lawWith_sample_seq, mean_pure', mean_lawWith_seq,
    mean_lawWith_serve, link_eq]
  exact a _ g fun b r p => (mean_pure ..).trans_le (h b _ ⟨r.1, rfl, rfl, fun j => by simp [update_apply], p⟩)
/-- The network holds the states of the corrupt parties. -/
def Tied (st : Held₇ Γ tests hides) (g : Config (scheme₇ Γ tests hides)) : Prop := ∀ i, st i = none ↔ ¬ g.log.Corrupt i
abbrev full (st : Held₇ Γ tests hides) (g : Config (scheme₇ Γ tests hides)) (i : Party Γ.ρ) : (scheme₇ Γ tests hides).State := (st i).getD (g.state i)
abbrev Turn (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop) := (Party Γ.ρ → Said₇ Γ) × Held₇ Γ tests hides
/-- The step of party `i` inside `everyone`. -/
def one (run : ℕ) (x : Command (types₇ Γ) ⊕ In₇ Γ) (a : Turn Γ tests hides) (i : Party Γ.ρ) : Net Γ tests hides (Turn Γ tests hides) := (a.2 i).elim
  ((fun r => (update a.1 i (r.elim .quiet (·.1)), a.2)) <$> call (Q := Move (scheme₇ Γ tests hides)) (.step i run x)) fun s =>
  (·.elim a fun r => (update a.1 i r.1.1, update a.2 i (some r.2))) <$> Rounds.obey i ((scheme₇ Γ tests hides).step i run x () s)
/-- What one step of all parties on the input `x` keeps. -/
structure Stepped (k : ℕ → Prop) (run : ℕ) (x : Command (types₇ Γ) ⊕ In₇ Γ) (z : Outer Γ tests hides u) (r : Turn Γ tests hides)
    (y : Outer Γ tests hides u) : Prop where
  tied : Tied r.2 y.1
  corrupt : y.1.log.Corrupt = z.1.log.Corrupt
  grows : Grows k z.around y.around
  events : ∀ e ∈ y.1.log.events, e ∈ z.1.log.events ∨ ∃ i o n, e = .step i run x o n
/-- **One step of all parties.** The step of `i` draws from `L` and gives `P i`, and the steps of the others keep it. -/
theorem round_via {x st} (k : ℕ → Prop) (P : Party Γ.ρ → γ → Said₇ Γ → (scheme₇ Γ tests hides).State → Env₇ Γ u → Prop) (tied : Tied st z.1)
    (lets : ∀ i, Lets M run x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M run x i w → Lets M run x i (w.add (.step j run x o n)))
    (only : ∀ i, Only (Fine k) ((scheme₇ Γ tests hides).step i run x () (full st z.1 i)))
    (keep : ∀ i j a y s w w', j ≠ i → By k j w w' → P i a y s w → P i a y s w')
    (step : ∀ i bad w, Grows k z.around w → w.1.signed i = z.1.shared.signed i →
      Via (low H bad i) ((scheme₇ Γ tests hides).step i run x () (full st z.1 i)) w L fun a r w' => P i a r.1.1 r.2 w') :
    Via (net H M) (everyone run x st) z (each Γ.ρ.N fun _ => L) fun a r y =>
      Stepped k run x z r y ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.around := by
  suffices ∀ (l : List (Party Γ.ρ)) (b : Party Γ.ρ → γ) (a : Turn Γ tests hides) (y : Outer Γ tests hides u), l.Nodup → Tied a.2 y.1 →
      y.1.log.Corrupt = z.1.log.Corrupt → Grows k z.around y.around →
      (∀ e ∈ y.1.log.events, e ∈ z.1.log.events ∨ ∃ i o n, e = .step i run x o n) → (∀ i ∉ l, P i (b i) (a.1 i) (full a.2 y.1 i) y.around) →
      (∀ i ∈ l, Lets M run x i y.1.log ∧ full a.2 y.1 i = full st z.1 i ∧ y.1.shared.signed i = z.1.shared.signed i) →
      Via (net H M) (l.foldlM (one run x) a) y (turns L l b) fun a r y =>
        Stepped k run x z r y ∧ ∀ i, P i (a i) (r.1 i) (full r.2 y.1 i) y.around by
    intro φ g e
    obtain ⟨b, -⟩ := L.support_nonempty
    refine (this _ (fun _ => b) _ z (List.nodup_finRange _) tied rfl (.refl _) (fun _ => .inl) (fun i n => (n (List.mem_finRange i)).elim)
      (fun i _ => ⟨lets i, rfl, rfl⟩) φ g e).trans_eq ?_
    simp [mean_turns L (List.nodup_finRange _)]
  intro l
  induction l with
  | nil => exact fun b a y _ t c g v p _ φ f e => (mean_pure ..).trans_le ((e b (a, y)
      ⟨⟨t, c, g, v⟩, fun i => p i List.not_mem_nil⟩).trans_eq (mean_pure ..).symm)
  | cons i l ih =>
    rintro b ⟨o, h⟩ y nd t c g v p q
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨li, fi, si⟩ := q i List.mem_cons_self
    have go := (step i y.1.log.Corrupt y.around g si).and (sat_by (only i))
    rw [← fi] at go
    have next {h' y'} (a : γ) (r : (Said₇ Γ × List (Note (types₇ Γ))) × (scheme₇ Γ tests hides).State) (t' : Tied h' y'.1)
        (c' : y'.1.log.Corrupt = y.1.log.Corrupt) (f : ∀ j, full h' y'.1 j = update (full h y.1) i r.2 j)
        (v' : ∀ e ∈ y'.1.log.events, e = .step i run x r.1.1 r.1.2 ∨ e ∈ y.1.log.events)
        (lt : ∀ j ≠ i, Lets M run x j y.1.log → Lets M run x j y'.1.log) (d : P i a r.1.1 r.2 y'.around ∧ By k i y.around y'.around) :=
      ih (update b i a) (update o i r.1.1, h') y' nd t' (c'.trans c) (g.trans d.2.toGrows) (fun e m => by
        rcases v' e m with rfl | m
        · exact .inr ⟨i, _, _, rfl⟩
        · exact v e m) (fun j n => by
        by_cases e : j = i
        · subst e; simpa [f] using d.1
        · simpa [f, e] using keep j i _ _ _ _ _ (Ne.symm e) d.2 (p j (by simp [e, n]))) fun j m => by
        have e : j ≠ i := fun e => ni (e ▸ m)
        obtain ⟨lj, fj, sj⟩ := q j (List.mem_cons_of_mem _ m)
        exact ⟨lt j e lj, by simpa [f, e] using fj, (d.2.others j e).trans sj⟩
    intro φ f hf
    rw [List.foldlM_cons, mean_lawWith_seq, turns, mean_bind, one]
    rcases e : h i with _ | s
    · simp only [e, Option.elim_none, full, Option.getD_none] at go ⊢
      rw [mean_lawWith_map]
      refine via_step ((t i).1 e) li go _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      have c' : y'.1.log.Corrupt = y.1.log.Corrupt := by rw [a']; funext j; simp [Log.Corrupt, Log.add]
      refine next a r (fun j => c' ▸ t j) c' (fun j => ?_) (fun e m => List.mem_cons.1 (by rwa [a'] at m))
        (fun j n => a' ▸ still j i _ _ _ n.symm) d φ f hf
      by_cases n : j = i
      · subst n; simp [full, b', e]
      · simp [full, b', n]
    · have cor : y.1.log.Corrupt i := not_not.1 fun n => by simpa [e] using (t i).2 n
      simp only [e, Option.elim_some, full, Option.getD_some] at go ⊢
      rw [mean_lawWith_map]
      refine via_obey cor go _ _ ?_
      rintro a ⟨_, y'⟩ ⟨r, rfl, a', b', d⟩
      dsimp only at a' b' d
      refine next a r (fun j => ?_) (by rw [a']) (fun j => ?_) (fun e m => .inr (a' ▸ m)) (fun j _ => a' ▸ id) d φ f hf
      · by_cases n : j = i
        · subst n; simpa [a'] using cor
        · simpa [a', n] using t j
      · by_cases n : j = i
        · subst n; simp [full]
        · simp [full, b', n]
theorem round {x st} (k : ℕ → Prop) (P : Party Γ.ρ → Said₇ Γ → (scheme₇ Γ tests hides).State → Env₇ Γ u → Prop) (tied : Tied st z.1)
    (lets : ∀ i, Lets M run x i z.1.log) (still : ∀ i j w o n, j ≠ i → Lets M run x i w → Lets M run x i (w.add (.step j run x o n)))
    (only : ∀ i, Only (Fine k) ((scheme₇ Γ tests hides).step i run x () (full st z.1 i)))
    (keep : ∀ i j y s w w', j ≠ i → By k j w w' → P i y s w → P i y s w')
    (step : ∀ i bad w, Grows k z.around w → w.1.signed i = z.1.shared.signed i →
      Sat (low H bad i) ((scheme₇ Γ tests hides).step i run x () (full st z.1 i)) w fun r w' => P i r.1.1 r.2 w') :
    Sat (net H M) (everyone run x st) z fun r y => Stepped k run x z r y ∧ ∀ i, P i (r.1 i) (full r.2 y.1 i) y.around :=
  (round_via (L := .pure ()) k (fun i _ => P i) tied lets still only (fun i j _ => keep i j) fun i bad w g e => (step i bad w g e).via).sat.mono
    fun _ _ ⟨_, h⟩ => h

end Glaze.Game.RimeKeys.Runs
