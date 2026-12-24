import GyreHelped.Links.Proof.Steps
import GyreHelped.Links.Proof.Tables.General
import GyreHelped.Engine.Proof.Leaves
/-! # The seed of round 3, read from a cell that no earlier move read -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal

section General
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type} {o : Z → Bool}
theorem quiet_bind {c : Prog Z V α} {f : α → Prog Z V β} (h : c.Calls o 0) (hf : ∀ a, (f a).Calls o 0) : (c >>= f).Calls o 0 := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem quiet_via {g : (x : Q) → Prog Z V (R x)} (hg : ∀ x, (g x).Calls o 0) (c : Prog Q R α) : (c.via g).Calls o 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact quiet_bind (hg x) ih
theorem quiet_call {x : Z} (h : o x = false) : (call x : Prog Z V (V x)).Calls o 0 := ⟨by simp [h], fun _ => trivial⟩
theorem quiet_map {c : Prog Z V α} (f : α → β) (h : c.Calls o 0) : (f <$> c).Calls o 0 := quiet_bind h fun _ => trivial
theorem coupled_same {γ δ : Type} {Rel : γ → δ → Prop} (l : PMF α) {f : α → PMF γ} {f' : α → PMF δ}
    (h : ∀ a, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (l.bind f) (l.bind f') := by
  have := (Coupled.refl l).bind (f := f) (f' := f') fun a b e => by subst e; exact h a
  rwa [mul_one, add_zero] at this
/-- The tables agree off the marked cells. -/
def Off (o : Z → Bool) (T T' : Tab V) : Prop := ∀ w, o w = false → T w = T' w
/-- A program that reads no marked cell runs alike on tables that agree off them, and leaves the marked cells as they are. -/
theorem quiet_coupled (ν : (z : Z) → PMF (V z)) {c : Prog Z V α} (hc : c.Calls o 0) {T T' : Tab V} (h : Off o T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Off o r.2 r'.2 ∧ ∀ w, o w = true → r.2 w = T w) 1 0
      (lawWith (ro ν) c T) (lawWith (ro ν) c T') := by
  induction c generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, h, fun _ _ => rfl⟩
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith (ro ν) (k b) T) (f' := fun b => lawWith (ro ν) (k b) T')
      fun b b' e => by subst e; exact ih b (hc b) h
  | ask x k ih =>
    have hx : o x = false := by simpa using hc.1
    have hk (r) : (k r).Calls o 0 := by have := hc.2 r; rwa [Nat.zero_sub] at this
    show Coupled _ 1 0 ((ro ν x T).bind _) ((ro ν x T').bind _)
    cases e : T x with
    | some v => rw [ro_some ν e, ro_some ν ((h x hx).symm.trans e), PMF.pure_bind, PMF.pure_bind]; exact ih v (hk v) h
    | none =>
      rw [ro_none ν e, ro_none ν ((h x hx).symm.trans e), PMF.bind_map, PMF.bind_map]
      have := (Coupled.refl (ν x)).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Off o r.2 r'.2 ∧ ∀ w, o w = true → r.2 w = T w)
        (f := fun v => lawWith (ro ν) (k v) (update T x (some v))) (f' := fun v => lawWith (ro ν) (k v) (update T' x (some v)))
        fun v v' e => by
          subst e
          refine (ih v (hk v) fun w hw => ?_).mono (fun r r' e => ⟨e.1, e.2.1, fun w hw => ?_⟩) le_rfl le_rfl
          · by_cases e : w = x
            · subst e; rw [upd_self, upd_self]
            · rw [upd_ne e, upd_ne e, h w hw]
          · rw [e.2.2 w hw, upd_ne fun e => by subst e; simp [hx] at hw]
      rw [mul_one, add_zero] at this
      exact this
end General

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
theorem procStep_v3 {Q : Type} {R : Q → Type} (plant) (ω : Table p L) (mv n) (s : Engine.State p L) :
    Leaves (fun r => r.2.v3 = s.v3) (Engine.procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold Engine.procStep
  split
  · split
    · split
      · exact leaves_map _ (leaves_all _ fun _ => rfl)
      · exact rfl
    · exact rfl
  · split
    · split
      · refine leaves_map _ (leaves_all _ fun _ => ?_)
        dsimp only
        split
        · split <;> rfl
        · split <;> rfl
        · rfl
      · split
        · refine leaves_pure _ ?_; split <;> rfl
        · exact rfl
    · exact rfl
/-- Only round 3 sets the replies of round 3. -/
theorem answer_v3 {Q : Type} {R : Q → Type} (ω : Table p L) (mv : Engine.Move p L) (hm : ¬ mv matches .round3 ..)
    (s : Engine.State p L) : Leaves (fun r => r.2.v3 = s.v3) (answer (Q := Q) (R := R) H expandA sl ω mv s) := by
  cases mv
  case round3 => simp at hm
  case coin => exact leaves_map _ (leaves_all _ fun _ => rfl)
  case oracle => exact leaves_map _ (leaves_all _ fun _ => rfl)
  case deal | take | send | shown | echo | pass | lists | «sealed» | toss =>
    simp only [answer, Engine.answerWith]; exact procStep_v3 expandA sl _ ω _ _ s
  all_goals
    unfold answer Engine.answerWith
    repeat' first
      | exact rfl
      | refine leaves_bind_all _ fun _ => ?_
      | refine leaves_pure _ ?_
      | split
      | dsimp only

/-- The cells of seeds. -/
def isDraw : Deep p L κ → Bool | .inr (.draw ..) => true | _ => false
theorem quiet_oracleOf (x : Empty ⊕ Oracle p L) : (oracleOf (κ := κ) x).Calls isDraw 0 := by
  rcases x with e | x
  · exact e.elim
  cases x
  case coin | g | stream => exact quiet_call rfl
  all_goals exact quiet_map _ (quiet_call rfl)
/-- The simulator's calls, where round 3 draws its seed as in the ideal game. -/
def low₀ (ω : Table p L) : (x : Engine.Move p L ⊕ Own p L κ) → Engine.State p L →
    Below p L κ (Two Engine.Move.Reply Own.Out x × Engine.State p L)
  | .inl mv, s => (answer H expandA sl ω mv s).via oracleOf
  | .inr x, s => (·, s) <$> call (R := Deep.Out) (.inl x)
/-- The tables agree off the seeds, and a seed was read only for a round 3 that was sent. -/
def Fresh (u u' : Engine.State p L × Tab (Deep.Out (p := p) (L := L) (κ := κ))) : Prop :=
  u.1 = u'.1 ∧ Off isDraw u.2 u'.2 ∧ ∀ d j, u.2 (.inr (.draw d j)) ≠ none → u.1.v3 d.1 j ≠ none
theorem quiet_step {α : Type} {c : Below p L κ (α × Engine.State p L)} (hc : c.Calls isDraw 0)
    {T T' : Tab (Deep.Out (p := p) (L := L) (κ := κ))} (off : Off isDraw T T')
    (hl : Leaves (fun r => ∀ d j, T (.inr (.draw d j)) ≠ none → r.2.v3 d.1 j ≠ none) c) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Fresh (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Deep.law) c T) (lawWith (ro Deep.law) c T') := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun r => if r ∈ (lawWith (ro Deep.law) c T).support then F r else 0) fun r hr => (if_pos hr).symm]
  refine quiet_coupled Deep.law hc off _ F' (fun r => by split; exacts [h1 r, zero_le_one]) fun r r' e => ?_
  split
  · next hr =>
    refine hF r r' ⟨by rw [e.1], by rw [e.1], e.2.1, fun d j h => lawWith_leaves hl T r hr d j ?_⟩
    rwa [← e.2.2 _ rfl]
  · exact zero_le
/-- The digest of a message under the fixed hash. -/
def digestOf (k : PK) (m : Bytes) : Bytes :=
  (fixed (fun _ : Empty => ()) (digest (fun x => pure (H x)) k m)).support_nonempty.some
theorem digest_fixed {Q : Type} {R : Q → Type} (k : PK) (m : Bytes) :
    digest (fun x => (pure (H x) : Prog Q R Out)) k m = pure (digestOf H k m) := by
  simp only [digestOf, digest, pure_bind]
  exact congrArg pure ((PMF.mem_support_pure_iff _ _).1 (Set.Nonempty.some_mem _)).symm
theorem v3_set {s : Engine.State p L} {T : Tab (Deep.Out (p := p) (L := L) (κ := κ))}
    (h : ∀ d j, T (.inr (.draw d j)) ≠ none → s.v3 d.1 j ≠ none) (a j v) (d : Bare.D3 (Name p)) (i)
    (e : T (.inr (.draw d i)) ≠ none ∨ d.1 = a ∧ i = j) : update s.v3 a (update (s.v3 a) j (some v)) d.1 i ≠ none := by
  by_cases ha : d.1 = a
  · rw [ha, update_self]
    by_cases hi : i = j
    · simp [hi]
    · rw [update_of_ne hi, ← ha]; exact h d i (e.resolve_right fun e => hi e.2)
  · rw [update_of_ne ha]; exact h d i (e.resolve_right fun e => ha e.1)
theorem low_step (ω : Table p L) (x : Engine.Move p L ⊕ Own p L κ) (u u') (h : Fresh u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Fresh r.2 r'.2) 1 0 (under (ro Deep.law) (low H expandA sl ω) x u)
      (under (ro Deep.law) (low₀ H expandA sl ω) x u') := by
  obtain ⟨s, T⟩ := u; obtain ⟨s', T'⟩ := u'; obtain ⟨rfl, off, fresh⟩ := h
  dsimp only at off fresh
  unfold under
  refine Coupled.map ?_
  dsimp only
  rcases x with mv | x
  swap
  · exact quiet_step (quiet_map _ (quiet_call rfl)) off (leaves_map _ (leaves_all _ fun _ => fresh))
  by_cases hm : ¬ mv matches .round3 ..
  · have e : low (κ := κ) H expandA sl ω (.inl mv) s = low₀ H expandA sl ω (.inl mv) s := by
      cases mv <;> first | rfl | simp at hm
    rw [e]
    exact quiet_step (quiet_via quiet_oracleOf _) off
      (leaves_via (leaves_mono (answer_v3 H expandA sl ω mv hm s) fun r e => by rw [e]; exact fresh) _)
  obtain ⟨a, j, psi, psi', rfl⟩ : ∃ a j psi psi', mv = .round3 a j psi psi' := by cases mv <;> simp at hm ⊢
  have same : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Fresh (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro Deep.law) (pure ((none : Option (Layer.Third L p.N)), s)) T) (lawWith (ro Deep.law) (pure (none, s)) T') :=
    Coupled.pure ⟨rfl, rfl, off, fresh⟩
  simp only [low, low₀, answerD, answer, Engine.answerWith]
  generalize s.took a j = o₁, a.pub = o₂, s.msg1 a j = o₃, s.e2 a j = o₄, holderKey expandA sl ω s j a.1.rid.run = o₅
  rcases o₁ with _ | named; · exact same
  rcases o₂ with _ | ⟨_ | _, d⟩; · exact same
  swap; · exact same
  rcases o₃ with _ | msg; · exact same
  rcases o₄ with _ | e; · exact same
  rcases o₅ with _ | ⟨key, rho, t⟩; · exact same
  dsimp only
  by_cases hv : s.v3 a j = none
  swap; · rw [if_neg hv, if_neg hv]; exact same
  rw [if_pos hv, if_pos hv, digest_fixed, digest_fixed, pure_bind, pure_bind]
  split
  swap; · exact Coupled.pure ⟨rfl, rfl, off, fun d i h => v3_set fresh _ _ _ d i (.inl h)⟩
  have none' : T (.inr (.draw (a, msg, e, psi, psi') j)) = none := by by_contra h; exact fresh _ j h hv
  rw [via_bind, via_sample, lawWith_sample_seq, block, lawWith_call_seq, ro_none _ none', PMF.bind_map]
  refine coupled_same _ fun g => ?_
  simp only [comp, via_bind, via_pure, Engine.ask, via_call]
  refine quiet_step (quiet_bind (quiet_call rfl) fun _ => quiet_bind (quiet_oracleOf _) fun _ =>
    quiet_bind (quiet_via quiet_oracleOf _) fun _ => ?_) (fun w hw => ?_) ?_
  · trivial
  · rw [upd_ne fun e => by subst e; simp [isDraw] at hw]; exact off w hw
  · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ d' i h => ?_
    refine v3_set fresh a j (psi, psi') d' i ?_
    by_cases e' : (Sum.inr (.draw d' i) : Deep p L κ) = .inr (.draw (a, msg, e, psi, psi') j)
    · cases e'; exact .inr ⟨rfl, rfl⟩
    · rw [upd_ne e'] at h; exact .inl h
/-- **The seed as a cell.** -/
theorem low_le {α : Type} (ω : Table p L) (X : Prog (Engine.Move p L ⊕ Own p L κ) (Two Engine.Move.Reply Own.Out) α)
    (φ : α × Engine.State p L → ℝ≥0∞) (h1 : ∀ y, φ y ≤ 1) :
    mean (lazy Deep.law (X.serve (low H expandA sl ω) .empty) fun _ => none) φ ≤
      mean (lazy Deep.law (X.serve (low₀ H expandA sl ω) .empty) fun _ => none) φ := by
  rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  refine (mean_lawWith_serve (ro Deep.law) _ X _ _ _).trans_le (le_trans ?_ (mean_lawWith_serve (ro Deep.law) _ X _ _ _).ge)
  have := Coupled.run (c := fun x => (false : Bool).toNat) (κ := 1) (δ := 0) (Inv := fun _ => Fresh) le_rfl
    (fun x u u' n _ h => (low_step H expandA sl ω x u u' h).mono (fun _ _ e => e) (by simp) (by simp))
    (Prog.Spent.of_calls (Prog.Calls.none X 0)) (s := (.empty, fun _ => none)) (t := (.empty, fun _ => none))
    ⟨rfl, fun _ _ => rfl, fun _ _ h => (h rfl).elim⟩
  simpa using this (fun r => φ (r.1, r.2.1)) (fun r => φ (r.1, r.2.1)) (fun _ => h1 _) fun r r' e => by
    obtain ⟨e1, _, e2, -⟩ := e; rw [e1, e2]
end GyreHelped.Links
