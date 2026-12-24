import HelpedWhiteout.Proof.SumsFresh
/-! # Pads, corrections and masks show only the sum -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function Flurry.Gated
open scoped ENNReal
namespace Sums
variable {n : ℕ} {V Pl Θ : Type} [AddCommGroup V]

/-! ## Signed sums -/
theorem signed_eq (S : Finset (Fin n)) (i : Fin n) (v : Fin n → V) :
    signed S i v = ∑ j ∈ S, ((if i < j then v j else 0) - if j < i then v j else 0) := by
  rw [signed, sum_filter, sum_filter, sum_sub_distrib]
/-- The masks of a set cancel. -/
theorem sum_signed (S : Finset (Fin n)) (m : Fin n → Fin n → V) : ∑ i ∈ S, signed S i (fun j => m (min i j) (max i j)) = 0 := by
  simp only [signed_eq, sum_sub_distrib]
  rw [sum_comm, sub_eq_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [min_comm, max_comm]
theorem signed_erase {S : Finset (Fin n)} {i j : Fin n} (hj : j ∈ S) (v : Fin n → V) :
    signed S i v = signed (S.erase j) i v + ((if i < j then v j else 0) - if j < i then v j else 0) := by
  rw [signed_eq, signed_eq, sum_erase_add _ _ hj]

/-! ## What the real box reads and shows -/
/-- The pads and masks of a signer. -/
def taken (g : Cell n Pl Θ → V) (π : Pl) (S J : Finset (Fin n)) (i : Fin n) (θ : Θ) : V :=
  ∑ j ∈ J, g (.hand π j i) + signed S i fun j => g (.mask π θ (min i j) (max i j))
theorem eval_lend (g : Cell n Pl Θ → V) (π S J j) (y : V) : eval g (real (.lend π S J j y)) = y - ∑ i ∈ S, g (.hand π j i) := by
  simp only [real, eval_bind, eval_row, eval_pure, eval_call]
  exact congrArg _ (sum_congr rfl fun i h => if_pos h)
theorem eval_answer (g : Cell n Pl Θ → V) (π S J i θ) (x : V) : eval g (real (.answer π S J i θ x)) = x + taken g π S J i θ := by
  simp only [real, eval_bind, eval_row, eval_pure, eval_call, taken, add_assoc]
  exact congrArg _ (congrArg₂ _ (sum_congr rfl fun i h => if_pos h) (signed_congr fun j h => if_pos h))
/-- The cells that a call reads. -/
def Reads : Call n V Pl Θ → Cell n Pl Θ → Prop
  | .lend π S _ j _, c => ∃ i ∈ S, c = .hand π j i
  | .answer π S J i θ _, c => (∃ j ∈ J, c = .hand π j i) ∨ ∃ j ∈ S.erase i, c = .mask π θ (min i j) (max i j)
theorem only_real (x : Call n V Pl Θ) : Only (Reads x) (real x) := by
  cases x with
  | lend => exact .bind (.row fun i h => .call ⟨i, h, rfl⟩) fun _ => trivial
  | answer =>
    exact .bind (.row fun j h => .call (.inl ⟨j, h, rfl⟩)) fun _ =>
      .bind (.row fun j h => .call (.inr ⟨j, h, rfl⟩)) fun _ => trivial

/-! ## The invariant -/
/-- Neither party of the cell has made the call that reads it first. -/
def Unread (s : State n V Pl Θ) : Cell n Pl Θ → Prop
  | .hand π j _ => (π, j) ∉ s.lent
  | .mask π θ lo hi => (π, lo, θ) ∉ s.said ∧ (π, hi, θ) ∉ s.said
/-- The helpers and the signers that have shown. -/
def lenders (s : State n V Pl Θ) (π : Pl) (J : Finset (Fin n)) : Finset (Fin n) := {j ∈ J | (π, j) ∈ s.lent}
def sayers (s : State n V Pl Θ) (π : Pl) (S : Finset (Fin n)) : Finset (Fin n) := {i ∈ S | ∃ θ, (π, i, θ) ∈ s.said}
omit [AddCommGroup V] in
@[simp] theorem mem_lenders {s : State n V Pl Θ} {π J j} : j ∈ lenders s π J ↔ j ∈ J ∧ (π, j) ∈ s.lent := mem_filter
omit [AddCommGroup V] in
@[simp] theorem mem_sayers {s : State n V Pl Θ} {π S i} : i ∈ sayers s π S ↔ i ∈ S ∧ ∃ θ, (π, i, θ) ∈ s.said := mem_filter
/-- What is owed is the pads that helpers took off, less the pads and masks that signers added under their labels `lab`. -/
def Owes (s : State n V Pl Θ) (g : Cell n Pl Θ → V) : Prop := ∀ π S J (lab : Fin n → Θ), (∀ e ∈ s.sets π, e = (S, J)) →
  (∀ i ∈ S, (∃ θ, (π, i, θ) ∈ s.said) → (π, i, lab i) ∈ s.said) →
  s.owed π = ∑ j ∈ lenders s π J, ∑ i ∈ S, g (.hand π j i) - ∑ i ∈ sayers s π S, taken g π S J i (lab i)
def Inv (s : State n V Pl Θ) (T : Tab fun _ : Cell n Pl Θ => V) : Prop := (∀ c, Unread s c → T c = none) ∧ ∀ g, Fits T g → Owes s g
variable {s : State n V Pl Θ} {x : Call n V Pl Θ} {g : Cell n Pl Θ → V} {T : Tab fun _ : Cell n Pl Θ => V}
theorem unread_after (ok : Ok s x) {z : V} {c : Cell n Pl Θ} (h : Unread (s.after x z) c) : Unread s c ∧ ¬ Reads x c := by
  rcases x with ⟨π, S, J, j, y⟩ | ⟨π, S, J, i, θ, y⟩ <;> rcases c with ⟨π', j', i'⟩ | ⟨π', θ', lo, hi⟩ <;>
    simp only [Unread, State.after, Reads, List.mem_cons, not_or] at h ⊢
  · exact ⟨h.2, fun ⟨_, _, e⟩ => by cases e; exact h.1 rfl⟩
  · exact ⟨h, fun ⟨_, _, e⟩ => by cases e⟩
  · exact ⟨h, fun ⟨j, m, e⟩ => (by cases e; exact h (ok.2.2.2 _ m)), fun ⟨_, _, e⟩ => by cases e⟩
  · refine ⟨⟨h.1.2, h.2.2⟩, fun ⟨_, _, e⟩ => (by cases e), fun ⟨j, _, e⟩ => ?_⟩
    cases e
    rcases le_total i j with l | l
    exacts [h.1.1 (by rw [min_eq_left l]), h.2.1 (by rw [max_eq_left l])]
theorem owes_after (ok : Ok s x) (h : Owes s g) : Owes (s.after x (eval g (real x))) g := by
  intro π' S' J' lab sets named
  generalize hz : eval g (real x) = z at *
  rcases x with ⟨π, S, J, j, y⟩ | ⟨π, S, J, i, θ, y⟩ <;> by_cases c : π' = π
  · subst c
    obtain ⟨rfl, rfl⟩ : S' = S ∧ J' = J := by simpa [State.after, eq_comm] using sets
    have e : lenders (s.after (.lend π' S' J' j y) z) π' J' = insert j (lenders s π' J') := by
      ext k; by_cases c : k = j <;> simp [State.after, c, ok.2.2.1]
    rw [e, sum_insert fun m => ok.2.2.2 (mem_lenders.1 m).2]
    refine (update_self π' (s.owed π' + y - z) s.owed).trans ?_
    rw [h π' S' J' lab ok.1 named, ← hz, eval_lend]
    exact (by intros; abel : ∀ a b c d : V, a - b + c - (c - d) = d + a - b) _ _ _ _
  · have e : lenders (s.after (.lend π S J j y) z) π' J' = lenders s π' J' := by ext k; simp [State.after, c]
    rw [e]
    exact (update_of_ne c ..).trans (h π' S' J' lab (fun e m => sets e ((update_of_ne c ..).trans m)) named)
  · subst c
    obtain ⟨rfl, rfl⟩ : S' = S ∧ J' = J := by simpa [State.after, eq_comm] using sets
    have e : sayers (s.after (.answer π' S' J' i θ y) z) π' S' = insert i (sayers s π' S') := by
      ext k; by_cases c : k = i <;> simp [State.after, c, ok.2.1]
    have l : lab i = θ := by simpa [State.after, ok.2.2.1] using named i ok.2.1 ⟨θ, List.mem_cons_self⟩
    rw [e, sum_insert fun m => (mem_sayers.1 m).2.elim ok.2.2.1, l]
    refine (update_self π' (s.owed π' + y - z) s.owed).trans ?_
    rw [← hz, eval_answer, h π' S' J' lab ok.1 fun k m ⟨θ', u⟩ =>
      (List.mem_cons.1 (named k m ⟨θ', List.mem_cons_of_mem _ u⟩)).resolve_left fun q => by cases q; exact ok.2.2.1 _ u]
    exact (by intros; abel : ∀ a b c d : V, a - b + c - (c + d) = a - (d + b)) _ _ _ _
  · have e : sayers (s.after (.answer π S J i θ y) z) π' S' = sayers s π' S' := by ext k; simp [State.after, c]
    rw [e]
    exact (update_of_ne c ..).trans (h π' S' J' lab (fun e m => sets e ((update_of_ne c ..).trans m))
      (by simpa [State.after, c] using named))
/-- The last signer under one label adds what is owed. -/
theorem owed_last {π S J i θ} {y : V} (ok : Ok s (.answer π S J i θ y)) (all : ∀ j ∈ S.erase i, (π, j, θ) ∈ s.said) (h : Owes s g) :
    taken g π S J i θ = s.owed π := by
  have e : sayers s π S = S.erase i := by
    ext k
    rw [mem_sayers]
    exact ⟨fun ⟨m, θ', u⟩ => mem_erase.2 ⟨fun q => ok.2.2.1 θ' (q ▸ u), m⟩, fun m => ⟨mem_of_mem_erase m, θ, all k m⟩⟩
  rw [h π S J (fun _ => θ) ok.1 fun k m u => all k (e ▸ mem_sayers.2 ⟨m, u⟩), e, lenders, filter_true_of_mem ok.2.2.2,
    eq_sub_iff_add_eq, add_sum_erase S (taken g π S J · θ) ok.2.1]
  simp only [taken, sum_add_distrib]
  rw [sum_signed S fun lo hi => g (.mask π θ lo hi), add_zero, sum_comm]
variable [Fintype V]
theorem inv_after (ok : Ok s x) (h : Inv s T) : Post (fun _ => unif V) (real x) T fun z T₁ => Inv (s.after x z) T₁ :=
  ((only_real x).post T).mono fun _ _ r => ⟨fun c u => (r.1 c (unread_after ok u).2).trans (h.1 c (unread_after ok u).1),
    fun g f => (r.2 g f).1 ▸ owes_after ok (h.2 g (r.2 g f).2)⟩

/-! ## One call, and a whole run -/
/-- Both boxes show values with one distribution. -/
theorem shows (ok : Ok s x) (h : Inv s T) (T' : Tab fun _ : Cell n Pl Θ => V) (F : V → (Tab fun _ : Cell n Pl Θ => V) → ℝ≥0∞) :
    W (fun _ => unif V) (real x) T (fun z _ => F z T') = W (fun _ => unif V) (ideal s x) T' F := by
  rcases x with ⟨π, S, J, j, y⟩ | ⟨π, S, J, i, θ, y⟩
  · obtain ⟨i, hi⟩ := ok.2.1
    rw [ideal, W_sample]
    refine fresh (only_real _) (only_real (.lend π (S.erase i) J j y)) (c := .hand π j i)
      (fun ⟨k, m, e⟩ => by cases e; exact notMem_erase _ _ m) (h.1 _ ok.2.2.2) Equiv.subLeft (fun g => ?_) _
    rw [eval_lend, eval_lend, Equiv.subLeft_apply, sub_sub, sum_erase_add _ _ hi]
  rw [ideal]
  split_ifs with all
  · rw [W_pure]
    refine (W_congr (((only_real _).post T).mono fun z T₁ r => ?_)).trans (W_const _)
    obtain ⟨g, f⟩ := exists_fits T₁
    rw [(r.2 g f).1, eval_answer, owed_last ok all (h.2 g (r.2 g f).2)]
  · obtain ⟨j, hj, no⟩ := by simpa only [not_forall, exists_prop] using all
    have ne := (mem_erase.1 hj).1
    rw [W_sample]
    refine fresh (only_real _) (only_real (.answer π (S.erase j) J i θ y)) (c := .mask π θ (min i j) (max i j)) ?_ (h.1 _ ?_)
      (fun u => if i < j then Equiv.addLeft u else Equiv.subLeft u) (fun g => ?_) _
    · rintro (⟨k, m, e⟩ | ⟨k, m, e⟩)
      · cases e
      · simp only [Cell.mask.injEq, true_and, min_comm i, max_comm i] at e
        exact (mem_erase.1 (mem_erase.1 m).2).1 (eq_of_inf_eq_sup_eq e.1 e.2).symm
    · rcases le_total i j with l | l
      exacts [⟨by rw [min_eq_left l]; exact ok.2.2.1 θ, by rw [max_eq_right l]; exact no⟩,
        ⟨by rw [min_eq_right l]; exact no, by rw [max_eq_left l]; exact ok.2.2.1 θ⟩]
    · rw [eval_answer, eval_answer, taken, taken, signed_erase (mem_erase.1 hj).2]
      rcases lt_or_gt_of_ne ne with l | l
      · simp only [if_pos l, if_neg l.not_gt, Equiv.subLeft_apply]; abel
      · simp only [if_pos l, if_neg l.not_gt, Equiv.coe_addLeft]; abel
/-- The host of the box. -/
def host (b : Bool) (x : Call n V Pl Θ) (s : State n V Pl Θ) : Prog (Cell n Pl Θ) (fun _ => V) (Option V × State n V Pl Θ) :=
  if Ok s x then (fun z => (some z, s.after x z)) <$> (if b then real x else ideal s x) else pure (none, s)
theorem runs {α : Type} (F : α → ℝ≥0∞) (B : Prog (Call n V Pl Θ) (fun _ => Option V) α) (T' : Tab fun _ : Cell n Pl Θ => V) :
    ∀ s T, Inv s T → W (fun _ => unif V) (B.serve (host true) s) T (fun r _ => F r.1) =
      W (fun _ => unif V) (B.serve (host false) s) T' fun r _ => F r.1 := by
  induction B generalizing T' with
  | ret a => intro s T _; rw [Prog.serve, Prog.serve, W_ret, W_ret]
  | draw l k ih => intro s T i; rw [Prog.serve, Prog.serve, W_draw, W_draw]; exact congrArg _ (funext fun b => ih b T' s T i)
  | ask x k ih =>
    intro s T i
    rw [Prog.serve, Prog.serve, ← Prog.bind_eq, ← Prog.bind_eq, W_bind, W_bind, host, host]
    by_cases ok : Ok s x
    · rw [if_pos ok, if_pos ok, W_map, W_map, if_pos rfl, if_neg Bool.false_ne_true, ← shows ok i]
      exact W_congr ((inv_after ok i).mono fun z T₁ i₁ => ih _ T' _ _ i₁)
    · rw [if_neg ok, if_neg ok, W_pure, W_pure]; exact ih _ T' _ _ i
theorem chance_game (b : Bool) (B : Caller fun _ : Call n V Pl Θ => Option V) : (game n V Pl Θ b).chance B =
    (W (fun _ => unif V) ((B ()).serve (host b) ⟨fun _ => none, [], [], 0⟩) (fun _ => none) fun r _ => ind (r.1 = true)).toReal := by
  rw [game, Hop.box, chance_on, ← mean_ind_eq, lazy_eq_lawWith, mean_map, play, pure_bind]
  refine congrArg _ ((W_bind (F := fun a _ => ind (a = true)) _ _).trans ?_)
  simp only [W_pure, decide_true, Bool.and_true]
  rfl
end Sums
theorem onlySums : OnlySums := fun n V Pl Θ _ _ B => by
  rw [Sums.chance_game, Sums.chance_game, Sums.runs (fun b => ind (b = true)) (B ()) (fun _ => none) _ _
    ⟨fun _ _ => rfl, fun g _ π S J lab _ _ => by simp [Sums.lenders, Sums.sayers]⟩]
end HelpedWhiteout
