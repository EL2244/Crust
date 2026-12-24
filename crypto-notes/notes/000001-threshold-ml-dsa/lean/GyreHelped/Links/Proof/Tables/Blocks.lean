import GyreHelped.Links.Proof.Steps
import GyreHelped.Links.Proof.Tables.General
/-! # The cells of game A as parts of one table and of blocks of pads -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- The table `ω` as one cell, beside the deep tables. -/
abbrev Whole (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := Unit ⊕ Deep p L κ
abbrev Whole.Out : Whole p L κ → Type := Two (fun _ => Table p L) Deep.Out
def Whole.law : (x : Whole p L κ) → PMF x.Out | .inl _ => unif (Table p L) | .inr x => x.law
def blockOf : Far p L κ → Whole p L κ
  | .inl x => .inr (.inl x)
  | .inr (.slot ..) | .inr (.key ..) | .inr (.blind ..) => .inl ()
  | .inr (.coin x) => .inr (.inr (.coin x))
  | .inr (.g x) => .inr (.inr (.g x))
  | .inr (.stream lab g a j) => .inr (.inr (.stream lab g a j))
  | .inr (.pad1 d ..) => .inr (.inr (.pads1 d))
  | .inr (.pad2 d ..) => .inr (.inr (.pads2 d))
  | .inr (.pad3 d ..) => .inr (.inr (.pads3 d))
  | .inr (.draw d j) => .inr (.inr (.draw d j))
def partOf : (x : Far p L κ) → (blockOf x).Out → x.Out
  | .inl _, v => v
  | .inr (.slot r d k a b), ω => fun x => ω.1 (r, d, k, a, b, x)
  | .inr (.key r i), ω => Table.key ω r i
  | .inr (.blind r a), ω => Table.blind ω r a
  | .inr (.coin _), v | .inr (.g _), v | .inr (.stream ..), v | .inr (.draw ..), v => v
  | .inr (.pad1 _ i j), v | .inr (.pad2 _ i j), v | .inr (.pad3 _ i j), v => v (i, j)
def putSlot (r : Run p) (d : Dealing p) (k : Fin 8) (a b : Role p) (ω : Table p L) (v : Fin p.len → Fq) : Table p L :=
  (fun s => if s.1 = r ∧ s.2.1 = d ∧ s.2.2.1 = k ∧ s.2.2.2.1 = a ∧ s.2.2.2.2.1 = b then v s.2.2.2.2.2 else ω.1 s, ω.2)
def putKey (r : Run p) (i : Fin p.N) (ω : Table p L) (v : Fin L.ℓ → L.F) : Table p L :=
  (ω.1, fun s => if s.1 = r ∧ s.2.1 = i then v s.2.2 else ω.2.1 s, ω.2.2)
def putBlind (r : Run p) (a : Fin p.M) (ω : Table p L) (v : Ext Fq) : Table p L :=
  (ω.1, ω.2.1, fun s => if s.1 = r ∧ s.2.1 = a then v s.2.2 else ω.2.2 s)
def putOf : (x : Far p L κ) → (blockOf x).Out → x.Out → (blockOf x).Out
  | .inl _, _, a => a
  | .inr (.slot r d k a b), ω, v => putSlot r d k a b ω v
  | .inr (.key r i), ω, v => putKey r i ω v
  | .inr (.blind r a), ω, v => putBlind r a ω v
  | .inr (.coin _), _, a | .inr (.g _), _, a | .inr (.stream ..), _, a | .inr (.draw ..), _, a => a
  | .inr (.pad1 _ i j), v, a | .inr (.pad2 _ i j), v, a | .inr (.pad3 _ i j), v, a => update v (i, j) a

theorem mean_update_unif {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [Nonempty U] [Fintype (I → U)] (i : I)
    (g : (I → U) → ℝ≥0∞) : mean (unif (I → U)) g = mean (unif U) fun a => mean (unif (I → U)) fun v => g (update v i a) :=
  mean_lens (fun v => v i) (fun v a => update v i a) (by simp) (by simp) (by simp) g
theorem partOf_put (z : Far p L κ) (v a) : partOf z (putOf z v a) = a := by
  rcases z with z | z
  · rfl
  cases z <;> first | rfl | exact update_self _ _ _ | skip
  · funext x; simp [partOf, putOf, putSlot]
  · funext x; simp [partOf, putOf, putKey, Table.key]
  · funext x; simp [partOf, putOf, putBlind, Table.blind]
theorem partOf_other (z y : Far p L κ) (h : blockOf y = blockOf z) (v a) (ne : y ≠ z) :
    partOf y (cast (congrArg Whole.Out h.symm) (putOf z v a)) = partOf y (cast (congrArg Whole.Out h.symm) v) := by
  rcases z with z | z <;> rcases y with y | y
  · simp only [blockOf, Sum.inr.injEq, Sum.inl.injEq] at h; exact absurd (congrArg _ h) ne
  · cases y <;> simp [blockOf] at h
  · cases z <;> simp [blockOf] at h
  · cases z <;> cases y <;> simp only [blockOf, Sum.inr.injEq, reduceCtorEq, Block.coin.injEq, Block.g.injEq, Block.stream.injEq,
      Block.pads1.injEq, Block.pads2.injEq, Block.pads3.injEq, Block.draw.injEq] at h
    all_goals first
      | rfl
      | (subst h; exact absurd rfl ne)
      | (obtain ⟨rfl, rfl⟩ := h; exact absurd rfl ne)
      | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact absurd rfl ne)
      | (subst h; exact update_of_ne (fun e => ne (by cases e; rfl)) _ _)
      | (funext x; exact if_neg fun e => ne (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl))
      | (funext x; exact if_neg fun e => ne (by obtain ⟨rfl, rfl⟩ := e; rfl))
theorem putOf_law (z : Far p L κ) (g : (blockOf z).Out → ℝ≥0∞) :
    mean (blockOf z).law g = mean z.law fun a => mean (blockOf z).law fun v => g (putOf z v a) := by
  rcases z with z | z
  · exact congrArg _ (funext fun a => (mean_const _ _).symm)
  cases z
  case slot r d k a b =>
    refine mean_lens (Ω := Table p L) (U := Fin p.len → Fq) (partOf (κ := κ) (.inr (.slot r d k a b))) (putSlot r d k a b) (partOf_put (κ := κ) (.inr (.slot r d k a b)))
      (fun v => ?_) (fun v x y => ?_) g
    · refine Prod.ext (funext fun s => ?_) rfl
      simp only [putSlot, partOf]; split
      · next e => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
      · rfl
    · refine Prod.ext (funext fun s => ?_) rfl
      simp only [putSlot]; split <;> rfl
  case key r i =>
    refine mean_lens (Ω := Table p L) (U := Fin L.ℓ → L.F) (partOf (κ := κ) (.inr (.key r i))) (putKey r i) (partOf_put (κ := κ) (.inr (.key r i)))
      (fun v => ?_) (fun v x y => ?_) g
    · refine Prod.ext rfl (Prod.ext (funext fun s => ?_) rfl)
      simp only [putKey, partOf]; split
      · next e => obtain ⟨rfl, rfl⟩ := e; rfl
      · rfl
    · refine Prod.ext rfl (Prod.ext (funext fun s => ?_) rfl)
      simp only [putKey]; split <;> rfl
  case blind r a =>
    refine mean_lens (Ω := Table p L) (U := Ext Fq) (partOf (κ := κ) (.inr (.blind r a))) (putBlind r a) (partOf_put (κ := κ) (.inr (.blind r a)))
      (fun v => ?_) (fun v x y => ?_) g
    · refine Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))
      simp only [putBlind, partOf]; split
      · next e => obtain ⟨rfl, rfl⟩ := e; rfl
      · rfl
    · refine Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))
      simp only [putBlind]; split <;> rfl
  case pad1 d i j => exact mean_update_unif (i, j) g
  case pad2 d i j => exact mean_update_unif (i, j) g
  case pad3 d i j => exact mean_update_unif (i, j) g
  all_goals exact congrArg _ (funext fun a => (mean_const _ _).symm)
/-- The cells of game A, as parts. -/
def farSplit : Split (Far.law (p := p) (L := L) (κ := κ)) (Whole.law (p := p) (L := L) (κ := κ)) := ⟨blockOf, partOf, putOf, partOf_put, partOf_other, putOf_law⟩

theorem blocks : Blocks := fun p L κ α c => by
  rw [farSplit.lazy_eq c, lazy_eager]
  refine congrArg (PMF.bind _) (funext fun ω => ?_)
  rw [via_via]
  congr 2
  funext z
  rcases z with z | z
  · rfl
  · cases z <;> rfl
end GyreHelped.Links
