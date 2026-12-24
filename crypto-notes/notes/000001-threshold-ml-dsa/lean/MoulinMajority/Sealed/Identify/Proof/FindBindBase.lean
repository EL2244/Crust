import MoulinMajority.Sealed.Identify.Proof.FindPlan
import MoulinMajority.Sealed.Proof.World
import MoulinMajority.Sealed.Proof.CountsStep
import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
import Common.Hops.Proof.HiddenRelay
/-! # One cell for each hash that binds -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Binding
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev Ctx (G : Setup) := (Dig × Party G × Fin 64) ⊕ Dig × Party G × Party G
abbrev Wide (G : Setup) : Oracle G ⊕ Ctx G → Type := Two (Oracle.Ans G) fun _ : Ctx G => (_ : Dig) → Bind
abbrev Long (G : Setup) : Oracle G ⊕ (_ : Ctx G) × Dig → Type := Two (Oracle.Ans G) fun _ => Bind
section
variable {O Y W U : Type} {VO : O → Type} [Fintype W] [Fintype U] [Nonempty U] (ν : (z : O) → PMF (VO z))
def wideOf : (z : O ⊕ Y) → PMF (Two VO (fun _ : Y => (_ : W) → U) z) := laws ν fun _ => unif _
theorem wide_keep (p : Prog (O ⊕ (_ : Y) × W) (Two VO fun _ => U) β) :
    lazy (wideOf ν) (p.via (curried (W := fun _ => W) (U := fun _ _ => U))) (fun _ => none) = lazy (laws ν fun _ => unif U) p fun _ => none :=
  tools.tables.2.1 O Y β VO ν (fun _ => W) (fun _ _ => U) p
theorem wide_rare [Nonempty W] (y : Y) : (wideOf (W := W) (U := U) ν (.inr y)).toOuterMeasure {f | ¬ Injective f} ≤
    .ofReal (Fintype.card W ^ 2 / (2 * Fintype.card U)) := by
  refine le_trans (le_of_eq ?_) (Key.clash (H := W) (N := U))
  rw [PMF.toOuterMeasure_apply, avg]
  refine tsum_congr fun f => ?_
  by_cases e : Injective f <;> simp [Set.indicator, indB, e, wideOf, laws]
end
def wideLaw (G : Setup) : (z : Oracle G ⊕ Ctx G) → PMF (Wide G z) := wideOf (Oracle.law G)
def spot : Oracle G → Oracle G ⊕ (_ : Ctx G) × Dig
  | .inr (.bindSeed u n i c) => .inr ⟨.inl (n, i, c), u⟩
  | .inr (.bindKey u r p) => .inr ⟨.inr (r, p), u⟩
  | z => .inl z
def back : (z : Oracle G) → Long G (spot z) → Oracle.Ans G z
  | .inl _ => id
  | .inr (.hash _) => id | .inr (.keyed ..) => id | .inr (.draw ..) => id | .inr (.nonce ..) => id | .inr (.secret ..) => id
  | .inr (.seeds ..) => id | .inr (.streams ..) => id | .inr (.bindKey ..) => id | .inr (.bindSeed ..) => id | .inr (.dither ..) => id
  | .inr (.markHash ..) => id | .inr (.cover ..) => id
def route (z : Oracle G) : Prog (Oracle G ⊕ Ctx G) (Wide G) (Oracle.Ans G z) :=
  (back z <$> call (spot z) : Prog _ (Long G) _).via (curried (W := fun _ => Dig) (U := fun _ _ => Bind))
theorem spot_inj : Injective (spot (G := G)) := by
  have : LeftInverse (fun | .inl z => z | .inr ⟨.inl (n, i, c), u⟩ => .inr (.bindSeed u n i c) | .inr ⟨.inr (r, p), u⟩ => .inr (.bindKey u r p))
      (spot (G := G)) := by
    rintro (z | x); · rfl
    cases x <;> rfl
  exact this.injective
theorem via_via' {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) : (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
theorem keep (p : Prog (Oracle G) (Oracle.Ans G) Bool) : lazy (wideLaw G) (p.via route) (fun _ => none) = lazy (Oracle.law G) p fun _ => none := by
  unfold route
  rw [← via_via', wideLaw]
  refine (wide_keep _ _).trans (tools.tables.1 _ _ Bool _ (Long G) (Oracle.law G) (laws (Oracle.law G) fun _ => unif Bind) spot back p spot_inj ?_)
  rintro (z | x); · exact PMF.map_id _
  cases x <;> exact PMF.map_id _
/-- The table that the route reads. -/
def tab (g : (z : Oracle G ⊕ Ctx G) → Wide G z) (z : Oracle G) : Oracle.Ans G z := back z (match spot z with | .inl y => g (.inl y) | .inr c => g (.inr c.1) c.2)
theorem fixed_route (g) (p : Prog (Oracle G) (Oracle.Ans G) α) : fixed g (p.via route) = fixed (tab g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z k ih =>
    refine Eq.trans ?_ (ih (tab g z))
    rcases z with z | x; · rfl
    cases x <;> rfl
theorem countable_wide : ∀ z, Countable (Wide G z) := fun z => by
  rcases z with z | z
  · exact countable_oracle z
  · exact Finite.to_countable

/-! ## Reading at a table -/
abbrev Tbl (G : Setup) := (z : Oracle G) → Oracle.Ans G z
def Only (o : Tbl G) (p : Reading G α) (P : α → Prop) : Prop := ∀ a ∈ (fixed o p).support, P a
variable {o : Tbl G}
theorem Only.ret {a : α} {P : α → Prop} (h : P a) : Only o (pure a) P := fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ h
theorem Only.bind {p : Reading G α} {f : α → Reading G β} {P : α → Prop} {T : β → Prop} (h : Only o p P) (h' : ∀ a, P a → Only o (f a) T) :
    Only o (p >>= f) T := fun b m => by
  rw [Hop.fixed_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨a, ma, mb⟩ := m; exact h' a (h a ma) b mb
theorem Only.map {p : Reading G α} {f : α → β} {T : β → Prop} (h : Only o p fun a => T (f a)) : Only o (f <$> p) T :=
  Only.bind (f := fun a => pure (f a)) h fun _ => .ret
theorem Only.each {n : ℕ} {f : Fin n → Reading G α} {P : Fin n → α → Prop} (h : ∀ i, Only o (f i) (P i)) :
    Only o (Common.each n f) fun y => ∀ i, P i (y i) := by
  induction n with
  | zero => exact .ret fun i => i.elim0
  | succ n ih => exact (h 0).bind fun _ a => (ih fun i => h i.succ).bind fun _ b => .ret fun i => by refine Fin.cases a (fun j => b j) i
theorem Only.mapM {γ : Type} {f : γ → Reading G α} {P : α → Prop} {l : List γ} (h : ∀ x ∈ l, Only o (f x) P) : Only o (l.mapM f) fun y => ∀ a ∈ y, P a := by
  induction l with
  | nil => exact .ret nofun
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x (.head _)).bind fun _ a => (ih fun y m => h y (.tail _ m)).bind fun _ b => .ret (List.forall_mem_cons.2 ⟨a, b⟩)
theorem only_at (x : Point G) : Only o (at' x) (· = o (.inr x)) := fun _ m => (PMF.mem_support_pure_iff ..).1 m
theorem only_one {f : Dig → Reading G Bind} {u : Dig → Bind} (h : ∀ x, Only o (f x) (· = u x)) (i : Injective u) : Only o (oneToOne f) id :=
  Only.map (fun y m a b e => (Fintype.equivFin Dig).symm.injective (i (by
    have := Only.each (fun k => h ((Fintype.equivFin Dig).symm k)) y m
    rw [← this a, ← this b, e])))
/-- The cells of a batch. -/
def cells (t : Task G) (nonces : Party G → Dig) (rid : Dig) : List (Ctx G) := t.parties.toList.flatMap fun i =>
  (places t i).map (fun k => .inl (nonces i, i, k)) ++ (partners t i).map fun j => .inr (rid, pairOf i j)
theorem only_binds {g} (d : Shown G) (h : ∀ x ∈ cells d.t d.h.nonces d.h.rid, Injective (g (.inr x))) : Only (tab g) d.binds id := by
  refine Only.map fun y m => Only.each (P := fun _ => id) (fun i => ?_) y m
  split_ifs with hi
  swap; · exact .ret trivial
  have m (x) (e) := h x (List.mem_flatMap.2 ⟨i, mem_toList.2 hi, e⟩)
  refine (Only.mapM (P := id) fun k hk => only_one (fun u => only_at (.bindSeed u _ i k)) (m _ (List.mem_append_left _ (List.mem_map_of_mem hk)))).bind fun a ha => ?_
  exact (Only.mapM (P := id) fun j hj => only_one (fun u => only_at (.bindKey u _ (pairOf i j))) (m _ (List.mem_append_right _ (List.mem_map_of_mem hj)))).bind fun b hb => .ret ⟨ha, hb⟩
theorem cells_le (hG : G.Ok) {t : Task G} (ht : t.Ok) (nonces rid) : (cells t nonces rid).length ≤ 128 * 192 := by
  rw [cells, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 192 fun x m => ?_).trans ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    have := places_le t i; have := partners_le hG ht i
    simp only [List.length_append, List.length_map]; omega
  · rw [List.length_map, length_toList, smul_eq_mul]; exact Nat.mul_le_mul_right _ (parties_le hG ht)
end MoulinMajority.Sealed.Identify.Binding
