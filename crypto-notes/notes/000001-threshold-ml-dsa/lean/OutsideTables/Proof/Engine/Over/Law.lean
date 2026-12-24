import OutsideTables.Proof.Engine.Over.Plan
import MoulinTables.Proof.Engine.LawTouch

/-! # A uniform hidden stream gives the items of the vault, beside a uniform stream of the copy -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores.Circuits
open scoped ENNReal
namespace Laws

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {β : Type}
/-! ## Sums of pieces -/
variable (C') in
/-- The streams with the hidden one put in. -/
def put' (k : F.Streams) (a : F.Sources × F.Values) : F.Streams := fun U => if U = C' then a else k U
theorem pick_eq (k : F.Streams) (a) : Setting.pick (G := F.setting C C') a k = put' C' k a := funext fun U => by unfold Setting.pick put'; congr
variable (C') in
/-- The sum of the known pieces. -/
def rest' [AddCommMonoid β] (k : F.Streams) (g : F.Sources → β) : β := ∑ U with U ≠ C', g (k U).1
variable (k : F.Streams)
theorem sum_put [AddCommMonoid β] (a) (g : F.Sources → β) : ∑ U, g (put' C' k a U).1 = g a.1 + rest' C' k g := by
  rw [← add_sum_erase _ _ (mem_univ C'), rest', ← filter_ne']
  exact congrArg₂ _ (by rw [put', if_pos rfl]) (sum_congr rfl fun U hU => by rw [put', if_neg (mem_filter.1 hU).2])
theorem rest_put [AddCommMonoid β] (a) (g : F.Sources → β) : ∑ U with U ≠ C', g (put' C' k a U).1 = rest' C' k g :=
  sum_congr rfl fun U hU => by rw [put', if_neg (mem_filter.1 hU).2]
theorem put_self (a) : put' C' k a C' = a := if_pos rfl
theorem put_known (a a') (U) (h : U ≠ C') : put' C' k a U = put' C' k a' U := by simp only [put', if_neg h]
theorem spread_congr [Zero β] {g g' : Sets p.Helper p.h → β} (h : ∀ U, U ≠ C' → g U = g' U) : spread (C' := C') g = spread (C' := C') g' := by
  funext i; unfold spread; split_ifs
  · exact h _ ((Fintype.equivFin {U // U ≠ C'}).symm _).2
  · rfl
theorem card_known (ok : F.Ok) : Fintype.card {U : Sets p.Helper p.h // U ≠ C'} = p.seeds := by
  have c : Fintype.card (Sets p.Helper p.h) = p.seeds + 1 := by rw [Fintype.card_finset_len, Fintype.card_fin, ok.seeds]
  rw [Fintype.card_subtype_compl, c, Fintype.card_subtype_eq]; rfl
variable (C') in
/-- The known sets, in order. -/
def order (ok : F.Ok) : Fin p.seeds ≃ {U : Sets p.Helper p.h // U ≠ C'} :=
  (finCongr (card_known ok).symm).trans (Fintype.equivFin _).symm
theorem spread_eq [Zero β] (ok : F.Ok) (g : Sets p.Helper p.h → β) (i) : spread (C' := C') g i = g (order C' ok i).1 := by
  rw [spread, dif_pos ((card_known (C' := C') ok).symm ▸ i.2)]; rfl
theorem gather_eq [Zero β] (ok : F.Ok) (g : Fin p.seeds → β) {U} (h : U ≠ C') : gather (C' := C') g U = g ((order C' ok).symm ⟨U, h⟩) := by
  have lt : (Fintype.equivFin {U // U ≠ C'} ⟨U, h⟩).val < p.seeds := (card_known (C' := C') ok) ▸ (Fintype.equivFin {U // U ≠ C'} ⟨U, h⟩).2
  rw [gather, dif_pos h]; dsimp only; rw [dif_pos lt]; rfl
theorem spread_gather [Zero β] (ok : F.Ok) (g : Fin p.seeds → β) : spread (C' := C') (gather (C' := C') g) = g := by
  funext i; rw [spread_eq ok, gather_eq ok g (order C' ok i).2]; simp
theorem gather_spread [Zero β] (ok : F.Ok) (g : Sets p.Helper p.h → β) {U} (h : U ≠ C') : gather (C' := C') (spread (C' := C') g) U = g U := by
  rw [gather_eq ok _ h, spread_eq ok]; simp
theorem sum_known [AddCommMonoid β] (ok : F.Ok) (g : Sets p.Helper p.h → β) : ∑ i, g (order C' ok i).1 = ∑ U with U ≠ C', g U := by
  rw [Equiv.sum_comp (order C' ok) fun U => g U.1]
  exact (sum_subtype _ (by simp) g).symm

/-! ## The values under squares and the drawn bits -/
theorem root_put (a r) : rootOf (put' C' k a) r = a.1.root r + rest' C' k (·.root r) := sum_put k a (·.root r)
theorem coin_put (a i) : coinBits (put' C' k a) i = a.1.coin i + rest' C' k (·.coin i) := sum_put k a (·.coin i)
/-- Two families of streams with the same sums of roots and of drawn bits. -/
structure Alike (t t' : F.Streams) : Prop where
  (root : rootOf t = rootOf t') (wide : wideBits t = wideBits t') (narrow : narrowBits t = narrowBits t') (coin : coinBits t = coinBits t')
theorem alike (υ : F.Rounds) {a a' : F.Sources × F.Values} (h₁ : a.1.root = a'.1.root) (h₂ : a.1.wide = a'.1.wide) (h₃ : a.1.narrow = a'.1.narrow)
    (h₄ : a.1.coin = a'.1.coin) : Alike (put' C' (withRounds k υ) a) (put' C' k a') := by
  have r : rootOf (put' C' (withRounds k υ) a) = rootOf (put' C' k a') := funext fun r => by rw [root_put, root_put, h₁]; rfl
  refine ⟨r, ?_, ?_, funext fun i => by rw [coin_put, coin_put, h₄]; rfl⟩
  · funext i e b
    cases b with
    | none => simp only [wideBits, r]
    | some b => simp only [wideBits]; rw [sum_put _ a (·.wide i e b), sum_put k a' (·.wide i e b), h₂]; rfl
  · funext i e b
    cases b with
    | none => simp only [narrowBits, r]
    | some b => simp only [narrowBits]; rw [sum_put _ a (·.narrow i e b), sum_put k a' (·.narrow i e b), h₃]; rfl
theorem Alike.lifted {t t' : F.Streams} (h : Alike t t') : liftedBit t = liftedBit t' := by
  funext l; cases l <;> simp only [liftedBit, h.wide, h.narrow, h.coin]

/-! ## The exchange -/
variable (F) in
/-- The fresh secrets of a nonce, of a kit and of all items. -/
abbrev ForNonce := (Fin (5 * 256) → Option (Fin F.wide.drawn) → Bit) × (Fin (6 * 256) → Option (Fin F.narrow.drawn) → Bit) × (Fin 256 → Short) × Vec 5 Fq
variable (F) in
abbrev ForKit := (Fin p.seeds → Fp) × (Fp × Fp) × (Fin F.kit.drawn → Bit) × Dial
variable (F) in
abbrev Fresh := (F.Index → ForNonce F) × (F.Index → ForKit F)
instance : Fintype (ForNonce F) := inferInstance
instance : Fintype (ForKit F) := inferInstance
instance : Fintype (F.Index → ForNonce F) := inferInstance
instance : Fintype (F.Index → ForKit F) := inferInstance
instance : Fintype (Fresh F) := inferInstance
variable (F) in
abbrev Old := (F.Sources × F.Values) × F.Rounds
/-- The lifted bits that fresh secrets give. -/
def freshBit (w : Fresh F) : F.Lifted → Bit
  | .wide a i b => (F.wide.out b).value () (F.wide.gates.wires () ((w.1 a).1 i))
  | .narrow a i b => (F.narrow.out b).value () (F.narrow.gates.wires () ((w.1 a).2.1 i))
  | .low a b => (F.kit.low b).value () (F.kit.toss.wires () (w.2 a).2.2.1)
/-- The parities after the exchange. -/
def wanted (t : F.Streams) (w : Fresh F) : F.Root → Bit
  | .mask l => parity (rootOf t (.mask l)) + liftedBit t l + freshBit w l
  | .sign a (.inl i) => (w.1 a).1 i none
  | .sign a (.inr i) => (w.1 a).2.1 i none
  | .cell a b => bitAt (w.2 a).2.2.2.val b
variable (C')
/-- The stream takes the fresh secrets, and keeps its squares and its replies at the lifted bits. -/
def swap (z : Old F × Fresh F) : Old F × Fresh F :=
  let h := z.1.1.1; let t := put' C' k z.1.1; let w := z.2
  ((({ h with
      root := fun r => turn (parity (rootOf t r) + wanted t w r) (rootOf t r) - rest' C' k (·.root r)
      wide := fun a i b => (w.1 a).1 i (some b) - rest' C' k (·.wide a i b)
      narrow := fun a i b => (w.1 a).2.1 i (some b) - rest' C' k (·.narrow a i b)
      coin := fun a => (w.2 a).2.2.1 - rest' C' k (·.coin a)
      r := fun a => (w.1 a).2.2.1, mask := fun a => (w.2 a).2.1.1, round := fun a => (w.2 a).2.1.2 }, z.1.1.2),
    fun U a => if U = C' then z.1.2 U a else gather (C' := C') (w.2 a).1 U),
  fun a => (wideBits t a, narrowBits t a, h.r a, (w.1 a).2.2.2),
  fun a => (spread (C' := C') fun U => z.1.2 U a, (h.mask a, h.round a), coinBits t a, (number fun b => parity (rootOf t (.cell a b)) : ℕ)))
variable (z : Old F × Fresh F)
theorem swap_root (r) : rootOf (put' C' k (swap C' k z).1.1) r =
    turn (parity (rootOf (put' C' k z.1.1) r) + wanted (put' C' k z.1.1) z.2 r) (rootOf (put' C' k z.1.1) r) := by
  rw [root_put]; exact sub_add_cancel ..
theorem swap_parity (r) : parity (rootOf (put' C' k (swap C' k z).1.1) r) = wanted (put' C' k z.1.1) z.2 r := by
  have two : ∀ x y : Bit, x + (x + y) = y := by decide
  rw [swap_root, parity_turn]; exact two ..
theorem swap_wide (a) : wideBits (put' C' k (swap C' k z).1.1) a = (z.2.1 a).1 := by
  funext i b
  cases b with
  | none => exact swap_parity C' k z _
  | some b => exact (sum_put k _ (·.wide a i b)).trans (sub_add_cancel ..)
theorem swap_narrow (a) : narrowBits (put' C' k (swap C' k z).1.1) a = (z.2.1 a).2.1 := by
  funext i b
  cases b with
  | none => exact swap_parity C' k z _
  | some b => exact (sum_put k _ (·.narrow a i b)).trans (sub_add_cancel ..)
theorem swap_coin (a) : coinBits (put' C' k (swap C' k z).1.1) a = (z.2.2 a).2.2.1 := (coin_put k _ a).trans (sub_add_cancel ..)
theorem swap_lifted : liftedBit (put' C' k (swap C' k z).1.1) = freshBit z.2 := by
  funext l; cases l <;> simp only [liftedBit, freshBit, swap_wide, swap_narrow, swap_coin]
theorem swap_fresh : freshBit (swap C' k z).2 = liftedBit (put' C' k z.1.1) := by
  funext l; cases l <;> rfl
theorem swap_number (a) : ((number fun b => parity (rootOf (put' C' k (swap C' k z).1.1) (.cell a b)) : ℕ) : Dial) = (z.2.2 a).2.2.2 := by
  simp only [swap_parity, wanted]
  rw [number_bitAt (ZMod.val_lt _), ZMod.natCast_zmod_val]
theorem swap_back (r) : wanted (put' C' k (swap C' k z).1.1) (swap C' k z).2 r = parity (rootOf (put' C' k z.1.1) r) := by
  rcases r with l | ⟨a, i | i⟩ | ⟨a, b⟩
  · have two : ∀ x y z : Bit, x + y + z + z + y = x := by decide
    rw [wanted, swap_parity, swap_lifted, swap_fresh, wanted]; exact two ..
  · rfl
  · rfl
  · show bitAt (((number fun b => parity (rootOf (put' C' k z.1.1) (.cell a b)) : ℕ) : Dial)).val b = _
    rw [ZMod.val_cast_of_lt (number_lt _), bitAt_number]
theorem swap_swap (ok : F.Ok) : Involutive (swap C' k) := by
  rintro ⟨⟨⟨h, m⟩, υ⟩, w⟩
  set z : Old F × Fresh F := (((h, m), υ), w)
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
  · have e₁ : (swap C' k (swap C' k z)).1.1.1.root = h.root := by
      funext r
      refine sub_eq_of_eq_add (Eq.trans ?_ (root_put k (h, m) r))
      rw [swap_back, swap_parity, swap_root, add_comm (wanted _ _ _)]
      exact turn_turn ..
    have e₂ : (swap C' k (swap C' k z)).1.1.1.wide = h.wide := by
      funext a i b; exact sub_eq_of_eq_add (sum_put k (h, m) (·.wide a i b))
    have e₃ : (swap C' k (swap C' k z)).1.1.1.narrow = h.narrow := by
      funext a i b; exact sub_eq_of_eq_add (sum_put k (h, m) (·.narrow a i b))
    have e₄ : (swap C' k (swap C' k z)).1.1.1.coin = h.coin := by
      funext a; exact sub_eq_of_eq_add (coin_put k (h, m) a)
    show Sources.mk (swap C' k (swap C' k z)).1.1.1.root (swap C' k (swap C' k z)).1.1.1.wide (swap C' k (swap C' k z)).1.1.1.narrow
      (swap C' k (swap C' k z)).1.1.1.coin _ _ _ _ _ = h
    rw [e₁, e₂, e₃, e₄]; rfl
  · funext U a
    show (if U = C' then (if U = C' then υ U a else _) else gather (C' := C') (spread (C' := C') fun U => υ U a) U) = υ U a
    split_ifs with c
    · rfl
    · exact gather_spread ok _ c
  · exact Prod.ext (swap_wide C' k z a) (Prod.ext (swap_narrow C' k z a) rfl)
  · refine Prod.ext ?_ (Prod.ext rfl (Prod.ext (swap_coin C' k z a) (swap_number C' k z a)))
    exact (spread_congr (C' := C') (g := fun U => (swap C' k z).1.2 U a) (g' := gather (C' := C') (w.2 a).1) fun U c => if_neg c).trans
      (spread_gather ok _)
end Laws

end OutsideTables.Run
