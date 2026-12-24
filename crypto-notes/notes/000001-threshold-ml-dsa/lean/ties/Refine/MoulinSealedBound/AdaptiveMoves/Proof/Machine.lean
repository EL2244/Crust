import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Plan
import Refine.MoulinSealedBound.Moves.Proof.Wishes
import Refine.MoulinSealedBound.Moves.Proof.TransferStep
import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Values
/-! # The static machine of a process, and shares under whole names -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes (block)
open Moulin.Engine (nth)
variable {G : Setup}

abbrev Wallet (G : Setup) := Moves.Wallet (G.static ∅)
def downHandle (h : Handle G) : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static ∅) := (⟨List.ofFn h.1.cx, h.1.old, h.1.new⟩, h.2)
def downRing (κ : Ring G) : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static ∅) := ⟨fun j => (κ.of j).map downHandle, κ.new⟩
def downNamed (y : Bytes × Record G) : Bytes × MoulinMajority.Sealed.OnBytes.Moves.Record (G.static ∅) := (y.1, y.2.1.down, y.2.2.1, downRing y.2.2.2)
/-- The wallet with the purse b and the first bytes l. -/
def wallet (b : Purse G) (l : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops) : Wallet G := ⟨⟨b.seed, b.pk, b.made⟩, l⟩
/-- The list knows each name of the ring. -/
def Covers (l : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops) (κ : Ring G) : Prop := ∀ j, ∀ h ∈ κ j, (l.lookup (downHandle h).1).isSome
/-- The whole names of stored shares, with no first bytes. -/
def wholes (l : List (Bytes × Record G)) : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops := l.flatMap fun y => univ.toList.filterMap fun j => (y.2.2.2 j).map fun h => ((downHandle h).1, [])
theorem ofFn_block {y : Bytes} (h : y.length = 64) : List.ofFn (block 64 y 0) = y :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun n a b => by
    rw [List.getElem_ofFn]; simp only [block, mul_zero, zero_add]; exact List.getD_eq_getElem _ _ b
theorem block_ofFn (u : Dig) : block 64 (List.ofFn u) 0 = u := List.ofFn_injective (ofFn_block (List.length_ofFn ..))
theorem covers_wholes (l₀ : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops) {l : List (Bytes × Record G)} {y} (m : y ∈ l) : Covers (l₀ ++ wholes l) y.2.2.2 := fun j h e => by
  have : ((downHandle h).1, []) ∈ l₀ ++ wholes l := List.mem_append_right _ (List.mem_flatMap.2 ⟨y, m, List.mem_filterMap.2 ⟨j, by simp, by rw [show y.2.2.2.of j = some h from e]; rfl⟩⟩)
  rcases u : (l₀ ++ wholes l).lookup (downHandle h).1 with _ | _
  · simpa using List.lookup_eq_none_iff.1 u _ this
  · rfl
theorem under_congr {S : MoulinMajority.Setup} {M M' : Moves.Machine S} {b b' κ κ' nm l} (hT : M.T = M'.T) (hX : M.X = M'.X) (hs : M.seeds = M'.seeds) (hi : M.i = M'.i) (hh : M.hedge = M'.hedge)
    (sp : M.spot = M'.spot) (k : (fun j => M.keyAt b j (κ j)) = fun j => M'.keyAt b' j (κ' j)) : M.under b κ nm l = M'.under b' κ' nm l := by
  unfold Moves.Machine.under
  rw [k, sp]
  obtain ⟨T, X, e₁, e₂, s, i, u, h⟩ := M
  obtain ⟨T', X', e₃, e₄, s', i', u', h'⟩ := M'
  dsimp only at hT hX hs hi hh
  subst hT hX hs hi hh
  rfl
namespace Frame
variable (F : Frame G) (parts parts' : List Bytes)
def cx : ℕ → Bytes := Hop.eval F.o (F.T.cohorts F.pk)
/-- The whole hash for a static name, in a process on these parts. -/
def whole (m : MoulinMajority.Sealed.OnBytes.Moves.Made) : Dig := if m.cx.length = 64 then block 64 m.cx 0 else if m.cx = [] ∧ m.old = m.new then block 64 (F.cx m.old) 0 else
  Hop.eval F.o (valueMore F.pk F.cx (.context parts m.old m.new))
/-- The static machine of such a process. -/
def machine : Moves.Machine (G.static ∅) :=
  ⟨old F.T, F.X, fun x => downTable (F.whole parts) F.o (.inr (.inr (.inl x))), fun x => downTable (F.whole parts) F.o (.inr (.inr (.inr x))), F.seeds, F.i, F.spare, F.hedge⟩
theorem octet_eq : (F.machine parts).octet = downTable (F.whole parts) F.o := funext fun z => by rcases z with z | z | z | z <;> rfl
theorem cx_val (ρ) : F.cx ρ = (G.members ρ).min.elim [] fun j => List.ofFn (F.X.fn (MoulinMajority.Sealed.OnBytes.hashIn "cohort" [F.T.bytes F.pk (G.committee j)])) := by
  have v := Hop.eval_each (α := Dig) F.o fun j : Party G => fn (MoulinMajority.Adaptive.Sealed.OnBytes.hashIn "cohort" [F.T.bytes F.pk (G.committee j)])
  rw [cx, Site.cohorts, Hop.eval_map]
  exact congrArg (fun u : Party G → Dig => (G.members ρ).min.elim [] fun j => List.ofFn (u j)) v
theorem cx_eq : (F.machine parts).cx = F.cx := funext fun ρ => by
  have v := Hop.eval_each (α := Dig) (F.machine parts).octet fun j : Party G => MoulinMajority.Sealed.OnBytes.Moves.Making.fn (MoulinMajority.Sealed.OnBytes.hashIn "cohort" [(old F.T).bytes (G := G.static ∅) F.pk (G.committee j)])
  rw [cx_val, Moves.Machine.cx, MoulinMajority.Sealed.OnBytes.Moves.Making.Site.cohorts, Hop.eval_map]
  exact congrArg (fun u : Party G → Dig => (G.members ρ).min.elim [] fun j => List.ofFn (u j)) v
theorem cx_length {ρ} (h : (G.members ρ).Nonempty) : (F.cx ρ).length = 64 := by
  obtain ⟨j, hj⟩ := Finset.min_of_nonempty h
  rw [cx_val, hj]; exact List.length_ofFn ..
theorem name_whole {m : MoulinMajority.Sealed.OnBytes.Moves.Made} (h : m.cx.length = 64) : List.ofFn (F.whole parts m) = m.cx := by rw [whole, if_pos h, ofFn_block h]
theorem name_home (ρ) : F.whole parts ⟨[], ρ, ρ⟩ = block 64 (F.cx ρ) 0 := by rw [whole, if_neg (by simp), if_pos ⟨rfl, rfl⟩]
theorem up_down (h : Handle G) : upHandle (C := ∅) (F.whole parts) (downHandle h) = h := by
  obtain ⟨⟨u, a, b⟩, c⟩ := h
  exact congrArg (fun v => ((⟨v, a, b⟩ : Made), c)) (List.ofFn_injective (F.name_whole parts (List.length_ofFn ..)))
theorem up_downRing (κ : Ring G) : upRing (C := ∅) (F.whole parts) (downRing κ) = κ :=
  congrArg (fun u => (⟨u, κ.new⟩ : Ring G)) (funext fun j => by simp only [downRing, Option.map_map, comp_def, up_down]; exact Option.map_id' ..)
theorem fills_nil : Fills (F.whole parts) G F.cx [] := ⟨fun ρ h => by rw [name_home, ofFn_block (F.cx_length h)], nofun⟩
variable {F parts}
theorem fills_wholes {l} (h : Fills (F.whole parts) G F.cx l) (n : List (Bytes × Record G)) : Fills (F.whole parts) G F.cx (l ++ wholes n) := ⟨h.1, fun x m => by
  rcases List.mem_append.1 m with m | m
  · exact h.2 x m
  obtain ⟨y, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨j, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 m
  exact F.name_whole parts (List.length_ofFn ..)⟩
theorem half_at {l} (h : Fills (F.whole parts) G F.cx l) (k a b) (y : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static ∅)) : (F.machine parts).more l (.half k a b y) =
    fun n : Fin 64 => nth (F.o (.inr (.inl (.prf (List.ofFn k) (MoulinMajority.label "pair") ((upHandle (F.whole parts) y).input a b))))) n := by
  rw [Moves.Machine.more, octet_eq, cx_eq]; exact Same.half_same (o := F.o) (pk := F.pk) h k a b y
theorem key_at {l} (h : Fills (F.whole parts) G F.cx l) (b : Purse G) (j) (y : Option (MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static ∅))) :
    (F.machine parts).keyAt (wallet b l) j y = F.keyAt b j (y.map (upHandle (F.whole parts))) := by
  rcases y with _ | y
  · rfl
  have cut (s : MoulinMajority.Stream) : (fun k : Fin (2 ^ 25) => nth s k) = s := funext fun k => dif_pos k.2
  rw [Moves.Machine.keyAt, show (wallet b l).tops = l from rfl, half_at h, half_at h]
  show _ = joined (fun k : Fin (2 ^ 25) => nth (F.o (.inr (.inl (.prf _ _ _)))) k) (fun k : Fin (2 ^ 25) => nth (F.o (.inr (.inl (.prf _ _ _)))) k)
  rw [cut, cut]; rfl
theorem spot_val (F : Frame G) (parts x) : (F.machine parts).spot x = Same.downSpot x (Hop.eval F.o (F.T.value F.pk x.up)) := by
  rw [Moves.Machine.spot, octet_eq]; exact Same.value_same (ν := F.whole parts) (o := F.o) (pk := F.pk) F.T (fun _ => 0) x
theorem spot_eq (F : Frame G) (parts parts') : (F.machine parts).spot = (F.machine parts').spot := funext fun x => (F.spot_val parts x).trans (F.spot_val parts' x).symm
theorem under_eq {parts' l l' b} (h : Fills (F.whole parts) G F.cx l) (h' : Fills (F.whole parts') G F.cx l') (κ nm s) :
    (F.machine parts').under (wallet b l') (downRing (upRing (F.whole parts) κ)) nm s = (F.machine parts).under (wallet b l) κ nm s := by
  have k (j) : (F.machine parts').keyAt (wallet b l') j (downRing (upRing (F.whole parts) κ) j) = (F.machine parts).keyAt (wallet b l) j (κ j) := by
    rw [key_at h', key_at h]; exact congrArg (fun κ : Ring G => F.keyAt b j (κ j)) (F.up_downRing parts' _)
  exact under_congr rfl rfl rfl rfl rfl (spot_eq F parts' parts) (funext k)
variable (F)
/-- The share x of the code is the record y, at each static machine. -/
def Kept (b : Purse G) (x : MoulinMajority.KeyInfo × committee.Share) (y : Bytes × Record G) : Prop :=
  ∀ parts l, Fills (F.whole parts) G F.cx l → Covers l y.2.2.2 → (F.machine parts).Holds (wallet b l) x (downNamed y)
variable {F}
theorem kept_of {l b x y} (h : Fills (F.whole parts) G F.cx l) (s : (F.machine parts).Holds (wallet b l) x y) : F.Kept b x (y.1, upRecord (F.whole parts) y.2) := fun parts' l' h' c => by
  have u := under_eq (b := b) h h' y.2.2.2 y.1 [(F.i, x.1, y.2.2.1)]
  have good := s.good
  have share := s.share
  rw [show (F.machine parts).i = F.i from rfl, ← u] at good share
  refine ⟨s.key, s.named, s.points, fun j z e => ?_, good, fun j n => ?_, share⟩
  · obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 e'
    exact ⟨(s.owns j v ev).1, fun _ => c j _ e'⟩
  · exact congrArg (fun o => Option.map downHandle (Option.map (upHandle (F.whole parts)) o)) (s.inside j n)
end Frame
end Refine.MoulinSealedBound.AdaptiveMoves
