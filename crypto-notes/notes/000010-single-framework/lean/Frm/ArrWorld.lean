import Frm.ArrTest
import Frm.ArrPick
import Frm.GatFin
import Frm.DlMacInst
namespace Frm.Arr
open Skel Skel.Dist Comp Classical Lean.Grind
variable {K X O In : Type} {a : Arr}

def first (N k : Nat) : List (Fin N) := (List.finRange N).take k
theorem first_nodup (N k : Nat) : (first N k).Nodup := (List.nodup_finRange N).sublist (List.take_sublist _ _)
theorem first_length {N k : Nat} (h : k ≤ N) : (first N k).length = k := by simp [first, h]
theorem first_sub {N k l : Nat} (h : k ≤ l) : first N k ⊆ first N l := List.take_subset_take_left _ h
/-- The first f parties are corrupt and the last e can be reset. -/
def fullWorld (a : Arr) : World a :=
  ⟨first a.N a.f, (List.finRange a.N).reverse.take a.e, List.length_take_le _ _, List.length_take_le _ _⟩
/-- **Each valid configuration has a world with f corrupt and e resettable parties**, and an allowed set W among n_h holders H
that contains the corrupt parties. -/
theorem world_exists (hv : a.valid = true) : ∃ (w : World a) (H W : List (Fin a.N)), w.bad.Nodup ∧ w.bad.length = a.f ∧ w.res.Nodup ∧
    w.res.length = a.e ∧ H.length = a.m ∧ Among a H W ∧ Big a W ∧ w.bad ⊆ W := by
  have n := (Arr.defined hv).numbers
  exact ⟨fullWorld a, first a.N a.m, first a.N a.T, first_nodup _ _, first_length (by omega),
    ((List.reverse_perm _).nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist _ _), by simp [fullWorld]; omega, first_length (by omega),
    ⟨first_sub (by omega), first_nodup _ _, Nat.le_of_eq (first_length (by omega))⟩,
    ⟨first_nodup _ _, Nat.le_of_eq (first_length (by omega)).symm⟩, first_sub (by omega)⟩
/-- Each allowed set holds a quorum, and under the flag output its honest members are one. -/
theorem quorum_exists (hv : a.valid = true) {v : Nat} (hq : a.form = .quorum v) (w : World a) {W} (h : Big a W) :
    Quo.atLeast v W W ∧ (a.output = true → Quo.atLeast v W (W.filter fun i => !cor a w i)) := by
  have r := ((valid_split a).1 hv).2.2.2.2.2
  rw [hq] at r
  have c := honest_count (p := cor a w) (l := w.bad) h.1 fun _ k => of_decide_eq_true k
  have := w.few; have := h.2
  exact ⟨⟨h.1, fun _ x => x, by omega⟩, fun o => ⟨h.1.filter _, fun _ x => (List.mem_filter.1 x).1, by have := r.2 o; omega⟩⟩

/-- Keys, coins and pads are drawn with probability 1. -/
def Env.Total [CommRing K] [Mod K X] [Mod K O] (E : Env a K X O) : Prop :=
  (∀ lam, (E.keys lam).mass = 1) ∧ E.coins.mass = 1 ∧ E.pad.mass = 1
/-- Uniform coins and MAC values for n records, and uniform keys of all N parties. -/
noncomputable def fixLaw [CommRing K] [Mod K X] (N deg lam n : Nat) (uK : List K) (uX : List X) : Dist (Mac.Fix (Fin N) (Fin N) K X) :=
  (iid (Mac.dealLaw (Lss.coins K (unif uX) deg) (Mac.betaLaw K (List.finRange N) (List.finRange N) uX lam)) n).bind fun l =>
    (Mac.keyLaw (List.finRange N) uK lam).map fun κ => (fun k => l[k.1]?, some κ)
theorem fixLaw_mass [CommRing K] [Mod K X] (N deg lam n : Nat) {uK : List K} (hK : uK ≠ []) {uX : List X} (hX : uX ≠ []) :
    (fixLaw N deg lam n uK uX).mass = 1 :=
  mass_bind_supp (iid_mass (Mac.dealLaw_mass _ _ hX _ _) n) fun _ _ => (Unif.map_mass _ _).trans (Mac.keyLaw_mass _ hK _)

/-- A list of all elements, each once. -/
def Lists {α : Type} (u : List α) : Prop := u.Nodup ∧ ∀ x, x ∈ u
theorem points [Field K] {uK : List K} (h : Lists uK) {N : Nat} (hN : N < uK.length) :
    ∃ pt : Fin N → K, (∀ i, pt i ≠ 0) ∧ ∀ i j, i ≠ j → pt i ≠ pt j := by
  have l : N ≤ (uK.erase 0).length := by rw [List.length_erase_of_mem (h.2 0)]; omega
  refine ⟨fun i => (uK.erase 0)[i.val], fun i => (h.1.mem_erase_iff.1 (List.getElem_mem _)).1, fun i j n e => n (Fin.ext ?_)⟩
  exact (List.getElem_inj (h.1.erase 0)).1 e
/-- **Over each finite field with more than N elements there is a setting** with uniform keys, coins for n records and pads, in
which a guess of a key succeeds with probability |K|^-λ. -/
theorem env_exists [Field K] [Mod K X] [Mod K O] (a : Arr) {uK : List K} (hK : Lists uK) (hN : a.N < uK.length) {uX : List X}
    (hX : Lists uX) {uO : List O} (hO : Lists uO) (lam n : Nat) : ∃ E : Env a K X O, E.Total ∧
      E.keys = Mac.keyLaw (List.finRange a.N) uK ∧ E.coins = fixLaw a.N a.deg lam n uK uX ∧ E.pad = unif uO ∧
      (∀ l, E.eps l = ((uK.length : Rat)⁻¹) ^ l) ∧ ∀ l, Mac.Indep (E.keys l) l :=
  let ⟨pt, h0, h1⟩ := points hK hN
  ⟨fieldEnv a pt h0 h1 hK.1 hO.1 hO.2 (fixLaw a.N a.deg lam n uK uX), ⟨Mac.keyLaw_mass _ (List.ne_nil_of_mem (hK.2 0)),
    fixLaw_mass _ _ _ _ (List.ne_nil_of_mem (hK.2 0)) (List.ne_nil_of_mem (hX.2 0)), mass_unif (List.ne_nil_of_mem (hO.2 0))⟩,
    rfl, rfl, rfl, fun _ => rfl, Mac.indep_unif List.mem_finRange (List.ne_nil_of_mem (hK.2 0))⟩

theorem lists_fun {α : Type} {u : List α} (h : ∀ x, x ∈ u) (n : Nat) : ∃ l : List (Fin n → α), Lists l := by
  suffices ∃ l : List (Fin n → α), ∀ x, x ∈ l from let ⟨l, k⟩ := this; let ⟨v, a, b⟩ := exists_cover l; ⟨v, a, fun x => b x (k x)⟩
  induction n with
  | zero => exact ⟨[Fin.elim0], fun x => List.mem_singleton.2 (funext fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨l, k⟩ := ih
    exact ⟨u.flatMap fun y => l.map fun f => Fin.cases y f, fun x => List.mem_flatMap.2 ⟨x 0, h _, List.mem_map.2
      ⟨fun i => x i.succ, k _, funext fun i => by cases i using Fin.cases <;> rfl⟩⟩⟩
theorem lists_prod {α β : Type} {u : List α} {v : List β} (h : ∀ x, x ∈ u) (k : ∀ x, x ∈ v) : ∃ l : List (α × β), Lists l :=
  let ⟨l, a, b⟩ := exists_cover (u.flatMap fun x => v.map (x, ·))
  ⟨l, a, fun x => b x (List.mem_flatMap.2 ⟨x.1, h _, List.mem_map.2 ⟨x.2, k _, rfl⟩⟩)⟩
/-- Masks in a finite module: k elements of the field for each of g records, the mask of slot s in record s + 1. -/
noncomputable def finGate [Field K] [Mod K X] (a : Arr) (kind : Nat → Sum.Kind) (pad : Dist K) {g k : Nat} {u : List (Sum.Covers K g k)}
    (hu : Lists u) (set : Nat → List (Fin a.N)) : @Gate a K In Nat X K _ _ selfMod pad :=
  have fl := @Sum.flat_unif K _ _ (@funMod K _ _ _ (@funMod K K _ _ selfMod)) u hu.1 hu.2
  @Gate.mk a K In Nat X K _ _ selfMod pad kind pad _ _ (@funMod K K (Fin k) _ selfMod) _
    (@Sum.Flat.mass _ K _ (@funMod K _ _ _ (@funMod K K _ _ selfMod)) _ fl) (Sum.finCover fl pad)
    (Sum.finCover_bilinear fl pad) (fun x => x.r.lab.1 + 1) set
/-- Over a finite field, the lists that finGate and a dealer of values and masks need exist. -/
theorem gate_lists {uK : List K} (hK : ∀ x, x ∈ uK) {uX : List X} (hX : ∀ x, x ∈ uX) (g k : Nat) :
    (∃ u : List (Sum.Covers K g k), Lists u) ∧ ∃ u : List (X × (Fin k → K)), Lists u :=
  let ⟨_, h⟩ := lists_fun hK k
  ⟨lists_fun h.2 g, lists_prod hX h.2⟩

end Frm.Arr
