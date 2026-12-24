import Seed.Proof.PhasePath
import Seed.Proof.PhaseLift
/-! # Shifted tables give the same dealings, and points that move by the shift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset Common Seed.Uq
section Machine
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H H' : Tables F τ}
/-- The tables agree on the run ρ. -/
structure Same (H H' : Tables F τ) (ρ : τ.Run) : Prop where
  kem : H'.kemSeed = H.kemSeed
  coins : H'.coins ρ = H.coins ρ
  values : H'.values ρ = H.values ρ
  blind : H'.blind ρ = H.blind ρ
  stream : H'.stream ρ = H.stream ρ
  weigh : H'.weigh ρ = H.weigh ρ
variable {fr : Frame F τ} (h : Same H H' (fr.run q))
include h
theorem Same.sharing : sharing q H' fr = sharing q H fr := by
  funext i s κ x
  simp only [Phase.sharing, streamTo, capsule, h.coins, h.values, h.blind, h.stream]
theorem Same.parts : parts q H' fr = parts q H fr := by
  funext i s j
  simp only [Phase.parts, h.sharing, streamTo, capsule, h.coins, h.stream]
theorem Same.dealing : dealing q H' fr = dealing q H fr := by
  funext i s
  simp only [Phase.dealing, h.sharing, h.parts, h.weigh]
theorem Same.checked : checked q H' fr = checked q H fr := by
  funext i d j s y
  unfold Phase.checked keyPair
  rw [h.kem, h.stream, h.weigh]
omit h
variable {m : Member F τ}
theorem Same.receive (h : Same H H' ((frameOf q m).run q)) {e e' : Env F τ} (h1 : e'.me = e.me) (h2 : e'.seed =
    e.seed) (x i) :
    receive q H' e' m x i = receive q H e m x i := by
  unfold Phase.receive seedOf
  rw [h.sharing, h.checked, h1, h2]
theorem Same.replay (h : Same H H' ((frameOf q m).run q)) (sd two) :
    replay q H' m sd two = replay q H m sd two := by
  have e1 : trueDeal q H' m sd = trueDeal q H m sd := by funext i; simp only [trueDeal, h.dealing]
  have e2 : trueShare q H' m sd = trueShare q H m sd := by
    funext j i; simp only [trueShare, h.dealing, h.sharing, h.parts, h.checked]
  have e3 : trueSlices q H' m sd = trueSlices q H m sd := by funext j; simp only [trueSlices, e2]
  have e4 : trueId q H' m sd = trueId q H m sd := by funext j; simp only [trueId, e1]
  have e5 : trueRead q H' m sd = trueRead q H m sd := by unfold trueRead; rw [e3]
  unfold Phase.replay keyPair statements results
  rw [h.kem, e1, e2, e3, e4, e5]
end Machine

namespace Game
open Core
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] {z : w.Draws} {δ δ' : w.Shift}

theorem same_raw {ρ : w.τ.Run} (h : ρ ≠ runOf w.plan δ.m) : Same (raw z) (tables z δ) ρ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
  · funext i s; simp [tables, raw, h]
  · funext i s; simp [tables, raw, h]
  · funext κ i j c; simp [tables, raw, h]
theorem same_tables {ρ : w.τ.Run} (h : ρ ≠ runOf w.plan δ.m) (h' : ρ ≠ runOf w.plan δ'.m) :
    Same (tables z δ) (tables z δ') ρ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := same_raw (z := z) h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := same_raw (z := z) h'
  exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm, b5.trans a5.symm, b6.trans a6.symm⟩

variable (z δ) in
/-- A shift that maps real coins to real coins. -/
structure Shape : Prop where
  deg : ∀ κ i, Low (degree w.τ κ) (δ.poly κ i)
  zero : ∀ i, δ.poly true i 0 = 0
  held : ∀ i, (∀ κ, δ.poly κ i = 0) ∨ δ.m.held i = some (tdeal z (runOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i))
  keys : ∀ j ∈ active w.plan δ.m, ((runOf w.plan δ.m).2 j).isSome
  nodes : ∀ κ, ∀ i ∈ active w.plan δ.m, w.base.streamed (active w.plan δ.m) (degree w.τ κ) i ⊆ active w.plan δ.m ∧
    #(w.base.streamed (active w.plan δ.m) (degree w.τ κ) i) = degree w.τ κ
  ne : 0 ∉ active w.plan δ.m
  kem : ∀ i j, (¬ ∀ κ, δ.poly κ i j = 0) → (runOf w.plan δ.m).2 j = some (w.keyOf (nameOf w.plan δ.m) j) →
    w.Opens (runOf w.plan δ.m) i j (w.seed (nameOf w.plan δ.m) i) (w.seed (nameOf w.plan δ.m) j)

variable (z δ) in
def shiftPt (κ : Bool) (i x : F) : Point F w.τ := (δ.poly κ i x, - w.base.check (active w.plan δ.m) κ
  (z.weigh (runOf w.plan δ.m) κ i (tdeal z (runOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i)).1) (δ.poly κ i x))

variable (h : Shape z δ)
include h
theorem Shape.blindOf (κ i x) : w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i
    (((δ.m.held i).map (·.1)).getD fun _ => none)) (δ.poly κ i x) = - (shiftPt z δ κ i x).2 := by
  rcases h.held i with e | e
  · simp [shiftPt, e κ]
  · simp [shiftPt, e]
theorem Shape.stream (κ i) {j} (hj : j ∈ active w.plan δ.m) {c} (hc : w.shared (runOf w.plan δ.m) i j = some c) :
    (tables z δ).stream (runOf w.plan δ.m) κ i j c = z.stream (runOf w.plan δ.m) κ i j c + shiftPt z δ κ i j := by
  simp only [tables, hj, hc, and_self, if_true, h.blindOf, neg_neg]
  rfl
theorem Shape.streamTo (κ i) {j} (hj : j ∈ active w.plan δ.m) :
    streamTo w.plan (tables z δ) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) κ j =
      streamTo w.plan (raw z) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) κ j + shiftPt z δ κ i j := by
  obtain ⟨ek, e⟩ := Option.isSome_iff_exists.1 (h.keys j hj)
  have e' : (frameOf w.plan δ.m).joins j = some ek := e
  simp only [Phase.streamTo, capsule, e', Option.map_some, Option.getD_some]
  exact h.stream κ i hj (by rw [shared, e]; rfl)
theorem Shape.sharing (κ) {i} (hi : i ∈ active w.plan δ.m) (x) :
    sharing w.plan (tables z δ) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) κ x =
      sharing w.plan (raw z) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) κ x + shiftPt z δ κ i x := by
  obtain ⟨h1, h2⟩ := h.nodes κ i hi
  have hp : Uq.Poly (degree w.τ κ + 1) (shiftPt z δ κ i) := Uq.Poly.map (LinearMap.prod LinearMap.id
    (- w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i (tdeal z (runOf w.plan δ.m) i (w.seed
        (nameOf w.plan δ.m) i)).1)))
    (h.deg κ i)
  have hc : degree w.τ κ + 1 ≤ #(Phase.nodes w.plan (frameOf w.plan δ.m) κ i) :=
    le_of_eq ((congrArg (· + 1) h2).symm.trans (card_insert_of_notMem fun a => h.ne (h1 a)).symm)
  rw [← through_poly hp hc x, Phase.sharing, Phase.sharing, ← through_add]
  refine through_congr (fun j hj => ?_) x
  split_ifs with h0 hκ
  · subst h0 hκ
    simp [shiftPt, h.zero, Prod.mk_zero_zero]
  · subst h0
    obtain rfl : κ = false := by simpa using hκ
    refine Prod.ext ?_ ?_
    · exact congrArg (z.values _ i _ + ·) (if_pos ⟨rfl, rfl⟩)
    · change z.blind _ i _ - ite _ _ _ = z.blind _ i _ + _
      rw [if_pos ⟨rfl, rfl⟩]
      exact (congrArg _ (h.blindOf false i 0)).trans (sub_neg_eq_add _ _)
  · exact h.streamTo κ i (h1 ((mem_insert.1 hj).resolve_left h0))
theorem Shape.parts {i} (hi : i ∈ active w.plan δ.m) :
    parts w.plan (tables z δ) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) = parts w.plan (raw z) (frameOf
        w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) := by
  funext j
  unfold Phase.parts
  split_ifs with hj
  · simp only [h.sharing _ hi, h.streamTo _ i (mem_of_mem_erase hj), add_sub_add_right_eq_sub]
    rfl
  · rfl
theorem Shape.dealing {i} (hi : i ∈ active w.plan δ.m) :
    dealing w.plan (tables z δ) (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) = dealing w.plan (raw z)
        (frameOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) := by
  unfold Phase.dealing
  rw [h.parts hi]
  refine Prod.ext rfl (funext fun κ => funext fun x => ?_)
  dsimp only
  split_ifs
  · rw [h.sharing κ hi, Prod.fst_add, Prod.snd_add, map_add]
    change _ + - _ + (_ + _) = _
    rw [add_add_add_comm]
    exact (congrArg _ (neg_add_cancel _)).trans (add_zero _)
  · rfl
theorem Shape.checked {i j : F} (hj : j ∈ active w.plan δ.m) {d : Dealing F w.τ} {y : Part F w.τ}
    (hd : (∀ κ, δ.poly κ i j = 0) ∨ (d = tdeal z (runOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) ∧ d.1 j = some y ∧
      (runOf w.plan δ.m).2 j = some (w.keyOf (nameOf w.plan δ.m) j))) :
    checked w.plan (tables z δ) (frameOf w.plan δ.m) i d j (w.seed (nameOf w.plan δ.m) j) y =
      (checked w.plan (raw z) (frameOf w.plan δ.m) i d j (w.seed (nameOf w.plan δ.m) j) y).map
        (· + fun κ => δ.poly κ i j) := by
  obtain ⟨c, hc⟩ : ∃ c, c = w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf w.plan δ.m) j)).2 y.1 :=
    ⟨_, rfl⟩
  have key : ∀ κ, (tables z δ).stream (runOf w.plan δ.m) κ i j c = z.stream (runOf w.plan δ.m) κ i j c +
      (δ.poly κ i j, - w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i d.1) (δ.poly κ i j)) := by
    intro κ
    by_cases hz : ∀ κ, δ.poly κ i j = 0
    · simp [tables, hz κ, Prod.mk_zero_zero]
    rcases hd with e | ⟨rfl, e, ek⟩
    · exact absurd e hz
    · refine h.stream κ i hj ?_
      change Phase.parts _ _ _ _ _ _ = _ at e
      unfold Phase.parts capsule at e
      split_ifs at e with hne
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨ek', e', rfl⟩ := Option.map_eq_some_iff.1 hu
      obtain rfl : ek' = _ := Option.some.inj (e'.symm.trans ek)
      rw [shared, ek, hc]
      exact congrArg some ((h.kem i j hz ek).resolve_left (ne_of_mem_erase hne).symm).symm
  subst hc
  unfold Phase.checked
  change (if ∀ κ, _ ∧ _ = ((tables z δ).stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m)
      j (w.seed (nameOf w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).2 +
      w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i d.1)
        ((tables z δ).stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf
            w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 then
      some fun κ => ((tables z δ).stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j
          (w.seed (nameOf w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 else none) =
    Option.map _ (if ∀ κ, _ ∧ _ = (z.stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j
        (w.seed (nameOf w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).2 +
      w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i d.1)
        (z.stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf w.plan
            δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 then
      some fun κ => (z.stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed
          (nameOf w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 else none)
  have e : ∀ κ, ((tables z δ).stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed
      (nameOf w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).2 +
      w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i d.1)
        ((tables z δ).stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf
            w.plan δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 =
      (z.stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf w.plan δ.m)
          j)).2 y.1) + (y.2 κ).getD 0).2 +
      w.base.check (active w.plan δ.m) κ (z.weigh (runOf w.plan δ.m) κ i d.1)
        (z.stream (runOf w.plan δ.m) κ i j (w.base.kem.decaps (w.pair (nameOf w.plan δ.m) j (w.seed (nameOf w.plan
            δ.m) j)).2 y.1) + (y.2 κ).getD 0).1 := fun κ => by
    simp only [key, Prod.fst_add, Prod.snd_add, map_add]
    abel
  simp only [e]
  split_ifs
  · refine congrArg some (funext fun κ => ?_)
    simp only [key, Prod.fst_add, Pi.add_apply]
    abel
  · rfl
end Game
end Seed.Phase
