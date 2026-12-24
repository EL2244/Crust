import Refine.Seed.Witness.Goes
import Refine.Seed.Witness.Run
import Refine.Seed.Proof.Batch

/-! # The code's plan serves an honest batch -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Batch Refine.Seed.Batch.Proof Classical Finset
open _root_.Seed.Phase (Low Member Step Slot colAt view context)
open _root_.Refine.Seed.Session (rising parties present following packF unpackF words octets numbers)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came round new finish tells reads_back
  one_plan plan_fits one_to_one stops claim
open Goes (stepAt)
attribute [local irreducible] rising

/-- The table's root and run, the number of the batch, and each party's seed of the phase and points of the tails. -/
structure Given where
  γ : Ground
  batch : ℕ
  seed : F → Key
  tails : F → List F

variable (H : Calls) (st : setup.Setup) (G : Given)
def proc (j : F) : Process := ⟨j.val, G.seed j, G.tails j⟩
def early : Goes F (types st) where
  q := plan H st G.γ #(committee st) (width st)
  H := tables H st
  b := .ofNat _ (G.batch - 1)
  X := ∅
  e j := env H st (proc G j)
  T j i := (G.tails j).getD i.val 0
  sl _ := .inl 0
/-- The batch of all parties. Once T go signatures came, slices have the width of the keys. -/
def goes : Goes F (types st) := { early H st G with sl := (plan H st G.γ 0 (keysWidth (early H st G).y)).slice }

variable {H st G} {k : ℕ} {j : F} {m : Member F (types st)}
theorem planOf_eq (h : (goes H st G).Has k j m) : planOf H st G.γ m = (goes H st G).planAt k := by
  unfold planOf activeOf Goes.planAt
  rw [h.out, show (goes H st G).X = ∅ from rfl, sdiff_empty]
  split_ifs with a c c
  · exact absurd (h.went.1 a) (by omega)
  · rw [h.squares (by omega)]; rfl
  · rfl
  · exact absurd (h.went.2 (by omega)) a
theorem A_eq : (goes H st G).A = committee st := by
  ext j
  simp only [Goes.A, mem_sdiff, show (goes H st G).X = ∅ from rfl, notMem_empty, not_false_eq_true, and_true]
  rfl
theorem active_eq' (h : m.out = (goes H st G).X) : activeOf st m = (goes H st G).A := by
  rw [activeOf, h, A_eq]; exact sdiff_empty

variable (hs : SetupOk st)
include hs
theorem mem_A : j ∈ (goes H st G).A ↔ 1 ≤ j.val ∧ j.val ≤ st.n.val := by
  rw [A_eq, mem_committee' hs.2.1]
theorem card_A : #(goes H st G).A = st.n.val := by
  rw [A_eq, committee_eq hs.2.1, card_committee hs.2.1]

omit hs in
theorem found {M : Type} [AddCommGroup M] [Module F M] {f : ℕ} {dec : (F → Option M) → Option (F → M)}
    (h1 : _root_.Seed.Phase.Game.Sound f dec) {W : F → M} (hW : Low f W) (h : (dec ((goes H st G).on W)).isSome) :
    dec ((goes H st G).on W) = some W := by
  obtain ⟨W', e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨lo, J, c, hJ⟩ := h1 _ _ e
  rw [e, lo.ext hW (J := J) (by omega) fun j hj => ?_]
  have := hJ j hj
  unfold Goes.on at this
  split_ifs at this
  exact (Option.some.inj this).symm

theorem fits (h1 : G.batch ≤ st.f.val + 1) (h2 : ∀ j ∈ (goes H st G).A, G.tails j ≠ []) (h3 : Low st.f.val (goes H st G).T) :
    (goes H st G).Fits {z | ∀ c : Columns st, keysWidth (goes H st G).y ≤ c.val → z c = 0} := by
  obtain ⟨a, b, c, d, e, f⟩ := setup_sizes hs
  have wide : 2 * st.f.val < #(goes H st G).A := by rw [card_A hs]; omega
  exact {
    batch := (Nat.mod_le _ _).trans (show G.batch - 1 ≤ st.f.val by omega)
    out := Nat.zero_le _
    wide := wide
    many := ⟨show 0 < st.t.val by omega, by rw [card_A hs]; exact e⟩
    zero := fun h => by simpa using (mem_A hs).1 h
    me := fun j _ => cast_val j
    tails := fun j hj => if_neg (h2 j hj)
    low := h3
    streamed := fun d i _ => (List.toFinset_card_le _).trans (following_length ..).le
    digits := fun (W : F → Fin (keys st * 44) → F) hW => by
      refine found digits_sound hW ?_
      obtain ⟨u, hu⟩ := hW
      rw [decDigits, Option.isSome_map]
      refine decode_complete (J := (goes H st G).A) (fun j => by unfold Goes.on; split_ifs <;> simp [*]) wide fun c hc =>
        ⟨fun i => u i ⟨c, hc⟩, fun j y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 hz).2
      refine (Params.getD_of (Params.ofFn_at' (W j) ⟨c, hc⟩)).trans ?_
      rw [hu, Finset.sum_apply]; rfl
    squares := fun W hW => found (col_sound none) hW (col_finds W _ hW wide _ fun _ => by unfold Goes.on; congr)
    col := fun (W : F → Columns st → F) hW h0 => by
      refine found (col_sound _) hW ?_
      obtain ⟨u, hu⟩ := hW
      have le := keysWidth_le (st := st) (goes H st G).y
      rw [decCol, Option.isSome_map]
      refine decode_complete (J := (goes H st G).A) (fun j => ?_) wide fun c hc =>
        ⟨fun i => u i ⟨c, hc.trans_le le⟩, fun j y hy => ?_⟩
      · unfold Goes.on
        split
        · exact iff_of_true (by rw [Option.filter_some, if_pos (decide_eq_true (by exact h0 j))]; rfl) ‹_›
        · exact iff_of_false nofun ‹_›
      · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 (Option.filter_eq_some_iff.1 hz).1).2
        refine (Params.getD_of ((List.getElem?_take_of_lt hc).trans (Params.ofFn_at' (W j) ⟨c, hc.trans_le le⟩))).trans ?_
        rw [hu, Finset.sum_apply]; rfl
    slice := fun i j c hc => sum_eq_zero fun l _ => mul_eq_zero_of_right _ (by
      rw [show (goes H st G).keys i = _ from affine H st G.γ _ _ _ _ _]
      exact if_neg (not_lt.2 hc)) }

theorem slots (l l' : Fin (st.f.val + 1)) (e : (l.val : F) = l'.val) : l = l' := by
  have := (setup_sizes hs).2.2.1
  have a := l.isLt
  have b := l'.isLt
  exact Fin.ext (by rw [← val_cast (k := l.val) (by omega), e, val_cast (by omega)])

/-- The list of the squares holds the squares of the shared values. -/
theorem squares_at {i : ℕ} (hi : i < keys st * 8224) :
    (squaresList (goes H st G).y).getD i 0 = (List.ofFn (n := keys st * 8268) ((goes H st G).values 0)).getD i 0 ^ 2 := by
  have hi' : i < keys st * 8268 := hi.trans_le (Nat.mul_le_mul_left _ (by norm_num))
  have w0 : 0 < width st := width_pos (fun e => by simp [e] at hi)
  have lt : i / width st < st.f.val + 1 := by
    have := Nat.lt_div_mul_add (a := keys st * 8224 + st.f.val) (b := st.f.val + 1) (by omega)
    rw [Nat.div_lt_iff_lt_mul w0, Nat.mul_comm]
    unfold width columnsOf
    omega
  have e : i / width st * width st + i % width st = i := Nat.div_add_mod' ..
  rw [squaresList, listAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    dif_pos ⟨lt, Nat.mod_lt _ w0⟩, Goes.y_eq (slots hs), 
    Params.getD_of (Params.ofFn_at' _ ⟨i, hi'⟩)]
  show ((square st _).map _).getD 0 = _
  rw [square, dif_pos (by simpa only [e] using hi)]
  simp only [e, Option.map_some, Option.getD_some]

end Refine.Seed.Witness.Keyed
