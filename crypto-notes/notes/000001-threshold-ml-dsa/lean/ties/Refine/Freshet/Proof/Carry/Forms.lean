import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Prepared
import Refine.Freshet.Proof.Prepare.Group
import Refine.RangeKeys.Proof.Game.Oracles
/-! # Marked inputs, and the byte forms of points -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList first)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
namespace Oracle

theorem marked_find {k : Mark} {s : String} {x : Bytes} (hs : ∀ s', label s' = label s → (k s' x).isSome → s' = s) :
    (if h : ∃ s', label s' = label s ∧ (k s' x).isSome then k h.choose x else none) = k s x := by
  split
  · rename_i h; rw [hs _ h.choose_spec.1 h.choose_spec.2]
  · rename_i h; exact (Option.not_isSome_iff_eq_none.1 fun c => h ⟨s, rfl, c⟩).symm
theorem marked_reads {O : Oracles} {k : Mark} {s : String} {x : Bytes} (hs : ∀ s', label s' = label s → (k s' x).isSome → s' = s) :
    (marked O k).g (label s) x = ((k s x).elim (O.g (label s) x) fun e => (e.1[·]!)) ∧
    (marked O k).gq (label s) x = ((k s x).elim (O.gq (label s) x) fun e => (fix 64 e.1, fun i => e.2[i.val]!)) ∧
    ∀ n, (marked O k).values (label s) x n = (k s x).elim (O.values (label s) x n) fun e => (e.2[·]!) := by
  rw [← marked_find hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
/-- A label of characters below 256 gives back its string. -/
theorem label_plain {s s' : String} (h : ∀ c ∈ s.toList, c.toNat < 256) (h' : ∀ c ∈ s'.toList, c.toNat < 256) (e : label s = label s') : s = s' := by
  refine String.toList_inj.1 ?_
  unfold label at e
  generalize s.toList = u at *
  generalize s'.toList = v at *
  induction u generalizing v with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons c u ih =>
    cases v with
    | nil => cases e
    | cons d v =>
      obtain ⟨e1, e2⟩ := List.cons.inj e
      have := congrArg Fin.val e1
      rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (h c (by simp)), Nat.mod_eq_of_lt (h' d (by simp))] at this
      rw [Char.toNat_inj.1 this, ih (fun c hc => h c (by simp [hc])) v (fun c hc => h' c (by simp [hc])) e2]
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) {u v : Bytes} (h : le n a ++ u = le n b ++ v) : a = b ∧ u = v := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  have := congrArg number h1
  rw [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact ⟨this, h2⟩
theorem be_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) {u v : Bytes} (h : be n a ++ u = be n b ++ v) : a = b ∧ u = v := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be])
  exact ⟨(le_inj (u := []) (v := []) ha hb (by simpa using List.reverse_injective h1)).1, h2⟩
theorem bool_inj {b b' : Bool} (h : b.toNat = b'.toNat) : b = b' := by revert b b'; decide
theorem ofFn_inj {n : ℕ} {d d' : Fin n → Fin 256} {u v : Bytes} (h : List.ofFn d ++ u = List.ofFn d' ++ v) : d = d' ∧ u = v :=
  have := List.append_inj h (by simp); ⟨List.ofFn_injective this.1, this.2⟩

variable [Lock] {Y : Setting} {κ : Fin Y.U} {sid own : Bytes} {pd : Dig}
theorem enc_inj {y y' : F} (h : enc y = enc y') : y = y' := by
  simpa using encs_injective (a₁ := [y]) (a₂ := [y']) (by simpa [encs] using h)
theorem party_inj (ok : Y.Ok) {i i' : Party Y} {u v : Bytes} (h : le 1 (i.val + 1) ++ u = le 1 (i'.val + 1) ++ v) : i = i' ∧ u = v := by
  have := ok.size.2; have := i.isLt; have := i'.isLt
  obtain ⟨a, b⟩ := le_inj (by omega) (by omega) h
  exact ⟨Fin.ext (by omega), b⟩
theorem lots_le (ok : Y.Ok) (κ : Fin Y.U) : Y.lots ≤ 2 ^ 16 := by
  obtain ⟨h, e, -⟩ := ok.shapes κ
  have := (h.sizes ok.size).2.2.2.2.2.2.2.2.2.2.1
  rw [Setting.lots, ← e]
  exact this.le.trans (by norm_num)
theorem lotName_inj (ok : Y.Ok) (κ : Fin Y.U) {i i' : Party Y} {b b' : Lot Y} {u u' : Bytes}
    (h : lotName (i + 1) b ++ u = lotName (i' + 1) b' ++ u') : i = i' ∧ b = b' ∧ u = u' := by
  rw [lotName, lotName, List.append_assoc, List.append_assoc] at h
  obtain ⟨a, h⟩ := party_inj ok h
  have := lots_le ok κ; have := b.isLt; have := b'.isLt
  obtain ⟨c, h⟩ := be_inj (by omega) (by omega) h
  exact ⟨a, Fin.ext c, h⟩
theorem pair_inj (ok : Y.Ok) {sid sid' u u' : Bytes} (hs : sid.length = sid'.length) {i m i' m' : Party Y}
    (h : pair sid (i + 1) (m + 1) ++ u = pair sid' (i' + 1) (m' + 1) ++ u') : sid = sid' ∧ i = i' ∧ m = m' ∧ u = u' := by
  simp only [pair, List.append_assoc] at h
  obtain ⟨a, h⟩ := List.append_inj h hs
  obtain ⟨b, h⟩ := party_inj ok h
  exact ⟨a, b, party_inj ok h⟩
/-- The points that have a byte form. -/
theorem form_cases {z : Point Y.G} {s : String} {x : Bytes} (h : form κ sid own pd z = some (s, x)) :
    (∃ i b op, z = .commit (κ, i, b) op ∧ s = "freshet/commit" ∧ x = sid ++ lotName (i.val + 1) b ++ seedBytes (.ofFn op)) ∨
    (∃ i b op, z = .draw (κ, i, b) op ∧ s = "freshet/draw" ∧ x = sid ++ lotName (i.val + 1) b ++ seedBytes (.ofFn op)) ∨
    (∃ tb, z = .g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb))) ∧ s = "freshet/table" ∧ x = le 1 Y.s.n ++ tb) ∨
    (z = .g (.digest x) ∧ s = "freshet/digest") ∨ (∃ d, z = .g (.mult d) ∧ s = "freshet/multipliers" ∧ x = .ofFn d) ∨
    (∃ d b i j y, z = .g (.tag d b i j y) ∧ s = "freshet/tag" ∧
      x = .ofFn d ++ le 1 b.toNat ++ spice Y.O own b.toNat (.ofFn d) ++ le 1 (i.val + 1) ++ le 1 (j.val + 1) ++ enc y) ∨
    (∃ d i y, z = .g (.check d i y) ∧ s = "freshet/check" ∧ x = .ofFn d ++ le 1 (i.val + 1) ++ enc y) ∨
    (∃ d i y, z = .g (.key d i y) ∧ s = "freshet/key" ∧ x = .ofFn d ++ le 1 (i.val + 1) ++ enc y) ∨
    (∃ d φ, z = .g (.salt d φ) ∧ s = "freshet/salt" ∧ x = .ofFn d ++ encs (.ofFn φ)) ∨
    ∃ d i y, z = .g (.pad d i y) ∧ s = "freshet/pad" ∧ x = .ofFn d ++ le 1 (i.val + 1) ++ enc y := by
  rcases z with _ | z | ⟨⟨κ', i, b⟩, op⟩ | ⟨⟨κ', i, b⟩, op⟩ | _ | _ | _ | _ | _ | _ | _
  case g =>
    rcases z with ⟨u, e⟩ | _ | _ | _ | _ | _ | _ | _
    · simp only [form] at h
      split_ifs at h with c
      cases h
      refine .inr (.inr (.inl ⟨_, ?_, rfl, rfl⟩))
      rw [← c.1, List.take_append_drop, c.2]
    all_goals cases h
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, rfl⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩))))))))
  case commit =>
    simp only [form] at h
    split_ifs at h with c
    cases h; cases c.1
    exact .inl ⟨i, b, op, rfl, rfl, rfl⟩
  case draw =>
    simp only [form] at h
    split_ifs at h with c
    cases h; cases c
    exact .inr (.inl ⟨i, b, op, rfl, rfl, rfl⟩)
  all_goals cases h
theorem form_inj (ok : Y.Ok) {z z' : Point Y.G} {y} (h : form κ sid own pd z = some y) (h' : form κ sid own pd z' = some y) : z = z' := by
  obtain ⟨s, x⟩ := y
  have stem : ∀ {i i' : Party Y} {b b' : Lot Y} {op op' : Op}, sid ++ lotName (i.val + 1) b ++ seedBytes (.ofFn op) =
      sid ++ lotName (i'.val + 1) b' ++ seedBytes (.ofFn op') → i = i' ∧ b = b' ∧ op = op' := fun e => by
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨a, b, c⟩ := lotName_inj ok κ e
    exact ⟨a, b, Refine.RangeKeys.Code.opBytes_inj c⟩
  have three : ∀ {d d' : Dig} {i i' : Party Y} {y y' : F}, List.ofFn d ++ le 1 (i.val + 1) ++ enc y = List.ofFn d' ++ le 1 (i'.val + 1) ++ enc y' →
      d = d' ∧ i = i' ∧ y = y' := fun e => by
    rw [List.append_assoc, List.append_assoc] at e
    obtain ⟨a, e⟩ := ofFn_inj e
    obtain ⟨b, e⟩ := party_inj ok e
    exact ⟨a, b, enc_inj e⟩
  rcases form_cases h with ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, rfl, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, e⟩ |
    ⟨_, _, _, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ <;>
  rcases form_cases h' with ⟨_, _, _, rfl, c, e'⟩ | ⟨_, _, _, rfl, c, e'⟩ | ⟨_, rfl, c, e'⟩ | ⟨rfl, c⟩ | ⟨_, rfl, c, e'⟩ |
    ⟨_, _, _, _, _, rfl, c, e'⟩ | ⟨_, _, _, rfl, c, e'⟩ | ⟨_, _, _, rfl, c, e'⟩ | ⟨_, _, rfl, c, e'⟩ | ⟨_, _, _, rfl, c, e'⟩ <;>
  try exact absurd c (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := stem (e.symm.trans e'); rfl
  · obtain ⟨rfl, rfl, rfl⟩ := stem (e.symm.trans e'); rfl
  · obtain rfl := List.append_cancel_left (e.symm.trans e'); rfl
  · rfl
  · obtain rfl := List.ofFn_injective (e.symm.trans e'); rfl
  · have e := e.symm.trans e'
    simp only [List.append_assoc] at e
    obtain ⟨rfl, e⟩ := ofFn_inj e
    obtain ⟨b, e⟩ := le_inj (Bool.toNat_lt _ |>.trans (by norm_num)) (Bool.toNat_lt _ |>.trans (by norm_num)) e
    obtain rfl := bool_inj b
    obtain ⟨u, e⟩ := party_inj ok (List.append_cancel_left e)
    obtain ⟨v, e⟩ := party_inj ok e
    rw [u, v, enc_inj e]
  · obtain ⟨rfl, rfl, rfl⟩ := three (e.symm.trans e'); rfl
  · obtain ⟨rfl, rfl, rfl⟩ := three (e.symm.trans e'); rfl
  · obtain ⟨rfl, e⟩ := ofFn_inj (e.symm.trans e')
    obtain rfl := List.ofFn_injective (encs_injective e); rfl
  · obtain ⟨rfl, rfl, rfl⟩ := three (e.symm.trans e'); rfl

end Oracle
end Refine.Freshet.Whole
