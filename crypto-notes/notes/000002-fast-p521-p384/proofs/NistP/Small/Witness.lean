import NistP.Small.Tables
import NistP.Small.Api
import NistP.Small.Words.Format
import NistP.Spec.ExecJac
import NistP.Protocol.Encoding
import Mathlib.Data.List.GetD
/-! # The premises are met -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open Isa (W)
variable {C : Curve} {K : Consts} {R : C.S}

omit rt in
theorem p_lt_pow : C.p < 256 ^ C.bytes := C.p_lt_bytes

/-- Inputs with the tables t from 100, 300 and 400 on, points for pick, and the rest as listed. -/
noncomputable def inputs (t : List (List (C.F × C.F))) (l : List (ℕ × List ℕ)) (n : ℕ) (q : ℕ → C.F × C.F) (h : ℕ) : List ℕ :=
  if h < 100 then (l.lookup h).getD [] else if h < 1000 then
    let j := h - if h < 300 then 100 else if h < 400 then 300 else 400
    (t.getD (j / 2) []).map fun p => if j % 2 = 0 then p.1.val else p.2.val
  else if h < 1000 + n then [(q (h - 1000)).1.val] else [(q (h - 1000 - n)).2.val]

omit rt in
theorem inputs_describe {s : ℕ} (few : s ≤ 50) (t : List (List (C.F × C.F))) (l n q) {a} (ha : a ∈ [100, 300, 400]) : Describes s (fun h => inputs t l n q (h + (a - 100))) t := by
  intro m hm
  have e (j) (hj : j < 100) : inputs t l n q (100 + j + (a - 100)) = (t.getD (j / 2) []).map fun p => if j % 2 = 0 then p.1.val else p.2.val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have : (100 + j + (a - 100) - if 100 + j + (a - 100) < 300 then 100 else if 100 + j + (a - 100) < 400 then 300 else 400) = j := by split_ifs <;> omega
    rw [inputs, if_neg (by omega), if_pos (by omega)]
    simp only [this]
  simp only [show 101 + 2 * m = 100 + (2 * m + 1) by omega, e _ (show 2 * m < 100 by omega), e _ (show 2 * m + 1 < 100 by omega), show (2 * m + 1) / 2 = m by omega]
  simp

omit rt in
theorem inputs_pick (t : List (List (C.F × C.F))) (l n q) {j} (hj : j < n) : inputs t l n q (1000 + j) = [(q j).1.val] ∧ inputs t l n q (1000 + (n + j)) = [(q j).2.val] := by
  simp only [inputs]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

omit rt in
theorem inputs_picked (t : List (List (C.F × C.F))) (l) (p : List (C.F × C.F)) : Picked (inputs t l p.length (p.getD · (0, 0))) p := fun j h => by
  simpa only [List.getD_eq_getElem _ _ h] using inputs_pick t l _ (p.getD · (0, 0)) h

omit rt in
theorem begun {s : Shape} (h : Room C s) : ∃ t, Begun 1 s C.G t := by
  obtain ⟨x, y, a⟩ := exists_isAff (P := 2 • C.G) fun e => by
    rw [← natCast_zsmul, C.zsmul_eq_zero_iff C.G_ne_zero] at e
    have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 e); have := C.three_lt_n; omega
  have all (m e) : ∃ q, m < s.count → Over 1 (SmallBase.entryOf s C.G (m, e)) q := by
    by_cases hm : m < s.count
    · obtain ⟨x, y, a⟩ := exists_isAff (h.entry C.G_ne_zero hm e); exact ⟨_, fun _ => ⟨x, y, a, rfl⟩⟩
    · exact ⟨0, fun c => absurd c hm⟩
  choose g hg using all
  refine ⟨(List.range s.count).map (fun m => (List.range (2 ^ (s.first (m + 1) - s.first m - 1))).map (g m)) ++ [[(x * 1 ^ 2, 2 * y * 1 ^ 3)]], fun m hm => ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ (by simpa using hm), List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]
    exact ⟨by simp, fun e _ => by simpa [SmallBase.entryOf, hm.ne] using hg m e hm⟩
  · rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.sub_self]; exact holds_one.2 ⟨x, y, a, rfl⟩

variable (k : K.Of C R) (few : ∀ i < 4, (K.shape i).count < 50)
include k few

theorem has_comb {i} (hi : i < 4) : ∃ t, Begun 1 (K.shape i) C.G t ∧ ∀ l n q, (i = 3 → l.lookup 12 = some [1]) →
    (i = 2 → [24, 25, 26, 27].map (l.lookup ·) = [some [1], some [1], some [(startOf (K.shape i) t).1.val], some [(startOf (K.shape i) t).2.val]]) → HasComb K i (inputs t l n q) C.G := by
  obtain ⟨t, T⟩ := begun (k.room i hi)
  haveI p1 := Fact.mk C.p_prime.one_lt
  refine ⟨t, T, fun l n q e a => ⟨1, t, one_ne_zero, T, ?_⟩⟩
  have d {s} (h : s ≤ 50) : Describes s (inputs t l n q) t := inputs_describe h t l n q (a := 100) (by simp)
  have := few i hi
  split
  · simp only [List.map, List.cons.injEq] at a; exact ⟨d (by omega), by simp [Paired, inputs, a ‹_›, ZMod.val_one]⟩
  · refine ⟨d (by unfold Shape.starts; split <;> omega), ?_⟩
    split
    · simp [inputs, e ‹_›, ZMod.val_one]
    · rfl

/-- STATUS: witness: each program has inputs that meet the premise of `Says`. -/
theorem meets (i : ℕ) (hi : i < 19) : ∃ ι, Meets C K ι i := by
  let o := beBytes C.bytes 1
  have lo : o.length = C.bytes := length_beBytes ..
  have one := C.n_prime.one_lt
  have two : 1 < 2 * C.n := by omega
  have vo : beNat o = 1 := beNat_beBytes (one.trans (C.n_lt_p.trans p_lt_pow))
  have ro : InRange C o := by simp [InRange, vo, one]
  let x : C.F := C.gx
  let y : C.F := C.gy
  obtain ⟨t0, T0, -⟩ := has_comb k few (i := 0) (by decide)
  obtain ⟨t1, -, T1⟩ := has_comb k few (i := 1) (by decide)
  obtain ⟨t2, -, T2⟩ := has_comb k few (i := 2) (by decide)
  obtain ⟨t3, -, T3⟩ := has_comb k few (i := 3) (by decide)
  obtain ⟨σ, η, t, H, -, E⟩ := left_real (R := R) (K := K) (ι := fun h => if h = 10 then [x.val] else [y.val]) rfl rfl
  replace E := E C.G (by simpa only [ZMod.natCast_zmod_val] using C.G_isAff)
  let L (v : ℕ) : List (ℕ × List ℕ) := [(0, values o), (1, values o), (10, [x.val]), (11, [v]), (12, [1]), (13, [(4 * C.b : C.F).val]), (16, [x.val]), (17, [y.val]), (18, [1]), (20, [(x * 1 ^ 2).val]),
    (21, [(2 * y * 1 ^ 3).val]), (22, [((1 : C.F) ^ 2).val]), (23, [((1 : C.F) ^ 3).val]), (24, [1]), (25, [1]), (26, [(startOf (K.shape 2) t2).1.val]), (27, [(startOf (K.shape 2) t2).2.val]),
    (30, [(startOf (K.shape 0) t0).1.val]), (31, [(startOf (K.shape 0) t0).2.val]), (40, [σ.val]), (41, [η.val]), (42, [t.val]), (43, [H.val]), (44, [x.val]), (45, [y.val]), (46, [1])]
  let l := L 1
  have at' (t) : Located C (inputs (C := C) t l 0 0) C.G := ⟨x.val, y.val, rfl, rfl, ZMod.val_lt _, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact C.G_isAff⟩
  interval_cases i <;> simp only [Meets, Says]
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] o rfl lo (T1 _ _ _ nofun nofun); simp [ro] at this⟩
  · by_cases z : K.times ∨ K.method = 0
    · exact ⟨inputs t2 l 0 0, fun h => by
        have := h [] o _ rfl lo C.G_ne_zero (by unfold Offered; split_ifs; exacts [⟨at' _, 1, rfl, one_pos, C.p_prime.one_lt⟩, T2 _ _ _ nofun fun _ => rfl, by tauto]); simp [ro] at this⟩
    rw [not_or] at z
    obtain ⟨_, -, F, u, F0, hu, -⟩ := windowTables_real (ι := inputs t1 l 0 0) k z.2 C.G_ne_zero E ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun _ => ⟨1, rfl, one_pos, C.p_prime.one_lt⟩
    have g := (k.method z.2).1.2.1.1
    exact ⟨inputs _ ((11, [K.extra 0]) :: (16, [K.extra 1]) :: (17, [K.extra 2]) :: (24, [(F ^ 2).val]) :: (25, [(F ^ 3).val]) :: l) 0 0, fun h => by
      have := h [] o _ rfl lo C.G_ne_zero (by
        rw [Offered, if_neg z.1, if_neg z.2]; exact ⟨F, _, F0, Chain.tabled (k.places z.2).2.2 hu, inputs_describe (a := 100) (by omega) _ _ _ _ (by simp), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
      simp [ro] at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] o o 1 rfl rfl rfl lo lo two (T1 _ _ _ nofun nofun); split at this <;> simp [refusal] at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] o o 1 rfl rfl rfl lo lo two ro ro; simp at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] 1 1 rfl rfl one one; simp at this⟩
  · exact ⟨_, fun h => by have := h [] _ _ t0 t0 1 1 T0 T0.1 one one (inputs_picked t0 l _) fun _ => ⟨rfl, rfl⟩; simp at this⟩
  · exact ⟨inputs t2 l 0 0, fun h => by have := h [] _ 1 C.G_ne_zero (T2 _ _ _ nofun fun _ => rfl) rfl one one_ne_zero; simp at this⟩
  · exact ⟨_, fun h => by
      have := h [] t0 1 C.G 1 _ T0 (inputs_picked t0 l _) ⟨rfl, rfl⟩ one one_ne_zero one_ne_zero ⟨x, y, C.G_isAff, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; simp at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] _ _ _ rfl (ZMod.val_lt x) rfl rfl; simp at this⟩
  · exact ⟨inputs t1 (L y.val) 0 0, fun h => by have := h [] _ _ (ZMod.val_lt x) (ZMod.val_lt y) rfl rfl rfl; simp at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by
      have := h [] _ _ _ _ _ C.G_ne_zero E ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun _ => ⟨1, rfl, one_pos, C.p_prime.one_lt⟩; simp [Written, Spread] at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] 1 rfl one; simp at this⟩
  · exact ⟨inputs t3 l 0 0, fun h => by have := h [] o _ rfl lo C.G_ne_zero (T3 _ _ _ (fun _ => rfl) nofun); simp [ro] at this⟩
  · exact ⟨inputs t1 l 0 0, fun h => by have := h [] 1 1 rfl one (fun _ => rfl) one; simp at this⟩
  · exact ⟨_, fun h => by have := h [] _ _ t0 1 1 T0.1 (T2 _ _ _ nofun fun _ => rfl) one one (by split <;> rfl) (inputs_picked t2 ((13, [quarter C 1]) :: l) _); simp at this⟩
  · refine ⟨inputs t1 l 0 0, fun h => ?_⟩
    have := h []
    split at this
    · have j : Rep.jac C.G x y 1 := ⟨x, y, C.G_isAff, one_ne_zero, by simp, by simp⟩
      haveI p1 := Fact.mk C.p_prime.one_lt
      simpa using this _ _ x y 1 x y 1 ⟨rfl, rfl, congrArg ([·]) (ZMod.val_one _).symm, rfl, rfl, congrArg ([·]) (ZMod.val_one _).symm⟩ j j
    split at this
    · simpa using this _ 1 1 (at' _) rfl rfl rfl one one one_ne_zero one_ne_zero
    · cases this
  · refine ⟨inputs t1 l 0 0, fun h => ?_⟩
    have := h []
    split at this
    · cases this _ _ (ZMod.val_lt x) (ZMod.val_lt y) rfl rfl (congrArg ([·]) k.b.symm)
    · cases this
  · refine ⟨inputs t1 l 0 0, fun h => ?_⟩
    have := h []
    split at this
    · cases this
    · simpa [Windowed] using this _ _ _ _ _ C.G_ne_zero E ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun _ => ⟨1, rfl, one_pos, C.p_prime.one_lt⟩
  · refine ⟨inputs t1 l 0 0, fun h => ?_⟩
    have := h []
    split at this
    · simpa using this _ 1 1 (at' _) rfl rfl rfl one one one_ne_zero one_ne_zero
    split at this
    · simpa using this _ 1 (at' _) rfl rfl one one_ne_zero
    · cases this

/-- STATUS: witness: each function has inputs, for all strings, with the key or peer G. -/
theorem strings (a : ℕ) (d c h r s : Bytes) (l : ∀ b ∈ [d, c, r, s], b.length = C.bytes) :
    ∃ ι x y, Strings C K ι h.length d c h x y r s 1 a := by
  let x : C.F := C.gx
  let y : C.F := C.gy
  have lt (z : C.F) : beNat (beBytes C.bytes z.val) = z.val := beNat_beBytes ((ZMod.val_lt z).trans p_lt_pow)
  have nm : Names C (beBytes C.bytes x.val) (beBytes C.bytes y.val) C.G := by
    simp only [Names, lt, ZMod.natCast_zmod_val]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, C.G_isAff⟩
  let L : List (ℕ × List ℕ) := [(0, values d), (1, values c), (2, values h), (3, values (beBytes C.bytes x.val)), (4, values (beBytes C.bytes y.val)), (5, values r), (6, values s), (7, [1])]
  simp only [List.forall_mem_cons] at l
  obtain ⟨t0, T0, -⟩ := has_comb k few (i := 0) (by decide)
  obtain ⟨t1, -, T1⟩ := has_comb k few (i := 1) (by decide)
  obtain ⟨t3, T3, -⟩ := has_comb k few (i := 3) (by decide)
  let F : C.F := factorFor true r
  have fr := (seeded_real (R := R) (ι := fun _ => values r) (on := true) k fun _ => ⟨rfl, l.2.2.1 ▸ k.small.2.2⟩).2
  let u := t3.map (·.map ((ops C).raise · (F ^ 2, F ^ 3)))
  refine ⟨inputs (if a ∈ [3, 4] then t0 else if a = 5 then u else t1) L 0 0, _, _, fun _ => ⟨rfl, l.1⟩, fun _ => ⟨rfl, l.2.1⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨⟨rfl, length_beBytes ..⟩, rfl, length_beBytes ..⟩,
    fun _ => ⟨⟨rfl, l.2.2.1⟩, rfl, l.2.2.2.1⟩, fun _ => rfl, fun c => ?_, fun c => ?_, fun c _ => ⟨_, nm, ?_⟩, fun c _ => ⟨_, nm, ?_⟩, fun _ => ⟨rfl, l.2.2.1⟩⟩
  · rw [if_neg (by simp at c ⊢; omega), if_neg (by simp at c ⊢; omega)]; exact T1 _ _ _ nofun nofun
  · rw [if_pos c]; exact ⟨t0, T0, inputs_describe (few 0 (by decide)) _ _ _ _ (by simp)⟩
  · rw [if_pos (by simp [c])]; exact ⟨t0, T0, inputs_describe (few 0 (by decide)) _ _ _ _ (by simp)⟩
  · rw [if_neg (by simp [c]), if_pos c]
    have up {f : ℕ → C.Point} {n m} (h : Holds 1 f n (t3.getD m [])) : Holds F f n (u.getD m []) := by
      rw [show u.getD m [] = (t3.getD m []).map ((ops C).raise · (F ^ 2, F ^ 3)) by simp only [u, List.getD_eq_getElem?_getD, List.getElem?_map]; cases t3[m]? <;> rfl]
      exact ⟨by simpa using h.1, fun j hj => by simpa using over_raise (F := F) (h.2 j (by simpa using hj))⟩
    refine ⟨F, u, fun e => absurd (Nat.le_of_dvd fr.1 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega), ⟨fun m hm => up (T3.1 m hm), up T3.2⟩, fun m hm => ?_, congrArg ([·]) (ZMod.val_cast_of_lt fr.2).symm⟩
    · have := inputs_describe (few 3 (by decide)) u L 0 0 (a := 100) (by simp) m (hm.trans_le (by unfold Shape.starts; split <;> omega))
      simpa [laid, List.lookup, show ∀ j, (100 + j == 12) = false from fun j => by simp; omega, show ∀ j, (101 + j == 12) = false from fun j => by simp; omega] using this

omit k few

/-! ## The tables of G that fastp_init made -/

/-- The words of the tables, and the residues in the order in which table got them. -/
def imageOf (text : String) : List W × List ℕ :=
  let l := (text.splitOn "\n").map (·.splitOn " ")
  ((l.filter (·.head? == some "image")).flatMap (·.tail.map fun s => .ofNat 64 (hex s)), (l.filter (·.head? == some "residue")).map (·.tail.foldr (hex · + 2 ^ 64 * ·) 0))

/-- The words hold, in the format, the halves of the secret comb of G. -/
def Image (C : Curve) (D : Dump) (X : Format C.p) (x : List W) : Prop := ∃ ι, HasComb D.consts 1 ι C.G ∧ ∀ g ∈ D.tablesGiven 0 (D.comb 1), g.Holds X ι x

def multipleOf (s : Shape) (a : ℕ × ℕ) : ℤ :=
  let k := s.first (a.1 + 1) - s.first a.1 - 1
  if a.1 = s.count then 2 else tableF (fun v => 2 ^ s.tooth (s.first a.1 + v)) (2 ^ s.tooth (s.first a.1 + k)) k a.2

def rowsOf : List ℕ → List (ℕ × ℕ)
  | x :: n :: r => (x, n) :: rowsOf r
  | _ => []

def entriesOk (C : Curve) (s : Shape) (v : List ℕ) : Bool :=
  (places s false).length == (rowsOf v).length && ((places s false).zip (rowsOf v)).all fun a =>
    a.2.1 < C.p && a.2.2 < C.p && a.2.2 == 2 * (a.2.2 * ((C.p + 1) / 2) % C.p) % C.p &&
      isMul C.p (C.p - 3) (multipleOf s a.1 % C.n).toNat C.gx C.gy a.2.1 (a.2.2 * ((C.p + 1) / 2) % C.p)

omit rt in
theorem written_of {D : Dump} {i} (hi : i ≠ 2) {v : List ℕ} (h : entriesOk C (D.consts.shape i) v) : Written C D.consts i C.G ([0] :: (rowsOf v).flatMap fun q => [[q.1], [q.2]]) := by
  simp only [entriesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have b : (i == 2) = false := by simpa using hi
  refine ⟨1, _, one_ne_zero, fun _ => rfl, ⟨(rowsOf v).map fun q => ((q.1 : C.F), (q.2 : C.F)), ?_, ?_⟩, rfl⟩ <;> simp only [b, Bool.false_eq_true, if_false, List.append_nil]
  · refine List.forall₂_map_right_iff.2 (List.forall₂_iff_zip.2 ⟨h.1, fun {a q} m => ?_⟩)
    obtain ⟨⟨-, h3⟩, h4⟩ := h.2 _ m
    have := isMul_sound (F := C.F) (ZMod.natCast_self _) (a := -3) (b := C.b) (by rw [Nat.cast_sub (by have := C.three_lt_n; have := C.n_lt_p; omega)]; simp) C.G_isAff h4
    have e := congrArg (Nat.cast : ℕ → C.F) h3
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] at e
    refine ⟨q.1, (q.2 * ((C.p + 1) / 2) % C.p : ℕ), ?_, by simp only [one_pow, mul_one, Prod.mk.injEq, true_and]; exact e⟩
    convert this using 1
    rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast C.n_prime.ne_zero)), Int.emod_def, sub_smul, (C.zsmul_eq_zero_iff C.G_ne_zero _).2 (dvd_mul_right ..), sub_zero]
    simp only [SmallBase.entryOf, multipleOf]
    split <;> simp only [tableF, add_smul, Finset.sum_smul, smul_assoc, ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [listed, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h.2 ((places _ false)[i]'(h.1 ▸ hi), (rowsOf v)[i]) (List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, h.1, min_self]; exact hi, by simp⟩)
    rw [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2]

def halvesFit (ok : ℕ → List W → List ℕ → Bool) (D : Dump) (x : List W) (v : List ℕ) : Bool :=
  (List.range ((D.comb 1).at'.length - 1)).all fun m => (List.range 2).all fun j => let size := ((D.comb 1).at'.getD (m + 1) 0 - (D.comb 1).at'.getD m 0) / 2 / D.form.limbs
    size != 0 && ok size (words x (D.form.half (0 + (D.comb 1).at'.getD m 0) size j)) (halfOf (D.comb 1).shape false ([0] :: (rowsOf v).flatMap fun q => [[q.1], [q.2]]) m j)

theorem Image.of {D : Dump} {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {x} (v : List ℕ) (h : entriesOk C (D.consts.shape 1) v)
    {test} (sound : ∀ k l t, test k l t = true → X.is k l t) (f : halvesFit test D x v) :
    Image C D X x := by
  simp only [halvesFit, List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at f
  let r := [0] :: (rowsOf v).flatMap fun q => [[q.1], [q.2]]
  have w : Written C D.consts 1 C.G r := written_of (by decide) h
  refine ⟨fun h => halfOf (D.comb 1).shape false r ((h - 100) / 2) (h % 2), Spread.comb (ok.of false) (by simp) (ok.writable 1 (by decide)) w (fun m _ => ?_) rfl,
    tablesGiven_holds fun m hm j hj => ?_⟩
  · exact ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩
  · simp only [Format.has, if_neg (f m hm j hj).1, show (100 + 2 * m + j - 100) / 2 = m by omega, show (100 + 2 * m + j) % 2 = j by omega]
    exact sound _ _ _ (f m hm j hj).2

/-- The words hold the entries of the public comb of G one after the other, as pick reads them, and behind them the start. -/
def PublicImage (C : Curve) (D : Dump) (X : Format C.p) (x : List W) : Prop := ∃ ι, HasPublic C D.consts ι 300 C.G ∧
  ∀ m ≤ (D.comb 0).shape.count, ∀ j < 2, ∀ e < (ι (300 + 2 * m + j)).length,
    X.rep 0 (words x (List.range' ((D.comb 0).at'.getD m 0 + D.form.entry * e + j * D.form.limbs) D.form.limbs)) ((ι (300 + 2 * m + j)).getD e 0 : ℕ)

def entriesFit (ok : List W → ℕ → Bool) (D : Dump) (x : List W) (v : List ℕ) : Bool :=
  (List.range ((D.comb 0).shape.count + 1)).all fun m => (List.range 2).all fun j =>
    (halfOf (D.comb 0).shape false ([0] :: (rowsOf v).flatMap fun q => [[q.1], [q.2]]) m j).zipIdx.all fun q =>
      ok ((x.drop ((D.comb 0).at'.getD m 0 + D.form.entry * q.2 + j * D.form.limbs)).take D.form.limbs) q.1

theorem PublicImage.of {D : Dump} {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {x : List W} (v : List ℕ) (h : entriesOk C (D.consts.shape 0) v) {test} (sound : ∀ l (v : ℕ), test l v = true → X.rep 0 l v) (f : entriesFit test D x v)
    (l : ∀ m ≤ (D.comb 0).shape.count, (D.comb 0).at'.getD m 0 + D.form.entry *
      (if m = (D.comb 0).shape.count then 1 else 2 ^ ((D.comb 0).shape.first (m + 1) - (D.comb 0).shape.first m - 1)) ≤ x.length ∧ 2 * D.form.limbs ≤ D.form.entry) :
    PublicImage C D X x := by
  refine ⟨fun h => halfOf (D.comb 0).shape false _ ((h - 300) / 2) (h % 2), (written_of (by decide) h).public (ok.of false) (ok.writable 0 (by decide)) (by decide)
    fun m _ => ⟨by congr 1 <;> omega, by congr 1 <;> omega⟩, fun m hm j hj e he => ?_⟩
  simp only [show (300 + 2 * m + j - 300) / 2 = m by omega, show (300 + 2 * m + j) % 2 = j by omega] at he ⊢
  simp only [entriesFit, List.all_eq_true, List.mem_range] at f
  have := sound _ _ (f m (Nat.lt_succ_of_le hm) j hj (_, e) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem he)))
  rw [List.getD_eq_getElem?_getD (i := e), List.getElem?_eq_getElem he, Option.getD_some]
  convert this using 1
  have lt : e < if m = (D.comb 0).shape.count then 1 else 2 ^ ((D.comb 0).shape.first (m + 1) - (D.comb 0).shape.first m - 1) := by simpa only [halfOf, List.length_map, List.length_range] using he
  have := Nat.mul_le_mul_left D.form.entry (Nat.succ_le_of_lt lt)
  have := Nat.mul_le_mul_right D.form.limbs (Nat.le_of_lt_succ hj)
  have := l m hm
  rw [Nat.mul_succ] at *
  have room : (D.comb 0).at'.getD m 0 + D.form.entry * e + j * D.form.limbs + D.form.limbs ≤ x.length := by omega
  dsimp only
  generalize (D.comb 0).at'.getD m 0 + D.form.entry * e + j * D.form.limbs = o at room
  refine List.ext_getElem (by simp [words]; omega) fun i a b => ?_
  simp only [words, List.length_map, List.length_range'] at a
  simp [words, List.getElem?_eq_getElem (show o + i < x.length by omega)]

omit rt in
/-- STATUS: witness: the classes of the portable formats rise. -/
theorem rises : format384.Rises ∧ format521.Rises := ⟨fun _ _ _ _ _ h => h, fun a b _ _ le h => format521.rep_mono (c := a) (by
  show (class521 a).le (class521 b)
  have m (k : ℕ) := Nat.mul_le_mul_right k le
  by_cases z : a = 0
  · by_cases y : b = 0
    · subst z y; decide +kernel
    · have (k : ℕ) := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero y)
      simp [Class.le, class521, z, y]
      have := this (2 ^ 58 + 2 ^ 14); have := this; omega
  · have := m (2 ^ 58 + 2 ^ 14); have := m (2 ^ 57 + 2 ^ 13)
    simp [Class.le, class521, z, show b ≠ 0 by omega]; omega) h⟩

end NistP.Small
