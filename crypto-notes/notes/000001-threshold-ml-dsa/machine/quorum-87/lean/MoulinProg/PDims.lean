import MoulinProg.PDims4
/-! The packed batch: sizes and places. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem mem_take_z {l : List Place} {i : Place} (h : i ∈ l) : ∀ n, i ∈ l.take n ↔ l.idxOf i < n := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp
    | succ n =>
      by_cases e : a = i
      · simp [e]
      · have := ih ((List.mem_cons.1 h).resolve_left (Ne.symm e)) n
        rw [List.take_succ_cons, List.mem_cons, List.idxOf_cons, ← Bool.cond_eq_ite, beq_false_of_ne e, cond_false, this]
        simp [Ne.symm e]
theorem sorted_le_z : ∀ (l : List Place) (b : Nat), b ≤ 128 → l.Pairwise (· < ·) → (∀ j ∈ l, b ≤ j.val ∧ j.val < 128) → l.length + b ≤ 128
  | [], _, h, _, _ => by simpa using h
  | a :: l, b, _, hp, h => by
    have ha := h a (List.mem_cons_self ..)
    have := sorted_le_z l (a.val + 1) (by omega) (List.pairwise_cons.1 hp).2 fun j hj =>
      ⟨(List.pairwise_cons.1 hp).1 j hj, (h j (List.mem_cons_of_mem _ hj)).2⟩
    rw [List.length_cons]; omega
section
variable {R : Par} {i : Place} (hp : R.pk) (hR : R.Ok)
include hp hR
theorem task_eq : R.task.m = R.places.length ∧ R.task.f = R.f ∧ R.task.κ = R.kap ∧ R.task.K = R.K ∧ R.task.w = R.S.length ∧
    R.task.m ≤ 128 ∧ R.task.k ≤ 8 ∧ R.places.take R.task.w = R.S ∧ R.D = R.places.take (2 * R.f + 1) ∧ R.places.take R.task.m = R.places ∧
    R.places.Nodup ∧ (∀ j ∈ R.places, j.val < 128) ∧ nAud R = R.task.Ka ∧ nPairs R = R.task.Kc ∧ R.k = 10 ∧ R.kind = .batch := by
  obtain ⟨p1, p2, p3, p4⟩ := hR.P_ok hp
  have k := (hR.K_ok hp.1).1
  have s := hR.S_len; have f := hR.f_pos
  have e : R.task.m = R.places.length ∧ R.task.f = R.f ∧ R.task.κ = R.kap ∧ R.task.k = R.K / 4 ∧ R.task.w = R.S.length := by
    unfold Par.task; rw [dif_pos ⟨f, p1, p2, s, by omega⟩]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a : ∀ j ∈ R.places, j.val < 128 := fun j hj => (List.mem_append.1 hj).elim (hR.S_old j) (p4 j)
  have l := sorted_le_z R.places 0 (by omega) p3 fun j hj => ⟨Nat.zero_le _, a j hj⟩
  have eK : R.task.K = 4 * R.task.k := rfl
  refine ⟨e.1, e.2.1, e.2.2.1, by omega, e.2.2.2.2, by omega, by omega, ?_, ?_, ?_, p3.imp fun h => Fin.ne_of_lt h, a, if_pos hp, if_pos hp,
    if_pos hp, hp.1⟩
  · rw [e.2.2.2.2]; exact List.take_left' rfl
  · unfold Par.D Par.places; rw [if_neg (by rw [hp.1]; exact nofun), List.take_append_of_le_length s]
  · rw [e.1]; exact List.take_length
theorem pos_iff (hi : i ∈ R.places) : (i ∈ R.S ↔ R.places.idxOf i < R.task.w) ∧ (i ∈ R.D ↔ R.places.idxOf i ≤ 2 * R.f) ∧
    R.places.idxOf i < R.task.m ∧ (i ∈ R.D → i ∈ R.S) ∧ ∀ j ∈ R.places, j ≠ i → j ∈ partners R i := by
  obtain ⟨e1, -, -, -, e5, -, -, e8, e9, -⟩ := task_eq hp hR
  have a : i ∈ R.S ↔ R.places.idxOf i < R.task.w := by rw [← mem_take_z hi, e8]
  have b : i ∈ R.D ↔ R.places.idxOf i ≤ 2 * R.f := by rw [e9, mem_take_z hi]; omega
  have s := hR.S_len
  refine ⟨a, b, e1 ▸ List.idxOf_lt_length_of_mem hi, fun h => a.2 (by have := b.1 h; omega), fun j hj hn => ?_⟩
  unfold partners; rw [if_pos (.inr hp)]; exact List.mem_filter.2 ⟨hj, by simpa using hn⟩
theorem pdims_spec {hd z : Vec} (hh : Params R i hd) (hz : z = Lang.zeros 64) (he : word hd 280 < 2 ^ 40) :
    j_pdims.Does O [] [z, hd] fun _ out => Dims R.task (word hd 280) (R.places.idxOf i) (out 0) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := task_eq hp hR
  obtain ⟨-, -, p3, -, p5, p6, p7, p8, p10⟩ := hh.par
  have l : R.places.length = R.S.length + R.N.length := List.length_append
  subst hz
  exact pdims_z O e6 (pos_iff hp hR hh.me).2.2.1 hh.size hh.bnd (by omega) (by omega) (by omega) (by omega) p10 (by omega) rfl he
theorem psize_spec {res hd : Vec} (hr : res.size = 4) (hh : Params R i hd) : j_psize.Does O [] [res, hd] fun _ out =>
    (out 0).size = 4 ∧ rd (out 0) 0 = 512 ∧ rd (out 0) 1 = es R.task ∧ rd (out 0) 2 = mx R.task := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := task_eq hp hR
  obtain ⟨-, -, p3, -, p5, p6, p7, p8, p10⟩ := hh.par
  have l : R.places.length = R.S.length + R.N.length := List.length_append
  have s := hh.size
  vc_start; vc
  vc_call (pdims_zero O e6 (pos_iff hp hR hh.me).2.2.1 hh.size hh.bnd (by omega) (by omega) (by omega) (by omega) p10 (by omega))
  have z54 : rd z 54 = es R.task := rd_of_toList h_j_pdims.eq
  have z53 : rd z 53 = mx R.task := rd_of_toList h_j_pdims.eq
  have sz : z.size = 64 := size_of_toList h_j_pdims.eq
  vc
  simp [rd_wr, hr, z53, z54]
theorem small : es R.task < 2 ^ 30 ∧ mx R.task + 4096 < 2 ^ 25 - 2 ^ 19 :=
  have e := task_eq hp hR
  have L := task_le R.task e.2.2.2.2.2.1
  ⟨by omega, by omega⟩
end
section
variable {T : Task} {e me : Nat} {z : Vec} (h : Dims T e me z)
include h
theorem Dims.size : z.size = 64 := size_of_toList h.eq
theorem Dims.bnd : Bnd z (2 ^ 41) := by
  have := Bnd.toArray (L := 2 ^ 41) (by decide) (dims_lt T h.hm h.me h.he)
  rwa [← h.eq, Array.toArray_toList] at this
theorem Dims.get : rd z 0 = T.m ∧ rd z 1 = T.f ∧ rd z 2 = T.κ ∧ rd z 3 = T.K ∧ rd z 4 = T.w ∧ rd z 5 = me ∧ rd z 6 = T.fb ∧ rd z 7 = T.c ∧
    rd z 8 = T.G ∧ rd z 9 = T.wd ∧ rd z 10 = T.b ∧ rd z 11 = T.R ∧ rd z 12 = T.Ka ∧ rd z 13 = T.Kc ∧ rd z 14 = T.nmx ∧ rd z 15 = T.nun ∧
    rd z 16 = nD T ∧ rd z 18 = T.n0 ∧ rd z 19 = T.n1 ∧ rd z 20 = T.n2 ∧ rd z 22 = T.M1 ∧ rd z 23 = T.M2 ∧ rd z 24 = base T ∧ rd z 25 = nS T ∧
    rd z 26 = baseW T ∧ rd z 27 = nW T ∧ rd z 28 = oS T ∧ rd z 29 = oU T ∧ rd z 32 = a0 T ∧ rd z 33 = a1 T ∧ rd z 34 = a2 T :=
  have g := fun k => rd_of_toList (i := k) h.eq
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15, g 16, g 18, g 19, g 20, g 22, g 23, g 24, g 25, g 26, g 27, g 28, g 29, g 32, g 33, g 34⟩
theorem Dims.places : rd z 35 = e ∧ rd z 36 = xB T e ∧ rd z 37 = xQ T e ∧ rd z 38 = xZ T e ∧ rd z 39 = xH T e ∧ rd z 40 = xL T e ∧
    rd z 41 = xM T e ∧ rd z 42 = xX' T e ∧ rd z 43 = xY' T e ∧ rd z 44 = xU T e ∧ rd z 45 = xN T e ∧ rd z 46 = xD T e ∧ rd z 47 = xX T e ∧
    rd z 48 = xY T e ∧ rd z 49 = xT T e ∧ rd z 50 = xV T e ∧ rd z 51 = xF T e ∧ rd z 52 = xG T e ∧ rd z 54 = es T ∧ rd z 56 = xC T e ∧
    rd z 58 = 0 :=
  have g := fun k => rd_of_toList (i := k) h.eq
  ⟨g 35, g 36, g 37, g 38, g 39, g 40, g 41, g 42, g 43, g 44, g 45, g 46, g 47, g 48, g 49, g 50, g 51, g 52, g 54, g 56, g 58⟩
theorem Dims.more : rd z 59 = nKit T.K ∧ rd z 60 = nExt T.K T.w ∧ nKit T.K ≤ 80 ∧ nExt T.K T.w ≤ 192850 :=
  have L := (task_le T h.hm).1
  ⟨rd_of_toList h.eq, rd_of_toList h.eq, nKit_le, nExt_le (by have := h.hm; omega)⟩
/-- Bounds on the sizes, products included. -/
theorem Dims.le : 1 ≤ T.κ ∧ T.κ ≤ 63 ∧ 2 ≤ T.wd ∧ T.wd ≤ 127 ∧ 5 ≤ T.c ∧ T.c ≤ 256 ∧ 1 ≤ T.G ∧ T.G ≤ 80 ∧ 4 ≤ T.K ∧ T.K ≤ 32 ∧ T.K = 4 * T.k ∧
    4 ≤ T.Ka ∧ T.Ka ≤ 8 ∧ T.Kc = T.K + T.Ka ∧ T.b ≤ 122880 ∧ T.R = 5600 * T.c + 356 * T.G ∧ T.fb ≤ 63 ∧ T.fb + 1 = T.f + T.κ ∧ 2 * T.fb + 1 ≤ T.m ∧
    T.wd + T.f = T.m ∧ 2 * T.f + 1 ≤ T.w ∧ T.w ≤ T.m ∧ 1 ≤ T.f ∧ T.M1 + T.M2 ≤ 7601 ∧ 1 ≤ T.M1 ∧ 1 ≤ T.M2 ∧ T.M1 = 972 ∧
    T.wd * T.nmx ≤ 152320 ∧ T.κ * T.b ≤ 152640 ∧ T.κ * (248 * T.G) ≤ 35624 ∧ T.wd * nD T < 2 ^ 22 ∧ nV T ≤ 2 ^ 21 ∧ nS T < 2 ^ 23 ∧
    nW T < 2 ^ 20 ∧ T.nmx ≤ a0 T ∧ T.κ * T.nun ≤ a1 T ∧ T.nmx + T.nun ≤ nD T ∧ es T < 2 ^ 30 := (task_le T h.hm).1
/-- Places among the values on S and on W. -/
theorem Dims.vals : T.n0 = T.wd * T.nmx + T.R + PM T + 36 ∧ PM T = 3 * T.b + 1642 * T.G ∧ base T + 12 = T.n0 ∧
    nS T = base T + 2 * T.R + T.b + PM T ∧ oU T = oS T + 3840 ∧ oE T = oU T + 648 * T.K + nExt T.K T.w ∧ oS T = T.wd * T.κ * T.nun ∧ oE T ≤ baseW T ∧
    baseW T + 12 = T.n1 ∧ nW T = baseW T + T.κ * T.b ∧ T.n2 = 3840 * T.Kc + 64 ∧ T.nrel = 2 * T.R + lb T 12 := task_vals T
end
theorem At.room {R : Par} {i : Place} {hd px sx z : Vec} (h : At R i hd px sx z) : Room R.task (eOf R) sx ∧ word hd 280 = eOf R ∧
    word hd 288 = top R.task (eOf R) ∧ word hd 272 = 293408 ∧ 8192 ≤ eOf R := by
  have a := h.hdr.out; have b := h.hdr.eng; have c := top_eq R.task (eOf R)
  have d : eOf R = outEnd R := rfl
  have d' : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  exact ⟨⟨h.hdr.bsx, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
/-- Another array of bytes of the same size serves as well. -/
theorem At.change {R : Par} {i : Place} {hd px sx z px' sx' : Vec} (h : At R i hd px sx z) (h1 : px'.size = px.size) (h2 : Bnd px' 256)
    (h3 : sx'.size = sx.size) (h4 : Bnd sx' 256) : At R i hd px' sx' z :=
  ⟨h.pk, { h.hdr with out := h1 ▸ h.hdr.out, eng := h3 ▸ h.hdr.eng, bpx := h2, bsx := h4 }, h.dims⟩
end Threshold.JPf.Pk
