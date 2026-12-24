import MoulinProg.SReadE
import MoulinProg.SReadF
/-! The test of the form of a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Rd

theorem oke_at {inp ix pl : Vec} {a c y : Nat} {g : Nat → Nat × Nat} (h : Cols pl c g) (hi : a + 256 ≤ ix.size)
    (e : ∀ j, j < 256 → rd ix (a + j) = bodyAt g y j) (bi : Bnd inp 256) (r : y + lenE g 256 ≤ inp.size ∧ inp.size < 2 ^ 40) (o : Nat) (eo : o = y) :
    j_oke.Does O [o] [inp, slice ix a 256, slice pl c 512] fun r _ => r = bit (SegE inp y g) := by
  subst eo; exact oke_run O _ _ _ _ g (rows hi e) h.pair h.2.1.slice bi r
theorem okv_at {inp : Vec} {s lo hi : Nat} {n : Nat × Nat} (bi : Bnd inp 256) (r : s + 8 + lenP n.1 + 3 * n.2 ≤ inp.size ∧ inp.size < 2 ^ 40)
    (hn : n.1 < 2 ^ 28 ∧ n.2 < 2 ^ 28) (hh : hi ≤ 16291530649) (o x y l u : Nat) (e : o = s + 8 ∧ x = n.1 ∧ y = n.2 ∧ l = lo ∧ u = hi) :
    j_okv.Does O [o, x, y, l, u] [inp] fun r _ => r = bit (SegV inp s n lo hi) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact okv_run O inp _ _ _ _ _ ⟨by omega, r⟩ hn.1 hn.2 bi hh
theorem okt_at {inp ix pl : Vec} {y : Nat} {t : Nat → Nat} (hi : ix.size = 256 ∧ ∀ j, j < 256 → rd ix j = tagAt t y j)
    (hp : pl.size = 256 ∧ ∀ j, j < 256 → rd pl j = t j) (bi : Bnd inp 256) (r : y + lenT t 256 ≤ inp.size ∧ inp.size < 2 ^ 40) (o : Nat) (eo : o = y) :
    j_okt.Does O [o] [inp, ix, pl] fun r _ => r = bit (SegT inp y t) := by
  subst eo; exact okt_run O _ _ _ _ t hi hp bi r
theorem bit_inst {p : Prop} {d d' : Decidable p} : @bit p d = @bit p d' := by rw [Subsingleton.elim d d']
theorem read_some {p : Plan} {b : Bytes} : ((p.read b).isSome = true ↔ ∃ y, p.Fits y ∧ p.wire y = b) ∧ ∀ y, p.read b = some y → p.Fits y ∧ p.wire y = b := by
  unfold Plan.read
  split
  · next h => exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun y e => by cases e; exact choose_spec h⟩
  · next h => exact ⟨⟨nofun, fun e => absurd e h⟩, nofun⟩

/-- The result is 1 exactly if inp is a reply of the form p, and then ix names the places of its parts. -/
theorem j_read.spec (p : Plan) (ix pl inp : Vec) (hi : ix.size = 1288) (hp : IsPlan p pl) (bi : Bnd inp 256) :
    j_read.Does O [] [ix, pl, inp] fun r out => (out 0).size = 1288 ∧ r = bit (p.read inp.toList).isSome ∧
      ∀ y, p.read inp.toList = some y → Located p y inp (out 0) := by
  have h := nums hp hp.2.2.1
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.head
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := h.ends
  have sz := h.size; have bp := h.bnd
  have b0 := bp 0; have b1 := bp 1; have b4 := bp 4; have b5 := bp 5; have b6 := bp 6; have b7 := bp 7; have b8 := bp 8; have b9 := bp 9
  have d1 : o1 p = 8 + lenP p.sum.1 + 3 * p.sum.2 := rfl
  have d2 : o2 p = o1 p + lenE (onN p.ent) 256 := rfl
  have d3 : o3 p = o2 p + lenW p.word := rfl
  have d4 : o4 p = o3 p + lenE (onN p.plain) 256 := rfl
  have d5 : o5 p = o4 p + lenE (onN p.kept) 256 := rfl
  have d6 : o6 p = o5 p + lenE (onN p.sym) 256 := rfl
  have d7 : o7 p = o6 p + (8 + lenP p.gS) := rfl
  have d8 : o8 p = o7 p + (8 + lenP p.gW.1 + 3 * p.gW.2) := rfl
  have d9 : o9 p = o8 p + lenT (flag p) 256 := rfl
  have l9 := n9 256 (Nat.le_refl _)
  have br : bit (p.roots = true) ≤ 1 := bit_le
  vc_start
  vc_step 1
  vc_call (offsets_at O p ix pl hi h)
  have X := h_j_offsets
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := X.head
  have xs := X.size
  have fin : inp.size < 2 ^ 40 → ∀ y, p.read inp.toList = some y → Located p y inp ix := fun s y e =>
    located (read_some.2 y e).1 (read_some.2 y e).2 bi s X
  vc_split
  · have tot : o9 p + p.key + 64 * p.rc = inp.size := by omega
    have s : inp.size < 2 ^ 40 := by omega
    vc_call (okv_at O (s := 0) (n := p.sum) (lo := bit (p.roots = true)) (hi := 16291530649 - 8145765324 * bit (p.roots = true)) bi
      ⟨by omega, s⟩ ⟨by omega, by omega⟩ (by omega))
    vc
    vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 0) (by decide)))
    rw [a0] at h_j_lenp
    vc_call (oke_at O h.ent (by omega) (fun j hj => (X.parts j hj).1) bi ⟨by omega, s⟩)
    vc_call (okw_run O inp (o2 p) _ _ _ bi (by rw [a3, a4]; exact ⟨h.word.1, h.word.2.1, h.word.2.2, by omega⟩) (by rw [a3, a4]; exact ⟨x1, show o2 p + lenW p.word ≤ _ by omega, s⟩))
    vc
    vc_call (oke_at O h.plain (by omega) (fun j hj => (X.parts j hj).2.1) bi ⟨by omega, s⟩)
    vc
    vc_call (tail_run O _ _ _ _ (rows (by omega) fun j hj => (X.parts j hj).2.1) h.plain.pair h.bnd.slice (by omega))
    vc_call (oke_at O h.kept (by omega) (fun j hj => (X.parts j hj).2.2.1) bi ⟨by omega, s⟩)
    vc
    vc_call (tail_run O _ _ _ _ (rows (by omega) fun j hj => (X.parts j hj).2.2.1) h.kept.pair h.bnd.slice (by omega))
    vc_call (oke_at O h.sym (by omega) (fun j hj => (X.parts j hj).2.2.2.1) bi ⟨by omega, s⟩)
    vc
    vc_call (okv_at O (s := o6 p) (n := (p.gS, 0)) (lo := 0) (hi := 16291530649) bi ⟨by dsimp only; omega, s⟩ ⟨by dsimp only; omega, by dsimp only; decide⟩ (Nat.le_refl _))
    vc_call (okv_at O (s := o7 p) (n := p.gW) (lo := 0) (hi := 16291530649) bi ⟨by omega, s⟩ ⟨by omega, by omega⟩ (Nat.le_refl _))
    vc
    vc_call (j_lenp.spec O _ (Nat.lt_trans (bp 6) (by decide)))
    rw [a6] at h_j_lenp
    vc_call (okt_at O (rows (by omega) fun j hj => (X.parts j hj).2.2.2.2) (rows (by omega) h.tag) bi ⟨by omega, s⟩)
    vc
    refine ⟨xs, ?_, fin s⟩
    rw [a3, a4] at h_j_okw
    rw [hok, hok_4, hok_3, hok_2, hok_1, hok_0, h_j_okv_0, h_j_oke_0, h_j_okw, h_j_oke_1, h_j_oke_2, h_j_oke, h_j_okv_1, h_j_okv, h_j_okt,
      band, band, band, band, band, band, band, band]
    exact bit_congr (by rw [read_some.1, exists_iff bi tot]; simp only [and_assoc])
  · vc
    have no : ¬ (p.read inp.toList).isSome = true := fun e => by
      obtain ⟨y, f, w⟩ := read_some.1.1 e
      have := wire_len f
      rw [w, length_toList'] at this
      omega
    exact ⟨xs, (bit_neg no).symm, fun y e => absurd (by rw [e]; rfl) no⟩
/-- base 16 gives the form of the reply to an Echo, base 1552 that to a Spread, among the places G. -/
theorem j_form.spec (R : Par) (i : Place) (pl hd : Vec) (a n np nq base key rc : Nat) (h : Params R i hd) (hs : R.places.Pairwise (· < ·))
    (hz : pl = Lang.zeros 2320) (ha : a + n ≤ R.places.length) (hb : base = 16 ∨ base = 1552)
    (hn : np < 2 ^ 26 ∧ nq < 2 ^ 26 ∧ key < 2 ^ 26 ∧ rc < 2 ^ 26) :
    j_form.Does O [a, n, np, nq, base, key, rc] [pl, hd] fun _ out => IsPlan (if base = 16 then
      { ent := on (span R a n) (np, nq), tag := fun j => j ∈ span R a n ∧ j ≠ i, key := key, rc := rc } else
      { sym := on ((span R a n).filter (· ≠ i)) (np, nq), tag := fun j => j ∈ span R a n ∧ j ≠ i, key := key, rc := rc }) (out 0) := by
  refine (form_run O R i pl hd a n np nq base key rc h hz ha hb).mono fun _ out ⟨v, sv, F, e⟩ => ?_
  rw [e]
  have g : ∀ x, x ≠ 8 → x ≠ 9 → rd (wr (wr v 8 key) 9 rc) x = rd v x := fun x u w => by rw [rd_wr_ne w, rd_wr_ne u]
  have z : ∀ x, x < 2064 → x < base ∨ base + 512 ≤ x → x ≠ 8 → x ≠ 9 → rd (wr (wr v 8 key) 9 rc) x = 0 := fun x u w s t => by
    rw [g x s t, F x, if_neg fun ⟨_, _, _, _⟩ => by omega, if_neg fun ⟨j, _, _, _⟩ => by have := j.isLt; omega,
      if_neg fun ⟨j, _, _, _⟩ => by have := j.isLt; omega]
  have ent : ∀ (j : Place) c, c = base + 1 → (rd (wr (wr v 8 key) 9 rc) (base + 2 * j.val), rd (wr (wr v 8 key) 9 rc) (c + 2 * j.val)) =
      if j ∈ span R a n ∧ (j ≠ i ∨ base = 16) then (np, nq) else (0, 0) := fun j c hc => by
    have := j.isLt
    have same : ∀ d, (∃ k ∈ span R a n, (k ≠ i ∨ base = 16) ∧ base + 2 * j.val + d = base + 2 * k.val + d) ↔ j ∈ span R a n ∧ (j ≠ i ∨ base = 16) :=
      fun d => ⟨fun ⟨k, u, w, x⟩ => (show k = j from Fin.ext (by omega)) ▸ ⟨u, w⟩, fun m => ⟨j, m.1, m.2, rfl⟩⟩
    have e1 : rd v (base + 2 * j.val) = if j ∈ span R a n ∧ (j ≠ i ∨ base = 16) then np else 0 := by
      rw [F, if_neg fun ⟨_, _, _, _⟩ => by omega]
      by_cases m : j ∈ span R a n ∧ (j ≠ i ∨ base = 16)
      · rw [if_pos ⟨j, m.1, m.2, rfl⟩, if_pos m]
      · rw [if_neg (c := ∃ k ∈ span R a n, (k ≠ i ∨ base = 16) ∧ base + 2 * j.val = base + 2 * k.val) fun u => m ((same 0).1 u), if_neg fun ⟨_, _, _, _⟩ => by omega, if_neg m]
    have e2 : rd v (base + 2 * j.val + 1) = if j ∈ span R a n ∧ (j ≠ i ∨ base = 16) then nq else 0 := by
      rw [F, if_neg fun ⟨_, _, _, _⟩ => by omega, if_neg fun ⟨_, _, _, _⟩ => by omega]
      by_cases m : j ∈ span R a n ∧ (j ≠ i ∨ base = 16)
      · rw [if_pos ((same 1).2 m), if_pos m]
      · rw [if_neg fun u => m ((same 1).1 u), if_neg m]
    rw [g _ (by omega) (by omega), g _ (by omega) (by omega), hc, Nat.add_right_comm, e1, e2]
    split <;> rfl
  have tg : ∀ j : Place, rd (wr (wr v 8 key) 9 rc) (2064 + j.val) = bit (j ∈ span R a n ∧ j ≠ i) := fun j => by
    rw [g _ (by omega) (by omega), F]
    by_cases m : j ∈ span R a n ∧ j ≠ i
    · rw [if_pos ⟨j, m.1, m.2, rfl⟩, bit_pos m]
    · rw [if_neg fun ⟨k, u, w, x⟩ => m ((show k = j from Fin.ext (by omega)) ▸ ⟨u, w⟩), if_neg fun ⟨k, _, _, _⟩ => by have := k.isLt; omega,
        if_neg fun ⟨k, _, _, _⟩ => by have := k.isLt; omega, bit_neg m]
  have k8 : rd (wr (wr v 8 key) 9 rc) 8 = key := by rw [rd_wr_ne (by omega), rd_wr_same (by omega)]
  have k9 : rd (wr (wr v 8 key) 9 rc) 9 = rc := rd_wr_same (by rw [size_wr]; omega)
  have bv : Bnd v (2 ^ 26) := fun x => by rw [F x]; repeat' split
                                          all_goals omega
  have zz : ∀ x y, x < y → y < 2064 → y < base ∨ base + 512 ≤ x → 9 < x ∨ y < 8 →
      (rd (wr (wr v 8 key) 9 rc) x, rd (wr (wr v 8 key) 9 rc) y) = (0, 0) := fun x y s t u w => by
    rw [z x (by omega) (by omega) (by omega) (by omega), z y t (by omega) (by omega) (by omega)]
  have pe : ∀ P : Plan, P.sum = (0, 0) → P.word = (0, 0) → P.gS = 0 → P.gW = (0, 0) → P.plain = (fun _ => (0, 0)) → P.kept = (fun _ => (0, 0)) →
      PlanS P (wr (wr v 8 key) 9 rc) → IsPlan P (wr (wr v 8 key) 9 rc) := fun P p1 p2 p3 p4 p5 p6 s => by
    refine ⟨⟨by simp [sv], ?_, ?_, ?_, ?_, fun j => ?_⟩, s, (bv.wr hn.2.2.1).wr hn.2.2.2, by rw [p2]; decide, fun _ => by rw [p2], fun u => by rw [p2] at u; cases u⟩
    · rw [p1]; exact zz _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [p2]; exact zz _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [p3]; exact z _ (by omega) (by omega) (by omega) (by omega)
    · rw [p4]; exact zz _ _ (by omega) (by omega) (by omega) (by omega)
    · have := j.isLt
      rw [p5, p6]
      exact ⟨zz _ _ (by omega) (by omega) (by omega) (by omega), zz _ _ (by omega) (by omega) (by omega) (by omega)⟩
  have r2 : rd (wr (wr v 8 key) 9 rc) 2 = bit (false = true) := z 2 (by omega) (by omega) (by omega) (by omega)
  rcases hb with rfl | rfl
  · rw [if_pos rfl]
    refine pe _ rfl rfl rfl rfl rfl rfl ⟨r2, k8, k9, fun j => ⟨?_, ?_, (tg j).trans bit_inst⟩⟩
    · rw [ent j 17 rfl]; simp only [on, or_true, and_true]
    · have := j.isLt; exact zz _ _ (by omega) (by omega) (by omega) (by omega)
  · rw [if_neg (by decide)]
    refine pe _ rfl rfl rfl rfl rfl rfl ⟨r2, k8, k9, fun j => ⟨?_, ?_, (tg j).trans bit_inst⟩⟩
    · have := j.isLt; exact zz _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [ent j 1553 rfl]; simp [on]
end Threshold.JPf
