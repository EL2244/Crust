import Refine.GyreHelped.Proof.KeyRows
/-! # The responses of round 2 and the key columns -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

variable {P : Setting} {p : key.Public}

theorem row_smul {n : ℕ} (w : Fq) (v : Vec n Fq) (j : Fin n) : elt (w • v) j = fun k => elt v j k * w :=
  funext fun _ => mul_comm _ _
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  funext i
  rw [← elt_split (A.app _) i, ← elt_split (scale c (A.app v)) i]
  refine congrFun (Fips204.Ntt.ntt_injective ?_) _
  rw [ntt_scale, Fips204.Ntt.ntt_app, Fips204.Ntt.ntt_app, mul_sum]
  exact sum_congr rfl fun j _ => by rw [ntt_scale, mul_left_comm]

/-- One row times the weight. -/
theorem weigh_row {f w} (l : U32) (s : Array Poly 5#usize) (i : Usize) (hi : i.val < 5) (hl : Is l w) (hs : Row s.val[i.val]! f) :
    sign.responses_loop0_loop0 ⟨0#usize, 256#usize⟩ l s i ⦃ r => ∃ a, Row a (fun k => f k * w) ∧ r = s.set i a ⦄ := by
  unfold sign.responses_loop0_loop0
  refine index_loop _ (fun n x => ∃ a, x = s.set i a ∧ ∀ k : Fin 256, Is a.val[k.val]! (if k.val < n then f k * w else f k))
    _ _ _ _ (by simp) ⟨s.val[i.val]!, ?_, fun k => by simpa using hs.is k⟩ ?_ ?_
  · apply Aeneas.Std.Array.ext
    simp [getElem!_pos s.val i.val (by simpa using hi)]
  · rintro j it it' _ hj e ⟨a, rfl, h⟩
    have hj : j.val < 256 := hj
    simp only [sign.responses_loop0_loop0.body, e, bind_tc_ok]
    step with Mldsa.read_spec (s.set i a) i hi as ⟨u, hu⟩
    rw [Mldsa.set_get _ _ _ _ hi, if_pos rfl] at hu
    step with Mldsa.read_spec u j hj as ⟨x, hx⟩
    have h1 := h ⟨j.val, hj⟩
    rw [if_neg (by simp), ← hu, ← hx] at h1
    step with mul_is h1 hl as ⟨y, hy⟩
    step as ⟨a1, back, e1, e2⟩
    have : a1 = a := by rw [e1]; simp
    step as ⟨a2, e3⟩
    refine ⟨_, rfl, a2, by rw [e2]; apply Aeneas.Std.Array.ext; simp, fun k => ?_⟩
    rw [e3, this, Mldsa.set_get _ _ _ _ hj]
    by_cases c : k.val = j.val
    · rw [if_pos c, if_pos (by omega), show k = ⟨j.val, hj⟩ from Fin.ext c]; exact hy
    · rw [if_neg c]
      have := h k
      rwa [if_congr (show k.val < j.val ↔ k.val < j.val + 1 by omega) rfl rfl] at this
  · rintro it it' _ e ⟨a, rfl, h⟩
    simp only [sign.responses_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, a, row_of fun k => by simpa using h k, rfl⟩

theorem share_xi {N : ℕ} {l S} {s : Share N} (h : Holds l (s.flat S)) (i : Fin 5) (j : Fin 256) :
    Is l[256 * i.val + j.val]! (elt s.1 i j) := by
  have := h.get (i := 256 * i.val + j.val) (by rw [Share.flat_length]; omega)
  simp only [Share.flat, List.append_assoc] at this
  rwa [List.getElem_append_left (by rw [List.length_ofFn]; omega), List.getElem_ofFn, ← elt_eq s.1 i j _ rfl] at this
theorem share_x {N : ℕ} {l S} {s : Share N} (h : Holds l (s.flat S)) (i : Fin 6) (j : Fin 256) :
    Is l[1280 + 256 * i.val + j.val]! (elt s.2.1 i j) := by
  have := h.get (i := 1280 + 256 * i.val + j.val) (by rw [Share.flat_length]; omega)
  simp only [Share.flat, List.append_assoc] at this
  rwa [List.getElem_append_right (by rw [List.length_ofFn]; omega), List.getElem_append_left (by simp only [List.length_ofFn]; omega),
    List.getElem_ofFn, ← elt_eq s.2.1 i j _ (by simp only [List.length_ofFn]; omega)] at this

/-- This signer's shares of `ψ(c)` and `ψ'(c) + 16 c t`, before the pad. -/
theorem responses_spec [Wide] {y : HolderKey P} {a : Attempt P} {c w} (k) (sh) (l : U32) (ch) (hp : IsPublic p P)
    (hk : IsHolderKey k y) (hs : IsShare sh a) (hl : Is l w) (hc : IsHat ch c) : sign.responses p k sh l ch ⦃ r =>
      Holds r.val (ofFn (a.share.1 + 8 • scale c (w • y.s1)) ++ ofFn (a.share.2.1 + 16 • P.a.2.app (scale c (w • y.s1)))) ⦄ := by
  have := Wide.max
  have ls : 3764 ≤ sh.values.val.length := by rw [hs.share.length, Share.flat_length]; omega
  obtain ⟨A, _, hA, eA⟩ := hp.matrix
  have l0 (s) : sign.responses_loop0 ⟨0#usize, 5#usize⟩ k l s ⦃ r => ∀ j : Fin 5, Row r.val[j.val]! (ntt (elt (w • y.s1) j)) ⦄ := by
    unfold sign.responses_loop0
    refine spec_mono (fill_loop _ (fun j a => ∀ hj : j < 5, Row a (ntt (elt (w • y.s1) ⟨j, hj⟩))) _ _ s (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' z _ hi en _ _
      have hi : i.val < 5 := hi
      simp only [sign.responses_loop0.body, en, bind_tc_ok]
      step with poly_of_spec k.s1.deref i ⟨i.val, hi⟩ (by rw [deref_val]; exact hk.s1) rfl as ⟨u, hu⟩
      step as ⟨z1, e1⟩
      step with weigh_row l z1 i hi hl (by rw [e1, Mldsa.set_get _ _ _ _ hi, if_pos rfl]; exact hu) as ⟨b, z2, hb, e2⟩
      step as ⟨a1, back, e3, e4⟩
      have : a1 = b := by rw [e3]; simp [e2]
      step with ntt_row (this ▸ hb) as ⟨x, hx⟩
      refine ⟨x, fun _ => by rwa [row_smul], ?_⟩
      rw [e4, e2, e1]
      congr 2
      apply Aeneas.Std.Array.ext
      simp
    · intro it it' x e
      simp [sign.responses_loop0.body, e]
    · exact fun r h j => h.1 j (by simp) j.isLt j.isLt
  have r1 (i : Usize) (hi : i.val < 5) (x : alloc.vec.Vec U32) (u : Poly) (f) (hx : x.val.length < 3000) (hu : Row u f) :
      sign.responses_loop1_loop0 ⟨0#usize, 256#usize⟩ sh x i u ⦃ r => ∃ x' l, r = (sh, x') ∧ x'.val = x.val ++ l ∧ l.length = 256 ∧
        ∀ j < 256, ∀ hj, Is l[j]! (elt a.share.1 ⟨i.val, hi⟩ ⟨j, hj⟩ + (8 : ℕ) * f ⟨j, hj⟩) ⦄ := by
    unfold sign.responses_loop1_loop0
    refine append_loop' _ id (fun x => (sh, x)) (fun j v => ∀ hj, Is v (elt a.share.1 ⟨i.val, hi⟩ ⟨j, hj⟩ + (8 : ℕ) * f ⟨j, hj⟩)) _ x ?_ ?_
    · intro j it it' z hj en hz
      have hj : j.val < 256 := hj
      have : sign.AT_XI.val = 0 := by simp [sign.AT_XI]
      simp only [sign.responses_loop1_loop0.body, en, bind_tc_ok, id]
      step as ⟨u1, h1⟩
      step as ⟨u2, h2⟩
      step as ⟨u3, h3⟩
      step as ⟨u4, h4⟩
      have h4' := share_xi hs.share ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [show 256 * i.val + j.val = u3.val by omega, getElem!_pos _ _ (by omega), ← h4] at h4'
      step with read_is j hj hu as ⟨u5, h5⟩
      step with mul_is (is_lit 8#u32 8 rfl (by decide)) h5 as ⟨u6, h6⟩
      step with add_is h4' h6 as ⟨u7, h7⟩
      step as ⟨u8, h8⟩
      exact ⟨u7, u8, fun _ => h7, h8, rfl⟩
    · intro it it' x e
      simp [sign.responses_loop1_loop0.body, e]
  have r2 (i : Usize) (hi : i.val < 6) (x : alloc.vec.Vec U32) (u : Poly) (f) (hx : x.val.length < 3000) (hu : Row u f) :
      sign.responses_loop2_loop0 ⟨0#usize, 256#usize⟩ sh x i u ⦃ r => ∃ x' l, r = (sh, x') ∧ x'.val = x.val ++ l ∧ l.length = 256 ∧
        ∀ j < 256, ∀ hj, Is l[j]! (elt a.share.2.1 ⟨i.val, hi⟩ ⟨j, hj⟩ + (16 : ℕ) * f ⟨j, hj⟩) ⦄ := by
    unfold sign.responses_loop2_loop0
    refine append_loop' _ id (fun x => (sh, x)) (fun j v => ∀ hj, Is v (elt a.share.2.1 ⟨i.val, hi⟩ ⟨j, hj⟩ + (16 : ℕ) * f ⟨j, hj⟩)) _ x ?_ ?_
    · intro j it it' z hj en hz
      have hj : j.val < 256 := hj
      have : sign.AT_X.val = 1280 := by simp [sign.AT_X, key.N1]
      simp only [sign.responses_loop2_loop0.body, en, bind_tc_ok, id]
      step as ⟨u1, h1⟩
      step as ⟨u2, h2⟩
      step as ⟨u3, h3⟩
      step as ⟨u4, h4⟩
      have h4' := share_x hs.share ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [show 1280 + 256 * i.val + j.val = u3.val by omega, getElem!_pos _ _ (by omega), ← h4] at h4'
      step with read_is j hj hu as ⟨u5, h5⟩
      step with mul_is (is_lit 16#u32 16 rfl (by decide)) h5 as ⟨u6, h6⟩
      step with add_is h4' h6 as ⟨u7, h7⟩
      step as ⟨u8, h8⟩
      exact ⟨u7, u8, fun _ => h7, h8, rfl⟩
    · intro it it' x e
      simp [sign.responses_loop2_loop0.body, e]
  have l1 (s : Array Poly 5#usize) (h : ∀ j : Fin 5, Row s.val[j.val]! (ntt (elt (w • y.s1) j))) (o : alloc.vec.Vec U32) (ho : o.val = []) :
      sign.responses_loop1 ⟨0#usize, 5#usize⟩ sh ch s o ⦃ r => r.1 = sh ∧ Holds r.2.val (ofFn (a.share.1 + 8 • scale c (w • y.s1))) ⦄ := by
    unfold sign.responses_loop1
    refine spec_mono (rows_loop' _ (fun x => (sh, x)) (fun x => (sh, x)) 256
      (fun i j v => ∀ hi hj, Is v (elt (a.share.1 + 8 • scale c (w • y.s1)) ⟨i, hi⟩ ⟨j, hj⟩)) _ o ?_ ?_) ?_
    · intro i it it' x hi e hx
      have hi : i.val < 5 := hi
      simp only [sign.responses_loop1.body, e, bind_tc_ok]
      step with read_row s i (by simp) hi h as ⟨u, hu⟩
      step with product_row hc hu as ⟨v, hv⟩
      step with intt_row hv as ⟨t, ht⟩
      rw [intt_scale] at ht
      refine spec_bind (r1 i hi x t _ (by rw [hx, ho]; simp; omega) ht) ?_
      rintro _ ⟨x', l, rfl, g1, g2, g3⟩
      simp only [wipe_row, bind_tc_ok, spec_ok]
      refine ⟨l, x', g2, fun j hj _ _ => ?_, g1, rfl⟩
      convert g3 j hj hj using 1
      simp only [elt, Pi.add_apply]
      rw [Pi.smul_apply, nsmul_eq_mul]
    · intro it it' x e
      simp [sign.responses_loop1.body, e]
    · rintro _ ⟨x, l, rfl, h1, h2, h3⟩
      rw [ho] at h1
      exact ⟨rfl, h1 ▸ holds_rows h2 fun i j => h3 i i.isLt j j.isLt _ _⟩
  have l2 (s : Array Poly 6#usize) (h : ∀ j : Fin 6, Row s.val[j.val]! (ntt (elt (P.a.2.app (w • y.s1)) j))) (o : alloc.vec.Vec U32)
      (ho : o.val.length = 1280) : sign.responses_loop2 ⟨0#usize, 6#usize⟩ sh ch s o ⦃ r => ∃ l, r.val = o.val ++ l ∧
        Holds l (ofFn (a.share.2.1 + 16 • P.a.2.app (scale c (w • y.s1)))) ⦄ := by
    unfold sign.responses_loop2
    refine spec_mono (rows_loop' _ (fun x => (sh, x)) id 256
      (fun i j v => ∀ hi hj, Is v (elt (a.share.2.1 + 16 • P.a.2.app (scale c (w • y.s1))) ⟨i, hi⟩ ⟨j, hj⟩)) _ o ?_ ?_) ?_
    · intro i it it' x hi e hx
      have hi : i.val < 6 := hi
      simp only [sign.responses_loop2.body, e, bind_tc_ok]
      step with read_row s i (by simp) hi h as ⟨u, hu⟩
      step with product_row hc hu as ⟨v, hv⟩
      step with intt_row hv as ⟨t, ht⟩
      rw [intt_scale, ← app_scale] at ht
      refine spec_bind (r2 i hi x t _ (by omega) ht) ?_
      rintro _ ⟨x', l, rfl, g1, g2, g3⟩
      simp only [wipe_row, bind_tc_ok, spec_ok]
      refine ⟨l, x', g2, fun j hj _ _ => ?_, g1, rfl⟩
      convert g3 j hj hj using 1
      simp only [elt, Pi.add_apply]
      rw [Pi.smul_apply, nsmul_eq_mul]
    · intro it it' x e
      simp [sign.responses_loop2.body, e]
    · rintro _ ⟨x, l, rfl, h1, h2, h3⟩
      exact ⟨l, h1, holds_rows h2 fun i j => h3 i i.isLt j j.isLt _ _⟩
  unfold sign.responses
  step with l0 as ⟨s1, g1⟩
  step as ⟨s, es⟩
  step as ⟨t, back, et, eb⟩
  step with times_ntt_rows p.stock.a s t hA (by simp [es]) (by simpa [es] using g1) (by simp [et]) as ⟨u, g2, g3⟩
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have n2 : key.N2.val = 1536 := by simp [key.N2]
  step as ⟨i, hi⟩
  step with l1 s1 g1 (alloc.vec.Vec.with_capacity U32 i) rfl as ⟨sh', o1, g4, g5⟩
  rw [g4]
  have eu : (back u).val = u.val := by simp [eb, g2]
  step with l2 (back u) (by rw [eu, ← eA]; exact g3) o1 g5.len as ⟨l, o2, g6, g7⟩
  simp only [wipe_rows, bind_tc_ok, spec_ok, g6]
  exact g5.append g7

/-! ## The key columns -/
theorem sigma_spec {s : Vec 5 Fq} (v : Slice U32) (hp : IsPublic p P) (hv : Holds v.val (ofFn s)) : key.sigma p v ⦃ r =>
    HoldsF r.val (ofFn fun a : Fin 256 => pack (0, 8 • s, 16 • P.a.2.app s) ⟨28 + a, by omega⟩) ⦄ := by
  have := usize_big
  obtain ⟨A, _, hA, eA⟩ := hp.matrix
  have l0 (z) : key.sigma_loop0 ⟨0#usize, 5#usize⟩ v z ⦃ r => ∀ j : Fin 5, Row r.val[j.val]! (ntt (elt s j)) ⦄ := by
    unfold key.sigma_loop0
    refine spec_mono (fill_loop _ (fun j a => ∀ hj : j < 5, Row a (ntt (elt s ⟨j, hj⟩))) _ _ z (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' z _ hi en _ _
      have hi : i.val < 5 := hi
      simp only [key.sigma_loop0.body, en, bind_tc_ok]
      step with poly_of_spec v i ⟨i.val, hi⟩ hv rfl as ⟨a, ha⟩
      exact spec_mono (hat_turn (fun z => cont (it', z)) z a i _ ha (by simp; omega)) fun _ ⟨w, h1, h2⟩ => ⟨w, fun _ => h1, h2⟩
    · intro it it' x e
      simp [key.sigma_loop0.body, e]
    · exact fun r h j => h.1 j (by simp) j.isLt j.isLt
  unfold key.sigma
  step with l0 as ⟨s1, g1⟩
  step as ⟨t0, es⟩
  step as ⟨t, back, et, eb⟩
  step with times_ntt_rows p.stock.a t0 t hA (by simp [es]) (by simpa [es] using g1) (by simp [et]) as ⟨u, g2, g3⟩
  have eu : (back u).val = u.val := by simp [eb, g2]
  rw [eA, ← eu] at g3
  generalize back u = s2 at g3
  have l1 : key.sigma_loop1 ⟨0#usize, 256#usize⟩ s1 s2 (alloc.vec.Vec.with_capacity _ 256#usize) ⦃ r => r.val.length = 256 ∧
      ∀ j < 256, ∀ hj : j < 256, IsF r.val[j]! (pack (0, 8 • s, 16 • P.a.2.app s) ⟨28 + j, by omega⟩) ⦄ := by
    unfold key.sigma_loop1
    refine push_loop _ (fun j a => ∀ hj : j < 256, IsF a (pack (0, 8 • s, 16 • P.a.2.app s) ⟨28 + j, by omega⟩)) _ _ rfl ?_ ?_
    · intro i it it' z hi en hz
      have hi : i.val < 256 := hi
      simp only [key.sigma_loop1.body, en, bind_tc_ok]
      have a1 (x) : key.sigma_loop1_loop0 ⟨0#usize, 5#usize⟩ s1 i x ⦃ r =>
          ∀ j : Fin 5, Is r.val[j.val]! ((8 : ℕ) * ntt (elt s j) ⟨i.val, hi⟩) ⦄ := by
        unfold key.sigma_loop1_loop0
        refine spec_mono (fill_loop _ (fun j a => ∀ hj : j < 5, Is a ((8 : ℕ) * ntt (elt s ⟨j, hj⟩) ⟨i.val, hi⟩)) _ _ x
          (by simp) (by simp) ?_ ?_) ?_
        · intro k it it' z _ hk en _ _
          have hk : k.val < 5 := hk
          simp only [key.sigma_loop1_loop0.body, en, bind_tc_ok]
          step with read_row s1 k (by simp) hk g1 as ⟨a, ha⟩
          step with read_is i hi ha as ⟨b, hb⟩
          step with mul_is (is_lit 8#u32 8 rfl (by decide)) hb as ⟨c, hc⟩
          step as ⟨d, hd⟩
          exact ⟨c, fun _ => hc, by rw [hd]⟩
        · intro it it' x e
          simp [key.sigma_loop1_loop0.body, e]
        · exact fun r h j => h.1 j (by simp) j.isLt j.isLt
      have a2 (x) : key.sigma_loop1_loop1 ⟨0#usize, 6#usize⟩ s2 i x ⦃ r =>
          (∀ j : Fin 6, Is r.val[5 + j.val]! ((16 : ℕ) * ntt (elt (P.a.2.app s) j) ⟨i.val, hi⟩)) ∧ ∀ j < 5, r.val[j]! = x.val[j]! ⦄ := by
        unfold key.sigma_loop1_loop1
        refine spec_mono (fill_at _ id 5 (fun j a => ∀ hj : j < 6, Is a ((16 : ℕ) * ntt (elt (P.a.2.app s) ⟨j, hj⟩) ⟨i.val, hi⟩)) _ x
          (by simp) ?_ ?_) ?_
        · intro k it it' z hk en _
          have hk : k.val < 6 := hk
          simp only [key.sigma_loop1_loop1.body, en, bind_tc_ok]
          step with read_row s2 k (by simp) hk g3 as ⟨a, ha⟩
          step with read_is i hi ha as ⟨b, hb⟩
          step with mul_is (is_lit 16#u32 16 rfl (by decide)) hb as ⟨c, hc⟩
          step as ⟨d, hd⟩
          step as ⟨e, he⟩
          exact ⟨d, c, hd, fun _ => hc, by rw [he]⟩
        · intro it it' x e
          simp [key.sigma_loop1_loop1.body, e]
        · rintro _ ⟨r, rfl, h1, h2⟩
          exact ⟨fun j => h1 j j.isLt j.isLt, fun j hj => h2 j (.inl hj)⟩
      step with a1 as ⟨x1, b1⟩
      step with a2 as ⟨x2, b2, b3⟩
      step as ⟨c, hc⟩
      refine ⟨x2, c, fun _ => ?_, hc, rfl⟩
      rw [pack_slot _ _ (by simp)]
      refine isF_slot fun b => ?_
      simp only [Nat.add_sub_cancel_left]
      have e {n : ℕ} (m : ℕ) (w : Vec n Fq) (j : Fin n) (k) : ntt (elt (m • w) j) k = m * ntt (elt w j) k := by
        rw [← Fips204.Ntt.ntt_smul]
        exact congrArg (ntt · _) (funext fun _ => nsmul_eq_mul _ _)
      split_ifs with c
      · rw [b3 b c, e]; exact b1 ⟨b, c⟩
      · have := b2 ⟨b - 5, by omega⟩
        rw [e]
        rwa [show 5 + (b.val - 5) = b by omega] at this
    · intro it it' x e
      simp [key.sigma_loop1.body, e]
  step with l1 as ⟨o, g4, g5⟩
  simp only [wipe_rows, bind_tc_ok, spec_ok]
  exact holdsF_ofFn g4 fun j => g5 j j.isLt j.isLt

theorem ntt_single (k a : Fin 256) : ntt (fun i => ((Pi.single k 1 : Fin 256 → ℤ) i : Fq)) a = Fips204.Ntt.root a ^ (k : ℕ) := by
  rw [ntt, sum_eq_single k (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp
theorem column_eq (A : Mat) (s : Pair) (k : Fin 256) (a : Fin 284) : Layer.column lock A s k a =
    if h : a.val < 28 then 0 else Fips204.Ntt.root (a.val - 28) ^ (k : ℕ) • pack (0, 8 • modq s.1, 16 • A.app (modq s.1)) a := by
  show pack _ a = _
  split_ifs with h
  · rw [pack_head _ _ h]; simp [elem]
  · rw [pack_slot _ _ (by omega), pack_slot _ _ (by omega), ← elem_smul]
    refine congrArg elem (funext fun b => ?_)
    have e {n : ℕ} (m : ℕ) (w : Vec n Fq) (j : Fin n) (i) : ntt (elt (m • scale (Pi.single k 1) w) j) i =
        Fips204.Ntt.root i ^ (k : ℕ) * ntt (elt (m • w) j) i := by
      have f (w : Vec n Fq) : ntt (elt (m • w) j) i = m * ntt (elt w j) i := by
        rw [← Fips204.Ntt.ntt_smul]
        exact congrArg (ntt · _) (funext fun _ => nsmul_eq_mul _ _)
      rw [f, f, ntt_scale, Pi.mul_apply, ntt_single, mul_left_comm]
    simp only [Pi.smul_apply, smul_eq_mul, app_scale]
    split_ifs <;> exact e _ _ _ _
theorem sum_slots (f : Fin 284 → F11) (h : ∀ a : Fin 284, a.val < 28 → f a = 0) :
    ∑ a, f a = ∑ a : Fin 256, f ⟨28 + a, by omega⟩ := by
  rw [show ∑ a, f a = ∑ a : Fin (28 + 256), f a from rfl, Fin.sum_univ_add, sum_eq_zero fun a _ => h _ a.isLt, zero_add]
  rfl
/-- Every family of 256 elements is the image of one held by slot. -/
theorem slots_onto (x : Fin 256 → F11) : ∃ σ : Fin 256 → F11, ∀ k : Fin 256, ∑ a : Fin 256, Fips204.Ntt.root a ^ (k : ℕ) • σ a = x k := by
  let f (σ : Fin 256 → F11) (k : Fin 256) : F11 := ∑ a : Fin 256, Fips204.Ntt.root a ^ (k : ℕ) • σ a
  have inj : Function.Injective f := fun σ σ' h => funext fun a => by
    have pair (σ : Fin 256 → F11) (c : Fin 256 → Fq) : ∑ k, c k • f σ k = ∑ b, ntt c b • σ b := by
      simp only [f, ntt, smul_sum, sum_smul, mul_smul]
      exact sum_comm
    have := pair σ (intt (Pi.single a 1))
    rw [h, pair, Fips204.Ntt.ntt_intt] at this
    simpa [Pi.single_apply] using this.symm
  obtain ⟨σ, h⟩ := Finite.surjective_of_injective inj x
  exact ⟨σ, congrFun h⟩

theorem columns [Wide] : Columns := fun P s => ⟨fun p v hp hv => sigma_spec v hp hv, fun K k => by
    rw [Layer.sigma, Layer.dot, sum_slots _ fun a h => by rw [column_eq, dif_pos h, mul_zero]]
    refine sum_congr rfl fun a _ => ?_
    rw [column_eq, dif_neg (by simp), mul_smul_comm]
    simp only [Nat.add_sub_cancel_left],
  fun y x => by
    choose σ h using fun i => slots_onto (x.2 i)
    exact ⟨σ, Prod.ext rfl (funext fun i => funext (h i))⟩⟩
end Refine.GyreHelped
