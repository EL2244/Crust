import Refine.Gyre.Proof.Apply
import Refine.Gyre.Statement.Circuit
import Refine.Mldsa.Proof.Verify
import Fips204.Proof.Model
import Common.Tools.Challenge
/-! # The steps on a message, one function at a time -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt nth_val pack unpack)
open Mldsa (Poly AllRed Red vq rq fv)

/-- The commitment hash and the challenge of the model. -/
abbrev ctOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode w1))
abbrev cOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctOf mu w1))
/-- The Rust challenge holds `w₁`, the commitment hash and the transform of `c`. -/
structure ChallengeIs (ch : finish.Challenge) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Prop where
  high : ∀ i < 6, ∀ j < 256, ((ch.w1.val[i]!).val[j]!).val = (nth w1 (256 * i + j)).val
  hash : (bytes ch.hash.val).take 48 = ctOf mu w1
  red : Red ch.c
  c : rq ch.c = Fips204.ntt (Fips204.toRq (.ofFn (cOf mu w1)))
/-- Two vectors, one after the other. -/
def joined (u : Vec 5 Fq) (v : Vec 6 Fq) (i : ℕ) : Fq := if i < 1280 then nth u i else nth v (i - 1280)
def rowOf (f : ℕ → Fq) (i : ℕ) : Fips204.Rq := .ofFn fun j => f (256 * i + j)
/-- The transform of each row of 256 values. -/
def hatOf (f : ℕ → Fq) (c : ℕ) : Fq := (Fips204.ntt (rowOf f (c / 256))).get ⟨c % 256, Nat.mod_lt _ (by norm_num)⟩
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {f : ℕ → Fq} {n : ℕ}

theorem element_spec {v : Slice U32} {i : Usize} (hv : Reads v.val n f) (hi : 256 * i.val + 256 ≤ n) :
    finish.element v i ⦃ p => ∀ j < 256, Is p.val[j]! (f (256 * i.val + j)) ⦄ := by
  unfold finish.element finish.element_loop
  have := hv.1
  refine spec_mono (fill_loop _ (fun j x => Is x (f (256 * i.val + j))) _ _ _ (by simp) (by simp) ?_ ?_) fun r h j hj =>
    h.1 j (by simp) hj
  · intro j it it' x _ hj e _ _
    have hj : j.val < 256 := hj
    simp only [finish.element_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (read_slice hv (k := 256 * i.val + j.val) (by omega) (by omega)) fun y hy => ?_
    step as ⟨a, ea⟩
    exact ⟨y, hy, by rw [ea]⟩
  · intro it it' x e
    simp [finish.element_loop.body, e]
/-- One write into a vector, as the code makes it. -/
theorem write_vec {β : Type} {s : alloc.vec.Vec U32} (h : Has s.val n f) {i : Usize} (hi : i.val < n) {x : U32} {v : Fq}
    (hx : Is x v) (k : alloc.vec.Vec U32 → Result β) {P : β → Prop}
    (hk : ∀ s' : alloc.vec.Vec U32, Has s'.val n (Function.update f i.val v) → k s' ⦃ P ⦄) :
    (do let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s i
        k (back x)) ⦃ P ⦄ := by
  have := h.1
  step as ⟨w, back, _, eb⟩
  refine hk _ ?_
  rw [eb, alloc.vec.Vec.set_val_eq]
  exact h.set hx
theorem write_vec' {β : Type} {s : alloc.vec.Vec U32} (h : Has s.val n f) {i : Usize} (hi : i.val < n) {x : U32} {v : Fq}
    (hx : Is x v) (k : alloc.vec.Vec U32 → Result β) {P : β → Prop}
    (hk : ∀ s' : alloc.vec.Vec U32, Has s'.val n (Function.update f i.val v) → k s' ⦃ P ⦄) :
    (do let (_, back) ← s.index_mut_usize i
        k (back x)) ⦃ P ⦄ := by
  have := h.1
  step as ⟨w, back, _, eb⟩
  refine hk _ ?_
  rw [eb, alloc.vec.Vec.set_val_eq]
  exact h.set hx
theorem digits_spec {ready : circuit.Ready} {e : Vec 6 Fq} (he : Reads ready.e.val 1536 (nth e)) :
    finish.digits ready ⦃ r => Has r.val 308 (pack 5 16 (e - 1)) ⦄ := by
  have h2 := N2_val
  have h3 : finish.DIGIT_VALUES.val = 308 := by unfold finish.DIGIT_VALUES; rfl
  let G (k g : ℕ) : Fq := ∑ i ∈ Finset.range 5, if 5 * g + i < k then 16 ^ i • nth (e - 1) (5 * g + i) else 0
  unfold finish.digits finish.digits_loop
  step as ⟨o, eo⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Has s.val 308 (G k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by rw [eo, List.length_replicate, h3], fun i hi => ?_⟩
    rw [eo, h3, getElem!_pos _ i (by rwa [List.length_replicate]), List.getElem_replicate]
    exact is_zero.of_eq (by simp [G])
  · intro c it it' s hc e' h
    simp only [finish.digits_loop.body, e', bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨place, ep⟩
    step as ⟨g, eg⟩
    have hp : Is place (16 ^ (c.val % 5)) := by
      have : place.val = 16 ^ (c.val % 5) := by
        have hlt : c.val % 5 < 5 := Nat.mod_lt _ (by norm_num)
        rw [ep, e1, ei]
        generalize c.val % 5 = r at hlt
        interval_cases r <;> simp [U32.size, U32.numBits]
      refine ⟨?_, by rw [this]; push_cast; rfl⟩
      rw [this]; exact (Nat.pow_le_pow_right (by norm_num) (show c.val % 5 ≤ 4 by omega)).trans_lt (by norm_num [q])
    refine spec_bind (read_vec h.reads eg (by omega)) fun u hu => spec_bind (read_vec he rfl (by omega)) fun y hy =>
      spec_bind (sub_is hy is_one) fun z hz => spec_bind (mul_is hz hp) fun w hw => spec_bind (add_is hu hw) fun a ha => ?_
    step as ⟨g', eg'⟩
    refine write_vec' h (i := g') (by omega) ha (fun s => ok (cont (it', s))) fun s' hs => ?_
    refine (spec_ok _).2 ⟨_, rfl, hs.congr fun k _ => ?_⟩
    rw [eg']
    by_cases ek : k = c.val / 5
    · subst ek
      have hm : c.val % 5 ∈ Finset.range 5 := Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
      rw [Function.update_self]
      simp only [G]
      rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, Nat.div_add_mod, if_neg (lt_irrefl _),
        if_pos (Nat.lt_succ_self _), Finset.sum_congr rfl (g := fun i => if 5 * (c.val / 5) + i < c.val + 1 then
          16 ^ i • nth (e - 1) (5 * (c.val / 5) + i) else 0) fun i hi => if_congr (by
            have := (Finset.mem_erase.1 hi).1; omega) rfl rfl,
        nth_lt (e - 1) (show c.val < 6 * 256 by omega), nth_lt e (show c.val < 6 * 256 by omega), nsmul_eq_mul]
      push_cast; simp only [Pi.sub_apply, Pi.one_apply]; ring
    · rw [Function.update_of_ne ek]
      exact Finset.sum_congr rfl fun i hi => if_congr (by have := Finset.mem_range.1 hi; omega) rfl rfl
  · intro it it' s e' h
    simp only [finish.digits_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun g _ => Finset.sum_congr rfl fun i _ => ?_⟩
    split_ifs with c
    · rfl
    · rw [nth, dif_neg (by omega), smul_zero]
theorem SET_eq : finish.SET = .MlDsa65 := by unfold finish.SET; rfl
theorem w1Encode_cells {l : List Poly} (h : ∀ i < 6, ∀ j < 256, ((l[i]!).val[j]!).val = (nth w1 (256 * i + j)).val) :
    Fips204.w1Encode Fips204.ml65 (Mldsa.vi l 6) = w1Encode w1 := by
  have f : (q - 1) / (2 * Fips204.ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, Mldsa.vi, Vector.toList_ofFn,
    List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : (Mldsa.ri l[i.val]!)[j].toNat = (w1 (finProdFinEquiv (i, j))).val := by
    rw [Fin.getElem_fin, Mldsa.ri_getElem _ _ j.2, Int.toNat_natCast, h i i.2 j j.2,
      nth_lt _ (by have : i.val < 6 := i.2; omega)]
    exact congrArg (fun k => (w1 k).val) (Fin.ext (by simp [finProdFinEquiv]; omega))
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [g, f4]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext g)
theorem challenge_spec (m : Array U8 64#usize) {d o : Slice U32} {D O : ℕ → Fq} (hd : Reads d.val 1536 D) (ho : Reads o.val 308 O) :
    finish.challenge m d o ⦃ ch => ChallengeIs ch (bytes m.val) fun k => (unpack 5 16 O k : ℕ) + 1 - (D k).val ⦄ := by
  have h2 := N2_val
  set W : Vec 6 (ZMod 16) := fun k => (unpack 5 16 O k : ℕ) + 1 - (D k).val with hW
  unfold finish.challenge finish.challenge_loop
  refine spec_bind (index_loop _ (fun k (x : Array Poly 6#usize) => ∀ c < k, (cellOf x.val c).val = (nth W c).val)
    (fun x => ∀ c < 1536, (cellOf x.val c).val = (nth W c).val) _ _ _ (by simp) (by simp) ?_ ?_) fun x hx => ?_
  · intro c it it' x hc e h
    simp only [finish.challenge_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    refine spec_bind (read_slice ho ei (by omega)) fun y hy => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨dg, ed⟩
    step as ⟨i5, e5⟩
    refine spec_bind (read_slice hd rfl (by omega)) fun z hz => ?_
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    have hN : i9.val < 6 := by omega
    step as ⟨r, back, er, eb⟩
    step as ⟨i11, e11⟩
    step as ⟨r1, e1⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [eb, e1, er, ← getElem!_pos x.val i9.val, cellOf_set x i9 i10 i11 e9 e10 hN]
    split_ifs with ek
    · subst ek
      have eu : unpack 5 16 O c.val = dg.val := by
        rw [unpack, ed, e4, e3, e2, ← hy.val, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
      rw [nth_lt _ (show c.val < 6 * 256 by omega), hW]
      dsimp only
      rw [eu, ← hz.val, e11, ← ZMod.val_natCast, e8, e5, e7, Nat.cast_sub (by omega)]
      refine congrArg ZMod.val ?_
      have : ((17 : ℕ) : ZMod 16) = 1 := by decide
      rw [Nat.cast_add, ZMod.natCast_mod, this]
    · exact h k (by omega)
  · intro it it' x e h
    simp only [finish.challenge_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => h c (by omega)⟩
  have high : ∀ i < 6, ∀ j < 256, ((x.val[i]!).val[j]!).val = (nth W (256 * i + j)).val := fun i hi j hj => by
    rw [← cellOf_pair _ i j hj]; exact hx _ (by omega)
  rw [SET_eq]
  step as ⟨s, es⟩
  have e0 : s.val = x.val := by rw [es]; simp
  refine spec_bind (Mldsa.commitment_hash_spec .MlDsa65 m s ⟨by rw [e0]; exact x.property.ge, fun i hi j hj => by
    rw [e0, high i hi j hj]; exact ZMod.val_lt _⟩) fun h1 eh => ?_
  have hh : (bytes h1.val).take 48 = ctOf (bytes m.val) W := by
    rw [eh, e0, ctOf, Fips204.take_out _ (by norm_num), ← w1Encode_cells high]
    exact List.take_left' (by simp [Fips204.Xof.h]; rfl)
  step as ⟨s1, es1⟩
  have e1 : s1.val = h1.val := by rw [es1]; simp
  refine spec_bind (Mldsa.challenge_common s1 (by rw [e1, h1.property]; decide)) fun c ⟨hc, _, ec⟩ =>
    spec_bind (Mldsa.ntt_spec c hc) fun c1 ⟨hc1, ec1⟩ => (spec_ok _).2 ⟨high, hh, hc1, ?_⟩
  rw [ec1]
  refine congrArg Fips204.ntt (Fips204.get_ext (ec.trans (funext fun k => ?_)))
  rw [e1, hh]
  show _ = (Fips204.toRq _)[k.val]
  rw [Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn]
theorem row_of {p : Poly} {i : ℕ} (h : ∀ j < 256, Is p.val[j]! (f (256 * i + j))) : Red p ∧ rq p = rowOf f i :=
  Mldsa.rq_of (f := fun j => f (256 * i + j)) fun j _ hj => h j hj
theorem is_of_rq {p : Poly} {w : Fips204.Rq} (h : Red p) (e : rq p = w) {j : ℕ} (hj : j < 256) : Is p.val[j]! (w.get ⟨j, hj⟩) :=
  ⟨h j hj, by rw [← e, Mldsa.rq_get]; rfl⟩
theorem rowOf_congr {g : ℕ → Fq} {i : ℕ} (h : ∀ j < 256, f (256 * i + j) = g (256 * i + j)) : rowOf f i = rowOf g i :=
  congrArg Vector.ofFn (funext fun j => h j j.2)
theorem hatOf_pair (f : ℕ → Fq) (i j : ℕ) (hj : j < 256) : hatOf f (256 * i + j) = (Fips204.ntt (rowOf f i)).get ⟨j, hj⟩ := by
  unfold hatOf
  simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem rowOf_hatOf (f : ℕ → Fq) (i : ℕ) : rowOf (hatOf f) i = Fips204.ntt (rowOf f i) :=
  Vector.ext fun j hj => by rw [rowOf, Vector.getElem_ofFn, hatOf_pair f i j hj]; rfl
theorem reads_deref {v : alloc.vec.Vec U32} (h : Reads v.val n f) : Reads (alloc.vec.Vec.deref v).val n f := by
  simpa [alloc.vec.Vec.deref] using h
theorem transformed_spec (hk : KeyIs key rho t) {share : Slice U32} {s1 : Vec 5 Fq} (hs : Reads share.val 1280 (nth s1)) :
    finish.transformed key share ⦃ hat => Has hat.val 2816 (hatOf (joined s1 (t - (E rho).app s1))) ⦄ := by
  have h1 := N1_val; have h2 := N2_val
  set S := joined s1 (t - (E rho).app s1) with hS
  have ht := (holds_ofFn.1 hk.vector).reads
  unfold finish.transformed finish.transformed_loop0 finish.transformed_loop1 finish.transformed_loop2
  refine spec_bind (apply_spec hk.shaped hs) fun w hw => ?_
  rw [hk.matrix, show (fun c : Fin (5 * 256) => nth s1 c) = s1 from funext (nth_val s1), Gyre.Circuit.matAct_eq] at hw
  step as ⟨i, _⟩
  step as ⟨o, eo⟩
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val k S) (fun o => Has o.val 1280 S) _ _ _ (by simp)
    (eo ▸ has_nil) ?_ ?_) fun o ho => ?_
  · intro c it it' o hc e h
    simp only [finish.transformed_loop0.body, e, bind_tc_ok]
    exact spec_bind (read_slice hs rfl (by omega)) fun y hy => spec_bind (push_has h (hy.of_eq (if_pos (by omega)).symm)
      (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · intro it it' o e h
    simp only [finish.transformed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ h⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => s.1 = w ∧ Has s.2.val (1280 + k) S)
    (fun o => Has o.val 2816 S) _ _ _ (by simp) ⟨rfl, ho⟩ ?_ ?_) fun o ho => ?_
  · rintro c it it' ⟨w', o⟩ hc e ⟨rfl, h⟩
    simp only [finish.transformed_loop1.body, e, bind_tc_ok]
    refine spec_bind (read_vec ht rfl (by omega)) fun y hy => spec_bind (read_vec hw.reads rfl (by omega)) fun z hz =>
      spec_bind (sub_is hy hz) fun u hu => spec_bind (push_has h (hu.of_eq ?_) (by omega)) fun o' ho =>
        (spec_ok _).2 ⟨_, rfl, rfl, ho⟩
    have hc' : c.val < 6 * 256 := by omega
    rw [hS, joined, if_neg (by omega), Nat.add_sub_cancel_left, nth_lt _ hc', nth_lt _ hc', nth_lt _ hc']; rfl
  · rintro it it' ⟨w', o⟩ e ⟨-, h⟩
    simp only [finish.transformed_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2] at h; exact h⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val 2816 fun c => if c < 256 * k then hatOf S c else S c) _ _ _ _
    (by simp) (ho.congr fun c _ => (if_neg (by simp)).symm) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < 11 := hi
    simp only [finish.transformed_loop2.body, e, bind_tc_ok, finish.transformed_loop2_loop0]
    refine spec_bind (element_spec (reads_deref h.reads) (by omega)) fun p hp => ?_
    obtain ⟨p0, p1⟩ := row_of (f := S) (i := i.val) fun j hj => (hp j hj).of_eq (if_neg (by omega))
    refine spec_bind (Mldsa.ntt_spec p p0) fun p' ⟨q0, q1⟩ => spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) =>
      Has o.val 2816 fun c => if c < 256 * i.val + k then hatOf S c else S c)
      (fun o => Has o.val 2816 fun c => if c < 256 * (i.val + 1) then hatOf S c else S c) _ _ _ (by simp) h ?_ ?_)
      fun o' ho' => spec_bind (wipe_row _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · intro j it it' o hj e h
      have hj : j.val < 256 := hj
      simp only [finish.transformed_loop2_loop0.body, e, bind_tc_ok]
      refine spec_bind (Mldsa.read_spec _ j hj) fun y ey => ?_
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have hy : Is y (hatOf S (256 * i.val + j.val)) := by
        rw [ey, hatOf_pair _ _ _ hj, ← p1]; exact is_of_rq q0 q1 hj
      refine write_vec' h (i := i3) (by omega) hy (fun s => ok (cont (it', s))) fun s' hs => ?_
      refine (spec_ok _).2 ⟨_, rfl, hs.congr fun k _ => ?_⟩
      by_cases ek : k = i3.val
      · rw [ek, Function.update_self, if_pos (by omega), e3, e2]
      · rw [Function.update_of_ne ek]; exact if_congr (by omega) rfl rfl
    · intro it it' o e h
      simp only [finish.transformed_loop2_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' o e h
    simp only [finish.transformed_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun c hc => if_pos (by simpa using hc)⟩
theorem product_row {k : ℕ} (c : Fin 256 → ℤ) (v : Vec k Fq) {i : ℕ} (hi : i < k) {j : ℕ} (hj : j < 256) {w : Fips204.Rq}
    (hw : ∀ e (he : e < 256), w[e] = nth v (256 * i + e)) :
    (Fips204.intt (Fips204.multiplyNTT (Fips204.ntt (Fips204.toRq (.ofFn c))) (Fips204.ntt w))).get ⟨j, hj⟩ =
      nth (scale c v) (256 * i + j) := by
  have hp (e : Fin 256) : nth v (256 * i + e) = v (finProdFinEquiv (⟨i, hi⟩, e)) := by
    rw [nth_lt _ (by nlinarith [e.2])]
    exact congrArg v (Fin.ext (by simp [finProdFinEquiv]; omega))
  rw [Fips204.intt_multiply, Fips204.ringProduct_get, nth_lt _ (show 256 * i + j < k * 256 by nlinarith),
    show (⟨256 * i + j, _⟩ : Fin (k * 256)) = finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩) from Fin.ext (by simp [finProdFinEquiv]; omega)]
  refine Eq.trans ?_ (congrFun (Fips204.elt_scale c v ⟨i, hi⟩) ⟨j, hj⟩).symm
  congr 1
  · funext e; show (Fips204.toRq _)[e.val] = _; rw [Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn]
  · funext e; exact (hw e e.2).trans (hp e)
theorem read_is {p : Poly} {j : Usize} {v : Fq} (hj : j.val < 256) (h : Is p.val[j.val]! v) : p.index_usize j ⦃ y => Is y v ⦄ :=
  spec_mono (Mldsa.read_spec p j hj) fun _ e => e ▸ h
theorem nth_add {k : ℕ} (u v : Fin k → Fq) (i : ℕ) : nth (u + v) i = nth u i + nth v i := by unfold nth; split_ifs <;> simp
theorem nth_sub {k : ℕ} (u v : Fin k → Fq) (i : ℕ) : nth (u - v) i = nth u i - nth v i := by unfold nth; split_ifs <;> simp
theorem nth_nsmul {k : ℕ} (a : ℕ) (v : Fin k → Fq) (i : ℕ) : nth (a • v) i = a * nth v i := by unfold nth; split_ifs <;> simp
theorem responses_spec (hc : ChallengeIs ch mu w1) {hat : Slice U32} {ready : circuit.Ready} {s1 xi : Vec 5 Fq} {s2 x : Vec 6 Fq}
    (hh : Reads hat.val 2816 (hatOf (joined s1 s2))) (hxi : Reads ready.xi.val 1280 (nth xi)) (hx : Reads ready.x.val 1536 (nth x)) :
    finish.responses hat ready ch ⦃ r =>
      Has r.val 2816 (joined (xi + 8 • scale (cOf mu w1) s1) (x - 16 • scale (cOf mu w1) s2)) ⦄ := by
  have h1 := N1_val; have h2 := N2_val
  set T := joined (xi + 8 • scale (cOf mu w1) s1) (x - 16 • scale (cOf mu w1) s2) with hT
  unfold finish.responses finish.responses_loop0 finish.RESPONSE_VALUES
  step as ⟨i, _⟩
  step as ⟨o, eo⟩
  refine index_loop _ (fun k (s : circuit.Ready × alloc.vec.Vec U32) => s.1 = ready ∧ Has s.2.val (256 * k) T) _ _ _ _ (by simp)
    ⟨rfl, eo ▸ has_nil⟩ ?_ ?_
  · rintro i it it' ⟨rd, o⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 11 := hi
    simp only [finish.responses_loop0.body, e, bind_tc_ok, finish.responses_loop0_loop0]
    refine spec_bind (element_spec hh (by omega)) fun p hp => ?_
    obtain ⟨p0, p1⟩ := row_of hp
    rw [rowOf_hatOf] at p1
    refine spec_bind (Mldsa.product_spec _ p hc.red p0) fun a ⟨a0, a1⟩ => spec_bind (Mldsa.intt_spec a a0) fun b ⟨b0, b1⟩ => ?_
    rw [a1, hc.c, p1] at b1
    refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val (256 * i.val + k) T)
      (fun s : circuit.Ready × alloc.vec.Vec U32 => s.1 = rd ∧ Has s.2.val (256 * (i.val + 1)) T) _ _ _ (by simp) h ?_ ?_) ?_
    · intro j it it' o hj e h
      have hj : j.val < 256 := hj
      have hb := is_of_rq b0 b1 hj
      simp only [finish.responses_loop0_loop0.body, e, bind_tc_ok]
      split
      · have h5 : i.val < 5 := by scalar_tac
        rw [product_row _ s1 h5 hj fun e he => by rw [rowOf, Vector.getElem_ofFn]; exact if_pos (by dsimp only; omega)] at hb
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        refine spec_bind (read_vec hxi (k := 256 * i.val + j.val) (by omega) (by omega)) fun u hu =>
          spec_bind (read_is hj hb) fun y ey => spec_bind (mul_is (is_lit 8#u32 8 rfl (by norm_num [q])) ey) fun z hz =>
          spec_bind (add_is hu hz) fun r hr => spec_bind (push_has h (hr.of_eq ?_) (by omega)) fun o' ho =>
            (spec_ok _).2 ⟨_, rfl, ho⟩
        rw [hT, joined, if_pos (by omega), nth_add, nth_nsmul]
      · have h5 : 5 ≤ i.val := by scalar_tac
        rw [product_row _ s2 (i := i.val - 5) (by omega) hj fun e he => by
          rw [rowOf, Vector.getElem_ofFn, joined, if_neg (by dsimp only; omega)]
          exact congrArg (nth s2) (by dsimp only; omega)] at hb
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        refine spec_bind (read_vec hx (k := 256 * (i.val - 5) + j.val) (by omega) (by omega)) fun u hu =>
          spec_bind (read_is hj hb) fun y ey => spec_bind (mul_is (is_lit 16#u32 16 rfl (by norm_num [q])) ey) fun z hz =>
          spec_bind (sub_is hu hz) fun r hr => spec_bind (push_has h (hr.of_eq ?_) (by omega)) fun o' ho =>
            (spec_ok _).2 ⟨_, rfl, ho⟩
        rw [hT, joined, if_neg (by omega), show 256 * i.val + j.val - 1280 = 256 * (i.val - 5) + j.val by omega, nth_sub,
          nth_nsmul]
    · intro it it' o e h
      simp only [finish.responses_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
    · rintro ⟨rd', o'⟩ ⟨rfl, ho'⟩
      exact spec_bind (wipe_row _) fun _ _ => spec_bind (wipe_row _) fun _ _ => (spec_ok _).2 ⟨_, rfl, rfl, ho'⟩
  · rintro it it' ⟨rd, o⟩ e ⟨-, h⟩
    simp only [finish.responses_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem low_bound (o : Out) (t : Vec 6 Fq) (k : ℕ) : |nth (scale (sampleInBall o) (low t)) k| ≤ 200704 := by
  unfold nth
  split_ifs
  · refine abs_scale_challenge o _ 4096 (fun i => ?_) _
    simp only [low_form, modpm]; split_ifs <;> rw [abs_le] <;> constructor <;> omega
  · simp
theorem low_spec (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) {i : ℕ} (hi : i < 6) :
    mldsa.ring.multiply_out ch.c key.low.val[i]! ⦃ r => ∀ j < 256, (r.val[j]!).val < q ∧
      modpm (r.val[j]!).val q = nth (scale (cOf mu w1) (low t)) (256 * i + j) ⦄ := by
  refine spec_mono (Mldsa.multiply_out_spec _ _ hc.red (hk.low.1.2 i hi)) fun r ⟨r0, r1⟩ j hj => ⟨r0 j hj, ?_⟩
  have e := congrArg (·[i]) hk.low.2
  simp only [Mldsa.vq_getElem, Vector.getElem_ofFn] at e
  rw [hc.c, e] at r1
  have hb := is_of_rq r0 r1 hj
  rw [product_row _ (modq (low t)) hi hj fun e he => by
    rw [Vector.getElem_ofFn, nth_lt _ (show 256 * i + e < 6 * 256 by omega)]
    exact congrArg (fun k => (low t k : Fq)) (Fin.ext (by simp [finProdFinEquiv]; omega)), ← modq_scale] at hb
  have hl : 256 * i + j < 6 * 256 := by omega
  have bound := low_bound (H (ctOf mu w1)) t (256 * i + j)
  rw [nth_lt _ hl] at hb bound ⊢
  rw [hb.val, modq]
  generalize scale (cOf mu w1) (low t) ⟨256 * i + j, hl⟩ = y at bound ⊢
  rw [abs_le] at bound
  simp only [modpm, ZMod.val_intCast]
  unfold q
  split_ifs <;> push_cast at * <;> omega
end Refine.Gyre
