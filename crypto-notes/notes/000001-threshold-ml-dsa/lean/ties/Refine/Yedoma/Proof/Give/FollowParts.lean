import Refine.Yedoma.Proof.Give.FollowTimes
import Fips204.Proof.Model
/-! # The parts of V and of z, and the shifts -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign Refine.Mldsa
open Common (Vec Fq q scale)

/-- A loop that changes place i at turn i, from the value a to the value b there. -/
theorem change_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (l : σ → List U32) {n : ℕ} (a b : Vec n Fq)
    (e : Usize) (s : σ) (he : e.val = n * 256) (h0 : Are q n (l s) a)
    (hs : ∀ (i : Usize) it it' x (h : i.val < n * 256), nextOf it = ok (some i, it') → (l x).length = n * 256 →
      ((l x)[i.val]!).val < q → (((l x)[i.val]!).val : Fq) = a ⟨i.val, h⟩ →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ l x' = (l x).set i.val v ∧ v.val < q ∧ (v.val : Fq) = b ⟨i.val, h⟩ ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, e⟩, s) ⦃ r => Are q n (l r) b ⦄ := by
  refine index_loop body (fun i x => (l x).length = n * 256 ∧ ∀ k (h : k < n * 256), ((l x)[k]!).val < q ∧
    (((l x)[k]!).val : Fq) = if k < i then b ⟨k, h⟩ else a ⟨k, h⟩) _ _ _ _ (by simp) ⟨h0.1, fun k h => by simpa using h0.2 k h⟩ ?_ ?_
  · rintro i it it' x hi e' ⟨h1, h2⟩
    have hi : i.val < n * 256 := he ▸ hi
    refine spec_mono (hs i it it' x hi e' h1 (h2 _ hi).1 (by simpa using (h2 _ hi).2)) ?_
    rintro _ ⟨x', v, rfl, e1, e2, e3⟩
    refine ⟨_, rfl, by rw [e1, List.length_set, h1], fun k h => ?_⟩
    rw [e1, List.getElem!_eq_getElem?_getD]
    by_cases c : k = i.val
    · subst c; rw [List.getElem?_set_self (by omega), Option.getD_some, if_pos (by omega)]; exact ⟨e2, e3⟩
    · rw [List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, (h2 k h).2]
      exact ⟨(h2 k h).1, by congr 1; exact propext (by omega)⟩
  · rintro it it' x e' ⟨h1, h2⟩
    exact spec_mono (hd it it' x e') fun _ h => ⟨x, h, h1, fun k hk => ⟨(h2 k hk).1, by rw [(h2 k hk).2, if_pos (he ▸ hk)]⟩⟩

theorem low_val : profile.LOW.val = 6 * 256 := by simp [profile.LOW]
theorem nonce_val : sign.NONCE.val = 5 * 256 := by simp [sign.NONCE]
/-- Six polynomials hold the vector b, place by place. -/
def Rows (m : ℕ) (w : Array Poly 6#usize) (b : Vec 6 Fq) : Prop :=
  ∀ k (h : k < 6 * 256), ((w.val[k / 256]!).val[k % 256]!).val < m ∧ (((w.val[k / 256]!).val[k % 256]!).val : Fq) = b ⟨k, h⟩

theorem less_spec (out : Slice U32) (w : Array Poly 6#usize) {a b : Vec 6 Fq} (ha : Are q 6 out.val a) (hb : Rows q w b) :
    give.less out w ⦃ r => Are q 6 r.val (a - b) ⦄ := by
  unfold give.less give.less_loop
  refine change_loop _ (fun x : Slice U32 => x.val) a _ _ _ low_val ha ?_ ?_
  · intro i it it' x hi e hl h1 h2
    obtain ⟨h3, h4⟩ := hb _ hi
    rw [get_pos (by omega)] at h1 h2
    rw [get_pos (l := w.val) (by simp; omega), get_pos (by simp; omega)] at h3 h4
    simp only [give.less_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨p, hp⟩
    step as ⟨z, hz⟩
    simp only [hp, hj, hk] at hz
    step with sub_spec u z (hu ▸ h1) (hz ▸ h3) as ⟨y, y1, y2⟩
    step as ⟨s, hs⟩
    exact ⟨_, y, rfl, by simp [hs], y1, by rw [y2, hu, hz, h2, h4]; rfl⟩
  · intro it it' x e
    simp [give.less_loop.body, e]

theorem sixteenth : ((7856641 : ℕ) : Fq) = 16⁻¹ := by
  have : (16 : Fq) * ((7856641 : ℕ) : Fq) = 1 := by decide +kernel
  have u : IsUnit (16 : Fq) := IsUnit.of_mul_eq_one _ this
  rw [← one_mul (16⁻¹ : Fq), ← this, mul_comm (16 : Fq), mul_assoc, ZMod.mul_inv_of_unit _ u, mul_one]
theorem add_gate_spec (out gate : Slice U32) (w : Array Poly 6#usize) {a b g : Vec 6 Fq} (ha : Are q 6 out.val a) (hb : Rows 16 w b)
    (hg : Are q 6 gate.val g) : give.add_gate out w gate ⦃ r => Are q 6 r.val fun i => a i + (g i + (4190208 - b i) * 16⁻¹) ⦄ := by
  unfold give.add_gate give.add_gate_loop
  refine change_loop _ (fun x : Slice U32 => x.val) a _ _ _ low_val ha ?_ ?_
  · intro i it it' x hi e hl h1 h2
    obtain ⟨h3, h4⟩ := hb _ hi
    obtain ⟨h5, h6⟩ := hg.2 _ hi
    have := hg.1
    have hQ : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    have hS : give.SIXTEENTH.val = 7856641 := by simp [give.SIXTEENTH]
    rw [get_pos (by omega)] at h1 h2 h5 h6
    rw [get_pos (l := w.val) (by simp; omega), get_pos (by simp; omega)] at h3 h4
    simp only [give.add_gate_loop.body, e, bind_tc_ok]
    step as ⟨c0, hc0⟩
    step as ⟨c1, hc1⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨p, hp⟩
    step as ⟨z, hz⟩
    simp only [hp, hj, hk] at hz
    rw [← hz] at h3 h4
    step as ⟨d, hd⟩
    have ed : d.val + z.val = 4190208 := by omega
    step with mul_spec d give.SIXTEENTH (by simp only [Common.q]; omega) (by rw [hS]; decide) as ⟨t, t1, t2⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step with add_spec v t (hv ▸ h5) t1 as ⟨y, y1, y2⟩
    step with add_spec u y (hu ▸ h1) y1 as ⟨f, f1, f2⟩
    step as ⟨s, hs⟩
    refine ⟨_, f, rfl, by simp [hs], f1, ?_⟩
    have : (d.val : Fq) = 4190208 - z.val := by rw [eq_sub_iff_add_eq, ← Nat.cast_add, ed]; rfl
    rw [f2, y2, t2, hu, hv, h2, h6, this, h4, hS, sixteenth]
  · intro it it' x e
    simp [give.add_gate_loop.body, e]

theorem zeros_fit (m n : ℕ) (h : 0 < m) : Residues m n (.replicate n 0) := ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact h⟩
theorem Residues.append {m a b : ℕ} {x y : List ℕ} (hx : Residues m a x) (hy : Residues m b y) : Residues m (a + b) (x ++ y) :=
  ⟨by rw [List.length_append, hx.1, hy.1], fun z hz => (List.mem_append.1 hz).elim (hx.2 z) (hy.2 z)⟩
theorem held_at {pool : pool.Pool} {x : Usize × Usize} {h} (e : Held.at pool x = some h) :
    ∃ (h1 : x.1.val < pool.attempts.val.length) (h2 : x.2.val < pool.parts.val.length), h =
      ⟨.of pool.attempts.val[x.1.val].low, .of pool.parts.val[x.2.val].item, .of pool.attempts.val[x.1.val].fresh⟩ := by
  simp only [Held.at, Option.bind_eq_bind, Option.bind_eq_some_iff, List.getElem?_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩ := e
  exact ⟨h1, h2, rfl⟩
theorem near_spec {pool : pool.Pool} {x : Usize × Usize} {h} (e : Held.at pool x = some h) (part : Usize) :
    give.near pool x part ⦃ r => Near.of r = h.near part.val ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := held_at e
  obtain ⟨a, b⟩ := x
  unfold give.near
  split
  · step as ⟨y, hy⟩; subst_vars; rfl
  · split
    · step as ⟨y, hy⟩; subst_vars; rfl
    · step as ⟨y, hy⟩
      obtain ⟨k, hk⟩ : ∃ k, part.val = k + 2 := ⟨part.val - 2, by scalar_tac⟩
      rw [hk, hy]; rfl

theorem set_front {α : Type} (a b x : List α) (h : x.length = a.length) : (a ++ b).setSlice! 0 x = x ++ b := by
  simp [List.setSlice!, h, List.take_of_length_le h.le]
theorem set_back {α : Type} (a b x : List α) {n : ℕ} (e : a.length = n) (h : x.length = b.length) : (a ++ b).setSlice! n x = a ++ x := by
  subst e; simp [List.setSlice!, h, List.take_of_length_le h.le]
theorem nats_zeros (n : ℕ) : nats (List.replicate n 0#u32) = .replicate n 0 := by simp [nats]
theorem nonce_spec (t : sign.Try) {pool : pool.Pool} {x : Usize × Usize} {h} (e : Held.at pool x = some h) (slot : Usize)
    (hk : Residues q 768 h.kept.y) (hf : Residues q 512 h.fresh.y) :
    give.nonce t pool x slot ⦃ r => Are q 5 r.val (nonce (.of t) h slot.val) ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := held_at e
  obtain ⟨a, b⟩ := x
  dsimp only [Part.of] at h1 h2 hk hf
  have lk : pool.parts.val[b.val].item.y.val.length = 768 := by simpa [nats] using hk.1
  have lf : pool.attempts.val[a.val].fresh.y.val.length = 512 := by simpa [nats] using hf.1
  have fin : ∀ l : List U32, nats l = (if (Try.of t).facts.long.1 = slot.val then nats pool.parts.val[b.val].item.y.val else .replicate 768 0) ++
      (if (Try.of t).facts.long.2 = slot.val then nats pool.attempts.val[a.val].fresh.y.val else .replicate 512 0) →
      Are q 5 l (nonce (.of t) ⟨.of pool.attempts.val[a.val].low, .of pool.parts.val[b.val].item, .of pool.attempts.val[a.val].fresh⟩
        slot.val) := fun l e => by
    have : Residues q (5 * 256) (nats l) := by
      rw [e]
      exact Residues.append (a := 768) (b := 512) (by split; exacts [hk, zeros_fit _ _ (by decide)]) (by split; exacts [hf, zeros_fit _ _ (by decide)])
    have := are_vector this
    rwa [e] at this
  have l0 : (Try.of t).facts.long.1 = (t.facts.long.val[0]'(by simp)).val := by simp [Try.of, Facts.of, nats]
  have l1 : (Try.of t).facts.long.2 = (t.facts.long.val[1]'(by simp)).val := by simp [Try.of, Facts.of, nats]
  rw [l0, l1] at fin
  have := nonce_val
  unfold give.nonce
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  have ey : y.val = .replicate 768 0#u32 ++ .replicate 512 0#u32 := by rw [hy, this, List.replicate_append_replicate]
  refine spec_bind (Pₘ := fun r => r.1 = pool ∧ r.2.1 = (a, b) ∧ ∃ K : List U32, r.2.2.val = K ++ .replicate 512 0#u32 ∧ K.length = 768 ∧
    nats K = if (t.facts.long.val[0]'(by simp)).val = slot.val then nats pool.parts.val[b.val].item.y.val else .replicate 768 0) ?_ ?_
  · split
    · step as ⟨s, back, hs1, hs2, hs3⟩
      step as ⟨p, hp⟩
      step as ⟨s2, h2⟩
      · rw [hs2, Slice.length, deref_val, hp, lk]
      refine ⟨p.item.y.val, ?_, hp ▸ lk, by rw [if_pos (by rw [← hi, ‹i = slot›]), hp]⟩
      rw [hs3, h2, ey, deref_val, set_front _ _ _ (by rw [hp, lk, List.length_replicate])]
    · exact (spec_ok _).2 ⟨rfl, rfl, _, ey, List.length_replicate, by rw [if_neg (by rw [← hi]; scalar_tac), nats_zeros]⟩
  · rintro ⟨_, _, y1⟩ ⟨rfl, rfl, K, e1, e2, e3⟩
    dsimp only at e1 ⊢
    have : y1.val.length = 1280 := by rw [e1, List.length_append, e2, List.length_replicate]
    step as ⟨i1, hi1⟩
    split
    · step as ⟨s, back, hs1, hs2, hs3⟩
      step as ⟨p, hp⟩
      step as ⟨s2, h2⟩
      · rw [hs2, Slice.length, deref_val, hp, lf]; scalar_tac
      refine fin _ ?_
      rw [hs3, h2, e1, deref_val, set_back _ _ _ e2 (by rw [hp, lf, List.length_replicate]), hp, ← e3, if_pos (by rw [← hi1, ‹i1 = slot›])]
      exact List.map_append
    · refine (spec_ok _).2 (fin _ ?_)
      rw [e1, ← e3, if_neg (by rw [← hi1]; scalar_tac), ← nats_zeros]; exact List.map_append

theorem rows_flat {m : ℕ} (w : Array Poly 6#usize) (h : Residues m 1536 (flat w.val)) : Rows m w (vector q 6 (flat w.val)) := by
  intro k hk
  have e : (flat w.val).getD k 0 = ((w.val[k / 256]!).val[k % 256]!).val := by
    have := flat_index w.val 256 fun (p : Poly) j => (p.val[j]!).val
    rw [show flat w.val = w.val.flatMap fun p => (List.range 256).map fun j => (p.val[j]!).val from List.flatMap_congr fun p _ => by
      apply List.ext_getElem (by simp [nats])
      intro j h1 h2
      have : j < p.val.length := by simpa [nats] using h1
      rw [List.getElem_map, List.getElem_range, get_pos this]; simp [nats], this]
    simp [List.getD_eq_getElem?_getD, show k < 1536 from hk]
  refine ⟨?_, by rw [← e]; rfl⟩
  rw [← e, List.getD_eq_getElem _ _ (by rw [h.1]; exact hk)]
  exact h.2 _ (List.getElem_mem _)

/-- A y, from the words of y. -/
theorem rows_times {A : Vector (Vector Fips204.Rq 5) 6} {y : List U32} {v : Vec 5 Fq} (hy : Are q 5 y v) {polys : List Poly}
    (hp : polys.length = 5 ∧ ∀ i < 5, (polys[i]!).val = (y.drop (256 * i)).take 256) :
    AllRed polys 5 ∧ ∀ w : Array Poly 6#usize, AllRed w.val 6 →
      vq w.val 6 = (Fips204.matrixVectorNTT A ((vq polys 5).map Fips204.ntt)).map Fips204.intt → Rows q w ((Fips204.toMat A).app v) := by
  have get : ∀ i < 5, ∀ j < 256, (polys[i]!).val[j]! = y[256 * i + j]! := fun i hi j hj => by
    rw [hp.2 i hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  refine ⟨⟨hp.1.ge, fun i hi j hj => by rw [get i hi j hj]; exact (hy.2 _ (by omega)).1⟩, fun w hw e k hk => ⟨hw.2 _ (by omega) _ (by omega), ?_⟩⟩
  have ev : Fips204.flat (vq polys 5) = v := funext fun x => by
    have := x.isLt
    simp only [Fips204.flat, vq, rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [get _ (by omega) _ (by omega), (hy.2 _ (by omega)).2]
    congr 1; exact Fin.ext (Nat.div_add_mod _ _)
  have := congrFun (Fips204.applied A (vq polys 5)) ⟨k, hk⟩
  rw [← e, ev] at this
  simp only [Fips204.flat, vq, rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat] at this
  rw [this, Common.Mat.app]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a v j _) (funext fun i => ?_)
  exact (congrFun (Fips204.intt_get _) i).symm

theorem lend {T : Type} (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem Are.zero (n : ℕ) : Are q n (.replicate (n * 256) 0#u32) 0 := ⟨by simp, fun k hk => by simp [hk, Common.q]⟩
theorem Residues.drop {m n : ℕ} {l : List U32} (h : Residues m n (nats l)) (a b : ℕ) (hab : a + b ≤ n) :
    Residues m b (nats ((l.drop a).take b)) :=
  ⟨by have := h.1; simp [nats] at this ⊢; omega, fun x hx => h.2 x (by
    simp only [nats, List.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, List.mem_of_mem_drop (List.mem_of_mem_take hy), rfl⟩)⟩
theorem vector_take (m n : ℕ) (l : List U32) (a : ℕ) : vector m n (nats ((l.drop a).take (n * 256))) = vector m n ((nats l).drop a) := by
  funext k; simp [vector, nats, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k.isLt]

variable (k : key.Share) (t : sign.Try) (hl : Residues q 2816 (nats k.long.val)) (hc : Ball (nats t.c.val))
include hl hc
theorem low_shift_spec (slot : Usize) : give.low_shift k t slot ⦃ r =>
    Are q 6 r.val (if slot.val = 0 then scale (chal (nats t.c.val)) (vector q 6 ((nats k.long.val).drop 1280)) else 0) ⦄ := by
  have := nonce_val
  have len : k.long.val.length = 2816 := by simpa [nats] using hl.1
  unfold give.low_shift
  split
  · step as ⟨s, hs⟩
    have es : s.val = (k.long.val.drop 1280).take (6 * 256) := by rw [hs, this, List.take_of_length_le (by simp [len])]
    refine spec_mono (times_spec t.c s false (n := 6) le_rfl hc (es ▸ Residues.drop hl _ _ (by omega))) fun r hr => ?_
    rw [if_pos (by scalar_tac), ← vector_take, ← es]; exact hr
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), hr, low_val]; exact Are.zero 6

theorem release_spec {pool : pool.Pool} {x : Usize × Usize} {h} (e : Held.at pool x = some h) (slot : Usize)
    (hk : Residues q 768 h.kept.y) (hf : Residues q 512 h.fresh.y) :
    give.release k t pool x slot ⦃ r => nats r.val = values (releasePart (.of k) (.of t) h slot.val) ⦄ := by
  have := nonce_val
  have len : k.long.val.length = 2816 := by simpa [nats] using hl.1
  unfold give.release give.release_loop
  step with nonce_spec t e slot hk hf as ⟨out, ho⟩
  split
  · step as ⟨s, hs⟩
    have es : s.val = (k.long.val.drop 0).take (5 * 256) := by rw [hs, this]; simp [List.slice]
    step with times_spec t.c s false (n := 5) (by omega) hc (es ▸ Residues.drop hl _ _ (by omega)) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    rw [es, vector_take] at hv
    refine spec_mono (change_loop _ (fun x : alloc.vec.Vec U32 => x.val) _ (releasePart (.of k) (.of t) h slot.val) _ _ this ho ?_ ?_)
      fun r hr => hr.values
    · intro i it it' x hi e hl h1 h2
      obtain ⟨h3, h4⟩ := hv.2 _ hi
      have := hv.1
      rw [get_pos (by omega)] at h1 h2 h3 h4
      simp only [give.release_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      rw [hz] at hw
      subst hw
      step as ⟨y, hy⟩
      step with add_spec u y (hu ▸ h1) (hy ▸ h3) as ⟨f, f1, f2⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, f, rfl, by simp [hb], f1, ?_⟩
      rw [f2, hu, hy, h2, releasePart, if_pos (by scalar_tac)]
      exact congrArg _ h4
    · intro it it' x e
      simp [give.release_loop.body, e]
  · rw [spec_ok, releasePart, if_neg (by scalar_tac), add_zero]; exact ho.values

theorem low_spec (hg : GroupSound k.group) {pool : pool.Pool} {x : Usize × Usize} {h} (e : Held.at pool x = some h) (gate : Slice U32)
    (slot : Usize) (hk : Residues q 768 h.kept.y) (hf : Residues q 512 h.fresh.y) (hw : Residues 16 1536 (flat t.w1.val))
    (hm : Residues q 1536 (nats gate.val)) :
    give.low k t pool x gate slot ⦃ r => nats r.val = values (lowPart (.of k) (.of t) h (nats gate.val) slot.val) ⦄ := by
  unfold give.low
  step with nonce_spec t e slot hk hf as ⟨y, hy⟩
  step as ⟨s1, back, h1, h2⟩
  have l1 : s1.val.length = 5 := by rw [h1]; simp
  step with unflatten_spec y.deref s1 (by rw [l1, deref_val, hy.1]) as ⟨s2, l2, h3⟩
  rw [l1] at l2 h3
  step as ⟨s3, h4⟩
  have e3 : s3.val = s2.val := by rw [h4, h2, to_slice_val]; exact Array.from_slice_val _ _ l2
  obtain ⟨red, app⟩ := rows_times (A := (Group.of k.group).A) hy (polys := s3.val) (by rw [e3]; exact ⟨l2, by simpa using h3⟩)
  step as ⟨s4, back1, h5, h6⟩
  have l4 : s4.val.length = 6 := by rw [h5]; simp
  obtain ⟨s5, e, r5, v5, same⟩ := spec_imp_exists (Mldsa.times_spec k.group.a _ s3 s4 hg.matrix.1 red l4.ge)
  simp only [e, bind_tc_ok]
  obtain ⟨out, e, ho⟩ := spec_imp_exists (low_shift_spec k t hl hc slot)
  simp only [e, bind_tc_ok]
  step with lend as ⟨s6, back2, h7, h8⟩
  have e5 : (back1 s5).val = s5.val := by rw [h6]; exact Array.from_slice_val _ _ (same.1.trans l4)
  step with less_spec s6 (back1 s5) (h7 ▸ ho) (app _ (e5 ▸ r5) (e5 ▸ v5)) as ⟨s7, h9⟩
  refine spec_bind (Pₘ := fun r => nats r.val = values (lowPart (.of k) (.of t) h (nats gate.val) slot.val)) ?_ fun r hr => ?_
  · split
    · step with lend as ⟨s8, back3, h10, h11⟩
      have e8 : s8.val = s7.val := by rw [h10, h8]
      step with add_gate_spec s8 gate t.w1 (e8 ▸ h9) (rows_flat _ hw) (are_vector hm) as ⟨s9, h12⟩
      rw [h11]
      refine h12.values.trans (congrArg values (funext fun i => ?_))
      have c : slot.val = 0 := by scalar_tac
      simp only [lowPart, c, if_true, Pi.sub_apply, Share.of, Try.of]
      ring
    · rw [spec_ok, h8]
      refine h9.values.trans (congrArg values (funext fun i => ?_))
      have c : slot.val ≠ 0 := by scalar_tac
      simp only [lowPart, c, if_false, Pi.sub_apply, Share.of, Pi.zero_apply]
      ring
  · obtain ⟨z, hz⟩ := each_returns _ u32_returns y.val
    simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hz, bind_tc_ok]
    step*

omit hl in
theorem shifts_spec (key : Slice U32) (part : Usize) (hp : part.val < 3) (hk : Residues 1021 2816 (nats key.val)) {s : Share} {r : ℕ}
    (e : s.short[r]! = nats key.val) : give.shifts t.c key part ⦃ o => nats o.val = shiftPart s (.of t) r part.val ⦄ := by
  have hn := nonce_val
  have hw := low_val
  have len : key.val.length = 2816 := by simpa [nats] using hk.1
  have fin : ∀ (x : Slice U32) a n, n ≤ 6 → a + n * 256 ≤ 2816 → x.val = (key.val.drop a).take (n * 256) → give.times t.c x true ⦃ o =>
      nats o.val = values (scale (chal (Try.of t).c) (vector 1021 n (s.short[r]!.drop a))) ⦄ := fun x a n hn ha ex =>
    spec_mono (times_spec t.c x true hn hc (ex ▸ Residues.drop hk _ _ ha)) fun o ho => by
      rw [ex, vector_take, ← e] at ho; exact ho.values
  unfold give.shifts
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  obtain ⟨p, ep⟩ : ∃ p, part.val = p := ⟨_, rfl⟩
  simp only [ep] at hp ha hb ⊢
  interval_cases p <;> simp at ha hb <;> subst ha hb <;> step as ⟨x, hx⟩
  · exact fin x 1280 6 le_rfl le_rfl (by rw [hx, List.slice, hi, hn, hw])
  · exact fin x 0 3 (by omega) (by omega) (by rw [hx, List.slice])
  · exact fin x 768 2 (by omega) (by omega) (by rw [hx, List.slice, hn])

end Refine.Yedoma.Proof.Give
