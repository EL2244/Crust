import Refine.MoulinBlock.Proof.Engine.Upload
import Refine.MoulinBlock.Proof.Engine.Bridged
/-! # src/engine/lattice.rs: link_own and plus_interval, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
namespace Own
theorem short_mono {l d n v a b} (h : Short l d n v a) (le : a ≤ b) : Short l d n v b := ⟨h.1, h.2, fun k hk => (h.3 k hk).trans le⟩
theorem lifted_congr {d n φ} {v w : ℕ → O} (h : ∀ e < n, v e = w e) : lifted d n φ v = lifted d n φ w :=
  sum_congr rfl fun e he => by rw [h e (mem_range.1 he)]
theorem passed_nil {η f i pos m} {v : Fin m → O} (h : ∀ e, v e = 0) (c) : passed η f i pos m (nth v) c = 0 := by
  rw [passed, lifted]
  refine sum_eq_zero fun e he => ?_
  rw [nth, dif_pos (mem_range.1 he), h, Moulin.Engine.lift]
  exact sum_eq_zero fun _ _ => by rw [strand_nil, mul_zero]
theorem within_first (i : ℕ) : Within (modOf i) .Q1 := ⟨Nat.zero_le _, end_le _⟩
/-- What input u of the passes reads: the entries v of the three lists, of which other signers' are zero. -/
structure Zeros (D : Scene G) (j : Party G) (v : Slot G → O) : Prop where
  (rk : ∀ i ∈ signers D, i ≠ j → ∀ e, v (.rk i e) = 0) (e2 : ∀ i ∈ signers D, i ≠ j → ∀ e, v (.e2 i e) = 0)
theorem third {D : Scene G} {j v} (z : Zeros D j v) {p : ℕ} (hp : (signers D)[p]? = some j) (η f c) : listSum D η f j v 2 c =
    passed η f 2 (12288 * p) 6 (nth fun e => v (.rk j e)) c + passed η f 2 (12288 * p + 6144) 6 (nth fun e => v (.e2 j e)) c +
      passed η f 2 (12288 * D.T) 32 (nth fun g => v (.e3 g)) c := by
  obtain ⟨len, nd, -⟩ := signers_facts D
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hp
  rw [listSum, if_neg (by norm_num), if_neg (by norm_num), sum_eq_single_of_mem p (mem_range.2 (len ▸ lt)),
    List.getD_eq_getElem _ _ lt, e]
  intro q hq ne
  have lq : q < (signers D).length := len ▸ mem_range.1 hq
  have other : (signers D)[q] ≠ j := fun s => ne ((nd.getElem_inj_iff).1 (s.trans e.symm))
  rw [List.getD_eq_getElem _ _ lq, passed_nil (z.rk _ (List.getElem_mem _) other), passed_nil (z.e2 _ (List.getElem_mem _) other), add_zero]
attribute [local irreducible] passed lifted listSum elem

variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} {f : ℕ → Stream} {η : ℕ → ℕ → ℤ} {i pos done : ℕ} {y z : ℕ → O}
/-- A pass on two inputs, whose sums are y and z. -/
def Two (f : ℕ → Stream) (η : ℕ → ℕ → ℤ) (i pos done : ℕ) (y z : ℕ → O) (p : engine.long.project.Pass) : Prop :=
  ∃ d n φ cnt Y, (∀ u, cnt u ≤ done) ∧ PassAt p f η i 2 pos done d n φ cnt Y ∧ Y 0 = y ∧ Y 1 = z
variable {p : engine.long.project.Pass} (h : Two f η i pos done y z p)
include h
theorem Two.both (k : Usize) (hk : k.val = i ∧ i < 3) {m n : ℕ} (hn : 16384 / strideOf i * m = n) (hm : spanOf i ∣ n)
    (most : done + n ≤ 2 ^ 24) {x : Slice I64} {v b} (hx : Short x.val (strideOf i) m v b) {r m' w}
    (hr : Holds r m' (strideOf i) m w) (hw : Within (modOf (4 * i)) m') : pass_both p k x r ⦃
      Two f η i (pos + n) (done + n) (y + passed η f i pos m v) (z + passed η f i pos m w) ⦄ := by
  obtain ⟨d, n', φ, cnt, Y, c, a, rfl, rfl⟩ := h
  subst hn
  exact spec_mono (pass_both_spec a k hk hm ⟨most, c⟩ rfl hx hr hw) fun _ ⟨_, _, _, _, c', a'⟩ =>
    ⟨_, _, _, _, _, c', a', by simp, by simp⟩
theorem Two.skip (n : Usize) (hn : spanOf i ∣ n.val) : engine.long.project.Pass.skip p n ⦃ Two f η i (pos + n) done y z ⦄ := by
  obtain ⟨d, n', φ, cnt, Y, c, a, e⟩ := h
  exact spec_mono (pass_skip a n hn) fun _ a' => ⟨_, _, _, _, _, c, a', e⟩
theorem Two.finish {y' z'} (e : ∀ c < 4, y c = y' c ∧ z c = z' c) : engine.long.project.Pass.finish p ⦃ r => r.val.length = 2 ∧
    Holds r.val[0]! (modOf (4 * i)) 128 4 y' ∧ Holds r.val[1]! (modOf (4 * i)) 128 4 z' ⦄ := by
  obtain ⟨d, n', φ, cnt, Y, c, a, rfl, rfl⟩ := h
  exact spec_mono (pass_finish a) fun r hr => ⟨hr.1, (hr.2 0 two_pos).eq (by simp [Stride]) fun c hc => (e c hc).1,
    (hr.2 1 one_lt_two).eq (by simp [Stride]) fun c hc => (e c hc).2⟩
omit h
theorem short_part {l : alloc.vec.Vec I64} {n v b} (h : Short l.val 1 n v b) {k : ℕ} (hk : k < n) (a e : Usize)
    (ha : a.val = 16384 * k) (he : e.val = 16384 * (k + 1)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice I64) l ⟨a, e⟩ ⦃ s => Short s.val 1 1 (fun _ => v k) b ⦄ := by
  have len := h.ints.1
  refine spec_mono (At.part l.slice (by omega) (show _ ≤ l.val.length by omega)) fun s hs =>
    ⟨⟨by omega, fun j hj => ?_⟩, fun _ _ => in_any _, fun _ _ => h.small k hk⟩
  have hj : j < 16384 := hj
  rw [hs.2.1 j (by omega), ha, coefs_one _ hj]
  refine (h.ints.2 _ (by omega)).trans ?_
  rw [coefs, Nat.div_one, (at_row hj).1, (at_row hj).2, one_mul]
theorem rk_at {x S w b} (h : OpenAre D S x w b) (hP : InPlace P D) (hj : P.j ∈ S) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.rk P.s.place ⦃ v =>
      Short (alloc.vec.Vec.val v) 16 6 (nth fun e => w (.rk P.j e)) b ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hP.place
  have len := h.rk.length_eq
  refine spec_mono (At.vec x.rk (by omega)) fun v hv => ?_
  have := h.rk.get (i := P.s.place.val) (by omega) lt
  rwa [List.get_eq_getElem, List.get_eq_getElem, e, if_pos hj, ← getElem!_pos, ← hv] at this
theorem mask_bits : MASK_BITS ⦃ r => r.val = 13 ⦄ := by
  unfold MASK_BITS engine.params.RESPONSE_BITS; step*
/-- What link_own reads: the party's own entries u and those of its masks v. -/
structure Reads (P : Signer G) (D : Scene G) (e : Lattice) (ng : engine.relations.Fields) (w mw : Part G → O) (u v : Slot G → O)
    (cu cv : ℕ → O) : Prop where
  (setting : e.setting = P.s) (cts : e.ct.val.length = D.L.cts) (zu : Zeros D P.j u) (zv : Zeros D P.j v)
  (cu : Holds e.committed .Q1 128 42 cu) (cv : Holds ng.cm .Q1 128 42 cv)
  (phases : PhasesAre e.phases.val D fun k => u (.ph k)) (ph : ∀ k, v (.ph k) = -(D.s.a k * v .sk))
  (sk : Short e.own.sk.val 1 1 (fun _ => u .sk) 48) (msk : Short e.masks.sk.val 1 1 (fun _ => v .sk) 7440)
  (uk : Short e.own.uk.val 1 1 (fun _ => u .uk) 48) (muk : Short e.masks.uk.val 1 1 (fun _ => v .uk) 7440)
  (e0 : Short e.e0.val 1 1 (fun _ => u (.e0 0)) 48) (ka : Holds ng.ka .Q2 1 1 fun _ => v (.e0 0))
  (e1 : Short e.e1.val 1 1 (fun _ => u (.e1 0)) 48) (kb : Holds ng.kb .Q2 1 1 fun _ => v (.e1 0))
  (rk : OpenAre D {P.j} e.own w 48 ∧ ∀ k, w (.rk P.j k) = u (.rk P.j k))
  (mrk : OpenAre D {P.j} e.masks mw 7440 ∧ ∀ k, mw (.rk P.j k) = v (.rk P.j k))
  (e2 : Short e.errors.val[0].val 16 6 (nth fun k => u (.e2 P.j k)) 48)
  (ua : ∃ B, FieldsAre D {P.j} ng B ∧ ∀ k, B (.line (.ua P.j k)) = v (.e2 P.j k))
  (e3 : Short e.errors.val[1].val 16 32 (nth fun g => u (.e3 g)) 48) (ub : Holds ng.ub .Q3 16 32 (nth fun g => v (.e3 g)))
theorem link_own_spec (hH : Serves H) (hP : InPlace P D) {c} (hc : CrsIs P D c) {e ng w mw u v cu cv} (R : Reads P D e ng w mw u v cu cv)
    {k t pr} (hk : LinksAre k t pr (some η)) (i : Usize) (hi : i.val < 3) : Lattice.link_own e c k ng i ⦃ r => r.val.length = 2 ∧
      Holds r.val[0]! (modOf (4 * i)) 128 4 (fun c => lifted 128 2 (η (4 * i + c)) (fun e => cu (2 * i + e)) +
        listSum D η (t.stream H (i + 1)) P.j u i c) ∧
      Holds r.val[1]! (modOf (4 * i)) 128 4 fun c => lifted 128 2 (η (4 * i + c)) (fun e => cv (2 * i + e)) +
        listSum D η (t.stream H (i + 1)) P.j v i c ⦄ := by
  have nv := n_val
  have caps := hP.laid.caps.1
  simp only [Lattice.link_own, Link.link_modulus hi, Link.rows_val, secret_deref, secret_new, bind_tc_ok, R.setting]
  refine spec_bind (links_pass hH hk i 2#usize hi (by decide)) fun p0 h0 => ?_
  refine spec_bind (Link.umul 256 _ rfl rfl (by omega)) fun a ea =>
    spec_bind (pass_add h0 0#usize (by decide) R.cu (within_first _) a (a := 2 * i) ⟨by omega, by omega, by norm_num⟩ (by simp)) fun p1 h1 => ?_
  refine spec_bind (Link.umul 256 _ rfl rfl (by omega)) fun a' ea' =>
    spec_bind (pass_add h1 1#usize (by decide) R.cv (within_first _) a' (a := 2 * i) ⟨by omega, by omega, by norm_num⟩ (by simp)) fun p2 h2 => ?_
  have two : Two (t.stream H (i + 1)) η i 0 256 (fun c => lifted 128 2 (η (4 * i + c)) fun e => cu (2 * i + e))
      (fun c => lifted 128 2 (η (4 * i + c)) fun e => cv (2 * i + e)) p2 :=
    ⟨_, _, _, _, _, fun a => by simp [Function.update_apply]; split_ifs <;> omega, h2, by simp, by simp⟩
  clear h0 h1 h2
  obtain ⟨y, ey⟩ : ∃ y, (fun c => lifted 128 2 (η (4 * i + c)) fun e => cu (2 * i + e)) = y := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, (fun c => lifted 128 2 (η (4 * i + c)) fun e => cv (2 * i + e)) = z := ⟨_, rfl⟩
  simp only [fun c => congrFun ey c, fun c => congrFun ez c] at two ⊢
  generalize t.stream H (i + 1) = f at two ⊢
  by_cases i0 : i = 0#usize
  · subst i0
    rw [if_pos rfl]
    refine spec_bind (zeros_spec _) fun v0 h0 => ?_
    have h0 : Short v0.val 1 1 (fun _ => 0) 0 := ⟨⟨h0.1.trans nv, fun j hj => (h0.2 j (nv ▸ hj)).trans (by simp [coefs, co_zero])⟩,
      fun _ _ => in_any _, fun _ _ => (Moulin.Engine.size_eq_zero.2 rfl).le⟩
    refine spec_bind (less_short h0 (y := e.masks.sk.deref) (by simpa using R.msk) (by norm_num)) fun s hs =>
      spec_bind mask_bits fun b hb => spec_bind (factor_one hs b (by rw [hb]; simp [Nominal])) fun fa hf => ?_
    let S (v : Slot G → O) (n : ℕ) (c : ℕ) := ∑ k ∈ range n, passed η f 0 (16384 * k) 1 (fun _ => nth (fun k => v (.ph k)) k) c
    refine spec_bind (Pₘ := Two f η 0 (16384 * D.L.cts) (256 + 16384 * D.L.cts) (y + S u D.L.cts) (z + S v D.L.cts)) ?_
      fun q hq => hq.finish fun c _ => by simp only [listSum, show (0#usize).val = 0 from rfl, if_true, Pi.add_apply, S, and_self]
    refine index_loop _ (fun n q => Two f η 0 (16384 * n) (256 + 16384 * n) (y + S u n) (z + S v n) q) _ _ _ _ (by simp)
      (by simpa [S, ← Pi.zero_def] using two) ?_ ?_
    · intro n it it' q hn en hq
      have hn : n.val < D.L.cts := by simpa [R.cts] using hn
      simp only [Lattice.link_own_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      refine spec_bind (Link.umul _ _ nv rfl (by omega)) fun a1 e1 => spec_bind (Link.uadd _ 1 rfl rfl (by omega)) fun a2 e2 => ?_
      refine spec_bind (Link.umul _ _ nv e2 (by omega)) fun a3 e3 => spec_bind (short_part R.phases hn a1 a3 e1 e3) fun x hx => ?_
      refine spec_bind (crs_a hc (k := ⟨n, by omega⟩) (mem_filter.2 ⟨mem_univ _, hn⟩) n rfl) fun r hr =>
        spec_bind (times_one hr hf) fun r' hr' => ?_
      have hr' : Holds r' .Q1 1 1 fun _ => nth (fun k => v (.ph k)) n :=
        hr'.eq (.inl rfl) fun _ _ => by rw [nth, dif_pos (show n.val < 656 by omega), R.ph]; ring
      refine spec_bind (hq.both 0#usize ⟨rfl, by norm_num⟩ (n := 16384) rfl (dvd_refl _) (by omega) hx hr' (within_first _))
        fun q' hq' => spec.ret ⟨_, rfl, ?_⟩
      have step (v : Slot G → O) : S v (n + 1) = S v n + passed η f 0 (16384 * n) 1 fun _ => nth (fun k => v (.ph k)) n :=
        funext fun c => sum_range_succ _ _
      rwa [step, step, ← add_assoc, ← add_assoc, mul_add, mul_one, ← add_assoc]
    · intro it it' q en hq
      simp only [Lattice.link_own_loop.body, en, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa [R.cts] using hq⟩
  rw [if_neg i0]
  by_cases i1 : i = 1#usize
  · subst i1
    rw [if_pos rfl]
    simp only [LawfulMonad.bind_assoc]
    have one {q pos done y z} (h : Two f η 1 pos done y z q) (most : done + 16384 ≤ 2 ^ 24) {l : alloc.vec.Vec I64} {x r x'}
        (hx : Short l.val 1 1 (fun _ => x) 48) (hr : Holds r .Q2 1 1 fun _ => x') :=
      h.both 1#usize ⟨rfl, by norm_num⟩ (n := 16384) rfl (dvd_refl _) most (x := l.deref) (by simpa [strideOf] using hx) hr (within_refl _)
    refine spec_bind (holds_of _ (l := e.masks.sk.deref) (by simpa using R.msk) (by norm_num)) fun r0 h0 =>
      spec_bind (one two (by norm_num) R.sk h0) fun q1 h1 => ?_
    refine spec_bind (holds_of _ (l := e.masks.uk.deref) (by simpa using R.muk) (by norm_num)) fun r1 g1 =>
      spec_bind (one h1 (by norm_num) R.uk g1) fun q2 h2 => spec_bind (one h2 (by norm_num) R.e0 R.ka) fun q3 h3 => ?_
    exact spec_bind (one h3 (by norm_num) R.e1 R.kb) fun q4 h4 => h4.finish fun c _ => by
      simp only [listSum, show (1#usize).val = 1 from rfl, one_ne_zero, if_true, if_false, Pi.add_apply, add_assoc, zero_add,
        Nat.reduceAdd, and_self]
  obtain rfl : i = 2#usize := by scalar_tac
  rw [if_neg i1]
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 hP.place
  rw [(signers_facts D).1] at lt
  have few := hP.parties.2
  have len : (alloc.vec.Vec.len P.s.parties).val = D.T := by
    simpa [nats, (signers_facts D).1] using congrArg List.length hP.parties.1
  obtain ⟨B, hB, eB⟩ := R.ua
  have st : Stride 16 := by simp [Stride]
  simp only [LawfulMonad.bind_assoc, lengths_eq, bind_tc_ok]
  step as ⟨l0, e0⟩
  refine spec_bind (Link.umul 2 6144 rfl (by simp [e0]) (by norm_num)) fun i4 e4 => spec_bind (Link.umul 12288 _ e4 rfl (by omega))
    fun i5 e5 => spec_bind (two.skip i5 (by rw [e5]; exact Dvd.dvd.mul_right (by decide) _)) fun q1 h1 => ?_
  refine spec_bind (rk_at R.rk.1 hP (by simp)) fun x hx => spec_bind (rk_at R.mrk.1 hP (by simp)) fun x' hx' => ?_
  rw [nth_congr R.rk.2] at hx
  rw [nth_congr R.mrk.2] at hx'
  refine spec_bind (holds_of _ (l := alloc.vec.Vec.deref x') (by simpa using hx') (by norm_num)) fun r hr => ?_
  refine spec_bind (h1.both 2#usize ⟨rfl, by norm_num⟩ (n := 6144) rfl (by decide) (by norm_num) (x := alloc.vec.Vec.deref x)
    (by simpa [strideOf] using hx) hr (within_refl _)) fun q2 h2 => ?_
  step as ⟨s4, e6⟩
  refine ua_at hB hP (by simp) fun ua hua => ?_
  rw [nth_congr eB] at hua
  refine spec_bind (h2.both 2#usize ⟨rfl, by norm_num⟩ (n := 6144) rfl (by decide) (by norm_num) (x := alloc.vec.Vec.deref s4)
    (by simpa [e6, strideOf] using R.e2) hua (within_refl _)) fun q3 h3 => ?_
  step as ⟨l1, e7⟩
  refine spec_bind (Link.umul 2 6144 rfl (by simp [e7]) (by norm_num)) fun i7 e8 => ?_
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  refine spec_bind (Link.umul 12288 (D.T - 1 - P.s.place.val) e8 (by omega) (by omega)) fun i11 e11 =>
    spec_bind (h3.skip i11 (by rw [e11]; exact Dvd.dvd.mul_right (by decide) _)) fun q4 h4 => ?_
  step as ⟨s6, e12⟩
  rw [e5, e11, show 0 + 12288 * P.s.place.val + 6144 + 6144 + 12288 * (D.T - 1 - P.s.place.val) = 12288 * D.T by omega, zero_add] at h4
  refine spec_bind (h4.both 2#usize ⟨rfl, by norm_num⟩ (n := 32768) rfl (by decide) (by norm_num) (x := alloc.vec.Vec.deref s6)
    (by simpa [e12, strideOf] using R.e3) R.ub (within_refl _)) fun q5 h5 => h5.finish fun c _ => ?_
  rw [show (2#usize).val = 2 from rfl, third R.zu hP.place, third R.zv hP.place]
  simp only [Pi.add_apply, add_assoc, and_self]
theorem plus_interval_spec {x : alloc.vec.Vec I64} {a g : ℕ → ℤ} (hx : Ints x.val 16384 a) {iv : Slice _} (hi : Bigs iv.val 16384 g)
    (ba : ∀ i, |a i| ≤ 2 ^ 48) (bg : ∀ i, |g i| ≤ 3 * 2 ^ 47) :
    plus_interval x iv ⦃ r => Short (alloc.vec.Vec.val r) 1 1 (fun _ => elem 1 g 0 + elem 1 a 0) (2 ^ 50) ⦄ := by
  have co1 (x : ℕ → ℤ) {j} (hj : j < 16384) : co (elem 1 x 0) j = x j := by
    have := coefs_elem (d := 1) (.inl rfl) x j
    rwa [coefs, Nat.div_one, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, one_mul] at this
  simp only [plus_interval, secret_deref, bind_tc_ok]
  refine index_loop _ (fun k (s : alloc.vec.Vec I64) => Ints s.val 16384 fun j => if j < k then g j + a j else a j) _ _ _ _ (by simp)
    (by simpa using hx) ?_ ?_
  · intro k it it' s hk en hs
    have hk : k.val < 16384 := by simpa [hx.1] using hk
    simp only [plus_interval_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, aux_deref_mut_eq, Std.lift]
    refine spec_bind (At.vec s (hs.1 ▸ hk)) fun u eu => spec_bind (At.slice iv (hi.1 ▸ hk)) fun b eb => spec_bind (low_i64_spec b) fun l el => ?_
    refine spec_bind (At.vec_cell s (hs.1 ▸ hk)) ?_
    rintro ⟨_, back⟩ ⟨-, e⟩
    have b1 := ba k; have b2 := bg k
    rw [abs_le] at b1 b2
    rw [eb, hi.2 k hk, Int.bmod_eq_of_le (by omega) (by omega)] at el
    have eu : u.val = a k := by rw [eu, hs.2 k hk]; exact if_neg (lt_irrefl _)
    refine spec.ret ⟨_, rfl, by rw [e]; simpa using hs.1, fun j hj => ?_⟩
    rw [e, At.get_set]
    by_cases z : k.val = j
    · beta_reduce
      rw [if_pos ⟨z, hs.1 ▸ hk⟩, if_pos (by omega), core.num.I64.wrapping_add_val_eq, eu, el, ← z, add_comm]
      exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    · rw [if_neg fun y => z y.1, hs.2 j hj]; exact if_congr (by omega) rfl rfl
  · intro it it' s en hs
    simp only [plus_interval_loop.body, en, bind_tc_ok]
    refine spec.ret ⟨_, rfl, ⟨hs.1, fun j hj => ?_⟩, fun _ _ => in_any _, fun _ _ => Moulin.Engine.size_le_iff.2 fun j => ?_⟩
    · rw [hs.2 j hj, coefs_one _ hj, co_add, co1 _ hj, co1 _ hj]; exact if_pos (by simpa [hx.1] using hj)
    · by_cases hj : j < 16384
      · have b1 := ba j; have b2 := bg j
        rw [co_add, co1 _ hj, co1 _ hj]; rw [abs_le] at b1 b2; omega
      · rw [co_eq_zero _ (by omega)]; simp
end Own
end Refine.MoulinBlock.Engine
