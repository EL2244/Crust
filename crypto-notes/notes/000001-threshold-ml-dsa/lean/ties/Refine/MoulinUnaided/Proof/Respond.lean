import Refine.MoulinUnaided.Proof.Extension
import Refine.MoulinUnaided.Proof.CoreFips
/-! # src/online.rs: the cover and round 4 -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-! ## Words of F_P by their place -/
/-- The list l has n words, and word i holds f i. -/
def Has (l : List U64) (n : ℕ) (f : ℕ → Fp) : Prop := l.length = n ∧ ∀ i < n, Word l[i]! (f i)
section Has
variable {l : List U64} {n : ℕ} {f f' : ℕ → Fp}
theorem Has.congr (h : Has l n f) (e : ∀ i < n, f i = f' i) : Has l n f' := ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩
theorem Has.index {s : Slice U64} (h : Has s.val n f) {i : Usize} (hi : i.val < n) :
    Slice.index_usize s i ⦃ a => Word a (f i) ⦄ := by
  have := h.1
  step as ⟨a, ha⟩
  have w := h.2 i hi
  rwa [getElem!_pos _ _ (by omega), ← ha] at w
theorem Has.set (h : Has l n f) (i : ℕ) {b : U64} {y : Fp} (hb : Word b y) :
    Has (l.set i b) n fun g => if g = i then y else f g := by
  refine ⟨by simp [h.1], fun g hg => ?_⟩
  have hl : g < l.length := h.1 ▸ hg
  rw [getElem!_pos _ g (by simpa using hl), List.getElem_set]
  by_cases e : g = i
  · simp [e, hb]
  · have w := h.2 g hg
    rw [getElem!_pos l g hl] at w
    simpa [Ne.symm e, e] using w
theorem Has.of_below {x : Fin n → Fp} (h : Below P l x) : Has l n fun i => if hi : i < n then x ⟨i, hi⟩ else 0 :=
  ⟨h.upto.1, fun i hi => by simpa [hi] using h.at ⟨i, hi⟩⟩
theorem Has.below {x : Fin n → Fp} (h : Has l n f) (e : ∀ i : Fin n, f i = x i) : Below P l x :=
  Upto.below ⟨h.1, fun i _ => (h.2 i i.isLt).congr (e i)⟩
end Has

/-! ## The cover -/
theorem cover_rows : placement.COVER_ROWS.val = 429 := by unfold placement.COVER_ROWS; rfl
theorem powers_spec : online.POWERS ⦃ r => r.val = 427 ⦄ := by
  unfold online.POWERS
  have := cover_rows
  step as ⟨r, h⟩
  scalar_tac
theorem len_l_spec : moulin_core.fips.LEN_L ⦃ r => r.val = 1280 ⦄ := by
  unfold moulin_core.fips.LEN_L moulin_core.fips.L moulin_core.fips.N
  step as ⟨r, h⟩
  scalar_tac

theorem add_powers_spec {run : Slice U64} {n f} (h : Has run.val n f) {j t : U64} {x y : Fp} (hj : Word j x)
    (ht : Word t y) : online.add_powers run j t ⦃ r => Has r.val n fun g => f g + x ^ g * y ⦄ := by
  have len : run.len.val = n := by simpa using h.1
  unfold online.add_powers online.add_powers_loop
  refine index_loop _ (fun k (s : Slice U64 × U64) =>
    Has s.1.val n (fun g => if g < k then f g + x ^ g * y else f g) ∧ Word s.2 (x ^ k * y)) _ _ _ _ (by simp)
    ⟨h.congr fun _ _ => by simp, ht.congr (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨s, t⟩ hi e ⟨h1, h2⟩
    rw [len] at hi
    simp only [online.add_powers_loop.body, e, bind_tc_ok]
    refine spec_bind (h1.index hi) fun a ha => ?_
    rw [if_neg (lt_irrefl _)] at ha
    refine spec_bind (fp_add ha h2) fun b hb => ?_
    refine spec_bind (Slice.update_spec s i b (by simpa [h1.1] using hi)) fun s' hs' => ?_
    refine spec_bind (fp_mul h2 hj) fun t' ht' => (spec_ok _).2 ⟨(s', t'), rfl, ?_, ht'.congr (by ring)⟩
    rw [hs', Slice.set_val_eq]
    refine (h1.set i hb).congr fun g _ => ?_
    by_cases c : g = i.val
    · simp [c]
    · simp only [c, if_false, show g < i.val + 1 ↔ g < i.val by omega]
  · rintro it it' ⟨s, t⟩ e ⟨h1, -⟩
    simp only [online.add_powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.congr fun g hg => by rw [len, if_pos hg]⟩

/-- What the run of coordinate l adds to place n. -/
def runOf (x : Fin 429 → F) (l : Fin 3) (j : Fin 429) (n : ℕ) : Fp :=
  if n / 427 = l.val then point j ^ (n % 427) * coords (x j) l else 0

theorem add_run_spec {z : Slice U64} {f} (h : Has z.val 1280 f) {terms : Slice moulin_core.field.F3} {x : Fin 429 → F}
    (ht : Elts terms.val x) {l stop : Usize} (hl : l.val < 3) (he : stop.val = min (427 * (l.val + 1)) 1280) :
    online.add_cover_loop0_loop0 ⟨0#usize, placement.COVER_ROWS⟩ z terms l stop ⦃ r =>
      Has r.val 1280 (f + ∑ j, runOf x ⟨l, hl⟩ j) ⦄ := by
  unfold online.add_cover_loop0_loop0
  refine sum_loop (fun (s : Slice U64) y => Has s.val 1280 y) (runOf x ⟨l, hl⟩) _ (o := 0) rfl cover_rows h
    (fun i k it it' s y hi e hs => ?_) fun it it' s e => ?_
  · simp only [online.add_cover_loop0_loop0.body, e, bind_tc_ok]
    have hk := k.isLt
    have len := hs.1
    refine spec_bind powers_spec fun p hp => ?_
    step as ⟨a, ha⟩
    rw [hp] at ha
    step as ⟨run, back, h1, h2, h3⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine spec_bind (fp_reduce v) fun j hj => ?_
    replace hj : Word j (point k) := hj.congr (by unfold point; congr 1; scalar_tac)
    refine spec_bind (ht.upto.slice_index (i := i) (by omega)) fun t htt => ?_
    refine spec_bind (htt.index hl) fun c hc => ?_
    have hr : Has run.val (stop.val - 427 * l.val) fun g => y (427 * l.val + g) := by
      refine ⟨by simpa [ha] using h2, fun g hg => ?_⟩
      rw [h1, ha, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      exact hs.2 _ (by omega)
    refine spec_bind (add_powers_spec hr hj hc) fun run' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h3, Slice.setSlice!_val, ha]
    refine ⟨by rw [List.length_setSlice!]; exact len, fun n hn => ?_⟩
    have ik : (⟨i.val, by omega⟩ : Fin 429) = k := Fin.ext (by simpa using hi)
    rw [ik] at hr'
    simp only [Pi.add_apply, runOf]
    by_cases c1 : n < 427 * l.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, if_neg (by omega), add_zero]; exact hs.2 n hn
    by_cases c2 : n < stop.val
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hr'.1]; omega, by omega⟩, if_pos (by omega)]
      refine (hr'.2 _ (by omega)).congr ?_
      dsimp only
      rw [show 427 * l.val + (n - 427 * l.val) = n by omega, show n - 427 * l.val = n % 427 by omega]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hr'.1]; omega), if_neg (by omega), add_zero]; exact hs.2 n hn
  · simp only [online.add_cover_loop0_loop0.body, e, bind_tc_ok]; rfl

theorem add_cover_spec {z : Slice U64} {y : Vec 5 Fp} (h : Below P z.val y) {terms : Slice moulin_core.field.F3}
    {x : Fin 429 → F} (ht : Elts terms.val x) : online.add_cover z terms ⦃ r => Below P r.val (y + spread x) ⦄ := by
  unfold online.add_cover online.add_cover_loop0
  refine spec_mono (sum_loop (fun (s : Slice U64) y => Has s.val 1280 y) (fun l : Fin 3 => ∑ j, runOf x l j) _ (o := 0)
    rfl keys_val (Has.of_below h) (fun l k it it' s y hi e hs => ?_) fun it it' s e => ?_) fun r hr => hr.below fun n => ?_
  · simp only [online.add_cover_loop0.body, e, bind_tc_ok]
    have hk := k.isLt
    have keys := keys_val
    step as ⟨a, ha⟩
    refine spec_bind (Pₘ := fun e : Usize => e.val = min (427 * (l.val + 1)) 1280) ?_ fun stop hstop => ?_
    · split
      · step as ⟨b, hb⟩
        refine spec_bind powers_spec fun p hp => ?_
        step as ⟨c, hc⟩
        scalar_tac
      · exact spec_mono len_l_spec fun r hr => by scalar_tac
    · refine spec_bind (add_run_spec hs ht (by omega) hstop) fun s' hs' => (spec_ok _).2 ⟨s', rfl, ?_⟩
      rwa [show (⟨l.val, by omega⟩ : Fin 3) = k from Fin.ext (by simpa using hi)] at hs'
  · simp only [online.add_cover_loop0.body, e, bind_tc_ok]; rfl
  · have hn : n.val < 1280 := n.isLt
    rw [Pi.add_apply, Pi.add_apply, dif_pos n.isLt, Finset.sum_apply]
    refine congrArg (y n + ·) ?_
    simp only [Finset.sum_apply]
    unfold spread
    refine (sum_eq_single (Fin.ofNat 3 (n.val / 427)) (fun l _ hl => sum_eq_zero fun j _ => if_neg fun c => hl (Fin.ext ?_))
      (fun c => absurd (mem_univ _) c)).trans (sum_congr rfl fun j _ => if_pos ?_)
    all_goals simp only [Fin.val_ofNat]; omega

variable [X : Ext]
theorem cover_terms_spec {R first} {S : RowsOf 429 1} (h : Stores R first S) {ret : Array U64 3#usize} {σ : F}
    (hr : Elt ret σ) : online.cover_terms R ret ⦃ t =>
      Elts t.val fun r => (S.share r).2 0 + extend σ (point r) • (S.share r).1 ⦄ := by
  unfold online.cover_terms online.cover_terms_loop
  refine spec_bind (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) (fun r : Fin 429 => el (extend σ (point r))) _
    cover_rows rfl (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun c hc => ?_
  · simp only [online.cover_terms_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (extension_spec j (by omega) (by omega)) fun w hw => ?_
    replace hw : Upto Word 3 w.val fun b : Fin 3 => ((extW j.val b : ℤ) : Fp) := ⟨by simp, fun b _ => hw b⟩
    refine spec_bind (hw.array_index (i := 0#usize) (by simp)) fun w0 a0 => ?_
    refine spec_bind (hr.index (i := 0#usize) (by simp)) fun r0 b0 => ?_
    refine spec_bind (fp_mul a0 b0) fun m0 c0 => ?_
    refine spec_bind (hw.array_index (i := 1#usize) (by simp)) fun w1 a1 => ?_
    refine spec_bind (hr.index (i := 1#usize) (by simp)) fun r1 b1 => ?_
    refine spec_bind (fp_mul a1 b1) fun m1 c1 => ?_
    refine spec_bind (fp_add c0 c1) fun s1 d1 => ?_
    refine spec_bind (hw.array_index (i := 2#usize) (by simp)) fun w2 a2 => ?_
    refine spec_bind (hr.index (i := 2#usize) (by simp)) fun r2 b2 => ?_
    refine spec_bind (fp_mul a2 b2) fun m2 c2 => ?_
    refine spec_bind (fp_add d1 c2) fun s2 d2 => ?_
    refine spec_bind (f3_of d2) fun t ht => ?_
    refine spec_bind (alloc.vec.Vec.push_spec p t (by scalar_tac)) fun p' hp' =>
      (spec_ok _).2 ⟨p', t, rfl, hp', ht.congr (congrArg el ?_)⟩
    rw [extend_point, Fin.sum_univ_three, hj]; rfl
  · simp only [online.cover_terms_loop.body, e, bind_tc_ok]; rfl
  · refine spec_bind (elements_spec h (c := c.deref) (by rw [deref_val]; exact hc.elts) (by norm_num)) fun o ho => ?_
    refine spec_mono (check_each_spec ho) fun t ht => ht.congr (funext fun r => ?_)
    simp only [Held.check, Claim.check, RowsOf.share, RowsOf.held, Fin.sum_univ_one, Algebra.smul_def, basis_eq, el]
    simp

theorem respond : Respond := by
  intro c H mu W' p s σ σ' share ks hs party hσ hk
  obtain ⟨S, hS, rows, -⟩ := hs.last.cover
  have hy := (hs.last.nonce party).upto
  unfold online.respond
  refine spec_bind (challenge_of hs.pick.holds.2.2.2.1) fun ch hch => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (challenge_times (n := 5) hch (v := share.to_slice) (x := ks) (by simpa using hk)) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind len_l_spec fun i _ => ?_
  refine spec_bind len_l_spec fun n hn => ?_
  unfold online.respond_loop
  refine spec_bind (push_loop_with Word (fun p : alloc.vec.Vec U64 => p.val) (embed (c.a.y + scale p.c ks)) s.last _ hn rfl
    (fun i it it' z lt e hz => ?_) fun it it' z e => ?_) ?_
  · simp only [online.respond_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (hy.vec_index lt) fun a ha => ?_
    refine spec_bind (hv.upto.vec_index lt) fun b hb => ?_
    refine spec_bind (fq_add ha hb) fun d hd => ?_
    simp only [fq_value, Std.lift, bind_tc_ok]
    refine spec_bind (fp_reduce _) fun w hw => ?_
    refine spec_bind (secret_push _ z w (by have : i.val < 1280 := lt; scalar_tac)) fun z' hz' =>
      (spec_ok _).2 ⟨z', w, rfl, hz', hw.congr ?_⟩
    show _ = (((c.a.y _ + scale p.c ks _).val : ℕ) : Fp)
    rw [← show d.val = _ from hd]; congr 1
  · simp only [online.respond_loop.body, e, bind_tc_ok]; rfl
  · rintro ⟨_, z⟩ ⟨rfl, hz⟩
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (cover_terms_spec hS hσ) fun t ht => ?_
    simp only [secret_deref, bind_tc_ok]
    refine spec_bind (add_cover_spec (y := embed (c.a.y + scale p.c ks)) (terms := alloc.vec.Vec.deref t) hz.below
      (by rw [deref_val]; exact ht)) fun r hr => (spec_ok _).2 ?_
    refine Below.congr hr ?_
    simp only [Attempt.respond, Shares.cover, rows]
end Refine.MoulinUnaided
