import Refine.LargeEngine.Proof.CheckFields.BitWords
import Refine.LargeEngine.Proof.Calls.Rings
import Refine.SeedEngine.Proof.Small
/-! # Elements and sums in the check ring of bits -/
noncomputable section
namespace Refine.LargeEngine.Proof.Fields
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open seed_engine (k.K k.Wide)
open OnBit (R Is val is_at)
open base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64

/-- Eight elements, and eight sums. -/
abbrev TenK (a : Array k.K 8#usize) (f : Ten .Bit) : Prop := ∀ c < 8, OneK a.val[c]! (f c)
abbrev SumsK (a : Array k.Wide 8#usize) (f : Ten .Bit) : Prop := ∀ c < 8, SumK a.val[c]! (f c)
theorem repeat_at {T : Type} [Inhabited T] (N : Usize) (x : T) {c : ℕ} (h : c < N.val) : (Array.repeat N x).val[c]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
/-- A loop that writes lane c in turn c. -/
theorem eight_loop {T : Type} [Inhabited T] (body : Span × Array T 8#usize → Result (ControlFlow (Span × Array T 8#usize) (Array T 8#usize)))
    (P : ℕ → T → Prop) (s : Array T 8#usize) (hs : ∀ (c : Usize) it it' (x : Array T 8#usize), c.val < 8 → nextOf it = ok (some c, it') →
      x.val[c.val]! = s.val[c.val]! → body (it, x) ⦃ r => ∃ v, P c.val v ∧ r = .cont (it', x.set c v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, 8#usize⟩, s) ⦃ r => ∀ c < 8, P c r.val[c]! ⦄ :=
  spec_mono (fill_loop body P _ _ s (by simp) (by simp) (fun c it it' x _ hc e _ same => hs c it it' x hc e (same _ (.inr le_rfl))) hd)
    fun _ h c hc => h.1 c (by simp) hc
theorem put_spec {T : Type} {N : Usize} (a : Array T N) (i : Usize) (v : T) (h : i.val < N.val) : Array.update a i v ⦃ r => r = a.set i v ⦄ :=
  Array.update_spec a i v (by simpa using h)
theorem each_const {Z : Type} {f : Z → Result Z} {z : Z} (h : ∀ x, f x = ok z) (l : List Z) :
    ∃ m, zeroize.each f l = ok m ∧ m.val = List.replicate l.length z := by
  induction l with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨m, e, e'⟩ := ih
    rw [zeroize.each, h, e]
    simp only [bind_tc_ok]
    exact ⟨_, rfl, by simp [e', List.replicate_succ]⟩
theorem wipe_array {Z : Type} {N : Usize} {z : zeroize.Zeroize Z} (h : ∀ a, ∃ b, z.zeroize a = ok b) (a : Array Z N) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize z a = ok b := by
  obtain ⟨m, e⟩ := Calls.each_ok z.zeroize h a.val
  exact ⟨_, by rw [Array.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok]⟩

theorem add_value_K (a b : k.K) (x y : Chk .Bit) (s : U64) (v : ℤ) (ha : OneK a x) (hb : OneK b y) (hs : IsValue .Bit s v) :
    add_value a b s ⦃ r => OneK r (x + y * v) ⦄ :=
  spec_bind (all_spec s) fun m hm => spec_bind (masked_K b y hb m s v hs hm) fun u hu => plus_K a u _ _ ha hu
theorem invert_K (a : k.K) (x : Chk .Bit) (ha : OneK a x) : invert a ⦃ r => OneK r (Ring.inverse x) ⦄ := by
  obtain rfl := oneK.1 ha
  exact spec_mono (inverseK_spec a) fun _ => oneK.2
theorem draw_K (st : mldsa.keccak.Stream) (s : Source) (y : Chk .Bit) (s' : Source) (hs : From st s) (e : drawChk .Bit s = some (y, s')) :
    draw_one st ⦃ r st' => OneK r y ∧ From st' s' ⦄ := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine spec_mono (drawK_spec st hs) ?_
  rintro ⟨r, st'⟩ ⟨h, h'⟩
  refine ⟨oneK.2 (h.trans ?_), h'⟩
  have lt : number (Refine.Mldsa.read s.1 s.2 32) < 2 ^ 256 := (Rust.number_lt _).trans_eq (by simp [Refine.Mldsa.read])
  rw [kOf, digits_along _ lt]
  refine Eq.trans ?_ (ofCoefs_along (ρ := .Bit) _).symm
  refine along_congr gen fun i hi => congrArg Nat.cast ?_
  simp [split, degreeOf, hi, Nat.toNat_testBit]
theorem meets_K (a : k.K) : (∃ m < 16, ¬ IsUnit (elK a - digits gen m)) ↔ wide a.val < 16 := by
  simp only [unit_K, not_not, sub_eq_zero]
  refine ⟨fun ⟨m, hm, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  rwa [digits_gen_inj (wide_four a) (by omega) e]
theorem is_node_K (a : k.K) (x : Chk .Bit) (ha : OneK a x) : is_node a ⦃ r => (r = true ↔ MeetsNode .Bit x) ⦄ := by
  obtain rfl := oneK.1 ha
  refine spec_mono (P₀ := fun r => r = true ↔ wide a.val < 16) ?_ fun r hr => hr.trans (meets_K a).symm
  unfold is_node
  obtain ⟨x, y, z, w, ha⟩ := four a
  rw [ha]
  simp only [wide_cons, wide_nil]
  step*
  simp only [ha, List.getElem_cons_succ, List.getElem_cons_zero] at *
  have : i.val < 16 := by scalar_tac
  simp only [decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_or, *, show (0#u64 : U64).val = 0 from rfl, Nat.or_eq_zero_iff] at *
  omega
theorem powers_K : powers ⦃ r => TenK r fun c => rootOf .Bit ^ c ⦄ := by
  refine spec_bind (of_spec 16#usize) fun e he => spec_mono (powers_spec e he) fun r hr c hc => oneK.2 ?_
  have := congrArg (·.getD c 0) hr
  rw [Gaps.elsK_getD _ (by simpa using hc)] at this
  rw [this, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range, show degree (16#usize).val = 8 from rfl,
    if_pos hc]
  rfl
theorem set_lane_K (a : Array k.K 8#usize) (f : Ten .Bit) (c : Usize) (b : k.K) (y : Chk .Bit) (ha : TenK a f) (hc : c.val < 8) (hb : OneK b y) :
    set_lane a c b ⦃ r => TenK r (Function.update f c.val y) ⦄ :=
  spec_mono (Turns.array_put a c b hc) fun r hr d hd => by
    rw [hr, Turns.get_set _ _ _ (by simpa using hc), Function.update_apply]
    split
    exacts [hb, ha d hd]
theorem add_to_K (a b : Array k.K 8#usize) (f g : Ten .Bit) (ha : TenK a f) (hb : TenK b g) : add_to a b ⦃ r => TenK r (f + g) ⦄ := by
  unfold add_to add_to_loop
  refine eight_loop _ (fun c v => OneK v (f c + g c)) a ?_ fun it it' x e => by simp [add_to_loop.body, e]
  intro c it it' x hc e same
  simp only [add_to_loop.body, e, bind_tc_ok]
  exact spec_bind (Turns.array_at x c hc) fun u hu => spec_bind (Turns.array_at b c hc) fun v hv =>
    spec_bind (plus_K u v _ _ (hu ▸ same ▸ ha _ hc) (hv ▸ hb _ hc)) fun w hw => spec_bind (put_spec x c w hc) fun _ e =>
      (spec_ok _).2 ⟨w, hw, by rw [e]⟩
theorem add_outer_K (a : Array k.K 8#usize) (b : k.K) (p : Element) (f : Ten .Bit) (y : Chk .Bit) (v : ℕ → ℤ) (ha : TenK a f) (hb : OneK b y)
    (hp : AreValues .Bit p v) : add_outer a b p ⦃ r => TenK r fun c => f c + y * v c ⦄ := by
  unfold add_outer add_outer_loop
  refine eight_loop _ (fun c u => OneK u (f c + y * v c)) a ?_ fun it it' x e => by simp [add_outer_loop.body, e]
  intro c it it' x hc e same
  simp only [add_outer_loop.body, e, bind_tc_ok]
  exact spec_bind (Turns.array_at x c hc) fun u hu => spec_bind (Turns.array_at p c hc) fun s hs => spec_bind (all_spec s) fun m hm =>
    spec_bind (masked_K b y hb m s _ (hs ▸ hp _ hc) hm) fun z hz => spec_bind (plus_K u z _ _ (hu ▸ same ▸ ha _ hc) hz) fun w hw =>
      spec_bind (put_spec x c w hc) fun _ e => (spec_ok _).2 ⟨w, hw, by rw [e]⟩
theorem shift_K (a : Array k.K 8#usize) (f : Ten .Bit) (t : Usize) (ha : TenK a f) (h : t.val < 256) :
    shift a t ⦃ r => TenK r fun c => f c * ex .Bit ^ t.val ⦄ := by
  unfold shift
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  step as ⟨u, hu⟩
  refine spec_bind (Turns.array_put _ w u (by scalar_tac)) fun b hb => ?_
  have one : OneK b (ex .Bit ^ t.val) := by
    have := isChk_of bitHuge (l := b.val) (f := fun j => if j = t.val then 1 else 0) (OnBit.reduced _) fun j _ => by
      rw [OnBit.see_eq, hb, Copy.bit_set _ _ _ (by simp; omega)]
      split
      · rw [Copy.shl_bit (x := 1#u64) hu _ (by omega), show (1#u64).val = 2 ^ 0 from rfl, Nat.testBit_two_pow]
        by_cases c : j = t.val
        · rw [if_pos c, decide_eq_true (by omega), decide_eq_true (by omega)]; simp [OnBit.val_true]
        · rw [if_neg c, ← Bool.decide_and, decide_eq_false (by omega)]; simp [OnBit.val_false]
      · rw [← OnBit.see_eq, see_zero_K, if_neg (by omega), Int.cast_zero]
    rwa [ofCoefs_single (ρ := .Bit) 1 h, Int.cast_one, one_mul] at this
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  refine spec_bind (times_each_spec a.to_slice (Array.repeat 8#usize b).to_slice (by simp)) fun s hs => (spec_ok _).2 fun c hc => oneK.2 ?_
  have l : s.val.length = 8 := by simpa [elsK] using congrArg List.length hs
  rw [Array.from_slice_val _ _ l, ← Gaps.elsK_getD _ (l ▸ hc), hs, Gaps.zip_getD _ _ _ (by simpa using hc) (by simpa using hc), to_slice_val,
    to_slice_val, repeat_at _ _ hc, oneK.1 one, oneK.1 (ha c hc)]
  rfl

theorem sum_K : sum ⦃ r => SumsK r 0 ⦄ :=
  spec_bind defaultWide_spec fun _ h => (spec_ok _).2 fun c hc => by rw [repeat_at _ _ hc]; exact wideK.2 h
theorem add_lanewise_K (s : Array k.Wide 8#usize) (a b : Array k.K 8#usize) (e f g : Ten .Bit) (hs : SumsK s e) (ha : TenK a f) (hb : TenK b g) :
    add_lanewise s a b () ⦃ r _ => SumsK r (e + f * g) ∧ True ⦄ := by
  unfold add_lanewise add_lanewise_loop
  refine spec_bind (eight_loop _ (fun c u => SumK u (e c + f c * g c)) s ?_ fun it it' x e => by simp [add_lanewise_loop.body, e])
    fun r hr => (spec_ok _).2 ⟨hr, trivial⟩
  intro c it it' x hc e same
  simp only [add_lanewise_loop.body, e, bind_tc_ok]
  refine spec_bind (lend x c hc) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact spec_bind (Turns.array_at a c hc) fun u hu => spec_bind (Turns.array_at b c hc) fun v hv =>
    spec_bind (add_product_K _ u v _ _ _ (same ▸ hs _ hc) (hu ▸ ha _ hc) (hv ▸ hb _ hc)) fun w hw => (spec_ok _).2 ⟨w, hw, rfl⟩
theorem add_scaled_by_K (s : Array k.Wide 8#usize) (a : k.K) (b : Array k.K 8#usize) (e : Ten .Bit) (x : Chk .Bit) (g : Ten .Bit)
    (hs : SumsK s e) (ha : OneK a x) (hb : TenK b g) : add_scaled_by s a b () ⦃ r _ => SumsK r (e + x • g) ∧ True ⦄ := by
  unfold add_scaled_by add_scaled_by_loop
  refine spec_bind (eight_loop _ (fun c u => SumK u (e c + x * g c)) s ?_ fun it it' x e => by simp [add_scaled_by_loop.body, e])
    fun r hr => (spec_ok _).2 ⟨hr, trivial⟩
  intro c it it' z hc e same
  simp only [add_scaled_by_loop.body, e, bind_tc_ok]
  refine spec_bind (lend z c hc) ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact spec_bind (Turns.array_at b c hc) fun v hv =>
    spec_bind (add_product_K _ a v _ _ _ (same ▸ hs _ hc) ha (hv ▸ hb _ hc)) fun w hw => (spec_ok _).2 ⟨w, hw, rfl⟩
theorem take_K (s : Array k.Wide 8#usize) (e : Ten .Bit) (hs : SumsK s e) : take s ⦃ r s' => TenK r e ∧ SumsK s' 0 ⦄ := by
  unfold take take_loop
  refine spec_bind (eight_loop _ (fun c u => OneK u (e c)) _ ?_ fun it it' x e => by simp [take_loop.body, e]) fun r hr => ?_
  · intro c it it' x hc h _
    simp only [take_loop.body, h, bind_tc_ok]
    exact spec_bind (Turns.array_at s c hc) fun w hw => spec_bind (reduceK_spec w) fun u hu => spec_bind (put_spec x c u hc) fun _ e =>
      (spec_ok _).2 ⟨u, oneK.2 (hu.trans (wideK.1 (hw ▸ hs _ hc))), by rw [e]⟩
  · obtain ⟨z, ez, hz⟩ := spec_imp_exists defaultWide_spec
    obtain ⟨m, em, hm⟩ := each_const (f := (zeroize.Zeroize.Blanket seed_engine.k.Wide.Insts.ZeroizeDefaultIsZeroes).zeroize) (fun _ => ez) s.val
    rw [Array.Insts.ZeroizeZeroize.zeroize, em]
    simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨hr, fun c hc => ?_⟩
    rw [Array.from_val, hm, getElem!_pos _ _ (by simpa using hc), List.getElem_replicate]
    exact wideK.2 hz
theorem total_K (s : Array k.Wide 8#usize) (e : Ten .Bit) (hs : SumsK s e) : total s ⦃ r s' => OneK r (∑ c ∈ range 8, e c) ∧ SumsK s' 0 ⦄ := by
  unfold total total_loop
  refine spec_bind (take_K s e hs) ?_
  rintro ⟨a, s'⟩ ⟨ha, hs'⟩
  refine spec_bind (index_loop _ (fun n r => OneK r (∑ c ∈ range n, e c)) (fun r => OneK r (∑ c ∈ range 8, e c)) _ _ _ (by simp) zero_K ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨hr, hs'⟩
  · intro c it it' o hc h ho
    simp only [total_loop.body, h, bind_tc_ok]
    exact spec_bind (Turns.array_at a c hc) fun u hu => spec_bind (plus_K o u _ _ ho (hu ▸ ha _ hc)) fun w hw =>
      (spec_ok _).2 ⟨w, rfl, by rwa [sum_range_succ]⟩
  · intro it it' o h ho
    simp only [total_loop.body, h, bind_tc_ok]
    exact ⟨_, rfl, ho⟩

variable [Fact Words64]
theorem read_K (p : Slice U64) (a : Usize) (h : a.val + 256 ≤ per .Bit * p.val.length) (ha : a.val < 2 ^ 62) :
    base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.read p a ⦃ r =>
      OneK r (ofCoefs .Bit fun i => (LargeEngine.lane .Bit p.val (a.val + i) : ℕ)) ⦄ := by
  simp only [base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.read, lift, Array.to_slice_mut,
    bind_tc_ok]
  refine spec_bind (Calls.Base.add_lanes_spec base.Bit.Insts.Large_engineBaseBaseU64 (Array.to_slice seed_engine.k.K.ZERO) p 0#usize a 256#usize
    (by simp [per]) h (by simp) (by simp; omega) (OnBit.reduced _) (OnBit.reduced _)) fun s hs => (spec_ok _).2 ?_
  refine isChk_of bitHuge (f := fun i => (LargeEngine.lane .Bit p.val (a.val + i) : ℕ)) (OnBit.reduced _) fun i hi => ?_
  have hi : i < 256 := hi
  rw [Array.from_slice_val _ _ (by simpa using hs.1), hs.2.2 i (by simpa [per] using hi), to_slice_val]
  dsimp only
  rw [see_zero_K]
  simp [hi, see]
theorem write_K (p : Slice U64) (a : Usize) (b : k.K) (y : Chk .Bit) (h : a.val + 256 ≤ per .Bit * p.val.length) (ha : a.val < 2 ^ 62)
    (hp : Reduced .Bit p.val) (hb : OneK b y) : write p a b ⦃ r => Became .Bit p.val r.val fun i =>
      see .Bit p.val i + if a.val ≤ i ∧ i < a.val + 256 then (coef .Bit y (i - a.val) : ZMod (size .Bit)) else 0 ⦄ := by
  simp only [write, lift, bind_tc_ok]
  refine spec_mono (Calls.Base.add_lanes_spec base.Bit.Insts.Large_engineBaseBaseU64 p (Array.to_slice b) a 0#usize 256#usize h
    (by simp [per]) (by simp; omega) (by simp) hp (OnBit.reduced _)) fun r hr => ⟨hr.1, hr.2.1, fun i hi => (hr.2.2 i hi).trans ?_⟩
  refine congrArg _ (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
  rw [← see_of_isChk bitHuge hb (show i - a.val < 256 by omega)]
  simp

end Refine.LargeEngine.Proof.Fields
