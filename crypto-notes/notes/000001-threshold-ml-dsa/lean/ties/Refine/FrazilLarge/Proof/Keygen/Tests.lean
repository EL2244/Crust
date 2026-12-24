import Refine.FrazilLarge.Proof.Keygen.Values
import Refine.FrazilLarge.Proof.Dealer.Take
/-! # The lists 2 to 4 -/
noncomputable section
namespace Refine.FrazilLarge.Generation.Small
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open Script (branch_ok branch_err residual_err Shows)
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open frazil_large.keygen (Keygen Host First Stage)
open large_engine.base (Ring Data Planes)
open large_engine.points (Terms)
open large_engine.program (Program Plan Wire)
open large_engine.keys (Keys Request Salt)
open large_engine.run (Run)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read Gives AllRed)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.FrazilLarge.Calls
open Refine.LargeEngine.Build (idx sidx umax)
open Finset
open Refine.LargeEngine.Proof.Gauss (vget vput)
open Refine.FrazilLarge.Proof.Dealer (plane_set holds_digest)
open Refine.Frazil.Proof.View (flat_get)

/-! ## What a holder keeps -/
theorem kept_fit {p : Profile} {late : Prop} {x : keygen.Kept} {y : Kept} (h : IsKept x y) (s : Sizes p late y) :
    IsKept x (kept x) ∧ Sizes p late (kept x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have e {Self ty ρ} {a : Planes Self (UScalar ty)} {g} (h : Holds ρ a g) : sizes (seen ρ a) = sizes g := Prod.ext h.planes h.count
  refine ⟨⟨holds_seen h1, holds_seen h2, holds_seen h3, holds_seen h4, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => ?_),
    holds_seen h6, holds_seen h7, holds_seen h8, holds_seen h9⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact holds_seen ((List.forall₂_iff_get.1 h5).2 i hi (h5.length_eq ▸ hi))
  · have : (x.masks.val.map (seen .Q)).map sizes = y.masks.map sizes := List.forall₂_eq_eq_eq ▸
      List.forall₂_map_left_iff.2 (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h5.imp fun _ _ => e)))
    simpa only [Sizes, kept, List.map_cons, List.map_nil, e h1, e h2, e h3, e h4, e h6, e h7, e h8, e h9, this] using s
theorem data_sizes {d : Data} {v v' : LargeEngine.Vector} (h : IsData d v) (h' : IsData d v') : sizes v'.grid = sizes v.grid := by
  rcases Pairs.isData_cases h with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl, a⟩ | ⟨_, _, rfl, rfl, a⟩ | ⟨_, _, rfl, rfl, a⟩ | ⟨_, _, rfl, rfl, a⟩ | ⟨_, _, rfl, rfl, a⟩ <;>
    rcases Pairs.isData_cases h' with ⟨e, rfl⟩ | ⟨_, _, e, rfl, b⟩ | ⟨_, _, e, rfl, b⟩ | ⟨_, _, e, rfl, b⟩ | ⟨_, _, e, rfl, b⟩ | ⟨_, _, e, rfl, b⟩ <;>
    cases e <;> first | rfl | exact Prod.ext (a.agree b).1 (a.agree b).2.1
theorem owns_iff {p : Profile} {i : ℕ} {own : List Data} : Owns p i own ↔ ∃ v, AreData own v ∧ Shape 1 v (partsOf p i) := by
  simp only [Owns, Shape, one_mul]
theorem own_facts {K : Keygen} {i : ℕ} (hp : Listed K.profile) (h : Owns K.profile i K.own.val) : AreData K.own.val (ownOf K) ∧ Light (ownOf K) := by
  obtain ⟨v, hv, s⟩ := owns_iff.1 h
  have e : AreData K.own.val (ownOf K) := epsilon_spec ⟨v, hv⟩
  have l := s.light hp (by omega)
  refine ⟨e, e.length_eq ▸ hv.length_eq ▸ l.1, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have lt : j < K.own.val.length := e.length_eq ▸ hj
  obtain ⟨a, b⟩ := Prod.mk.inj (data_sizes ((List.forall₂_iff_get.1 hv).2 j lt (hv.length_eq ▸ lt)) ((List.forall₂_iff_get.1 e).2 j lt hj))
  rw [show (ownOf K)[j].grid.planes = _ from a, show (ownOf K)[j].grid.count = _ from b]
  exact l.2 _ (List.get_mem ..)
section
variable {p : Profile} {m : ℕ} {v : List LargeEngine.Vector}
theorem shape_one (h : Listed p) : Shape m v (partsOf p 1) ↔
    ∃ a b, v = [some (.Wide, a), some (.Wide, b)] ∧ sizes a = (m * 8, wiresOf p) ∧ sizes b = (m * 8, 1) := by
  have e := word_val (n := wiresOf p) (by have := wires_le h; omega)
  refine ⟨fun s => ?_, by rintro ⟨a, b, rfl, ha, hb⟩; exact .cons ⟨a, rfl, e.symm ▸ ha⟩ (.cons ⟨b, rfl, hb⟩ .nil)⟩
  obtain _ | ⟨⟨a, rfl, ha⟩, _ | ⟨⟨b, rfl, hb⟩, ⟨⟩⟩⟩ : Shape m v [_, _] := s
  exact ⟨a, b, rfl, e ▸ ha, hb⟩
theorem shape_two : Shape m v (partsOf p 2) ↔ ∃ a b c, v = [some (.Bit, a), some (.Wide, b), some (.Q, c)] ∧
    sizes a = (m * 8, 1) ∧ sizes b = (m * 8, 12) ∧ sizes c = (m * 1, 12) := by
  refine ⟨fun s => ?_, by rintro ⟨a, b, c, rfl, ha, hb, hc⟩; exact .cons ⟨a, rfl, ha⟩ (.cons ⟨b, rfl, hb⟩ (.cons ⟨c, rfl, hc⟩ .nil))⟩
  obtain _ | ⟨⟨a, rfl, ha⟩, _ | ⟨⟨b, rfl, hb⟩, _ | ⟨⟨c, rfl, hc⟩, ⟨⟩⟩⟩⟩ : Shape m v [_, _, _] := s
  exact ⟨a, b, c, rfl, ha, hb, hc⟩
theorem shape_three : Shape m v (partsOf p 3) ↔ ∃ a, v = [some (.Bit, a)] ∧ sizes a = (m * 8, 32) := by
  refine ⟨fun s => ?_, by rintro ⟨a, rfl, ha⟩; exact .cons ⟨a, rfl, ha⟩ .nil⟩
  obtain _ | ⟨⟨a, rfl, ha⟩, ⟨⟩⟩ : Shape m v [_] := s
  exact ⟨a, rfl, ha⟩
end
theorem view_at {Self ty} (H : large_engine.base.Held Self (UScalar ty)) {ρ} [HeldLaws H ρ] {slots : Slice Data} {v g} (i : Usize)
    (h : AreData slots.val v) (e : v[i.val]? = some (some (ρ, g))) :
    ∃ d x, Slice.index_usize slots i = ok d ∧ keygen.view H d = ok (.Ok x) ∧ Holds ρ x g := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨x, ex, hx⟩ := view_eq H (e ▸ show IsData _ v[i.val] from (List.forall₂_iff_get.1 h).2 i.val (h.length_eq ▸ lt) lt)
  exact ⟨_, x, sidx slots i (h.length_eq ▸ lt), ex, hx⟩
theorem nats_bang {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = l[i]!.val := by
  rw [← nats_getD!, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
/-- Profile, caps and keys stay. -/
def Keeps (K K' : Keygen) : Prop := K'.profile = K.profile ∧ K'.caps = K.caps ∧ K'.keys = K.keys
theorem test_pos {c : Prop} (h : c) (e : Abort) : test c e = .ok () := if_pos h
theorem test_neg {c : Prop} (h : ¬ c) (e : Abort) : test c e = .error e := if_neg h
theorem half_eq (fresh : Digest) (z : Array U8 32#usize) : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) fresh ⟨32#usize⟩ = ok s ∧
    core.slice.Slice.copy_from_slice core.marker.CopyU8 z.to_slice s = ok s ∧ z.from_slice s = half fresh := by
  obtain ⟨s, e, h, l⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨32#usize⟩ fresh.to_slice (by simp))
  have l : s.val.length = 32 := l
  refine ⟨s, e, Build.eq_ok (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [l])), Pairs.array_inj ?_⟩
  rw [Pairs.filled z s l, half, bytes_arr, h]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < 32 := by simpa using h2
  rw [List.getElem_ofFn]
  simp [List.slice, fixed, fix, bytes, show i < 64 by omega]

variable [W : Fact Words64]
theorem fails_of {K : Keygen} {k b fresh e} (h : On K k)
    (n : Keygen.next { K with stage := .Ended } k K.stage b fresh ⦃ r K' => r = .Err e ∧ Keeps K K' ⦄) : Fails (Keygen.step K k b fresh) K e := by
  rw [Fails, step_eq K k b fresh h.1 h.2.1]
  refine spec_bind n ?_
  rintro ⟨_, K'⟩ ⟨rfl, s⟩
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, s⟩
theorem sends_of {K : Keygen} {k b fresh out c} (h : On K k) (n : Sends (Keygen.next { K with stage := .Ended } k K.stage b fresh) out c) :
    Sends (Keygen.step K k b fresh) out c := by
  rw [Sends, step_eq K k b fresh h.1 h.2.1]
  refine spec_bind n ?_
  rintro ⟨_, K'⟩ ⟨⟨v, rfl, e⟩, f⟩
  exact (spec_ok _).2 ⟨⟨v, rfl, e⟩, f⟩

theorem judge_spec (K : Keygen) (slots : Slice Data) {shown y} (hp : Listed K.profile) (hc : nats K.caps.val = [138100, 1912958658])
    (hy : K.kept = some y) (hs : AreData slots.val shown) (s : Shape K.profile.terms.slots.val shown (partsOf K.profile 2)) :
    ∃ v : alloc.vec.Vec Data, v.val = [.Bit y.seed] ∧
      Keygen.judge K slots = ok (if Judged (nats K.shown.val) shown then .Ok () else .Err .Test, { K with own := v }) := by
  have sz := hp.sizes
  obtain ⟨g0, g1, g2, rfl, e0, e1, e2⟩ := shape_two.1 s
  simp only [sizes, Prod.mk.injEq] at e0 e1 e2
  obtain ⟨_, x0, i0, v0, h0⟩ := view_at onBit 0#usize hs rfl
  obtain ⟨_, x1, i1, v1, h1⟩ := view_at onWide 1#usize hs rfl
  obtain ⟨_, x2, i2, v2, h2⟩ := view_at onQ 2#usize hs rfl
  obtain ⟨_, et, -⟩ := spec_imp_exists rule.TIE_spec
  have first : keygen.Keygen.judge_loop0 ⟨0#usize, 2#usize⟩ K.caps K.shown x0 true ⦃ r => (r = true ↔ ∀ b < 2, valueOf .Bit g0 b 0 +
      (if (nats K.shown.val)[b]! < [138100, 1912958658][b]! then 1 else 0) = 1) ⦄ := by
    unfold keygen.Keygen.judge_loop0
    refine index_loop _ (fun k (r : Bool) => r = true ↔ ∀ b < k, valueOf .Bit g0 b 0 +
      (if (nats K.shown.val)[b]! < [138100, 1912958658][b]! then 1 else 0) = 1) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro b it it' r hb n h
      have hb : b.val < 2 := by simpa using hb
      simp only [keygen.Keygen.judge_loop0.body, n, bind_tc_ok, uncurry_apply_pair, lift, Gauss.aget K.shown b hb, Gauss.aget K.caps b hb]
      refine spec_bind (value_spec _ (.inl rfl) x0 h0 b 0#usize (by omega) (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have lt : v.val < 2 := by rw [hv, valueOf]; simp only [LargeEngine.size]; omega
      rw [Bool.and_eq_true, h, Nat.forall_lt_succ_right]
      refine and_congr_right' (decide_eq_true_iff.trans ?_)
      rw [← hc, UScalar.eq_equiv, UScalar.val_xor, ← show v.val = valueOf .Bit g0 b.val 0 from hv, nats_bang, nats_bang]
      by_cases c : K.shown.val[b.val]! < K.caps.val[b.val]!
      · rw [if_pos (show K.shown.val[b.val]!.val < _ from c), decide_eq_true c]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 lt) with k | k <;> simp [k]
      · rw [if_neg (show ¬ K.shown.val[b.val]!.val < _ from c), decide_eq_false c]
        simp
    · intro it it' r n h
      simp only [keygen.Keygen.judge_loop0.body, n, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  obtain ⟨good, eg, hg⟩ := spec_imp_exists first
  have second : keygen.Keygen.judge_loop1 ⟨0#usize, keygen.TESTS⟩ x1 x2 good ⦃ r => (r = true ↔ good = true ∧
      ∀ k < 12, low .Wide 64 (g1.val 0 k) % q = low .Q 23 (g2.val 0 k)) ⦄ := by
    unfold keygen.Keygen.judge_loop1 keygen.TESTS
    refine index_loop _ (fun j (r : Bool) => r = true ↔ good = true ∧ ∀ k < j, low .Wide 64 (g1.val 0 k) % q = low .Q 23 (g2.val 0 k))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj n h
      have hj : j.val < 12 := by simpa using hj
      simp only [keygen.Keygen.judge_loop1.body, n, bind_tc_ok, uncurry_apply_pair, lift]
      refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x1 g1 h1 0#usize (by simp; omega)) fun s hs => ?_
      obtain ⟨a1, a2, -⟩ := plane_at (by simp) hs (i := j.val) (by omega)
      rw [sidx s j a1, bind_tc_ok, ← bang a1]
      have eq : (UScalar.cast .U64 mldsa.ring.Q).val = q := by rw [UScalar.cast_val_eq, Refine.Mldsa.Q_val]; rfl
      refine spec_bind (UScalar.rem_spec _ (by rw [eq]; decide)) fun i2 hi => ?_
      refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x2 g2 h2 0#usize (by simp; omega)) fun s' hs' => ?_
      obtain ⟨b1, b2, -⟩ := plane_at (by simp) hs' (i := j.val) (by omega)
      have red : s'.val[j.val]!.val < q := bang b1 ▸ reduced_q.1 hs'.reduced _ (List.getElem_mem b1)
      rw [sidx s' j b1, bind_tc_ok, ← bang b1]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, h, Nat.forall_lt_succ_right, and_assoc, decide_eq_true_iff, UScalar.eq_equiv, hi, eq, low, low,
        ← show _ = (g1.val 0 j.val % LargeEngine.size .Wide).toNat from a2, ← show _ = (g2.val 0 j.val % LargeEngine.size .Q).toNat from b2,
        Nat.mod_eq_of_lt (b := 2 ^ 64) (UScalar.hBounds _), Nat.mod_eq_of_lt (b := 2 ^ 23) (red.trans (by decide)),
        show (UScalar.cast .U64 s'.val[j.val]!).val = s'.val[j.val]!.val by scalar_tac]
    · intro it it' r n h
      simp only [keygen.Keygen.judge_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  obtain ⟨both, eb, hb⟩ := spec_imp_exists second
  refine ⟨alloc.slice.Slice.into_vec (Array.make 1#usize [Data.Bit y.seed]).to_slice, rfl, ?_⟩
  unfold Keygen.judge
  simp only [i0, i1, i2, v0, v1, v2, branch_ok, bind_tc_ok, hy, eg, et, rule.holds_eq, if_true, eb, lift,
    LargeEngine.Calls.Planes.clone_eq _ _ core.clone.CloneU64 fun _ => rfl]
  have : both = true ↔ Judged (nats K.shown.val) [some (.Bit, g0), some (.Wide, g1), some (.Q, g2)] := by rw [hb, hg]; rfl
  split <;> rename_i c
  · rw [if_pos (this.1 c)]
  · rw [if_neg (mt this.2 c)]

theorem by_slot_spec (κ : Usize) (t : Array Mldsa.Poly 6#usize) (s : Slice U32) {f : ℕ → ℕ} (h1 : 1 ≤ κ.val) (h2 : κ.val ≤ 17)
    (room : upTo 1536 κ.val ≤ 1536 ∧ 1536 ≤ κ.val * upTo 1536 κ.val) (ht : AllRed t.val 6) (ls : s.val.length = 1536) (hs : ∀ x ∈ s.val, x.val < q)
    (e : ∀ i < 1536, (((t.val[i / 256]!).val[i % 256]!).val + (s.val[i]!).val : Fq) = f i) (past : ∀ i, 1536 ≤ i → f i = 0) :
    keygen.by_slot κ t s ⦃ r => Holds .Q r ⟨κ.val, upTo 1536 κ.val, fun a i => f (κ.val * i + a)⟩ ⦄ := by
  unfold keygen.by_slot keygen.by_slot_loop
  simp only [PLACES_one, bind_tc_ok, Build.ceil_eq _ κ h1]
  have wv : (word (upTo (1536#usize).val κ.val)).val = upTo 1536 κ.val := word_val (by show upTo 1536 _ < _; omega)
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ κ _ (by omega) (by omega)) fun out ho => ?_
  rw [wv] at ho
  refine index_loop _ (fun k x => Holds .Q x ⟨κ.val, upTo 1536 κ.val, fun a i => if κ.val * i + a < k then f (κ.val * i + a) else 0⟩) _ _ _ _
    (by simp) (ho.congr_int rfl rfl (by simp)) ?_ ?_
  · intro i it it' x hi n hx
    have hi : i.val < 1536 := by simpa using hi
    have m := Nat.mod_lt i.val h1
    have d : i.val / κ.val < upTo 1536 κ.val := Nat.div_lt_of_lt_mul (by omega)
    simp only [keygen.by_slot_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [Gauss.aget t i1 (by simp; omega), bind_tc_ok, Gauss.aget _ i2 (by simp; omega), bind_tc_ok, sidx s i (by omega), bind_tc_ok]
    refine spec_bind (Refine.Mldsa.add_spec _ _ (ht.2 _ (by omega) _ (by omega)) (hs _ (List.getElem_mem _))) fun v ⟨v1, v2⟩ => ?_
    rw [e1, e2, ← bang (l := s.val), e _ hi] at v2
    step as ⟨i6, e6⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ x _ hx i6 (by simp; omega)) ?_
    rintro ⟨u, back⟩ ⟨p1, p2⟩
    have lu := (plane_at (by simp) p1 d).1
    step as ⟨i7, e7⟩
    step as ⟨u', eu⟩
    refine ⟨_, rfl, (p2 u' _ (by rw [eu, Slice.set_val_eq]; exact plane_set (y := f i.val) (by simp) p1 (e7 ▸ d) v1 (v2.trans (Int.cast_natCast _).symm))).congr_int
      rfl rfl fun a ha j hj => ?_⟩
    have ha : a < κ.val := ha
    have := Nat.div_add_mod i.val κ.val
    rw [setPlane_val]
    by_cases c : κ.val * j + a = i.val
    · have c1 : a = i6.val := by rw [e6, ← c, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      have c2 : j = i7.val := by rw [e7, ← c, Nat.mul_add_div h1, Nat.div_eq_of_lt ha]; rfl
      rw [if_pos c1, c2, Function.update_self, ← c2]
      simp [c]
    · have : (κ.val * j + a < i.val + 1) = (κ.val * j + a < i.val) := propext (by omega)
      split <;> rename_i c1
      · rw [Function.update_of_ne (fun c2 => c (by rw [c1, c2, e6, e7]; omega)), ← c1]; simp only [this]
      · simp only [this]
  · intro it it' x n hx
    simp only [keygen.by_slot_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.congr_int rfl rfl fun a _ i _ => ?_⟩
    dsimp only
    split <;> rename_i c
    · rfl
    · rw [past _ (by simpa using c)]; rfl

theorem public_key_spec (K : Keygen) (me : Usize) (slots : Slice Data) {shown y} (hp : Listed K.profile) (hm : me.val < K.profile.terms.n.val)
    (hy : K.kept = some y) (key : Shaped .Q y.key 1 2816) (hs : AreData slots.val shown)
    (s : Shape K.profile.terms.slots.val shown (partsOf K.profile 3)) : let ρ := seedOf (partNo shown 0)
    Keygen.public_key K me slots ⦃ r K' => bytes K'.rho.val = ρ ∧ if (expandA ml65 real used ρ).isSome then r = .Ok () ∧
      K' = { K with own := K'.own, rho := K'.rho } ∧ AreData K'.own.val (publicPoints K.profile me.val (kept y) ρ) else r = .Err .Test ∧ Keeps K K' ⦄ := by
  have := umax
  have sz := hp.sizes
  have long := long_le hp
  obtain ⟨g, rfl, e0⟩ := shape_three.1 s
  simp only [sizes, Prod.mk.injEq] at e0
  obtain ⟨_, x, i0, v0, h0⟩ := view_at onBit 0#usize hs rfl
  have lk : y.key.data.val.length = 2816 := key.length_of_ne (by simp)
  have red : ∀ z ∈ y.key.data.val, z.val < q := key.below (by simp)
  intro ρ
  unfold Keygen.public_key
  simp only [i0, v0, branch_ok, bind_tc_ok, hy, lift,
    PLACES_zero, Array.to_slice_mut, uncurry_apply_pair]
  refine spec_bind (seed_of_spec x h0 (by omega) e0.2) fun a ha => spec_bind (Refine.Mldsa.try_expand_a_exact .MlDsa65 a) ?_
  rintro ⟨A, whole⟩ ⟨hA, -, rfl⟩
  rw [ha] at hA
  have hA : Refine.Mldsa.IsMatrix (k := 6) (l := 5) A (matrixOf ml65 real used ρ) := hA
  have lp : (publicOf ρ ((kept y).key.val 0 ·)).length = 1536 := List.length_ofFn
  simp only [uncurry_apply_pair, ha]
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 ⟨ha, (if_neg c).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  refine spec_bind (Frazil.Proof.Keys.flattened_mut _ (by simp; omega)) ?_
  rintro ⟨s2, back⟩ ⟨l2, eb⟩
  refine spec_bind (alloc.vec.Vec.index_RangeTo_spec y.key.data ⟨1280#usize⟩ (by simp [lk])) fun s3 ⟨e3, l3⟩ => ?_
  have l3 : s3.val.length = 1280 := l3
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s2 s3 (by simpa [l3] using l2)) fun s4 e4 => ?_
  subst s4
  obtain ⟨b1, b2⟩ := eb s3 (by simpa using l3)
  generalize hv : Array.to_slice (Array.from_slice _ (back s3)) = v
  have ev : v.val = (back s3).val := by rw [← hv, to_slice_val, Array.from_slice_val _ _ (by simpa using b1)]
  have lv : v.val.length = 5 := by simpa [ev] using b1
  have at1 (i : ℕ) (hi : i < 1280) : (v.val[i / 256]!).val[i % 256]! = y.key.data.val[i]! := by
    rw [← (flat_get v.val).2 i (by omega), ev, b2, e3, List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by simpa using hi),
      List.drop_zero, ← List.getElem!_eq_getElem?_getD]
  have val (i : ℕ) (hi : i < 2816) : ((y.key.data.val[i]!).val : Fq) = ((kept y).key.val 0 i : ℤ) := by
    rw [show (kept y).key.val 0 i = _ from key.word (by simp) 0 hi]; simp
  have rv : AllRed v.val 5 := ⟨lv.ge, fun i hi k hk => by
    have := at1 (256 * i + k) (by omega)
    rw [show (256 * i + k) / 256 = i by omega, show (256 * i + k) % 256 = k by omega, bang (l := y.key.data.val) (by omega)] at this
    exact this ▸ red _ (List.getElem_mem _)⟩
  refine spec_bind (Refine.Mldsa.times_spec A _ v _ hA rv (by simp)) fun t ⟨rt, et, same⟩ => ?_
  have lt : t.val.length = 6 := by simpa using same.1
  refine spec_bind (alloc.vec.Vec.index_RangeFrom_spec y.key.data ⟨1280#usize⟩ (by simp [lk])) fun s9 ⟨e9, _⟩ => ?_
  generalize ht : Array.from_slice _ t = t1
  have et1 : t1.val = t.val := by rw [← ht, Array.from_slice_val _ _ (by simpa using lt)]
  refine spec_bind (by_slot_spec _ t1 s9 (f := ((publicOf ρ ((kept y).key.val 0 ·)).getD · 0)) (by omega) (by omega) ⟨by omega, long.2⟩ (et1 ▸ rt)
    (by simp [e9, lk]) (fun z hz => red z (List.mem_of_mem_drop (e9 ▸ hz))) (fun i hi => ?_)
    fun i hi => List.getD_eq_default _ _ (lp ▸ hi)) fun each he => ?_
  · have ex : Fips204.flat (Refine.Mldsa.vq v.val 5) = fun k : Fin (5 * 256) => (((kept y).key.val 0 k : ℤ) : Fq) := funext fun n => by
      have := n.isLt
      simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
      rw [at1 n (by omega), val n (by omega)]
    have e := congrFun (congrArg Fips204.flat et) ⟨i, hi⟩
    rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
    rw [List.getD_eq_getElem _ _ (lp ▸ hi)]
    simp only [publicOf, List.getElem_ofFn, ZMod.natCast_zmod_val]
    refine congrArg₂ (· + ·) (Eq.trans ?_ (e.trans ?_)) ?_
    · simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, et1]
    · simp only [Common.Mat.app]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · rw [← val _ (by omega), e9, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]; rfl
  refine spec_bind (enter_spec _ (by simp) _ hp.valid (by omega) me hm) fun m ⟨hm, _⟩ =>
    spec_bind (Matrix.times_spec _ m _ hm each _ he (by simp [enter, LargeEngine.lanes])) fun z hz => ?_
  have wipe {N} (a : Array Mldsa.Poly N) := Refine.Mldsa.array_zeroize_returns (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) (Refine.Mldsa.array_zeroize_returns _ Refine.Mldsa.u32_returns) a
  obtain ⟨_, w1⟩ := wipe (Array.from_slice (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)) (back s3))
  obtain ⟨_, w2⟩ := wipe t1
  rw [w1, bind_tc_ok, w2, bind_tc_ok]
  exact (spec_ok _).2 ⟨ha, (if_pos c).mpr ⟨rfl, by rw [← hy], .cons hz .nil⟩⟩

end Refine.FrazilLarge.Generation.Small
