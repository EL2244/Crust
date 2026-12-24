import Refine.FrazilLarge.Proof.Keygen.Second
import Refine.FrazilLarge.Proof.Keygen.Programs
/-! # The batches -/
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
open Refine.Frazil.Tables.Proof (run_bind run_pure bind_inv)

/-- Each value of the script meets P. -/
def Yields {α : Type} (x : Script.Calls α) (P : α → Prop) : Prop := ∀ c r, x c = ok r → P r.1
theorem Yields.bind {α β : Type} {x : Script.Calls α} {f : α → Script.Calls β} {Q P} (h : Yields x Q) (k : ∀ a, Q a → Yields (f a) P) :
    Yields (x >>= f) P := fun c r e => by
  rw [run_bind] at e
  obtain ⟨y, e1, e2⟩ := bind_inv e
  exact k _ (h _ _ e1) _ _ e2
theorem Yields.next {α β : Type} {x : Script.Calls α} {f : α → Script.Calls β} {P} (k : ∀ a, Yields (f a) P) : Yields (x >>= f) P :=
  Yields.bind (Q := fun _ => True) (fun _ _ _ => trivial) fun a _ => k a
theorem Yields.mapM {ι β : Type} (l : List ι) (f : ι → Script.Calls β) : Yields (l.mapM f) fun m => m.length = l.length := Script.mapM_length l f

variable [W : Fact Words64]
theorem first_sizes {p : Profile} (hp : Listed p) {w P} (e : keygen.first p = ok (.Ok (w, P))) : w.bits.val.length = 64 ∧ w.masks.val.length = 7 := by
  have all : Yields (first p) fun w => w.bits.val.length = 64 ∧ w.masks.val.length = 7 := by
    unfold first
    iterate 6 refine .next fun _ => ?_
    dsimp only
    split
    on_goal 1 => refine .next fun _ => ?_
    all_goals
      iterate 11 refine .next fun _ => ?_
      refine .bind (.mapM _ _) fun drawn hd => .next fun _ => .bind (.mapM _ _) fun masks hm => .next fun _ c r e => ?_
      obtain rfl : (_, c) = r := by simpa [run_pure] using e
      exact ⟨by rw [Build.vec_val (by simp [hd])]; simpa using hd, by rw [Build.vec_val (by simp [hm])]; exact hm⟩
  rw [first_eq p hp.seated] at e
  obtain ⟨c, -, e⟩ := bind_inv e
  obtain ⟨y, e1, e⟩ := bind_inv e
  obtain ⟨z, -, e⟩ := bind_inv e
  rcases z with z | z <;> simp at e
  exact e.1 ▸ all _ _ e1

omit W in
/-- next, after the first half of the fresh bytes is copied. -/
theorem half_steps (fresh : Digest) : ∃ s, (core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) fresh
    ⟨32#usize⟩ = ok s ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat 32#usize 0#u8).to_slice s = ok s) ∧
    (Array.repeat 32#usize 0#u8).from_slice s = half fresh := let ⟨s, a, b, c⟩ := half_eq fresh _; ⟨s, ⟨a, b⟩, c⟩

theorem joins_of {K K₁ : Keygen} {k b fresh z} {stage : Run → Stage} {next} (on : On K k) (s : Keeps K K₁)
    (e : Keygen.next { K with stage := .Ended } k K.stage b fresh = z >>= fun r => match r with
      | .Ok x => ok (.Ok x.2, { K₁ with stage := stage x.1 })
      | .Err e => ok (.Err e, K₁)) (h : ∀ r, FitHolder { K₁ with stage := stage r } ∧ next r { K₁ with stage := stage r }) :
    Joins (Keygen.step K k b fresh) K z next := by
  rintro (x | e') rfl
  · exact sends_of on (by rw [e, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h _⟩)
  · exact fails_of on (by rw [e, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, s⟩)

theorem salted (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hK : FitHolder K) (on : On K k) (s : Salt) (st : K.stage = .Salted s) :
    let (p, call) := (K.profile, Keygen.step K k b fresh)
    After call K (test (saltFor k (standIn p) (bytes fresh.val) ≠ bytes s.bytes.val) .Used) fun _ =>
    After call K (requestOf p (bytes b.val)) fun q => ∀ x, keygen.first p = .ok x → match x with
    | .Err e => Fails call K e
    | .Ok (w, P) => After call K (test (q.body.val = []) .Order) fun _ => ∃ C : alloc.vec.Vec Data,
      AreData C.val (masks p (bytes fresh.val) (keptOf k) (bytes b.val)) ∧
      Joins call K (Run.start k P q s (.new _, C) (half fresh)) fun r K' => K' = { K with stage := .First r w } := by
  obtain ⟨u, e1, e2⟩ := half_steps fresh
  obtain ⟨r, er, hr⟩ := spec_imp_exists (request_spec _ hK.row.1 b)
  obtain ⟨C, eC, hC⟩ := spec_imp_exists (chosen_spec _ hK.row.1 fresh K.keys.val.deref b)
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (stand_in_spec K.profile)
  obtain ⟨y, ey, -, -, hy⟩ := spec_imp_exists (Salt.draw_spec k a fresh on.1)
  have start : Keygen.next { K with stage := .Ended } k K.stage b fresh = Keygen.next { K with stage := .Ended } k (.Salted s) b fresh := by rw [st]
  conv at start => rhs; simp only [Keygen.next, ea, ey, Salt.impl.bytes, array_eq, decide_eq_true_eq, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair, e1, e2, er, eC, Build.empty_eq]
  dsimp only
  rw [← ha, ← hy]
  by_cases again : y.bytes = s.bytes
  · rw [test_neg (by simp [again])]
    exact fails_of on (by rw [start, if_pos again]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  rw [test_pos fun e => again (Std.Array.ext _ _ (bytes_injective e))]
  rw [if_neg again] at start
  dsimp only [After]
  generalize requestOf _ _ = z at hr
  rcases r with q | e <;> rcases z with e' | q' <;> try exact hr.elim
  swap
  · obtain rfl : e = e' := hr
    exact fails_of on (by simp only [start, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  obtain rfl : q = q' := hr
  rintro (⟨w, P⟩ | e) ex
  swap
  · exact fails_of on (by simp only [start, ex, branch_ok, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  simp only [ex, branch_ok, bind_tc_ok, uncurry_apply_pair, decide_eq_true_iff] at start
  dsimp only
  by_cases c : q.body.val = []
  · rw [test_pos c]
    refine ⟨C, by rwa [deref_val, ← on.2.1] at hC, joins_of (K₁ := { K with stage := .Ended }) (stage := (.First · w)) on ⟨rfl, rfl, rfl⟩ ?_
      fun r => ⟨⟨hK.row, first_sizes hK.row.1 ex⟩, rfl⟩⟩
    rw [start, if_pos c]
    refine bind_congr ?_
    rintro (⟨_, _⟩ | _) <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]
  · rw [test_neg c]
    exact fails_of on (by rw [start, if_neg c]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)

theorem goes_of {K : Keygen} {k b fresh z} {stage : Run → Stage} {pass} {rest : Run → Step} (on : On K k)
    (e : Keygen.next { K with stage := .Ended } k K.stage b fresh = z >>= fun r => match r.1 with
      | .Ok none => rest r.2
      | .Ok (some out) => ok (.Ok out, { K with stage := stage r.2 })
      | .Err e => ok (.Err e, { K with stage := .Ended })) (h : ∀ r, FitHolder { K with stage := stage r })
    (last : ∀ r g, z = .ok (.Ok none, r) → Keygen.next { K with stage := .Ended } k K.stage b fresh = rest r → Run.digest r = .ok (.Ok g) → pass r g) :
    Goes (Keygen.step K k b fresh) K z stage pass := by
  rintro ((_ | out) | e') r rfl
  · exact fun g => last r g rfl (by rw [e, bind_tc_ok])
  · exact sends_of on (by rw [e, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h _, rfl⟩)
  · exact fails_of on (by rw [e, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)

omit W in
theorem listSent_length {p : Profile} (hp : Listed p) {k : Keys} (hk : k.terms = p.terms) {i : ℕ} {ν own} (s : Shape 1 own (partsOf p i)) :
    (listSent k ν own).length < 2 ^ 60 := by
  have l := s.light hp (by omega)
  have := Pairs.sum_le (l := own) (f := fun x => x.bytes.length) fun x hx => Pairs.light_bytes l hx
  have := l.1
  have := hp.sizes
  have := Pairs.others_length k.terms.n.val k.me.val
  rw [listSent, List.length_append, Pairs.flat_length (n := 32) (f := fun v => listMac k ν k.me.val v _) fun _ _ => Pairs.short_length .., List.length_flatMap]
  rw [hk] at *
  split at this <;> omega
omit W in
theorem concat_spec (a b : alloc.vec.Vec U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    alloc.slice.Slice.concat (frazil_large.Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8
      (frazil_large.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice U8 Global)) (Array.make 2#usize [a, b]).to_slice ⦃ v => v.val = a.val ++ b.val ⦄ := by
  have cl (s : Slice U8) : Slice.clone core.clone.CloneU8.clone s = ok s := by
    obtain ⟨s', e, g⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
    rw [e, g]
  simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat]
  rw [show (Array.make 2#usize [a, b]).to_slice.val = [a, b] by simp]
  simp only [alloc.slice.joined, alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow, bind_tc_ok, cl, List.append_nil]
  rw [dif_pos (by rwa [List.length_append])]
  exact (spec_ok _).2 (by simp; rfl)

omit W in
theorem half_unfilled {fresh : Digest} (h : Unfilled (bytes fresh.val)) : Unfilled (bytes (half fresh).val) := fun x hx => by
  rw [half, bytes_arr, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have : i.val < (bytes fresh.val).length := by have := i.2; simp at this ⊢; omega
  simp only [fixed, fix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
  exact h _ (List.getElem_mem _)
/-- A step that is not refused has taken bytes that are not all zero. -/
theorem step_filled {r r' : Run} {k b o} {f : Array U8 32#usize} (e : Run.step r k b f = ok (.Ok o, r')) : ¬ Unfilled (bytes f.val) := fun c => by
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Pairs.blank_array f)
  obtain rfl := hz.2 c
  unfold Run.step at e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · split at e <;> simp [alloc.vec.Vec.clear] at e
  obtain ⟨⟨s, good⟩, e1, e⟩ := bind_inv e
  obtain rfl : good = false := by
    split at e1
    · simp_all
    obtain ⟨_, -, e1⟩ := bind_inv e1
    obtain ⟨_, -, e1⟩ := bind_inv e1
    obtain ⟨_, -, e1⟩ := bind_inv e1
    obtain ⟨_, -, e1⟩ := bind_inv e1
    obtain ⟨y, e2, e1⟩ := bind_inv e1
    split at e2 <;> simp_all [lift]
  simp [alloc.vec.Vec.clear] at e

theorem first_step (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hK : FitHolder K) (on : On K k) (r w) (st : K.stage = .First r w) :
    let (p, call) := (K.profile, Keygen.step K k b fresh)
    Goes call K (Run.step r k b (half fresh)) (.First · w) fun r g => ∀ y own, Passed₁ p r w y own →
    let ν := named (bytes g.val) 0 []; let salt := saltFor k (standIn p) (bytes fresh.val)
    Sends call (listSent k ν own ++ salt) fun K' => K' = { K with stage := K'.stage, kept := K'.kept, view := K'.view, own := K'.own } ∧
      (∃ s, K'.stage = .Opened s ∧ bytes s.kid.val = standIn p ∧ s.setup = k.«name» ∧ bytes s.bytes.val = salt) ∧
      (∃ x ∈ K'.kept, IsKept x y) ∧ bytes K'.view.val = ν ∧ AreData K'.own.val own := by
  have big := umax
  obtain ⟨u, e1, e2⟩ := half_steps fresh
  have stage := hK.stage
  rw [st] at stage
  refine goes_of (rest := fun r => do
    let (x, K₁) ← Keygen.keep { K with stage := .Ended } r w
    match x with
    | .Ok _ => do
      let a ← keygen.stand_in K.profile
      let salt ← Salt.draw k a fresh
      let v ← large_engine.list.send k K₁.view K₁.own.deref 0#u64
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 salt.bytes.to_slice
      let out ← alloc.slice.Slice.concat (frazil_large.Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8
        (frazil_large.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice U8 Global)) (Array.make 2#usize [v, v1]).to_slice
      ok (.Ok out, { K₁ with stage := .Opened salt })
    | .Err e => ok (.Err e, K₁)) on ?_ (fun _ => ⟨hK.row, stage⟩) fun r' g ez e eg y own h => sends_of on ?_
  · rw [st]
    simp only [Keygen.next, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, Salt.impl.bytes,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair, e1, e2]
    refine bind_congr ?_
    rintro ⟨(_ | _) | _, _⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]
    refine bind_congr ?_
    rintro ⟨_ | _, _⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]
  rw [e]
  refine spec_bind (keep_spec { K with stage := .Ended } r' w hK.row.1 h eg) ?_
  rintro ⟨_, K₁⟩ ⟨rfl, h1, ⟨x, hx, h2⟩, h3, h4, h5, h6⟩
  refine spec_bind (stand_in_spec _) fun a ha => spec_bind (Salt.draw_spec k a fresh on.1) fun salt ⟨s1, s2, s3⟩ =>
    spec_bind (list.send_spec k _ _ own (by simpa using h4) _ on.1 (h6.light hK.row.1 (by omega))) fun v hv => spec_bind (to_vec_spec _) fun v1 hv1 => ?_
  have len := listSent_length hK.row.1 on.2.2 (ν := bytes K₁.view.val) h6
  rw [← hv, bytes_length] at len
  refine spec_bind (concat_spec v v1 (by simp [hv1]; omega)) fun out ho => (spec_ok _).2 ⟨⟨out, rfl, ?_⟩, ⟨?_, ?_⟩, by rw [h1],
    ⟨salt, rfl, s1 ▸ ha, s2.2 fun c => step_filled ez (half_unfilled c), ha ▸ s3⟩, ⟨x, hx, h2⟩, h3, h4⟩
  · rw [ho, bytes_append, hv, hv1, to_slice_val, s3, ha, h3]
  · rw [h1]; exact hK.row
  · exact ⟨⟨x, hx, h1 ▸ kept_fit h2 h5⟩, owns_iff.2 ⟨own, h4, h1 ▸ h6⟩⟩

theorem second_step (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hK : FitHolder K) (on : On K k) (r w) (st : K.stage = .Second r w) :
    let (p, call) := (K.profile, Keygen.step K k b fresh)
    Goes call K (Run.step r k b (half fresh)) (.Second · w) fun r g => ∀ y ∈ K.kept, ∀ key turns under c,
    Shows .Q r w.val 0 1 (valuesOf p * wiresOf p) key → Shows .Q r w.val 1 1 1280 turns → Shows .Bit r w.val 2 8 2 under →
    let ν := named (bytes g.val) 2 []; let y' := { kept y with key := key.part 0 2816, turns }
    manyBelowQ (oracle "frazil-large/weights" ν) (12 * 2816) 0 = some c →
    Sends call (listSent k ν (testsOf y' under c.1)) fun K' => K' = { K with stage := .Listed 2#usize, kept := K'.kept, view := K'.view, own := K'.own } ∧
      (∃ x ∈ K'.kept, IsKept x y') ∧ bytes K'.view.val = ν ∧ AreData K'.own.val (testsOf y' under c.1) := by
  obtain ⟨u, e1, e2⟩ := half_steps fresh
  have stage := hK.stage
  rw [st] at stage
  refine goes_of (rest := fun r => do
    let (x, K₁) ← Keygen.tests { K with stage := .Ended } r w
    match x with
    | .Ok _ => do
      let v ← large_engine.list.send k K₁.view K₁.own.deref 0#u64
      ok (.Ok v, { K₁ with stage := .Listed 2#usize })
    | .Err e => ok (.Err e, K₁)) on ?_ (fun _ => ⟨hK.row, stage⟩) fun r g _ e eg y hy key turns under c h0 h1 h2 hc => sends_of on ?_
  · rw [st]
    simp only [Keygen.next, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair, e1, e2]
    refine bind_congr ?_
    rintro ⟨(_ | _) | _, _⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]
    refine bind_congr ?_
    rintro ⟨_ | _, _⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]
  obtain ⟨x, hx, fit, sz⟩ := stage
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  rw [e]
  refine spec_bind (tests_spec { K with stage := .Ended } r w hK.row.1 hy fit sz h0 h1 h2 eg hc) ?_
  rintro ⟨_, K₁⟩ ⟨rfl, g1, ⟨x, hx, g2⟩, g3, g4, g5, g6⟩
  refine spec_bind (list.send_spec k _ _ _ (by simpa using g4) _ on.1 (g6.light hK.row.1 (by omega))) fun v hv =>
    (spec_ok _).2 ⟨⟨v, rfl, g3 ▸ hv⟩, ⟨?_, ?_⟩, by rw [g1], ⟨x, hx, g2⟩, g3, g4⟩
  · rw [g1]; exact hK.row
  · exact ⟨by simp, by simp, ⟨x, hx, g1 ▸ kept_fit g2 g5⟩, owns_iff.2 ⟨_, g4, g1 ▸ g6⟩⟩

theorem opened_step (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hK : FitHolder K) (on : On K k) (s : Salt) (st : K.stage = .Opened s) :
    let (p, call, j) := (K.profile, Keygen.step K k b fresh, k.me.val); let len := handedBytes (partsOf p 1) + 32
    After call K (listTaken k (bytes K.view.val) (partsOf p 1) (ownOf K) ((bytes b.val).take len)) fun shown =>
    After call K (requestOf p ((bytes b.val).drop len)) fun q => ∀ x, keygen.second p = .ok x → match x with
    | .Err e => Fails call K e
    | .Ok (w, P) => let D := [valueOf .Wide (partNo shown 1) 0 0, valueOf .Wide (partNo shown 1) 1 0]
      After call K (test (bytes q.body.val = named (bytes K.view.val) 1 shown) .Order *> test (2 ^ 64 - 1 ∉ D) .Test) fun _ =>
      ∀ y ∈ K.kept, ∃ G : alloc.vec.Vec Data, AreData G.val (givenOf p j (kept y) shown) ∧
      Joins call K (Run.start k P q s (G, .new _) (half fresh)) fun r K' => K' = { K with stage := .Second r w, shown := K'.shown } ∧
        nats K'.shown.val = D := by
  obtain ⟨u, e1, e2⟩ := half_steps fresh
  obtain ⟨⟨hp, caps⟩, stage⟩ := hK
  rw [st] at stage
  obtain ⟨⟨y, hy, fit, sz⟩, owns⟩ := stage
  have ps := hp.sizes
  obtain ⟨own, light⟩ := own_facts hp owns
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (parts_spec _ hp 1#usize)
  have hv : v.val = partsOf K.profile 1 := hv
  have good : PartsOk v.deref.val := by simpa [hv] using partsOk hp 1
  obtain ⟨⟨_, n⟩, en, -, hn⟩ := spec_imp_exists (list.bytes_spec _ v.deref hp.valid good)
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_Usize.spec n b.len)
  have ha : a.val = min (handedBytes (partsOf K.profile 1) + 32) b.val.length := by simpa [ha, hv] using congrArg (min · b.val.length) hn
  obtain ⟨head, eh, hh, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨a⟩ b (by simp [ha]))
  obtain ⟨tail, et, ht, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ b (by simp [ha]))
  obtain ⟨r, er, hr⟩ := spec_imp_exists (list.take_spec k K.view v.deref K.own.deref _ (by simpa using own) head 0#u64 on.1 light good)
  obtain ⟨r1, er1, hr1⟩ := spec_imp_exists (request_spec _ hp tail)
  rw [deref_val, hv, show bytes head.val = (bytes b.val).take (handedBytes (partsOf K.profile 1) + 32) by
    rw [hh, List.slice, List.drop_zero, bytes_take, ← bytes_length] at *; simp [ha, List.take_eq_take_iff]] at hr
  rw [show bytes tail.val = (bytes b.val).drop (handedBytes (partsOf K.profile 1) + 32) by
    rw [ht, bytes_drop, show a.val = min _ (bytes b.val).length by simpa using ha, List.drop_eq_drop_min (l := bytes b.val)
      (i := handedBytes (partsOf K.profile 1) + 32)]] at hr1
  have start : Keygen.next { K with stage := .Ended } k K.stage b fresh = Keygen.next { K with stage := .Ended } k (.Opened s) b fresh := by rw [st]
  conv at start => rhs; simp only [Keygen.next, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair, e1, e2, ev, en, ea,
    Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeFromUsizeSliceInst, eh, et, er, er1, Pairs.full_slice, Keys.impl.me]
  dsimp only
  generalize ex : listTaken _ _ _ _ _ = z at hr
  rcases r with slots | e <;> rcases z with e' | shown <;> try exact hr.elim
  swap
  · obtain rfl : e = e' := hr
    exact fails_of on (by simp only [start, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  have shape := on.2.2 ▸ taken_shape ex
  have hs : AreData slots.deref.val shown := deref_val slots ▸ hr
  generalize requestOf _ _ = z at hr1
  rcases r1 with q | e <;> rcases z with e' | q' <;> try exact hr1.elim
  swap
  · obtain rfl : e = e' := hr1
    exact fails_of on (by simp only [start, branch_ok, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  obtain rfl : q = q' := hr1
  rintro (⟨w, P⟩ | e) ex
  swap
  · exact fails_of on (by simp only [start, ex, branch_ok, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨ν, eν, hν⟩ := spec_imp_exists (after_spec K.view 1#usize slots.deref hs (shape.light hp (by omega)))
  obtain ⟨⟨g, K₁⟩, eg, g1, g2, g3⟩ := spec_imp_exists (given_spec { K with stage := .Ended } k.me slots.deref hp caps (on.2.2 ▸ on.1.me) hy fit sz hs shape)
  have body : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) q.body () = ok q.body.slice := rfl
  have ne : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) q.body.slice ν.to_slice =
      ok (decide (bytes q.body.val ≠ named (bytes K.view.val) 1 shown)) := by
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, slice_eq, bind_tc_ok, ← show _ = named _ 1 shown from hν, ne_eq, bytes_inj]
    simp; rfl
  simp only [ex, branch_ok, bind_tc_ok, uncurry_apply_pair, body, eν, ne, eg, decide_eq_true_iff] at start
  have keeps : Keeps K K₁ := by rw [g1]; exact ⟨rfl, rfl, rfl⟩
  dsimp only
  by_cases c : bytes q.body.val = named (bytes K.view.val) 1 shown
  swap
  · rw [test_neg c]
    exact fails_of on (by rw [start, if_pos c]; exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩)
  rw [if_neg (not_not.2 c)] at start
  rw [test_pos c]
  split at g3 <;> rename_i d
  swap
  · rw [test_neg d]
    exact fails_of on (by simp only [start, g3, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, keeps⟩)
  obtain ⟨G, rfl, hG⟩ := g3
  rw [test_pos d]
  intro y' hy'
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  refine ⟨G, hG, joins_of (K₁ := K₁) (stage := (.Second · w)) on keeps ?_ fun r => ⟨⟨by rw [g1]; exact ⟨hp, caps⟩, y, by rw [g1]; exact hy,
    by rw [g1]; exact ⟨fit, sz⟩⟩, by rw [g1], g2⟩⟩
  simp only [start, branch_ok, bind_tc_ok]
  refine bind_congr ?_
  rintro (⟨_, _⟩ | _) <;> simp only [branch_ok, branch_err, bind_tc_ok, residual_err, uncurry_apply_pair]

omit W in
theorem batches : Batches := by
  intro W K k b fresh hK on _
  have := Fact.mk W
  dsimp only
  split <;> rename_i st
  · exact salted K k b fresh hK on _ st
  · exact first_step K k b fresh hK on _ _ st
  · exact opened_step K k b fresh hK on _ st
  · exact second_step K k b fresh hK on _ _ st
  · trivial

end Refine.FrazilLarge.Generation.Small
