import Refine.FrazilLarge.Statement.Keygen
import Refine.FrazilLarge.Proof.KeyCalls
import Refine.FrazilLarge.Proof.Batch.Made
import Refine.LargeEngine.Proof.List
import Refine.LargeEngine.Proof.Calls
import Refine.Frazil.Proof.View.Times
/-! # Names, parts and public values of key generation -/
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
open Refine.Frazil.Proof.View (flat_get)

/-! ## Sizes and shapes -/
theorem wires_le {p : Profile} (h : Listed p) : 1 ≤ wiresOf p ∧ wiresOf p ≤ 352 ∧ 2816 ≤ valuesOf p * wiresOf p := by
  have := h.rows
  simp only [Row] at this
  obtain e | e | e | e | e : p.terms.slots.val = 2 ∨ p.terms.slots.val = 3 ∨ p.terms.slots.val = 5 ∨ p.terms.slots.val = 9 ∨
    p.terms.slots.val = 17 := by omega
  all_goals simp only [wiresOf, valuesOf, e, upTo]; split <;> omega
theorem long_le {p : Profile} (h : Listed p) : upTo 1536 p.terms.slots.val ≤ 768 ∧ 1536 ≤ p.terms.slots.val * upTo 1536 p.terms.slots.val := by
  have := h.rows
  simp only [Row] at this
  obtain e | e | e | e | e : p.terms.slots.val = 2 ∨ p.terms.slots.val = 3 ∨ p.terms.slots.val = 5 ∨ p.terms.slots.val = 9 ∨
    p.terms.slots.val = 17 := by omega
  all_goals simp only [e, upTo]; omega
theorem parts_ok {p : Profile} (h : Listed p) (i : ℕ) : (partsOf p i).length ≤ 3 ∧ ∀ x ∈ partsOf p i, x.count.val ≤ 768 ∧ x.degree.val < 100 := by
  have := wires_le h
  have := long_le h
  have := h.sizes
  have d : deg p.terms < 50 := by unfold deg; omega
  have e1 := word_val (n := wiresOf p) (by omega)
  have e2 := word_val (n := deg p.terms) (by omega)
  have e3 := word_val (n := upTo 1536 p.terms.slots.val) (by omega)
  have e4 := word_val (n := deg p.terms + p.terms.slots.val - 1) (by omega)
  unfold partsOf
  dsimp only
  split_ifs <;> simp [e1, e2, e3, e4] <;> omega
theorem partsOk {p : Profile} (h : Listed p) (i : ℕ) : PartsOk (partsOf p i) :=
  ⟨by have := (parts_ok h i).1; omega, fun x hx => by have := (parts_ok h i).2 x hx; omega⟩
/-- The vectors have the rings and counts of the parts, with m points to a wire. -/
def Shape (m : ℕ) (v : List Vector) (l : List large_engine.list.Part) : Prop :=
  List.Forall₂ (fun x (y : large_engine.list.Part) => ∃ g, x = some (y.ring, g) ∧ sizes g = (m * coords y.ring, y.count.val)) v l
theorem openParts_shape {t : Terms} : ∀ {l b x}, openParts t l b = .ok x → Shape t.slots.val x.1 l
  | [], _, _, e => by cases e; exact .nil
  | p :: l, b, x, e => by
    simp only [openParts, Bind.bind, Except.bind] at e
    split at e
    · cases e
    rename_i y ey
    split at e
    · cases e
    rename_i z ez
    cases e
    refine .cons ?_ (openParts_shape ez)
    simp only [openPart] at ey
    split at ey
    · cases ey
    generalize eg : gridOf _ _ _ _ _ = o at ey
    rcases o with _ | g
    · cases ey
    cases ey
    refine ⟨_, rfl, Prod.ext rfl ?_⟩
    simp only [gridOf] at eg
    split at eg
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 eg
      rfl
    · cases eg
theorem taken_shape {k ν l own b y} (e : listTaken k ν l own b = .ok y) : Shape k.terms.slots.val y l := by
  unfold listTaken at e
  split at e
  · cases e
  generalize ex : openParts _ _ _ = x at e
  rcases x with _ | x
  · cases e
  simp only [Except.bind] at e
  split at e
  · cases e; exact openParts_shape ex
  · cases e
theorem relayed_shape {t l m y} (e : listRelayed t l m = .ok y) : Shape t.slots.val y.2 l := by
  unfold listRelayed at e
  split at e
  · generalize ex : openParts _ _ _ = x at e
    rcases x with _ | x <;> cases e
    exact openParts_shape ex
  · cases e
theorem Shape.light {p : Profile} (h : Listed p) {i m : ℕ} {v} (hm : m ≤ 17) (s : Shape m v (partsOf p i)) : Light v := by
  refine ⟨by have := (parts_ok h i).1; have := s.length_eq; omega, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨g, e, f⟩ := (List.forall₂_iff_get.1 s).2 j hj (s.length_eq ▸ hj)
  have c := ((parts_ok h i).2 _ (List.get_mem _ ⟨j, s.length_eq ▸ hj⟩)).1
  obtain ⟨f1, f2⟩ := Prod.mk.inj f
  have := Nat.mul_le_mul (Nat.mul_le_mul hm (Pairs.bits_le ((partsOf p i).get ⟨j, s.length_eq ▸ hj⟩).ring).2.2.2) c
  rw [show v[j] = _ from e, show Vector.grid (some (_, g)) = g from rfl, f1, f2]
  omega
theorem low_lane {Self ty} {ρ : Ring} {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) (e : ρ ≠ .Bit) {c i : ℕ} (hc : c < g.planes)
    (hi : i < g.count) : (((x.data.val.drop (c * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val))[i]!).val = (g.val c i % size ρ).toNat := by
  rw [← nats_getD!, ← lane_of_ne e, h.count]; exact (h.plane c hc).lane hi
theorem cell_set {T : Type} [Inhabited T] {M N : Usize} (t : Array (Array T M) N) (a b : Usize) (ha : a.val < t.val.length) (hb : b.val < M.val)
    (v : T) (a' b' : ℕ) : ((t.set a ((t.val[a.val]).set b v)).val[a']!).val[b']! = if a' = a.val ∧ b' = b.val then v else (t.val[a']!).val[b']! := by
  simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases c : a.val = a'
  · subst c
    simp only [ha, if_true, Option.getD_some, Array.set_val_eq, List.getElem?_set, true_and, List.getElem?_eq_getElem ha]
    by_cases d : b.val = b'
    · subst d; simp [hb]
    · simp [d, Ne.symm d]
  · simp [c, Ne.symm c]
theorem bits_number (w n : ℕ) : Nat.ofDigits 2 ((List.range n).map fun i => (w.testBit i).toNat % 2 ^ 1) = w % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ, List.map_singleton, Nat.toNat_testBit]; simp

variable [W : Fact Words64]
/-! ## Calls -/
theorem wires_spec (p : Profile) (h : Listed p) : keygen.wires p ⦃ r => r.val = wiresOf p ⦄ := by
  have := umax
  have := wires_le h
  have := h.seated.values
  unfold keygen.wires
  simp only [lift, bind_tc_ok]
  have := p.absent.toNat_le
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i ei => ?_
  have ei : i.val = 3 * p.absent.toNat := by simpa using ei
  refine spec_bind (Usize.add_spec (by simp; omega)) fun s es => spec_bind (Profile.values_spec p h.seated) fun v hv => ?_
  have es : s.val = 1 + i.val := by simpa using es
  have le : upTo 2816 (valuesOf p) ≤ 2816 := by unfold upTo; exact Nat.div_le_of_le_mul (by omega)
  rw [Build.ceil_eq _ v (by omega), bind_tc_ok, Build.ceil_eq _ s (by omega), bind_tc_ok, BOTH_val, hv, word_val (by omega)]
  have e : (word (upTo (upTo 2816 (valuesOf p)) s.val)).val * s.val = wiresOf p := by
    unfold wiresOf
    cases c : p.absent <;> simp [c] at ei <;> rw [es, ei, word_val (by unfold upTo at *; omega)] <;> simp [upTo, mul_comm]
  exact spec_mono (Usize.mul_spec (by omega)) fun r hr => hr.trans e
theorem parts_spec (p : Profile) (h : Listed p) (i : Usize) : keygen.parts p i ⦃ r => r.val = partsOf p i.val ⦄ := by
  have := umax
  have := h.sizes
  unfold keygen.parts
  refine spec_bind (Terms.degree_spec _ h.valid) fun d hd => ?_
  obtain rfl := Build.word_eq hd
  split <;> rename_i c
  · refine spec_bind (wires_spec p h) fun w hw => ?_
    rw [c, Build.word_eq hw, lift, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [c, lift, bind_tc_ok]; unfold keygen.TESTS; exact (spec_ok _).2 rfl
  · rw [c, lift, bind_tc_ok]; unfold profile.WHOLE; exact (spec_ok _).2 rfl
  · rename_i c1 c2
    rw [PLACES_one, bind_tc_ok, Build.ceil_eq _ _ (by omega), bind_tc_ok]
    have : deg p.terms = p.terms.f.val + p.terms.slots.val - 1 := rfl
    refine spec_bind (Usize.add_spec (by omega)) fun a ea => spec_bind (Usize.sub_spec (by simp; omega)) fun b ⟨eb, _⟩ => ?_
    rw [lift, bind_tc_ok, partsOf, Build.word_eq (x := b) (n := deg p.terms + p.terms.slots.val - 1) (by simp at eb; omega),
      if_neg c1, if_neg c2, if_neg c]
    exact (spec_ok _).2 rfl
omit W in
theorem view_eq {Self ty} (H : large_engine.base.Held Self (UScalar ty)) {ρ} [L : HeldLaws H ρ] {d g} (h : IsData d (some (ρ, g))) :
    ∃ x, keygen.view H d = ok (.Ok x) ∧ Holds ρ x g := by
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (L.view d)
  rcases o with _ | y
  · exact absurd h (ho g)
  obtain ⟨_, ⟨⟩, hy⟩ := (ho.2 _).1 h
  exact ⟨y, by rw [keygen.view, eo, bind_tc_ok]; rfl, hy⟩
theorem after_spec (ν : Digest) (i : Usize) (slots : Slice Data) {v} (h : AreData slots.val v) (hv : Light v) :
    keygen.after ν i slots ⦃ r => bytes r.val = named (bytes ν.val) i.val v ⦄ := by
  have len := h.length_eq
  unfold keygen.after keygen.after_loop
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ 2 ^ 50 * k ∧ bytes o.val = (v.take k).flatMap Vector.bytes)
    (fun o => bytes o.val = v.flatMap Vector.bytes) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj : j.val < slots.val.length := by simpa using hj
    have mem := List.getElem_mem (len ▸ hj : j.val < v.length)
    have := hv.1
    have := Pairs.light_bytes hv mem
    simp only [keygen.after_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx slots j hj]
    refine spec_bind (list.put_spec _ _ ((List.forall₂_iff_get.1 h).2 _ hj (len ▸ hj)) o (Pairs.light_one hv mem) (by omega)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, ?_, by rw [hr, h2, Pairs.flat_take _ _ (len ▸ hj)]; rfl⟩
    have := congrArg List.length hr
    simp at this; omega
  · rintro it it' o e ⟨-, h2⟩
    simp only [keygen.after_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using h2⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, named, ← cast8, ← ho]
  simp [joined, Rust.parts]
theorem stand_in_spec (p : Profile) : keygen.stand_in p ⦃ r => bytes r.val = standIn p ⦄ := by
  unfold keygen.stand_in
  refine spec_bind (Profile.encode_spec p) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, standIn, ← ha]
  simp [joined, Rust.parts]
theorem stored_spec (k : Keys) (hk : LargeEngine.Fit k) : key.keys_digest k ⦃ r => bytes r.val.val = keptOf k ⦄ := Proof.keys_digest_spec k hk
theorem request_spec (p : Profile) (h : Listed p) (b : Slice U8) :
    Request.decode b p.terms.n ⦃ r => Matches (· = ·) r (requestOf p (bytes b.val)) ⦄ := by
  have := h.sizes
  refine spec_mono (Request.decode_spec b _ (by omega)) fun r hr => ?_
  unfold requestOf
  rcases r with r | e
  · have ex : ∃ r : Request, r.salts.val.length = p.terms.n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val := ⟨r, hr⟩
    rw [dif_pos ex]
    exact (LargeEngine.requests_holds W.out).2.1 _ _ hr.2.1 ex.choose_spec.2.1 (hr.2.2.trans ex.choose_spec.2.2.symm)
  · rw [dif_neg hr.2]; exact hr.1

theorem seed_of_spec (x : Planes large_engine.base.Bit U64) {g : Grid} (h : Holds .Bit x g) (hp : 8 ≤ g.planes) (hc : g.count = 32) :
    keygen.seed_of x ⦃ r => bytes r.val = seedOf g ⦄ := by
  have := umax
  unfold keygen.seed_of keygen.seed_of_loop
  refine index_loop _ (fun k (o : Array U8 32#usize) => bytes (o.val.take (4 * k)) = (List.range k).flatMap fun c => pack 1 (g.shown .Bit 1 c))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' o lt e ho
    have lt : c.val < 8 := by simpa using lt
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step o ⟨i, i2⟩ (by scalar_tac) (by scalar_tac)) ?_
    rintro ⟨s, back⟩ ⟨-, ls, eb⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x g h c (by omega)) fun u hu => ?_
    have lu : u.val.length = 1 := by rw [hu.length, hc]; rfl
    simp only [sidx u 0#usize (by simp [lu]), bind_tc_ok]
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨4#usize⟩ (core.num.U64.to_le_bytes u.val[0]).to_slice (by simp))
      fun y ⟨ey, ly⟩ => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s y (by scalar_tac)) ?_
    intro z ez
    subst z
    have ly : y.val.length = 4 := ly
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eb, List.range_succ, List.flatMap_append, ← ho, List.flatMap_singleton, hu.shown, hc, List.setSlice!, ly, ei,
      show min 4 (o.val.length - 4 * c.val) = 4 by simp; omega, List.take_left' (by simp; omega), bytes_append, List.take_of_length_le ly.le, ey,
      List.slice, List.drop_zero, to_slice_val, bytes_take (l := (core.num.U64.to_le_bytes _).val), u64_to_le, pack]
    have : (List.range 32).map (fun i => LargeEngine.lane .Bit u.val i % 2 ^ 1) = (List.range 32).map fun i => (u.val[0].val.testBit i).toNat % 2 ^ 1 :=
      List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi
        rw [LargeEngine.lane, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := i) (by omega), nats_getD_of_lt (by omega)]
    rw [this, show Nat.ofDigits (2 ^ 1) = Nat.ofDigits 2 from rfl, bits_number, show 8 = 4 + 4 from rfl, Put.le_add, List.take_left' (by simp)]
    rw [List.length_map, List.length_range, ← Calls.le_mod 4]
    rfl
  · intro it it' o e ho
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

theorem group_spec (p : Profile) (h : Listed p) (setup ν : Digest) (ρ : Array U8 32#usize) (last : Slice Data) {y} (hy : AreData last.val y)
    (s : Shape p.terms.slots.val y (partsOf p 4)) : keygen.group p setup ν ρ last ⦃ r => Matches (fun a b => a = b ∧ FitGroup a ∧ a.profile = p ∧
      a.setup = setup) r (groupOf p (bytes setup.val) (bytes ν.val) (bytes ρ.val) y) ⦄ := by
  have := umax
  have sz := h.sizes
  have long := long_le h
  have light := s.light h (by omega)
  obtain ⟨_, _, ⟨g, rfl, eg⟩, h2, rfl⟩ := List.forall₂_cons_right_iff.1 s
  obtain rfl := List.forall₂_nil_right_iff.1 h2
  obtain ⟨g1, g2⟩ := Prod.mk.inj eg
  rw [word_val (by omega)] at g2
  simp only [LargeEngine.coords, mul_one] at g1
  have l : (0#usize).val < last.val.length := by simp [hy.length_eq]
  obtain ⟨x, ex, hx⟩ := view_eq onQ ((List.forall₂_iff_get.1 hy).2 0 l (by simp))
  unfold keygen.group keygen.group_loop
  simp only [sidx last _ l, bind_tc_ok, show keygen.view _ last.val[(0#usize).val] = _ from ex, branch_ok, PLACES_one]
  let f (i : ℕ) := low .Q 23 (g.val (i % p.terms.slots.val) (i / p.terms.slots.val))
  refine spec_bind (index_loop _ (fun k (t : Array Mldsa.Poly 6#usize) => AllRed t.val 6 ∧ ∀ i < k, ((t.val[i / 256]!).val[i % 256]!).val = f i)
    (fun z => z.1 = p ∧ AllRed z.2.val 6 ∧ ∀ i < 1536, ((z.2.val[i / 256]!).val[i % 256]!).val = f i) _ _ _ (by simp)
    ⟨Frazil.Proof.Keys.reds.2 (by simp [nats, q, -List.reduceReplicate]), by simp⟩ ?_ ?_) ?_
  · rintro i it it' t hi e ⟨h1, h2⟩
    have hi : i.val < 1536 := by simpa using hi
    have m := Nat.mod_lt i.val (show 0 < p.terms.slots.val by omega)
    have d : i.val / p.terms.slots.val < g.count := by rw [g2]; exact Nat.div_lt_of_lt_mul (by omega)
    simp only [keygen.group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x g hx i1 (by omega)) fun u hu => ?_
    step as ⟨i2, e2⟩
    have lu : i2.val < u.val.length := by rw [hu.length, wordsFor_of_ne (by simp)]; omega
    have val : u.val[i2.val].val = (g.val i1.val i2.val % size .Q).toNat := by
      rw [← nats_getD_of_lt lu, ← lane_of_ne (ρ := .Q) (by simp)]; exact hu.lane (e2 ▸ d)
    have red : u.val[i2.val].val < q := reduced_q.1 hu.reduced _ (List.getElem_mem lu)
    rw [sidx u i2 lu, bind_tc_ok]
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨a, back, f1, f2⟩
    step as ⟨a1, f3⟩
    subst f1 f2 f3
    have set := cell_set t i4 i5 (by simp; omega) (by simp; omega) u.val[i2.val]
    refine ⟨_, rfl, ⟨by simp, fun a ha b hb => ?_⟩, fun j hj => ?_⟩ <;> rw [set]
    · split
      · exact red
      · exact h1.2 a ha b hb
    · split <;> rename_i c
      · rw [show j = i.val by omega, val, e1, e2]
        exact (Nat.mod_eq_of_lt ((e1 ▸ e2 ▸ val ▸ red : _ < q).trans (by decide))).symm
      · exact h2 j (by omega)
  · rintro it it' t e h
    simp only [keygen.group_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨_, t⟩ ⟨rfl, red, val⟩
  have flat : t.val.flatMap (nats ·.val) = (List.range 1536).map f := by
    rw [← Frazil.Proof.Keys.nats_flat]
    refine List.ext_getElem (by simp [(flat_get t.val).1]) fun i h1 h2 => ?_
    have hi : i < 1536 := by simpa using h2
    rw [List.getElem_map, List.getElem_range, ← val i hi, ← (flat_get t.val).2 i (by simpa using hi), getElem!_pos _ i (by simpa using h1)]
    simp [nats]
  refine spec_bind (after_spec ν 5#usize last hy light) fun kid hk => spec_bind (Group.new_spec _ _ ρ t h red) fun o ho => ?_
  unfold groupOf
  rcases o with _ | z
  · rw [dif_neg]
    · exact (spec_ok _).2 rfl
    rintro ⟨z, fit, e⟩
    have := (Proof.five e (by simp) (by simp) (by simp [named, Pairs.digest_length]) (by simp [Proof.rho_length fit])).2.2.2.1
    have := fit.matrix.1
    simp_all
  · obtain ⟨fit, z1, z2, z3, z4⟩ := ho
    obtain ⟨z2, z2'⟩ : z.setup = setup ∧ z.kid = kid := by simpa using z2
    have e : groupBytes z = profileBytes z.profile ++ bytes setup.val ++ named (bytes ν.val) 5 [some (.Q, g)] ++ bytes ρ.val ++
        pack 23 ((List.range 1536).map f) := by rw [groupBytes, z2, z2', z3, z4, hk, flat]; rfl
    rw [z1] at e
    have ex : ∃ z, FitGroup z ∧ groupBytes z = _ := ⟨z, fit, e⟩
    dsimp only
    erw [dif_pos ex]
    exact (spec_ok _).2 ⟨groupBytes_inj fit ex.choose_spec.1 (e.trans ex.choose_spec.2.symm), fit, z1, z2⟩

/-- On the keys of new, a step is next, and an error stops the holder. -/
theorem step_eq (K : Keygen) (k : Keys) (b : Slice U8) (fresh : Digest) (hk : LargeEngine.Fit k) (e : keptOf k = bytes K.keys.val.val) :
    Keygen.step K k b fresh = Keygen.next { K with stage := .Ended } k K.stage b fresh >>= fun x => match x.1 with
      | .Ok _ => ok x
      | .Err _ => ok (x.1, { x.2 with stage := .Ended, kept := none, own := .new _ }) := by
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (stored_spec k hk)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (same_spec z.val.deref K.keys.val.deref)
  obtain rfl : c = true := hc.2 (by simpa using bytes_injective (hz.trans e))
  unfold Keygen.step
  simp only [core.mem.replace, ez, ec, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair, if_true, bind_assoc]
  refine bind_congr fun ⟨r, K'⟩ => ?_
  cases r <;> simp [core.result.Result.is_err]

end Refine.FrazilLarge.Generation.Small
