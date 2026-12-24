import Refine.Stateless.Witness.Keys
import Refine.Stateless.Proof.KeysWrite
import Refine.Stateless.Proof.KeysDecode
import Refine.Stateless.Proof.Evaluates
import Refine.Stateless.Proof.Answers
import Refine.Stateless.Witness.Requests
/-! # A party and a coordinator start, so the claims on the states that calls reach are not empty -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Stateless _root_.Stateless.Sessions
open nunatak_stateless

/-- Some stored keys decode to party 0, which holds a key of the model that fits each valid session, and a coordinator starts
on its public key, for each context and message that have a form. -/
def Begins : Prop := ∀ [nunatak_stateless.Ext] (T : Streams) (mac : Mac) (ctx msg : Slice U8), Draws T →
  ∀ m ∈ formed (bytes ctx.val) (bytes msg.val),
  ∃ x K c, Reached x ∧ K.Z.mac = mac ∧ HoldsKeys K 0 x.keys ∧ (∀ s : Listing, s.Valid → K.Fits s 0) ∧
    Steered (bytes x.keys.pk.val) m 0 c

theorem triples_one (r : Std.Array Usize 3#usize) (h : r = .make 3#usize [0#usize, 1#usize, 2#usize]) :
    coordinator.triples_fit (one r).deref ⦃ b => b = true ⦄ := by
  unfold coordinator.triples_fit coordinator.triples_fit_loop
  have p : params.PARTIES = 4#usize := by unfold params.PARTIES; rfl
  refine spec_mono (all_loop _ (fun _ => True) _ _ true (by simp) ?_ ?_) fun b hb => hb.2 ⟨rfl, fun _ _ _ => trivial⟩
  · intro i it it' y _ hi en
    have : i.val = 0 := by simpa [one, alloc.vec.Vec.deref] using hi
    simp only [coordinator.triples_fit_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    obtain rfl : x = .make 3#usize [0#usize, 1#usize, 2#usize] := by simp [hx, one, alloc.vec.Vec.deref, this, h]
    simp [Array.index_usize, p]
  · intro it it' y en
    simp [coordinator.triples_fit_loop.body, en]

def same {α : Type} (n : ℕ) (h : n ≤ 2816) (x : α) : alloc.vec.Vec α := .from (List.replicate n x) (by simp; scalar_tac)
theorem same_val {α : Type} (n : ℕ) (h : n ≤ 2816) (x : α) : (same n h x).val = List.replicate n x := alloc.vec.Vec.from_val ..
theorem rep {α : Type} [Inhabited α] {n i : ℕ} (x : α) (h : i < n) : (List.replicate n x)[i]! = x := by
  rw [getElem!_pos _ _ (by simpa), List.getElem_replicate]
/-- A set of key tags whose values are all x. -/
def setAll (x : U32) : alloc.vec.Vec Nunatak.RustTag := same 2816 le_rfl (.repeat _ x)
theorem setAll_ok (x : U32) (h : x.val < q) : (setAll x).val.length = 2816 ∧
    ∀ i < 2816, ∀ r < 9, (((setAll x).val[i]!).val[r]!).val < q := by
  rw [setAll, same_val]
  exact ⟨List.length_replicate, fun i hi r hr => by rw [rep _ hi]; interval_cases r <;> exact h⟩
theorem setAll_ne (x : U32) : (setAll x).val ≠ [] := fun c => by
  have := congrArg List.length c
  rw [setAll, same_val, List.length_replicate] at this
  cases this
/-- The version of the rules that the code holds. -/
theorem present [nunatak_stateless.Ext] {T : Streams} (h : Draws T) : ∃ v, NoLater v ∧ oracle.RULES = ok v := by
  obtain ⟨v, e, -⟩ := spec_imp_exists h.others.2.2
  exact ⟨v, fun u eu => by rw [Result.ok_injective (e.symm.trans eu)], e⟩
/-- Keys of party 0 with t = 0 and zero pieces, for any version, pair keys, flags, names and key tags. -/
def keysOn (rules : U32) (pk : Slice U8) (pub : mldsa.verify.PublicKey) (pair : Std.Array (Std.Array U8 32#usize) 4#usize)
    (lacks : Std.Array Bool 4#usize) (names : Std.Array (Std.Array U8 64#usize) 4#usize)
    (tags : Std.Array (Std.Array (alloc.vec.Vec Nunatak.RustTag) 4#usize) 4#usize) : keys.Keys :=
  ⟨0#usize, .repeat _ 0#u8, .repeat _ (.repeat _ 0#u8), pair, lacks, names, .repeat _ 0#u8,
    .make 4#usize [.new _, same 2816 le_rfl 0#u32, same 2816 le_rfl 0#u32, same 2816 le_rfl 0#u32], .from pk.val pk.property, pub,
    same 1536 (by norm_num) 0#i32, tags, rules⟩
theorem key_of_zero : ∃ pk pub, mldsa.verify.PublicKey.expand .MlDsa65 pk = ok (some pub) ∧ ∀ rules pair lacks names tags,
    let k := keysOn rules pk pub pair lacks names tags
    k.pk.deref = pk ∧ Consistent k ∧ ((∀ j < 4, ∀ g < 4, Stored.setOf k j g = [] ∨ ∃ x : U32, x.val < q ∧
      Stored.setOf k j g = (setAll x).val) → Shaped k) := by
  obtain ⟨rho, h⟩ := seed_ends
  obtain ⟨pk, e⟩ := Code.exists_slice (PK.of (rho, Code.expand rho) 0).encode (by rw [PK.length_encode]; norm_num)
  have l : pk.val.length = 1952 := by rw [← bytes_length, e, PK.length_encode]
  obtain ⟨r, er, h1, h2⟩ := spec_imp_exists (Mldsa.expands .MlDsa65 pk).1
  obtain ⟨pub, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 ⟨l, by
    have ρ (p : Fips204.Params) (b : Bytes) : (Fips204.pkDecode p b).1 = Fips204.part b 0 32 := by rw [Fips204.pkDecode_form]
    rw [e, ← ρ Fips204.ml65, Code.rho_of]; exact h⟩)
  refine ⟨pk, pub, er, fun rules pair lacks names tags => ?_⟩
  intro k
  have kp : k.pk.val = pk.val := alloc.vec.Vec.from_val ..
  have kt : k.t0.val = List.replicate 1536 0#i32 := same_val 1536 (by norm_num) _
  have t0 (i : ℕ) (h : i < 1536) : (k.t0.val[i]!).val = 0 := by rw [kt, rep _ h]; rfl
  have at' (j : ℕ) (h : j < 4) (n : j ≠ 0) : (k.pieces.val[j]!).val = List.replicate 2816 0#u32 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals exact same_val 2816 le_rfl _
  refine ⟨Slice.ext _ _ (by rw [← kp]; simp [alloc.vec.Vec.deref]), fun i h => ?_, fun tg => ⟨(by decide : 0 < 4), kp ▸ h2 pub rfl,
    ⟨by rw [kt, List.length_replicate], fun i h => by rw [t0 i h]; norm_num⟩, fun j h n => ?_, fun j hj g hg => ?_⟩⟩
  · have := t1_bits (PK.of (rho, Code.expand rho) 0) ⟨i, h⟩
    rw [t0 i h, kp, e, this]
    simp [PK.of, high_form, modpm, q]
  · rw [at' j h n]
    exact ⟨List.length_replicate, fun i hi => by rw [rep _ hi]; decide⟩
  · refine (tg j hj g hg).imp id fun ⟨x, hx, s⟩ => ?_
    have := setAll_ok x hx
    rwa [← s] at this
theorem zero_all {n : Usize} (x : U8) (hn : 0 < n.val) :
    (∀ i < n.val, ((Std.Array.repeat n x).val[i]!).val = 0) ↔ x.val = 0 := by
  have at' (i : ℕ) (hi : i < n.val) : (Std.Array.repeat n x).val[i]! = x := by rw [Std.Array.repeat_val, rep _ hi]
  exact ⟨fun h => at' 0 hn ▸ h 0 hn, fun h i hi => by rw [at' i hi, h]⟩

theorem begins : Begins := by
  intro _ T mac ctx msg hT m hm
  obtain ⟨pk, pub, er, base⟩ := key_of_zero
  obtain ⟨now, early, -⟩ := present hT
  obtain ⟨u, eu⟩ : ∃ u, u = setAll 0#u32 := ⟨_, rfl⟩
  have un : u.val ≠ [] := eu ▸ setAll_ne _
  let n : alloc.vec.Vec Nunatak.RustTag := .new _
  let i : Std.Array U8 32#usize := .repeat _ 1#u8
  let k := keysOn now pk pub (.make 4#usize [.repeat _ 0#u8, i, i, i]) (.repeat _ false) (.repeat _ (.repeat _ 0#u8))
    (.make 4#usize [.make 4#usize [n, n, n, n], .make 4#usize [n, n, u, u], .make 4#usize [n, u, n, u], .make 4#usize [n, u, u, n]])
  obtain ⟨pd, fits, shape⟩ : k.pk.deref = pk ∧ Consistent k ∧ (_ → Shaped k) := base ..
  have kp : k.pk.val = pk.val := alloc.vec.Vec.from_val ..
  have sets (j : ℕ) (hj : j < 4) (g : ℕ) (hg : g < 4) : Stored.setOf k j g = if j = 0 ∨ g = 0 ∨ g = j then [] else u.val := by
    interval_cases j <;> interval_cases g <;> rfl
  have lacks (l : ℕ) (hl : l < 4) : k.lacks.val[l]! = false := by interval_cases l <;> rfl
  replace shape := shape fun j hj g hg => by
    rw [sets j hj g hg]
    split_ifs
    exacts [.inl rfl, .inr ⟨0#u32, by decide, by rw [eu]⟩]
  have four : Stored.formOf u.val u.val = 4 := by rw [Stored.formOf, if_neg un, if_neg un, if_pos rfl]
  have tidy : Stored.Tidy k := ⟨(zero_all (n := 32#usize) 0#u8 (by decide)).2 rfl, ⟨rfl, rfl⟩,
    fun j hj g hg c => (sets j hj g hg).trans (if_pos c), .inl ⟨fun m hm => by
      interval_cases m
      exacts [show Stored.flags k 4 = 0 from Finset.sum_eq_zero fun w hw => by rw [lacks w (Finset.mem_range.1 hw)]; rfl,
        four, four, four],
      fun l hl => by interval_cases l <;> rfl⟩, pd ▸ er, fits⟩
  have zeroed : Stored.Zeroed k := fun j hj => by
    rw [lacks j hj, show k.me.val = 0 from rfl]
    interval_cases j
    · exact (zero_all (n := 32#usize) 0#u8 (by decide)).trans (by decide)
    all_goals exact (zero_all (n := 32#usize) 1#u8 (by decide)).trans (by decide)
  obtain ⟨v, -, -, ev, -⟩ := spec_imp_exists (Stored.encode_decode hT.others.1 hT.others.2.2 k early shape tidy)
  replace ev := ev zeroed
  obtain ⟨K, p, hK, hk⟩ := shape.holds fits mac
  have start : coordinator.Coordinator.new pk k.kd ctx msg i 0#u8 1#usize 0#usize 1#usize
      (one (.make 3#usize [0#usize, 1#usize, 2#usize])) ⦃ r => ∃ c, r = .Ok c ⦄ := by
    have span : params.NONCE_SPAN = 4#u32 := by unfold params.NONCE_SPAN; rfl
    unfold coordinator.Coordinator.new link.boxed coordinator.SESSIONS_CAP coordinator.Counts.Insts.CoreDefaultDefault.default
    simp only [er, bind_tc_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, span]
    step as ⟨s, hs⟩
    rw [if_neg (by decide), if_neg (by scalar_tac), if_neg (by decide)]
    step as ⟨i, hi⟩
    rw [if_neg (by scalar_tac), if_neg (by decide), if_neg (by decide)]
    step as ⟨b, hb⟩
    rw [if_neg (by simp [hb, one])]
    step with triples_one _ rfl as ⟨b, hb⟩
    rw [if_pos hb, if_neg (by decide)]
    simp only [lift, bind_tc_ok]
    step with code_same_spec as ⟨z, hz⟩
    rw [if_neg fun c => absurd (congrArg (·.head?) (hz.1 c)) (by decide)]
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (formatted_spec ctx msg)
    obtain ⟨w, rfl, -⟩ := Option.map_eq_some_iff.1 (ho.trans hm)
    simp only [eo, bind_tc_ok]
    step*
  obtain ⟨_, ec, c, rfl⟩ := spec_imp_exists start
  obtain rfl : p = 0 := Fin.ext hk.me.1.symm
  have fit (s : Listing) (h : s.Valid) : K.Fits s 0 := by
    obtain ⟨d, e₁, e₂, n₁, n₂, n₃, -⟩ := h
    refine ⟨fun l hl => ?_, fun _ ne => ?_⟩
    · have l4 : l < 4 := by simp at hl; omega
      exact (hk.marks ⟨l, l4⟩).1.symm.trans (lacks l l4)
    · obtain ⟨w, w4, w0, wd, ew⟩ : ∃ w < 4, w ≠ 0 ∧ s.D ≠ w ∧ (if 0 = s.E₁ then s.E₂ else s.E₁) = w := by
        split_ifs <;> exact ⟨_, by omega, by omega, by omega, rfl⟩
      have := (hk.others ⟨w, w4⟩ fun c => w0 (congrArg Fin.val c)).2.2.2 ⟨s.D, d⟩ (fun c => ne (congrArg Fin.val c).symm)
        fun c => wd (congrArg Fin.val c)
      rw [ew]
      by_contra c
      exact un (((sets w w4 _ d).trans (if_neg (by omega))).symm.trans ((if_neg c).mp this))
  refine ⟨⟨k, none⟩, K, c, .decode (b := v.val.deref) ?_, hK, hk, fit, .new (by rw [kp]) hm (by simp [one]) ec⟩
  simp only [party.Party.decode, ev, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, party.Party.new]

/-- Some stored keys in the long form decode to party 0. It lacks its pair key with party 3, the two other pair keys have
names, and it holds two different sets of key tags for the verifier 1, one set for the verifier 2 and none for the verifier 3. -/
def Marked : Prop := ∀ [nunatak_stateless.Ext] (T : Streams), Draws T → ∃ (b : Slice U8) (x : party.Party),
  party.Party.decode b = ok (.Ok x) ∧ b.val.length ≠ 258885 ∧ x.keys.me.val = 0 ∧ x.keys.lacks.val = [false, false, false, true] ∧
  (∀ l ∈ [1, 2], bytes (x.keys.names.val[l]!).val ≠ List.replicate 64 0) ∧
  let set (w g : ℕ) := ((x.keys.key_tags.val[w]!).val[g]!).val
  set 1 2 ≠ [] ∧ set 1 3 ≠ [] ∧ set 1 2 ≠ set 1 3 ∧ set 2 1 ≠ [] ∧ set 2 3 = [] ∧ set 3 1 = [] ∧ set 3 2 = []
theorem marked : Marked := by
  intro _ T hT
  obtain ⟨pk, pub, er, base⟩ := key_of_zero
  obtain ⟨now, early, -⟩ := present hT
  obtain ⟨u, eu⟩ : ∃ u, u = setAll 0#u32 := ⟨_, rfl⟩
  have un : u.val ≠ [] := eu ▸ setAll_ne _
  obtain ⟨u', eu'⟩ : ∃ u, u = setAll 1#u32 := ⟨_, rfl⟩
  have un' : u'.val ≠ [] := eu' ▸ setAll_ne _
  let n : alloc.vec.Vec Nunatak.RustTag := .new _
  let k := keysOn now pk pub (.make 4#usize [.repeat _ 0#u8, .repeat _ 1#u8, .repeat _ 1#u8, .repeat _ 0#u8])
    (.make 4#usize [false, false, false, true]) (.make 4#usize [.repeat _ 0#u8, .repeat _ 1#u8, .repeat _ 1#u8, .repeat _ 0#u8])
    (.make 4#usize [.make 4#usize [n, n, n, n], .make 4#usize [n, n, u, u'], .make 4#usize [n, u, n, n], .make 4#usize [n, n, n, n]])
  obtain ⟨pd, fits, shape⟩ : k.pk.deref = pk ∧ Consistent k ∧ (_ → Shaped k) := base ..
  have sets (j : ℕ) (hj : j < 4) (g : ℕ) (hg : g < 4) : Stored.setOf k j g =
      if j = 1 ∧ g = 2 ∨ j = 2 ∧ g = 1 then u.val else if j = 1 ∧ g = 3 then u'.val else [] := by
    interval_cases j <;> interval_cases g <;> rfl
  replace shape := shape fun j hj g hg => by
    rw [sets j hj g hg]
    split_ifs
    exacts [.inr ⟨0#u32, by decide, by rw [eu]⟩, .inr ⟨1#u32, by decide, by rw [eu']⟩, .inl rfl]
  have no (j : ℕ) (h : j ≠ 0) (l : k.lacks.val[j]! = false) : ¬ (j = k.me.val ∨ k.lacks.val[j]! = true) :=
    fun c => c.elim h (by simp [l])
  have named : bytes (Std.Array.repeat 64#usize 1#u8).val ≠ List.replicate 64 0 := fun c =>
    absurd (congrArg List.head? c) (by decide)
  have tidy : Stored.Tidy k := ⟨(zero_all (n := 32#usize) 0#u8 (by decide)).2 rfl, ⟨rfl, rfl⟩, fun j hj g hg c => by
      change j = 0 ∨ g = 0 ∨ g = j at c
      rw [sets j hj g hg, if_neg (by omega), if_neg (by omega)], .inr fun j hj => by
      interval_cases j
      exacts [iff_of_true rfl (.inl rfl), iff_of_false named (no 1 (by omega) rfl), iff_of_false named (no 2 (by omega) rfl),
        iff_of_true rfl (.inr rfl)],
    pd ▸ er, fits⟩
  have zeroed : Stored.Zeroed k := fun j hj => by
    interval_cases j
    exacts [(zero_all (n := 32#usize) 0#u8 (by decide)).trans (iff_of_true rfl (.inl rfl)),
      (zero_all (n := 32#usize) 1#u8 (by decide)).trans (iff_of_false (by decide) (no 1 (by omega) rfl)),
      (zero_all (n := 32#usize) 1#u8 (by decide)).trans (iff_of_false (by decide) (no 2 (by omega) rfl)),
      (zero_all (n := 32#usize) 0#u8 (by decide)).trans (iff_of_true rfl (.inr rfl))]
  obtain ⟨v, -, -, ev, -⟩ := spec_imp_exists (Stored.encode_decode hT.others.1 hT.others.2.2 k early shape tidy)
  replace ev := ev zeroed
  obtain ⟨r, e, h⟩ := spec_imp_exists (Stored.decode_spec hT.others.1 hT.others.2.2 v.val.deref)
  obtain rfl : r = .Ok k := by simpa [ev] using e.symm
  refine ⟨v.val.deref, ⟨k, none⟩, ?_, fun c => ?_, rfl, rfl, fun l hl => ?_, un, un', fun c => ?_, un, rfl, rfl, rfl⟩
  · simp only [party.Party.decode, ev, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, party.Party.new]
  · have := (h.2.2.1.marks 3 (by omega)).1
    rw [markAt, if_pos c, if_pos rfl, show k.lacks.val[3]! = true from rfl] at this
    exact absurd this (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact named
  · have : u.val[0]! = u'.val[0]! := congrArg (·[0]!) (show u.val = u'.val from c)
    rw [eu, eu', setAll, setAll, same_val, same_val, rep _ (by omega), rep _ (by omega)] at this
    exact absurd (congrArg (fun a : Nunatak.RustTag => (a.val[0]!).val) this) (by decide)

/-- After one answer to a request Start, a party holds an evaluator's run at work. -/
def Caches : Prop := Words64 → ∀ [nunatak_stateless.Ext] (O : Oracles) (T : Streams), Runs O → Draws T →
  ∃ x r, Reached x ∧ x.cache = some r ∧ r.role = .First ∧ r.done = false
theorem caches : Caches := by
  intro W _ O T R D
  have form : formed (bytes (slice []).val) (bytes (slice []).val) = some [0, 0] := by rw [slice_val (by simp)]; rfl
  obtain ⟨x, K, -, h, hm, hk, fit, -⟩ := begins T O.mac (slice []) (slice []) D _ form
  let z : Listing := ⟨false, 0, 1, 0, 2, [0, 0], [(0, 0)]⟩
  let b : Bytes := [0, 0, 1, 0, 2] ++ (le 4 2 ++ ([0, 0] ++ (le 4 1 ++ (le 4 0 ++ le 4 0))))
  have e : readListing.run b = some (z, []) := by
    have item : (do pure (← word, ← word) : Reader (ℕ × ℕ)).run (le 4 0 ++ le 4 0) = some ((0, 0), []) := by
      rw [run_ok (word_run (by norm_num) _), ← List.append_nil (le 4 0), run_ok (word_run (by norm_num) _)]; rfl
    rw [readListing, show b = 0 :: 0 :: 1 :: 0 :: 2 :: (le 4 ([0, 0] : Bytes).length ++ ([0, 0] ++ (le 4 1 ++ (le 4 0 ++ le 4 0)))) from rfl,
      run_ok (byte_run _ _), if_neg (by decide), run_ok (byte_run _ _), run_ok (byte_run _ _), run_ok (byte_run _ _),
      run_ok (byte_run _ _), run_ok (string_run _ _ (by simp) (by simp)), run_ok (times_one (by norm_num) item)]
    rfl
  have l : b.length = 23 := by simp [b]
  let rq := slice (List.replicate 32 0 ++ 0 :: (le 4 b.length ++ (b ++ (le 4 0 ++ []))))
  have er : bytes rq.val = List.replicate 32 0 ++ 0 :: (le 4 b.length ++ (b ++ (le 4 0 ++ []))) := slice_val (by simp [l])
  have ea : readAsked (bytes rq.val) = some (.start z []) := by
    have s : readSession.run (le 4 b.length ++ (b ++ (le 4 0 ++ []))) = some (z, le 4 0 ++ []) := by
      rw [readSession, run_ok (string_run _ _ (by omega) (by omega)), whole, e]; rfl
    rw [er, readAsked, whole, run_ok (take_run _ _ List.length_replicate), run_ok (byte_run _ _)]
    show Option.bind ((readSession >>= _).run _) _ = _
    rw [run_ok s, run_ok (times_none _ _)]; rfl
  have lq : rq.val.length < 2 ^ 40 := by rw [← bytes_length, er]; simp [l]
  obtain ⟨y, ey, hy⟩ := spec_imp_exists ((reads W).request rq)
  rw [ea] at hy
  rcases y with (⟨s, g⟩ | _ | _) | _ <;> try exact False.elim hy
  obtain ⟨es, eg⟩ : listing s = z ∧ List.Forall₂ IsOffered g.val [] := hy
  have valid : z.Valid := by simp [Listing.Valid, z]
  obtain ⟨u, eu, hu⟩ := spec_imp_exists ((steps R hm hk).start s g.deref [] 0 0 (.inl (by rw [es]; rfl)) (by rw [es]; simp [z])
    (by rwa [deref_val]) (by simp))
  rw [es, starts, if_neg (not_not.2 valid), if_neg (not_not.2 (show K.Fits z (0 : Party).val from fit z valid)), if_neg (by simp [z])] at hu
  rcases u with ⟨r, reply⟩ | _
  swap
  · exact hu.elim
  obtain ⟨B, -, -, -, -, -, d, o, t, σ, -⟩ := hu
  have a := ((((answers W D x rq (slice []) (slice []) lq).2 _ ey).2 _ form).2 _ (by
    rintro _ ⟨⟩
    exact congrArg Listing.msg es) eu) [] (t ▸ .nil) (by simp)
    (by simp [show reply.signature = none from σ, show reply.out.val = _ from o])
  obtain ⟨⟨w, x'⟩, ex, rfl, -⟩ := spec_imp_exists a
  refine ⟨_, r, .answer h lq ex, by simp [show r.done = false from d], ?_, d⟩
  exact (B.role.resolve_right fun c => by simpa [z, setting] using c.2).1

end Refine.Stateless.Witness
