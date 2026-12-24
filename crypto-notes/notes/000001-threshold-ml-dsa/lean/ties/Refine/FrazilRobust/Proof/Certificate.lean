import Refine.FrazilRobust.Proof.Certificate.Read
import Refine.FrazilRobust.Proof.Holder
import Refine.SeedEngineFirm.Proof.Sketch
import Refine.SeedEngineFirm.Proof.Certificate
import Refine.SeedEngineFirm.Proof.Tally.Entries
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq index_eq' slice_index_eq vec_ext)
open Refine.SeedEngineFirm (Board IsRoster sketchJudged)
open frazil.key (Group)
open seed_engine.keys (Terms)
open seed_engine (Abort)
open Common (Bytes)

theorem try_ok {α β : Type} (a : α) (f : α → Try β) : (sure (.ok a) >>= f : Try β) = f a := rfl
theorem try_error {α β : Type} (e : Abort) (f : α → Try β) : (sure (.error e) >>= f : Try β) = sure (.error e) := rfl
theorem must_eq {α : Type} (e : Abort) (x : Option α) : must e x = sure (orElse e x) := rfl
theorem splitUp_length : ∀ {n b l}, splitUp n b = some l → l.length = n
  | 0, _, _, h => by rw [splitUp] at h; split at h <;> cases h; rfl
  | 1, _, _, h => by cases h; rfl
  | n + 2, _, _, h => by
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [splitUp_length e]
theorem judged_facts {t B ring x y} (hr : ring = .K ∨ ring = .Large6) (h : sketchJudged t B ring x = .ok y) :
    (members y.1).card = 2 ∧ y.2.2.1.by' < t.n.val ∧ y.2.2.2.2.2.There := by
  obtain ⟨l, -, h⟩ := except_bind h
  obtain ⟨o, e, h⟩ := except_bind h
  split at h
  swap; · cases h
  rename_i c
  cases h
  refine ⟨c.1, c.2.1, ?_⟩
  have e := orElse_ok e
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨S, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  rcases hr with rfl | rfl <;> exact nofun
theorem prefaced_facts {g b y} (h : prefaced g b = some y) : y.2.1 < 2 ∧ 32 * (y.1.masked + y.1.released + y.1.steps.length) < 2 ^ 32 := by
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := stridesIn_le e (by omega)
  simp only [Tale.masked, Tale.released, Tale.maskedIn, Tale.releasedIn, Tale.empty, List.take_nil, List.map_nil, List.sum_nil, List.length_nil] at *
  omega

variable [Ext]
theorem prefaces_holds : Prefaces := prefaces

theorem on_pair (W : Words64) {g : Group} {t r B x} (hp : Robust g.profile) (ht : Valid t) (hs : Serves t g.profile) (hr : IsRoster r B) (b : Slice U8)
    (e : pairNames g t B (bytes b.val) = some x) : certificate.on_pair g t r b ⦃ z => Matches (·.val = ·) z x ⦄ := by
  have := size_max W
  have := hp.numbers
  have en : t.n.val = g.profile.n.val := by rw [hs.1]
  have ef : t.f.val = g.profile.f.val := by rw [hs.2.1]
  unfold certificate.on_pair
  simp only [pairNames, must_eq] at e
  refine spec_bind (split_spec W b 2#usize) fun z hz => ?_
  change Matches _ _ (orElse _ (splitUp 2 _)) at hz
  rcases e1 : splitUp 2 (bytes b.val) with _ | l <;> rw [e1] at hz e <;> rcases z with z | z <;> try exact hz.elim
  · cases e; simpa [Matches, orElse] using hz
  obtain rfl : owned z.val = l := hz
  have lz : z.val.length = 2 := by simpa [owned] using splitUp_length e1
  have z0 : (owned z.val)[0]! = bytes (z.val[0]).deref.val := by simp [owned, lz]
  have z1 : (owned z.val)[1]! = bytes (z.val[1]).deref.val := by simp [owned, lz]
  simp only [orElse, try_ok, z0, z1] at e
  simp only [branch_ok, bind_tc_ok, index_eq z 0#usize (by simp [lz]), index_eq z 1#usize (by simp [lz]), UScalar.ofNatCore_val_eq]
  refine spec_bind (prefaced_spec W g _) fun u hu => ?_
  rcases e2 : prefaced g (bytes (z.val[0]).deref.val) with _ | y <;> rw [e2] at hu e <;> rcases u with ⟨s, ring, h, dl⟩ | u <;> try exact hu.elim
  · cases e; simpa [Matches, orElse] using hu
  obtain rfl : (tale s, ring.val, h.val, bytes dl.val) = y := hu
  obtain ⟨lr, cap⟩ := prefaced_facts e2
  dsimp only at lr cap
  have er : Array.index_usize story.RINGS ring = ok (sketchRing ring.val) := by
    obtain c | c : ring.val = 0 ∨ ring.val = 1 := by omega
    all_goals simp [Array.index_usize, story.RINGS, sketchRing, c]
  have kr : sketchRing ring.val = .K ∨ sketchRing ring.val = .Large6 := by unfold sketchRing; split <;> simp
  simp only [try_ok] at e
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, er]
  refine spec_bind ((SeedEngineFirm.Proof.sketches_holds W t _ ht (by omega) (SeedEngineFirm.Proof.Entries.check_ok (by unfold Batch.CheckRing; tauto))
    (by rcases kr with c | c <;> simp [c])).2.2 r B _ hr) fun j hj => ?_
  rcases e3 : sketchJudged t B (sketchRing ring.val) (bytes (z.val[1]).deref.val) with k | ⟨pair, on, cl, off, key, mask⟩ <;> rw [e3] at hj e <;>
    rcases j with ⟨jp, jo, jc, jd⟩ | j <;> try exact hj.elim
  · cases e; simpa [Matches] using hj
  obtain ⟨rfl, rfl, rfl, ho⟩ := hj
  obtain ⟨f1, f2, f3⟩ := judged_facts kr e3
  simp only [try_ok, SeedEngineFirm.entryIn] at e f1 f2 f3 ho
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (story_d s) fun d hd => spec_bind (Proof.rising_spec jp) fun ends he => spec_bind (story_bunches W s (by omega) h g hp) fun bs hb => ?_
  have sum := sheaves_sum (tale s) g.profile hp h.val
  refine spec_bind (counts_spec W bs.deref (by rw [deref_val, hb]; omega)) fun n hn => ?_
  rw [deref_val, hb] at hn
  have le : ends.val.length = 2 := by rw [← nats_length, he, Proof.rising_length, f1]
  have m (i : ℕ) (h : i < 2) : (rising jp.val)[i]! = (ends.val[i]).val ∧ (ends.val[i]).val < 32 := by
    have : (ends.val[i]).val ∈ rising jp.val := he ▸ List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
    exact ⟨by simp [← he, nats, le, h], (Proof.mem_rising.1 this).1⟩
  step as ⟨cnt, hc⟩
  have hc : cnt.val = if ring.val = 0 then (countsOf ((tale s).sheaves g.profile h.val)).1 else (countsOf ((tale s).sheaves g.profile h.val)).2 := by
    have := congrArg (·[ring.val]!) hn
    obtain c | c : ring.val = 0 ∨ ring.val = 1 := by omega
    all_goals simpa [hc, c, nats] using this
  simp only [index_eq' ends 0#usize (by simp [le]), index_eq' ends 1#usize (by simp [le]), UScalar.ofNatCore_val_eq, bind_tc_ok]
  refine spec_bind (signed_spec ..) fun a ha => ?_
  simp only [(m 0 (by omega)).1, (m 1 (by omega)).1, ← hc, ← hd] at e
  simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  · rw [need_neg _ (by exact fun k => c (array_inj (ha.trans k)))] at e
    cases e; exact (spec_ok _).2 rfl
  rw [need_pos _ (by rw [← not_not.1 c]; exact ha.symm), try_ok] at e
  rcases e4 : sketchOf g (tale s) ⟨bytes d.val, h.val, bytes dl.val⟩ (ends.val[0]).val (ends.val[1]).val ring.val key mask with _ | v <;> rw [e4] at e
  · cases e
  refine spec_bind (sketch_spec W s ⟨d, h, dl⟩ cap g t _ _ ring jd (off, key, mask) v hp (m 0 (by omega)).2 (m 1 (by omega)).2 lr ho f3 e4) fun w hw => ?_
  simp only [SeedEngineFirm.Proof.vec_ne, bind_tc_ok, lift]
  step as ⟨sh, hsh⟩
  have hU : (jd.off ||| sh).val = off ||| if v = bytes jc.values.val then 0 else 2 ^ jc.by.val := by
    rw [UScalar.val_or, ho.1, hsh, ← hw]
    by_cases k : w = jc.values
    · simp [k]
    · rw [if_neg fun x => k (vec_ext (bytes_injective x)), decide_eq_true k]
      rw [show (UScalar.cast_fromBool .U32 true).val = 1 from rfl, Nat.one_shiftLeft,
        Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right one_lt_two (show jc.by.val < 32 by omega)).trans_le (by simp [U32.size, U32.numBits]))]
  change (sure (need _ _) >>= _ : Try ℕ) = _ at e
  rw [← hU] at e
  split <;> rename_i k
  · rw [need_neg _ (by simp [k])] at e
    cases e; exact (spec_ok _).2 rfl
  · rw [need_pos _ (by exact fun x => k (UScalar.eq_of_val_eq x))] at e
    cases e; exact (spec_ok _).2 rfl
theorem judged_spec (W : Words64) {g : Group} {t r B x} (hp : Robust g.profile) (ht : Valid t) (hs : Serves t g.profile) (hr : IsRoster r B)
    (hk : B.keys.length = t.n.val) (b : Slice U8) (e : namedIn g t B (bytes b.val) = some x) : certificate.judged g t r b ⦃ z => Matches (·.val = ·) z x ⦄ := by
  have := hp.numbers
  have other := SeedEngineFirm.Proof.judges_holds W t g.setup r B b ht (by rw [hs.1, hs.2.1]; omega) hr hk
  unfold namedIn at e
  simp only [certificate.judged, core.slice.Slice.is_empty, bind_tc_ok]
  split <;> rename_i c
  · rw [if_neg (by simp_all)] at e
    cases e; exact other
  have l : 0 < b.val.length := by simpa [List.length_pos_iff] using c
  have h0 : (bytes b.val).head? = some (byte b.val[0]) := by simp [bytes, List.head?_eq_getElem?, l]
  simp only [slice_index_eq b 0#usize l, bind_tc_ok]
  split <;> rename_i k
  · rw [if_pos (by exact h0.trans (congrArg (some ∘ byte) k))] at e
    step as ⟨s, hs'⟩
    exact on_pair W hp ht hs hr s (by rwa [hs', bytes_drop, List.drop_one])
  · rw [if_neg (by exact fun x => k (byte_injective (Option.some.inj (h0.symm.trans x))))] at e
    cases e; exact other

theorem judges_holds : Judges := by
  refine fun aes hX g t b hg ht => ⟨fun r B x hs hr hk => judged_spec hX.words hg.row ht hs hr hk b, fun H h => ?_⟩
  obtain ⟨r, e, hr⟩ := spec_imp_exists (Holding.roster_spec hX.words H h g t)
  split_ifs at hr ⊢ with c
  · obtain ⟨y, rfl, hy⟩ := hr
    intro x ex
    simp only [certificate.judge, e, bind_tc_ok, branch_ok]
    exact judged_spec hX.words hg.row ht c.2.2.1 hy (by simp [boardOf, owned, c.2.2.2.2.1, c.2.2.1.1]) b ex
  · simp [certificate.judge, e, hr]

end Refine.FrazilRobust.Proof
