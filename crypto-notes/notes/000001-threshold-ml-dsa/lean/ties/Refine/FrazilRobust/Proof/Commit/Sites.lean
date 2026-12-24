import Refine.FrazilRobust.Statement.Commit
import Refine.FrazilRobust.Proof.Draw.Base
import Refine.FrazilRobust.Proof.Items
import Refine.Frazil.Proof.Commit.Send
import Refine.Frazil.Proof.Commit.Add
/-! # Attempts, their panels and their keys -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable {p : Profile}

theorem site_first (a : At) : (siteIn a).first = (a.panels.val[(0#usize : Usize).val]!).val := nats_at ..
theorem site_members (a : At) : (siteIn a).members = (a.panels.val[(1#usize : Usize).val]!).val := nats_at ..
theorem site_panel (a : At) (part : Usize) (h : part.val < 2) : (siteIn a).panel part.val = (a.panels.val[part.val]!).val := by
  obtain e | e : part.val = 0 ∨ part.val = 1 := by omega
  all_goals rw [e]; exact nats_at ..
theorem one_shl (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  step as ⟨i, ei, _⟩
  rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
  exact (congrArg (· % _) (Nat.one_mul _)).trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two h))
theorem or_pow {x y : U32} {a b : ℕ} (hx : x.val = 2 ^ a) (hy : y.val = 2 ^ b) (h : a < b) : (x ||| y).val = 2 ^ a + 2 ^ b := by
  rw [or_high (k := b) (v := 1) (hx ▸ Nat.pow_lt_pow_right one_lt_two h) (by rw [hy, one_mul]), hx, one_mul]
theorem rising_32 {U j : ℕ} (h : j ∈ rising U) : j < 32 := (Frazil.Proof.mem_rising.1 h).1
theorem at_mem {ty : UScalarTy} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (l[i]!).val ∈ nats l := by
  rw [getElem!_pos l i h]; exact List.mem_map_of_mem (List.getElem_mem h)
theorem drop_at {ty : UScalarTy} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (nats l).drop i = (l[i]!).val :: (nats l).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), ← nats_at, getElem!_pos]

theorem sends_spec (a : At) (part j : Usize) (h : part.val < 2) (hj : j.val < 32) :
    At.sends a part j ⦃ r => r = ((siteIn a).panel part.val).testBit j.val ⦄ := by
  unfold At.sends
  rw [aget _ _ (by simpa using h), bind_tc_ok, site_panel a part h]
  step as ⟨y, hy⟩
  simp only [lift, bind_tc_ok, spec_ok, bit_test hy, Bool.decide_eq_true]
theorem places_spec (a : At) (part j : Usize) (h : part.val < 2) (hj : j.val < 32) :
    At.places a part j ⦃ r => r.val = (siteIn a).sent part.val j.val ⦄ := by
  have := Frazil.Proof.places_le part.val
  have := usize_big
  unfold At.places Site.sent
  refine spec_bind (Frazil.Proof.places_spec part h) fun n hn => spec_bind (sends_spec a part j h hj) fun b hb => ?_
  rw [← hb]
  cases b <;> simp only [lift, bind_tc_ok] <;> step as ⟨r, hr⟩ <;> simp_all <;> omega
theorem sent_le (x : Site) (j : ℕ) : x.sent 0 j ≤ 1280 := by unfold Site.sent places; split <;> simp
theorem bytes_spec (W : Words64) (hp : Robust p) (a : At) (j : Usize) (hj : j.val < 32) : At.bytes a p j ⦃ r => r.val = (siteIn a).size p j.val ⦄ := by
  have := digits_le hp
  have := sent_le (siteIn a) j.val
  have := usize_big
  unfold At.bytes Site.size
  refine spec_bind (places_spec a 0#usize j (by simp) hj) fun n hn => ?_
  replace hn : n.val = (siteIn a).sent 0 j.val := hn
  refine spec_bind (SeedEngine.Proof.bytes_spec W n 23#usize (by omega) (by simp)) fun b hb => ?_
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun m hm => ?_
  replace hm : m.val = 1536 := hm
  refine spec_bind (SeedEngine.Proof.bytes_spec W m p.digits (by omega) (by omega)) fun c hc => ?_
  rw [hm] at hc
  replace hb : b.val = (n.val * 23 + 7) / 8 := hb
  step as ⟨r, hr⟩
  rw [hr, hb, hc, hn]

/-- The members other than j. -/
theorem others_spec (a : At) (j : Usize) (hj : j.val < 32) {β : Type} (k : alloc.vec.Vec Usize → Result β) (P : β → Prop)
    (h : ∀ v : alloc.vec.Vec Usize, nats v.val = (siteIn a).others j.val → k v ⦃ P ⦄) : (do
      let i ← Array.index_usize a.panels 1#usize
      let i1 ← 1#u32 <<< j
      let i2 ← lift (~~~ i1)
      let i3 ← lift (i &&& i2)
      let others ← seed_engine.program.members i3
      k others) ⦃ P ⦄ := by
  rw [aget _ _ (by simp), bind_tc_ok]
  refine spec_bind (one_shl j hj) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Frazil.Proof.rising_spec _) fun v hv => h v (hv.trans ?_)
  rw [Site.others, site_members, (Frazil.Proof.rising_nodup _).erase_eq_filter, rising, rising, List.filter_filter]
  refine List.filter_congr fun l hl => ?_
  have hl := List.mem_range.1 hl
  have : (~~~b).val.testBit l = !b.val.testBit l := by
    show (~~~b.bv).getLsbD l = !b.bv.getLsbD l
    simp [hl]
  rw [UScalar.val_and, Nat.testBit_and, this, hb, Nat.testBit_two_pow, Bool.and_comm]
  by_cases c : j.val = l <;> simp [c, Ne.symm]
theorem others_mem {x : Site} {j l : ℕ} (h : l ∈ x.others j) : l ≠ j ∧ l ∈ rising x.members :=
  ((Frazil.Proof.rising_nodup _).mem_erase_iff).1 h
theorem others_le (x : Site) (j : ℕ) : (x.others j).length ≤ 32 := List.length_erase_le.trans (Frazil.Proof.rising_le _)

theorem keys_of_spec (W : Words64) (a : At) (ha : a.index.val < 128) (j : Usize) (hj : j.val < 32) :
    At.keys_of a j ⦃ r => r.val.map wish = (siteIn a).keysOf j.val ⦄ := by
  have big := usize_big
  unfold At.keys_of
  refine others_spec a j hj _ _ fun v hv => ?_
  have lv : v.val.length ≤ 32 := by rw [← nats_length, hv]; exact others_le ..
  refine spec_bind (keys_spec W a.index j j (by omega) hj hj).1 fun n hn => spec_bind (one_shl j hj) fun b hb => ?_
  step as ⟨o, ho⟩
  unfold At.keys_of_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Want) => r.val.length = k + 1 ∧
    r.val.map wish ++ ((nats v.val).drop k).map ((siteIn a).term j.val) = (siteIn a).keysOf j.val) _ _ _ _ (by simp)
    ⟨by simp [ho], by simp [ho, Site.keysOf, hv, wish, Site.noise, hn, hb, siteIn]⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨ne, mem⟩ := others_mem (hv ▸ at_mem hi)
    have lt := rising_32 mem
    rw [drop_at hi] at h2
    simp only [At.keys_of_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget v i hi]
    generalize v.val[i.val]! = l at *
    refine spec_bind (Pₘ := fun z : Usize × Usize => z.1.val = min j.val l.val ∧ z.2.val = max j.val l.val) ?_ fun ⟨s, t⟩ ⟨hs, ht⟩ => ?_
    · split <;> rw [spec_ok] <;> dsimp only <;> scalar_tac
    dsimp only at hs ht
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (keys_spec W a.index s t (by omega) (by omega) (by omega)).2 fun c hc => ?_
    refine spec_bind (one_shl s (by omega)) fun x hx => spec_bind (one_shl t (by omega)) fun y hy => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', h1], ?_⟩
    rw [← h2, hr', List.map_append, List.append_assoc, List.map_singleton, List.map_cons, List.singleton_append, wish, Site.term]
    dsimp only
    rw [or_pow hx hy (by omega), hc, hs, ht, show 2 ^ min j.val l.val + 2 ^ max j.val l.val = 2 ^ j.val + 2 ^ l.val by
      rcases le_total j.val l.val with c | c <;> simp [c, Nat.add_comm]]
    rfl
  · rintro it it' r nx ⟨-, h⟩
    simp only [At.keys_of_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_len_val, ← nats_length, List.drop_length] at h
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem pairs_spec (W : Words64) (a : At) (ha : a.index.val < 128) (v : Slice Usize) {U : ℕ} (hv : nats v.val = rising U) (i : Usize)
    (hi : i.val < v.val.length) (out : alloc.vec.Vec Want) (ho : out.val.length ≤ 2 ^ 20) : At.pairs a v i out ⦃ r => r.val.length ≤ out.val.length + 32 ∧
      r.val.map wish = out.val.map wish ++ ((nats v.val).drop (i.val + 1)).map ((siteIn a).term (v.val[i.val]!).val) ⦄ := by
  have big := usize_big
  have lv : v.val.length ≤ 32 := by rw [← nats_length, hv]; exact Frazil.Proof.rising_le _
  have li := rising_32 (hv ▸ at_mem hi)
  unfold At.pairs At.pairs_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec Want) => i.val < k ∧ r.val.length ≤ out.val.length + k ∧
    r.val.map wish ++ ((nats v.val).drop k).map ((siteIn a).term (v.val[i.val]!).val) =
      out.val.map wish ++ ((nats v.val).drop (i.val + 1)).map ((siteIn a).term (v.val[i.val]!).val)) _ _ _ _ (by simp; omega)
    ⟨by omega, by omega, by rw [hn]⟩ ?_ ?_
  · rintro k it it' r hk nx ⟨h0, h1, h2⟩
    have hk : k.val < v.val.length := by simpa using hk
    have lk := rising_32 (hv ▸ at_mem hk)
    have lt : (v.val[i.val]!).val < (v.val[k.val]!).val := by
      have := List.pairwise_iff_getElem.1 (hv ▸ Frazil.Proof.rising_sorted U) i.val k.val (by simpa using hi) (by simpa using hk) h0
      rwa [← getElem!_pos, ← getElem!_pos, nats_at, nats_at] at this
    rw [drop_at hk] at h2
    simp only [At.pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget v i hi, sget v k hk]
    generalize v.val[i.val]! = s, v.val[k.val]! = t at *
    refine spec_bind (keys_spec W a.index s t (by omega) li lk).2 fun c hc => ?_
    refine spec_bind (one_shl s li) fun x hx => spec_bind (one_shl t lk) fun y hy => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, by simp [hr']; omega, ?_⟩
    rw [← h2, hr', List.map_append, List.append_assoc, List.map_singleton, List.map_cons, List.singleton_append, wish, Site.term]
    dsimp only
    rw [or_pow hx hy lt, hc, min_eq_left lt.le, max_eq_right lt.le]
    rfl
  · rintro it it' r nx ⟨-, h1, h⟩
    simp only [At.pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show v.len.val = (nats v.val).length by simp] at h h1
    exact (spec_ok _).2 ⟨_, rfl, by rw [nats_length] at h1; omega, by simpa using h⟩

theorem all_keys_spec (W : Words64) (a : At) (ha : a.index.val < 128) : At.keys a ⦃ r => r.val.map wish = (siteIn a).keys ⦄ := by
  have big := usize_big
  unfold At.keys
  rw [aget _ _ (by simp), bind_tc_ok]
  refine spec_bind (Frazil.Proof.rising_spec _) fun v hv => ?_
  rw [← site_members] at hv
  have lv : v.val.length ≤ 32 := by rw [← nats_length, hv]; exact Frazil.Proof.rising_le _
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Want => r.val.map wish = (nats v.val).map (siteIn a).noise) ?_ fun o ho => ?_
  · unfold At.keys_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec Want) => r.val.length = k ∧
      r.val.map wish ++ ((nats v.val).drop k).map (siteIn a).noise = (nats v.val).map (siteIn a).noise) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' r hi nx ⟨h1, h2⟩
      have hi : i.val < v.val.length := by simpa using hi
      have li := rising_32 (hv ▸ at_mem hi)
      rw [drop_at hi] at h2
      simp only [At.keys_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget v i hi]
      refine spec_bind (keys_spec W a.index _ _ (by omega) li li).1 fun c hc => spec_bind (one_shl _ li) fun x hx => ?_
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, by simp [hr', h1], ?_⟩
      rw [← h2, hr', List.map_append, List.append_assoc, List.map_singleton, List.map_cons, List.singleton_append, wish, Site.noise]
      dsimp only
      rw [hx, hc]; rfl
    · rintro it it' r nx ⟨-, h⟩
      simp only [At.keys_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [vec_len_val, ← nats_length, List.drop_length] at h
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  have lo : o.val.length = v.val.length := by simpa using congrArg List.length ho
  unfold At.keys_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec Want) => r.val.length ≤ 32 + 32 * k ∧
    r.val.map wish ++ (pairsOf ((nats v.val).drop k)).map (fun e => (siteIn a).term e.1 e.2) = (siteIn a).keys) _ _ _ _ (by simp)
    ⟨by omega, by rw [ho, Site.keys, hv]; rfl⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [At.keys_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (pairs_spec W a ha v.deref (by rw [deref_val, hv]) i (by rwa [deref_val]) r (by omega)) fun r' ⟨l, e⟩ =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [← h2, e, drop_at hi, pairsOf, List.map_append, List.map_map, List.append_assoc, deref_val]; rfl
  · rintro it it' r nx ⟨-, h⟩
    simp only [At.keys_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_len_val, ← nats_length, List.drop_length] at h
    exact (spec_ok _).2 ⟨_, rfl, by simpa [pairsOf] using h⟩

theorem sites : Sites := by
  intro W g _ hp
  refine ⟨fun s y hs hy => ?_, fun a ha => ⟨all_keys_spec W a ha.numbers.2.1, fun j hj => ⟨bytes_spec W hp a j hj,
    keys_of_spec W a ha.numbers.2.1 j hj, fun part h => ⟨spec_mono (sends_spec a part j h hj) fun _ e => by rw [e], places_spec a part j h hj⟩⟩⟩⟩
  obtain ⟨-, s0, s1, -, h⟩ := ((sources_holds W).2.2.2 g hp).2.2 s hs
  obtain ⟨slot, panel, sub⟩ := h y (by omega)
  obtain ⟨p0, c0, -⟩ := panel 0#usize (by simp)
  obtain ⟨p1, c1, i1⟩ := panel 1#usize (by simp)
  refine ⟨?_, ⟨c0, c1, ?_, sub⟩, by simp [siteOf], hy, (Nat.mod_lt _ s0).trans_le s1⟩
  · unfold At.new
    exact spec_bind p0 fun u hu => spec_bind p1 fun v hv => spec_bind slot fun z hz => (spec_ok _).2 (by
      simp only [siteIn, siteOf, hz]; exact congrArg₂ (Site.mk _ _ _) hu hv)
  · exact (i1.ge.trans Nat.and_le_right).trans_lt hs.crew.1

end Refine.FrazilRobust.Proof.Values
