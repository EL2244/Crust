import Refine.SeedEngine.Proof.Keys.Store.Read
/-! # The stored form of keys -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

theorem stores : Stores := fun W => ⟨fun k h => ⟨Store.encode_spec W k h, Store.stored_bytes_spec W k h, Store.digest_spec W k h, rfl⟩,
  fun _ _ => Store.stored_inj, Store.decode_spec W⟩
theorem Store.beside_spec (W : Words64) {on on'} (k k' : keys.Keys) (h : FitBy on k) (h' : FitBy on' k') :
    keys.Keys.beside k k' ⦃ r => (r = true ↔ k.terms = k'.terms ∧ k.me = k'.me ∧ k.pairs = k'.pairs) ⦄ := by
  have big := usize_max W
  have n := h.valid.2.2.1
  have n' := h'.valid.2.2.1
  unfold keys.Keys.beside
  rw [Store.terms_eq, bind_tc_ok]
  by_cases a : k.terms = k'.terms
  swap
  · simp [a]
  by_cases b : k.me = k'.me
  swap
  · simp [a, b]
  simp only [a, b, decide_true, if_true, bind_tc_ok, true_and]
  step with Store.flattened k.pairs.deref (by rw [deref_val, h.pairs]; omega) as ⟨s, hs⟩
  step with Store.flattened k'.pairs.deref (by rw [deref_val, h'.pairs]; omega) as ⟨u, hu⟩
  step as ⟨r, hr⟩
  rw [hr, hs, hu, deref_val, deref_val]
  exact ⟨fun e => alloc.vec.Vec.ext _ _ (Store.flat_inj e), fun e => by rw [e]⟩
theorem storesOn : StoresOn := fun W => ⟨Store.fit_iff, fun F K => ⟨fun k h => ⟨Store.encode_spec' W k h, Store.stored_bytes_spec' W k h,
  Store.digest_spec' W k h⟩, fun _ _ => Store.stored_inj', fun b => Store.stored_spec W (some F) (by simpa using K) b⟩,
  fun _ k h => ⟨(spec_ok _).2 (by rw [deref_val, h.tag.1]), rfl, (spec_ok _).2 (deref_val _), fun _ k' h' => Store.beside_spec W k k' h h'⟩⟩

namespace Store
open Classical
theorem listed_spec (l : Slice Id) (a : Id) : keys.listed l a ⦃ r => (r = true ↔ a ∈ l.val) ⦄ := by
  unfold keys.listed keys.listed_loop
  refine index_loop _ (fun k (x : Bool) => x = true ↔ a ∈ l.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [keys.listed_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    rw [array_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, ← h, ← hy, Bool.or_eq_true, decide_eq_true_eq, List.mem_singleton, eq_comm (a := y)]
  · intro it it' x e h
    simp only [keys.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem taken_spec (W : Words64) (on) (kin : ∀ F ∈ on, Kin.Ok F) (t j dealer) (held : Slice Id) (b : Slice U8) :
    keys.taken (t, on) j dealer held b ⦃ TakenBy on t j dealer held.val (bytes b.val) ⦄ := by
  unfold keys.taken
  dsimp only
  step with whole_spec "seed-engine/dealt-string" (by constructor <;> decide +kernel) b as ⟨o, ho⟩
  rcases o with _ | n
  · refine (spec_ok _).2 ?_
    rw [TakenBy, if_neg fun ⟨k, h⟩ => ho ⟨_, h.2.2.symm⟩]
  obtain ⟨hn, whole⟩ := ho
  step as ⟨s, hs⟩
  have cut : bytes s.val = (bytes b.val).take n.val := by rw [hs, ← bytes_take]; simp [List.slice]
  rw [← cut] at whole
  have torn : ∀ k, sentForm k = bytes b.val → laidOut k (bytes k.salt.val) = bytes s.val := fun k e => ended_inj (e.trans whole)
  step with read_spec W on kin s as ⟨r, hr⟩
  rcases r with k | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (spec_ok _).2 ?_
    rw [TakenBy, if_neg fun ⟨k, h⟩ => hr.2 ⟨k, _, h.1, torn k h.2.2⟩]
    exact hr.1
  obtain ⟨F, -, laid⟩ := hr
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (dealt_name_spec dealer k.«name» k.terms F.valid k.tag.digest.deref)
  rw [deref_val] at ha
  have mine : SentAs on dealer (bytes b.val) { k with «name» := a, origin := .Dealt dealer, salt := k.«name» } :=
    ⟨FitBy.renamed F ha, rfl, (congrArg (ended _) laid).trans whole.symm⟩
  have sole : ∀ k', SentAs on dealer (bytes b.val) k' → k' = { k with «name» := a, origin := .Dealt dealer, salt := k.«name» } := by
    rintro k' ⟨h, o, e⟩
    obtain ⟨n, e'⟩ := laid_inj F h (laid.trans (torn k' e).symm)
    have nf := h.named
    rw [NameFits, o] at nf
    dsimp only at nf
    have t1 : k'.terms = k.terms := by rw [e']
    have t2 : k'.tag = k.tag := by rw [e']
    rw [t1, t2, ← n, ← ha] at nf
    rw [e', o, ← n, Aeneas.Std.Array.ext _ _ (bytes_injective nf)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    keys.Terms.Insts.CoreCmpPartialEqTerms, terms_eq]
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [TakenBy, if_pos ⟨_, mine⟩]
    intro k' h
    rw [sole k' h, if_neg fun d => by simp [show k.terms = t from d.1, show k.me = j from d.2] at c]
  rename_i c
  have c : k.terms = t ∧ k.me = j := by simpa [UScalar.eq_equiv] using c
  obtain ⟨rfl, rfl⟩ := c
  rw [ea, bind_tc_ok]
  step with listed_spec held a as ⟨x, hx⟩
  split
  · refine (spec_ok _).2 ?_
    rw [TakenBy, if_pos ⟨_, mine⟩]
    intro k' h
    rw [sole k' h, if_pos ⟨rfl, rfl⟩]
    exact ⟨rfl, hx.1 ‹_›⟩
  · exact (spec_ok _).2 ⟨mine, rfl, rfl, mt hx.2 ‹_›⟩
theorem string_spec (W : Words64) {on} (k : keys.Keys) (h : FitBy on k) :
    keys.Keys.string k ⦃ r => bytes r.val.val = sentForm k ⦄ := by
  have := usize_max W
  have := sizes' h
  unfold keys.Keys.string
  step with written_spec W k k.salt h as ⟨a, ha⟩
  have la := laid_length h k.salt
  rw [← ha, bytes_length] at la
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with end_spec "seed-engine/dealt-string" (by constructor <;> decide +kernel) a.val (by omega) as ⟨b, hb⟩
  rw [hb, ha, sentForm]
end Store
theorem hands : Hands := fun W => ⟨fun on k h => by
    unfold keys.Keys.sent
    rw [Store.origin_eq, bind_tc_ok]
    by_cases c : k.origin = .Run
    · simp [c]
    · rw [if_neg (by simpa using c), if_neg c]
      simp only [sealed.Keys.sealed, h.plain, bind_tc_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
      step with Store.string_spec W k h as ⟨z, hz⟩
      rw [Option.map_some, hz],
  fun t j dealer held b => ⟨Store.taken_spec W none (by simp) t j dealer held b,
    fun F K => Store.taken_spec W (some F) (by simpa using K) t j dealer held b⟩⟩

end Refine.SeedEngine.Proof
