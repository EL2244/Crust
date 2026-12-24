import Refine.LargeEngine.Proof.List.Open
/-! # The test of a reply -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [W : Fact Words64]

theorem test_inner (sum each : Array U8 32#usize) : list.test_loop0_loop0 ⟨0#usize, 32#usize⟩ sum each ⦃ r =>
    bytes r.val = xorBytes (bytes sum.val) (bytes each.val) ⦄ := by
  unfold list.test_loop0_loop0
  refine index_loop _ (fun i (x : Array U8 32#usize) => Xored i sum.val each.val x.val) _ _ _ _ (by simp) (Xored.zero _ _) ?_ ?_
  · intro i it it' x hi e h
    simp only [list.test_loop0_loop0.body, e, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [hc, Array.set_val_eq]
    exact h.step (by simpa using hi) (by rw [ha, hb, getElem!_pos, getElem!_pos])
  · intro it it' x e h
    simp only [list.test_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.done sum.property each.property⟩
theorem test_sum (k : Keys) (ν : Digest) (w : U64) (all : alloc.vec.Vec (alloc.vec.Vec U8)) (F : ℕ → Bytes) (hk : Fit k)
    (la : all.val.length = k.terms.n.val) (ha : ∀ j < k.terms.n.val, bytes all.val[j]!.val = F j) :
    list.test_loop0 ⟨0#usize, k.terms.n⟩ k.terms k.me k.«name» k.holders k.pairs k.groups ν w (Array.repeat 32#usize 0#u8) all ⦃ r =>
      bytes r.val = xorAll ((others k.terms.n.val k.me.val).map fun j => listMac k (bytes ν.val) j k.me.val (F j)) ⦄ := by
  unfold list.test_loop0
  refine index_loop _ (fun i (x : Array U8 32#usize) =>
    bytes x.val = xorAll ((others i k.me.val).map fun j => listMac k (bytes ν.val) j k.me.val (F j))) _ _ _ _ (by simp) (zero_bytes _) ?_ ?_
  · rintro l it it' x hl e h
    simp only [list.test_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · have c : l.val ≠ k.me.val := by scalar_tac
      step as ⟨v, hv⟩
      step with named_spec as ⟨d, hd⟩
      rw [deref_val, hv, ← getElem!_pos all.val l.val (by omega), ha _ hl] at hd
      step with list_mac_spec k ν l k.me d _ w hk hl hk.me (.inr rfl) hd as ⟨m, hm⟩
      step with test_inner as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, h, hm, others_succ, if_neg c, List.map_append, List.map_singleton, xorAll_snoc]⟩
    · have c : l.val = k.me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rw [h, others_succ, if_pos c, List.append_nil]⟩
  · rintro it it' x e h
    simp only [list.test_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem or_off (b : Bool) (r : Result U64) (w : U64) (h : r ⦃ _ => True ⦄) :
    (if b then ok true else do let i ← r; rule.off w i) ⦃ x => x = b ⦄ := by
  cases b
  · obtain ⟨i, rfl, -⟩ := spec_imp_exists h
    simp [rule.off]
  · simp
theorem take_spec (k : Keys) (ν : Digest) (l : Slice Part) (own : Slice base.Data) (v : List Vector) (reply : Slice U8) (w : U64) (hk : Fit k)
    (ho : AreData own.val v) (hv : Light v) (hl : PartsOk l.val) : list.take k ν (l, own) reply w ⦃ r =>
      Matches (fun a b => AreData a.val b) r (listTaken k (bytes ν.val) l.val v (bytes reply.val)) ⦄ := by
  have := umax; have := hk.me
  unfold list.take list.test listTaken
  dsimp only
  step with shown_spec own v ho hv as ⟨mine, _, hm⟩
  step with bytes_spec k.terms l hk.terms hl as ⟨a, b, _, hb⟩
  rw [bytes_length]
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  have c : reply.val.length = handedBytes l.val + 32 := by scalar_tac
  rw [if_neg (by omega)]
  step as ⟨i, hi⟩
  have hi : i.val = handedBytes l.val := by scalar_tac
  step as ⟨s, hs, ls⟩
  have es : bytes s.val = (bytes reply.val).take (handedBytes l.val) := by rw [hs, hi, ← bytes_take]; simp [List.slice]
  step with open_spec k.terms l s hk.terms hl ((capped_le _ _).trans (by scalar_tac)) as ⟨r, hr⟩
  rw [es] at hr
  generalize openParts k.terms l.val _ = y at hr ⊢
  rcases r with ⟨slots, all⟩ | why <;> rcases y with y | y
  · exact hr.elim
  swap
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, Except.bind] using hr
  swap
  · exact hr.elim
  obtain ⟨h1, h2, h3⟩ := hr
  dsimp only at h1 h2 h3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Except.bind, lift, uncurry_apply_pair]
  step with test_sum k ν w all y.2 hk h2 h3 as ⟨sum, hsum⟩
  step as ⟨x, hx⟩
  step as ⟨b0, hb0⟩
  step with or_off b0 _ w rule.LIST_OWN_spec as ⟨stands, hst⟩
  step as ⟨j, hj⟩
  have hj : j.val = handedBytes l.val := by scalar_tac
  step as ⟨s4, hs4, ls4⟩
  step as ⟨b1, hb1⟩
  step with or_off b1 _ w rule.LIST_MACS_spec as ⟨holds, hho⟩
  have e0 : b0 = true ↔ v.flatMap Vector.bytes = y.2 k.me.val := by
    rw [hb0, deref_val, deref_val, ← hm, ← h3 _ hk.me, bytes_inj, hx, getElem!_pos all.val k.me.val (by omega)]
  have e1 : b1 = true ↔ (bytes reply.val).drop (handedBytes l.val) =
      xorAll ((others k.terms.n.val k.me.val).map fun j => listMac k (bytes ν.val) j k.me.val (y.2 j)) := by
    rw [hb1, to_slice_val, ← hsum, ← bytes_drop, bytes_inj, hs4, hj, eq_comm]
  simp only [hst, hho, ← e0, ← e1]
  cases b0 <;> cases b1 <;> simp [Matches, h1]

end Refine.LargeEngine.Proof.Pairs
