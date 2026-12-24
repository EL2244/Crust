import Refine.LargeEngine.Proof.Run.Start.Deal
import Refine.LargeEngine.Proof.Run.Start.Choose
import Refine.LargeEngine.Proof.Run.Stages
/-! The start of a run. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false

/-! ## Values, refusals and dry streams -/
section
variable {α β : Type}
theorem need_run (c : Prop) (e : Abort) (f : Unit → Try α) : (need c e >>= f).run = if c then (f ()).run else some (.error e) := by
  unfold need; split <;> rfl
theorem bind_run (x : Try α) (f : α → Try β) : (x >>= f).run = x.run.bind fun y => match y with
    | .ok a => (f a).run
    | .error e => some (.error e) := by rcases x with _ | _ | _ <;> rfl
theorem drawn_run (x : Option α) (f : α → Try β) : (drawn x >>= f).run = x.bind fun a => (f a).run := by cases x <;> rfl
end

theorem start_ready {k : Keys} {P : Plan} (hP : Formed P) (hme : k.me.val < P.terms.n.val) {G : List Vector} {D : List (List Vector)}
    {C : List Vector} {rid : Bytes} (hr : rid.length = 64) [Fact Words64]
    (hG : List.Forall₂ (fun i v => Sized v (nodeAt P i).ring (coords (nodeAt P i).ring) (nodeAt P i).count.val) (givenAt P) G)
    (hD : PoolsSized P P.pools.val.length D) (hC : List.Forall₂ (HasPoints P) (chosenAt P) C) :
    Party.Ready ⟨P, k.me.val, storedOf k, (List.range P.nodes.val.length).map fun i =>
      if i ∈ givenAt P then G.getD ((givenAt P).idxOf i) none else none, D ++ [C], rid, 1, zeros 32, none, [], []⟩ := by
  have last := hP.last
  have : P.last.val + 5 ≤ rounds P := by unfold rounds; omega
  refine ⟨⟨hP, hme, le_rfl, by simp⟩, ⟨hr, by simp [zeros]⟩, ⟨by simp, fun i hi => ?_⟩, fun _ => ⟨by simp [hD.1], fun j hj => ?_, ?_⟩,
    by simp, by simp [Light], fun h => ?_⟩
  · have hi' : i < P.nodes.val.length := by simpa using hi
    dsimp only
    by_cases c : i ∈ givenAt P
    · have lt := List.idxOf_lt_length_of_mem c
      have := forall₂_at hG lt none
      rw [List.getElem_idxOf] at this
      refine .inr ?_
      rw [StandsAt, List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, if_pos c]
      exact this
    · refine .inl ⟨by rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, if_neg c], fun h => c ?_⟩
      simp [givenAt, hi', h.2]
  · dsimp only at hj ⊢
    rw [List.getD_append _ _ _ _ (hD.1 ▸ hj)]; exact hD.2 j hj
  · dsimp only
    rw [List.getD_append_right _ _ _ _ hD.1.le, hD.1, Nat.sub_self]; exact hC
  · have := stage_last.1 h
    dsimp only at this
    omega

theorem refused_eq [Fact Words64] (k : Keys) (P : Plan) (q : Request) (salt : Salt) (given chosen : alloc.vec.Vec base.Data)
    (fresh : Array U8 32#usize) (hk : Fit k) (hP : Formed P)
    (h : ¬ (Names k P.terms q salt ∧ Admitted P given.val chosen.val ∧ (P.groups → k.groups.val ≠ []) ∧ ¬ Unfilled (bytes fresh.val))) :
    run.Run.start k P q salt (given, chosen) fresh = ok (.Err .Order) := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (names_spec k P.terms q salt hk)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (admits_spec P hP given.deref chosen.deref)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Calls.Keys.has_groups_spec k)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Pairs.blank_array fresh)
  rw [deref_val, deref_val] at hb
  rw [← ha, ← hb, ← hc, ← hz] at h
  obtain ⟨t, n, s, p, l, T, g, v⟩ := P
  unfold run.Run.start run.Run.begin
  dsimp only at ea eb h
  cases g <;> simp only [uncurry_apply_pair, lift, ec, ea, eb, ez, bind_tc_ok, Bool.false_eq_true, if_false, if_true] <;>
    cases a <;> cases b <;> cases c <;> cases z <;> simp at h ⊢

theorem _root_.Refine.LargeEngine.starts_holds : Starts := by
  intro W k P q salt given chosen fresh hk hP hq
  have : Fact Words64 := ⟨W⟩
  refine ⟨fun G C hG hC y hy => ?_, fun h => refused_eq k P q salt given chosen fresh hk hP fun c => h c.2.1.read⟩
  rw [Party.start, need_run, ← admitted_iff hG hC] at hy
  split at hy
  swap
  · cases hy
    rw [refused_eq k P q salt given chosen fresh hk hP ‹_›]
    simp [Matches]
  rename_i h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [drawn_run, Option.bind_eq_some_iff] at hy
  obtain ⟨a, ha, b, hb, hy⟩ := hy
  cases hy
  obtain ⟨_, e1, rfl⟩ := spec_imp_exists (spec_mono (names_spec k P.terms q salt hk) fun _ h => h.2 h1)
  obtain ⟨_, e2, rfl⟩ := spec_imp_exists (spec_mono (admits_spec P hP given.deref chosen.deref) fun _ h =>
    h.2 (by rwa [deref_val, deref_val]))
  have served : (if P.groups = true then (do let b ← Keys.has_groups k; ok (true, b)) else ok (false, true)) = ok (P.groups, true) := by
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Calls.Keys.has_groups_spec k)
    cases e : P.groups
    · simp
    · simp [ec, hc.2 (h3 e)]
  obtain ⟨_, e3, rfl⟩ := spec_imp_exists (spec_mono (Pairs.blank_array fresh) fun b h => Bool.eq_false_iff.2 (mt h.1 h4))
  have um := Calls.wide
  have small := hP.terms.small
  have := hP.mass
  have := Build.pools_le P
  have hme : k.me.val < P.terms.n.val := h1.1 ▸ hk.me
  have su := (admitted_iff hG hC).1 h2
  have tf := tapsFor_fit hk h1.1 (ridOf q P) (bytes fresh.val)
  unfold run.Run.start run.Run.begin
  simp only [uncurry_apply_pair, served, lift, bind_tc_ok, e1, e2, e3, if_true, Bool.false_eq_true, if_false]
  step with Calls.Request.name_spec q P hq (by rw [h1.2.2.2.2.1]; omega) hP as ⟨rid, er⟩
  step as ⟨t, ht⟩
  step with Calls.macs.put_macs_spec k macs.JOIN rid (alloc.vec.Vec.new U8) 0#u64 hk (by simp) as ⟨out, eo⟩
  step with stored_spec k hk as ⟨z, ez⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with streams_spec k P rid fresh z.val.deref hk h1.1 (by rwa [deref_val]) as ⟨st, hs⟩
  rw [er] at eo hs
  step with deal_all_spec P hP k.me hme rid st _ t 0#u64 hs tf.1 tf.2 ht (y := a) (by rw [er]; exact ha) as ⟨D, st', t', d1, d2, d3, d4, d5, d6⟩
  step with choose_all_spec P hP k.me hme st' _ chosen.deref C t' _ d2 d6 (by rwa [deref_val]) su.2 d3 d5 hb as ⟨v, _, t'', c1, c2, c3, c4⟩
  have lD := d1.length_eq.trans d4.1
  step as ⟨D', eD⟩
  step with placed_spec P given G hG su.1.length_eq as ⟨pts, hp⟩
  have lo : out.val.length < 2 ^ 60 := by
    have := congrArg List.length eo
    rw [bytes_length, List.length_append, macsTo, Pairs.flat_length (f := macOn k _ _ _) (n := 32) fun _ _ => Pairs.short_length .., Pairs.others_length, h1.1] at this
    simp at this
    split at this <;> omega
  step with Calls.Text.end_spec t'' _ c2 out (by rw [List.length_append]; omega) lo as ⟨out', eo'⟩
  step with (handed_holds.1 P.terms).2 as ⟨u, u1, u2⟩
  refine ⟨⟨⟨rfl, rfl, ez, rfl, rfl⟩, ⟨er, Pairs.zero_bytes _⟩, hp, eD ▸ forall₂_snoc d1 c1, ⟨u2, by simp [u1]⟩, trivial, .nil, .nil⟩,
    start_ready hP hme (Pairs.digest_length ..) su.1 d4 c3, ?_⟩
  rw [eo', eo, Calls.macs.JOIN_val]; simp

end Refine.LargeEngine.Start
