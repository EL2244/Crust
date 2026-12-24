import Refine.Glaze.Proof.Prove
import Refine.Glaze.Proof.Keeps
import Refine.Glaze.Proof.Start
import Refine.Glaze.Proof.PoolSteps
import Refine.Glaze.Proof.Commit
import Refine.Glaze.Proof.Score
import Refine.Glaze.Proof.Answer
/-! # All calls of a signer -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open PoolSteps

/-- What holds of each signer that calls reach. -/
structure Stands (g : session.Group) (K : session.Key) (O : Outside) (ρ : Ranges) (s : session.Signer) : Prop where
  group : s.group = ⟨g⟩
  key : s.key = K
  words : Words s
  good : Good O (setting g) (keyOf K) ρ (signerOf s)

/-- The call gave the reply and the state of the specification, and kept the group and the key. -/
def Moved (s : session.Signer) (r : Except Abort Bytes × session.Signer) (y : Except Abort Bytes × Signer) : Prop :=
  r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Words r.2 ∧ r.2.group = s.group ∧ r.2.key = s.key

/-- A call that hands its work to the pool. -/
theorem on_pool {α : Type} {g K O ρ s} (h : Stands g K O ρ s) (f : α → Bytes) (F : Pool → Step Pool Bytes)
    (x : Result (core.result.Result α session.Abort × session.Signer))
    (y : session.Pool → Result (core.result.Result α session.Abort × session.Pool))
    (e0 : s.pool = none → x = ok (.Err .Coordinator, s))
    (e1 : ∀ p, s.pool = some p → x = (do let (r, p1) ← y p; ok (r, { s with pool := some p1 })))
    (hy : ∀ p, Held g K O ρ p → Runs (y p) (F (poolOf p)) (Gave f)) :
    Runs (do let (r, s') ← x; pure (outcome f r, s')) ((signerOf s).onPool F) (Moved s) := by
  unfold Signer.onPool
  rcases hp : s.pool with _ | p
  · rw [e0 hp, show (signerOf s).pool = none by simp [signerOf, hp]]
    simp only [bind_tc_ok]
    exact Runs.ok ⟨rfl, rfl, h.words, rfl, rfl⟩
  · have e : (signerOf s).pool = some (poolOf p) := by simp [signerOf, hp]
    rw [e1 p hp, e, bind_assoc]
    refine (hy p ⟨h.good _ e, h.words.2 p hp⟩).map ?_
    rintro ⟨r, p1⟩ ⟨r', p'⟩ - ⟨e1, e2, w⟩
    dsimp only at e1 e2 w
    subst e1 e2
    simp only [uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, ⟨h.words.1, by rintro _ ⟨rfl⟩; exact w⟩, rfl, rfl⟩

theorem ready_moved [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Stands g K O ρ s) (m : Slice U8) (hm : m.length < 2 ^ 32) :
    (Ask.ready m).run s ⦃ r => Moved s r ((signerOf s).ready O (bytes m.val)) ⦄ := by
  simp only [Ask.run]
  unfold session.Signer.pool_ready Signer.ready
  rcases hp : s.pool with _ | p
  · rw [show (signerOf s).pool = none by simp [signerOf, hp]]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, by simp [signerOf, hp], ⟨h.words.1, nofun⟩, rfl, rfl⟩
  · have e : (signerOf s).pool = some (poolOf p) := by simp [signerOf, hp]
    obtain ⟨⟨r, p1⟩, er, w, hr⟩ := spec_imp_exists (ready_spec S ⟨h.good _ e, h.words.2 p hp⟩ m hm)
    have w' : Words { s with pool := some p1 } := ⟨h.words.1, by rintro _ ⟨rfl⟩; exact w⟩
    rw [e]
    simp only [er, bind_tc_ok, uncurry_apply_pair]
    revert hr
    rcases (poolOf p).opened O (bytes m.val) with a | ⟨t, sum⟩
    · rintro ⟨e1, e2⟩
      rcases r with _ | b
      · cases e1
      · simp only [branch_err, residual_err, bind_tc_ok]
        exact (spec_ok _).2 ⟨by cases e1; rfl, by simp [signerOf, hp, e2], w', rfl, rfl⟩
    · dsimp only
      split
      · rintro ⟨rfl, e2⟩
        simp only [branch_ok, bind_tc_ok, ↓reduceIte]
        exact (spec_ok _).2 ⟨rfl, by simp [signerOf, e2], w', rfl, rfl⟩
      · rintro rfl
        simp only [branch_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        exact (spec_ok _).2 ⟨rfl, rfl, ⟨h.words.1, nofun⟩, rfl, rfl⟩

theorem ask_moved [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Stands g K O ρ s) (a : Ask) (ha : a.Ok) :
    Runs (a.run s) ((signerOf s).step O (setting g) (keyOf K) a.call) (Moved s) := by
  have hg := h.group
  have hK := h.key
  have arc : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global s.group = ok g := by rw [hg]; rfl
  cases a with
  | takeCoins c =>
    simp only [Ask.run, session.Signer.take_coins, bind_tc_ok]
    exact Runs.ok ⟨rfl, rfl, ⟨by rintro _ ⟨rfl⟩; exact ha, h.words.2⟩, rfl, rfl⟩
  | retire b =>
    exact on_pool h _ _ _ (·.retire g b) (fun e => by simp only [session.Signer.retire, e])
      (fun p e => by simp only [session.Signer.retire, e, arc, bind_tc_ok]) fun p hp => retire_runs S hp b
  | start m x =>
    simp only [Ask.run, Ask.call, Signer.step]
    rw [← Option.map_id_apply (x := Signer.start ..)]
    exact (start_runs S s hg hK h.words m ha x).map fun ⟨r, s'⟩ _ _ h => (spec_ok _).2 h
  | echo m =>
    exact on_pool h _ _ _ (·.echo m) (fun e => by simp only [session.Signer.pool_echo, e])
      (fun p e => by simp only [session.Signer.pool_echo, e]) fun p hp => echo_runs S hp m ha
  | toss m =>
    exact on_pool h _ _ _ (session.Pool.impl.toss · g m) (fun e => by simp only [session.Signer.pool_toss, e])
      (fun p e => by simp only [session.Signer.pool_toss, e, arc, bind_tc_ok]) fun p hp => toss_runs S hp m ha
  | link m =>
    exact on_pool h _ _ _ (·.open_links m) (fun e => by simp only [session.Signer.pool_link, e])
      (fun p e => by simp only [session.Signer.pool_link, e]) fun p hp => open_links_runs S hp m ha
  | check m x =>
    exact on_pool h _ _ _ (·.check K m x) (fun e => by simp only [session.Signer.pool_check_on, e])
      (fun p e => by simp only [session.Signer.pool_check_on, e, hK]) fun p hp => check_runs S hp m ha x
  | settle m =>
    exact on_pool h _ _ _ (·.settle m) (fun e => by simp only [session.Signer.pool_settle, e])
      (fun p e => by simp only [session.Signer.pool_settle, e]) fun p hp => settle_runs S hp m ha
  | ready m => exact Runs.some (ready_moved S h m ha)
  | commit m x =>
    exact on_pool h _ _ _ (·.commit g K m x) (fun e => by simp only [session.Signer.commit_on, e])
      (fun p e => by simp only [session.Signer.commit_on, e, arc, bind_tc_ok, hK]) fun p hp => commit_runs S hp m ha x
  | reveal m x =>
    exact on_pool h _ _ _ (·.reveal g m x) (fun e => by simp only [session.Signer.reveal, e])
      (fun p e => by simp only [session.Signer.reveal, e, arc, bind_tc_ok]) fun p hp => reveal_runs S hp m ha x
  | score m x =>
    exact on_pool h _ _ _ (·.score g K 0#i64 m x) (fun e => by simp only [session.Signer.score_on, session.Signer.shift, e, bind_tc_ok])
      (fun p e => by simp only [session.Signer.score_on, session.Signer.shift, e, arc, bind_tc_ok, hK])
      fun p hp => score_runs S hp m ha x
  | prove m x =>
    exact on_pool h _ _ _ (·.prove g K 0#i64 m x) (fun e => by simp only [session.Signer.prove_on, session.Signer.shift, e, bind_tc_ok])
      (fun p e => by simp only [session.Signer.prove_on, session.Signer.shift, e, arc, bind_tc_ok, hK])
      fun p hp => prove_runs S hp m ha x
  | answer m =>
    exact on_pool h _ _ _ (·.answer g K m) (fun e => by simp only [session.Signer.answer, e])
      (fun p e => by simp only [session.Signer.answer, e, arc, bind_tc_ok, hK]) fun p hp => answer_runs S hp m ha

theorem ask_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Stands g K O ρ s) (a : Ask) (ha : a.Ok) :
    Runs (a.run s) ((signerOf s).step O (setting g) (keyOf K) a.call)
      fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2 ∧ Stands g K O ρ r.2 := by
  refine (ask_moved S h a ha).mono ?_
  rintro ⟨r, s'⟩ ⟨r', σ'⟩ e ⟨e1, e2, w, e3, e4⟩
  have hc : a.call.Short := by cases a <;> first | trivial | simpa [Ask.call, Call.Short, Ask.Ok] using ha
  exact ⟨e1, e2, e3.trans h.group, e4.trans h.key, w, e2 ▸ Good.step S.shaped h.good hc e⟩
theorem Stands.took [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Stands g K O ρ s) {a : Ask} (ha : a.Ok) {r s'}
    (e : a.run s = .ok (r, s')) :
    (signerOf s).step O (setting g) (keyOf K) a.call = some (r, signerOf s') ∧ Stands g K O ρ s' := by
  have := (ask_runs S h a ha).dspec
  rw [e, dspec_ok] at this
  obtain ⟨⟨r', σ'⟩, e', rfl, rfl, h'⟩ := this
  exact ⟨e', h'⟩
theorem Reached.stands [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Reached g K s) : Stands g K O ρ s := by
  induction h with
  | new e =>
    have : session.Signer.new ⟨g⟩ K ⦃ s => Stands g K O ρ s ⦄ := (spec_ok _).2 ⟨rfl, rfl, ⟨nofun, nofun⟩, nofun⟩
    rwa [e, spec_ok] at this
  | step _ ha e ih => exact (ih.took S ha e).2
/-- A call that returned took the step of the specification. -/
theorem Reached.took [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (h : Reached g K s) {a : Ask} (ha : a.Ok) {r s'}
    (e : a.run s = .ok (r, s')) : (signerOf s).step O (setting g) (keyOf K) a.call = some (r, signerOf s') :=
  ((h.stands S).took S ha e).1
theorem refines : Refines := fun _ _ _ _ S =>
  ⟨(spec_ok _).2 rfl, fun _ h a ha => (ask_runs S (h.stands S) a ha).mono fun _ _ _ h => ⟨h.1, h.2.1⟩⟩

end Refine.Glaze
