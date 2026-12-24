import Refine.Graupel.Proof.Release
import Refine.Graupel.Witness
import Refine.Graupel.Witness.Rate
import Refine.Graupel.Witness.Verdict
/-! # The crate graupel at a true release: witnesses -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Finset Function
open Deployment (vector Capped commandsOf fixed_map')
open Machine

/-! ## One party up to its last round -/
theorem reach (C : Setting) {s : State C.E} (h : Release.Reached C.p s) (r x str) : Release.Reached C.p (C.step s r x str).2 := by
  have all {α : Type} {p : Code C.E α} {P} (h : Leaves P p) (g) : P (value g str p) := by
    induction p with
    | ret a => exact h
    | draw q k ih => exact ih _ (h _)
    | ask x k ih => exact ih _ (h _)
  exact .step h fun _ u => all u _
theorem told_run (hP : Parties) (C : Setting) (k : key.KeyShare) (t : Task) (seed : Seed) (fit : C.Fit k t) :
    ∃ v₁ st₁ m₁ v₂ st₂ m₂ v₃ st₃ m₃ v₄ b₄ v₅ u₅ f₅ st₅ m₅ v₆ st₆ m₆,
      (vector (taskBytes C.p.handle t) = some v₁ ∧ @party.start C.X _ k C.table v₁.deref (arr 48#usize seed) = .ok (.Ok (st₁, m₁))) ∧
      (vector (bytes v₂.deref.val) = some v₂ ∧ party.CoinCommitted.open_coin st₁ v₂.deref = .ok (.Ok (st₂, m₂))) ∧
      (vector (bytes v₃.deref.val) = some v₃ ∧ @party.CoinOpened.commit_nonces C.X _ _ _ C.I st₂ C.table v₃.deref = .ok (.Ok (st₃, m₃))) ∧
      (vector (bytes v₄.deref.val) = some v₄ ∧ @party.NoncesCommitted.finish C.X _ _ _ C.I st₃ v₄.deref = .ok (.Ok b₄)) ∧
      (vector (requestBytes (dig b₄.id) {0}) = some v₅ ∧ vector (numbers t.signers) = some u₅ ∧ vector (formatted [] []) = some f₅ ∧
        @party.Batch.open_w C.X _ _ _ C.I b₄ v₅.deref ⟨arr 64#usize C.p.handle, u₅, f₅⟩ = .ok (.Ok (st₅, m₅))) ∧
      (vector (bytes v₆.deref.val) = some v₆ ∧
        @party.WOpened.share_statistic C.X _ _ _ C.I st₅ C.table v₆.deref = .ok (.Ok (st₆, m₆))) ∧
      ∃ (s : State C.E) (view live : _), Release.Reached C.p s ∧ s.secrets = C.p ∧ s.run 1 = .told t (dig b₄.id) view live ∧
        C.Told st₆ (s.run 1) (s.batch (dig b₄.id)) ∧ (C.Lucky → (live 0).isSome) ∧ ∀ a, ∀ k ∈ live a, a = 0 ∧
          (∃ id, k.1.block = C.E.eval C.p.table (C.O (.streams id))) ∧ ∃ x, k.2.2 = sampleInBall (C.O (.H x)) := by
  obtain ⟨hk, ht, h1, h2, h3, pass⟩ := fit
  have hS := card_le t.signers
  have hx := t.extra.2
  have hH : t.Has 0 := by show 0 < 7 * (t.extra.val + 1); omega
  let s₀ := first C
  obtain ⟨st₁, m₁, e₁, -, c₁⟩ := start_ok C s₀ 0 hP _ t (arr 48#usize seed) rfl rfl hk ht h1 h2 h3
  generalize fixed 48 (arr 48#usize seed).val = string at c₁
  have y₁ := step_start C s₀ 0 rfl rfl t string
  rw [if_pos ⟨h1, h2, h3⟩] at y₁
  rw [y₁] at c₁
  set tid := C.F.hash (.task C.p.handle t)
  set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .coinOpener ⟨tid, 0, 0⟩)
  set s₁ := s₀.put 0 (.coinCommitted t string tid o (C.O (.coinCommit tid C.p.id o)).1)
  have R₁ : Release.Reached C.p s₁ := by have := reach C (s := s₀) .start 0 (.start t) string; rwa [y₁] at this
  obtain ⟨x₂, st₂, m₂, e₂, b₂, -, c₂⟩ := open_coin_ok C s₁ 0 hP rfl (t := t) (string := string) (tid := tid) (o := o)
    (by simp [s₁]) h1 st₁ (by simpa [s₁] using c₁)
  have l₂ : x₂.length ≤ 2 ^ 31 := by
    rw [Slice.length, ← bytes_length, b₂, row_length, entries_length (on_commitments C t tid o)]; omega
  have y₂ := step_coinCommitments C s₁ 0 rfl (t := t) (string := string) (tid := tid) (o := o)
    (c := (C.O (.coinCommit tid C.p.id o)).1) (by simp [s₁]) (commitments C t tid o)
  rw [if_pos ⟨on_commitments C t tid o, by simp [commitments, openers, h1]⟩] at y₂
  rw [y₂] at c₂
  set s₂ := s₁.put 0 (.coinOpened t string tid o (commitments C t tid o))
  have R₂ : Release.Reached C.p s₂ := by have := reach C R₁ 0 (.coinCommitments (commitments C t tid o)) 0; rwa [y₂] at this
  have r₂ : s₂.run 0 = .coinOpened t string tid o (commitments C t tid o) := by simp [s₂]
  have c₂ : C.Opened st₂ (s₂.run 0) := by simpa [s₂] using c₂
  obtain ⟨x₃, st₃, m₃, kept, e₃, y₃, hk₃, hc₃, c₃⟩ := commit_nonces_ok C s₂ 0 hP rfl h1 r₂ pass (fun _ => rfl) st₂ c₂
  have l₃ : x₃.length ≤ 2 ^ 31 := by
    by_contra h
    simpa [e₃] using ((hP C s₂ 0 rfl).2.2.1 st₂ x₃ _ _ _ _ _ r₂ c₂).2 (by omega)
  have made : ∀ a, ∀ v ∈ kept a, ∃ id, v.1.block = C.E.eval C.p.table (C.O (.streams id)) := fun a v mv => by
    rw [Refine.Graupel.step_coinOpeners C s₂ 0 rfl r₂ (on_commitments C t tid o) _ (on_openers C t o) _ _ rfl rfl] at y₃
    split at y₃
    swap; · simpa [State.put, State.store] using congrFun (congrArg State.run y₃) 0
    have same := congrFun (congrArg State.run y₃) 0
    simp only [State.put, State.store, update_self, Run.bound.injEq] at same
    have := congrFun (congrArg State.batch y₃) (dig st₃.batch)
    simp only [State.store, same, update_self, Option.some.injEq, Batch.committed.injEq, true_and] at this
    simp only [← this, Setting.madeAt, Option.mem_def] at mv
    split at mv
    · cases mv
      exact ⟨_, show (C.commit _ _ _ _ (C.blockOf _ _)).1.block = C.blockOf _ _ by rw [commit_eq]⟩
    · cases mv
  set rid := dig st₃.batch
  set s₃ := (s₂.put 0 (.bound rid)).store rid (.committed t kept)
  have R₃ : Release.Reached C.p s₃ := by have := reach C R₂ 0 (.coinOpeners (openers C t o)) 0; rwa [y₃] at this
  obtain ⟨x₄, b₄, e₄, hid, y₄, c₄⟩ := finish_ok C s₃ 0 hP rfl h1 st₃ (by simp [s₃, rid]) (by simp [s₃, rid]) hk₃ c₃
  have l₄ : x₄.length ≤ 2 ^ 31 := by
    by_contra h
    have : 7 * (t.extra.val + 1) * (64 * #t.signers + 2688) ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by omega)
    simpa [e₄] using ((hP C s₃ 0 rfl).2.2.2.1 st₃ x₄ t kept (by simp [s₃, rid]) (by simp [s₃, rid])
      (by simpa [s₃, rid] using c₃)).2 (by omega)
  have hrid : dig b₄.id = rid := by rw [hid]
  set B := bodies C t rid kept
  set keptR : ByAttempt (Kept C.E) := fun a => (kept a).map (·.1)
  set s₄ := (s₃.put 0 .idle).store rid (.ready t (C.F.hash (.bodies rid B)) B keptR)
  have R₄ : Release.Reached C.p s₄ := by have := reach C R₃ 0 (.bodies B) 0; rwa [y₄] at this
  have hb₄ : s₄.batch (dig b₄.id) = some (.ready t (C.F.hash (.bodies rid B)) B keptR) := by simp [s₄, hrid]
  have r₄ : s₄.run 1 = .idle := by simp [s₄, s₃, s₂, s₁, s₀, first, State.put, State.store]
  have h0 : (kept 0).isSome := (hk₃ 0).2 hH
  obtain ⟨v₅, u₅, f₅, st₅, m₅, hv₅, hu₅, hf₅, e₅, c₅⟩ := opens hP C s₄ 1 rfl b₄ r₄ hb₄ (by rw [hb₄]; exact c₄) 0
    (by simpa [keptR] using h0) (formatted [] []) (by simp [formatted]) (fun e => by simp [formatted] at e)
  have y₅ := step_sign C s₄ 1 rfl r₄ hb₄ t.signers {0} (formatted [] [])
  rw [if_pos ⟨rfl, by simp, by simpa [keptR] using h0⟩] at y₅
  rw [hrid] at c₅ y₅
  set s₅ := (C.step s₄ 1 (.sign t.signers rid {0} (formatted [] []))).2
  have R₅ : Release.Reached C.p s₅ := reach C R₄ 1 _ 0
  set μ := take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ formatted [] [])))
  set view₅ := C.F.hash (.request (C.F.hash (.bodies rid B)) {0} μ)
  set taken : ByAttempt (Kept C.E) := fun a => if a ∈ ({0} : Finset Attempt) then keptR a else none
  set left : ByAttempt (Kept C.E) := fun a => if a ∈ ({0} : Finset Attempt) then none else keptR a
  have hr₅ : s₅.run 1 = .opened t rid view₅ μ B taken := by rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [view₅]
  have hb₅ : s₅.batch rid = some (.ready t (C.F.hash (.bodies rid B)) B left) := by
    rw [show s₅ = _ from congrArg Prod.snd y₅]; simp [left]
  have hs₅ : s₅.secrets = C.p := by rw [show s₅ = _ from congrArg Prod.snd y₅]; rfl
  have hopen : ∀ a ∈ support taken, Share.Opens C rid B (wOpeners C t taken) a := by
    intro a ha j v hv
    have ha0 : a = 0 := by by_contra h; simp [support, taken, h] at ha
    subst ha0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    by_cases hj : j = C.p.id
    · subst hj
      simp [wOpeners, taken, keptR, hw, h1] at hv
      subst hv
      simp [B, bodies, h1, hw, hH, hc₃ 0 w (by simp [hw])]
    · by_cases hjS : j ∈ t.signers
      · simp [wOpeners, taken, keptR, hw, hjS, hj] at hv
        subst hv
        simp [B, bodies, hjS, hj, hH]
      · simp [wOpeners, hjS] at hv
  obtain ⟨x₆, st₆, m₆, e₆, c₆, y₆⟩ := share_ok C s₅ 1 hP hs₅ st₅ hr₅ hb₅ c₅ (shaped_bodies C t _ kept) (fun a v hv => by
    by_cases ha : a = 0
    · subst ha; exact hH
    · simp [taken, ha] at hv) h1 hopen
  have l₆ : x₆.length ≤ 2 ^ 31 := by
    by_contra h
    have : #(support taken) ≤ 56 := by simpa using (support taken).card_le_univ
    have : 48 * #(support taken) * #t.signers ≤ 48 * 56 * 128 := Nat.mul_le_mul (by omega) hS
    simpa [e₆] using ((hP C s₅ 1 hs₅).2.2.2.2.2.1 st₅ x₆ _ _ _ _ _ _ hr₅ c₅).2 (by omega)
  obtain ⟨v₁, hv₁, ev₁⟩ := vector_slice (slice (taskBytes C.p.handle t) (fits (taskBytes_length _ _))) (by
    rw [Slice.length, ← bytes_length, bytes_slice]
    simp only [taskBytes, List.length_append, List.length_ofFn, List.length_singleton, numbers_length]; omega)
  obtain ⟨v₂, hv₂, rfl⟩ := vector_slice x₂ l₂
  obtain ⟨v₃, hv₃, rfl⟩ := vector_slice x₃ l₃
  obtain ⟨v₄, hv₄, rfl⟩ := vector_slice x₄ l₄
  obtain ⟨v₆, hv₆, rfl⟩ := vector_slice x₆ l₆
  rw [bytes_slice] at hv₁
  refine ⟨v₁, st₁, m₁, v₂, st₂, m₂, v₃, st₃, m₃, v₄, b₄, v₅, u₅, f₅, st₅, m₅, v₆, st₆, m₆, ⟨hv₁, ev₁ ▸ e₁⟩, ⟨hv₂, e₂⟩, ⟨hv₃, e₃⟩,
    ⟨hv₄, e₄⟩, ⟨hv₅, hu₅, hf₅, e₅⟩, ⟨hv₆, e₆⟩, _, _, Share.live C t rid μ B taken (wOpeners C t taken), reach C R₅ 1 _ 0,
    by rw [y₆]; exact hs₅, by rw [y₆, hrid]; exact put_run .., hrid ▸ c₆, fun lucky => ?_, fun a k mk => ?_⟩
  all_goals
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h0
    have e0 : taken 0 = some w.1 := by simp [taken, keptR, hw]
  swap
  · obtain rfl : a = 0 := by_contra fun c => by simp [Share.live, taken, c] at mk
    rw [Share.live, e0, Option.bind_some, if_pos (hopen 0 (by simp [support, e0])), Share.pickAt, value_pickChallenge, Option.map_map] at mk
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 mk
    exact ⟨rfl, made 0 w hw, _, by dsimp only [Function.comp]⟩
  rw [Share.live, e0, Option.bind_some, if_pos (hopen 0 (by simp [support, e0])), Share.pickAt, value_pickChallenge]
  by_contra h
  simp only [Option.not_isSome_iff_eq_none, Option.map_eq_none_iff, chosen, firstGood, List.find?_eq_none] at h
  exact h 0 (List.mem_finRange _) (decide_eq_true (lucky _))
theorem live_ne {C : Setting} {x t rid view live batch a} (told : C.Told x (.told t rid view live) batch) (h : (live a).isSome) :
    x.live.val ≠ [] := fun e => by
  rcases batch with _ | (_ | _ | _) <;> simp only [Setting.Told] at told
  obtain ⟨-, _, -, -, -, lives, -⟩ := told
  rw [e, List.forall₂_nil_left_iff, entries, List.filterMap_eq_nil_iff] at lives
  simpa [Option.isSome_iff_ne_none.1 h] using lives a (List.mem_finRange _)
theorem bothWays : BothWays := by
  obtain ⟨-, -, C, k, t, fit, lucky⟩ := Witness.runs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b, -, -, -, -, -, -, x, -, -, -, -, -, -, -, s, view, live, -, -, hr, told, full, -⟩ :=
    told_run Main.parties C k t 0 fit
  rw [hr] at told
  obtain ⟨kp, hk⟩ := Option.isSome_iff_exists.1 (full lucky)
  generalize (0 : Attempt) = a at hk
  generalize dig b.id = rid at told
  generalize s.batch rid = batch at told
  by_cases full : ∃ j : Party, ¬ IsLeast (t.signers : Set Party) j
  swap
  · push Not at full
    exact absurd ((full 0).unique (full 1)) (by decide)
  obtain ⟨j, hj⟩ := full
  let p : Party → State C.E := fun _ => ⟨{ C.p with id := j, share := 0 }, fun _ => .idle, fun _ => none⟩
  have zero (m) (ct) : Release.plaintext p t.signers m ct = 0 := by
    have : Q / (2 * Q) = 0 := Nat.div_eq_of_lt (by have := Nat.pos_of_neZero Q; omega)
    simp [Release.plaintext, phaseShare, p, hj, Release.nearest, this]
  let c (n : Fin P4) : ByAttempt (Fin P4) := fun a => (live a).map fun _ => n
  have shaped (n) : On (fun a => (live a).isSome) (c n) := fun a => by simp [c]
  let one : Fin P4 := ⟨1, by norm_num⟩
  refine ⟨C, x, t, rid, view, live, batch, told, p, c 0, c one, a, shaped _, shaped _, ?_, fun h => ?_⟩
  · exact (readsAtRelease C p x t rid view live batch told _ _).2
      ⟨_, shaped _, rfl, rfl, kp, hk, 0, by simp [c, hk], zero _ _, zero _ _⟩
  · obtain ⟨v, o, e, -, k', -, v', m, q, -⟩ := (readsAtRelease C p x t rid view live batch told _ _).1 h
    have s : support (c one) = support v := by
      ext a; simp only [support, mem_filter, mem_univ, true_and]; exact (shaped one a).trans (o a).symm
    obtain rfl : c one = v := Hash.values_inj s e
    rw [zero] at q
    have : v' = one := by simpa [c, hk, eq_comm] using m
    subst this
    cases q
theorem some_right {E : Evaluator} (h : E.Correct (2 ^ (-990 : ℝ))) : ∃ κ, E.Right κ := by_contra fun no => by
  unfold Evaluator.Correct at h
  rw [Set.eq_univ_of_forall (s := {κ | ¬ E.Right κ}) fun κ u => no ⟨κ, u⟩,
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at h
  exact absurd h (not_le.2 (ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))))
theorem fit_of {D : Deployment} (hT : D.T = 2) (hN : D.N = 2) (pass : ∀ T α, D.E.passes (D.E.eval T α)) {O p} (dealt : D.Dealt O p)
    (id : p.id = 0) (handle : p.handle = D.F.hash (.sharing p.table.toPublished D.T D.N)) :
    ∃ hi, (D.setting O p dealt hi).Fit (D.store p) ⟨{0, 1}, 0⟩ := by
  have hi : p.id.val < D.N := by rw [hN, id]; decide
  obtain ⟨hk, ht⟩ := D.stored O p dealt.T dealt.N hi dealt.A handle
  exact ⟨hi, hk, ht, (congrArg (· ∈ ({0, 1} : Finset Party)) id).mpr (by decide), (dealt.T.trans hT).le.trans (by decide),
    fun j m => lt_of_lt_of_eq (by revert j; decide) (dealt.N.trans hN).symm, pass _⟩
theorem clearMet : ClearMet := by
  obtain ⟨D, ⟨hT, hN, -, -, pass, hE, -⟩, -⟩ := rateMet
  obtain ⟨κ, right⟩ := some_right hE
  let O : Table' := fun z => match z with | .expandA _ => κ.table.A | z => lucky z
  let p : Party → Secrets := Release.dealt D.F D.T D.N κ 0 fun _ _ => 0
  obtain ⟨hi, fit⟩ := fit_of hT hN pass (O := O) (p := p 0) ⟨rfl, rfl, rfl⟩ rfl rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b, -, -, -, -, -, -, x, -, -, -, -, -, -, -, s, view, live, R, hs, hr, told, full, -⟩ :=
    told_run Main.parties _ _ _ 0 fit
  rw [hr] at told
  refine ⟨D.setting O (p 0) ⟨rfl, rfl, rfl⟩ hi, κ, D.T, 0, p, update (fun i => ⟨p i, fun _ => .idle, fun _ => none⟩) 0 s, right,
    by omega, fun i => ⟨rfl, rfl, rfl, rfl⟩, fun i => ?_, 0, 1, _, _, view, live, by simpa using hr, by simpa using hs.symm, x, _, told,
    live_ne told (full fun _ => good)⟩
  by_cases e : i = 0
  · subst e; rw [update_self]; exact R
  · rw [update_of_ne e]; exact .start

/-! ## A list of moves at party 0 -/
section
variable (D : Deployment) (O : Table') (seed : Seed)
abbrev Mv := ℕ × (Command types ⊕ Option Bytes)
abbrev Cfg := Config (D.schemeWith (D.codeStep O))
def playList (f : Forgery types) : List Mv → Prog D.Moves Move.Reply (Forgery types)
  | [] => .ret f
  | x :: l => .ask (.step 0 x.1 x.2) fun _ => playList f l
def next (g : Cfg D O) (x : Mv) : Cfg D O :=
  let y := D.codeStep O x.1 x.2 seed (g.state 0); ⟨g.log.add (.step 0 x.1 x.2 y.1.1 y.1.2), update g.state 0 y.2, g.shared⟩
def Allowed : List Mv → Cfg D O → Prop
  | [], _ => True
  | x :: l, g => (¬ g.log.Corrupt 0 ∧ Capped (x.2.getLeft?.toList ++ commandsOf g.log) ∧ (x.2.isLeft → ∀ t, ¬ g.log.Started 0 x.1 t)) ∧
      Allowed l (next D O seed g x)
def recs : List Mv → Cfg D O → List D.Last → Cfg D O × List D.Last
  | [], g, r => (g, r)
  | x :: l, g, r => recs l (next D O seed g x) (D.added O g (.step 0 x.1 x.2) (some (D.codeStep O x.1 x.2 seed (g.state 0)).1) ++ r)
theorem mem (f) : ∀ l g r, Allowed D O seed l g → (f, recs D O seed l g r) ∈ (lawWith (D.notedC O) (playList D f l) (g, r)).support
  | [], g, r, _ => by simp [playList, lawWith, recs]
  | x :: l, g, r, h => by
    simp only [playList, lawWith, recs, PMF.mem_support_bind_iff]
    refine ⟨(some (D.codeStep O x.1 x.2 seed (g.state 0)).1, next D O seed g x, _), ?_, mem f l _ _ h.2⟩
    rw [D.notedC_eq, D.hostC_step, if_pos ⟨h.1.1, (D.allowsC O _ _ _ _).2 h.1.2.1, h.1.2.2⟩]
    exact (PMF.mem_support_map_iff ..).2 ⟨(some (D.codeStep O x.1 x.2 seed (g.state 0)).1, next D O seed g x),
      (PMF.mem_support_map_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩
end
/-- The one honest signer of two answers all rounds, the last on the value v'. -/
theorem runs_on {D : Deployment} (hT : D.T = 2) (hN : D.N = 2) (pass : ∀ T α, D.E.passes (D.E.eval T α)) {O : Table'} {d}
    (hd : d ∈ (Common.fixed O (deal D.F D.T D.N)).support) (v' : Fin P4) :
    ∃ l x y events state rid view x₂ x₃ x₄ x₆ o₁ o₂ o₃ o₄ m₅ m₆ m₇, (∀ f, (f, ⟨⟨d.1, events⟩, state, ()⟩, [(0, 1, x, y)]) ∈
      (Common.fixed O (D.recorded (D.codeStep O) {1} (fun _ => playList D f l) d)).support) ∧
      ((∀ x, GoodChallenge (sampleInBall (O (.H x)))) → y ≠ [] ∧ (∃ v, y = valuesBytes v ∧ v 0 = some v') ∧ ∃ k : Kept D.E × Pick,
        (∃ id, k.1.block = D.E.eval d.1 (O (.streams id))) ∧ (∃ x, k.2.2 = sampleInBall (O (.H x))) ∧
        ((∃ z, Opens D.I (D.load (d.2 0).secrets.table).engine D.F d.2 x y z) ↔ Release.Opens d.2 {0, 1} (d.2 0).secrets 0 k v')) ∧
      events = [.step 0 1 (.inr (some y)) (some m₇) [], .step 0 1 (.inr (some x₆)) (some m₆) [],
        .step 0 1 (.inl (.sign ⟨⟨d.1.pk, committee D.T D.N⟩, {0, 1}, formatted [] [], .inr (rid, {0})⟩)) (some m₅) [.release view],
        .step 0 0 (.inr (some x₄)) o₄ [], .step 0 0 (.inr (some x₃)) o₃ [], .step 0 0 (.inr (some x₂)) o₂ [],
        .step 0 0 (.inl (.other (.inl ⟨{0, 1}, 0⟩))) o₁ [], .corrupt 1] := by
  obtain ⟨dealt, id, -, -, table, handle⟩ := D.dealt_of O hd 0
  obtain ⟨tb, st⟩ := d
  obtain rfl : (st 0).secrets.table = tb := table
  dsimp only at dealt id handle ⊢
  obtain ⟨hi, fit⟩ := fit_of hT hN pass dealt id handle
  let p := (st 0).secrets
  let t : Task := ⟨{0, 1}, 0⟩
  obtain ⟨v₁, st₁, m₁, v₂, st₂, m₂, v₃, st₃, m₃, v₄, b₄, v₅, u₅, f₅, st₅, m₅, v₆, st₆, m₆, ⟨hv₁, e₁⟩, ⟨hv₂, e₂⟩, ⟨hv₃, e₃⟩, ⟨hv₄, e₄⟩,
    ⟨hv₅, hu₅, hf₅, e₅⟩, ⟨hv₆, e₆⟩, s, view, live, -, hs, hr, told, full, known⟩ := told_run Main.parties _ _ _ 0 fit
  let w : ByAttempt (Fin P4) := fun a => (live a).map fun _ => v'
  have shaped : On (fun a => (live a).isSome) w := fun a => by simp [w]
  obtain ⟨v₇, hv₇, bv₇⟩ := vector_of (y := valuesBytes w) (by
    rw [valuesBytes, Prepared.flat_length _ _ 5 fun a _ => Prepared.pack_v _]
    have : (entries w).length ≤ 56 := (List.length_filterMap_le _ _).trans (by simp)
    omega)
  obtain ⟨_, e₇, b₇, m₇, rfl, -⟩ := ok_of ((Main.parties _ s 1 hs).2.2.2.2.2.2.1 st₆ v₇.deref t _ view live hr told |>.1 w shaped
    (by rw [deref_val]; exact bv₇))
  have test {k} (hk : live 0 = some k) : (∃ z, Opens D.I (D.load p.table).engine D.F st st₆ (valuesBytes w) z) ↔
      Release.Opens st {0, 1} p 0 k v' := by
    have read := readsAtRelease (D.setting O p dealt hi) st st₆ t _ view live _ (hr ▸ told) (valuesBytes w)
    refine ⟨fun o => ?_, fun o => ⟨_, (read (_, 0)).2 ⟨w, shaped, rfl, rfl, k, hk, v', by simp [w, hk], o⟩⟩⟩
    obtain ⟨z, o⟩ := o
    obtain ⟨v, shape, e, -, k', lv, u, vv, o⟩ := (read z).1 o
    obtain rfl : w = v := Hash.values_inj (by
      ext a; simp only [support, mem_filter, mem_univ, true_and]; exact (shaped a).trans (shape a).symm) e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 vv
    have zero := (known _ _ lv).1
    rw [zero] at lv o
    cases hk.symm.trans lv
    exact o
  let rid := dig b₄.id
  let r : Request types := ⟨⟨p.table.pk, committee D.T D.N⟩, {0, 1}, formatted [] [], .inr (rid, {0})⟩
  let l : List Mv := [(0, .inl (.other (.inl t))), (0, .inr (some (bytes v₂.deref.val))), (0, .inr (some (bytes v₃.deref.val))),
    (0, .inr (some (bytes v₄.deref.val))), (1, .inl (.sign r)), (1, .inr (some (bytes v₆.deref.val))), (1, .inr (some (valuesBytes w)))]
  let g : Cfg D O := ⟨⟨p.table, ({1} : Finset Party).toList.map .corrupt⟩, fun i => D.machine (st i).secrets, ()⟩
  have ok : Allowed D O 0 l g := by
    have c0 : Capped [Command.other (τ := types) (.inl t)] := ⟨by simp [t], by simp⟩
    have c1 : Capped [.sign r, Command.other (τ := types) (.inl t)] := ⟨by simp [t], le_trans (Set.ncard_le_ncard
      (t := {(rid, 0)}) (by rintro ⟨a, b⟩; simp +contextual [r]) (Set.finite_singleton _)) (by simp)⟩
    have e0 : commandsOf g.log = [] := by simp [g, commandsOf]
    have n0 : ¬ g.log.Corrupt 0 := by simp [g, Log.Corrupt]
    have s0 (r t) : ¬ g.log.Started 0 r t := by simp [g, Log.Started]
    simp only [l, Allowed, next, Deployment.corrupt_add, Deployment.started_add, Deployment.commandsOf_add, e0, n0, s0]
    simp [c0, c1]
  let X := D.X O
  let n₀ := D.machine p
  let n₁ : D.Machine := { n₀ with run := update n₀.run 0 (.committed st₁) }
  let n₂ : D.Machine := { n₁ with run := update n₁.run 0 (.opened st₂) }
  let n₃ : D.Machine := { n₂ with run := update n₂.run 0 (.bound st₃), batch := update n₂.batch (dig st₃.batch) (some none) }
  let n₄ : D.Machine := { n₃ with run := update n₃.run 0 .idle, batch := update n₃.batch rid (some (some b₄)) }
  let n₅ : D.Machine := { n₄ with run := update n₄.run 1 (.requested st₅), batch := update n₄.batch rid (some none) }
  let n₆ : D.Machine := { n₅ with run := update n₅.run 1 (.told st₆) }
  have share : n₀.share = some (D.store p) := if_pos hi
  have y₁ : D.step X 0 (.inl (.other (.inl t))) 0 n₀ = ((some (bytes m₁.val), []), n₁) := by
    simp only [Deployment.step, show n₀.run 0 = .idle from rfl, share, show vector (taskBytes n₀.handle t) = _ from hv₁]
    exact (after_of e₁).trans (by simp only [n₁, share])
  have y₂ : D.step X 0 (.inr (some (bytes v₂.deref.val))) 0 n₁ = ((some (bytes m₂.val), []), n₂) := by
    simp only [Deployment.step, show n₁.run 0 = .committed st₁ from rfl, hv₂]
    exact after_of e₂
  have y₃ : D.step X 0 (.inr (some (bytes v₃.deref.val))) 0 n₂ = ((some (bytes m₃.val), []), n₃) := by
    simp only [Deployment.step, show n₂.run 0 = .opened st₂ from rfl, hv₃]
    exact (after_of e₃).trans (if_pos rfl)
  have y₄ : D.step X 0 (.inr (some (bytes v₄.deref.val))) 0 n₃ = ((some [], []), n₄) := by
    simp only [Deployment.step, show n₃.run 0 = .bound st₃ from rfl, hv₄]
    exact after_of e₄
  have y₅ : D.step X 1 (.inl (.sign r)) 0 n₄ = ((some (bytes m₅.val), [.release (dig st₅.view)]), n₅) := by
    simp only [r, Deployment.step, show n₄.run 1 = .idle from rfl, show n₄.batch rid = some (some b₄) from update_self rid _ n₃.batch,
      show vector (requestBytes rid _) = _ from hv₅, show vector (numbers {0, 1}) = _ from hu₅, hf₅]
    exact (if_pos rfl).trans (after_of e₅)
  have y₆ : D.step X 1 (.inr (some (bytes v₆.deref.val))) 0 n₅ = ((some (bytes m₆.val), []), n₆) := by
    simp only [Deployment.step, show n₅.run 1 = .requested st₅ from rfl, hv₆]
    exact after_of e₆
  have y₇ : (D.step X 1 (.inr (some (valuesBytes w))) 0 n₆).1 = (some (bytes m₇.val), []) := by
    simp only [Deployment.step, show n₆.run 1 = .told st₆ from rfl, hv₇]
    exact congrArg Prod.fst (after_of e₇)
  obtain ⟨⟨⟨pub, events⟩, state, _⟩, record, ran⟩ : ∃ a b, recs D O 0 l g [] = (a, b) := ⟨_, _, rfl⟩
  have seen := ran
  simp only [l, recs, next, g, update_self, Deployment.codeStep, show D.machine (st 0).secrets = n₀ from rfl, y₁, y₂, y₃, y₄, y₅, y₆, y₇, X,
    Deployment.added, Deployment.lasts, show n₁.run 0 = .committed st₁ from rfl, show n₂.run 0 = .opened st₂ from rfl,
    show n₃.run 0 = .bound st₃ from rfl, show n₅.run 1 = .requested st₅ from rfl, show n₆.run 1 = .told st₆ from rfl,
    Log.add, toList_singleton, Prod.mk.injEq, Config.mk.injEq, Log.mk.injEq] at seen
  obtain ⟨⟨⟨rfl, seen⟩, -⟩, rfl⟩ := seen
  refine ⟨l, st₆, valuesBytes w, events, state, _, _, _, _, _, _, _, _, _, _, _, _, _, fun f => ?_, fun lucky => ?_, seen.symm⟩
  · rw [Deployment.recorded, serve_via, Common.fixed_serve]
    exact ran ▸ mem D O 0 f l g [] ok
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (full lucky)
    refine ⟨fun e => ?_, ⟨w, rfl, by simp [w, hk]⟩, k, (known 0 k hk).2.1, (known 0 k hk).2.2, test hk⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((shaped 0).2 (full lucky))
    have := congrArg List.length (List.flatMap_eq_nil_iff.1 e v (List.mem_filterMap.2 ⟨_, List.mem_finRange _, hv⟩))
    rw [pack_length, List.length_singleton] at this
    revert this; decide +kernel
theorem filled : Filled := by
  obtain ⟨D, ⟨hT, hN, -, -, pass, hE, -⟩, own, -⟩ := rateMet
  refine ⟨D, own, hE, fun O d hd => ?_⟩
  obtain ⟨l, x, y, events, state, -, -, -, -, -, -, -, -, -, -, -, -, -, ran, -⟩ := runs_on hT hN pass hd 0
  exact ⟨{1}, _, _, ran ⟨⟨d.1.pk, committee D.T D.N⟩, [], ⟨[], 0, fun _ => false⟩⟩, nofun⟩
theorem decides : DecidesAtRelease := by
  obtain ⟨D, ⟨hT, hN, hash, -, pass, hE, -⟩, own, -⟩ := rateMet
  refine ⟨D, hash, own, hE, fun b => ?_⟩
  obtain ⟨g, κ, α, o, drawn, right, good, verdict⟩ := some_verdict hE b
  let O : Table' := fun z => match z with | .H _ => o | .streams _ => α | z => g z
  let p (i : Party) : State D.E := ⟨Release.dealt D.F D.T D.N κ 0 0 i, fun _ => .idle, fun _ => none⟩
  have hd : (κ.table, p) ∈ (Common.fixed O (deal D.F D.T D.N)).support := mem_of_may (Control.May.next
    (show Control.May O keyGen (· = κ) from drawn) ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩)
  refine ⟨κ, α, o, O, right, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x _
  refine ⟨verdict, fun v' => ?_⟩
  obtain ⟨l, x₀, y₇, events, state, rid, view, x₂, x₃, x₄, x₆, o₁, o₂, o₃, o₄, m₅, m₆, m₇, ran, facts, seen⟩ := runs_on hT hN pass hd v'
  obtain ⟨full, ⟨v, report⟩, k, ⟨_, block⟩, ⟨_, picked⟩, test⟩ := facts fun _ => good
  have opens : ∃ s, Control.Opens κ.table.pk s := by
    obtain ⟨K, e, u⟩ := holds_of Control.sure_deal _ hd
    rwa [← show κ.table = K.table from congrArg Prod.fst e] at u
  let r : Request types := ⟨⟨κ.table.pk, committee D.T D.N⟩, {0, 1}, formatted [] [], .inr (rid, {0})⟩
  let f := Control.forged D.T D.N O κ.table.pk (formatted [] [])
  set M := D.modelWith (D.codeStep O)
  set log : Log (D.schemeWith (D.codeStep O)) := ⟨κ.table, events⟩
  have honest (h : Holding types) (c : Party) : M.Honest log h c ↔ c ≠ 1 := by
    simp [Model.Honest, Log.Party, Log.Corrupt, M, Deployment.modelWith, log, seen]
  have few (h : Holding types) (h0 : h.com.T = D.T) (P : Party → Prop) (hP : ∀ c, ¬ P c) : ¬ M.Enough log h P := fun e => by
    have := e.trans (card_le_card (t := {1}) fun c m => by simpa [hP, honest] using (mem_filter.1 m).2)
    simp [h0, hT] at this
  have still {h new : _} (h0 : h.com.T = D.T) : ¬ M.Agreed log (strictAt 4) h new := fun ⟨aux, a⟩ =>
    few h h0 _ (fun c ⟨i, _, run, _, _, s⟩ => by simp [log, seen] at s) a
  have valid : Control.Sure O (M.valid log 4 f) id := Control.sure_map.2 ((Control.forged_accepted opens).mono fun _ v =>
    ⟨v, .inl rfl, fun h reach => lt_of_le_of_lt (card_le_card (t := {1}) fun c m => by simpa [honest] using (mem_filter.1 m).2) (by
      have : h.com.T = D.T := by
        induction reach with
        | first => rfl
        | next _ a ih => exact (still ih a).elim
      simp [this, hT])⟩)
  have began : log.Started 0 1 (.sign r) := ⟨some m₅, [.release view], by simp [log, seen, r]⟩
  have did : D.Finished _ log (view, x₆, y₇) 0 r := ⟨full, 1, m₆, m₇, began,
    ⟨.inl (.sign r), some m₅, [.release view], by simp [log, seen, r], by simp⟩, by simp [log, seen]⟩
  have old {did : Party → Request types → Prop} (h : did 0 r) : ¬ M.New log did true 4 f := fun u => by
    have sole c (m : c ∈ r.signers) (u : M.Honest log r.share c) : c = 0 := by simpa [r, (honest ..).1 u] using m
    refine u _ .first ⟨r, ⟨rfl, rfl⟩, (show D.T ≤ #r.signers by rw [hT]; exact (by decide : 2 ≤ #({0, 1} : Finset Party))).trans
      (card_le_card fun c m => ?_), fun c m u => sole c m u ▸ h, fun _ c _ ⟨_, i, e, _, ⟨_, _, s⟩, _⟩ => ⟨?_, nofun⟩⟩
    · simp only [mem_filter]
      refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, (Classical.em _).imp_left fun u => sole c m u ▸ h⟩
      rw [hN]; exact (by decide : ∀ c ∈ ({0, 1} : Finset Party), c.val < 2) c m
    · obtain rfl : i = 0 := by simp [log, seen] at s; exact s.1
      exact e ▸ mem_insert_self ..
  have signed : ¬ D.Unsigned _ .answered log f := fun u => old did (u _)
  have clear : Release.Opens p {0, 1} (p 0).secrets 0 k v' ↔ v' = x.1 ∧ b := by
    have test := right.test α 0 _ 0 (pass ..) good
    have sum := Release.phase_sum (state := p) (T := D.T) (c := 0) (ok := κ.ok) (S := {0, 1}) (by omega) (by rw [hT]; decide)
      fun _ _ => ⟨rfl, rfl⟩
    unfold Release.Opens Release.plaintext
    rw [sum, sum, block, picked]
    exact (Release.reads_phase D.E κ test.1 (test.2 _)).trans (and_congr_right fun e => by rw [e, ← verdict])
  have new : (∀ y z, M.New log (D.Released _ p [(0, 1, x₀, y₇)] log y z) true 4 f) ↔ ¬ (v' = x.1 ∧ b) := by
    rw [← clear, ← test]
    refine ⟨fun u o => ?_, fun shut y z h line u => ?_⟩
    · obtain ⟨z, o⟩ := o
      exact old ⟨did, 1, _, _, began, .head _, o⟩ (u _ z)
    obtain ⟨q, -, enough, -⟩ := u
    refine few h ?_ _ (fun c ⟨_, _, _, _, _, m, o⟩ => ?_) enough
    · clear enough
      induction line with
      | first => rfl
      | next _ a _ _ ih => exact (still ih a).elim
    · cases List.mem_singleton.1 m
      exact shut ⟨z, o⟩
  obtain ⟨b', hb⟩ := (Common.fixed O (M.valid log 4 f)).support_nonempty
  obtain ⟨q, a₁, a₂, le, inside⟩ := both_counts D {1} (fun _ => playList D f l) O
  exact ⟨0, 0, {1}, fun _ => playList D f l, hd, by simp [hT], ⟨(f, ⟨log, state, ()⟩, [(0, 1, x₀, y₇)]), ran f, ⟨_, v, rfl, report⟩,
    fun i run q ⟨_, _, s⟩ => by simp [log, seen] at s; exact ⟨rid, by rw [s.2.2.1]⟩, signed, new⟩,
    fun no => a₁ ▸ a₂ ▸ strict le (inside _ hd (f, ⟨log, state, ()⟩, [(0, 1, x₀, y₇)]) (ran f) b' hb) (fun u => signed u.2)
      ⟨holds_of valid b' hb, new.2 no⟩⟩
end Refine.Graupel.Witness
