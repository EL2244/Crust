import Block.Joined.Proof.Path.Sign
import Block.Joined.Proof.Path.Zero
import Block.Joined.Proof.Given.Members
import Block.Joined.Proof.Given.Values
/-! # What the engine's runs on the path hand to the two parties -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Moulin MoulinUnaided Finset Classical Function
open MoulinBlock.Engine (Outputs honestPart)
open Block.Joined.Layout (unlisted opened coinOf)
open Block.Witness (com gen mem_bind mem_map mem_pure mem_unif mem_each zero_dither keyVec_zero level)
open MoulinUnaided.Joined (auth rowOf flat s1_authOf auth_whole)
open MoulinTracked.Signer (row)
set_option linter.unusedSectionVars false
variable [p : Params]

/-- One committee of two parties at `T = 2`. -/
@[reducible] def pair : Members := ⟨2, fun _ => 0, fun j => j, fun _ => 2⟩
abbrev made : Job pair ∅ 2 := ⟨.make 0⟩
abbrev loaded : Job pair ∅ 2 := ⟨.batch univ 0 0 238⟩
theorem cards : (univ : Finset (Fin 2)).image pair.card = {0, 1} := by decide
theorem com_eq : pair.com 0 = com := congrArg (fun s => (⟨2, s, 0⟩ : Committee τ)) (show Finset.image pair.card {j | pair.home j = 0} = {0, 1} by decide)
theorem pair_ok : pair.Ok ∅ := by
  refine ⟨fun _ _ _ h => h, fun ρ => ?_⟩
  rcases ρ with _ | ρ
  · exact .inl (com_eq ▸ ⟨le_rfl, show 2 ≤ #({0, 1} : Finset ℕ) by decide, show #({0, 1} : Finset ℕ) ≤ 128 by decide, by simp [com]⟩)
  · exact .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun _ _ => nofun), le_rfl, by show 2 ≤ 128; omega⟩
theorem on_eq : (pair.setup ∅ 2).on 0 = univ := filter_true_of_mem fun _ _ => rfl
theorem task_made (key k) : taskOf key k made = gen := congrArg Task.keygen com_eq
theorem task_loaded (x : Keying) (k) : taskOf (keyOn x) k loaded = bat x k := by
  simp only [taskOf, com_eq]; exact congrArg (Task.batch 0 _ · k) cards
theorem member_of {S : Finset (Fin pair.n)} (h : S = univ) (j : Fin pair.n) : pair.member S j = some j := by subst h; revert j; decide
theorem first_of {S : Finset (Fin pair.n)} (h : S = univ) (j : Fin pair.n) {i : Decidable _} : @decide (∀ i ∈ S, j ≤ i) i = decide (j = 0) := by
  subst h; rw [decide_eq_decide]; clear i; revert j; decide
theorem lead_zero {t : Task} (h : t.S = {0, 1}) : t.lead (· ∈ (∅ : Finset ℕ)) = 0 := Nat.sInf_eq_zero.2 (.inl (by simp [h]))
variable {e : Outputs (pair.setup ∅ 2)} (v : Entry)
theorem part_shares (h : e.t.old = univ) (j) : (honestPart e).shares j = e.shares j ∧ (honestPart e).wide j = e.wide j :=
  have : j ∈ e.t.old \ (pair.setup ∅ 2).C := by simp [h]
  ⟨if_pos this, if_pos this⟩
theorem extra_mem (p) : ((((0, 0, p), 0) : Extra)) ∈ Extra.law.support :=
  mem_bind _ (mem_unif _) (mem_bind 0 (mem_each fun _ => mem_each fun _ => zero_dither _ _) (mem_pure _))
/-- What party `j` gets, for the dithers 0 and the draw `u`. -/
theorem handed_mem (old : e.t.old = univ) (hS : (taskOf v.key (coinOf e.told) e.t).S = {0, 1}) (hd : 0 ∈ (dithers (taskOf v.key (coinOf e.told) e.t)).support) (p) :
    ∃ f ∈ (handed v (honestPart e)).support, ∀ j : Fin 2, f j = let t := taskOf v.key (coinOf e.told) e.t; let sh := opened e.told
      let r := deliver (· ∈ (∅ : Finset ℕ)) t ⟨0, 0, 0, v.pads, v.padSum, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((0, 0, p), 0) j
      trim t (Live e.t sh) (∃ c ∈ t.receivers, (j : ℕ) ∈ c.parties) ⟨keyingOf (decide (j = 0)) e.t sh (unlisted (e.shares j)),
        batchOf (decide (j = 0)) e.t sh (unlisted (e.shares j)), if e.t.to.isSome then Join.upMv (e.wide j) else 0, r.pads, r.dithers,
        (pair.member e.t.new j).elim 0 fun j => dealtOf e.t sh ((honestPart e).given j), pubOf e.t sh⟩ := by
  refine ⟨_, mem_bind 0 hd (mem_bind _ (extra_mem p) (mem_pure _)), fun j => (if_pos ⟨notMem_empty _, .inl (show (j : ℕ) ∈ (taskOf v.key (coinOf e.told) e.t).S by
    rw [hS]; revert j; decide)⟩).trans ?_⟩
  · have m : pair.member (honestPart e).t.old j = some j := member_of old j
    simp only [m, Option.elim_some, (part_shares old j).1, (part_shares old j).2]
    rw [first_of (S := (honestPart e).t.old) old j]; rfl
theorem keyed (he : e.t = made) (M : MadeZero (G := box pair ∅ 2) e 0) :
    ∃ f ∈ (handed v (honestPart e)).support, ∃ x, Keyed f x := by
  obtain ⟨y, z, tk, β, qm, β', sum, f₁, f₂, f₃⟩ := M
  have old : e.t.old = univ := he ▸ on_eq
  have to' : e.t.to.isSome := he ▸ rfl
  let x : Keying := ⟨authOf 0 (coords.symm tk), flat rfl z.1, flat rfl z.2.1, qm, (0, z.2.2.1, z.2.2.2, β, β'), 0⟩
  have s₁ : KeyVec.s1 x.M.1 = (Proof.modP 0).1 := s1_authOf 0 _
  obtain ⟨f, hf, at'⟩ := handed_mem v old (by rw [he, task_made]; rfl) (by rw [he, task_made]; exact mem_pure _) 0
  simp only [he, task_made] at at'
  refine ⟨f, hf, x, ?_, keyVec_zero, funext fun _ => by simp [x, authOf, keyVec_zero], fun i hi => ?_⟩
  · have sum' : y = unlisted (e.shares 0) + unlisted (e.shares 1) := funext fun o => by
      rw [← sum o, show (box pair ∅ 2).on 0 = univ from on_eq, Fin.sum_univ_two]; rfl
    rw [show f 0 = _ from at' 0, show f 1 = _ from at' 1]
    refine (congrArg (fun K : KeyingShare => ((0, 0, K.2.2) : KeyingShare)) (keyingOf_add true made _ _ _).symm).trans ?_
    rw [← sum']
    have m := move_row (opened e.told) z.1 z.2.1 z.2.2.1 z.2.2.2 x.M qm 0 β β' 0 0
    have t := tee_row (opened e.told) x.M (flat rfl z.1) (flat rfl z.2.1) 0 z.2.2.1 z.2.2.2 0 0 qm β β'
    rw [s₁, ← f₁] at m
    dsimp only at m t
    rw [← show Layout.teeFrom _ y = _ from f₂] at t
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext m.1 (Prod.ext m.2 t)))
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = j := ⟨⟨i, by omega⟩, rfl⟩
    obtain ⟨w, g₁, g₂⟩ := f₃ j (show j ∈ (pair.setup ∅ 2).on 0 from on_eq ▸ mem_univ j)
    rw [at' j, member_of (S := made.new) on_eq j, w]
    refine ⟨rfl, (if_pos ⟨com, rfl, (by decide : ∀ j : Fin 2, (j : ℕ) ∈ ({0, 1} : Finset ℕ)) j⟩).trans (Prod.ext ?_ ?_)⟩
    · exact (congrArg auth (by simp only [honestPart, if_pos to']; exact g₂)).trans (auth_whole 0 tk)
    · simp only [dealtOf, honestPart, if_pos to', g₁, Option.elim_some]; rfl
theorem tried (hA : Accepts row (2 ^ 41) 0) (x : Keying) (sid) (he : e.t = loaded) (M : TriedZero (G := box pair ∅ 2) e univ (rowOf p.size)) :
    coinOf e.told = level ∧ Live loaded (opened e.told) (0 : Tn) ∧
      ∃ g ∈ (handed ⟨sid, keyOn x, 0, 0⟩ (honestPart e)).support, ∃ X, Tried (0 : Tn) g X := by
  obtain ⟨lev, y, m, α, mw, n, sum, tk, f₁, f₂⟩ := M
  have old : e.t.old = univ := he ▸ rfl
  have att (f) : attemptsOf loaded (opened e.told) f (0 : Tn) = some (Layout.liveFrom (opened e.told) f 0) := by
    show (Layout.blockFrom _ f).attempts 0 = _
    rw [Layout.blockFrom]; dsimp only; rw [tk]; rfl
  have lv : Live loaded (opened e.told) (0 : Tn) := by rw [Live, att]; rfl
  let B (j : Fin 2) : BatchShare := batchOf (decide (j = 0)) loaded (opened e.told) (unlisted (e.shares j))
  let d : Pads := (fun a => -(fun j => ((B 1).2.2 a).2.1 (.inl (.inl j)), fun j => ((B 1).2.2 a).2.1 (.inl (.inr j))), 0)
  let Y : Try := ⟨0, 2 ^ 41, 0, 0, fun i => mw ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
    (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)⟩
  let X : Batch := ⟨auth m, α, fun _ => Y⟩
  have sum' : y = unlisted (e.shares 0) + unlisted (e.shares 1) := funext fun o => by rw [← sum o, Fin.sum_univ_two]; rfl
  have tot : B 0 + B 1 = batchOf true loaded (opened e.told) y := by rw [sum', batchOf_add]; rfl
  have en := entry_row (opened e.told) m α
  dsimp only at en
  rw [← f₁] at en
  have t₀ : (B 0).2.2 (0 : Tn) + (B 1).2.2 (0 : Tn) = (X.total row).2.2 (0 : Tn) := (congrArg (·.2.2 (0 : Tn)) tot).trans (by
    simp only [batchOf, att, Option.elim_some]
    rw [f₂]; exact attempt_plus _ _ _ _ m 0 (2 ^ 41) 0 0 mw n)
  obtain ⟨g, hg, at'⟩ := handed_mem ⟨sid, keyOn x, 0, 0⟩ old (by rw [he, task_loaded]; rfl)
    (by rw [he, task_loaded]; exact mem_each fun _ => zero_dither _ _) fun _ => d
  simp only [he, task_loaded, deliver, lev, lead_zero (t := bat x level) rfl] at at'
  have g₀ : g 0 = trim (bat x level) (Live loaded (opened e.told)) False ⟨0, B 0, 0, -d, 0, 0, pubOf loaded (opened e.told)⟩ :=
    (at' 0).trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, MoulinBlock.Engine.Task.to])
  have g₁ : g 1 = trim (bat x level) (Live loaded (opened e.told)) False ⟨0, B 1, 0, d, 0, 0, pubOf loaded (opened e.told)⟩ :=
    (at' 1).trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, MoulinBlock.Engine.Task.to])
  refine ⟨lev, lv, g, hg, X, by rw [g₀, g₁]; exact (congrArg (·.1) tot).trans en.1, by rw [g₀, g₁]; exact (congrArg (·.2.1) tot).trans en.2,
    by simpa only [g₀, g₁, trim, if_pos lv] using t₀, ⟨rfl, rfl, hA⟩, by rw [g₀, g₁]; rfl, ?_, fun i hi => ?_⟩
  · have z := congrArg (·.2.1) t₀
    simp only [g₀, g₁, trim, Fetched.nonce, if_true, if_pos lv, if_false, Bool.false_eq_true, d, Prod.fst_neg, Pi.neg_apply, neg_neg, sub_zero,
      add_neg_cancel, and_true]
    rw [sub_add_eq_add_sub, ← zero_sub]
    refine congrArg (· - _) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · exact (congrFun z (.inl (.inl j))).trans Int.cast_zero
    · exact (congrFun z (.inl (.inr j))).trans Int.cast_zero
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [g₀, g₁, trim, d]
end Block.Joined.Path
