import Rime.BoundSessions.Proof.KeyGeneration.ShellFourCase
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoCorr
open Common.Hop
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (eo ev led_iff mapM_each)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One Rime.BoundSessions.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {i : Party G} {F : Kept T}
theorem tries_apart (a : Apart mark F.2) {W x sid} (r : Ran (reads g i) W (piece x sid C'))
    (w : ∀ k, .h (.piece sid C' k) ∈ W → Shell.Has g F.2 (.piece sid C' k)) {E} (e : Hop.eval (reads g i) (piece (T := T) x sid C').run = some E) :
    eo g (triesOf C' (at' g (.pieceKey x sid C')) sid (List.finRange 64) []) = some (some E) := by
  have r := r.hash.2.2
  rw [piece, eval_optionBind, eval_H, Option.bind_some] at e
  have n := List.nodup_finRange 64
  generalize List.finRange 64 = l at r e n ⊢
  refine eo_triesOf (i := i) _ l [] e (fun k hk => ⟨nofun, fun k' hk' c => ?_⟩) n
  have := (w k (r hk)).same a (w k' (r hk')) (congrArg some c)
  simpa using this
theorem case_two : Case fun a => a matches .two .. := by
  intro G T C' ld w g r S u b p R i a e msg next gid sg l F ms D fit hr hI c hR hi hp hm ka _ ev S' hI' ex ex' hF fine cert wh hms a'
  obtain ⟨pid, V₁, hpid, s⟩ := c.run R hR
  have exF := ext_trans ex ex'
  obtain ⟨q₀, k₀, qi⟩ := hI.record hm
  have len : q₀.steps.length = 1 := by
    rcases (hI.chain hp k₀).alive (a := a) (by simp [hm]) with ⟨-, rfl⟩ | ⟨n, -⟩ | ⟨-, _, _, _, _, -, rfl⟩ | ⟨-, _, _, _, _, _, _, -, rfl⟩
    · simp at ka
    · exact n
    · simp [inst₃] at ka
    · simp [inst₄] at ka
  have v : Shell.One.Moved S S' (R.ms i) i q₀ next [(a, e, msg, gid)] := ⟨k₀, (List.getElem?_eq_some_iff.1 hm).1, rfl, rfl, c.fresh⟩
  have all (j) (hj : Honest j) := both hI c s exF hF hp wh hms hj
  obtain ⟨q, s₂, e₂, E, z, bx, x, w', me⟩ := all i hi
  have n0 : (q₀.steps ++ [(a, e, msg, gid)])[1]? = some (a, e, msg, gid) := by rw [List.getElem?_append_right len.le, len]; rfl
  have t := me.mem.at₄.three.two
  cases (ex'.nth v.here me.past n0).symm.trans t.nth
  have e1 : D.e₁ = R.e₁ := s.began F ms D.gid exF hF fine hr.ne cert D wh
  have ep : pid = at' g (.description p) := by
    have k := c.pid; rw [hpid, if_neg (by intro n; simp [n] at k₀), hp] at k; exact Option.some.inj k
  have v1 : V₁ = view₁ (plainly g) p D.e₁ := by
    rw [e1]; have := s.view; subst pid; exact (Option.some.inj ((eval_view ..).symm.trans this)).symm
  subst v1
  have o1 : nth S.1 (R.ms i) 1 = none := by simp [nth, steps, k₀, len]
  obtain ⟨f1, f2, f3, f4⟩ := s.two' i hi o1
  have seat {j n} (hj : Honest j) (k : R.ms j = n) {y : Past G} (hy : S.1.2.past[n]? = some y) : y.i = j ∧ y.one = R.e₁ j := by
    have := s.seat j hj; rw [k, hy] at this; exact Prod.ext_iff.1 (Option.some.inj this)
  have one (j) (hj : Honest j) : ∃ y, nth S.1 (R.ms j) 0 = some y := by
    by_cases n : j = i
    · exact ⟨q₀.steps[0], by simp [n, nth, steps, k₀]⟩
    obtain ⟨e₁', _, _, _, u₂, -⟩ := (hI'.chain hp v.here).at₂ n0
    have : e₁' = D.e₁ := by have := u₂.nth.symm.trans n0; simp only [inst₂, Option.some.injEq, Prod.mk.injEq, Run.two.injEq] at this; exact this.1.2.2.2.1
    subst this
    obtain ⟨m', q', a1, a2, _, a3, -⟩ := u₂.heard hI' hp ex'.log fine.1 v.here hj
    obtain ⟨qj, kj, -⟩ := Option.map_eq_some_iff.1 (s.seat j hj)
    have ne : R.ms j ≠ R.ms i := fun k => n ((seat hj k k₀).1.symm.trans qi)
    have tw : ¬ Twice S'.1 := by unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact c.once
    cases once tw a1 ((v.other ne).trans kj) (by rw [← a3.test.1.1, a2, (seat hj rfl kj).2, e1])
    exact ⟨_, by rw [← v.nth ne]; simp only [nth, steps, a1, Option.map_some, Option.getD_some]; exact a3.nth⟩
  have two (j) (hj : Honest j) : (e₂ j).1 = secondOf (plainly g) (sigmaOf S.1 (R.ms j)) (rsOf S.1 (R.ms j)) (view₁ (plainly g) p D.e₁) ∧
      R.two j = some (e₂ j).1 ∧ b.kem (R.ms j) = some (view₁ (plainly g) p D.e₁) := by
    obtain ⟨y, n⟩ := one j hj
    obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
    cases (mj.nth 0 y n).symm.trans mj.mem.at₄.three.two.one.nth
    have := (me.mem.two j).trans (mj.seat ▸ mj.mem.second.symm)
    rw [← me.mem.view.1] at this
    exact ⟨by rw [mj.rs, mj.sigma]; exact this, this ▸ (s.one j _ _ _ _ hj n).2⟩
  have h0 : ∀ e' ∈ R.e₂, e' = fun j => (e₂ j).1 := fun e' he => by
    obtain ⟨j, hj, n⟩ := s.first.1 e' he
    obtain ⟨y, n⟩ := Option.isSome_iff_exists.1 n
    obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
    cases (mj.nth 1 y n).symm.trans mj.mem.at₄.three.two.nth
    exact (Option.some.inj (he.symm.trans (s.two j _ _ _ _ _ _ hj n).1)).trans (funext fun k => (mj.mem.two k).trans (me.mem.two k).symm)
  obtain ⟨cs, t1, t2⟩ := s.toss
  have qi' := me.seat; subst qi'
  have at2 : AtTwo g C' ld b R p q.i (fun j => sigmaOf S.1 (R.ms j)) (fun j => rsOf S.1 (R.ms j)) (view₁ (plainly g) p D.e₁) D.e₁
      (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p D.e₁), s₂) e₂ :=
    ⟨⟨c.lost, c.won⟩, fit.lead, fun j hj => fit.sub (not_not.1 hj), ⟨s.star, rfl, hi, fun j hj k => (seat hj k k₀).1.symm.trans qi⟩,
      fun j hj => by obtain ⟨y, k, -⟩ := Option.map_eq_some_iff.1 (s.seat j hj); exact made_of hI c k,
      fun j hj => (two j hj).2.2, fun j hj => by rw [(two j hj).1]; rfl, t.test, ⟨fun j hj => (two j hj).2.1, h0⟩, ep ▸ hpid,
      ⟨cs, by rw [t1, (two _ fit.honest).1, e1]; rfl, fun j hj n => by rw [t2 j hj n, (two j hj).1]; rfl⟩,
      fun y hy => by
        rw [s.seen] at hy; obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.1 hy; rw [h0 e' he],
      f2, List.eq_nil_iff_forall_not_mem.2 fun j k => by have := s.taken j k _ hi; simp [f1] at this, f4⟩
  have pc : piecesOf (reads g q.i) q.i (rsOf S.1 (R.ms q.i)) (toss' g (view₁ (plainly g) p D.e₁) e₂).2 = some E := by rw [me.rs]; exact t.pieces
  have pv (k : q.i = ld) : Hop.eval (reads g q.i) (piece (T := T) (at' g (.dealDraw (rsOf S.1 (R.ms q.i)) (.seed C')))
      (toss' g (view₁ (plainly g) p D.e₁) e₂).2 C').run = some (pieceAt g q.i (rsOf S.1 (R.ms q.i)) (toss' g (view₁ (plainly g) p D.e₁) e₂).2 C') :=
    (mapM_each 0 pc).1 C' ((led_iff fit.lead).2 k)
  obtain ⟨L, ims, hL, run⟩ := two_run at2 pc fun k => tries_apart fine.1
    (by rw [me.rs]; exact (ran_two me.mem.ran.1).2.2.2 C' ((led_iff fit.lead).2 k)) (fun _ m => t.noted.has m rfl) (pv k)
  have nx : next = some (inst₃ g p q D.e₁ e₂ E) := by
    rw [inst₂, step_two, if_pos (by exact t.test)] at ev
    obtain ⟨E', b1, b2⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 ev).2
    cases b1.symm.trans t.pieces
    exact (congrArg Prod.snd b2).symm
  subst nx
  have r0 : q₀.rs = rsOf S.1 (R.ms q.i) := by simp [rsOf, k₀]
  have s0 : q₀.sigma = sigmaOf S.1 (R.ms q.i) := by simp [sigmaOf, k₀]
  rw [me.rs] at pv
  simp only [me.rs, me.sigma] at run r0 s0
  refine .inr ⟨_, _, _, run, corr_two (L := L) (ims := ims) (E := pieceAt g q.i q.rs (toss' g (view₁ (plainly g) p D.e₁) e₂).2 C') c hR ex v len hi
    (two _ hi).2.2 hL (fun j y hj k k' => ?_) hpid (by rw [r0]; rfl) (by rw [s0]; rfl) (fun j => ⟨fun a => if_neg (not_not.2 a), fun a => if_pos a⟩) rfl ?_⟩
  · obtain ⟨qj, kj, -⟩ := Option.map_eq_some_iff.1 (s.seat j hj)
    rcases (hI.chain hp kj).alive k with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ | ⟨-, _, _, _, _, -, rfl⟩ | ⟨-, _, _, _, _, _, _, y, -⟩
    · simp at k'
    · simp [inst₂] at k'
    · simp [inst₃] at k'
    · have := (s.three j _ _ _ _ _ hj (by simpa [nth, steps, kj] using y.nth)).2.1 _ hi; simp [f1] at this
  · have := star_two (L := L) (ims := ims) (u' := u) s ex v len qi hi rfl h0 fun k => ⟨by rw [r0]; exact pv k, by
      simp [third, thirdOf, List.ne_nil_of_mem ((led_iff fit.lead).2 k)]⟩
    rw [r0, s0] at this
    exact { this with }
end Rime.BoundSessions.Keygen.Shell.On
