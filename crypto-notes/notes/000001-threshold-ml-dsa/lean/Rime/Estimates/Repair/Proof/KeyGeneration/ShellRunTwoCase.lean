import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourCase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunTwoCorr
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl Rime.Estimates.Repair.Still.Keygen.Shell.One One Rime.Estimates.Repair.Still.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {i : Party G} {F : Kept T}
theorem tries_apart (a : Apart mark F.2) {W x sid} (r : Ran (reads g i) W (piece x sid C'))
    (w : ∀ k, .h (.piece sid C' k) ∈ W → Shell.Has g F.2 (.piece sid C' k)) {E} (e : Hop.eval (reads g i) (piece (T := T) x sid C').run = some E) :
    eo g (triesOf C' (at' g (.pieceKey x sid C')).1 sid (List.finRange 64) []) = some (some E) := by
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
  have inj : ∀ a b, Honest a → Honest b → R.ms a = R.ms b → a = b := fun a b ha hb k => by
    obtain ⟨qa, ka, -⟩ := Option.map_eq_some_iff.1 (s.seat a ha)
    exact (seat ha rfl ka).1.symm.trans (seat hb k.symm ka).1
  have at2 : AtTwo g C' ld b R p q.i (fun j => sigmaOf S.1 (R.ms j)) (fun j => rsOf S.1 (R.ms j)) (view₁ (plainly g) p D.e₁) D.e₁
      (secondOf (plainly g) q.sigma q.rs (view₁ (plainly g) p D.e₁), s₂) e₂ :=
    ⟨⟨c.lost, c.won⟩, fit.lead, cover_self fit, fun C hC j hj => cover_sub fit hC (not_not.1 hj), s.star, hi, inj,
      fun j hj => by obtain ⟨y, k, -⟩ := Option.map_eq_some_iff.1 (s.seat j hj); exact made_of hI c k,
      fun j hj => (two j hj).2.2, fun j hj => by rw [(two j hj).1]; rfl, t.test, ⟨fun j hj => (two j hj).2.1, h0⟩, ep ▸ hpid,
      ⟨cs, by rw [t1, (two _ fit.honest).1, e1]; rfl, fun j hj n => by rw [t2 j hj n, (two j hj).1]; rfl⟩,
      fun y hy => by
        rw [s.seen] at hy; obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.1 hy; rw [h0 e' he],
      fun h2 => ⟨(s.two' h2).2.1, List.eq_nil_iff_forall_not_mem.2 fun j k => by
        have := s.taken j k _ hi; simp [(s.two' h2).1] at this, (s.two' h2).2.2.1, (s.two' h2).2.2.2⟩⟩
  have hld := honest_ld fit
  have tt : toss' g (view₁ (plainly g) p D.e₁) e₂ = (D.rho, D.sid) := me.mem.view.2.2
  have pcs (a) (ha : Honest a) : ∃ E', piecesOf (reads g a) a (rsOf S.1 (R.ms a)) (toss' g (view₁ (plainly g) p D.e₁) e₂).2 = some E' := by
    obtain ⟨qa, _, ea, Ea, _, _, _, _, ma⟩ := all a ha
    have k := ma.mem.at₄.three.two.pieces
    rw [ma.seat, ma.mem.view.2.2, ← ma.rs] at k
    rw [tt]; exact ⟨_, k⟩
  have trl : eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rsOf S.1 (R.ms ld)) (.seed C'))) (toss' g (view₁ (plainly g) p D.e₁) e₂).2
      C')).1 (toss' g (view₁ (plainly g) p D.e₁) e₂).2 (List.finRange 64) []) =
      some (some (pieceAt g ld (rsOf S.1 (R.ms ld)) (toss' g (view₁ (plainly g) p D.e₁) e₂).2 C')) := by
    obtain ⟨El, hEl⟩ := pcs ld hld
    obtain rfl := pieces_eq hEl
    have pl := (mapM_each 0 hEl).1 C' ((led_iff fit.lead).2 rfl)
    obtain ⟨ql, _, el, El', _, _, _, _, ml⟩ := all ld hld
    have r0 := (ran_two ml.mem.ran.1).2.2.2 C' (by rw [ml.seat]; exact (led_iff fit.lead).2 rfl)
    have ee : (fun j => (el j).1.coin) = (fun j => (e₂ j).1.coin) := funext fun j => by rw [ml.mem.two, me.mem.two]
    rw [ml.seat, ← ml.rs, ee] at r0
    exact tries_apart (i := ld) fine.1 r0 (fun _ m => ml.mem.at₄.three.two.noted.has (by rw [ml.seat]; exact m) rfl) pl
  have nx : next = some (inst₃ g p q D.e₁ e₂ E) := by
    rw [inst₂, step_two, if_pos (by exact t.test)] at ev
    obtain ⟨E', b1, b2⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 ev).2
    cases b1.symm.trans t.pieces
    exact (congrArg Prod.snd b2).symm
  subst nx
  have hE : E = (dealtBy q.i).map (pieceAt g q.i q.rs (tossOf g p D.e₁ e₂).2) := pieces_eq t.pieces
  have hσ := me.sigma; have hρ := me.rs
  have m3eq : m3Of g (fun j => sigmaOf S.1 (R.ms j)) (fun j => rsOf S.1 (R.ms j)) (v₂' g (view₁ (plainly g) p D.e₁) e₂)
      (toss' g (view₁ (plainly g) p D.e₁) e₂).1 (toss' g (view₁ (plainly g) p D.e₁) e₂).2 (fun j => (e₂ j).1) q.i = third g p q D.e₁ e₂ E := by
    rw [hE]; simp only [m3Of, Shell.third, hσ, hρ]; rfl
  have outeq : outsOf g (fun j => sigmaOf S.1 (R.ms j)) (fun j => rsOf S.1 (R.ms j)) (v₂' g (view₁ (plainly g) p D.e₁) e₂)
      (fun j => (e₂ j).1) q.i = outs g p q D.e₁ e₂ := by
    simp only [outsOf, outs, hσ, hρ]; rfl
  have treq : ((dealtBy q.i).map (pieceAt g q.i (rsOf S.1 (R.ms q.i)) (toss' g (view₁ (plainly g) p D.e₁) e₂).2)).map (·.1) = E.map (·.1) := by
    rw [hE, hρ]; rfl
  by_cases h2 : R.e₂ = none
  · have run := two_first at2 h2 pcs trl
    dsimp only at run
    rw [m3eq, outeq, treq] at run
    have f1 := (s.two' h2).1
    have h4 : ∀ j a, Honest j → alive S.1 (R.ms j) = some a → ¬ a matches .four .. := fun j y hj k k' => by
      obtain ⟨qj, kj, -⟩ := Option.map_eq_some_iff.1 (s.seat j hj)
      rcases (hI.chain hp kj).alive k with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ | ⟨-, _, _, _, _, -, rfl⟩ | ⟨-, _, _, _, _, _, _, y, -⟩
      · simp at k'
      · simp [inst₂] at k'
      · simp [inst₃] at k'
      · have := (s.three j _ _ _ _ _ hj (by simpa [nth, steps, kj] using y.nth)).2.1 _ hi; simp [f1] at this
    refine .inr ⟨_, _, _, run, corr_two (R' := runFirst g C' S R (view₁ (plainly g) p D.e₁) e₂)
      (b' := boxFirst g C' ld S R b (view₁ (plainly g) p D.e₁) e₂)
      (k' := ((runFirst g C' S R (view₁ (plainly g) p D.e₁) e₂).more q.i).2) c hR ex v len hi (two _ hi).2.2 rfl rfl (.inr h4) rfl
      (fun n k => ?_) (fun j => ⟨fun a => ?_, fun a => ?_⟩) rfl ?_ hpid⟩
    · simp only [boxFirst, boxPre, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_reverse, decide_eq_true_eq] at k
      rcases k with ⟨a, ⟨-, ha⟩, k⟩ | k
      · unfold pastOf at k
        rcases List.mem_append.1 k with k | k
        · exact .inr ⟨a, ha, List.eq_of_mem_replicate k⟩
        · split_ifs at k
          · cases k
          · exact .inr ⟨a, ha, List.mem_singleton.1 k⟩
      · exact .inl k
    · simp only [runFirst, runPre, parties, List.mem_finRange, true_and, if_pos hi, if_pos a]
    · simp only [runFirst, runPre, parties, List.mem_finRange, true_and, if_pos hi, if_neg a, outeq]; rfl
    · refine star_first s ex h2 v len qi hi rfl fit.lead pcs ⟨?_, ?_⟩
      · simp only [runFirst, runPre, parties, List.mem_finRange, true_and, if_pos hi]; rw [m3eq, outeq]
      · simp only [runFirst, runPre, parties, List.mem_finRange, true_and, if_pos hi]; exact treq
  · obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 h2
    have h2' : R.e₂ = some fun j => (e₂ j).1 := by rw [he', h0 e' he']
    obtain ⟨V₂, hv, mk⟩ := s.made _ h2'
    obtain ⟨m, parcels, tr, ps, h1, h3, h4, -, -, -⟩ := mk q.i hi
    have v2 : V₂ = v₂' g (view₁ (plainly g) p D.e₁) e₂ := by rw [eval_view] at hv; exact (Option.some.inj hv).symm
    subst v2
    rw [hσ, hρ] at h1
    have h1' := (eval_made3 (reads g q.i) q.sigma q.rs (v₂' g (view₁ (plainly g) p D.e₁) e₂) (toss' g (view₁ (plainly g) p D.e₁) e₂).1
      (toss' g (view₁ (plainly g) p D.e₁) e₂).2 (fun j => (e₂ j).1) q.i).symm.trans h1
    rw [show piecesOf (reads g q.i) q.i q.rs (toss' g (view₁ (plainly g) p D.e₁) e₂).2 = some E from t.pieces, Option.map_some] at h1'
    have k := Option.some.inj h1'
    simp only [Prod.mk.injEq] at k
    obtain ⟨hm3, hp3, htr, hps⟩ := k
    have x3 : m = third g p q D.e₁ e₂ E := by rw [← hm3]; rfl
    have xp : parcels = (outs g p q D.e₁ e₂).map (·.1) := by rw [← hp3]; rfl
    subst x3 xp
    have run := two_later at2 h2' h3
    dsimp only at run
    have hb : ∀ z, b.seen = some z → ({ b with seen := some z } : Box' T) = b := fun z hz => by rw [← hz]
    have hs' : b.seen = some (fun j => (e₂ j).1.coin, (toss' g (view₁ (plainly g) p D.e₁) e₂).1, (toss' g (view₁ (plainly g) p D.e₁) e₂).2,
        g (.inl (.a (toss' g (view₁ (plainly g) p D.e₁) e₂).1))) := by rw [s.seen, h2']; rfl
    rw [hb _ hs', h4, ← htr] at run
    refine .inr ⟨_, _, _, run, corr_two (R' := R) (b' := b) (k' := fun j => if Honest j then 0 else ps j) c hR ex v len hi (two _ hi).2.2
      rfl rfl (.inl rfl) rfl (fun n k => .inl k) (fun j => ⟨fun a => if_pos a, fun a => by rw [if_neg a, ← hps]; rfl⟩) rfl
      (star_later s ex h2' v len qi hi rfl ⟨h3, by rw [h4]; exact htr.symm⟩) hpid⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.On
