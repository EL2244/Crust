import Rime.BoundSessions.Proof.KeyGeneration.ShellThreeCorr
import Rime.BoundSessions.Proof.KeyGeneration.ShellThreeRun
import Rime.Proof.KeyGeneration.ShellRunList
open Rime.BoundSessions.Keygen.Shell.Four
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.Four
export Rime.Keygen.Shell.Four (map_at mem_led)
end Rime.BoundSessions.Keygen.Shell.Four
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open Placed below_idx ev mem_above)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (honest_ld)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.BoundSessions.Keygen.Shell.Three
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On Rime.BoundSessions.Keygen.Shell.Pl Rime.BoundSessions.Keygen.Shell.One One Rime.BoundSessions.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r : ℕ}
  {S F : Kept T} {R : Run G} {u : Up T} {b : Box' T} {p : Description G} {D : Data G} {pid : Dig}
theorem sent_of {a q s₂ e₂ E z bx x w'} (h : Both g S F p D b (R.ms a) a q s₂ e₂ E z bx x w') (s : Star g C' ld r S R u b pid D.V₁) (ha : Honest a)
    (t : (R.three a).isSome) : R.three a = some (D.e₃ a, (outs g p q D.e₁ e₂).map (·.1)) ∧ (∀ j, ¬ a < j → R.rest a j = []) ∧
    (∀ j, ∀ y ∈ b.sent a j, a < j ∧ (y.1, y.2.1) = encOf (plainly g) q.sigma D.V₂ j (D.e₂ j).ek) ∧
    (a = ld → ∃ ims y, b.image = some (D.V₂, ims, y) ∧ (D.e₃ a).images = some y) := by
  obtain ⟨y, n⟩ := Option.ne_none_iff_exists'.1 fun n => by simp [(s.two' a ha n).1] at t
  have n' := (h.nth 1 y n).symm.trans h.mem.at₄.three.two.nth
  cases n'
  obtain ⟨-, a2, a3, V₂, a4, a5, a6⟩ := s.two a _ _ _ _ _ _ ha n
  have v2 : V₂ = D.V₂ := by rw [← h.mem.view.2.1, v₂, h.mem.view.1]; exact (Option.some.inj ((eval_view ..).symm.trans a4)).symm
  subst v2
  have th := h.mem.third; rw [h.seat] at th
  rw [th] at a2 a6
  refine ⟨a2, fun j l => by rw [a3 j, if_neg l], fun j y hy => ?_, fun k => ?_⟩
  · rw [Option.mem_def, a5] at hy
    obtain ⟨c, hy⟩ := Option.ite_none_right_eq_some.1 hy
    cases hy
    exact ⟨c.2, by rw [h.sigma, h.mem.two]; rfl⟩
  · obtain ⟨-, ims, -, -, y, b2, b3⟩ := a6 k; exact ⟨ims, y, b3, b2⟩
theorem case_three : Case fun a => a matches .three .. := by
  intro G T C' ld w g r S u b p R i a e msg next gid sg l F ms D fit hr hI c hR hi hp hm ka _ ev S' hI' ex ex' hF fine cert wh hms a'
  obtain ⟨pid, V₁, hpid, s⟩ := c.run R hR
  have exF := ext_trans ex ex'
  have hl := honest_ld fit
  obtain ⟨q₀, k₀, qi⟩ := hI.record hm
  have len : q₀.steps.length = 2 := by
    rcases (hI.chain hp k₀).alive (a := a) (by simp [hm]) with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ | ⟨n, -⟩ | ⟨-, _, _, _, _, _, _, -, rfl⟩
    · simp at ka
    · simp [inst₂] at ka
    · exact n
    · simp [inst₄] at ka
  have v : Shell.One.Moved S S' (R.ms i) i q₀ next [(a, e, msg, gid)] := ⟨k₀, (List.getElem?_eq_some_iff.1 hm).1, rfl, rfl, c.fresh⟩
  have all (j) (hj : Honest j) := both hI c s exF hF hp wh hms hj
  obtain ⟨q, s₂, e₂, E, z, bx, x, w', me⟩ := all i hi
  have n2 := (ex'.nth v.here me.past (k := 2) (by rw [List.getElem?_append_right len.le, len]; rfl)).symm.trans me.mem.at₄.three.nth
  cases n2
  have e1 : D.e₁ = R.e₁ := s.began F ms D.gid exF hF fine hr.ne cert D wh
  have v1 : V₁ = D.V₁ := by
    have : pid = at' g (.description p) := by
      have k := c.pid; rw [hpid, if_neg (by intro n; simp [n] at k₀), hp] at k; exact Option.some.inj k
    rw [← me.mem.view.1, e1]; have := s.view; subst pid; exact (Option.some.inj ((eval_view ..).symm.trans this)).symm
  subst v1
  have o2 : nth S.1 (R.ms i) 2 = none := by simp [nth, steps, k₀, len]
  obtain ⟨y1, n1⟩ : ∃ y, nth S.1 (R.ms i) 1 = some y := ⟨q₀.steps[1], by simp [nth, steps, k₀]⟩
  have n1' := (me.nth 1 y1 n1).symm.trans me.mem.at₄.three.two.nth
  cases n1'
  have ti : (R.three i).isSome := by rw [(s.two i _ _ _ _ _ _ hi n1).2.1]; rfl
  have sn := (me.two s hi ti).1
  have o : Open b := ⟨c.lost, c.won⟩
  have t := me.mem.at₄.three.test
  have kem : b.kem (R.ms i) = some D.V₁ := by
    have := c.kem (R.ms i) _ (by rw [alive, hm]; rfl); rw [← me.mem.view.1]; exact this
  obtain ⟨qi', v0, vw, tw⟩ : q.i = i ∧ view₁ (plainly g) p D.e₁ = D.V₁ ∧ v₂ g p D.e₁ e₂ = D.V₂ ∧ tossOf g p D.e₁ e₂ = (D.rho, D.sid) :=
    ⟨me.seat, me.mem.view⟩
  subst qi'
  rw [v0, vw] at t
  simp only [a', inst₃, blank, v0, vw, tw] at ev v ⊢
  by_cases th : ∀ j, Honest j → (R.three j).isSome
  swap
  · refine .inl ?_
    have won (j) (k : Honest j ∧ R.three j = none) : ∀ y ∈ (fixed g ((if Honest j ∧ R.three j = none then do
        OptionT.mk (call (Op.guessKid j (D.e₃ j).rootId)); failure else pure () : W T Unit).run.serve (answer C' ld 0) b)).support, y.2.won := by
      obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j k.1
      have kd : j ∉ b.kidded := by
        cases n : nth S.1 (R.ms j) 1 with
        | none => exact (s.two' j k.1 n).2.2.1
        | some y =>
          cases (mj.nth 1 y n).symm.trans mj.mem.at₄.three.two.nth
          have := (s.two j _ _ _ _ _ _ k.1 n).2.1; rw [k.2] at this; cases this
      have id : (D.e₃ j).rootId = idOf (reads g j) (at' g (.rootKey (at' g (.dealDraw qj.rs .root)))).1 D.sid j j := by
        rw [← mj.seat, ← mj.mem.third, Shell.third, mj.mem.view.2.2]; rfl
      rw [if_pos k, id]
      exact wr_won (op_guessKid o mj.has s.star k.1 sn kd) rfl
    simp only [onRun]
    rw [Shell.Four.fixed_then (text_H (x := .description p) trivial), Shell.Four.fixed_then ((text_pub (pub_test _) q.i).trans (by rw [eval_test, if_pos t.1]; rfl))]
    push Not at th
    obtain ⟨j, hj, n⟩ := th
    refine forM_won (fun c _ => ?_) ⟨j, List.mem_finRange _, won j ⟨hj, by simpa using n⟩⟩
    by_cases k : Honest c ∧ R.three c = none
    · exact .inr (won c k)
    · exact .inl (by rw [if_neg k]; rfl)
  have h0 : ∀ e' ∈ R.e₃, e' = D.e₃ := fun e' he => by
    obtain ⟨j, hj, n⟩ := s.first.2.1 e' he
    obtain ⟨y, n⟩ := Option.isSome_iff_exists.1 n
    obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
    cases (mj.nth 2 y n).symm.trans mj.mem.at₄.three.nth
    exact Option.some.inj (he.symm.trans (s.three j _ _ _ _ _ hj n).1)
  have kp (j) (hj : Honest j) (y) (hy : y ∈ R.three j) : y.1 = D.e₃ j ∧ (j < q.i → y.2[(above j).idxOf q.i]? = some (z j)) := by
    obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
    cases hy.symm.trans (sent_of mj s hj (th j hj)).1
    refine ⟨rfl, fun lt => ?_⟩
    have := (real_parcel fine.1 mj.mem me.mem (mj.seat ▸ lt)).1
    have sj := mj.seat
    subst sj
    rw [this, outs, List.map_map, map_at _ (mem_above.2 lt), mj.mem.view.2.1, comp, mj.mem.two]
  have same (j y) (hj : Honest j) (hy : b.sent j q.i = some y) : y.2.1 = G.W.kem.dec (G.W.kem.gen (at' g (.draw q.sigma D.V₁ .kem))).2 y.1 := by
    obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
    obtain ⟨lt, k⟩ := (sent_of mj s hj (th j hj)).2.2.1 _ y hy
    have := (real_parcel fine.1 mj.mem me.mem (mj.seat ▸ lt)).2
    rwa [← k] at this
  have seat : Placed b R.ms q.i (R.ms q.i) := ⟨s.star, rfl, hi, fun j hj k => by
    have := s.seat j hj; rw [k, k₀] at this; exact (congrArg Prod.fst (Option.some.inj this)).symm.trans qi⟩
  obtain ⟨tk, ps, f1, f2, run⟩ := run_three (C' := C') (ld := ld) (rho := D.rho) (sid := D.sid)
    (k' := fun j => @ite _ (¬ Honest j) (propDecidable _) (gave g p q D.e₁ e₂ j) 0) o seat me.has kem t th ⟨kp, h0⟩ same (fun k =>
      ⟨k ▸ List.ne_nil_of_mem (mem_led fit.lead), (s.three' (k ▸ o2)).2, (sent_of me s hi ti).2.2.2 k⟩) (pairs g p q D.e₁ e₂ z) fun j ne => by
    split_ifs with hj
    · obtain ⟨y, y1, y2⟩ := pairs_at fine.1 s all th me hi hj ne
      exact ⟨y, y1, (congrArg Prod.snd y2).symm⟩
    · simp only [pairs, psOf, v0, vw, below_idx]
      by_cases lt : j < q.i <;> simp only [hj, lt, if_true, if_false, not_false_eq_true]
  rw [step_three, if_pos (by exact t)] at ev
  obtain ⟨m4, rfl⟩ := Prod.mk.inj (Option.some.inj ev)
  have fo : fourth g p q D.e₁ e₂ D.e₃ z = fourOf (plainly g) q.i q.rs D.V₂ (view₃ (plainly g) D.V₂ D.e₃) (pairs g p q D.e₁ e₂ z) := by
    rw [fourth, vw]
  rw [← fo] at run
  refine .inr ⟨_, _, _, run, ?_⟩
  refine corr_three (tk := tk) (ps := ps) (sh := R.shown || q.i = ld) (si := if q.i = ld then siAt (plainly g) q.i q.rs D.V₂ else b.si)
    (li := if q.i = ld then some fun j => (D.e₃ j).images else b.listed) c hR ex v rfl hi ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ rfl rfl f2 ?_ ?_
  swap
  · intro pid V₁ s; exact star_three s ex v len qi rfl hi hl rfl th h0 f1 fun k _ _ _ _ _ _ _ _ _ e => by
      cases e; exact if_neg (k ▸ List.ne_nil_of_mem (mem_led fit.lead))
  simp only [blank]
  rw [Message.four.inj m4]
  congr 1 <;> funext j <;> simp only [psOf, below_idx] <;> by_cases hj : Honest j <;> by_cases lt : j < q.i <;>
    simp only [hj, lt, if_true, if_false, not_true, not_false_eq_true, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals first | rfl | skip
  obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
  exact ((sent_of mj s hj (th j hj)).2.1 _ lt).symm
end Rime.BoundSessions.Keygen.Shell.Three
