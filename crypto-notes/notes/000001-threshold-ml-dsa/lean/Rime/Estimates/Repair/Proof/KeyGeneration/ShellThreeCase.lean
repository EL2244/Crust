import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourCase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellThreeCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellThreeRun
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Three
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On Rime.Estimates.Repair.Still.Keygen.Shell.Pl Rime.Estimates.Repair.Still.Keygen.Shell.One One Rime.Estimates.Repair.Still.Keygen.Shell.Four
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r : ℕ}
  {S F : Kept T} {R : Run G} {u : Up T} {b : Box' T} {p : Description G} {D : Data G} {pid : Dig}
theorem sent_of {a q s₂ e₂ E z bx x w'} (h : Both g S F p D b (R.ms a) a q s₂ e₂ E z bx x w') (s : Star g C' ld r S R u b pid D.V₁)
    (ha : Honest a) (he : R.e₂ = some D.e₂) : R.three a = some (D.e₃ a, (outs g p q D.e₁ e₂).map (·.1)) ∧ (∀ j, ¬ a < j → R.rest a j = []) ∧
    (∀ j, ∀ y ∈ b.sent a j, a < j ∧ (y.1, y.2.1) = encOf (plainly g) q.sigma D.V₂ j (D.e₂ j).ek) ∧
    (a = ld → ∃ ims y, b.image = some (D.V₂, ims, y) ∧ (D.e₃ a).images = some y) := by
  obtain ⟨V₂, hv, mk⟩ := s.made D.e₂ he
  obtain ⟨m, parcels, tr, ps, h1, h2, h3, h4, h5, h6⟩ := mk a ha
  have sa := h.seat
  have at2 := h.mem.at₄.three.two
  have e2 : (fun j => (e₂ j).1) = D.e₂ := funext h.mem.two
  have v1 := h.mem.view.1
  have v2 : V₂ = D.V₂ := by
    rw [← h.mem.view.2.1, v₂, v1, e2]; rw [eval_view] at hv; exact (Option.some.inj hv).symm
  have tx : at' g (.rho D.V₁ fun j => (D.e₂ j).coin) = (D.rho, D.sid) := by
    rw [← h.mem.view.2.2, tossOf, v1]; congr 2; funext j; rw [← h.mem.two j]
  subst v2
  rw [h.sigma, h.rs] at h1; rw [h.sigma] at h5; rw [h.rs] at h6
  rw [tx] at h1
  have h1' := (eval_made3 (reads g a) q.sigma q.rs D.V₂ D.rho D.sid D.e₂ a).symm.trans h1
  have pc : piecesOf (reads g a) a q.rs D.sid = some E := by
    have := at2.pieces; rw [h.mem.view.2.2, sa] at this; exact this
  rw [pc, Option.map_some] at h1'
  have k := Option.some.inj h1'
  simp only [Prod.mk.injEq] at k
  obtain ⟨hm3, hp3, -, -⟩ := k
  have d3 : D.e₃ a = m := by
    rw [← hm3, ← sa, ← h.mem.third]
    simp only [Shell.third, h.mem.view.2.1, h.mem.view.2.2, e2]
    rfl
  have d4 : (outs g p q D.e₁ e₂).map (·.1) = parcels := by
    rw [← hp3, outs, h.mem.view.2.1, sa]
    simp only [h.mem.two]; rfl
  refine ⟨by rw [h2, d3, d4], fun j l => by rw [h4 j, if_neg l], fun j y hy => ?_, fun k => ?_⟩
  · rw [Option.mem_def, h5 j] at hy
    split_ifs at hy with c
    cases hy
    exact ⟨c.2, rfl⟩
  · obtain ⟨-, ims, -, -, y, hy, hb⟩ := h6 k
    exact ⟨ims, y, hb, by rw [d3]; exact hy⟩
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
  have he : R.e₂ = some D.e₂ := by
    rw [(s.two i _ _ _ _ _ _ hi n1).1]; exact congrArg some (funext me.mem.two)
  have th : ∀ j, Honest j → (R.three j).isSome := fun j hj => by
    obtain ⟨V₂, -, mk⟩ := s.made D.e₂ he
    obtain ⟨_, _, _, _, -, h2, -⟩ := mk j hj
    rw [h2]; rfl
  have sn := (me.two s hi he).1
  have o : Open b := ⟨c.lost, c.won⟩
  have t := me.mem.at₄.three.test
  have kem : b.kem (R.ms i) = some D.V₁ := by
    have := c.kem (R.ms i) _ (by rw [alive, hm]; rfl); rw [← me.mem.view.1]; exact this
  obtain ⟨qi', v0, vw, tw⟩ : q.i = i ∧ view₁ (plainly g) p D.e₁ = D.V₁ ∧ v₂ g p D.e₁ e₂ = D.V₂ ∧ tossOf g p D.e₁ e₂ = (D.rho, D.sid) :=
    ⟨me.seat, me.mem.view⟩
  subst qi'
  rw [v0, vw] at t
  simp only [a', inst₃, blank, v0, vw, tw] at ev v ⊢
  have h0 : ∀ e' ∈ R.e₃, e' = D.e₃ := fun e' he => by
    obtain ⟨j, hj, n⟩ := s.first.2.1 e' he
    obtain ⟨y, n⟩ := Option.isSome_iff_exists.1 n
    obtain ⟨qj, _, _, _, _, _, _, _, mj⟩ := all j hj
    cases (mj.nth 2 y n).symm.trans mj.mem.at₄.three.nth
    exact Option.some.inj (he.symm.trans (s.three j _ _ _ _ _ hj n).1)
  have kp (j) (hj : Honest j) (y) (hy : y ∈ R.three j) : y.1 = D.e₃ j ∧ (j < q.i → y.2[(above j).idxOf q.i]? = some (z j)) := by
    obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
    cases hy.symm.trans (sent_of mj s hj he).1
    refine ⟨rfl, fun lt => ?_⟩
    have := (real_parcel fine.1 mj.mem me.mem (mj.seat ▸ lt)).1
    have sj := mj.seat
    subst sj
    rw [this, outs, List.map_map, map_at _ (mem_above.2 lt), mj.mem.view.2.1, comp, mj.mem.two]
  have same (j y) (hj : Honest j) (hy : b.sent j q.i = some y) : y.2.1 = G.W.kem.dec (G.W.kem.gen (at' g (.draw q.sigma D.V₁ .kem))).2 y.1 := by
    obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
    obtain ⟨lt, k⟩ := (sent_of mj s hj he).2.2.1 _ y hy
    have := (real_parcel fine.1 mj.mem me.mem (mj.seat ▸ lt)).2
    rwa [← k] at this
  have seat : Placed b R.ms q.i (R.ms q.i) := ⟨s.star, rfl, hi, fun j hj k => by
    have := s.seat j hj; rw [k, k₀] at this; exact (congrArg Prod.fst (Option.some.inj this)).symm.trans qi⟩
  obtain ⟨tk, ps, f1, f2, run⟩ := run_three (C' := C') (ld := ld) (rho := D.rho) (sid := D.sid)
    (k' := fun j => @ite _ (¬ Honest j) (propDecidable _) (gave g p q D.e₁ e₂ j) 0) o seat me.has kem t ⟨kp, h0⟩ same fun k =>
      ⟨k ▸ List.ne_nil_of_mem (mem_led fit.lead), (s.three' (k ▸ o2)).2, (sent_of me s hi he).2.2.2 k⟩
  rw [step_three, if_pos (by exact t)] at ev
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ev)
  refine .inr ⟨_, _, _, run, ?_⟩
  refine corr_three (tk := tk) (ps := ps) (sh := R.shown || q.i = ld) (si := if q.i = ld then siAt (plainly g) q.i q.rs D.V₂ else b.si)
    (li := if q.i = ld then some fun j => (D.e₃ j).images else b.listed) c hR ex v rfl hi ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ rfl rfl f2 ?_ ?_
  swap
  · intro pid V₁ s; exact star_three s ex v len qi rfl hi hl rfl th h0 f1
  simp only [blank]
  congr 1 <;> funext j <;> simp only [below_idx] <;> by_cases hj : Honest j <;> by_cases lt : j < q.i <;>
    simp only [hj, lt, if_true, if_false, not_true, not_false_eq_true, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals first | rfl | skip
  obtain ⟨qj, _, ej, _, _, _, _, _, mj⟩ := all j hj
  exact ((sent_of mj s hj he).2.1 _ lt).symm
end Rime.Estimates.Repair.Still.Keygen.Shell.Three
