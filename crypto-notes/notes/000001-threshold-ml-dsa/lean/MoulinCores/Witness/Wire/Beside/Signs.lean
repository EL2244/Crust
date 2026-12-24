import MoulinCores.Witness.Wire.Beside.Mirror
import MoulinCores.Witness.Wire.Signs
import MoulinCores.Witness.Beside
import MoulinCores.Proof.Profiles

/-! # Signing on messages of the second kind beside corrupt signers that follow the steps -/
noncomputable section
namespace MoulinCores.Wire.Witness.Beside
open Common Common.KeyOnly Finset Function Classical
open Run (Fine Calm Permits Joint map_mapM)
variable {p : Profile}

/-- The clerk can serve the run. -/
theorem fine (C : Finset p.Party) (v : Choices p) (help) (msg : Bytes) : Fine v.crew (2, 0) (· ≠ none) (drive C v help msg) := by
  let ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
  have drop (x : Call p) (hx : Permits v.crew (2, 0) x) : Calm v.crew (2, 0) (ask x >>= fun _ => pure ()) := ⟨hx, fun _ => ⟨rfl, trivial⟩⟩
  have all (n) (x : p.Party → Act p) (hx : ∀ j, Permits v.crew (2, 0) (.act n (x j))) :
      Calm v.crew (2, 0) ((p.signers v.crew \ C).toList.forM fun j => ask (.act n (x j)) >>= fun _ => pure ()) := .forM (fun j => drop _ (hx j)) _
  have one {α : Type} {Good : α → Prop} (x : Call p) (hx : Permits v.crew (2, 0) x) {f : Adversary p α} (hf : Fine v.crew (2, 0) Good f) :
      Fine v.crew (2, 0) Good (ask x >>= fun _ => f) := .inl ⟨hx, fun _ => ⟨rfl, hf⟩⟩
  have stage : Calm v.crew (2, 0) (do
      let r ← (p.signers v.crew \ C).toList.mapM fun j => (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0)))
      (p.signers v.crew \ C).toList.forM fun j =>
        ask (.act 2 (.tell 0 j (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))) >>= fun _ => pure ()) := by
    let π (r : Vec 6 Fq × Option (Fp × Prop × Option Dither)) : Vec 6 Fq × Fp := (r.1, r.2.elim 0 (·.1))
    have := (Calm.mapM (c := v.crew) (a₀ := (2, 0)) (f := fun j => π <$> (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0))))
      (fun j => ⟨trivial, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) (p.signers v.crew \ C).toList).bind fun r =>
        all 2 (.tell 0 · (r.map (·.1)).sum (r.getLastD (π (0, none))).2) fun _ => trivial
    have e (r : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) : (r.map π).map (·.1) = r.map (·.1) ∧
        (r.map π).getLastD (π (0, none)) = π (r.getLastD (0, none)) := ⟨List.map_map, List.getLastD_map⟩
    simp only [map_mapM, bind_map_left] at this
    refine cast (congrArg (Calm v.crew (2, 0)) (congrArg _ (funext fun r => ?_))) this
    erw [(e r).1, (e r).2]
  unfold drive
  refine .inl ⟨trivial, fun k => ⟨rfl, ?_⟩⟩
  rcases k with _ | k
  · trivial
  simp only [LawfulMonad.bind_assoc]
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_))
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_))
  refine one _ (by exact rfl) ((all _ _ fun _ => by exact trivial).fine fun _ => (Calm.forM (fun _ => drop _ (by exact trivial)) _).fine fun _ => one _ (by exact trivial) ?_)
  refine (Calm.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _).fine fun d => one _ (by exact trivial) ((all _ _ fun _ => by exact trivial).fine fun _ => ?_)
  refine (Calm.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _).fine fun w => (all _ _ fun _ => by exact trivial).fine fun _ => ?_
  refine (Calm.forM (fun _ => stage) _).fine fun _ => (all _ _ fun _ => by exact rfl).fine fun _ => .inr ⟨trivial, fun r => ?_, fun r hr => ?_⟩
  · rcases r with _ | _ | z
    · trivial
    · trivial
    · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
      exact fun _ _ _ _ _ _ _ _ => trivial
  · rcases r with _ | _ | z
    exacts [⟨none, rfl, not_not.2 rfl⟩, ⟨none, rfl, not_not.2 rfl⟩, (hr trivial).elim]

theorem fine_follow (ν) (C : Finset p.Party) (v : Choices p) (msg : Bytes) : Fine v.crew (2, 0) (· ≠ none) (follow ν C v msg) := by
  unfold follow
  refine (Calm.mapM (fun j => ?_) _).fine fun help => fine C v help msg
  exact fun _ _ => trivial

variable {R : Rings p} {ε : ℝ} {C C' : Finset p.Party} {N : Counts}
theorem joint (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (v : Choices p) (help) (msg : Bytes) (ok : p.Ok) (hR : R.Ok ε)
    (hs : C ⊆ C') (hC : #C' = p.f) (hN : 1 ≤ N.tests) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.2.1 = r.2 ∧ r'.2.1.book.signed = r.1.2.signed)
      (fixed H ((around C N (drive C v help msg)).serve (keeper key) {}))
      (fixed (oracles H g) (played C C' N key (onMessages C v.crew R (drive C v help msg)))) := by
  rw [around_eq, played_eq]
  exact .map _ _ (joint_runs (fine C v help msg) ok hR hs hC hN)

theorem asOften : AsOften := fun _ _ _ _ _ H g key _ v help msg _ ok hR hs hC hN =>
  (joint H g key v help msg ok hR hs hC hN).event fun _ _ ⟨a, b, c⟩ ⟨σ, e, h⟩ => ⟨σ, (a (e ▸ nofun)).trans e, b ▸ c ▸ h⟩

theorem signs : Signs := fun p _ _ C _ H g key N v help msg ok hR hs hC t t' hl hu k₁ k₂ kt h5 h13 r hr => by
  obtain ⟨u, hu', a, b, c⟩ := (joint H g key v help msg ok hR hs hC t').right hr
  have := signsBeside p C H key N v help msg ok (hC ▸ card_le_card hs) t t' hl hu k₁ k₂ kt h5 h13 u hu'
  simp only [b, c]
  exact ⟨this.1, fun t₁ t₂ t₃ t₄ t₅ t₆ => let ⟨e, va⟩ := this.2 t₁ t₂ t₃ t₄ t₅ t₆; ⟨(a (e ▸ nofun)).trans e, va⟩⟩

/-- The call names no move of a centre. -/
def Unmoved : Bytes ⊕ Call p → Prop | .inr (.act _ (.enter _ _ _ δ)) => δ = 0 | _ => True
theorem unmoved (ν) (C : Finset p.Party) (v : Choices p) (msg : Bytes) : Follow.All Unmoved (follow ν C v msg) := by
  have one {α : Type} (x : Call p) (hx : Unmoved (.inr x)) {f : x.Reply → Adversary p α} (hf : ∀ r, Follow.All Unmoved (f r)) :
      Follow.All Unmoved (call (R := Two (fun _ => Out) Call.Reply) (.inr x) >>= f) := ⟨hx, hf⟩
  have all (n) (x : p.Party → Act p) (hx : ∀ j, Unmoved (.inr (.act n (x j)))) : Follow.All Unmoved ((p.signers v.crew \ C).toList.forM fun j =>
      call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inr (.act n (x j))) >>= fun _ => pure ()) := .forM (fun j => one _ (hx j) fun _ => .pure ()) _
  unfold follow drive
  refine .bind (.mapM (fun _ => by exact fun _ _ => trivial) _) fun help => one _ (by exact trivial) fun k => ?_
  rcases k with _ | k
  · trivial
  simp only [LawfulMonad.bind_assoc]
  refine one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => ?_
  refine one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => ?_
  refine one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ =>
    (Follow.All.forM (fun _ => one _ (by exact trivial) fun _ => .pure ()) _).bind fun _ => one _ (by exact trivial) fun _ => ?_
  refine (Follow.All.mapM (fun _ => .map (.call (by exact rfl)) _) _).bind fun d => one _ (by exact trivial) fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => ?_
  refine (Follow.All.mapM (fun _ => .map (.call (by exact trivial)) _) _).bind fun w => (all _ _ fun _ => by exact trivial).bind fun _ => ?_
  refine (Follow.All.forM (fun _ => (Follow.All.mapM (fun _ => .map (.call (by exact trivial)) _) _).bind fun _ => all _ _ fun _ => by exact trivial) _).bind
    fun _ => (all _ _ fun _ => by exact trivial).bind fun _ => one _ (by exact trivial) fun r => ?_
  rcases r with _ | _ | z
  · trivial
  · trivial
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
      ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
/-- With no move, the sampler of exact noise is the vault. -/
theorem fixed_exact (ok : p.Ok) (H : Bytes → Out) (key : Key) {α : Type} {A : Adversary p α} (h : Follow.All Unmoved A) :
    fixed H ((around C N A).serve (Hash.besideHost (Vault.sampled (p.noise · 0) key)) {}) = fixed H ((around C N A).serve (keeper key) {}) := by
  rw [Follow.keeper_eq, Follow.fixed_serve, Follow.fixed_serve, Honest.around_eq, lawWith_serve, lawWith_serve]
  refine congrArg _ (h.law (fun x hx => ?_) _)
  by_cases e : Follow.Calm x
  · exact (Follow.host_eq (ans := Vault.sampled (p.noise · 0) key) ok (fun y hy => by cases y <;> first | rfl | exact (hy trivial).elim) x e).trans
      (Follow.host_eq (ans := Vault.answer key) ok (fun _ _ => rfl) x e).symm
  · rcases x with x | _ | _ | ⟨n, x⟩ | _ | _ <;> try exact (e (by first | trivial | exact not_false)).elim
    cases x with
    | enter i j E δ =>
      obtain rfl : δ = 0 := hx
      funext ⟨B, V⟩
      simp only [Common.under, Honest.signers, Book.step]
      split
      · simp only [Book.act]; split_ifs <;> rfl
      · rfl
    | _ => exact (e not_false).elim
/-- The run of `signsWith` with exact noise is a run beside the vault. -/
theorem signsWith_exact (ok : p.Ok) (v : Choices p) (msg : Public → Bytes) : Pr (signsWith (p.noise · 0) C N v msg) =
    Pr (sample (ideal Stock.key) >>= fun key => (around C N (follow (p.noise · 0) C v (msg key.pub))).serve (keeper key) {} >>= fun r =>
      pure (r.1.1 ≠ none)) := by
  have e (H) : fixed H (signsWith (p.noise · 0) C N v msg) = fixed H (sample (ideal Stock.key) >>= fun key =>
      (around C N (follow (p.noise · 0) C v (msg key.pub))).serve (keeper key) {} >>= fun r => pure (r.1.1 ≠ none)) := by
    simp only [Follow.signsWith_eq, Follow.runWith, Threshold.Witness.fixed_bind, fixed_exact ok H _ (unmoved ..)]
  have le {x y : P Prop} (h : ∀ H, fixed (V := fun _ => Out) H x = fixed H y) : Pr x ≤ Pr y :=
    (Profiles.lift_sum (ι := Unit) x (fun _ => y) fun H => by rw [Fintype.sum_unique, h H]).trans_eq (Fintype.sum_unique _)
  exact le_antisymm (le e) (le fun H => (e H).symm)

variable {α : Type}
/-- Beside random oracles, a program that the clerk can serve has a result on messages at least as often as on the ideal steps. -/
theorem random (ok : p.Ok) (hR : R.Ok ε) (hs : C ⊆ C') (hC : #C' = p.f) (hN : 1 ≤ N.tests) (c) (A : Key → Adversary p (Option α))
    (hA : ∀ key, Fine c (2, 0) (· ≠ none) (A key)) :
    Pr (sample (ideal Stock.key) >>= fun key => (around C N (A key)).serve (keeper key) {} >>= fun r => pure (r.1.1 ≠ none)) ≤
    Pr (sample (ideal Stock.key) >>= fun key => aside Table.law (played C C' N key (onMessages C c R (A key))) >>=
      fun r => pure (r.1 ≠ none)) := by
  have no {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : lazy ν (pure False) (fun _ => none) True = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have no' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure False) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  let run (key : Key) := (around C N (A key)).serve (keeper key) {}
  let c (key : Key) := played C C' N key (onMessages C c R (A key))
  have joint (H g key) : Joint (fun r r' => r.1.1 ≠ none → r'.1 = r.1.1) (fixed H (run key)) (fixed (oracles H g) (c key)) := by
    rw [show run key = _ from rfl, around_eq, show c key = _ from rfl, played_eq]
    exact .map _ _ ((joint_runs (hA key) ok hR hs hC hN).mono fun _ _ h => h.1)
  have h := Whole.lift (fun _ : Bytes => unif Out) (sample (ideal Stock.key) >>= fun key => run key >>= fun r => pure (r.1.1 ≠ none))
    (sample (ideal Stock.key) >>= fun key => aside Table.law (c key) >>= fun r => pure (r.1 ≠ none)) (pure False) (pure False) 1 0 fun H => by
    simp only [no', add_zero, one_mul, Threshold.Witness.fixed_bind, ← mean_ind_true, mean_bind]
    refine mean_mono _ fun key _ => ?_
    have := Whole.lift Table.law (sample ((fixed H (run key)).map (·.1.1 ≠ none))) ((·.1 ≠ none) <$> Run.onTables H (c key))
      (pure False) (pure False) 1 0 fun g => by
      simp only [no', add_zero, one_mul, Threshold.Witness.fixed_map, Run.fixed_onTables]
      rw [show fixed g (sample _) = _ from PMF.bind_pure _, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind, mean_ind]
      exact (joint H g key).event fun _ _ a e => (a e).symm ▸ e
    simp only [no, add_zero, one_mul] at this
    rw [show lazy Table.law (sample _) _ = _ from PMF.bind_pure _, show (·.1 ≠ none) <$> Run.onTables H (c key) = Run.onTables H ((·.1 ≠ none) <$> c key) from
      (via_map ..).symm, ← Run.fixed_keeps, serve_map, Functor.map_map, Threshold.Witness.fixed_map, ← mean_ind_true, ← mean_ind_true, mean_map,
      mean_map] at this
    simp only [aside, Threshold.Witness.fixed_map, mean_map]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)) (this.trans (le_of_eq (mean_congr _ fun _ _ => (mean_pure ..).symm)))
  simp only [no, add_zero, one_mul] at h
  simp only [← Common.law_eq_lazy] at h
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

theorem atRandom : AtRandom := fun _ _ _ C _ _ v msg ok hR hs hC hN =>
  (signsWith_exact ok v msg).trans_le (random ok hR hs hC hN v.crew _ fun key => fine_follow _ C v (msg key.pub))

open MoulinCores.Witness (inRuns) in
/-- **On the row 17 of 25, nine honest signers sign on messages beside eight corrupt ones that follow the steps.** -/
theorem inRuns_beside : ∃ R : Rings inRuns, R.Ok (bits 252) ∧ ∀ c : inRuns.Crew, ∃ C ⊆ inRuns.signers c, #C = 8 ∧
    ∃ v : Choices inRuns, v.crew = c ∧ ∀ msg, 0.083 ≤ Pr (signsBy C R C ⟨1, 1⟩ v msg) := by
  obtain ⟨ok, ⟨R, hR, -⟩, -⟩ := inRuns_rings.1
  refine ⟨R, hR, fun c => ?_⟩
  obtain ⟨C, hC, n⟩ := MoulinCores.Witness.full_set ok c
  obtain ⟨s, h0, hu, hb⟩ := MoulinCores.Witness.points_beside ok c n.le 0
  refine ⟨C, hC, n, ⟨c, 0, 0, s, ()⟩, rfl, fun msg => le_trans ?_ (atRandom _ R _ C C _ _ msg ok hR Subset.rfl n le_rfl)⟩
  have := (rateBeside inRuns C ⟨1, 1⟩ ⟨c, 0, 0, s, ()⟩ msg _ ok ⟨rfl, rfl, Rate.least_priced rfl, fun _ => le_rfl⟩ n.le le_rfl le_rfl
    (fun j hj => (h0 j hj).1) hu hb (.inl rfl)).1 ⟨rfl, rfl, rfl⟩
  have prod : 0.6 * 0.87 ≤ keyShare * challengeShare :=
    mul_le_mul MoulinCores.Witness.shares.1 MoulinCores.Witness.shares.2 (by norm_num) (by linarith [MoulinCores.Witness.shares.1])
  have small : bits 20 ≤ 1e-6 := by rw [Join.bits_ofNat]; norm_num
  nlinarith

/-- **A block opens once its honest openers have sent.** With zero as the named points, the messages of any set of honest signers that holds the honest
openers of a place sum to the low part there. -/
theorem opens_alone {g : (z : Table R) → z.Val} {J : Job R} (h : Fits C C' J ε) (z : Blank J) {S : Finset p.Party}
    (hS : S ⊆ p.signers J.setting.crew \ C) (a v) {i : Place} (hi : p.openers J.setting.crew (p.slot i) \ C ⊆ S) :
    (∑ j ∈ S, sent g C C' J j (.stage a (p.stage (p.slot i)) v)).1 i = J.low v.chal i := part_low h z hS a _ v rfl hi

end MoulinCores.Wire.Witness.Beside
