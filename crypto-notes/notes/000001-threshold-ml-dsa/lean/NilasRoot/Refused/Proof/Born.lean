import NilasRoot.Refused.Statement.Born
import NilasRoot.Proof.Families
import Common.Threshold.Refused.Proof.Bearing
import Common.Threshold.Refused.Main
import Common.Threshold.Proof.Idle
/-! # Roots in the model that bears all corrupt parties -/
noncomputable section
namespace NilasRoot.Refused.Proof
open Classical Finset Function Common Common.Ladder Common.Threshold Common.Threshold.Refused.Proof
variable {O : Oracles} {τ : Types} {X : Scheme τ O.Z O.V}

theorem lost : Lost := by
  intro O τ X ι M C enc level Z₁ leaf holds forms View view read verify free Y
  refine ⟨fun i run h new aux u => by intro x; rw [desk]; exact if_pos (by rintro _ ⟨⟩), fun tol E o s label a => ?_⟩
  have v : Leaves Not (M.valid s.2.1.log level o.w) := leaves_bind (leaves_true _) fun _ _ y =>
    Nat.not_lt_zero _ (tol _ _ (y.2.2 _ (.next .first a)))
  unfold accepted
  cases Y.read o.m with
  | none => exact id
  | some f => exact leaves_bind (leaves_via (leaves_via (leaves_bind (P' := Not) v fun a ha => show Leaves Not (pure _) from fun y => ha y.1) _) _) fun a ha =>
      leaves_bind (leaves_true _) fun _ _ y => ha y.1
theorem kept : Kept := by
  intro O τ X ι M C enc level T T'
  refine ⟨?_, rfl, rfl, fun f g l => not_congr new_bearing, fun k m f g => congrArg (Prog.via _) ?_⟩
  · exact congrArg (fun h : (x : Threshold.Move X) → Config X → O.Code (x.Reply × Config X) =>
      ({ T.toChallenger with host := fun x s => (h x.1 s).via ι.place } : Challenger _)) answer_bearing
  · show (X.verify _ _ _ _ >>= _) >>= _ = _
    rw [LawfulMonad.bind_assoc]
    exact congrArg _ (funext fun v => by simp only [pure_bind, protects_bearing]; rfl)
theorem works {ι : sharedH.Among O} {M : Model X} {C enc level all c w}
    (h : (Root.scheme ι M C enc level).toChallenger.Works all c w) : (Root.born ι M C enc level).toChallenger.Works all c w :=
  (kept O τ X ι M C enc level).1 ▸ h
theorem born_le (ι : sharedH.Among O) (M : Model X) (C enc level B) :
    (Root.born ι M C enc level).forge B ≤ M.adv (.random O.ν) C (M.bearing.unapproved level) (inScheme B) :=
  (inScheme_holds _ _ _ ι M.bearing C enc level B).1.trans_eq (adv_bearing ..)

theorem le_forge (M : Model X) (C enc level) (B)
    (h : ∀ i, Leaves (fun o : τ.Key × Bytes × Forgery τ => o.2.2.origin.key = o.1 ∧ enc o.2.2.msg = o.2.1) (B i)) :
    M.adv (.random O.ν) C (M.unapproved level) (asThreshold B) ≤ (Root.threshold M C enc level).forge B := by
  let T := Root.threshold M C enc level
  let Inv (s : Config X × List T.Q) : Prop :=
    ∀ i run r, ⟨.step i run (.inl (.sign r)), nofun⟩ ∈ s.2 → s.1.log.Started i run (.sign r)
  have step (x s) (n : Inv s) : Leaves (fun r => Inv r.2) (T.logged.answer x s) := by
    rcases x with z | ⟨z | ⟨i, run, x⟩ | i | ⟨c, x⟩, hx⟩
    · exact fun _ => n
    · exact absurd rfl hx
    · refine leaves_map (leaves_ite ?_ ?_)
      · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) ?_
        rintro ⟨⟨y, t⟩, z⟩ -
        intro j run' r e
        rcases List.mem_cons.1 e with e | e
        · cases e; exact ⟨_, _, List.mem_cons_self⟩
        · obtain ⟨o, l, e⟩ := n j run' r e; exact ⟨o, l, List.mem_cons_of_mem _ e⟩
      · exact n
    · show Inv (_, s.2)
      split_ifs
      · exact fun j run r e => let ⟨o, l, e⟩ := n j run r e; ⟨o, l, List.mem_cons_of_mem _ e⟩
      · exact n
    · exact leaves_map (leaves_ite (leaves_all _ fun _ => n) n)
  rw [Root.forge, Challenger.adv, Model.adv, Model.game, Model.play, pr_lazy, pr_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_
  show _ ≤ win _ ((_ <$> _ <$> X.setup) >>= _) _
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine win_bind_mono _ _ _ ?_
  rintro ⟨⟨pub, state, shared⟩, U⟩ -
  show win _ ((_ <$> Prog.via _ _).serve M.answer _ >>= _) _ ≤ _
  rw [serve_map, serve_route, bind_map_left, serve_image (h := T.logged.answer) Prod.fst _ _ (_, []), bind_map_left]
  swap
  · rintro (z | x) s
    · rfl
    · exact (Ladder.bind_ret _).trans ((id_map _).symm.trans (Functor.map_map (x := M.answer x.1 s.1)
        (fun y => (y.1, y.2, if T.took x y.1 then x :: s.2 else s.2)) fun r => (r.1, r.2.1)).symm)
  refine win_bind_mono _ _ _ fun r hr => ?_
  obtain ⟨e, n⟩ := leaves_support (Witness.Idle.lv_serve Inv _ step _ _ (h _) fun i run r e => by simp at e) _ _ r hr
  show win _ (M.valid _ _ _ >>= _) _ ≤ win _ ((M.valid _ _ _ >>= _) >>= _) _
  rw [LawfulMonad.bind_assoc]
  refine win_bind_mono _ _ _ fun v _ => win_le_pure _ (p := pure _) ?_ _ _
  rintro ⟨a, b⟩
  exact ⟨⟨a, e⟩, not_not.2 fun h l t => b h l
    (trivial_for (fun c q _ _ ⟨i, hi, run, st⟩ => ⟨i, hi, run, n i run q (List.mem_filter.1 st).1⟩) t)⟩
theorem attained : Attained := by
  intro O τ X ι M C enc level A
  let T := Root.threshold M C enc level
  have j : T.joined ι (outOfScheme ι M C enc level A) = fun i => (fun f => (f.origin.key, enc f.msg, f)) <$> (A i).via fun
      | .oracle z => call (R := Two O.V T.R) (.inl z)
      | .step j run x => call (R := Two O.V T.R) (.inr ⟨.step j run x, nofun⟩)
      | .corrupt j => call (R := Two O.V T.R) (.inr ⟨.corrupt j, nofun⟩)
      | .ideal c x => call (R := Two O.V T.R) (.inr ⟨.ideal c x, nofun⟩) := funext fun i => by
    refine (via_map ..).trans (congrArg _ ((via_via ..).trans (congrArg (fun g => (A i).via g) (funext ?_))))
    rintro (z | _ | _ | _)
    · have e := congrArg (Prog.via fun y => call (R := Two O.V T.R) (.inl y)) (place_back ι (call z))
      rw [via_via] at e
      refine (via_via ..).trans (Eq.trans ?_ e)
      refine Eq.trans (congrArg (fun g => (ι.place z).via g) (funext ?_)) (congrArg (Prog.via _) (Ladder.bind_ret _).symm)
      rintro (y | y) <;> rfl
    all_goals rfl
  have back : inScheme (outOfScheme ι M C enc level A) = A := funext fun i => by
    rw [inScheme, j, asThreshold, via_map, via_via, Functor.map_map]
    refine (id_map _).trans ((congrArg (fun g => (A i).via g) (funext ?_)).trans (via_call _))
    rintro (_ | _ | _ | _) <;> rfl
  refine ⟨back, le_antisymm ((inScheme_holds _ _ _ ι M C enc level _).1.trans_eq (by rw [back])) ?_⟩
  refine (congrArg _ back.symm).trans_le ((le_forge M C enc level _ fun i => ?_).trans_eq (splits _ _ ι _ _).1.symm)
  rw [j]
  exact leaves_all _ fun _ => ⟨rfl, rfl⟩

/-- Above level 0, a message is new only while the first holding has fewer than `T` corrupt parties. -/
theorem few {M : Model X} {w : Log X} {did level f} (aux : τ.Aux) (l : level ≠ 0) (n : M.New w did false level f) :
    #{c ∈ f.origin.com.parties | ¬ M.Honest w f.origin c} < f.origin.com.T := by
  refine not_le.1 fun e => n _ .first ?_
  have en (P) : M.Enough w f.origin P := e.trans (card_le_card (monotone_filter_right _ fun _ _ => .inr))
  let r : Request τ := ⟨f.origin, ∅, f.msg, aux⟩
  fin_cases level
  · exact absurd rfl l
  · exact en _
  · exact ⟨r, ⟨rfl, rfl⟩, en _⟩
  · exact ⟨r, ⟨rfl, rfl⟩, en _, fun _ h => absurd h (notMem_empty _), nofun⟩
  · exact ⟨r, ⟨rfl, rfl⟩, en _, fun _ h => absurd h (notMem_empty _), nofun⟩
/-- Two goals of forgery, compared on the states that plays reach. -/
theorem adv_le_on {M : Model X} {C} {A : Adversary X (Forgery τ)} {I : Forgery τ × Config X → Prop} (hI : Leaves I (M.play C A))
    {P P' : Forgery τ → Config X → Prop} (h : ∀ f g, I (f, g) → P f g → P' f g) {win win' : Goal X (Forgery τ)}
    (e : ∀ f g, win f g = (· ∧ P f g) <$> X.verify g.log.pub f.origin.key f.msg f.sig)
    (e' : ∀ f g, win' f g = (· ∧ P' f g) <$> X.verify g.log.pub f.origin.key f.msg f.sig) (E) :
    M.adv E C win A ≤ M.adv E C win' A := by
  refine Prog.Le.pr E (Prog.Le.bind_leaves hI fun r i => ?_)
  show (win r.1 r.2).Le (win' r.1 r.2)
  rw [e, e']
  exact Prog.Le.bind fun v => Prog.Le.ret fun a => ⟨a.1, h _ _ i a.2⟩
theorem forged_eq (M : Model X) (level P f) (g : Config X) : M.forged level P f g =
    (· ∧ M.Protects g.log (strictAt level) f.origin ∧ P g.log f) <$> X.verify g.log.pub f.origin.key f.msg f.sig := by
  show (X.verify _ _ _ _ >>= _) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  exact congrArg _ (funext fun v => by simp only [pure_bind, and_assoc]; rfl)
end NilasRoot.Refused.Proof
