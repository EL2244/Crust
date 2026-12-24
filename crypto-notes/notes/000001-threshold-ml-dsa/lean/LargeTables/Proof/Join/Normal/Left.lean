import LargeTables.Proof.Join.Normal.Tables

/-! # The game over the functionality, on one family of oracles -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables.Run.Normal (keeps_inl keeps_inr mean_aside accepts_via)
open MoulinTables (Shares)
open scoped ENNReal
namespace Normal
variable {p : Profile} {F : Frame p} {α β σ : Type} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair)

/-- The host in served. -/
def codeOf (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire : (z : Wire.Table F.rings) → O F z.Val) :
    (x : ((F.setting.Both ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings) → σ → O F (Two (Two (Two (Both.Ans _) fun _ => Out) Table.Val) Wire.Table.Val x × σ)
  | .inl (.inl (.inl z)), s => e z s | .inl (.inl (.inr z)), s => (·, s) <$> onHash z | .inl (.inr z), s => (·, s) <$> onKeys z
  | .inr z, s => (·, s) <$> wire z
theorem served_eq (c : F.Code F.setting.Both (Both.Ans _) α) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire) (s : σ) :
    served c e wire s = c.serve (codeOf e wire) s := by
  rfl
/-- The host in whole. -/
def hostOf (k : (x : Move' F) → σ → O F (x.Ans × σ)) : (x : Bytes ⊕ Move' F) → σ → O F (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) x × σ)
  | .inl z, s => (·, s) <$> onHash z | .inr x, s => k x s
theorem whole_eq (P : Acts F α) (k : (x : Move' F) → σ → O F (x.Ans × σ)) (s : σ) : Over.whole P k s = P.serve (hostOf k) s := by
  rfl
/-- The functionality as code on its hash. -/
def both : (x : F.setting.Both) → F.setting.Func → F.setting.Code (Both.Ans _ x × F.setting.Func)
  | .inl c => user C X.profile c | .inr c => adversary C C' c
theorem func_answer : (func C C' X.profile).answer = Common.under (ro (Hash.law _)) (both C C' X) := by
  unfold func; dsimp only [Env.served]; congr 1; funext x; rcases x with x | x <;> rfl
theorem engine_eq (z) (f) : engineL C C' X z f = onPrime (both C C' X z f) := by rcases z with z | z <;> rfl

theorem runs_abs (x : F.Code F.setting.Both (Both.Ans _) α) (f) (a b c d e) :
    (lawWith (Common.under (Common.under (Common.under (Common.under (ro (Hash.law _)) (both C C' X)) (keeps fun _ => unif Out)) (keeps Table.law))
      (keeps Wire.Table.law)) x (d, c, b, f, a)).map (fun r => (r.1, r.2.2.2.2.1, J r.2.2.2.2.2 r.2.2.2.1 r.2.2.1 r.2.1 e)) =
    lawWith (Common.under (ro law) (codeOf (engineL C C' X) onWire)) x (f, J a b c d e) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ × _ => (s.2.2.2.1, J s.2.2.2.2 s.2.2.1 s.2.1 s.1 e)) (fun z s => ?_) x (d, c, b, f, a)
  obtain ⟨d, c, b, f, a⟩ := s
  rcases z with ((u | z) | z) | z
  · rw [keeps_inl, keeps_inl, keeps_inl]
    simp only [Common.under, codeOf, engine_eq, primed, PMF.map_comp]; rfl
  · rw [keeps_inl, keeps_inl, keeps_inr]
    simp only [Common.under, codeOf, lawWith_map, roHash, PMF.map_comp]; rfl
  · rw [keeps_inl, keeps_inr]
    simp only [Common.under, codeOf, lawWith_map, roKeys, PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [Common.under, codeOf, lawWith_map, roWire, PMF.map_comp]; rfl

theorem left_gen (dealer : Bool) (P : Acts F β) (last : β × F.Home → Common.P Prop) :
    (func C C' X.profile).Pr (closed (runs C C' N F.runPorts dealer ν P >>= fun r => (last r).via fun z =>
      call (R := Two (Both.Ans F.setting) fun _ => Out) (.inr z))) =
    (Over.odds (runL C C' N X ν dealer P >>= fun r => (last r).via onHash)).toReal := by
  have e (y : Prog F.setting.Both (Both.Ans _) Prop) : (func C C' X.profile).Pr y =
      (mean (lawWith (Common.under (ro (Hash.law _)) (both C C' X)) y ({}, fun _ => none)) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean, func_answer]
    exact congrArg ENNReal.toReal ((mean_map _ _ _).trans (mean_pure _ _))
  rw [e, odds_eq]
  refine congrArg ENNReal.toReal ?_
  rw [closed, mean_aside, runs, runL, bind_assoc, bind_assoc, mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [mean_lawWith_seq, mean_aside, mean_aside]
  let φ (r : (β × F.Home) × F.setting.Func × Tab (ZV F)) : ℝ≥0∞ := mean (lawWith (ro law) ((last r.1).via onHash) r.2.2) fun y => ind y.1
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (runs_abs C C' X _ _ _ _ _ _ fun _ => none))).trans ?_)
  · obtain ⟨r, d, c, b, f, a⟩ := r
    simp only [φ, hashedP, mean_map]
    rw [lawWith_via]
    have := lawWith_abs (h := ro fun _ : Bytes => unif Out) (fun b : Tab fun _ : Bytes => Out => (b, f, a))
      (h' := fun x s => lawWith (Common.under (Common.under (ro (Hash.law _)) (both C C' X)) (keeps fun _ => unif Out))
        (call (R := Two (Both.Ans F.setting) fun _ => Out) (.inr x)) s) (fun z b => by rw [lawWith_call, keeps_inr]) (last r) b
    rw [← this, mean_map]
  rw [J_none]
  refine (mean_lawWith_serve (ro law) (codeOf (engineL C C' X) onWire) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [whole_eq, serve_serve_pair, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, Frame.hashed, serve_call, codeOf, hostOf, Functor.map_map]
  · rw [← served_eq]; rfl

/-- The last test, on H alone. -/
def lastL (r : (Bytes × Sig) × F.Home) : Common.P Prop := match r.2.desk.book.key with
  | some k => do pure (r.2.split ∨ (← accepts call 55 k.pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.desk.book.signed)
  | none => pure False
theorem left_normal (dealer : Bool) (P : F.Runner) : onRuns C C' N X dealer ν P = (Over.odds (gameL C C' N X ν dealer P)).toReal := by
  have := left_gen C C' N X ν dealer P lastL
  rw [onRuns, play, gameL]
  convert this using 4 <;> funext r
  · obtain ⟨⟨m, s⟩, h⟩ := r
    simp only [lastL]
    split
    · rename_i k hk; simp only [hk, via_bind, via_pure, ← accepts_via]
    · rename_i hk; simp only [hk, via_pure]
  · simp only [lastL, winsL]
    split
    · rename_i k hk; simp only [hk, via_bind, via_pure, ← accepts_via]
    · rename_i hk; simp only [hk, via_pure]
theorem left_event (dealer : Bool) (P : Acts F α) (E : F.Home → Prop) :
    (func C C' X.profile).Pr (closed ((fun r => E r.2) <$> runs C C' N F.runPorts dealer ν P)) =
    (Over.odds ((fun r => E r.2) <$> runL C C' N X ν dealer P)).toReal := by
  have := left_gen C C' N X ν dealer P fun r => pure (E r.2)
  simpa only [via_pure, bind_pure_comp] using this
end Normal
end LargeTables.Run
