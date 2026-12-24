import KeyMoves.Proof.EngineWire

/-! # The three translators as one host on the oracles of a working key -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends
open MoulinTables.Run.Frame (Copy Turn)
open MoulinCores.Wire.Relay (both mean_aside)
open scoped ENNReal
namespace IdealAt

theorem under_abs {Y Y' σ τ τ' : Type} {A : Y → Type} {A' : Y' → Type} {h : (x : Y') → τ → PMF (A' x × τ)} {h' : (x : Y') → τ' → PMF (A' x × τ')}
    (abs : τ → τ') (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (k : (x : Y) → σ → Prog Y' A' (A x × σ)) (x : Y) (s : σ × τ) :
    (under h k x s).map (fun r => (r.1, r.2.1, abs r.2.2)) = under h' k x (s.1, abs s.2) := by
  rw [under, under, ← lawWith_abs abs e, PMF.map_comp, PMF.map_comp]; rfl
theorem law_fixed {Y σ α : Type} {A : Y → Type} (h : (x : Y) → σ → PMF (A x × σ)) (g : Bytes → Out) (c : P α) (s : σ) :
    lawWith h (c.via fun z => pure (g z)) s = (fixed (V := fun _ => Out) g c).map (·, s) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, pure_bind, fixed_bind, fixed_call, PMF.pure_bind]; exact ih _

variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) {α : Type}
abbrev Cells := Common.Tab (Team.Own.Val t)
def hashOf (T : Cells t) : Common.Tab (SeedEngine.Setting.Hash.Ans t.G) := fun z => T (.inl (.inl z))
def tableOf (T : Cells t) : Relay.Cells t.F.R := fun z => T (.inl (.inr z))
theorem ro_hash (z) (T : Cells t) : (ro (Team.Own.law t) (.inl (.inl z)) T).map (fun r => (r.1, hashOf t r.2, tableOf t r.2)) =
    (ro (SeedEngine.Setting.Hash.law _) z (hashOf t T)).map fun r => (r.1, r.2, tableOf t T) := by
  rcases h : T (.inl (.inl z)) with _ | v
  · rw [ro_none _ h, ro_none _ (T := hashOf t T) h, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => by simp [tableOf])))
    by_cases e : y = z
    · subst e; simp [hashOf]
    · simp [hashOf, e]
  · rw [ro_some _ h, ro_some _ (T := hashOf t T) h, PMF.pure_map, PMF.pure_map]
theorem ro_table (z) (T : Cells t) : (ro (Team.Own.law t) (.inl (.inr z)) T).map (fun r => (r.1, hashOf t r.2, tableOf t r.2)) =
    (ro Table.law z (tableOf t T)).map fun r => (r.1, hashOf t T, r.2) := by
  rcases h : T (.inl (.inr z)) with _ | v
  · rw [ro_none _ h, ro_none _ (T := tableOf t T) h, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => by simp [hashOf]) (funext fun y => ?_)))
    by_cases e : y = z
    · subst e; simp [tableOf]
    · simp [tableOf, e]
  · rw [ro_some _ h, ro_some _ (T := tableOf t T) h, PMF.pure_map, PMF.pure_map]

/-- Hash, book and vault, and the oracles. -/
def low : (x : (Bytes ⊕ MoulinTables.Call t.p) ⊕ t.Own) → Book t.p × Vault t.p →
    t.OwnCode (Two (Two (fun _ => Out) MoulinTables.Call.Reply) (Team.Own.Val t) x × Book t.p × Vault t.p)
  | .inl (.inl z), b => pure (g z, b) | .inl (.inr y), b => t.stepBook Q key g y b | .inr z, b => (·, b) <$> t.own z
def ask := call (R := Two (Two (fun _ : Bytes => Out) (MoulinTables.Call.Reply (p := t.p))) (Team.Own.Val t))
def embed : (z : (Bytes ⊕ MoulinTables.Call t.p) ⊕ Table t.F.R) → t.Down (Two (Two (fun _ => Out) MoulinTables.Call.Reply) Table.Val z)
  | .inl z => ask t (.inl z) | .inr z => ask t (.inr (.inl (.inr z)))
def mid : (x : (Bytes ⊕ Wire.Move t.F.R) ⊕ t.G.Hash) → Desk t.F.R × Notes t.F.R →
    t.Down (Two (Two (fun _ => Out) Move.Reply) (SeedEngine.Setting.Hash.Ans _) x × Desk t.F.R × Notes t.F.R)
  | .inl (.inl z), d => (·, d) <$> ask t (.inl (.inl z))
  | .inl (.inr y), d => (Wire.relay t.C t.C'.1 Q y d).via (embed t)
  | .inr z, d => (·, d) <$> ask t (.inr (.inl (.inl z)))
def copies : (x : Bytes ⊕ t.F.Turn t.C t.C' t.G.Adv) → t.F.Copy t.C t.C' →
    t.F.Relay t.C t.C' (Two (fun _ => Out) (Turn.Reply ℕ (SeedEngine.Setting.Adv.Ans _)) x × t.F.Copy t.C t.C')
  | .inl z, c => (·, c) <$> MoulinTables.Run.Frame.relay (.inl z) | .inr y, c => Copy.move t.X y c
def sims : (x : t.Ask) → t.G.Sim → t.F.RunPlayer t.C t.C' (Team.Ask.Reply t x × t.G.Sim)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) (Turn.Reply ℕ (SeedEngine.Setting.Adv.Ans _))) (.inl z)
  | .inr x, s => t.through x s
theorem down_eq (x s) : t.down Q x s = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
    ((t.through x s.1.1).serve (copies t) s.1.2).serve (mid t Q) s.2 := by
  unfold Team.down
  congr! 3
theorem through_eq (P : t.F.MailPlayer t.C t.C' α) : MoulinTables.Run.Frame.through t.X P = Prod.fst <$> P.serve (sims t) t.start.1.1 := by
  refine congrArg (fun h => Prod.fst <$> P.serve (σ := t.G.Sim) h t.start.1.1) (funext fun x => funext fun s => ?_)
  rcases x with z | z | _ | _ | _ | _ | _ | _ | _ | _ | _ | z | _ | _ | _
  case inr.start => exact congrArg (_ >>= ·) (funext (by rintro (_ | ⟨_, _⟩) <;> rfl))
  all_goals rfl
theorem translate_eq (P : t.F.RunPlayer t.C t.C' α) : MoulinTables.Run.Frame.translate t.X P =
    Prod.fst <$> aside (SeedEngine.Setting.Hash.law _) (P.serve (copies t) t.start.1.2) := by
  unfold MoulinTables.Run.Frame.translate
  congr 3
  funext x s; cases x <;> rfl

abbrev ground := under (ro (Team.Own.law t)) (low t Q key g)
theorem ground_left (y) (u : (Book t.p × Vault t.p) × Cells t) :
    ground t Q key g (.inl y) u = (Relay.ideal' g t.C t.C'.1 Q key y u.1).map fun r => (r.1, r.2, u.2) := by
  rcases y with z | y
  · simp only [under, low, lawWith_pure, PMF.pure_map, Relay.ideal']
  · simp only [under, low, Team.stepBook, lawWith_map, law_fixed, PMF.map_comp, Relay.ideal']
    rw [fixed_lawWith, Relay.keeper_eq]; rfl
theorem ground_right (z) (u : (Book t.p × Vault t.p) × Cells t) :
    ground t Q key g (.inr z) u = (ro (Team.Own.law t) z u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [under, low, Team.own, lawWith_map, lawWith_call, PMF.map_comp]; rfl
/-- The state of the hosts of the three games. -/
def parts (u : (Desk t.F.R × Notes t.F.R) × (Book t.p × Vault t.p) × Cells t) : Common.Tab (SeedEngine.Setting.Hash.Ans t.G) × Relay.Right t.F.R :=
  (hashOf t u.2.2, u.1, tableOf t u.2.2, u.2.1)
theorem relayed (c : Wire.Relay t.F.R α) (u : (Book t.p × Vault t.p) × Cells t) :
    (lawWith (ground t Q key g) (c.via (embed t)) u).map (fun r => (r.1, hashOf t r.2.2, tableOf t r.2.2, r.2.1)) =
      (lawWith (Relay.above g t.C t.C'.1 Q key) c (tableOf t u.2, u.1)).map fun r => (r.1, hashOf t u.2, r.2) := by
  let K (z) (s : Common.Tab (SeedEngine.Setting.Hash.Ans t.G) × Relay.Cells t.F.R × Book t.p × Vault t.p) :=
    (Relay.above g t.C t.C'.1 Q key z s.2).map fun r => (r.1, s.1, r.2)
  rw [lawWith_via, lawWith_abs (fun s : (Book t.p × Vault t.p) × Cells t => (hashOf t s.2, tableOf t s.2, s.1)) (h' := K),
    lawWith_abs (fun s => (hashOf t u.2, s)) (h' := K) fun _ _ => rfl]
  rintro (y | z) s
  · simp only [embed, ask, lawWith_call, ground_left, K, Relay.above, both, PMF.map_comp]; rfl
  · simp only [embed, ask, lawWith_call, ground_right, K, Relay.above, both, PMF.map_comp]
    have := congrArg (PMF.map fun r => (r.1, r.2.1, r.2.2, s.1)) (ro_table t z s.2)
    simp only [PMF.map_comp] at this
    exact this
theorem mid_abs (x) (u : (Desk t.F.R × Notes t.F.R) × (Book t.p × Vault t.p) × Cells t) :
    (under (ground t Q key g) (mid t Q) x u).map (fun r => (r.1, parts t r.2)) =
      both (SeedEngine.Setting.Hash.law _) (Relay.hostR g t.C t.C'.1 Q key) x (parts t u) := by
  rcases x with (z | y) | z
  · simp only [under, mid, ask, lawWith_map, lawWith_call, both, Relay.hostR, Relay.relayHost, low, lawWith_pure, PMF.pure_map]
    erw [Relay.above_hash]
    simp only [PMF.pure_map, parts]
  · have := congrArg (PMF.map fun r => (r.1.1, r.2.1, r.1.2, r.2.2)) (relayed t Q key g (Wire.relay t.C t.C'.1 Q y u.1) u.2)
    simp only [PMF.map_comp] at this
    rw [under, mid, both, Relay.hostR, under, PMF.map_comp, PMF.map_comp]
    exact this
  · rw [under, mid, lawWith_map, ask, lawWith_call, ground_right]
    have := congrArg (PMF.map fun r => (r.1, r.2.1, u.1, r.2.2, u.2.1)) (ro_hash t z u.2.2)
    simp only [PMF.map_comp, both] at this ⊢
    exact this
theorem step_abs (x : t.Ask) (u : (t.Below × Book t.p × Vault t.p) × Cells t) :
    (under (ro (Team.Own.law t)) (t.stepIdeal Q key g) x u).map (fun r => (r.1, r.2.1.1.1.1, r.2.1.1.1.2, r.2.1.1.2, r.2.1.2, r.2.2)) =
      under (under (under (ground t Q key g) (mid t Q)) (copies t)) (sims t) x (u.1.1.1.1, u.1.1.1.2, u.1.1.2, u.1.2, u.2) := by
  rcases x with z | x
  · simp only [under, Team.stepIdeal, sims, copies, mid, ask, MoulinTables.Run.Frame.relay, low, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map]
  · have e : t.stepIdeal Q key g (.inr x) u.1 = (fun r => (r.1.1, r.1.2, r.2)) <$> (t.down Q x u.1.1).serve (low t Q key g) u.1.2 := by
      unfold Team.stepIdeal; congr! 3
    rw [under, e, down_eq, lawWith_map, lawWith_serve, lawWith_map, lawWith_serve, lawWith_serve]
    simp only [PMF.map_comp]
    rfl
end IdealAt
open IdealAt

theorem idealNormal : IdealNormal := fun t Q key g α P φ => by
  have e (P : Wire.Player t.F.R α) : Wire.translate t.C t.C'.1 Q P = Prod.fst <$> aside Table.law (P.serve (Relay.relayHost t.C t.C'.1 Q) ({}, {})) := by
    unfold Wire.translate; congr 3
  rw [Team.onIdeal, WireAt.ideal_eq, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, translate_eq, mean_lawWith_map]
  erw [mean_aside]
  rw [mean_lawWith_serve, through_eq, mean_lawWith_map, mean_lawWith_serve, one, PMF.pure_bind]
  have a := lawWith_abs (fun u : (t.Below × Book t.p × Vault t.p) × Cells t => (u.1.1.1.1, u.1.1.1.2, u.1.1.2, u.1.2, u.2)) (step_abs t Q key g) P
    ((t.start, {}, {}), fun _ => none)
  have b := lawWith_abs (fun s : _ × _ × _ => (s.1, s.2.1, parts t s.2.2))
    (fun x s => under_abs (fun s : _ × _ => (s.1, parts t s.2)) (under_abs (parts t) (mid_abs t Q key g) (copies t)) (sims t) x s) P
    (t.start.1.1, t.start.1.2, t.start.2, ({}, {}), fun _ => none)
  rw [← a, PMF.map_comp] at b
  refine le_of_eq ((congrArg (mean · _) b.symm).trans ?_)
  rw [mean_map]; rfl

end KeyMoves.OnEngine
