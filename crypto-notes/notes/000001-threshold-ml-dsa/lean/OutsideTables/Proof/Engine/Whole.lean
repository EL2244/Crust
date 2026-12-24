import OutsideTables.Proof.Engine.Runs.ToRuns
import OutsideTables.Proof.Engine.Runs.Calls
import MoulinCores.Proof.Hash.Ruled

/-! # Frazil for outside signers, on the engine: the steps joined -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog
open MoulinCores.Run.Swap (pr_same)
open MoulinTables (exactNoise drawn)
open MoulinTables.Run.Local

/-- The functionality on the program gives the ideal batches, for each way to draw. -/
def OverDraws : Prop := ∀ [Draws] (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C')
  (cap : ℕ) (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) (k n : ℕ) (ε ε' : ℝ), Joined Cs X k ε ε' → (∀ w, Names (P w) n) →
  onRunsBy Cs cap X P ≤ Pr (gameBy C C'.1 Cs cap fun w => Frame.translate X (P w)) + n ^ 2 / Fintype.card F.Dg

theorem toRuns : ToRuns := fun p F C C' Cs X cap P k h g h' m u b ε ε' J hP => by
  have := @to_by exactDraws p F C C' X Cs cap (fun _ => P) k h g h' m u b ε ε' J fun _ => hP
  exact (pr_same _ (play_exact Cs cap _ P)).symm.trans_le (this.trans_eq (congrArg (· + _) (pr_same _ (play_exact Cs cap _ _))))
theorem overRuns_of (runs : OverDraws) : OverRuns := fun p F C C' Cs X cap P k n ε ε' J hP => by
  have := @runs exactDraws p F C C' Cs X cap (fun _ => P) k n ε ε' J fun _ => hP
  exact (pr_same _ (play_exact Cs cap _ P)).symm.trans_le (this.trans_eq (congrArg (· + _) (MoulinCores.Hash.pr_same (game_exact C C'.1 Cs cap _))))
theorem onEngine (toRuns : ToRuns) (overRuns : OverRuns) (calls : JoinedCalls) (wire : Wire.UnforgeableOnMessages) : UnforgeableOnEngine :=
  fun p F C C' Cs X cap P k h g h' m u b ε ε' a J hc hP => by
    have a₁ := toRuns p F C C' Cs X cap P k h g h' m u b ε ε' J hP
    have n := calls p F C C' X _ P h g h' m u b hP
    have a₂ := overRuns p F C C' Cs X cap (through X P) k _ ε ε' J n.2
    have c := wire p F.R C C'.1 Cs cap _ _ _ _ _ ε ε' a J.layer hc n.1
    intro m₁ h₂ m₂ y added
    simp only [m₁, h₂, m₂, y, added] at *
    constructor <;> linarith [c.1, c.2]

/-! ## The centres are never moved -/
section Still
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
/-- Two hosts that agree under an invariant serve alike. -/
theorem serve_agree {Y Y' σ α : Type} {U : Y → Type} {U' : Y' → Type} {k k' : (c : Y) → σ → Prog Y' U' (U c × σ)} (J : σ → Prop)
    (e : ∀ c s, J s → k c s = k' c s ∧ Leaves (fun r => J r.2) (k' c s)) (P : Prog Y U α) (s : σ) (j : J s) : P.serve k s = P.serve k' s := by
  induction P using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, ih _ _ j]
  | hc x f ih =>
    simp only [serve_seq, serve_call, (e _ _ j).1]
    exact bind_leaves (e _ _ j).2 fun r hr => ih _ _ hr
theorem booked_named {R : Rings p} (key gate x) (s : Desk R × Vault p) : Leaves (fun r => r.2.1.named = s.1.named) (booked C Cs cap key gate x s) :=
  leaves_map _ fun _ => rfl
theorem sending_named {R : Rings p} (key x e) (s : Desk R × Vault p) : Leaves (fun r => r.2.1.named = s.1.named) (sending C Cs cap key x e s) := by
  refine leaves_bind (booked_named Cs cap key True x s) fun r hr => ?_
  obtain ⟨r, t⟩ := r
  dsimp only
  cases sends t.1.book e x r with
  | none => exact hr
  | some y => exact leaves_map _ fun _ => hr
theorem move_named {R : Rings p} {D' : Finset p.Helper} (key) (x : Move R) (hx : ∀ a b ν, x ≠ .hand a b ν) (s : Desk R × Vault p) :
    Leaves (fun r => r.2.1.named = s.1.named) (move C D' Cs cap key x s) := by
  obtain ⟨W, V⟩ := s
  cases x <;> simp only [move]
  case oracle => exact leaves_map _ fun _ => rfl
  case key => exact leaves_bind (booked_named Cs cap key True _ _) fun r hr => by show (ite _ _ _ : Desk R).named = _; split <;> exact hr
  case enrol => exact leaves_ite (leaves_seq _ fun _ => leaves_map _ fun _ => rfl) rfl
  case hand => exact absurd rfl (hx _ _ _)
  case take j b w c _ => exact leaves_seq _ fun g => booked_named Cs cap key g (.take j b w c) (W, V)
  case seeds j n e => exact leaves_seq _ fun g => booked_named Cs cap key g (.seeds j n e) (W, V)
  case answer => exact leaves_map' (sending_named Cs cap key _ _ _) fun _ h => h
  case «show» j n i b _ => exact leaves_seq _ fun g => booked_named Cs cap key g (.show j n i b) (W, V)
  case call => exact leaves_ite (sending_named Cs cap key _ _ (W, V)) rfl
theorem wired_named (key) (x : Move F.R) (hx : ∀ a b ν, x ≠ .hand a b ν) (s : F.Home) :
    Leaves (fun r => r.2.desk.named = s.desk.named) (wired C C' Cs cap key x s : F.Code Q A _) :=
  leaves_map' (MoulinTables.Run.Local.leaves_via (move_named Cs cap key x hx _) _) fun _ h => h
/-- No move of a centre is named. -/
def Still (s : F.Home) : Prop := ∀ b ν, s.desk.named b = some ν → ν.move = 0
theorem Still.naming {s : F.Home} (h : Still s) (b ν) : (s.desk.naming b (parts ν)).move = 0 := by
  unfold Desk.naming
  cases e : s.desk.named b with
  | none => rfl
  | some ν => exact h b ν e
theorem file_named (s : F.Home) (rid o) : (s.file rid o).desk.named = s.desk.named := by unfold Home.file; dsimp only; split <;> rfl
theorem turn_still (key υ) (x : F.Turn C C' Z) (s : F.Home) (h : Still s) : Leaves (fun r => Still r.2) (turn Cs cap E key υ x s) := by
  have keep {t : F.Home} (e : t.desk.named = s.desk.named) : Still t := fun b ν hb => h b ν (e ▸ hb)
  rcases x with ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ν⟩ | ⟨j, o⟩ | x | z <;> simp only [turn]
  · refine leaves_bind (wired_named Cs cap key _ (fun _ _ _ e => by cases e) s) fun r e => ?_
    obtain ⟨k, t⟩ := r
    dsimp only
    split
    exacts [leaves_seq _ fun _ => keep e, keep e]
  · exact leaves_ite h (leaves_map _ fun _ => h)
  · exact h
  · exact leaves_ite h (leaves_map _ fun g => by split <;> exact h)
  · exact leaves_ite (leaves_map _ fun g => by split; exacts [keep (file_named ..), h]) h
  · cases s.runs j n with
    | none => exact h
    | some r =>
      have new (b' ν') (e : update s.desk.named (F.number r.1) (some (s.desk.naming (F.number r.1) (parts ν))) b' = some ν') : ν'.move = 0 := by
        by_cases a : b' = F.number r.1
        · subst a; rw [update_self] at e; cases e; exact h.naming ..
        · rw [update_of_ne a] at e; exact h _ _ e
      refine leaves_ite h (leaves_seq _ fun o => ?_)
      cases o with
      | none => exact h
      | some o => exact leaves_ite (leaves_seq _ fun _ => leaves_map _ fun _ => new) new
  · exact leaves_ite h (leaves_seq _ fun rid => leaves_map' (wired_named Cs cap key _ (fun _ _ _ e => by cases e) _) fun _ e => keep (e.trans (file_named ..)))
  · split
    · rename_i l
      exact leaves_map' (MoulinTables.Run.Local.leaves_via (move_named Cs cap key x (by rintro _ _ _ rfl; exact l) _) _) fun _ e => keep e
    · exact h
  · exact leaves_map _ fun _ => h
theorem turn_unread (key υ) (x : F.Turn C C' Z) (s : F.Home) (h : Still s) :
    turnWith (exactNoise 17 p.dev · 0) Cs cap E key υ x s = turn Cs cap E key υ x s := by
  cases x
  case hand a n ν =>
    have e (b) (m : Mine F.R) : (fun n => exactNoise 17 p.dev (m.shares ((s.desk.naming b (parts ν)).slot n) n a) 0) =
        (m.noise (s.desk.naming b (parts ν)) · a) := by
      rw [← noise_exact]; funext n; unfold noiseBy; rw [h.naming]; rfl
    simp only [turnWith, turn, e]
  all_goals rfl
theorem play_unread (P : F.Player C C' Z β B (Bytes × Sig)) : (playShown (exactNoise 17 p.dev · 0) Cs cap E fun _ => P).Same (play Cs cap E P) := by
  have e (key υ) : P.serve (@Swap.hosting (drawsBy (exactNoise 17 p.dev · 0)) p F C C' Cs Q Z β A B cap E key υ) {} =
      P.serve (@Swap.hosting exactDraws p F C C' Cs Q Z β A B cap E key υ) {} := by
    refine serve_agree Still ?_ P {} fun _ _ => nofun
    rintro (z | x) s h
    · exact ⟨rfl, leaves_map _ fun _ => h⟩
    · simp only [Swap.hosting, turn_with, turn_exact]
      exact ⟨turn_unread Cs cap E key υ x s h, turn_still Cs cap E key υ x s h⟩
  refine .trans ?_ (play_exact Cs cap E P)
  rw [← play_with, @Swap.play_eq (drawsBy _), @Swap.play_eq exactDraws]
  refine same_aside _ (same_aside _ (Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans (.trans (.of_eq ?_) (Prog.Same.sample_pure _ _).symm)))
  simp only [e]
end Still

theorem joinedOnEngine (runs : OverDraws) (wire : Wire.JoinedNumbers) : JoinedOnEngine := fun p F C C' Cs X cap => by
  refine ⟨fun P => pr_same _ (play_unread Cs cap _ P), fun d P k h g h' m u b ε ε' a J fit dev hc hP => ?_⟩
  have n (w) := joinedCalls p F C C' X _ (P w) h g h' m u b (hP w)
  have a₁ := @to_by (drawsBy (drawn 17 d)) p F C C' X Cs cap P k h g h' m u b ε ε' J hP
  have a₂ := @runs (drawsBy (drawn 17 d)) p F C C' Cs X cap (fun w => through X (P w)) k _ ε ε' J fun w => (n w).2
  have a₃ := wire p F.R d C C'.1 Cs cap (fun w => Frame.translate X (through X (P w))) h g _ u ε ε' a J.layer fit dev hc fun w => (n w).1
  rw [play_with] at a₁
  rw [game_with] at a₂
  intro m₁ h₂ m₂ A
  exact ⟨a₃.1, (a₁.trans (add_le_add (a₂.trans (add_le_add a₃.2 le_rfl)) le_rfl)).trans_eq (by ring)⟩

end OutsideTables.Run
