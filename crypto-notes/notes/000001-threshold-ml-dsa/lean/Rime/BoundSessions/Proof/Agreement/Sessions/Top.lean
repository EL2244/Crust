import Rime.BoundSessions.Proof.Agreement.Sessions.Step
import Rime.BoundSessions.Proof.Sessions.LoosenTop
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Shared.Games Shared.GamesRime Common Rime.Tool Rime.BoundSessions.Loosen
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))

theorem fixed_leaves {Q β : Type} {R : Q → Type} (g : (z : Q) → R z) {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) :
    ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hr
  | ask y k ih => exact ih _ (h _)
theorem host_list (x) (s : St ρ W) : Leaves (fun r => ∀ e ∈ s.2, e ∈ r.2.2) (host C' x s) := by
  have pl (x) : Leaves (fun r => r.2.2 = s.2) (plain C' x s) := leaves_map _ fun _ => rfl
  have pl' (x) : Leaves (fun r => ∀ e ∈ s.2, e ∈ r.2.2) (plain C' x s) := leaves_map _ fun _ _ => id
  rcases x with x | y | _ | _ | _ | _ | ⟨i, l, free, y⟩
  iterate 6 exact pl' _
  cases y with
  | offer => exact pl' _
  | commit => exact pl' _
  | reveal u S cms sum ctx msg =>
    refine leaves_bind (pl _) fun r e => ?_
    unfold after; split
    · exact leaves_map _ fun _ _ m => e ▸ m
    · exact fun _ m => e ▸ m
  | sign u sd t =>
    rw [host]; split
    · exact fun _ m => List.mem_cons_of_mem _ m
    · exact pl' _
theorem quiet (x) (h : ∀ i l free y, x ≠ .request i l free y) (s : Dealt.State (Upper ρ W)) :
    Leaves (fun r => r.2.log = s.log ∧ r.2.links = s.links) (Dealt.answer C' x s) ∧
    ∀ g keep keep', fixed (pulled g keep) (Dealt.answer C' x s) = fixed (pulled g keep') (Dealt.answer C' x s) := by
  cases x with
  | request i l free y => exact (h _ _ _ _ rfl).elim
  | s x => exact ⟨leaves_map _ fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  | f y => exact ⟨leaves_map _ fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  | tries => rw [Dealt.answer]; split_ifs; exacts [⟨leaves_map _ fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩, ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩]
  | deal img => rw [Dealt.answer]; refine ⟨?_, fun _ _ _ => rfl⟩; show _ ∧ _; split <;> exact ⟨rfl, rfl⟩
  | load i E k =>
    rw [Dealt.answer]; refine ⟨?_, fun _ _ _ => rfl⟩; show _ ∧ _
    split
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | name gid vs =>
    rw [Dealt.answer]; refine ⟨?_, fun _ _ _ => rfl⟩; show _ ∧ _
    dsimp only; split
    · split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
theorem step (g : (z : Z ρ W) → V ρ W z) (x) (s t) (F : x.Reply × _ → ℝ≥0∞) (F') (h : Rel s t) (one : ∀ r, F r ≤ 1)
    (won : ∀ r, Won g r.2 → 1 ≤ F' r) (le : ∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed g ((Dealt.answer C' x s).via (route fun _ => True))) F ≤ avg (fixed g (host C' x t)) F' := by
  obtain ⟨s', G⟩ := t
  obtain rfl : s' = s := h.1
  by_cases q : ∀ i l free y, x ≠ .request i l free y
  · have e : host C' x (s', G) = plain C' x (s', G) := by cases x <;> first | rfl | exact (q _ _ _ _ rfl).elim
    rw [e, avg_plain, fixed_routed, fixed_routed, (quiet C' x q s').2 g _ (kept s'.log)]
    refine avg_le_avg fun r hr => ?_
    obtain ⟨a, b⟩ := fixed_leaves _ (quiet C' x q s').1 r hr
    exact le r.1 r.2 _ ⟨rfl, a ▸ h.2.1, fun i l u v c e => a ▸ h.2.2 i l u v c (b ▸ e)⟩
  · simp only [not_forall, not_not] at q
    obtain ⟨i, l, free, y, rfl⟩ := q
    exact step_request C' h l free y F F' one won le
def verdictAt (s : Dealt.State (Upper ρ W)) : Bool := decide (¬ s.lost ∧ s.group.isSome ∧ Apart (Gs ρ W) s.log)
theorem agrees : Agrees := fun ρ W C' B N n => by
  have on : ending (Masked.signer ρ W) (Apart _) C' = Game.on Dealt.Ora.law (Loosen.start (Upper ρ W)) (Dealt.answer C')
    fun _ s => pure (verdictAt s) := rfl
  rw [on, ← on_via (route fun _ => True) (fun p => lazy_all p), chance_on]
  let first : Prog (Z ρ W) (V ρ W) (Dealt.Input (Gs ρ W) × St ρ W) :=
    (fun y => (y.1, y.2, [])) <$> (Loosen.start (Upper ρ W)).via (route fun _ => False)
  have a := lazy_le (ν ρ W) (play ((Loosen.start (Upper ρ W)).via (route fun _ => True)) (fun x s => (Dealt.answer C' x s).via (route fun _ => True))
      (fun _ s => (pure (verdictAt s) : Prog _ _ Bool).via (route fun _ => True)) B)
    (play first (host C') (fun _ s => check s.2) B) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    rw [fixed_map, avg_map, fixed_routed, fixed_routed, avg_start, avg_start]
    refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun ks _ => ?_
    refine (fixed_run g _ (fun _ s => (pure (verdictAt s) : Prog _ _ Bool).via (route fun _ => True)) _ _).le.trans
      (le_trans ?_ (fixed_run g (host C') (fun _ s => check s.2) _ _).ge)
    refine until_won Rel (Won g) (fun _ _ => PMF.coe_le_one _ _) (fun _ t w => ?_)
      (fun x t w r hr => let ⟨e, m, z⟩ := w; ⟨e, fixed_leaves g (host_list C' x t) r hr e m, z⟩) (fun _ s t r => ?_)
      (fun x s t F F' r => step C' g x s t F F' r) _ _ _ ⟨rfl, ?_, fun _ _ _ _ _ e => by cases e⟩
    · rw [check_fixed, decide_eq_true (p := ∃ e ∈ t.2, g (head e.1) = e.2) w]; simp
    · have : verdictAt s = false := decide_eq_false fun e => r.2.1 e.2.2
      show (PMF.pure (verdictAt s)) true ≤ _
      rw [this]; simp
    · rintro ⟨later, _, _, _, _, e, -⟩; cases later <;> cases e
  have b : lazy (ν ρ W) (play first (host C') (fun _ s => check s.2) B) (fun _ => none) true ≤ N * unit := by
    rw [play, lazy_bind, bind_true]
    refine (avg_le_avg fun y hy => ?_).trans (avg_const _ _).le
    rw [lazyT_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    refine (guesses (o := Dealt.Call.isOra) (·.2) Inv (host_step C') (B z.1.1) N (z.1.2, []) z.2 (n _) fun x hx => ?_).trans
      (le_of_eq (zero_add _))
    exact (hx (lazy_keeps _ (route_keeps (fun _ => False) _) _ z hz (head x) (decide_eq_true ⟨x, rfl, id⟩))).elim
  have c : lazy (ν ρ W) (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by simp [lazy_pure]
  rw [c, one_mul, add_zero, add_zero] at a
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [unit])) (a.trans b)).trans ?_
  rw [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast, mul_one_div]
theorem loose : Loose := fun ρ W γ a room l u z c sd τ h op pk r hr => by
  rw [lower_sign γ a τ room h] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  have o : (eval τ (each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit γ.gid j (sd j)) else (pure (c.commits j, 0) : Masked.Z ρ W _))) =
      fun j => if j ∈ c.S.1 then τ (.h (.commit γ.gid j (sd j))) else (c.commits j, 0) := by
    rw [eval_each]; funext j; split_ifs <;> rfl
  rw [fixed_eval _ (still_picks ..).out] at pk
  have pk := pk _ ((PMF.mem_support_pure_iff ..).2 rfl)
  simp only [signing, eval_bind, o]
  rw [if_pos fun j => by split_ifs with m; exacts [op j m, rfl]]
  simp only [eval_bind, apply_ite Prod.snd]
  rw [if_pos pk]
  simp only [eval_bind, eval_pure]
  exact ⟨rfl, _, rfl⟩
theorem met : Met := fun _ i l S ct msg pts log hl h ne none => ⟨[], i, ct, pts, _, rfl, fun S' m e => by
  rcases List.mem_cons.1 e with e | e
  · cases e
    refine ⟨l, hl, h, fun ⟨S'', m', e⟩ => ?_⟩
    rcases List.mem_cons.1 e with e | e
    exacts [ne (congrArg Prod.fst e), none _ _ _ e]
  · exact (none _ _ _ e).elim⟩
theorem claims : Claims := ⟨agrees, loose, met⟩
end Rime.BoundSessions.Agreement.Sessions
