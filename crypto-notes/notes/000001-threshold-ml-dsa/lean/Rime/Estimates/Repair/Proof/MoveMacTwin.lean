import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β γ δ : Type}

inductive TwinG (g : (z : Spot G) → Spot.Ans z) (W : β → Prop) (Rl : α → β → Prop) : Mid T α → Mid T β → Prop
  | ret {a b} : Rl a b → TwinG g W Rl (.ret a) (.ret b)
  | won {p b} : W b → TwinG g W Rl p (.ret b)
  | draw {γ : Type} (q : PMF γ) {k k'} : (∀ x ∈ q.support, TwinG g W Rl (k x) (k' x)) →
      TwinG g W Rl (.draw q k) (.draw q k')
  | both (x : Still.Call T) {k k'} : (∀ v, TwinG g W Rl (k v) (k' v)) → TwinG g W Rl (.ask (.inl x) k) (.ask (.inl x) k')
  | left (z : Spot G) {k p'} : TwinG g W Rl (k (g z)) p' → TwinG g W Rl (.ask (.inr z) k) p'
  | right (z : Spot G) {p k'} : TwinG g W Rl p (k' (g z)) → TwinG g W Rl p (.ask (.inr z) k')
def LeavesG (g : (z : Spot G) → Spot.Ans z) (P : α → Prop) : Mid T α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, LeavesG g P (k b)
  | .ask (.inl _) k => ∀ v, LeavesG g P (k v)
  | .ask (.inr z) k => LeavesG g P (k (g z))
variable {g : (z : Spot G) → Spot.Ans z} {W : β → Prop} {Rl : α → β → Prop}

theorem TwinG.refl (g : (z : Spot G) → Spot.Ans z) (p : Mid T α) : TwinG g (fun _ : α => False) Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b _ => ih b
  | ask y k ih =>
    rcases y with x | z
    · exact .both x ih
    · exact .left z (.right z (ih _))
theorem TwinG.bind {p : Mid T α} {p' : Mid T β} (h : TwinG g W Rl p p') {W' : δ → Prop} {Rl' : γ → δ → Prop}
    {f : α → Mid T γ} {f' : β → Mid T δ} (hw : ∀ b, W b → ∃ d, f' b = .ret d ∧ W' d)
    (h' : ∀ a b, Rl a b → TwinG g W' Rl' (f a) (f' b)) : TwinG g W' Rl' (p >>= f) (p' >>= f') := by
  induction h with
  | ret r => exact h' _ _ r
  | @won p b w =>
    obtain ⟨d, e, w'⟩ := hw b w
    show TwinG g W' Rl' (p >>= f) (f' b); rw [e]; exact .won w'
  | draw q _ ih => exact .draw q ih
  | both x _ ih => exact .both x ih
  | left z _ ih => exact .left z ih
  | right z _ ih => exact .right z ih
theorem TwinG.then {p : Mid T α} {W' : δ → Prop} {Rl' : γ → δ → Prop} {f : α → Mid T γ} {f' : α → Mid T δ}
    (h' : ∀ a, TwinG g W' Rl' (f a) (f' a)) : TwinG g W' Rl' (p >>= f) (p >>= f') :=
  (TwinG.refl g p).bind (fun _ w => w.elim) fun a _ e => e ▸ h' a
theorem TwinG.map {p : Mid T α} {p' : Mid T β} (h : TwinG g W Rl p p') {W' : δ → Prop} {Rl' : γ → δ → Prop}
    {f : α → γ} {f' : β → δ} (hw : ∀ b, W b → W' (f' b)) (hr : ∀ a b, Rl a b → Rl' (f a) (f' b)) :
    TwinG g W' Rl' (f <$> p) (f' <$> p') :=
  h.bind (fun b w => ⟨f' b, rfl, hw b w⟩) fun a b r => .ret (hr a b r)
theorem TwinG.mono {p : Mid T α} {p' : Mid T β} (h : TwinG g W Rl p p') {W' : β → Prop} {Rl' : α → β → Prop}
    (hw : ∀ b, W b → W' b) (hr : ∀ a b, Rl a b → Rl' a b) : TwinG g W' Rl' p p' := by
  induction h with
  | ret r => exact .ret (hr _ _ r)
  | won w => exact .won (hw _ w)
  | draw q _ ih => exact .draw q ih
  | both x _ ih => exact .both x ih
  | left z _ ih => exact .left z ih
  | right z _ ih => exact .right z ih
theorem twinG_ite {b : Prop} [Decidable b] {p q : Mid T α} {p' q' : Mid T β} (h : b → TwinG g W Rl p p')
    (h' : ¬ b → TwinG g W Rl q q') : TwinG g W Rl (if b then p else q) (if b then p' else q') := by
  split_ifs with e; exacts [h e, h' e]
theorem LeavesG.bind {P' : α → Prop} {P : β → Prop} {p : Mid T α} {f : α → Mid T β} (h : LeavesG g P' p)
    (h' : ∀ a, P' a → LeavesG g P (f a)) : LeavesG g P (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v (h v)
    · exact ih _ h
theorem LeavesG.true (g : (z : Spot G) → Spot.Ans z) (p : Mid T α) : LeavesG g (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v
    · exact ih _
theorem LeavesG.any {P : β → Prop} (p : Mid T α) {f : α → Mid T β} (h' : ∀ a, LeavesG g P (f a)) :
    LeavesG g P (p >>= f) := (LeavesG.true g p).bind fun a _ => h' a
theorem LeavesG.map {P : β → Prop} {p : Mid T α} {f : α → β} (h : LeavesG g (fun a => P (f a)) p) : LeavesG g P (f <$> p) :=
  h.bind fun _ r => r
theorem TwinG.of_leaves {P : α → Prop} {p : Mid T α} (h : LeavesG g P p) :
    TwinG g (fun _ : α => False) (fun a b => a = b ∧ P b) p p := by
  induction p with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw q k ih => exact .draw q fun b _ => ih b (h b)
  | ask y k ih =>
    rcases y with x | z
    · exact .both x fun v => ih v (h v)
    · exact .left z (.right z (ih _ h))

theorem serve_below (x : Still.Call T) (k : Still.Call.Reply x → Mid T α) (t : Still.State T) :
    (Prog.ask (.inl x) k : Mid T α).serve down t = second (openHost x t) >>= fun r => (k r.1).serve down r.2 := rfl
theorem fixed_side (gt : (z : Z3 T) → V3 T z) (z : Spot G) (k : Spot.Ans z → Mid T α) (t : Still.State T) :
    fixed gt ((Prog.ask (.inr z) k : Mid T α).serve down t) = fixed gt ((k (gt (.inl z))).serve down t) := rfl
theorem TwinG.fixed {p : Mid T α} {p' : Mid T β} (h : TwinG g W Rl p p') (gt : (z : Z3 T) → V3 T z)
    (hg : ∀ z, gt (.inl z) = g z) (t : Still.State T) {F : α × Still.State T → ℝ≥0∞}
    {F' : β × Still.State T → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (won : ∀ b t', W b → 1 ≤ F' (b, t'))
    (le : ∀ a b t', Rl a b → F (a, t') ≤ F' (b, t')) :
    avg (Common.fixed gt (p.serve down t)) F ≤ avg (Common.fixed gt (p'.serve down t)) F' := by
  induction h generalizing t with
  | ret r => simpa [Prog.serve, Common.fixed, avg_pure] using le _ _ t r
  | @won p b w =>
    show _ ≤ avg (PMF.pure (b, t)) F'
    rw [avg_pure]; exact ((avg_le_avg fun a _ => one a).trans (avg_const _ 1).le).trans (won b t w)
  | draw q _ ih => simp only [Prog.serve, Common.fixed, avg_bind]; exact avg_le_avg fun b hb => ih b hb t
  | both x _ ih =>
    rw [serve_below, serve_below, fixed_bind, fixed_bind, avg_bind, avg_bind]
    exact avg_le_avg fun r _ => ih r.1 r.2
  | left z _ ih => rw [fixed_side, hg]; exact ih t
  | right z _ ih => rw [fixed_side gt z, hg]; exact ih t
theorem LeavesG.support {P : α → Prop} {p : Mid T α} (h : LeavesG g P p) (gt : (z : Z3 T) → V3 T z)
    (hg : ∀ z, gt (.inl z) = g z) (t : Still.State T) : ∀ r ∈ (fixed gt (p.serve down t)).support, P r.1 := by
  induction p generalizing t with
  | ret a => intro r hr; simp only [Prog.serve, fixed, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
  | draw q k ih =>
    intro r hr; simp only [Prog.serve, fixed, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, _, hr⟩ := hr; exact ih b (h b) t r hr
  | ask y k ih =>
    rcases y with x | z
    · intro r hr; rw [serve_below, fixed_bind] at hr
      obtain ⟨a, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih a.1 (h a.1) a.2 r hr
    · intro r hr; rw [fixed_side, hg] at hr; exact ih _ h t r hr
end Rime.Estimates.Repair.Moves.MacHop
