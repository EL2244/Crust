import Frm.EvGuard
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In X Out HX HY Q A σ α : Type}

theorem hit_nonneg {st : Step σ Q A} {bad : σ → Q → A → Prop} (T : Prog Q A α) (s : σ) : 0 ≤ hit st bad T s := by
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d k ih => exact E_nonneg _ fun b => ih b s
  | ask q k ih => exact E_nonneg _ fun r => by split; decide; exact ih _ _
theorem hit_never {st : Step σ Q A} {bad : σ → Q → A → Prop} (I : σ → Prop) {c : Q → Nat}
    (h : ∀ s q r, I s → c q = 0 → (st s q).Supp r → ¬ bad s q r.1 ∧ I r.2) (T : Prog Q A α) (hT : Budget c T 0) {s} (i : I s) :
    hit st bad T s ≤ 0 := by
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d k ih => exact E_le_const _ Rat.le_refl fun b hb => ih b (hT b hb) i
  | ask q k ih =>
    refine E_le_const _ Rat.le_refl fun r hr => ?_
    have z := h s q r i (Nat.le_zero.1 hT.1) hr
    rw [if_neg z.1]; exact ih _ (Nat.zero_sub _ ▸ hT.2 r.1) z.2
theorem free (T : Prog Q A α) : Budget (fun _ => 0) T 0 := by
  induction T with
  | ret x => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask q k ih => exact ⟨Nat.le_refl _, ih⟩

variable (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (V : X → In → Prop)
/-- One for an approval by an honest party of an input outside U. -/
noncomputable def outside (U : In → Prop) : Ev.TQ Pt In HX → Nat
  | .inl (.approve a) => if P.cor a.1 = false ∧ ¬ U a.2.1 then 1 else 0
  | _ => 0
/-- **Approvals of inputs in V k, and all approvals of corrupt parties, do not count.** -/
theorem offside_zero {U : In → Prop} (h : ∀ k m, F.gen.Supp k → U m → V k m) {T : Prog _ _ α} (hT : Budget (outside P U) T 0) :
    offside F P once uY V T = 0 := by
  refine Rat.le_antisymm (E_le_const _ Rat.le_refl fun s hs => ?_) (E_nonneg _ fun _ => hit_nonneg _ _)
  refine hit_never (fun s : X × _ => F.gen.Supp s.1) (fun s q r i c hr => ⟨?_, ?_⟩) T hT ?_
  · rintro ⟨a, rfl, x, y⟩
    have c : (if P.cor a.1 = false ∧ ¬ U a.2.1 then 1 else 0) = 0 := c
    exact absurd c (by rw [if_pos ⟨x, fun u => y (h _ _ i u)⟩]; decide)
  · rcases q with q | q <;> obtain ⟨r', hq, rfl⟩ := supp_map hr <;> have hr := hq
    · cases q
      · obtain ⟨_, _, rfl⟩ := supp_map hr; exact i
      all_goals cases supp_pure hr; exact i
    · cases q with
      | hash x => obtain ⟨_, _, rfl⟩ := supp_map hr; exact i
      | eval m =>
        simp only [Alg.res] at hr
        split at hr
        · obtain ⟨_, _, rfl⟩ := supp_map hr; exact i
        · obtain ⟨_, hr, _⟩ := hr; cases hr
      | _ => cases supp_pure hr; exact i
  · obtain ⟨k, hk, rfl⟩ := supp_map hs; exact hk
/-- **An honest approval of an input outside V k counts.** -/
theorem offside_one (hF : F.gen.mass = 1) {i : Pt} (hi : P.cor i = false) {m : In} (h : ∀ k, F.gen.Supp k → ¬ V k m) (o) :
    offside F P once uY V (call (.inl (.approve (i, m, o)))) = 1 := by
  refine Eq.trans (E_map _ F.gen _) ((E_congr_supp fun k hk => ?_).trans hF)
  simp only [call, hit, Res.sys, Alg.res, E_map, E_pure]
  exact if_pos ⟨_, rfl, hi, h k hk⟩

end Frm.Std
namespace Frm.Ev
open Skel Skel.Dist Comp Classical Frm.Std
variable {Pb In X O Out HX HY α : Type} (N : Gev X Pb In O Out HX HY) (uY : List HY)

theorem all_supp {β : Type} {q : α → Prop} {p : HP HX HY α} (h : All q p) {f : α → β} {uY : List HY} {τ r}
    (s : ((p.prog.map f).run (lazy uY) τ).Supp r) : ∃ b, q b ∧ r.1 = f b := by
  induction p generalizing τ with
  | ret a => cases supp_pure s; exact ⟨a, h, rfl⟩
  | ask x k ih => obtain ⟨y, _, s⟩ := supp_bind s; exact ih y.1 (h y.1) s
/-- **Against a sound guard the game of soundness is lost.** -/
theorem Gev.unsound_zero (hs : N.Sound) (D : Pb → Prog _ _ α) : unsound N.alg uY (Passes N.good) D = 0 := by
  refine Rat.le_antisymm (E_le_const _ Rat.le_refl fun k hk => ?_) (E_nonneg _ fun _ => hit_nonneg _ _)
  refine hit_never (fun _ => True) (fun τ q r _ _ hr => ⟨?_, trivial⟩) _ (free _) trivial
  rintro ⟨m, o, rfl, e, a, z⟩
  obtain ⟨r', hq, rfl⟩ := supp_map hr
  cases e
  obtain ⟨b, x, e⟩ := all_supp (hs k m hk) hq
  rw [e] at a
  cases b
  · cases a
  · exact z (x rfl)
/-- **An input that passes the guard and is not good wins it.** -/
theorem Gev.unsound_one (hF : N.gen.mass = 1) {m : Pb → In}
    (h : ∀ k, N.gen.Supp k → N.guard (N.pub k) (m (N.pub k)) = .ret true ∧ ¬ N.good k (m (N.pub k))) :
    unsound N.alg uY (Passes N.good) (fun p => call (.inr (m p))) = 1 := by
  refine (E_congr_supp fun k hk => ?_).trans hF
  simp only [call, hit, single, Gev.alg, E_map, (h k hk).1, HP.prog, Prog.map, Prog.bind, E_ret]
  exact if_pos ⟨_, _, rfl, rfl, rfl, (h k hk).2⟩

end Frm.Ev
