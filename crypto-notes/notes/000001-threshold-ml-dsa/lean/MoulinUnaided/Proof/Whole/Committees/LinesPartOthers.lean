import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawSim
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Whole.Digest.Lines
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {Λ : Many n R α}
open Common.Hop (val)
open Shared.Gauss.Tool

section
variable {Q' σ τ υ I : Type} {R' : Q' → Type}
theorem val_sim {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → υ → PMF (R x × υ)}
    (Rel : σ → τ → υ → Prop) (step : ∀ x s t u F F', Rel s t u → (∀ r s' t' u', Rel s' t' u' → F' (r, u') ≤ F (r, s') t') →
      avg (h' x u) F' ≤ Hop.val g F (h x s) t) (p : Prog Q R β) {F : β × σ → τ → ℝ≥0∞} {F' : β → υ → ℝ≥0∞}
    (fin : ∀ r s' t' u', Rel s' t' u' → F' r u' ≤ F (r, s') t') : ∀ s t u, Rel s t u → Hop.val h' F' p u ≤ Hop.val g F (p.serve h s) t := by
  induction p with
  | ret a => intro s t u e; rw [val_ret]; exact (fin a s t u e).trans (Eq.ge (val_ret ..))
  | draw q k ih => intro s t u e; rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b s t u e).trans (val_draw ..).ge
  | ask x k ih =>
    intro s t u e
    rw [val_ask]
    exact (step x s t u _ _ e fun r s' t' u' e' => ih r s' t' u' e').trans (Hyb.val_bind ..).ge
theorem val_up (g : (y : Q) → τ → PMF (R y × τ)) (p : Prog Q R β) (F : β → τ × Tab Nothing → ℝ≥0∞) (z e) :
    Hop.val (Hyb.both g fun e : Empty => e.elim) F (p.via fun y => call (Sum.inl y)) (z, e) = Hop.val g (fun a z => F a (z, e)) p z := by
  induction p generalizing z with
  | ret b => exact (val_ret ..).trans (val_ret g (fun a z => F a (z, e)) b z).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun i => ih i z)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask]
    exact (val_ask ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun r => ih _ _)))
theorem val_law (Γ : Game I R α) (p : Prog Q R β) (F : β → Γ.σ × Tab Γ.V → ℝ≥0∞) (z) :
    Hop.val Γ.law F p z = avg (lazyT Γ.ν (raise (p.serve Γ.host z.1)) z.2) fun r => F r.1.1 (r.1.2, r.2) := by
  induction p generalizing z with
  | ret b => exact (val_ret ..).trans (avg_pure ((b, z.1), z.2) fun r => F r.1.1 (r.1.2, r.2)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun i => ih i z)).trans (Hyb.avg_bind' ..).symm)
  | ask x k ih =>
    have e : raise ((Prog.ask x k).serve Γ.host z.1) = raise (Γ.host x z.1) >>= fun r =>
      raise ((k r.1).serve Γ.host r.2) := raise_bind _ _
    rw [val_ask, e, lazyT_bind, Hyb.avg_bind', Game.law, Hyb.avg_map]
    exact congrArg _ (funext fun r => ih _ _)
theorem leaves_raise {Z : Type} {V : Z → Type} {D : β → Prop} {p : Prog (Empty ⊕ Z) (Two Nothing V) β}
    (h : Leaves D p) : Leaves D (raise p) := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with e | z; exacts [e.elim, fun r => ih r (h r)]
end

variable {ask : (z : Λ.Z) → Prog Q R (Λ.V z)} {x : Fin (n + 1)} {Inv : ∀ x, Λ.σ x → Prop}
variable (Λ x) in
abbrev under := Hyb.both (Λ.at x).law (V := Nothing) fun e : Empty => e.elim
variable (B ask x) in
abbrev relay (x' : Fin (n + 1)) (q : Q) (t : Λ.σ x') : Prog (Q ⊕ Empty) (Two R Nothing) (R q × Λ.σ x') :=
  if x' = x ∨ B.free q then (·, t) <$> call (Sum.inl q) else (Λ.host x' q t).via fun
    | .inl e => e.elim
    | .inr z => (ask z).via fun q => call (Sum.inl q)
theorem val_side {t} (h : ∀ z, (ask z).serve (Λ.host x) t = (·, t) <$> call (Sum.inr z))
    (p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) (F T e) :
    Hop.val (under Λ x) F (p.via fun | .inl e => e.elim | .inr z => (ask z).via fun q => call (Sum.inl q)) ((t, T), e) =
      avg (lazyT Λ.ν (raise p) T) fun r => F r.1 ((t, r.2), e) := by
  induction p generalizing T with
  | ret b => exact (val_ret ..).trans (avg_pure (b, T) fun r => F r.1 ((t, r.2), e)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun i => ih i T)).trans (Hyb.avg_bind' ..).symm)
  | ask y k ih =>
    rcases y with e | z; · exact e.elim
    refine (Hyb.val_bind ..).trans ((val_up ..).trans ((val_law ..).trans ?_))
    have e' : raise (.ask (.inr z) k) = call z >>= fun r => raise (k r) := rfl
    simp only [h, raise_map, lazyT_map, Hyb.avg_map, ih, e', lazyT_bind, Hyb.avg_bind']
    rfl
variable (keep : ∀ x q s, Inv x s → Leaves (Inv x ·.2) (Λ.host x q s))
  (asks : ∀ x z s, Inv x s → (ask z).serve (Λ.host x) s = (·, s) <$> call (Sum.inr z))
  (same : ∀ q, B.free q → ∃ f, ∀ x s, Inv x s → Λ.host x q s = (·, s) <$> f)
include keep in
theorem inv_law {x q z} (h : Inv x z.1) : ∀ r ∈ ((Λ.at x).law q z).support, Inv x r.2.1 := fun _ hr =>
  let ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; e ▸ leaves_of_path (leaves_raise (keep x q z.1 h)) r hr
include asks same in
theorem val_relay {x' t t'} (hx : x' ≠ x) (h : Inv x t) (h' : Inv x' t') (q F T e) : Hop.val (under Λ x) F (relay B ask x x' q t') ((t, T), e) =
    avg ((Λ.at x').law q (t', T)) fun r => F (r.1, r.2.1) ((t, r.2.2), e) := by
  rw [Game.law, Hyb.avg_map, relay]
  split_ifs with hq
  · obtain ⟨f, hf⟩ := same q (hq.resolve_left hx)
    refine (val_ask ..).trans ((Hyb.avg_map ..).trans ((Hyb.avg_map ..).trans ?_))
    simp only [hf _ _ h, hf _ _ h', raise_map, lazyT_map, Hyb.avg_map]
    exact congrArg _ (funext fun r => val_ret ..)
  · exact val_side (fun z => asks x z t h) ..

variable (x Inv) in
structure Joins (s : P × St G It Λ) (t : (Λ.σ x × Tab Λ.V) × Tab Nothing) (u : (P × St G It Λ) × Tab Λ.V) : Prop where
  (par : u.1.1 = s.1) (tab : u.2 = t.1.2) (own : u.1.2 x = ((s.2 x).1, t.1.1)) (rest : ∀ x' ≠ x, u.1.2 x' = s.2 x')
  (inv : ∀ x', Inv x' (u.1.2 x').2)
theorem Joins.book {s t u} (h : Joins (G := G) (It := It) (P := P) x Inv s t u) (x') : (u.1.2 x').1 = (s.2 x').1 := by
  by_cases e : x' = x
  exacts [by rw [e, h.own], by rw [h.rest x' e]]
include keep asks same in
theorem line_sim {s t u} (h : Joins (G := G) (It := It) (P := P) x Inv s t u) (x') (L : Prog Q R (β × Book G It))
    {F : β × P × St G It Λ → _ → ℝ≥0∞} {F' : β × (P × St G It Λ) × Tab Λ.V → ℝ≥0∞}
    (fin : ∀ r s' t' u', Joins x Inv s' t' u' → F' (r, u') ≤ F (r, s') t') :
    Hop.val (Λ.at x').law (fun r z => F' (r.1, (u.1.1, Function.update u.1.2 x' (r.2, z.1)), z.2)) L ((u.1.2 x').2, u.2) ≤
      Hop.val (under Λ x) (fun r => F (r.1.1, s.1, Function.update s.2 x' (r.1.2, r.2))) (L.serve (relay B ask x x') (s.2 x').2) t := by
  have inv {b w} (hw : Inv x' w) (x'') : Inv x'' (Function.update u.1.2 x' (b, w) x'').2 := by
    by_cases e : x'' = x'
    exacts [by subst e; simpa using hw, by rw [Function.update_of_ne e]; exact h.inv _]
  by_cases hx : x' = x
  · subst hx
    refine val_sim (fun _ t z => t.1 = z ∧ Inv x' z.1) (fun q w t z F F' ⟨e, hz⟩ le => ?_) L
      (fun r w t z ⟨e, hz⟩ => fin _ _ _ _ ⟨h.par, by rw [e], by simp [e], fun y hy => by simp [hy, h.rest y hy], inv hz⟩) _ _ _
      ⟨by rw [h.own, h.tab], h.inv _⟩
    subst e
    rw [relay, if_pos (.inl rfl)]
    refine (avg_le_avg fun r hr => le r.1 w (r.2, t.2) r.2 ⟨rfl, inv_law keep hz r hr⟩).trans (ge_of_eq ?_)
    exact (val_ask ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun r => val_ret ..)))
  · have own : Inv x t.1.1 := by simpa [h.own] using h.inv x
    refine val_sim (fun w t' z => t' = ((t.1.1, z.2), t.2) ∧ w = z.1 ∧ Inv x' z.1) (fun q w t' z F F' ⟨e, e', hz⟩ le => ?_) L
      (fun r w t' z ⟨e, e', hz⟩ => fin _ _ _ _ ⟨h.par, by rw [e], by simp [e, Ne.symm hx, h.own], fun y hy => ?_, inv hz⟩) _ _ _
      ⟨by rw [h.tab], by rw [h.rest x' hx], h.inv _⟩
    · subst e e'
      rw [val_relay asks same hx own hz]
      exact avg_le_avg fun r hr => le _ _ _ _ ⟨rfl, rfl, inv_law keep hz r hr⟩
    · by_cases e : y = x'
      exacts [by subst e; simp [e'], by simp [e, h.rest y hy]]
theorem avg_line (x' : Fin (n + 1)) (L : Prog Q R β) {γ : Type} (f : β × Λ.σ x' → γ) (w T) (F : γ × Tab Λ.V → ℝ≥0∞) :
    avg (lazyT Λ.ν (raise (f <$> L.serve (Λ.host x') w)) T) F = Hop.val (Λ.at x').law (fun r z => F (f (r, z.1), z.2)) L (w, T) := by
  rw [val_law, raise_map, lazyT_map, Hyb.avg_map]
variable (B A nb Λ) in
def line {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) (x : Fin (n + 1))
    (y : DigestLayer.Call B) (s : St G It Λ) : Prog Q' R' (y.Reply × St G It Λ) :=
  (fun r => (r.1.1, Function.update s x (r.1.2, r.2))) <$> (ofCoins (layer (A p) B nb y (s x).1)).serve (serve x) (s x).2
end MoulinUnaided.Whole.DigestLayer.Lines
