import Quant.SimDef
import Orc.Subst
/-! Laws for wrappers, budgets and values. -/
namespace MlDsa.Quant
open Skel Skel.Q Classical
open Cover (Rets)
variable {X Y Q A Q' A' Q'' A'' α β τ σ : Type} {R : Reg X Y}

/-- Two wrappers are one. -/
theorem via_via (f : τ → Q → Prog Q' A' (A × τ)) (u : τ → Table X Y) (g : σ → Q' → Prog Q'' A'' (A' × σ)) (w : σ → Table X Y)
    (T : QP R Q A α) (t : τ) (s : σ) :
    T.via (fun (z : τ × σ) q => ((f z.1 q).via g z.2).map fun a => (a.1.1, (a.1.2, a.2))) (fun z => u z.1 ++ w z.2) (t, s) =
      ((T.via f u t).via g w s).map fun a => (a.1.1, (a.1.2, a.2)) := by
  induction T generalizing t s with
  | ret x => rfl
  | ask q k ih =>
    simp only [QP.via, QP.map, Prog.map, QP.ofProg_bind, QP.bind_assoc, QP.via_bind, QP.via_ofProg, QP.ofProg, QP.bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t s)
  | meas I k ih => exact congrArg (QP.meas I) (funext fun o => ih o t s)
  | qry v k ih =>
    show QP.qry (v ++ (u t ++ w s)) _ = QP.qry (v ++ u t ++ w s) _
    rw [List.append_assoc, ih]; rfl
theorem budget_bind_rets {c : Q → Nat} {cq n m : Nat} {p : α → Prop} {P : Prog Q A α} {k : α → QP R Q A β}
    (hP : Prog.Budget c P n) (hp : Rets p P) (hk : ∀ a, p a → (k a).Budget c cq m) : ((QP.ofProg P).bind k).Budget c cq (n + m) := by
  induction P generalizing n with
  | ret x => exact (hk x hp).mono (by omega)
  | ask q k' ih => have := hP.1; exact ⟨by omega, fun a => (ih a (hP.2 a) (hp a)).mono (by omega)⟩
  | coin d k' ih => exact fun b hb => ih b (hP b hb) (hp b hb)
theorem budget_le {c c' : Q → Nat} {cq cq' n : Nat} (h : ∀ q, c' q ≤ c q) (h' : cq' ≤ cq) {T : QP R Q A α} (hT : T.Budget c cq n) :
    T.Budget c' cq' n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => have := hT.1; have := h q; exact ⟨by omega, fun a => (ih a (hT.2 a)).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (hT b hb)
  | meas I k ih => exact fun o => ih o (hT o)
  | qry v k ih => have := hT.1; exact ⟨by omega, (ih hT.2).mono (by omega)⟩
/-- Asks, for any type of answers, on the support of the coins. -/
def PAsks (p : Q → Prop) : Prog Q A α → Prop
  | .ret _ => True
  | .ask q k => p q ∧ ∀ a, PAsks p (k a)
  | .coin d k => ∀ b, d.Supp b → PAsks p (k b)
theorem qasks_bind_rets {p : Q → Prop} {r : α → Prop} {P : Prog Q A α} {k : α → QP R Q A β} (hP : PAsks p P) (hr : Rets r P)
    (hk : ∀ a, r a → QAsks p (k a)) : QAsks p ((QP.ofProg P).bind k) := by
  induction P with
  | ret x => exact hk x hr
  | ask q k' ih => exact ⟨hP.1, fun a => ih a (hP.2 a) (hr a)⟩
  | coin d k' ih => exact fun b hb => ih b (hP b hb) (hr b hb)
theorem qasks_via {p : Q → Prop} {p' : Q' → Prop} {I : τ → Prop} {f : τ → Q → Prog Q' A' (A × τ)} (u : τ → Table X Y)
    (hI : ∀ t q, I t → p q → Rets (fun r => I r.2) (f t q)) (hf : ∀ t q, I t → p q → PAsks p' (f t q))
    {T : QP R Q A α} (hT : QAsks p T) {t : τ} (h : I t) : QAsks p' (T.via f u t) := by
  induction T generalizing t with
  | ret x => trivial
  | ask q k ih => exact qasks_bind_rets (hf t q h hT.1) (hI t q h hT.1) fun r hr => ih r.1 (hT.2 r.1) hr
  | coin d k ih => exact fun b hb => ih b (hT b hb) h
  | meas I k ih => exact fun o => ih o (hT o) h
  | qry v k ih => exact ih hT h
theorem qasks_bind {p : Q → Prop} {T : QP R Q A α} {k : α → QP R Q A β} (hT : QAsks p T) (hk : ∀ a, QAsks p (k a)) :
    QAsks p (T.bind k) := by
  induction T with
  | ret x => exact hk x
  | ask q k' ih => exact ⟨hT.1, fun a => ih a (hT.2 a)⟩
  | coin d k' ih => exact fun b hb => ih b (hT b hb)
  | meas I k' ih => exact fun o => ih o (hT o)
  | qry v k' ih => exact ih hT
theorem qasks_ofProg {p : Q → Prop} {P : Prog Q A α} (h : PAsks p P) : QAsks p (QP.ofProg P : QP R Q A α) := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem qasks_true (T : QP R Q A α) : QAsks (fun _ => True) T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨trivial, ih⟩
  | coin d k ih => exact fun b _ => ih b
  | meas I k ih => exact ih
  | qry v k ih => exact ih

theorem pvia_bind (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ) :
    (T.bind k).via f t = (T.via f t).bind fun r => (k r.1).via f r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k' ih => simp only [Prog.bind, Prog.via, prog_bind_assoc, ih]
  | coin d k' ih => simp only [Prog.bind, Prog.via, ih]

section values
variable [DecidableEq X]
/-- If all results meet p, payoffs are compared on these only. -/
theorem pv_rets {p : β → Prop} {P : Prog X Y β} (hP : Rets p P) (h : X → Y) (g g' : β → Rat) (hg : ∀ b, p b → g b ≤ g' b) :
    pv h g P ≤ pv h g' P := by
  induction P with
  | ret x => exact hg x hP
  | ask x k ih => exact ih _ (hP _)
  | coin d k ih => exact Dist.E_mono_supp fun b hb => ih b (hP b hb)
/-- The value as a mean over tables with any default value. -/
theorem val_eq' {uY : List Y} (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (G : QP R X Y Bool)
    (c : Cov zs G) (τ : Table X Y) : val uY τ G = (tabs uY y0 zs).E fun h => ev (over τ h) ind G R.v0 := by
  have pc : Br.PCov zs (G.den id) := (Br.pcov_read R.y0 R.pts hp).bind fun h => Br.pcov_born h G c _
  refine (Br.run_pv hY y0 hn ind _ pc τ).trans (Dist.E_congr _ fun h => ?_)
  show pv _ ind ((readAll R.y0 R.pts).bind _) = _
  rw [Br.pv_bind', Br.pv_read, Br.born_congr (fun x hx => Br.rd_mem R.y0 (over τ h) hx), ev_born, Reg.nrm_v0, Rat.one_mul]
/-- A comparison on each table gives a comparison of values. -/
theorem val_le {uY : List Y} (hY : Full uY) {R' : Reg X Y} {T : QP R X Y Bool} {T' : QP R' X Y Bool} {a κ : Rat} (ha : 0 ≤ a)
    (h : ∀ h, ev h ind T R.v0 ≤ a * ev h ind T' R'.v0 + κ) : val uY [] T ≤ a * val uY [] T' + κ := by
  obtain ⟨zs', hn', hp', -, c'⟩ := exists_cov hY T' []
  obtain ⟨zs, hn, hp, hm, c⟩ := exists_cov hY T zs'
  rw [val_eq hY hn hp T c, val_eq' hY R.y0 hn (fun x hx => hm x (hp' x hx)) T' (c'.mono hm), ← Dist.E_mul_left]
  refine Rat.le_trans (Dist.E_mono _ fun g => h (over [] g)) (le_of_eq' ?_)
  rw [Dist.E_add, Dist.E_const, tabs_mass hY, Rat.one_mul]
/-- Related states and steps that compare on each table give games that compare. -/
theorem ev_via_le {f : τ → Q → Prog X Y (A × τ)} {f' : σ → Q → Prog X Y (A × σ)} {u : τ → Table X Y} {u' : σ → Table X Y}
    (h h' : X → Y) (Rel : τ → σ → Prop) (ho : ∀ t s, Rel t s → over (u t) h = over (u' s) h')
    (hs : ∀ t s q g g', Rel t s → (∀ r, 0 ≤ g' r) → (∀ a t' s', Rel t' s' → g (a, t') ≤ g' (a, s')) →
      pv h g (f t q) ≤ pv h' g' (f' s q))
    {g : α × τ → Rat} {g' : α × σ → Rat} (h0 : ∀ r, 0 ≤ g' r) (hg : ∀ a t s, Rel t s → g (a, t) ≤ g' (a, s))
    (T : QP R Q A α) {t : τ} {s : σ} (hr : Rel t s) (v : R.V) : ev h g (T.via f u t) v ≤ ev h' g' (T.via f' u' s) v := by
  induction T generalizing t s v with
  | ret x => exact Rat.mul_le_mul_of_nonneg_left (hg x t s hr) (R.nrm_nonneg v)
  | ask q k ih =>
    simp only [QP.via, ev_ofProg_bind]
    exact hs t s q _ _ hr (fun r => ev_nonneg h' h0 _ v) fun a t' s' r => ih a r v
  | coin d k ih => exact Dist.E_mono _ fun b => ih b hr v
  | meas I k ih => exact lsum_le fun o _ => ih o hr _
  | qry x k ih =>
    show ev h g _ (R.orc (over (x ++ u t) h) v) ≤ ev h' g' _ (R.orc (over (x ++ u' s) h') v)
    rw [over_append, over_append, ho t s hr]
    exact ih hr _
/-- The value of a classical game on the meaning of an algorithm, if the steps pass the reading of the table on. -/
theorem val_den {uY : List Y} (hY : Full uY) (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) (st : τ → Q → Prog X Y (A × τ)) (t : τ)
    (hp : ∀ (l : List X) (σ : Type) (S : Step σ X Y) (s : σ) (F : ((X → Y) × τ) × σ → Rat),
      (((lift (readAll R.y0 l)).via st t).run S s).E F = ((readAll R.y0 l).run S s).E fun r => F ((r.1, t), r.2))
    (T : QP R Q A α) (fin : α × τ → Prog X Y Bool) :
    ((((T.den lift).via st t).bind fin).run (lazy uY) []).E (fun r => ind r.1) =
      val uY [] ((T.via st (fun _ => []) t).bind fun r => .ofProg (fin r)) := by
  have _ := hY
  unfold val QP.den Dist.Pr
  simp only [pvia_bind, prog_bind_assoc, id, QP.born_bind_ofProg, QP.born_via]
  rw [Prog.E_run_bind, Prog.E_run_bind, hp]
end values

end MlDsa.Quant
