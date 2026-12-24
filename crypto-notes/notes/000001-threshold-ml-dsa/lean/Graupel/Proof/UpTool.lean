import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Table
import Common.Tools.Prog
import Graupel.Proof.Layer.Prim.Law
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up
open Classical Function Common
open Graupel.Proof.Hops Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
variable {I Q α I' Q' α' Z Z' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

structure Fix (I : Type) {Q : Type} (R : Q → Type) (α : Type) where
  (σ : Type) (first : PMF (I × σ)) (host : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
def Fix.worth (M : Fix I R α) (A : I → Prog Q R α) : ℝ≥0∞ := avg M.first fun y => val M.host M.fin (A y.1) y.2
def Fix.on (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) :
    Fix I R α := ⟨σ, fixed g f, fun x s => fixed g (h x s), fun a s => fixed g (l a s) true⟩
def beside (g : (z : Z) → V z) (H : (x : Q') → τ → PMF (R' x × τ)) : (y : Q' ⊕ Z) → τ → PMF (Two R' V y × τ)
  | .inl x, t => H x t
  | .inr z, t => .pure (g z, t)
def Fix.under (M : Fix I' R' α') (L : Layer I R α I' R' α') (g : (z : L.Z) → L.V z) : Fix I R α :=
  ⟨L.σ × M.σ, M.first.bind fun y => (lawWith (beside g M.host) (L.first y.1) y.2).map fun r => (r.1.1, r.1.2, r.2),
    fun x s => (lawWith (beside g M.host) (L.host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
    fun a s => val (beside g M.host) M.fin (L.last a s.1) s.2⟩
theorem val_call (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (fin : R x → σ → ℝ≥0∞) (s : σ) :
    val h fin (call x) s = avg (h x s) fun r => fin r.1 r.2 := by simp [call]
theorem avg_under (M : Fix I' R' α') (L : Layer I R α I' R' α') (g) (x : Q) (s : L.σ) (t : M.σ) (F) :
    avg ((M.under L g).host x (s, t)) F = val (beside g M.host) (fun r t => F (r.1, r.2, t)) (L.host x s) t :=
  Hyb.avg_map ..
theorem first_under (M : Fix I' R' α') (L : Layer I R α I' R' α') (g) (F) : avg (M.under L g).first F =
    avg M.first fun y => val (beside g M.host) (fun r t => F (r.1, r.2, t)) (L.first y.1) y.2 :=
  (Hyb.avg_bind' ..).trans (congrArg (avg M.first) (funext fun _ => Hyb.avg_map ..))
def _root_.Common.Game.fix (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) : Fix I R α :=
  .on g (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)
theorem worth_on (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Fix.on g f h l).worth A = fixed g (play f h l A) true := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => (fixed_run ..).symm)
theorem fix_on (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (g) :
    (Game.on ν f h l).fix g = .on g f h l := by simp only [Game.fix, Game.on, raise_lower]
theorem host_on (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (g) (x s) :
    ((Game.on ν f h l).fix g).host x s = fixed g (h x s) := congrArg (fixed g) (raise_lower _)
theorem first_on (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (g) :
    ((Game.on ν f h l).fix g).first = fixed g f := congrArg (fixed g) (raise_lower _)
theorem fin_on (ν) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (g) (a s) :
    ((Game.on ν f h l).fix g).fin a s = fixed g (l a s) true := congrArg (fixed g · true) (raise_lower _)
theorem fixed_via (g : (z : Z') → V' z) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V β) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_right {Z₀ : Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) β) :
    fixed g (raise (right p)) = fixed (fun z => g (.inr z)) (raise p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fix_comp (L : Layer I R α I' R' α') (Γ : Game I' R' α') (g : (z : L.Z ⊕ Γ.Z) → Two L.V Γ.V z) :
    Game.fix (L.comp Γ) g = (Γ.fix fun z => g (.inr z)).under L fun z => g (.inl z) := by
  have e : (fun y t => fixed g (raise (Γ.inner L.V y t))) = beside (fun z => g (.inl z)) (Γ.fix fun z => g (.inr z)).host := by
    funext y t; rcases y with x | z; exacts [fixed_right .., rfl]
  have s {γ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ) (t) : fixed g (raise (p.serve (Γ.inner L.V) t)) =
      lawWith (beside (fun z => g (.inl z)) (Γ.fix fun z => g (.inr z)).host) p t := by rw [raise_serve, fixed_serve, e]; rfl
  unfold Game.fix Fix.on Fix.under
  congr 1
  · exact (congrArg _ (raise_bind ..)).trans ((fixed_bind ..).trans (congrArg₂ _ (fixed_right ..) (funext fun y =>
      (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (s ..))))))
  · funext x t; exact (congrArg _ (raise_map ..)).trans ((fixed_map ..).trans (congrArg _ (s ..)))
  · funext a t
    refine (congrArg (fixed g · true) (raise_bind ..)).trans ((congrArg (· true) (fixed_bind ..)).trans ((bind_true ..).trans ?_))
    rw [s]; exact congrArg _ (funext fun r => congrArg (· true) (fixed_right ..))

structure Part (Γ : Game I R α) (ν : (z : Z) → PMF (V z)) where
  (e : Γ.Z → Z) (m : (z : Γ.Z) → V (e z) → Γ.V z) (inj : Injective e) (law : ∀ z, (ν (e z)).map (m z) = Γ.ν z)
def Part.pull {Γ : Game I R α} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (g : (z : Z) → V z) (z : Γ.Z) : Γ.V z := P.m z (g (P.e z))
theorem compare [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {Γ : Game I R α} {Γ' : Game I' R' α'} (P : Part Γ ν)
    (P' : Part Γ' ν) (A) (A') (p : Prog Z V Bool)
    (h : ∀ g, (Γ.fix (P.pull g)).worth A ≤ (Γ'.fix (P'.pull g)).worth A' + fixed g p true) :
    Γ.chance A ≤ Γ'.chance A' + (lazy ν p (fun _ => none) true).toReal := by
  rw [chance_eq, chance_eq, ← Moment.tables.1 _ _ _ _ _ _ _ P.e P.m _ P.inj P.law,
    ← Moment.tables.1 _ _ _ _ _ _ _ P'.e P'.m _ P'.inj P'.law, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simpa using lazy_le ν _ _ p 1 0 fun g => by
    rw [fixed_via, fixed_via, one_mul, add_zero]
    exact (worth_on ..).symm.trans_le ((h g).trans_eq (congrArg (· + _) (worth_on ..)))
theorem compare' [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {Γ : Game I R α} {Γ' : Game I' R' α'} (P : Part Γ ν)
    (P' : Part Γ' ν) (A) (A') (h : ∀ g, (Γ.fix (P.pull g)).worth A ≤ (Γ'.fix (P'.pull g)).worth A') :
    Γ.chance A ≤ Γ'.chance A' := by
  simpa [lazy_pure] using compare P P' A A' (pure false) fun g => (h g).trans le_self_add
def Part.self (Γ : Game I R α) : Part Γ Γ.ν := ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
def Part.bare {Γ : Game I' R' α'} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (L : Layer I R α I' R' α') [IsEmpty L.Z] :
    Part (L.comp Γ) ν :=
  ⟨Sum.elim isEmptyElim P.e, fun | .inl z => isEmptyElim z | .inr z => P.m z,
    by rintro (a | a) (b | b) h; exacts [isEmptyElim a, isEmptyElim a, isEmptyElim b, congrArg _ (P.inj h)],
    fun | .inl z => isEmptyElim z | .inr z => P.law z⟩

theorem val_lost {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (dead : σ → Prop)
    (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2) (lost : ∀ a s, dead s → fin a s = 0) (p : Prog Q R α) :
    ∀ s, dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
  | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
  | ask x k ih =>
    intro s b; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
theorem Fix.le (M M' : Fix I R α) (Rel : M.σ → M'.σ → Prop) (dead : M.σ → Prop)
    (stay : ∀ x s, dead s → ∀ r ∈ (M.host x s).support, dead r.2) (lost : ∀ a s, dead s → M.fin a s = 0)
    (first : ∀ F F', (∀ i s t, Rel s t → F (i, s) ≤ F' (i, t)) → (∀ i s, dead s → F (i, s) = 0) → avg M.first F ≤ avg M'.first F')
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → (∀ r s', dead s' → F (r, s') = 0) →
      avg (M.host x s) F ≤ avg (M'.host x t) F')
    (last : ∀ a s t, Rel s t → M.fin a s ≤ M'.fin a t) (A) : M.worth A ≤ M'.worth A := by
  have zero := val_lost dead stay lost
  have key (p : Prog Q R α) : ∀ s t, Rel s t → val M.host M.fin p s ≤ val M'.host M'.fin p t := by
    induction p with
    | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
    | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
    | ask x k ih =>
      intro s t e; rw [val_ask, val_ask]; exact step x s t _ _ e (fun r s' t' e' => ih r s' t' e') fun r s' d => zero _ s' d
  exact first _ _ (fun i s t e => key _ s t e) fun i s d => zero _ s d
end Graupel.Proof.Up
