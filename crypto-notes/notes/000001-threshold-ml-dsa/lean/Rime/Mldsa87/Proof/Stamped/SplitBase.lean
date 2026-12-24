import Common.Hops.Proof.BoxLog
import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
import Rime.Mldsa87.Proof.Stamped.CountShape
import Rime.Proof.Functions
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open scoped ENNReal
variable {I Q Z α β γ σ τ D : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem serve_proj (π : τ → σ) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    (e : ∀ x t, (fun r => (r.1, π r.2)) <$> h' x t = h x (π t)) (p : Prog Q R α) (t : τ) :
    (fun r => (r.1, π r.2)) <$> p.serve h' t = p.serve h (π t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b t)
  | ask x k ih =>
    show ((h' x t).bind _).bind _ = (h x (π t)).bind _
    rw [← e, Law.bind_assoc]
    exact (congrArg (h' x t).bind (funext fun r : R x × τ => ih r.1 r.2)).trans
      (Law.bind_assoc (h' x t) (fun r => .ret (r.1, π r.2)) fun r : R x × σ => (k r.1).serve h r.2).symm
theorem play_proj (π : τ → σ) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    (e : ∀ x t, (fun r => (r.1, π r.2)) <$> h' x t = h x (π t)) (f : Prog Z V (I × τ)) (l : α → σ → Prog Z V β)
    (A : I → Prog Q R α) : play f h' (fun a t => l a (π t)) A = play ((fun r => (r.1, π r.2)) <$> f) h l A := by
  unfold play
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc f (fun r => .ret (r.1, π r.2)) _).symm
  show _ = ((A y.1).serve h (π y.2)).bind _
  rw [← serve_proj π e]
  exact (Law.bind_assoc ((A y.1).serve h' y.2) (fun r => .ret (r.1, π r.2)) fun r => l r.1 r.2).symm
variable (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) (A : I → Prog Q R α)
theorem chance_map (E : β → Bool) : (Game.on ν f h fun a s => E <$> l a s).chance A =
    (avg (lazy ν (play f h l A) fun _ => none) fun b => indB (E b)).toReal := by
  rw [chance_on, play_map, lazy_map, map_true]
theorem on_split (E E₁ E₂ : β → Bool) (e : ∀ b, E b → E₁ b ∨ E₂ b) : (Game.on ν f h fun a s => E <$> l a s).chance A ≤
    (Game.on ν f h fun a s => E₁ <$> l a s).chance A + (Game.on ν f h fun a s => E₂ <$> l a s).chance A := by
  have fin (E : β → Bool) (q : PMF β) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  rw [chance_map, chance_map, chance_map, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) ?_
  unfold avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [← mul_add]
  have one (x y z : Bool) (h : x → y ∨ z) : indB x ≤ indB y + indB z := by
    revert h; cases x <;> cases y <;> cases z <;> simp [indB]
  exact mul_le_mul_right (one _ _ _ (e b)) _
theorem lazy_const (p : Prog Z V β) (c : γ) (T : Tab V) : lazy ν ((fun _ => c) <$> p) T = lazy ν (pure c) T := by
  rw [lazy_map]; exact PMF.map_const _ _
theorem on_last {l l' : α → σ → Prog Z V Bool} (e : ∀ a s T, lazy ν (l a s) T = lazy ν (l' a s) T) :
    (Game.on ν f h l).chance A = (Game.on ν f h l').chance A := by rw [chance_on, chance_on, Rule.lazy_play ν f h A e]
theorem leaves_serve {Inv : σ → Prop} (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog Q R α) (s : σ)
    (i : Inv s) : Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b s i
  | ask x k ih => exact leaves_bind (step x s i) fun r => ih r.1 r.2
theorem on_le_inv (Inv : σ → Prop) (E E' : β → Bool) (first : Leaves (fun r => Inv r.2) f)
    (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (last : ∀ a s, Inv s → Leaves (fun b => E b → E' b) (l a s)) :
    (Game.on ν f h fun a s => E <$> l a s).chance A ≤ (Game.on ν f h fun a s => E' <$> l a s).chance A := by
  rw [chance_on, chance_on, Rule.play_map, Rule.play_map]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le ν (leaves_bind first fun y i =>
    leaves_bind (leaves_serve h step (A y.1) y.2 i) fun r => last r.1 r.2) _)
variable (watch : Z → Bool)
theorem leaves_logger {P : β → Prop} {p : Prog Z V β} (hp : Leaves P p) (L : Seen V) :
    Leaves (fun r => P r.1 ∧ L ⊆ r.2) (p.serve (logger watch) L) := by
  induction p generalizing L with
  | ret a => exact ⟨hp, fun _ h => h⟩
  | draw q k ih => exact fun b => ih b (hp b) L
  | ask z k ih =>
    intro y
    refine leaves_imp (ih y (hp y) _) fun r hr => ⟨hr.1, fun e he => hr.2 ?_⟩
    split_ifs
    · exact List.mem_cons_of_mem _ he
    · exact he
theorem collide_le (T : Tools) (o : Q → Bool) (l : α → σ → Prog Z V Bool) (mark : (z : Z) → V z → D) (Inv : σ → Seen V → Prop)
    (first : Leaves (fun r => Inv r.1.2 r.2) (f.serve (logger watch) []))
    (ora : ∀ x s L, o x → Inv s L → Leaves (fun r => Inv r.2 L) (h x s))
    (step : ∀ x s L, ¬ o x → Inv s L → Leaves (fun r => Inv r.1.2 r.2) ((h x s).serve (logger watch) L))
    (last : ∀ a s L, Inv s L → Leaves (fun r => r.1 → ¬ Apart mark r.2) ((l a s).serve (logger watch) L))
    (v : Gains) (k n : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (pr : (Game.on ν f h l).Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A)
    (sp : Spread (Game.on ν f h l) watch mark γ) (own : (Game.on ν f h l).Own o (onSide watch) A n) :
    (Game.on ν f h l).chance A ≤ v.collide k n γ := by
  obtain ⟨c1, c2⟩ := T.collides I Q α R (Game.on ν f h l) o watch A
  refine le_trans ?_ (((c2 v k n pr hv).1 D mark γ hγ sp).1 own)
  rw [← c1]
  simp only [Game.logged, Game.on, raise_lower]
  refine on_le_inv ν _ _ (fun a (s : σ × Seen V) => (l a s.1).serve (logger watch) s.2) A (fun s => Inv s.1 s.2) _ _
    (leaves_bind first fun _ i => i) (fun x s i => ?_) fun a s i => leaves_imp (last a s.1 s.2 i) fun r hr e => ?_
  · split_ifs with e
    · exact leaves_bind (ora x s.1 s.2 e i) fun _ i => i
    · exact leaves_bind (step x s.1 s.2 e i) fun _ i => i
  · exact @decide_eq_true _ (propDecidable _) (hr (@of_decide_eq_true _ (propDecidable _) e))
theorem calls_lower {p : Prog Z V β} {n : ℕ} (c : Empty ⊕ Z → Bool) (h : Law.Calls (fun _ => true) p n) : Law.Calls c (lower p) n := by
  exact Law.calls_mono (calls_via (k := 1) (c' := c) h fun x => (calls_one _ : Law.Calls c (call (R := Two Nothing V) (Sum.inr x)) 1))
    (one_mul n).le

theorem mass_dig {Y : Type} (p : PMF Y) (m : Y → Dig) (e : p.map m = unif Dig) (d : Dig) :
    p.toOuterMeasure {y | m y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  have : p.toOuterMeasure {y | m y = d} = (p.map m) d := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [this, e, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem unif_fst {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] : (unif (X × Y)).map Prod.fst = unif X := by
  have := Reprogram.unif_prod (A := X) (B := Y) fun x => PMF.pure x.1
  exact this.trans (by simp)
theorem law_mark {ρ : Row} {W : World ρ.n} (x : Pt ρ W) (h : marked x) : x.law.map (mark x) = unif Dig := by
  cases x with
  | commit => exact unif_fst
  | digits => cases h
  | offset => cases h
  | _ => exact PMF.map_id (unif Dig)
theorem unif_head : (unif Out).map (B.take 64) = unif Dig := by
  let e : Out ≃ Dig × (Fin 192 → Fin 256) := (Fin.appendEquiv 64 192).symm
  have m : (unif Out).map e = unif _ := unif_map_equiv e
  rw [← unif_fst (X := Dig) (Y := Fin 192 → Fin 256), ← m, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun o => funext fun i => by
    simp only [B.take, B.slice, Nat.zero_add]; rw [dif_pos (by omega)]; rfl)
end Rime.Mldsa87.Share.Cnt
