import Ml87.Fips204.ReadsOn.Proof.Tools
import Ml87.Common.Hops.Main
import Ml87.Common.Ladder.Proof.Law
-- A copy of `Fips204.ReadsOn.Proof.Games` at the constants of ML-DSA-87.
noncomputable section
namespace ReadsOn
open Common Common.Hop Fips204.LongBall Classical Function
open Fips204 (Xof Bound ml87 stream expandA verifyInternal pkDecode sigDecode toPK toSig)
open scoped ENNReal
variable {I Q Z α β γ σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- On equal draws and answers, the first program returns true where the second does. -/
inductive Above : Prog Z V Bool → Prog Z V Bool → Prop
  | top {p p'} : Leaves (· = true) p → Above p p'
  | ret {a b} : (b = true → a = true) → Above (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Above (k c) (k' c)) → Above (.draw p k) (.draw p k')
  | ask (z : Z) {k k'} : (∀ v, Above (k v) (k' v)) → Above (.ask z k) (.ask z k')
theorem lazy_sure {p : Prog Z V Bool} (h : Leaves (· = true) p) (T) : lazy ν p T = .pure true := by
  induction p generalizing T with
  | ret a => exact congrArg _ h
  | draw p k ih => simp only [lazy, fun b => ih b (h b) T, PMF.bind_const]
  | ask z k ih => simp only [lazy, fun b T => ih b (h b) T, PMF.bind_const]; split <;> rfl
theorem Above.le {p p' : Prog Z V Bool} (h : Above p p') (T) : lazy ν p' T true ≤ lazy ν p T true := by
  induction h generalizing T with
  | top h => rw [lazy_sure h]; exact (PMF.coe_le_one _ _).trans_eq (by simp)
  | @ret a b h => cases a <;> cases b <;> simp_all [lazy]
  | draw p _ ih => simp only [lazy, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a T) _
  | ask z _ ih =>
    simp only [lazy]
    cases T z with
    | some v => exact ih v T
    | none => simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a _) _
theorem Above.along {r : α → β → Prop} {q : Prog Z V α} {q'} (u : Until (fun _ => ∅) r q q') {f f'} (h : ∀ a b, r a b → Above (f a) (f' b)) :
    Above (q.bind f) (q'.bind f') := by
  induction u with
  | ret e => exact h _ _ e
  | draw p _ ih => exact .draw p ih
  | ask z _ ih => exact .ask z fun v => ih v id
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {q : Prog Z V α} {f} (h : Leaves P q) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (q.bind f) := by
  induction q with
  | ret a => exact hf a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_all (q : Prog Z V α) : Leaves (fun _ => True) q := by
  induction q with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask z k ih => exact ih

variable {S : Set Out} (H : HashAt ν S)
def Met (l : Seen V) : Prop := ∃ a ∈ l, a.2 ∈ H.short a.1
theorem stays (q : Prog Z V α) {l} (h : Met H l) : Leaves (fun r => Met H r.2) (q.serve (logger H.isH) l) := by
  induction q generalizing l with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b h
  | ask z k ih =>
    obtain ⟨a, h1, h2⟩ := h
    exact fun v => ih v ⟨a, by dsimp only; split_ifs; exacts [List.mem_cons_of_mem _ h1, h1], h2⟩
theorem step {r : α → β → Prop} {q : Prog Z V α} {q'} (h : Until H.short r q q') {f : α × Seen V → Prog Z V Bool} {f'}
    (goes : ∀ a b l, r a b → Above (f (a, l)) (f' b)) (won : ∀ y, Met H y.2 → Leaves (· = true) (f y)) (l) :
    Above ((q.serve (logger H.isH) l).bind f) (q'.bind f') := by
  induction h generalizing l with
  | ret h => exact goes _ _ l h
  | draw p _ ih => exact .draw p fun c => ih c l
  | @ask z k k' _ ih =>
    refine .ask z fun v => ?_
    by_cases hv : v ∈ H.short z
    · exact .top (leaves_bind (stays H (k v) ⟨⟨z, v⟩, by simp [hv.1], hv⟩) won)
    · exact ih v hv _

section
variable {Γ : Game I R α} {H : HashAt Γ.ν S} {o : Q → Bool} (F : Follows Γ H o)
variable (Γ H o) in
def hostL (x : Q) (s : Γ.σ × Seen Γ.V) : Prog Γ.Z Γ.V (R x × Γ.σ × Seen Γ.V) :=
  if o x then (fun r => (r.1, r.2, s.2)) <$> raise (Γ.host x s.1)
  else (fun r => (r.1.1, r.1.2, r.2)) <$> (raise (Γ.host x s.1)).serve (logger H.isH) s.2
variable (Γ H) in
def lastL (a : α) (s : Γ.σ × Seen Γ.V) : Prog Γ.Z Γ.V Bool :=
  (fun r => @decide (r.1 = true ∨ Met H r.2) (propDecidable _)) <$> (raise (Γ.last a s.1)).serve (logger H.isH) s.2
theorem won (B : Prog Q R α) (s) (l) (h : Met H l) :
    Leaves (· = true) ((B.serve (hostL Γ H o) (s, l)).bind fun r => lastL Γ H r.1 r.2) := by
  induction B generalizing s l with
  | ret a => exact leaves_bind (q := (raise (Γ.last a s)).serve (logger H.isH) l) (stays H _ h) fun y hy => @decide_eq_true _ (propDecidable _) (Or.inr hy)
  | draw p k ih => exact fun b => ih b s l h
  | ask x k ih =>
    show Leaves _ (((hostL Γ H o x (s, l)).bind _).bind _)
    rw [Law.bind_assoc]
    refine leaves_bind (P := fun r => Met H r.2.2) ?_ fun r hr => ih r.1 r.2.1 r.2.2 hr
    unfold hostL; split_ifs
    exacts [leaves_bind (leaves_all _) fun _ _ => h, leaves_bind (stays H _ h) fun _ hy => hy]
theorem rest (B : Prog Q R α) (s s') (e : F.same s s') (l) : Above ((B.serve (hostL Γ H o) (s, l)).bind fun r => lastL Γ H r.1 r.2)
    ((B.serve F.host s').bind fun r => F.last r.1 r.2) := by
  induction B generalizing s s' l with
  | ret a =>
    show Above (((raise (Γ.last a s)).serve (logger H.isH) l).bind _) (F.last a s')
    rw [← show (F.last a s').bind .ret = F.last a s' from bind_pure (F.last a s')]
    refine step H (F.ends a s s' e) (fun b b' l e => .ret fun h => @decide_eq_true _ (propDecidable _) (Or.inl (e h))) (fun y hy => ?_) l
    exact @decide_eq_true _ (propDecidable _) (Or.inr hy)
  | draw p k ih => exact .draw p fun b => ih b s s' e l
  | ask x k ih =>
    show Above (((hostL Γ H o x (s, l)).bind _).bind _) (((F.host x s').bind _).bind _)
    rw [Law.bind_assoc, Law.bind_assoc]
    unfold hostL
    split_ifs with hx
    · rw [Law.map_bind]; exact .along (F.oracle x s s' hx e) fun a b e => by obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; cases e.1; exact ih a t t' e.2 l
    · rw [Law.map_bind]
      refine step H (F.moves x s s' hx e) (fun a b l e => ?_) (fun y hy => won _ _ _ hy) l
      obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; cases e.1; exact ih a t t' e.2 l
end

theorem games_at {e : ℕ} (m : (unif Out).toOuterMeasure S ≤ 1 / 2 ^ e) {Γ : Game I R α} (H : HashAt Γ.ν S) {o} {A : I → Prog Q R α} {v : Gains}
    {k n : ℕ} (hP : Γ.Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A) (hn : Γ.Own o (onSide H.isH) A n) :
    WithinGames Γ H o A (Γ.chance A + max 0 (v.search k n (1 / 2 ^ e))) := by
  intro F
  have c := Hop.collides I Q α R Γ o H.isH A
  have rare := (c.2 v k n hP hv).2 H.short (1 / 2 ^ e) (by positivity) (fun z hz => (H.small m z).trans (le_of_eq (by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num)]
    simp [hz]))) hn
  refine le_trans ?_ (add_le_add c.1.le rare)
  let G := Γ.logged o H.isH fun b _ l => b ∨ Met H l
  refine le_trans (?_ : _ ≤ G.chance A) ?_
  · unfold G Game.logged
    rw [(@fixes _ _ _ _ _ _ _ _ _ _ _ A).2.1, (@fixes _ _ _ _ _ _ _ _ _ _ _ A).2.1]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Above.le ?_ _)
    show Above ((_ <$> _ : Prog _ _ _).bind _) (F.first.bind _)
    rw [Law.map_bind]
    refine step H F.starts (fun a b l e => ?_) (fun y hy => won (o := o) (A y.1.1) y.1.2 y.2 hy) []
    obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; cases e.1; exact rest F (A a) t t' e.2 l
  · have low {β γ : Type} (f : β → γ) (p : Prog Γ.Z Γ.V β) : lower (f <$> p) = f <$> lower p := by
      induction p with
      | ret a => rfl
      | draw p k ih => exact congrArg _ (funext ih)
      | ask z k ih => exact congrArg _ (funext ih)
    have := splits I Q α R G A (Bool × Seen Γ.V) (fun a s => lower ((raise (Γ.last a s.1)).serve (logger H.isH) s.2))
      (fun r => @decide (r.1 = true ∨ Met H r.2) (propDecidable _)) (fun r => @decide (r.1 = true) (propDecidable _))
      (fun r => @decide (Met H r.2) (propDecidable _)) (fun b h => by simpa using h)
    unfold G Game.logged Game.on at this ⊢
    simp only [low] at this ⊢
    exact this
theorem liftsGames : LiftsGames := fun _ _ _ _ _ H _ _ _ _ _ => games_at short_mass H
/-- For a chance stated by Pr. -/
theorem within_pr {p : P Prop} {n : ℕ} {x : ℝ} (hc : Law.Calls (fun _ => true) p n) (h : Pr p ≤ x) : Within alone p (x + n / 2 ^ 331) :=
  within_random alone hc ((Ladder.rom_pr p).trans_le h)
/-- For a game, against any adversary with gains v. -/
theorem within_gains {Γ : Game I R α} (H : HashAt Γ.ν) {o} {A : I → Prog Q R α} {v : Gains} {k n : ℕ} {x : ℝ}
    (hP : Γ.Profile o (fun _ => false) fun _ => k) (hv : v.Bounds o A) (hn : Γ.Own o (onSide H.isH) A n) (h : Γ.chance A ≤ x) :
    WithinGames Γ H o A (x + max 0 (v.search k n (1 / 2 ^ 331))) := (liftsGames _ _ _ _ Γ H o A v k n hP hv hn).mono (add_le_add h le_rfl)
theorem counted_one (q n : ℕ) : max 0 ((Gains.counted q).search 1 n (1 / 2 ^ 331)) = (q + n : ℕ) / 2 ^ 331 :=
  (max_eq_right (by simp only [Gains.counted]; positivity)).trans (by simp [Gains.counted, div_eq_mul_inv])
end ReadsOn
