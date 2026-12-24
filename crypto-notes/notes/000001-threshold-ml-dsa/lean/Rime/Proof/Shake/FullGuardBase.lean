import Rime.Proof.Game.RareUntil
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Guarding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Seeds Rime.Model.Rarely
open scoped ENNReal
variable {I Q α β γ σ Z : Type} {R : Q → Type} {V : Z → Type}
def Fine (good : Q → Prop) (rare : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Fine good rare P (k b)
  | .ask x k => good x ∧ ∀ r, rare x r ∨ Fine good rare P (k r)
section
variable {good : Q → Prop} {rare : (x : Q) → R x → Prop} {P : α → Prop} {P' : β → Prop}
theorem Fine.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Fine good rare P p) (h' : ∀ a, P a → Fine good rare P' (f a)) :
    Fine good rare P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem Fine.imp {P₁ : α → Prop} {p : Prog Q R α} (h : Fine good rare P p) (i : ∀ a, P a → P₁ a) : Fine good rare P₁ p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem Fine.via {Q' : Type} {R' : Q' → Type} {good' : Q' → Prop} {rare' : (x : Q') → R' x → Prop} {r : (x : Q) → Prog Q' R' (R x)}
    (link : ∀ x, good x → Fine good' rare' (fun a => ¬ rare x a) (r x)) {p : Prog Q R α} (h : Fine good rare P p) :
    Fine good' rare' P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (link x h.1).bind fun a n => ih a ((h.2 a).resolve_left n)
end
inductive Till (bad : (z : Z) → V z → Prop) (P : β → Prop) : Prog Z V β → Prog Z V β → Prop
  | ret (a) : P a → Till bad P (.ret a) (.ret a)
  | draw {δ : Type} (p : PMF δ) (k k') : (∀ b, Till bad P (k b) (k' b)) → Till bad P (.draw p k) (.draw p k')
  | ask (z) (k k') : (∀ r, ¬ bad z r → Till bad P (k r) (k' r)) → Till bad P (.ask z k) (.ask z k')
section
variable {bad : (z : Z) → V z → Prop} {P : β → Prop} {P' : γ → Prop}
theorem Till.refl {p : Prog Z V β} (h : Leaves P p) : Till bad P p p := by
  induction p with
  | ret a => exact .ret a h
  | draw q k ih => exact .draw q k k fun b => ih b (h b)
  | ask z k ih => exact .ask z k k fun r _ => ih r (h r)
theorem Till.bind {p q : Prog Z V β} {f f' : β → Prog Z V γ} (h : Till bad P p q) (h' : ∀ a, P a → Till bad P' (f a) (f' a)) :
    Till bad P' (p >>= f) (q >>= f') := by
  induction h with
  | ret a u => exact h' a u
  | draw q k k' _ ih => exact .draw q _ _ ih
  | ask z k k' _ ih => exact .ask z _ _ ih
theorem Fine.till {good : Q → Prop} {rare : (x : Q) → R x → Prop} {t t' : (x : Q) → Prog Z V (R x)}
    (link : ∀ x, good x → Till bad (fun a => ¬ rare x a) (t x) (t' x)) {p : Prog Q R β} (h : Fine good rare P p) :
    Till bad P (p.via t) (p.via t') := by
  induction p with
  | ret a => exact .ret a h
  | draw q k ih => exact .draw q _ _ fun b => ih b (h b)
  | ask x k ih => exact (link x h.1).bind fun a n => ih a ((h.2 a).resolve_left n)
end
variable (g : (z : Z) → V z) (watch : Z → Bool) (rare : (z : Z) → Set (V z))
theorem Till.avg_le {P : β → Prop} {p q : Prog Z V β} (h : Till (fun z r => watch z ∧ r ∈ rare z) P p q) {F F' : β → ℝ≥0∞}
    {E : β × Seen V → ℝ≥0∞} (one : ∀ a, F a ≤ 1) (le : ∀ a l, P a → F a ≤ F' a + E (a, l))
    (hit : ∀ a l, Seeds.Rare rare l → 1 ≤ E (a, l)) :
    ∀ l, avg (fixed g p) F ≤ avg (fixed g q) F' + avg (fixed g (p.serve (logger watch) l)) E := by
  induction h with
  | ret a u => intro l; simpa only [fixed, Prog.serve, avg_pure] using le a l u
  | draw q k k' _ ih =>
    intro l
    simp only [fixed, Prog.serve, avg_bind', ← avg_add']
    exact avg_le_avg fun b _ => ih b l
  | ask z k k' _ ih =>
    intro l
    by_cases b : watch z ∧ g z ∈ rare z
    · refine (Rarely.avg_le_one _ one).trans (le_trans ?_ le_add_self)
      exact one_le_logged g watch rare (k (g z)) (l := if watch z then ⟨z, g z⟩ :: l else l)
        ⟨⟨z, g z⟩, by rw [if_pos b.1]; exact List.mem_cons_self, b.2⟩ hit
    · exact ih _ b _
theorem ind_avg (p : PMF Bool) : avg p indB = p true := by
  exact (map_true p id).symm.trans (by rw [PMF.map_id])
theorem leaves_support {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl : b = a := by simpa [fixed] using hb
             exact h
  | draw q k ih =>
    intro b hb
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb
    exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
variable {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l l' : α → σ → Prog Z V Bool} {o : Q → Bool} {Inv : σ → Prop}
  (same : ∀ x s, o x → Inv s → h x s = h' x s ∧ Leaves (fun r => Inv r.2) (h x s))
  (near : ∀ x s, ¬ o x → Inv s → Till (fun z r => watch z ∧ r ∈ rare z) (fun r => Inv r.2) (h x s) (h' x s))
  (last : ∀ a s, Inv s → Till (fun z r => watch z ∧ r ∈ rare z) (fun _ => True) (l a s) (l' a s))
include same near last
theorem val_split (p : Prog Q R α) : ∀ s t, Inv s → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤
    val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) p s +
    val (fun x s => fixed g (Rarely.logHost watch h o x s)) (fun a s => fixed g (Rarely.logLast watch rare l a s) true) p (s, t) := by
  induction p with
  | ret a =>
    intro s t i
    simp only [val_ret]
    rw [Rarely.logLast, fixed_map, map_true, ← ind_avg, ← ind_avg]
    exact (last a s i).avg_le g watch rare (fun b => by cases b <;> simp [indB]) (fun _ _ _ => le_self_add)
      (fun _ _ e => by simp [indB, e]) t
  | draw q k ih => exact fun s t i => by simp only [val_draw, ← avg_add']; exact avg_le_avg fun b _ => ih b s t i
  | ask x k ih =>
    intro s t i
    simp only [val_ask, Rarely.logHost]
    split_ifs with c
    · rw [fixed_map, avg_map, ← (same x s c i).1, ← avg_add']
      exact avg_le_avg fun r hr => ih _ _ _ (leaves_support g (same x s c i).2 r hr)
    · rw [fixed_map, avg_map]
      exact (near x s c i).avg_le g watch rare (fun _ => Rarely.val_le_one ..) (fun r t u => ih _ _ _ u)
        (fun r t e => val_one g watch rare h l o _ _ _ e) t
omit g
theorem till_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} (first : Leaves (fun r => Inv r.2) f)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ (Game.on ν f h' l').chance A +
      ((Game.on ν f h l).logged o watch fun _ _ t => ∃ a ∈ t, a.2 ∈ rare a.1).chance A := by
  have e : ((Game.on ν f h l).logged o watch fun _ _ t => ∃ a ∈ t, a.2 ∈ rare a.1) = Game.on ν
      ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger watch) []) (Rarely.logHost watch h o) (Rarely.logLast watch rare l) := by
    unfold Game.logged
    simp only [Game.on, raise_lower]
    rfl
  rw [e, chance_on, chance_on, chance_on]
  have := (fixes _ _ _ _ _ _ _ ν f h l A).2.2 (play f h l A) (play f h' l' A) (play ((fun r => (r.1.1, r.1.2, r.2)) <$>
      f.serve (logger watch) []) (Rarely.logHost watch h o) (Rarely.logLast watch rare l) A) 1 0 (by simp) (by simp) fun g => by
    simp only [play, fixed_bind, bind_true, fixed_map, avg_map, one_mul, add_zero]
    simp only [← bind_true, ← fixed_bind, fixed_run, comp_def]
    refine (Till.refl first).avg_le g watch rare (fun _ => Rarely.val_le_one ..) (fun r t u => ?_) (fun r t e => ?_) []
    · exact val_split g watch rare same near last _ _ t u
    · exact val_one g watch rare h l o _ _ _ e
  simpa using this
end Rime.Shake.Guarding
