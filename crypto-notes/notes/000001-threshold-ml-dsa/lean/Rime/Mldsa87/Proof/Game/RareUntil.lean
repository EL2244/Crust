import Common.Hops.Proof.LawVal
import Rime.Mldsa87.Proof.Game.RarePlan
import Rime.Proof.Core.Seed.Peek
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Seeds
open scoped ENNReal
variable {I Q α α' β γ σ Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {bad : (z : Z) → V z → Prop}

theorem Until.refl (p : Prog Z V β) : Until bad p p := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q k k ih
  | ask z k ih => exact .ask z k k fun r _ => ih r
theorem Until.bind {p q : Prog Z V β} {f f' : β → Prog Z V γ} (h : Until bad p q) (h' : ∀ a, Until bad (f a) (f' a)) :
    Until bad (p >>= f) (q >>= f') := by
  induction h with
  | ret a => exact h' a
  | draw q k k' _ ih => exact .draw q _ _ ih
  | ask z k k' _ ih => exact .ask z _ _ ih
theorem Until.via {bad' : (z : Z') → V' z → Prop} {r : (z : Z) → Prog Z' V' (V z)}
    (link : ∀ z, (∀ a, ¬ bad z a) ∨ ∃ (y : Z') (m : V' y → V z), r z = .ask y (fun a => .ret (m a)) ∧ ∀ a, bad z (m a) → bad' y a)
    {p q : Prog Z V β} (h : Until bad p q) : Until bad' (p.via r) (q.via r) := by
  induction h with
  | ret a => exact .ret a
  | draw q k k' _ ih => exact .draw q _ _ ih
  | ask z k k' _ ih =>
    show Until bad' (r z >>= fun a => (k a).via r) (r z >>= fun a => (k' a).via r)
    rcases link z with n | ⟨y, m, e, i⟩
    · exact (Until.refl _).bind fun a => ih a (n a)
    · rw [e]; exact .ask y _ _ fun a n => ih _ fun b => n (i a b)

namespace Rarely
variable (g : (z : Z) → V z) (watch : Z → Bool) (rare : (z : Z) → Set (V z))
theorem avg_le_one (p : PMF β) {F : β → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
  (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
theorem one_le_logged (p : Prog Z V β) {l : Seen V} (e : Seeds.Rare rare l) {E : β × Seen V → ℝ≥0∞}
    (h : ∀ a l, Seeds.Rare rare l → 1 ≤ E (a, l)) : 1 ≤ avg (fixed g (p.serve (logger watch) l)) E := by
  rw [← avg_const (fixed g (p.serve (logger watch) l)) 1]
  obtain ⟨u, m, y⟩ := e
  exact avg_le_avg fun r hr => h _ _ ⟨u, logger_grows g watch p l r hr u m, y⟩
theorem _root_.Rime.Mldsa87.MaskedForm.Model.Until.avg_le {p q : Prog Z V β} (h : Until (fun z r => watch z ∧ r ∈ rare z) p q) {F F' : β → ℝ≥0∞}
    {E : β × Seen V → ℝ≥0∞} (one : ∀ a, F a ≤ 1) (le : ∀ a l, F a ≤ F' a + E (a, l))
    (hit : ∀ a l, Seeds.Rare rare l → 1 ≤ E (a, l)) :
    ∀ l, avg (fixed g p) F ≤ avg (fixed g q) F' + avg (fixed g (p.serve (logger watch) l)) E := by
  induction h with
  | ret a => intro l; simpa only [fixed, Prog.serve, avg_pure] using le a l
  | draw q k k' _ ih =>
    intro l
    simp only [fixed, Prog.serve, avg_bind', ← avg_add']
    exact avg_le_avg fun b _ => ih b l
  | ask z k k' _ ih =>
    intro l
    by_cases b : watch z ∧ g z ∈ rare z
    · refine (avg_le_one _ one).trans (le_trans ?_ le_add_self)
      exact one_le_logged g watch rare (k (g z)) (l := if watch z then ⟨z, g z⟩ :: l else l)
        ⟨⟨z, g z⟩, by rw [if_pos b.1]; exact List.mem_cons_self, b.2⟩ hit
    · exact ih _ b _

variable (h h' : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (o : Q → Bool)
def logHost (x : Q) (s : σ × Seen V) : Prog Z V (R x × σ × Seen V) :=
  if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger watch) s.2
def logLast (a : α) (s : σ × Seen V) : Prog Z V Bool :=
  (fun r => decide (Seeds.Rare rare r.2)) <$> (l a s.1).serve (logger watch) s.2
theorem val_one (p : Prog Q R α) : ∀ s t, Seeds.Rare rare t → 1 ≤ val (fun x s => fixed g (logHost watch h o x s))
    (fun a s => fixed g (logLast watch rare l a s) true) p (s, t) := by
  induction p with
  | ret a =>
    intro s t e
    rw [val_ret, logLast, fixed_map, map_true]
    exact one_le_logged g watch rare _ e fun _ _ e => by simp [indB, e]
  | draw q k ih => exact fun s t e => by rw [val_draw, ← avg_const q 1]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e
    rw [val_ask, logHost]
    split_ifs
    · rw [fixed_map, avg_map, ← avg_const (fixed g (h x s)) 1]
      exact avg_le_avg fun r _ => ih _ _ _ e
    · rw [fixed_map, avg_map]
      exact one_le_logged g watch rare _ e fun r t e => ih _ _ _ e
theorem val_le_one (p : Prog Q R α) (s : σ) : val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤ 1 :=
  avg_le_one _ fun _ => PMF.coe_le_one _ _
variable {h h' o} (same : ∀ x s, o x → h x s = h' x s)
  (near : ∀ x s, ¬ o x → Until (fun z r => watch z ∧ r ∈ rare z) (h x s) (h' x s))
include same near
theorem val_split (p : Prog Q R α) : ∀ s t, val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤
    val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l a s) true) p s +
    val (fun x s => fixed g (logHost watch h o x s)) (fun a s => fixed g (logLast watch rare l a s) true) p (s, t) := by
  induction p with
  | ret a => exact fun s t => by simp only [val_ret]; exact le_self_add
  | draw q k ih => exact fun s t => by simp only [val_draw, ← avg_add']; exact avg_le_avg fun b _ => ih b s t
  | ask x k ih =>
    intro s t
    simp only [val_ask, logHost]
    split_ifs with c
    · rw [fixed_map, avg_map, ← same x s c, ← avg_add']
      exact avg_le_avg fun r _ => ih _ _ _
    · rw [fixed_map, avg_map]
      exact (near x s c).avg_le g watch rare (fun _ => val_le_one ..) (fun r t => ih _ _ _)
        (fun r t e => val_one g watch rare h l o _ _ _ e) t
omit g
theorem until_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f h' l).chance A +
      ((Game.on ν f h l).logged o watch fun _ _ t => ∃ a ∈ t, a.2 ∈ rare a.1).chance A := by
  have e : ((Game.on ν f h l).logged o watch fun _ _ t => ∃ a ∈ t, a.2 ∈ rare a.1) = Game.on ν
      ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger watch) []) (logHost watch h o) (logLast watch rare l) := by
    unfold Game.logged
    simp only [Game.on, raise_lower]
    rfl
  rw [e, chance_on, chance_on, chance_on]
  have := (fixes _ _ _ _ _ _ _ ν f h l A).2.2 (play f h l A) (play f h' l A) (play ((fun r => (r.1.1, r.1.2, r.2)) <$>
      f.serve (logger watch) []) (logHost watch h o) (logLast watch rare l) A) 1 0 (by simp) (by simp) fun g => by
    simp only [play, fixed_bind, bind_true, fixed_map, avg_map, one_mul, add_zero]
    simp only [← bind_true, ← fixed_bind, fixed_run, comp_def]
    rw [← logger_avg g watch f _ [], ← logger_avg g watch f _ [], ← avg_add']
    exact avg_le_avg fun r _ => val_split g watch rare l same near _ _ _
  simpa using this
omit same near
theorem serve_map (u : α → α') (p : Prog Q R α) : ∀ s, (u <$> p).serve h s = (fun r => (u r.1, r.2)) <$> p.serve h s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (congrArg (Prog.bind (h x s)) (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
theorem chance_map (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (u : α' → α) (A : I → Prog Q R α') :
    (Game.on ν f h l).chance (fun i => u <$> A i) = (Game.on ν f h fun a => l (u a)).chance A := by
  rw [chance_on, chance_on, play, play]
  congr 4
  funext y
  rw [serve_map]
  exact Law.bind_assoc ..
end Rarely
end Rime.Mldsa87.MaskedForm.Model
