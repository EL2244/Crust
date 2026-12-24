import Common.Hops.Proof.Eval
import Common.Tools.Mean
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Mldsa87.Masked.Proof.Sessions.Base
import Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec
import Rime.Proof.Functions
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Draw
open Classical Finset Function Shared.Games Common
open Common (lawWith_bind)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β γ : Type} {n : ℕ}

theorem each_succ (P : Fin (n + 1) → PMF α) :
    each (n + 1) P = (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => α) b) := rfl
theorem unif_each (n : ℕ) (β : Type) [Fintype β] [Nonempty β] : unif (Fin n → β) = each n fun _ => unif β := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem eq_unif [Fintype α] [Nonempty α] {p : PMF α} (h : ∀ x y, p x = p y) : p = unif α := by
  ext x
  have := p.tsum_coe
  rw [tsum_fintype, sum_congr rfl fun y _ => h y x, sum_const, card_univ, nsmul_eq_mul] at this
  rw [PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
theorem unif_restrict {ι ι' : Type} [Fintype (ι → β)] [Fintype (ι' → β)] [Nonempty β] {e : ι' → ι} (he : Injective e) :
    (unif (ι → β)).map (· ∘ e) = unif (ι' → β) := by
  refine eq_unif fun b b' => ?_
  let σ (ω : ι → β) (i : ι) : β := if h : ∃ j, e j = i then Equiv.swap (b h.choose) (b' h.choose) (ω i) else ω i
  have hσ : Involutive σ := fun ω => funext fun i => by simp only [σ]; split_ifs <;> simp
  have hs : ∀ ω j, σ ω (e j) = Equiv.swap (b j) (b' j) (ω (e j)) := fun ω j => by
    have h : ∃ k, e k = e j := ⟨j, rfl⟩
    simp only [σ, dif_pos h, he h.choose_spec]
  conv_lhs => rw [← unif_map_invol hσ, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω => ?_
  suffices h : b = ((· ∘ e) ∘ σ) ω ↔ b' = ω ∘ e by simp only [h]
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at this; exact this.symm
  · have := congrFun h j
    simp only [comp_apply, hs] at this ⊢
    rw [← this, Equiv.swap_apply_right]
theorem avg_const (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := mean_const p c
theorem avg_map (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := mean_map p f φ
theorem avg_bind' (p : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (p.bind f) φ = avg p fun a => avg (f a) φ := avg_bind p f φ

abbrev Fix (ρ : Row) (W : World ρ.n) := (z : Dealt.Ora (Sg ρ W)) → z.Ans
abbrev Own (ρ : Row) := Tab fun c : Fin ρ.n × Use => c.2.Ans
variable (g : Fix ρ W)
def hostO : (z : Dealt.Ora (Sg ρ W)) → Own ρ → PMF (z.Ans × Own ρ)
  | .own i u, T => match T (i, u) with
    | some v => .pure (v, T)
    | none => u.law.map fun v => (v, update T (i, u) (some v))
  | z, T => .pure (g z, T)
abbrev LS (ρ : Row) (W : World ρ.n) := Calls ρ W × Own ρ
variable (i : Fin ρ.n) (k : Fin ρ.n → Key)
def hostA (x : Ask (Gs ρ W) (Pt ρ W)) (s : LS ρ W) : PMF (x.Reply Masked.Point.Ans × LS ρ W) :=
  (lawWith (hostO g) (noting i k x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def ev (p : Masked.Z ρ W α) (s : LS ρ W) : PMF (α × LS ρ W) := lawWith (hostA g i k) p s
def pairAt (j : Fin ρ.n) (u : Use) : u.Ans :=
  if j ≠ i ∧ j ∉ W.C then g (.pair (min i j) (max i j) u) else W.prf.use (k j) u
theorem hostA_h (x : Pt ρ W) (s : LS ρ W) :
    hostA g i k (.h x) s = .pure (g (.s x), (x, mark x (g (.s x))) :: s.1, s.2) := by
  simp only [hostA, noting, lawWith_map, call, lawWith, hostO, PMF.pure_bind, PMF.pure_map]
theorem hostA_f (y : Bytes) (s : LS ρ W) : hostA g i k (.f y) s = .pure (g (.f y), s) := by
  simp only [hostA, noting, Dealt.serves, lawWith_map, call, lawWith, hostO, PMF.pure_bind, PMF.pure_map]
theorem hostA_pair (j : Fin ρ.n) (u : Use) (s : LS ρ W) : hostA g i k (.pair j u) s = .pure (pairAt g i k j u, s) := by
  simp only [hostA, noting, Dealt.serves, lawWith_map, pairAt, Honest, true_and]
  split_ifs <;> simp only [call, pure, lawWith, hostO, PMF.pure_bind, PMF.pure_map]
theorem hostA_some {u : Use} {s : LS ρ W} {v : u.Ans} (h : s.2 (i, u) = some v) : hostA g i k (.own u) s = .pure (v, s) := by
  simp only [hostA, noting, Dealt.serves, lawWith_map, call, lawWith, hostO, h, PMF.pure_bind, PMF.pure_map]
theorem hostA_none {u : Use} {s : LS ρ W} (h : s.2 (i, u) = none) :
    hostA g i k (.own u) s = u.law.map fun v => (v, s.1, update s.2 (i, u) (some v)) := by
  simp only [hostA, noting, Dealt.serves, lawWith_map, call, lawWith, hostO, h, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def]
  rfl
def Grow (s s' : LS ρ W) : Prop := s.1 <:+ s'.1 ∧ ∀ z v, s.2 z = some v → s'.2 z = some v
theorem Grow.refl (s : LS ρ W) : Grow s s := ⟨List.suffix_refl _, fun _ _ h => h⟩
theorem Grow.trans {s s' s'' : LS ρ W} (h : Grow s s') (h' : Grow s' s'') : Grow s s'' :=
  ⟨h.1.trans h'.1, fun z v e => h'.2 z v (h.2 z v e)⟩
theorem Grow.mem {s s' : LS ρ W} (h : Grow s s') {e} (m : e ∈ s.1) : e ∈ s'.1 := h.1.subset m
theorem apart_of_suffix {K K' : Calls ρ W} (h : K <:+ K') (a : Calls.Apart K') : Calls.Apart K :=
  ⟨fun x hx y hy => a.1 x (h.subset hx) y (h.subset hy), a.2.sublist (h.sublist.filterMap _)⟩
theorem hostA_grow (x) (s : LS ρ W) : ∀ r ∈ (hostA g i k x s).support, Grow s r.2 := by
  intro r hr
  cases x with
  | h x => rw [hostA_h, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨List.suffix_cons _ _, fun _ _ h => h⟩
  | f y => rw [hostA_f, PMF.mem_support_pure_iff] at hr; subst hr; exact .refl _
  | pair j u => rw [hostA_pair, PMF.mem_support_pure_iff] at hr; subst hr; exact .refl _
  | own u =>
    cases h : s.2 (i, u) with
    | some v => rw [hostA_some g i k h, PMF.mem_support_pure_iff] at hr; subst hr; exact .refl _
    | none =>
      rw [hostA_none g i k h, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr
      refine ⟨List.suffix_refl _, fun z w e => ?_⟩
      have : z ≠ (i, u) := fun c => by subst c; rw [h] at e; cases e
      exact (update_of_ne this _ _).trans e
theorem ev_grow (p : Masked.Z ρ W α) : ∀ s, ∀ r ∈ (ev g i k p s).support, Grow s r.2 := by
  induction p with
  | ret a => intro s r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact .refl _
  | draw p f ih => intro s r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b s r hb
  | ask x f ih =>
    intro s r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (hostA_grow g i k x s b hb).trans (ih b.1 b.2 r hr)
theorem ev_bind (p : Masked.Z ρ W α) (f : α → Masked.Z ρ W β) (s) :
    ev g i k (p >>= f) s = (ev g i k p s).bind fun r => ev g i k (f r.1) r.2 := lawWith_bind p f s
theorem ev_map (f : α → β) (p : Masked.Z ρ W α) (s) : ev g i k (f <$> p) s = (ev g i k p s).map fun r => (f r.1, r.2) :=
  lawWith_map f p s
theorem ev_call (x) (s) : ev g i k (call x) s = hostA g i k x s := PMF.bind_pure _
theorem ev_sample (p : PMF α) (s) : ev g i k (sample p) s = p.map (·, s) := rfl

def Le (p : Masked.Z ρ W α) (s : LS ρ W) (P : PMF β) (Post : α → LS ρ W → β → Prop) : Prop :=
  ∀ (F : α × LS ρ W → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a s', ¬ Calls.Apart s'.1 → F (a, s') = 0) →
    (∀ a s' b, Calls.Apart s'.1 → Grow s s' → Post a s' b → F (a, s') ≤ F' b) → avg (ev g i k p s) F ≤ avg P F'
variable {g i k} {p : Masked.Z ρ W α} {s : LS ρ W} {P : PMF β} {Post : α → LS ρ W → β → Prop}
theorem le_couple (μ : PMF γ) (φ : γ → α × LS ρ W) (ψ : γ → β) (l : ev g i k p s = μ.map φ) (r : P = μ.map ψ)
    (h : ∀ c, Calls.Apart (φ c).2.1 → Post (φ c).1 (φ c).2 (ψ c)) : Le g i k p s P Post := by
  intro F F' dead rel
  rw [l, r, avg_map, avg_map]
  refine avg_le_avg _ fun c hc => ?_
  by_cases a : Calls.Apart (φ c).2.1
  · exact rel _ _ _ a (ev_grow g i k p s _ (by rw [l]; exact (PMF.mem_support_map_iff ..).2 ⟨c, hc, rfl⟩)) (h c a)
  · exact (dead _ _ a).trans_le bot_le
theorem le_sure (h : ∀ r ∈ (ev g i k p s).support, Calls.Apart r.2.1 → ∀ b ∈ P.support, Post r.1 r.2 b) :
    Le g i k p s P Post := by
  intro F F' dead rel
  refine (avg_le_avg _ (g := fun _ => avg P F') fun r hr => ?_).trans (avg_const _ _).le
  by_cases a : Calls.Apart r.2.1
  · exact (avg_const P _).symm.le.trans (avg_le_avg _ fun b hb => rel _ _ _ a (ev_grow g i k p s r hr) (h r hr a b hb))
  · exact (dead _ _ a).trans_le bot_le
theorem le_pure {a : α} {b : β} (h : Post a s b) : Le g i k (pure a) s (.pure b) Post := le_sure fun r hr _ b' hb => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
theorem avg_dead {F : α × LS ρ W → ℝ≥0∞} (dead : ∀ a s', ¬ Calls.Apart s'.1 → F (a, s') = 0) (h : ¬ Calls.Apart s.1) :
    avg (ev g i k p s) F = 0 :=
  avg_zero _ fun r hr => dead r.1 r.2 fun a => h (apart_of_suffix (ev_grow g i k p s r hr).1 a)
theorem le_bind {δ : Type} {f : α → Masked.Z ρ W γ} {Q : β → PMF δ} {Post' : γ → LS ρ W → δ → Prop} (h : Le g i k p s P Post)
    (h' : ∀ a s' b, Calls.Apart s'.1 → Grow s s' → Post a s' b → Le g i k (f a) s' (Q b) Post') :
    Le g i k (p >>= f) s (P.bind Q) Post' := by
  intro F F' dead rel
  rw [ev_bind, avg_bind', avg_bind']
  exact h _ _ (fun a s' d => avg_dead dead d) fun a s' b x y z =>
    h' a s' b x y z F F' dead fun c s'' d x' y' z' => rel c s'' d x' (y.trans y') z'
theorem le_det {f : α → Masked.Z ρ W γ} {Post : γ → LS ρ W → β → Prop} {a : α} {s' : LS ρ W} (e : ev g i k p s = .pure (a, s'))
    (h : Calls.Apart s'.1 → Le g i k (f a) s' P Post) : Le g i k (p >>= f) s P Post := by
  rw [← PMF.pure_bind () fun _ => P]
  refine le_bind (Post := fun a' s'' _ => a' = a ∧ s'' = s') (le_sure fun r hr _ _ _ => ?_) ?_
  · rw [e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl⟩
  · rintro _ _ _ x _ ⟨rfl, rfl⟩; exact h x
theorem le_each (I : ℕ → LS ρ W → Prop) : ∀ (n m : ℕ) (p : Fin n → Masked.Z ρ W α) (P : Fin n → PMF β)
    (Q : Fin n → α → LS ρ W → β → Prop), (∀ j a s s' b, Grow s s' → Q j a s b → Q j a s' b) →
    (∀ (j : Fin n) s, Calls.Apart s.1 → I (m + j) s → Le g i k (p j) s (P j) fun a s' b => I (m + j + 1) s' ∧ Q j a s' b) →
    ∀ s, Calls.Apart s.1 → I m s → Le g i k (each n p) s (each n P) fun a s' b => I (m + n) s' ∧ ∀ j, Q j (a j) s' (b j)
  | 0, m, p, P, Q, _, _, s, _, h => le_pure ⟨h, fun j => j.elim0⟩
  | n + 1, m, p, P, Q, keep, step, s, a, h => by
    rw [each_succ]
    refine le_bind (step 0 s a h) fun x s' y a' _ z => ?_
    have ih := le_each I n (m + 1) (fun j => p j.succ) (fun j => P j.succ) (fun j => Q j.succ) (fun j => keep j.succ)
      (fun j s a h => by
        have := step j.succ s a (by rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm])
        rwa [Fin.val_succ, ← Nat.add_assoc, Nat.add_right_comm m j 1] at this) s' a' z.1
    rw [PMF.map]
    refine le_bind ih fun v s'' w _ gr r => le_pure ⟨by rw [← Nat.add_assoc, Nat.add_right_comm]; exact r.1, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact keep 0 _ _ _ _ gr z.2
    | succ j => exact r.2 j
end Rime.Mldsa87.MaskedForm.Share.Draw
