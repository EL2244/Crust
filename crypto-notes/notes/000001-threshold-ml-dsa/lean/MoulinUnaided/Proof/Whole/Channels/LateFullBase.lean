import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Whole.Pairwise.Prf
open Common
noncomputable section
namespace MoulinUnaided.Whole.BaseView
open Classical Function
open Common (ofCoins Two Tab lazyT Leaves laws lazyT_bind lazyT_map lazyT_ret lazyT_draw lazyT_ask_some lazyT_ask_none)
variable {Z Z' Q β γ σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {ν : (z : Z) → PMF (V z)}

def Can (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (a : β) : Prop := ∃ T T', (a, T') ∈ (lazyT ν p T).support
theorem Can.bind {p : Prog Z V β} {f : β → Prog Z V γ} {a} (h : Can ν (p >>= f) a) : ∃ b, Can ν p b ∧ Can ν (f b) a := by
  obtain ⟨T, T', h⟩ := h
  rw [lazyT_bind] at h
  obtain ⟨y, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  exact ⟨y.1, ⟨T, y.2, h1⟩, y.2, T', h2⟩
theorem Can.map {p : Prog Z V β} {f : β → γ} {a} (h : Can ν (f <$> p) a) : ∃ b, Can ν p b ∧ f b = a := by
  obtain ⟨T, T', h⟩ := h
  rw [lazyT_map] at h
  obtain ⟨y, h1, h2⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨y.1, ⟨T, y.2, h1⟩, congrArg Prod.fst h2⟩
theorem Can.pure {a b : β} (h : Can ν (Pure.pure b : Prog Z V β) a) : a = b := by
  obtain ⟨T, T', h⟩ := h
  exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 h)
theorem Can.leaves {p : Prog Z V β} {P : β → Prop} (hp : Leaves P p) {a} (h : Can ν p a) : P a := by
  induction p with
  | ret b => exact h.pure ▸ hp
  | draw q k ih =>
    obtain ⟨T, T', h⟩ := h
    rw [lazyT_draw] at h
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ih b (hp b) ⟨T, T', h⟩
  | ask z k ih =>
    obtain ⟨b, -, h⟩ := Can.bind (p := call z) (f := k) h
    exact ih b (hp b) h
def left (p : Prog Z V β) : Prog (Z ⊕ Z') (Two V V') β := p.via fun z => call (Sum.inl z)
theorem Can.left {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V β} {a} (h : Can (laws ν ν') (BaseView.left p) a) : Can ν p a := by
  obtain ⟨T, T', h⟩ := h
  refine ⟨fun z => T (.inl z), fun z => T' (.inl z), ?_⟩
  induction p generalizing T with
  | ret b => cases (PMF.mem_support_pure_iff _ _).1 h; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b T h⟩
  | ask z k ih =>
    have e : BaseView.left (V' := V') (.ask z k) = .ask (.inl z) fun v => BaseView.left (k v) := rfl
    rw [e] at h
    cases hz : T (.inl z) with
    | some v => rw [lazyT_ask_some _ hz] at h; rw [lazyT_ask_some k hz]; exact ih v T h
    | none =>
      rw [lazyT_ask_none _ hz] at h
      rw [lazyT_ask_none k hz]
      obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, ?_⟩
      convert ih v _ h using 3
      funext z'
      by_cases e' : z' = z
      · subst e'; simp
      · simp [update_of_ne e', e']
def Weighs (wt : Q → ℕ) : Prog Q R β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Weighs wt (k b) n
  | .ask x k, n => wt x ≤ n ∧ ∀ r, Weighs wt (k r) (n - wt x)
theorem Weighs.bind {wt : Q → ℕ} {p : Prog Q R β} {f : β → Prog Q R γ} {n} (h : Weighs wt p 0)
    (hf : ∀ b, Weighs wt (f b) n) : Weighs wt (p >>= f) n := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have e : wt x = 0 := Nat.le_zero.1 h.1
    exact ⟨e ▸ Nat.zero_le _, fun r => by rw [e, Nat.sub_zero]; exact ih r (by simpa using h.2 r)⟩
theorem can_serve {wt : Q → ℕ} {h : (x : Q) → σ → Prog Z V (R x × σ)} (Rel : ℕ → σ → σ → Prop) (Inv : σ → Prop)
    (refl : ∀ n s, Inv s → Rel n s s)
    (step : ∀ x s r n s', n ≤ 1 → Inv s → wt x ≤ n → Can ν (h x s) r → Rel (n - wt x) r.2 s' → Rel n s s')
    (keep : ∀ x s r, Inv s → wt x ≤ 1 → Can ν (h x s) r → Inv r.2)
    {p : Prog Q R β} {n} (hn : n ≤ 1) (hp : Weighs wt p n) {s a} (hs : Inv s) (ha : Can ν (p.serve h s) a) : Rel n s a.2 := by
  induction p generalizing n s with
  | ret b => exact ha.pure ▸ refl n s hs
  | draw q k ih =>
    obtain ⟨T, T', ha⟩ := ha
    obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b hn (hp b) hs ⟨T, T', ha⟩
  | ask x k ih =>
    obtain ⟨r, h1, h2⟩ := Can.bind (p := h x s) (f := fun r => (k r.1).serve h r.2) ha
    exact step x s r n _ hn hs hp.1 h1 (ih r.1 (by omega) (hp.2 r.1) (keep x s r hs (hp.1.trans hn) h1) h2)

inductive Redraws (κ : β → PMF β) : Prog Z V β → Prop
  | ret (a : β) : κ a = .pure a → Redraws κ (.ret a)
  | last {δ : Type} (q : PMF δ) (g : δ → β) : (q.map g).bind κ = q.map g → Redraws κ (.draw q fun b => .ret (g b))
  | draw {δ : Type} (q : PMF δ) (k : δ → Prog Z V β) : (∀ b, Redraws κ (k b)) → Redraws κ (.draw q k)
  | ask (z : Z) (k : V z → Prog Z V β) : (∀ v, Redraws κ (k v)) → Redraws κ (.ask z k)
variable {κ : β → PMF β} {κ' : γ → PMF γ}
theorem Redraws.after {p : Prog Z V γ} {P : γ → Prop} {f : γ → Prog Z V β} (hp : Leaves P p)
    (hf : ∀ a, P a → Redraws κ (f a)) : Redraws κ (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact .draw q _ fun b => ih b (hp b)
  | ask z k ih => exact .ask z _ fun v => ih v (hp v)
theorem Redraws.map {p : Prog Z V β} (h : Redraws κ p) (f : β → γ) (hf : ∀ a, κ' (f a) = (κ a).map f) :
    Redraws κ' (f <$> p) := by
  induction h with
  | ret a h => exact .ret _ (by rw [hf, h, PMF.pure_map])
  | last q g h =>
    refine .last q (f ∘ g) ?_
    rw [← PMF.map_comp, PMF.bind_map, show κ' ∘ f = fun a => (κ a).map f from funext hf, ← PMF.map_bind, h]
  | draw q k _ ih => exact .draw q _ ih
  | ask z k _ ih => exact .ask z _ ih
theorem Redraws.via {p : Prog Z V β} (h : Redraws κ p) (e : (z : Z) → Prog Z' V' (V z)) : Redraws κ (p.via e) := by
  induction h with
  | ret a h => exact .ret a h
  | last q g h => exact .last q g h
  | draw q k _ ih => exact .draw q _ ih
  | ask z k _ ih => exact .after (Hop.leaves_true (e z)) fun v _ => ih v
theorem Redraws.law {p : Prog Z V β} (h : Redraws κ p) (T : Tab V) :
    lazyT ν p T = (lazyT ν p T).bind fun r => (κ r.1).map (·, r.2) := by
  induction h generalizing T with
  | ret a h => rw [lazyT_ret, PMF.pure_bind, h, PMF.pure_map]
  | last q g h =>
    have e : lazyT ν (.draw q fun b => (.ret (g b) : Prog Z V β)) T = (q.map g).map (·, T) := by rw [PMF.map_comp]; rfl
    rw [e, PMF.bind_map]
    exact (congrArg (PMF.map (·, T)) h.symm).trans (PMF.map_bind _ _ _)
  | draw q k _ ih => rw [lazyT_draw, PMF.bind_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask z k _ ih =>
    cases hz : T z with
    | some v => rw [lazyT_ask_some k hz]; exact ih v T
    | none => rw [lazyT_ask_none k hz, PMF.bind_bind]; exact congrArg _ (funext fun v => ih v _)
end MoulinUnaided.Whole.BaseView
