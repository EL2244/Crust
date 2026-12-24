import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Quantum.Proof.Attackers.LazyAbove
import Gyre.Async.Quantum.Proof.Attackers.TwoTools
import Gyre.Async.Quantum.Statement.BuiltApart
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.Prog
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum
open Classical Function Common
variable {I Q A G Z α β σ : Type} {C : Type*} {R : Q → Type} {RA : A → Type} {RG : G → Type} {V : Z → Type}
def Tally (m : Q → Bool) (p : Prog Q R α) (n : ℕ) (P : α → Prop) : Prop := Law.Spends m p n fun a _ => P a
theorem Tally.spends {m : Q → Bool} {p : Prog Q R α} {n P} (u : Tally m p n P) {X k : ℕ} (h : n + X ≤ k) :
    Law.Spends m p k fun a k' => P a ∧ X ≤ k' := by
  induction p generalizing n k with
  | ret a => exact ⟨u, by omega⟩
  | draw q f ih => exact fun b hb => ih b (u b hb) h
  | ask x f ih => have := u.1; exact ⟨by omega, fun r => ih r (u.2 r) (by omega)⟩
theorem Tally.mono {m : Q → Bool} {p : Prog Q R α} {n n' P P'} (u : Tally m p n P) (h : n ≤ n') (i : ∀ a, P a → P' a) :
    Tally m p n' P' := spends_imp (u.spends (X := 0) h) fun a _ v => i a v.1
theorem Tally.bind {m : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n k P P'} (u : Tally m p n P)
    (v : ∀ a, P a → Tally m (f a) k P') : Tally m (p >>= f) (n + k) P' :=
  spends_bind.2 (spends_imp (u.spends le_rfl) fun a _ h => (v a h.1).mono h.2 fun _ x => x)
def Runs' (b n : ℕ) (P : α → Prop) (p : Prog (A ⊕ Z) (Two RA V) α) : Prop :=
  Tally Sum.isRight p b P ∧ Tally Sum.isLeft p n P
def Fixes (f : ((z : Z) → V z) → Prog A RA α) (p : Prog (A ⊕ Z) (Two RA V) α) : Prop := ∀ g, fixSide g p = f g
def Lz (b n : ℕ) (P : α → Prop) (f : ((z : Z) → V z) → Prog A RA α) : Prop := ∃ p, Fixes f p ∧ Runs' b n P p
theorem Runs'.mono {b b' n n'} {P P' : α → Prop} {p : Prog (A ⊕ Z) (Two RA V) α} (u : Runs' b n P p) (hb : b ≤ b') (hn : n ≤ n')
    (i : ∀ a, P a → P' a) : Runs' b' n' P' p := ⟨u.1.mono hb i, u.2.mono hn i⟩
theorem Lz.mono {b b' n n'} {P P' : α → Prop} {f : ((z : Z) → V z) → Prog A RA α} (u : Lz b n P f) (hb : b ≤ b') (hn : n ≤ n')
    (i : ∀ a, P a → P' a) : Lz b' n' P' f := u.imp fun _ v => ⟨v.1, v.2.mono hb hn i⟩
variable [Fintype Z] (g₀ : (z : Z) → V z)
include g₀
theorem Lz.of_rd {b n P} {f : ((z : Z) → V z) → Prog A RA α} (h : Rd b f) (hb : ∀ g, Bills (f g) n P) : Lz b n P f := by
  obtain ⟨p, hl, hs⟩ := h.leafed g₀
  exact ⟨p, hl.1, hs b _ le_rfl fun g m _ => spends_imp (spends_up_side (hb g) m) fun _ _ v => v.1,
    hl.2 n _ fun g => spends_imp ((hb g).up.spends _ (X := 0) le_rfl) fun _ _ v => v.1⟩
theorem Lz.uniform {b n} {Inv : ℕ → Prop} {P : ℕ → α → Prop} {f : ((z : Z) → V z) → Prog A RA α}
    (h : ∀ j, Inv j → Lz b n (P j) f) (hP : ∀ j a, P j a → P (j + 1) a) : ∃ p, Fixes f p ∧ ∀ j, Inv j → Runs' b n (P j) p := by
  by_cases e : ∃ j, Inv j
  · obtain ⟨p, hf, hr⟩ := h _ (Nat.find_spec e)
    refine ⟨p, hf, fun j hj => hr.mono le_rfl le_rfl fun a v => ?_⟩
    exact Nat.le_induction v (fun k _ => hP k a) j (Nat.find_min' e hj)
  · obtain ⟨p, hp, -⟩ := exists_leafed g₀ 0 f
    exact ⟨p, hp.1, fun j hj => absurd ⟨j, hj⟩ e⟩
theorem Lz.bind {b b' n n' P P'} {f : ((z : Z) → V z) → Prog A RA α} {k : ((z : Z) → V z) → α → Prog A RA β}
    (u : Lz b n P f) (v : ∀ a, P a → Lz b' n' P' fun g => k g a) : Lz (b + b') (n + n') P' fun g => f g >>= k g := by
  obtain ⟨p, hf, hr⟩ := u
  choose q hq hq' using fun a => Lz.uniform g₀ (Inv := fun _ => P a) (P := fun _ => P') (fun _ => v a) fun _ _ x => x
  refine ⟨p >>= q, fun g => (fixSide_bind g _ _).trans ?_,
    hr.1.bind fun a h => (hq' a 0 h).1, hr.2.bind fun a h => (hq' a 0 h).2⟩
  rw [hf g]
  exact bind_congr fun a => hq a g
theorem Lz.serve {b b' n c P} {Inv : σ → ℕ → Prop} {f : ((z : Z) → V z) → Prog A RA α}
    {h : ((z : Z) → V z) → (x : A) → σ → Prog G RG (RA x × σ)} (u : Lz b n P f)
    (v : ∀ x s j, Inv s j → Lz b' c (fun r => Inv r.2 (j + 1)) fun g => h g x s) (up : ∀ s j, Inv s j → Inv s (j + 1))
    {s j} (hs : Inv s j) : Lz (b + n * b') (n * c) (fun r => P r.1 ∧ Inv r.2 (j + n)) fun g => (f g).serve (h g) s := by
  obtain ⟨p, hf, hr⟩ := u
  choose q hq hq' using fun x s => Lz.uniform g₀ (Inv := Inv s) (P := fun j (r : RA x × σ) => Inv r.2 (j + 1)) (v x s) fun _ _ => up _ _
  let host : (x : A ⊕ Z) → σ → Prog (G ⊕ Z) (Two RG V) (Two RA V x × σ)
    | .inl x, s => q x s
    | .inr z, s => .ask (.inr z) fun r => .ret (r, s)
  have ups (s j n) (h : Inv s j) : Inv s (j + n) := Nat.le_induction h (fun k _ => up s k) _ (Nat.le_add_right j n)
  refine ⟨p.serve host s, fun g => ?_, ?_⟩
  · show _ = (f g).serve (h g) s
    rw [← hf g]
    clear hf hr hs
    induction p generalizing s with
    | ret a => rfl
    | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b)
    | ask x k ih =>
      rcases x with x | z
      · refine (fixSide_bind g _ _).trans ?_
        rw [show fixSide g (host (.inl x) s) = h g x s from hq x s g]
        exact bind_congr fun r : RA x × σ => ih r.1
      · exact ih _
  · clear hf
    show Runs' (b + n * b') (n * c) (fun r => P r.1 ∧ Inv r.2 (j + n)) (p.serve host s)
    induction p generalizing s j b n with
    | ret a => exact ⟨And.intro hr.1 (ups s j n hs), And.intro hr.1 (ups s j n hs)⟩
    | draw μ k ih =>
      exact ⟨fun y hy => (ih y hs ⟨hr.1 y hy, hr.2 y hy⟩).1, fun y hy => (ih y hs ⟨hr.1 y hy, hr.2 y hy⟩).2⟩
    | ask x k ih =>
      rcases x with x | z
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hr.2.1; simp at this; omega⟩
        have e (r : RA x × σ) (hr' : Inv r.2 (j + 1)) := ih r.1 (b := b) (n := n) hr' ⟨hr.1.2 r.1, hr.2.2 r.1⟩
        have i (r : α × σ) (t : P r.1 ∧ Inv r.2 (j + 1 + n)) : P r.1 ∧ Inv r.2 (j + (n + 1)) :=
          ⟨t.1, (by omega : j + 1 + n = j + (n + 1)) ▸ t.2⟩
        exact ⟨((hq' x s j hs).1.bind fun r t => (e r t).1).mono (by nlinarith) i,
          ((hq' x s j hs).2.bind fun r t => (e r t).2).mono (by nlinarith) i⟩
      · obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by have := hr.1.1; simp at this; omega⟩
        have e (r : V z) := ih r (b := b) (n := n) hs ⟨hr.1.2 r, hr.2.2 r⟩
        exact ⟨And.intro (by simp; omega) fun r => (e r).1.mono (by simp) fun _ t => t,
          And.intro (by simp) fun r => (e r).2⟩
omit g₀ [Fintype Z] in
theorem same_swap {γ δ : Type} (p : PMF γ) (q : PMF δ) (k : γ → δ → Prog Q R α) :
    Same (.draw p fun a => .draw q (k a)) (.draw q fun b => .draw p fun a => k a b) := fun _ _ _ => PMF.bind_comm ..
omit g₀ [Fintype Z] in
theorem Above.mono {K : Keeps R RA} {o mark k n₁ n₂ m₁ m₂} {P : C → Prop} {view : C → I → Prog Q R α} {S : C → Prog A RA β}
    (u : Above K o mark k n₁ n₂ P view S) (l₁ : n₁ ≤ m₁) (l₂ : n₂ ≤ m₂) : Above K o mark k m₁ m₂ P view S :=
  let ⟨w, ok, h⟩ := u; ⟨w, ok, fun c => ⟨(h c).1, fun hP => ⟨spends_grow ((h c).2 hP).1 l₁ fun _ _ _ j u => u.more j,
    spends_grow ((h c).2 hP).2 l₂ fun _ _ _ j u => u.more j⟩⟩⟩
omit g₀ [Fintype Z] in
theorem Above.apart {K : Keeps R RA} {o k n₁ n₂} {P : C → Prop} {view : C → I → Prog Q R α} {S : C → Prog A RA β}
    (u : Above K o (fun _ => true) k n₁ n₂ P view S) : BuiltApart K o (fun _ => true) k n₁ n₂ P view S := by
  have e : (Sum.elim (fun _ => true) fun _ => false : A ⊕ K.Z → Bool) = Sum.isLeft := by funext x; cases x <;> rfl
  obtain ⟨w, ok, h⟩ := u
  exact ⟨w, ok, fun c => ⟨(h c).1, fun hP => ⟨by unfold Wrap.Calls; rw [e]; exact ((h c).2 hP).1, ((h c).2 hP).2⟩⟩⟩
omit g₀ [Fintype Z] in
theorem above_lz {K : Keeps R RA} [Fintype K.Z] (g₀ : (z : K.Z) → K.V z) {o good : Q → Bool} {mark : A → Bool}
    {k n b n' b' a : ℕ} {D} {first : Prog A RA (I × σ)} {H : ((z : K.Z) → K.V z) → (x : Q) → σ → Prog A RA (R x × σ)}
    {last : ((z : K.Z) → K.V z) → α → σ → Prog A RA β} {data : σ → K.T} {Inv : σ → ℕ → Prop} {P : C → Prop}
    {view : C → I → Prog Q R α} {S : C → Prog A RA β} (hD : Whole K.ν D)
    (hH : ∀ g x s, o x → H g x s = (·, s) <$> fixSide g (K.ans (data s) x))
    (hk : ∀ t x, o x → Law.Plain (Sum.elim mark fun _ => true) (K.ans t x) k) (h0 : Bills first 0 fun y => Inv y.2 0)
    (hr : ∀ x s j, ¬ o x → good x → Inv s j → Lz b n (fun r => Inv r.2 (j + 1)) fun g => H g x s)
    (up : ∀ s j, Inv s j → Inv s (j + 1)) (hf : ∀ s j, Inv s j → j ≤ a → K.fits (data s))
    (hl : ∀ y s, Inv s a → Lz b' n' (fun _ => True) fun g => last g y s)
    (hP : ∀ c i, P c → Law.Calls (!o ·) (view c i) a ∧ Law.Calls (fun x => !o x && !good x) (view c i) 0)
    (hS : ∀ c, Same (S c) (first >>= fun y => .draw D fun g => (view c y.1).serve (H g) y.2 >>= fun r => last g r.1 r.2)) :
    Above K o mark k (n * a + n') (b * a + b') P view S := by
  choose q hq hq' using fun x s => Lz.uniform g₀ (Inv := fun j => ¬ o x ∧ good x ∧ Inv s j)
    (P := fun j (r : R x × σ) => Inv r.2 (j + 1))
    (fun j h => hr x s j h.1 h.2.1 h.2.2) fun _ _ => up _ _
  choose e he he' using fun y s => Lz.uniform g₀ (Inv := fun _ => Inv s a) (P := fun _ _ => True) (fun _ => hl y s) fun _ _ x => x
  let w : Wrap K I α β := ⟨σ, Quantum.up first, fun x s => if o x then (·, s) <$> K.ans (data s) x else q x s, e, data⟩
  have ups (s j) (h : Inv s j) (l : j ≤ a) : Inv s a := Nat.le_induction h (fun k _ => up s k) _ l
  have own (μ : A ⊕ K.Z → Bool) (c c' : ℕ) (h1 : ∀ x s j, ¬ o x → good x → Inv s j → Tally μ (q x s) c fun r => Inv r.2 (j + 1))
      (h2 : ∀ y s, Inv s a → Tally μ (e y s) c' fun _ => True) (p : Prog Q R α) : ∀ s j m N, Inv s j → Law.Calls (!o ·) p m →
      Law.Calls (fun x => !o x && !good x) p 0 → j + m ≤ a → c * m + c' ≤ N → w.Own o μ p s N := by
    induction p with
    | ret y => exact fun s j m N hs _ _ hm hN =>
        ⟨hf s j hs (by omega), calls_of_spends ((h2 y s (ups s j hs (by omega))).spends (X := 0) (by omega))⟩
    | draw μ' f ih => exact fun s j m N hs hp hg hm hN y hy => ih y s j m N hs (hp y hy) (hg y hy) hm hN
    | ask x f ih =>
      intro s j m N hs hp hg hm hN
      have g0 (r) : Law.Calls (fun x => !o x && !good x) (f r) 0 := by simpa using hg.2 r
      by_cases hx : o x
      · exact (if_pos hx).mpr ⟨hf s j hs (by omega), fun r => ih r s j m N hs (by simpa [hx] using hp.2 r) (g0 r) hm hN⟩
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp [hx] at this; omega⟩
        have gx : good x := by have := hg.1; simpa [hx] using this
        refine (if_neg hx).mpr ?_
        simp only [w, if_neg hx]
        refine spends_imp ((h1 x s j hx gx hs).spends (X := c * m + c') (by rw [Nat.mul_succ] at hN; omega)) fun r N' v => ?_
        exact ih r.1 r.2 (j + 1) m N' v.1 (by simpa [hx] using hp.2 r.1) (g0 r.1) (by omega) v.2
  refine ⟨w, fun s x hx => ⟨if_pos hx, hk _ x hx⟩, fun c => ⟨(hS c).trans ?_, fun h => ⟨?_, ?_⟩⟩⟩
  · unfold Wrap.run
    rw [show (w.first >>= _) = (Quantum.up first).bind _ from rfl, aside_up_bind]
    refine (Same.refl _).bind fun y => .trans (.of_eq (congrArg _ (funext fun g => ?_))) (hD _ _ _ _)
    have t : (fun x s => fixSide g (w.host x s)) = H g := by
      funext x s
      by_cases hx : o x
      · simp only [w, if_pos hx, fixSide_map, hH g x s hx]
      · simp only [w, if_neg hx]; exact hq x s g
    refine .symm ((fixSide_bind g _ _).trans ?_)
    rw [fixSide_serve, t]
    exact bind_congr fun r : α × σ => he r.1 r.2 g
  · refine spends_imp (h0.up.spends _ (X := n * a + n') (by omega)) fun y N v => ?_
    exact own _ n n' (fun x s j a b c => (hq' x s j ⟨a, b, c⟩).2) (fun y s t => (he' y s 0 t).2) _ _ 0 a N v.1
      (hP c y.1 h).1 (hP c y.1 h).2 (by omega) v.2
  · refine spends_imp (h0.up.spends _ (X := b * a + b') (by omega)) fun y N v => ?_
    exact own _ b b' (fun x s j a b c => (hq' x s j ⟨a, b, c⟩).1) (fun y s t => (he' y s 0 t).1) _ _ 0 a N v.1
      (hP c y.1 h).1 (hP c y.1 h).2 (by omega) v.2
end Quantum
