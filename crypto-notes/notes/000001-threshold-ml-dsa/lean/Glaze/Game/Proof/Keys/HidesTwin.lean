import Glaze.Game.Statement.Streams
import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # Two programs that differ in the names of their calls -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Classical Function
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A new name for each call, and how the answers under the two names are related. -/
structure Rn (R : Q → Type) where (mv : Q → Q) (ans : (x : Q) → R x → R (mv x) → Prop)
/-- A new name under which the answer has the same type. -/
@[reducible] def Rn.of (R : Q → Type) (mv : Q → Q) : Rn R := ⟨mv, fun _ r r' => HEq r r'⟩
/-- The second program is the first with renamed calls, and the results are related. -/
inductive Tw (ρ : Rn R) (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Tw ρ Rel (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Tw ρ Rel (k c) (k' c)) → Tw ρ Rel (.draw p k) (.draw p k')
  | ask (x) {k k'} : (∀ r r', ρ.ans x r r' → Tw ρ Rel (k r) (k' r')) → Tw ρ Rel (.ask x k) (.ask (ρ.mv x) k')
/-- Each call keeps its name. -/
def Still (mv : Q → Q) : Prog Q R α → Prop | .ret _ => True | .draw _ k => ∀ c, Still mv (k c) | .ask x k => mv x = x ∧ ∀ r, Still mv (k r)
namespace Tw
variable {ρ : Rn R} {ρ' : Rn R'} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p : Prog Q R α} {p' : Prog Q R β}
theorem pure {a b} (h : Rel a b) : Tw ρ Rel (pure a) (pure b) := .ret h
theorem bind {f : α → Prog Q R γ} {f' : β → Prog Q R δ} (h : Tw ρ Rel p p') (hf : ∀ a b, Rel a b → Tw ρ Rel' (f a) (f' b)) :
    Tw ρ Rel' (p >>= f) (p' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem mono {Rel₂ : α → β → Prop} (h : Tw ρ Rel p p') (i : ∀ a b, Rel a b → Rel₂ a b) : Tw ρ Rel₂ p p' := by
  induction h with
  | ret h => exact .ret (i _ _ h)
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem map {f : α → γ} {f' : β → δ} (h : Tw ρ Rel p p') (i : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Tw ρ Rel' (f <$> p) (f' <$> p') :=
  h.bind fun _ _ r => .ret (i _ _ r)
/-- Equal results go on in related programs. -/
theorem then_ {p p' : Prog Q R α} {f : α → Prog Q R γ} {f' : α → Prog Q R δ} (h : Tw ρ Eq p p') (hf : ∀ a, Tw ρ Rel' (f a) (f' a)) :
    Tw ρ Rel' (p >>= f) (p' >>= f') := h.bind fun _ _ e => e ▸ hf _
theorem maps {p p' : Prog Q R α} {f : α → γ} {f' : α → δ} (h : Tw ρ Eq p p') (i : ∀ a, Rel' (f a) (f' a)) : Tw ρ Rel' (f <$> p) (f' <$> p') :=
  h.map fun _ _ e => e ▸ i _
theorem call (x : Q) : Tw ρ (ρ.ans x) (call x) (call (ρ.mv x)) := .ask x fun _ _ h => .ret h
/-- A program whose calls keep their names. -/
theorem kept {mv : Q → Q} {p : Prog Q R α} (h : Still mv p := by exact ⟨rfl, fun _ => trivial⟩) : Tw (.of R mv) Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l fun c => ih c (h c)
  | ask x k ih =>
    have (y : Q) (e : mv x = y) (k' : R y → Prog Q R α) (c : ∀ r r', HEq r r' → Tw (.of R mv) Eq (k r) (k' r')) :
        Tw (.of R mv) Eq (.ask x k) (.ask y k') := by subst e; exact .ask x c
    exact this x h.1 k fun r _ e => eq_of_heq e ▸ ih r (h.2 r)
theorem sample (l : PMF α) : Tw ρ Eq (sample l : Prog Q R α) (sample l) := .draw l fun _ => .ret rfl
theorem ite {c : Prop} {_ : Decidable c} {q : Prog Q R α} {q' : Prog Q R β} (h : Tw ρ Rel p p') (h' : Tw ρ Rel q q') :
    Tw ρ Rel (if c then p else q) (if c then p' else q') := by split <;> assumption
theorem each {n : ℕ} {f f' : Fin n → Prog Q R α} (h : ∀ j, Tw ρ Eq (f j) (f' j)) : Tw ρ Eq (each n f) (each n f') := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih => exact (h 0).then_ fun _ => (ih fun j => h j.succ).then_ fun _ => .ret rfl
theorem members {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : α} {f f' : Party Γ.ρ → Prog Q R α} (h : ∀ j, Tw ρ Eq (f j) (f' j)) :
    Tw ρ Eq (forMembers S d f) (forMembers S d f') := each fun j => .ite (h j) (.ret rfl)
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {S : σ → τ → Prop}
    (hh : ∀ x s t, S s t → Tw ρ' (fun r r' => ρ.ans x r.1 r'.1 ∧ S r.2 r'.2) (h x s) (h' (ρ.mv x) t)) (c : Tw ρ Rel p p') {s t} (e : S s t) :
    Tw ρ' (fun r r' => Rel r.1 r'.1 ∧ S r.2 r'.2) (p.serve h s) (p'.serve h' t) := by
  induction c generalizing s t with
  | ret c => exact .ret ⟨c, e⟩
  | draw l _ ih => exact .draw l fun c => ih c e
  | ask x _ ih => exact Tw.bind (hh x s t e) fun _ _ r => ih _ _ r.1 r.2
theorem via {h h' : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Tw ρ' (ρ.ans x) (h x) (h' (ρ.mv x))) (c : Tw ρ Rel p p') :
    Tw ρ' Rel (p.via h) (p'.via h') := by
  induction c with
  | ret c => exact .ret c
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact Tw.bind (hh x) ih
/-- One program under two hosts. -/
theorem via_same {h h' : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Tw ρ' Eq (h x) (h' x)) (p : Prog Q R α) : Tw ρ' Eq (p.via h) (p.via h') := by
  induction p with
  | ret a => exact .ret rfl
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact Tw.then_ (hh x) ih
theorem feed (c : Tw ρ Rel p p') (v : ℕ → γ) (m : ℕ) : Tw ρ Rel (feed v p m) (feed v p' m) := by
  induction c generalizing m with
  | ret c => exact .ret c
  | draw l _ ih =>
    simp only [Game.feed]
    split
    exacts [ih _ _, .draw l fun c => ih c m]
  | ask x _ ih => exact .ask x fun r r' a => ih r r' a m
end Tw

end Glaze.Game.OnKeys
