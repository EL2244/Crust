import Meta.Num
import Sylvanite.Spec.Tokens.Mac
import Sylvanite.Proof.Math.Tokens.System
import Sylvanite.Proof.Math.Oracle.Basic
/-!
Invariants that hold whatever the answers and coins (`Comp.Always`), and their transfer to served and wrapped games.
Also the client objects of a model run, and injectivity of key texts.
-/
open ENNReal
namespace Sylvanite

/-- The result satisfies `P` whatever the answers and coins. -/
def Comp.Always {Q : Type} {R : Q → Type} {α : Type} (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query _ k => ∀ r, (k r).Always P
  | .sample _ k => ∀ b, (k b).Always P

namespace Comp.Always
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

theorem bind {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β} (h : c.Always P)
    (hf : ∀ a, P a → (f a).Always P') : (c >>= f).Always P' := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun r => ih r (h r)

theorem triv (c : Comp Q R α) : c.Always fun _ => True := by
  induction c with
  | pure a => trivial
  | query q k ih => exact ih
  | sample p k ih => exact ih

theorem map {P : β → Prop} (c : Comp Q R α) {f : α → β} (h : ∀ a, P (f a)) : (f <$> c).Always P :=
  (triv c).bind fun a _ => h a

theorem subst {P : α → Prop} {c : Comp Q R α} (h : c.Always P) (g : ∀ q, Comp Q' R' (R q)) :
    (c.subst g).Always P := by
  induction c with
  | pure a => exact h
  | query q k ih => exact (triv _).bind fun r _ => ih r (h r)
  | sample p k ih => exact fun r => ih r (h r)

theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (I : σ → Prop) (hI : ∀ q s, I s → (h q s).Always fun o => I o.2)
    (c : Comp Q R α) (s : σ) (hs : I s) : (c.sim h s).Always fun o => I o.2 := by
  induction c generalizing s with
  | pure a => exact hs
  | query q k ih => exact (hI q s hs).bind fun o ho => ih _ _ ho
  | sample p k ih => exact fun r => ih r s hs

theorem run {P : α → Prop} {c : Comp Q R α} (hc : c.Always P) (h : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho
    exact ih _ (hc _) _ o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho
    exact ih _ (hc _) _ o ho
end Comp.Always

namespace Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' σ τ α : Type} {RG : G → Type} {RG' : G' → Type}

/-- An invariant of the two states of a wrapped game. -/
theorem always_serve_wrap {h : ∀ q, τ → Comp Q R (RG' q × τ)} {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    (I : σ → τ → Prop) (hI : ∀ q s t, I s t → (serve h (k q s) t).Always fun o => I o.1.2 o.2)
    (A : M.Adv G RG α) (s t) (hs : I s t) : (serve h (wrap k A s) t).Always fun o => I o.1.2 o.2 := by
  induction A generalizing s t with
  | pure a => exact hs
  | sample p f ih => exact fun b => ih b s t hs
  | query q f ih =>
    simp only [serve, wrap, Comp.sim_query, Comp.sim_bind] at ih ⊢
    rcases q with q | q
    · refine Comp.Always.bind (P := fun o => I o.1.2 o.2) ?_ fun o ho => ih _ _ _ ho
      simp only [alone, Comp.subst_ask, Comp.sim_map, Comp.sim_ask]
      exact ((Comp.Always.map (P := fun o => o.2 = t) _ fun _ => rfl).bind fun o ho => by
        show I s o.2; rw [ho]; exact hs)
    · exact (hI q s t hs).bind fun o ho => ih _ _ _ ho

theorem always_serve_call {h : ∀ q, τ → Comp Q R (RG' q × τ)} (q : G') (f : RG' q → α) (t) {P : α × τ → Prop}
    (hq : (h q t).Always fun o => P (f o.1, o.2)) : (serve (M := M) h (f <$> call q) t).Always P := by
  simp only [serve, call, Comp.sim_map, Comp.sim_ask]
  exact (hq.subst _).bind fun o ho => ho
end Final.Model

namespace Tok
open Final.Model Client
variable {Q : Type} {R : Q → Type} {M : Final.Model Q R} {α : Type} {L : Lib} {N A W : Type}

def askedOf : Action N A W → Asked
  | .seal t => .seal t
  | .check t u => .check t u
  | .validate k _ => .validate k
  | .load k _ => .load k
  | .blind xs _ => .blind (xs.map Inp.keyId)
  | _ => .other

def saidOf : Move N A W → Said
  | .got (.bytes _) => .bytes
  | .got (.flag b) => .flag b
  | _ => .other

/-- The client object that a list of moves, newest first, leads to. -/
def modelObj (c : Config L) : List (Move N A W) → Obj L N A W
  | [] => {}
  | x :: l => (modelObj c l).move c x

def modelObjects (c : ℕ → Config L) (N A W : Type) : Objects where
  Mv := Move N A W
  Act := Action N A W
  act i l := (modelObj (c i) l).act
  asked := askedOf
  said := saidOf
  bytes b := .got (.bytes b)
  flag b := .got (.flag b)

namespace Objects
variable {O : Objects} {c : ℕ → Config L}

theorem moves_self (i x) (l : O.Log) : O.moves ((i, x) :: l) i = x :: O.moves l i := by simp [moves]
theorem moves_ne {i j} (h : j ≠ i) (x) (l : O.Log) : O.moves ((j, x) :: l) i = O.moves l i := by simp [moves, h]

end Objects

theorem length_be' (n x : ℕ) : (be n x).length = n := by simp [be]

theorem keyText_inj (hp : ∀ k, (L.params k).length = num(digestBytes)) {e e' : Entry} (h : keyText L e = keyText L e') :
    e.key = e'.key := by
  simp only [keyText, List.cons_append, List.cons.injEq, true_and] at h
  exact (List.append_inj h (by simp [hp, length_be'])).2

end Tok
end Sylvanite
