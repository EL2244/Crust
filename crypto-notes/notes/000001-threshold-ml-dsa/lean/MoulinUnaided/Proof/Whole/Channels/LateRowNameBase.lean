import MoulinUnaided.Proof.Whole.Channels.KeyCount
import MoulinUnaided.Proof.Whole.Channels.LateRowSpec
import MoulinUnaided.Whole.Pairwise.Layer
open Common Common.Coin
noncomputable section
namespace Moulin.Proof.Late
open Classical Finset Shared.Games Common
open Common.Hop (leaves_bind leaves_true)
variable {κ X Z β γ σ Q : Type} {V : κ × X → Type} {W : Z → Type} {R : Q → Type} {n : ℕ} {S : Finset κ}
def Tracks : Common.Prog ((κ × X) ⊕ Z) (Two V W) β → Finset κ → (β → Finset κ → Prop) → Prop
  | .ret b, S, P => P b S
  | .draw p k, S, P => ∀ b ∈ p.support, Tracks (k b) S P
  | .ask (.inl y) k, S, P => ∀ r, Tracks (k r) (insert y.1 S) P
  | .ask (.inr _) k, S, P => ∀ r, Tracks (k r) S P
theorem Tracks.bind {p : Common.Prog ((κ × X) ⊕ Z) (Two V W) β} {f : β → Common.Prog _ _ γ} {P P'} (h : Tracks p S P)
    (h' : ∀ b S, P b S → Tracks (f b) S P') : Tracks (p >>= f) S P' := by
  induction p generalizing S with
  | ret b => exact h' b S h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => cases y <;> exact fun r => ih r (h r)
theorem Tracks.imp {p : Common.Prog ((κ × X) ⊕ Z) (Two V W) β} {P P'} (h : Tracks p S P) (h' : ∀ b S, P b S → P' b S) : Tracks p S P' :=
  bind_pure p ▸ h.bind h'
theorem Tracks.serve {h : (x : Q) → σ → Common.Prog ((κ × X) ⊕ Z) (Two V W) (R x × σ)} {I : σ → Finset κ → Prop}
    (hh : ∀ x s S, I s S → Tracks (h x s) S fun r => I r.2) (p : Common.Prog Q R β) {s} (hs : I s S) : Tracks (p.serve h s) S fun r => I r.2 := by
  induction p generalizing s S with
  | ret b => exact hs
  | draw q k ih => exact fun b _ => ih b hs
  | ask x k ih => exact (hh x s S hs).bind fun r _ u => ih r.1 u
theorem Tracks.names {p : Common.Prog ((κ × X) ⊕ Z) (Two V W) β} (ν) (h : Tracks p S fun _ S => #S ≤ n) : Names n (aside ν p) S := by
  unfold aside
  generalize (fun _ => none : Tab W) = T
  induction p generalizing S T with
  | ret b => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask y k ih =>
    rcases y with y | z
    · exact fun r => ih r (h r) T
    · simp only [Common.Prog.serve, keeps]
      cases T z
      exacts [fun v _ => ih v (h v) _, ih _ (h _) T]
end Moulin.Proof.Late

namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
open Common (ofCoins Leaves)
open Common (Game Nothing)
open Moulin.Proof.Late (Tracks)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β γ I Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {B : Net G T I R₀}
  {f : Prf G T} {Λ : Game I R₀ α} {S : Sight B Λ.σ}

def Ends (P : β → Prop) : Coin.Prog Q R β → Prop
  | .ret b => P b | .coin _ k => ∀ i, Ends P (k i) | .ask _ k => ∀ r, Ends P (k r)
theorem Ends.bind {P : γ → Prop} (p : Coin.Prog Q R β) {k : β → Coin.Prog Q R γ} (h : ∀ b, Ends P (k b)) : Ends P (p >>= k) := by
  induction p with
  | ret b => exact h b
  | coin n f ih => exact ih
  | ask x f ih => exact ih
theorem Ends.ite {P : β → Prop} {c : Prop} {_ : Decidable c} {p p' : Coin.Prog Q R β} (h : Ends P p) (h' : Ends P p') :
    Ends P (if c then p else p') := by split_ifs <;> assumption
theorem Wt.sum {w : Q → ℕ} {j : ℕ} {p : Fin j → Coin.Prog Q R β} {n : Fin j → ℕ} (h : ∀ i, Wt w (p i) (n i)) : Wt w (Common.each j p) (∑ i, n i) := by
  induction j with
  | zero => trivial
  | succ j ih => exact (h 0).then (fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => trivial) (by rw [Fin.sum_univ_succ]; omega)

structure Begins (B : Net G T I R₀) (S : Sight B Λ.σ) (began : Λ.σ → ℕ → Prop) : Prop where
  host : ∀ x z, Leaves (fun r => ∀ c, began z c → began r.2 c) (Λ.host x z)
  refit : ∀ x t n π r z c, began z c → began (S.refit x t n π (r, z)).2 c
  once : ∀ x m z, Leaves (fun r => ∀ a ∈ r.1, a.step matches .first .. → Leaves (fun y => (∃ n d x, y.1.1.2 = .echo n d x) →
    ¬ began r.2 a.run ∧ began y.2 a.run) ((ofCoins (B.go x 0 m)).serve Λ.host r.2)) ((ofCoins (B.aim x m)).serve Λ.host z)
variable {began : Λ.σ → ℕ → Prop} (hB : Begins B S began)
theorem leaves_imp {Q : Type} {R : Q → Type} {p : Common.Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (h' : ∀ b, P b → P' b) :
    Leaves P' p := by
  induction p with
  | ret b => exact h' b h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun b => ih b (h b)
include hB
omit hB in
theorem leaves_both {Q : Type} {R : Q → Type} {p : Common.Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun b => P b ∧ P' b) p := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | draw q g ih => exact fun b => ih b (h b) (h' b)
  | ask x g ih => exact fun b => ih b (h b) (h' b)
end MoulinUnaided.Whole.Pairwise
