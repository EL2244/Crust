import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinUnaided.Proof.Whole.Channels.LateMark
open Moulin.Engine
noncomputable section
namespace Moulin.Proof.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World answer real)
open _root_.Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : MoulinUnaided.Box.Setup} {α β γ ι σ Z Z' Q Q' Q'' : Type} {V : Z → Type} {R : Q → Type}

section
variable {S : Set ι}
theorem calls_plain (p : Prog Z V β) : Law.Calls (outside S) (plain p : Keyed ι Unit V β) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem calls_zero {o : Q → Bool} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Law.Calls o p 0) (hf : ∀ b, Law.Calls o (f b) 0) :
    Law.Calls o (p >>= f) 0 := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => (Nat.zero_sub _).symm ▸ ih r (Nat.zero_sub _ ▸ h.2 r)⟩
theorem calls_under {c : Option ι} (h : ∀ x ∈ c, x ∈ S) (p : PMF β) : Law.Calls (outside S) (under (V := V) c p) 0 := by
  cases c with
  | none => exact fun _ _ => trivial
  | some c => exact ⟨by simp [outside, h c rfl], fun _ => trivial⟩
theorem calls_apart (p : PMF β) : ∀ n (c : Fin n → Option ι), (∀ i, ∀ x ∈ c i, x ∈ S) →
    Law.Calls (outside S) (apart (V := V) n c p) 0
  | 0, _, _ => fun _ _ => trivial
  | n + 1, _, h => calls_zero (calls_under (h 0) p) fun _ => calls_zero (calls_apart p n _ fun i => h i.succ) fun _ => trivial
theorem calls_coined {c : Option ι} (h : ∀ x ∈ c, x ∈ S) {g : (x : Q) → σ → Keyed ι Unit V (R x × σ)}
    (hg : ∀ x s, Law.Calls (outside S) (g x s) 0) (p : Coin.Prog Q R β) (s : σ) : Law.Calls (outside S) (coined c g p s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | coin n k ih => exact calls_zero (calls_under h _) fun i => ih i s
  | ask x k ih => exact calls_zero (hg x s) fun r => ih r.1 r.2
end
section
open Moulin.Engine (advance drawn secrets)
variable {E : Engine.Setup}
inductive Starts : PartyProg E β → Prop | coin (n k) : Starts (.coin n k) | draw (l k) : Starts (.ask (.draw l) k)
def Quick (p : PartyProg E β) : Prop := (∃ a, p = .ret a) ∨ Starts p
theorem Starts.bind {p : PartyProg E β} (h : Starts p) (f : β → PartyProg E γ) : Starts (p >>= f) := by
  cases h; exacts [.coin .., .draw ..]
theorem Quick.starts {p : PartyProg E β} (h : Quick p) {f : β → PartyProg E γ} (hf : ∀ a, Starts (f a)) : Starts (p >>= f) := by
  rcases h with ⟨a, rfl⟩ | h; exacts [hf a, h.bind f]
theorem Quick.bind {p : PartyProg E β} (h : Quick p) {f : β → PartyProg E γ} (hf : ∀ a, Quick (f a)) : Quick (p >>= f) := by
  rcases h with ⟨a, rfl⟩ | h; exacts [hf a, .inr (h.bind f)]
theorem quick_each : ∀ n (f : Fin n → PartyProg E β), (∀ i, Quick (f i)) → Quick (each n f)
  | 0, _, _ => .inl ⟨_, rfl⟩
  | n + 1, _, h => (h 0).bind fun _ => (quick_each n _ fun i => h i.succ).bind fun _ => .inl ⟨_, rfl⟩
theorem starts_each {n : ℕ} (hn : 0 < n) {f : Fin n → PartyProg E β} (h : ∀ i, Starts (f i)) : Starts (each n f) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  exact (h 0).bind _
theorem starts_draw (l) : Starts (draw l : PartyProg E _) := .draw ..
theorem starts_family {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → PartyProg E β} (h : ∀ i, Starts (f i)) :
    Starts (family f) := (starts_each Fintype.card_pos fun _ => h _).bind _
theorem starts_elt (l) : Starts (elt 1 (draw l) : PartyProg E _) :=
  (starts_each (by norm_num) fun _ => starts_draw l).bind _
theorem starts_drawn (j) : Starts (drawn (G := E) j) := by
  have one (d : ℕ) (p : Prop) [Decidable p] (l) : Quick (if p then elt d
      (draw l) else pure 0 : PartyProg E _) := by
    split_ifs
    exacts [(quick_each _ _ fun _ => .inr (starts_draw l)).bind fun _ => .inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  refine Quick.starts (Quick.bind ((quick_each _ _ fun _ => one ..).bind fun _ => .inl ⟨_, rfl⟩) fun _ =>
    Quick.bind ((quick_each _ _ fun _ => one ..).bind fun _ => .inl ⟨_, rfl⟩) fun _ => .inl ⟨_, rfl⟩) ?_
  intro x
  split
  refine Starts.bind ?_ _
  refine starts_family (κ := Fin 176) fun _ => ?_
  exact starts_elt _
end
theorem apart_keyed (p : PMF β) : ∀ n (c : Fin n → Option ι) (f : (Fin n → β) → Keyed ι Unit V γ), (∃ j, (c j).isSome) →
    ¬ Law.Calls (outside ∅) (apart n c p >>= f) 0
  | 0, _, _, ⟨j, _⟩ => j.elim0
  | n + 1, c, f, ⟨j, hj⟩ => by
    rw [apart, LawfulMonad.bind_assoc]
    cases e : c 0 with
    | some x => exact fun u => absurd u.1 (by simp [outside])
    | none =>
      obtain ⟨a, ha⟩ := p.support_nonempty
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun z : j = 0 => by simp [z, e] at hj
      intro u
      have v : Law.Calls (outside ∅) ((apart n (fun i => c i.succ) p >>= fun b => pure (Fin.cons a b)) >>= f) 0 := u a ha
      rw [LawfulMonad.bind_assoc] at v
      exact apart_keyed p n _ _ ⟨j, hj⟩ v
theorem dithers_keyed : Dithers := fun G ι c rid e s b t h => by
  unfold enter
  split
  · rw [if_pos t]
    obtain ⟨π, hπ⟩ := (unif (Streams G (Auth Fp) × Streams G (Vec 5 Fq))).support_nonempty
    exact fun u => apart_keyed _ _ c _ h (u.2 0 π hπ)
  · rename_i n; split at b; exacts [(n _ _ _ _ ‹_›).elim, nomatch b]
end Moulin.Proof.Mark
