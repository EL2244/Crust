import Common.Hops.Proof.LawVal
import Graupel.Proof.GRunSeeds
import Graupel.Proof.GRunTree
open Common.Hop Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Run
open Classical Function Mldsa.LawG Mldsa.LawG.Lb Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Graupel.Proof.Games.Lifted (fixed_bind fixed_map fixed_sample fixed_pure)
open Graupel.Rejection.Abstract (Layout Move)
open Common (Game Nothing)
open Common.Hop (val)
open Graupel.Proof.Sign (Caps Engine completes)
open Graupel.Proof.Signer.Bridge (Tree)
open scoped ENNReal

section
variable (C : Caps) (E : Engine) (shot : E.Shot)
abbrev Held := List E.Block × List (ℕ × Fin 7)
def host : (x : Call) → Held E → PMF (Call.Reply x × Held E)
  | .inl nb, s => if s.1.length + nb < C.blocks then
      (each (nb + 1) fun _ => E.dist).map fun b => ((), s.1 ++ List.ofFn b, s.2) else .pure ((), s)
  | .inr x, s => match s.1[x.no]? with
    | some b => if (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev then
        (shot b x.k x.c x.dev x.u).map fun v => (some v, s.1, (x.no, x.k) :: s.2) else .pure (none, s)
    | none => .pure (none, s)
def worth (p : Prog Call Call.Reply Bool) (s : Held E) : ℝ≥0∞ := val (host C E shot) (fun b _ => indB b) p s
theorem lazy_empty {α : Type} (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Empty Nothing α) (T) :
    lazy ν p T = fixed (fun _ => ()) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask e => exact e.elim
theorem chance_eq (B) : ∃ x : ℝ≥0∞, x ≠ ⊤ ∧ (completes C E shot).chance B = x.toReal ∧ x = worth C E shot (B ()) ([], []) := by
  refine ⟨_, PMF.apply_ne_top _ _, chance_on .., ?_⟩
  rw [lazy_empty, play, Lifted.fixed_bind, bind_true]
  refine (avg_pure _ _).trans ((fixed_run _ _ (fun b _ => pure b) _ _).trans ?_)
  refine congrArg₂ (val · · (B ()) ([], [])) ?_ ?_
  · funext x s
    rcases x with nb | x
    · simp only [host]
      split_ifs
      · rw [Lifted.fixed_map, fixed_sample]
      · rfl
    · simp only [host]
      cases s.1[x.no]?
      · rfl
      · simp only
        split_ifs
        · rw [Lifted.fixed_map, fixed_sample]
        · rfl
  · funext b _
    show (PMF.pure b : PMF Bool) true = _
    cases b <;> simp [indB]
end

structure Inv (C : Caps) (m : ℕ) (L : List (ℕ × Fin 7)) (U : Finset (Fin C.blocks × Fin 7)) : Prop where
  made : m ≤ C.blocks
  card : U.card ≤ L.length
  cap : L.length ≤ C.tries
  mem : ∀ B j, (B, j) ∈ U → (B.val, j) ∈ L
variable {C : Caps} {E : Engine} {ι Ξ Ω V : Type} [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype Ω] [Nonempty Ω]
  {Y : Layout ι (Fin 7)} (S : Source Ξ ι) {ρ : ℝ} (act : (c : Challenge) → GoodChallenge c → V) {slot : Fin 7 → Place → ι} {W : ℝ × ℝ}
  {blk : Ω → E.Block} (π : Ω → Ξ)
theorem shown_eq (p : PMF (Fin P4 × Bool)) (dev μ) : (p.bind fun v => outcome v.1 v.2 dev μ) = told p (noisyResponse dev μ) := rfl
theorem exists_tree (inj : ∀ k, Injective (slot k)) (mem : ∀ k i, slot k i ∈ Y.I k)
    (h1 : 0 ≤ W.1 ∧ W.1 * √(1 - ρ ^ 2) ≤ smoothing.1) (h2 : 0 ≤ W.2 ∧ W.2 * √(1 - ρ ^ 2) ≤ smoothing.2)
    (law : E.dist = (unif Ω).map blk) (p : Prog Call Call.Reply Bool) (m L U) (inv : Inv C m L U) :
    ∃ tree : Signer.Bridge.Tree (Move (Fin C.blocks) (Fin 7) V) (Shown (Fin P4) ι), Fit C.tries U tree ∧
      ∀ (A : Tests Y V (Fin P4) Ξ) shot, Reads E S A act slot W blk π shot → ∀ l : List Ω, l.length = m →
        worth C E shot p (l.map blk, L) = avg (unif (Fin C.blocks → Ω)) fun ω => tree.val (respond S ρ A (π ∘ seeds l ω)) := by
  unfold worth
  induction p generalizing m L U with
  | ret a => exact ⟨.leaf a, inv.card.trans inv.cap, fun A shot _ l _ => (Hops.Core.val_ret ..).trans (Hops.Core.avg_const _ _).symm⟩
  | draw q k ih =>
    choose f fit e using fun b => ih b m L U inv
    obtain ⟨tree, fit', e'⟩ := idle_tree (Y := Y) S ρ (inv.card.trans inv.cap) q f fun b _ => fit b
    exact ⟨tree, fit', fun A shot r l hl => by simp only [Hops.Core.val_draw, e _ A shot r l hl, e']; exact avg_comm ..⟩
  | ask x k ih =>
    rcases x with nb | x
    · by_cases c : m + nb < C.blocks
      · obtain ⟨tree, fit, e⟩ := ih () (m + (nb + 1)) L U { inv with made := c }
        refine ⟨tree, fit, fun A shot r l hl => ?_⟩
        rw [Hops.Core.val_ask, host, if_pos (by rwa [List.length_map, hl]), Hops.Core.avg_map, law]
        exact avg_more blk _ l (hl ▸ c) (G := fun b => val (host C E shot) (fun b _ => indB b) (k ()) (b, L))
          (φ := fun ω => tree.val (respond S ρ A (π ∘ ω))) fun l' h => e A shot r l' (hl ▸ h)
      · obtain ⟨tree, fit, e⟩ := ih () m L U inv
        refine ⟨tree, fit, fun A shot r l hl => ?_⟩
        rw [Hops.Core.val_ask, host, if_neg (by rwa [List.length_map, hl]), avg_pure]
        exact e A shot r l hl
    · by_cases c : x.no < m ∧ (x.no, x.k) ∉ L ∧ L.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev
      · let B : Fin C.blocks := ⟨x.no, c.1.trans_le inv.made⟩
        have keep : Inv C m ((x.no, x.k) :: L) (insert (B, x.k) U) :=
          ⟨inv.made, (Finset.card_insert_le ..).trans (Nat.succ_le_succ inv.card), c.2.2.1, fun B' j h =>
            (Finset.mem_insert.1 h).elim (fun e => by cases e; exact List.mem_cons_self) fun h =>
              List.mem_cons_of_mem _ (inv.mem _ _ h)⟩
        choose f fit e using fun v => ih (some v) m _ _ keep
        obtain ⟨tree, fit', e'⟩ := use_tree (Y := Y) S ρ (inv.card.trans inv.cap) (act x.c c.2.2.2.1)
          (fun h => c.2.1 (inv.mem B _ h)) (meas_kernel W √(1 - ρ ^ 2) (slot x.k) x.dev x.u) f fit
        refine ⟨tree, fit', fun A shot r l hl => ?_⟩
        have lt : x.no < l.length := hl ▸ c.1
        obtain ⟨p, hp, sh⟩ := r l[x.no] x.k x.c c.2.2.2.1
        have b (ω) : (π ∘ seeds l ω) B = π l[x.no] := congrArg π (seeds_lt ω lt)
        have t (ω) := e' A (π ∘ seeds l ω) p (by rw [b]; exact hp)
        have s := Real.sqrt_nonneg (1 - ρ ^ 2)
        simp only [b, ← blend_eq x.dev x.u (inj x.k) (mem x.k) ⟨mul_nonneg h1.1 s, h1.2⟩ ⟨mul_nonneg h2.1 s, h2.2⟩] at t
        simp only [Hops.Core.val_ask, host, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, if_pos c.2, Hops.Core.avg_map, sh,
          shown_eq, e _ A shot r l hl, t]
        exact avg_comm ..
      · obtain ⟨tree, fit, e⟩ := ih none m L U inv
        refine ⟨tree, fit, fun A shot r l hl => ?_⟩
        have z : host C E shot (.inr x) (l.map blk, L) = .pure (none, l.map blk, L) := by
          rw [host]
          split
          · next b h => exact if_neg fun d => c ⟨by simpa [hl] using (List.getElem?_eq_some_iff.1 h).1, d⟩
          · rfl
        rw [Hops.Core.val_ask, z, avg_pure]
        exact e A shot r l hl
end Graupel.Proof.Run
