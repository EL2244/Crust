import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesKeys
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesDraw
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesEcho
/-! # From keys and oracles to private tables -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Upto)
open MoulinMajority.Sealed (own_of_cost weighs_of calls_fewer near_then near_widen)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

namespace Thin
theorem upto_alone {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n} (h : Upto c p n) : Upto (onBelow c) (alone p) n :=
  h.via fun x => .ask (Sum.inl x) id le_rfl
def wide : Svc G → Bool := fun | .want _ (.close _ _ S ..) | .want _ (.due _ S _) => 128 < S.card | _ => false
def cost : Svc G → ℕ | .want _ (.ora _) => 0 | .want _ (.close ..) => 129 | .want .. => 1 | _ => 0
def drawing : Svc G → Bool := fun | .want _ (.nonce _) | .want _ (.seeds ..) => true | _ => false
theorem others_le {S : Finset (Party G)} (h : S.card ≤ 128) (i) : (others S i).length ≤ 128 := by
  rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans h
theorem thin_upto {c : Prim G → Bool} {n : ℕ} (x : Svc G) (F) (o : ¬ x.marked) (a : ∀ z, c (.side z) = false) (b : ∀ i, c (.fall i) = false)
    (h : ∀ i y, x = .want i y → Upto c (primOf i y) n) : Upto c (thinning x F) n := by
  cases x with
  | ora | ask => exact absurd rfl o
  | side => exact .ask _ _ (by simp [a])
  | fall i => rw [thinning]; cases F i; exacts [.ask _ _ (by simp [b]), .ret _]
  | want i x => rw [thinning]; split_ifs; exacts [.ret _, .map _ (h i x rfl)]
theorem thin_cost (x : Svc G) (F) (o : ¬ x.marked) (nb : ¬ wide x) : Upto Prim.marked (thinning x F) (cost x) := by
  refine thin_upto x F o (fun _ => rfl) (fun _ => rfl) ?_
  rintro i x rfl
  have one (u : Keyed G) : Upto Prim.marked (using' u) 0 := .ask _ id le_rfl
  cases x with
  | ora | hash | pub => exact .ask _ id le_rfl
  | nonce | seeds | runKey | tag => exact .ask _ id (Nat.zero_le _)
  | check | expects => exact .map _ ((one _).mono (Nat.zero_le _))
  | due v S y => exact .map _ ((Upto.mapM (fun j => one (.mark .view j i v)) _).mono (Nat.zero_le _))
  | close l v S last m =>
    have := others_le (S := S) (by simpa [wide] using nb) i
    refine Upto.then (Upto.mapM (fun j => one (.mark l i j v)) _) fun give => Upto.then (Upto.mapM (fun j => one (.mark l j i v)) _) fun due => ?_
    cases last
    · exact .ask _ _ ((Bool.toNat_le _).trans (by simp [cost]))
    · exact Upto.bind (n := 128) (m := 1) ((Upto.mapM (n := 1) (fun y : Party G × Mark => Upto.ask (Prim.ask (.markHash v y.1 i y.2)) id le_rfl) _).mono
        (by rw [mul_one, List.length_zip]; exact (min_le_left ..).trans this)) fun _ => .ask _ _ le_rfl
theorem thin_draws (x : Svc G) (F) (o : ¬ x.marked) : Upto Prim.draws (thinning x F) (drawing x).toNat := by
  refine thin_upto x F o (fun _ => rfl) (fun _ => rfl) ?_
  rintro i x rfl
  have one (u : Keyed G) : Upto Prim.draws (using' u) 0 := .ask _ id le_rfl
  cases x with
  | ora | hash | pub | nonce | runKey | tag => exact .ask _ id le_rfl
  | seeds => exact .ask _ id (Nat.zero_le _)
  | check | expects => exact .map _ (one _)
  | due v => exact .map _ (Upto.mapM (fun j => one (.mark .view j i v)) _)
  | close l v S last m =>
    refine Upto.then (Upto.mapM (fun j => one (.mark l i j v)) _) fun _ => Upto.then (Upto.mapM (fun j => one (.mark l j i v)) _) fun _ => ?_
    cases last
    · exact .ask _ _ le_rfl
    · exact Upto.then (Upto.mapM (n := 0) (fun y : Party G × Mark => Upto.ask (Prim.ask (.markHash v y.1 i y.2)) id le_rfl) _) fun _ => .ask _ _ le_rfl
theorem thin_profile (o : Prim G → Bool) (h : ∀ z, o (.ora z) = true) (h' : ∀ x, o (.ask x) = true) : (thin G).Profile Svc.marked o id := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro (h z) ⟨le_rfl, fun _ => trivial⟩⟩
  | ask x => exact ⟨.ask (.inl (.ask x)) .ret, rfl, fun k => And.intro (h' x) ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem thin_gains (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id ((6 * G.n + 2 ^ 10) * M + 128 * M + 0 * M)).Bounds Prim.marked ((thin G).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (thin G) _ _ id (thin_profile _ (fun _ => rfl) fun _ => rfl)).1 ⟨fun _ => none⟩ B v _
    (own_of_cost (thin G) Svc.marked _ cost wide (fun _ => .ret _) (fun x s o nb => upto_alone (thin_cost x s o nb)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (bad := wide) (fun x _ => by rcases x with _ | _ | _ | _ | ⟨_, x⟩; rotate_right; cases x <;> simp [cost]; all_goals simp [cost])
        _ _ _ _ t.wants t.closes t.dues t.narrow) fun _ => t.narrow) hv
theorem thin_few (t : Tame B M) : Law.Calls Prim.draws ((thin G).run B ()) (2 * M) := by
  have e : (fun x : Prim G => !!Prim.draws x) = Prim.draws := funext fun _ => Bool.not_not _
  have := (tools.passes _ _ _ _ _ _ _ _ (thin G) _ (!Prim.draws ·) id (thin_profile _ (fun _ => rfl) fun _ => rfl)).2.1 B (2 * M + 0 * 0 + 0 * 0)
    (own_of_cost (thin G) Svc.marked _ (fun x => (drawing x).toNat) (fun _ => false) (fun _ => .ret _)
      (fun x s o _ => by rw [e]; exact upto_alone (thin_draws x s o)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (c₁ := drawing) (bad := fun _ => false) (fun x _ => by simp) _ _ _ _ t.draws (calls_none _) (calls_none _) (calls_none _))
      fun _ => calls_none _) ()
  rw [e] at this; exact this
end Thin
open _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Thin in
theorem toTables : ToTables := fun G B v M mono hv t => by
  let n := (6 * G.n + 2 ^ 10) * M + 128 * M + 0 * M; let s := secrets G M
  have hn : n ≤ inside G M := by simp only [n, inside]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have s₁ : G.n * G.n + G.n ≤ s := by simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n]
  have s₂ : 2 * M ≤ s := by simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have g := thin_gains hv t
  have few := Law.calls_mono (thin_few t) s₂
  have a := keysHidden _ _ s g few s₁
  have b := drawsHidden _ _ s g few s₁
  have c := secretsHidden _ _ s g few s₁
  simp only [Gains.under, id, one_mul, zero_add] at a b c
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide n (inside G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (by positivity) le_rfl
  have e0 : 0 ≤ v.hideE 1 n (s / 2 ^ 512) + (s : ℝ) ^ 2 / 2 ^ 513 := by positivity
  have d := near_then (near_then a b e0 p₁ (add_nonneg ENNReal.toReal_nonneg e0)) c (add_nonneg e0 e0) p₁ (add_nonneg ENNReal.toReal_nonneg e0)
  simp only [n, s] at m₁ m₂ d
  refine near_widen d (keyed_le B) ?_ (by linarith)
  have := tables_le B (M * G.n) t.checks
  push_cast at this
  rw [mul_div_assoc 3, ← mul_one_div (M * G.n : ℝ)]
  linarith
end MoulinMajority.Adaptive.Sealed.OnBytes
