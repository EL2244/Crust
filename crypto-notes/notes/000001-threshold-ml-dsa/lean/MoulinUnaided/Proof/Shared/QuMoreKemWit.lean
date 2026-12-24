import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Shared.QuMoreLinesWit
import MoulinUnaided.Proof.Whole.Kem.WitToy
open Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Moulin.Engine
open _root_.Common (Layer)
open Shared.Gauss.Core (leaves_any)
open Common.Hop (leaves_bind leaves_true)
open Moulin.Proof.Joint (via_leaves)
set_option exponentiation.threshold 600
theorem MoulinUnaided.Whole.Draws.Quit.run_kept {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {ok ok' P}
    {A : I → Prog Q R α} (hA : ∀ i, Only ok P (A i)) {Inv : L.σ → Prop} {P' : α' → Prop}
    (host : ∀ x s, ok x → Inv s → Only (beside ok') (Inv ·.2) (L.host x s)) (i) (first : Only (beside ok') (Inv ·.2) (L.first i))
    (last : ∀ a s, P a → Inv s → Only (beside ok') P' (L.last a s)) : Only ok' P' (L.run A i) :=
  (first.bind fun y hy => ((hA y.1).serve (Inv := Inv) host hy).bind fun _ hr => last _ _ hr.1 hr.2).aside _
namespace MoulinUnaided.Whole.Setting.Quit
theorem rest_of {E : Moulin.Engine.Setup} {N : Hosts E} {n nb : ℕ} {fail clash : ℝ} (u : N.count ≤ 2 ^ 24)
    (v : N.cap ≤ 2 ^ 32) (f : fail ≤ 1 / 2 ^ 170) (c : clash ≤ 1 / 2 ^ 170) (f0 : 0 ≤ fail) (c0 : 0 ≤ clash) (hb : nb ≤ 2 ^ 64) :
    Fintype.card (Pairwise.OnHosts.Slot N) * fail +
      #{p : Pairwise.OnHosts.Slot N × Pairwise.OnHosts.Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * clash +
      (n + 1) * nb / 2 ^ 256 ≤ (n + 1) * (1 / 2 ^ 80) := by
  have a : Fintype.card (Pairwise.OnHosts.Slot N) ≤ 2 ^ 56 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (Nat.mul_le_mul u v).trans (by norm_num)
  have b : #{p : Pairwise.OnHosts.Slot N × Pairwise.OnHosts.Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} ≤ 2 ^ 88 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (p.1, p.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_).trans ?_
    · rintro ⟨p, a, b⟩ h ⟨q, a', b'⟩ h' e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact congrArg (p, ·, b) ((mem_filter.1 h).2.2.symm.trans (mem_filter.1 h').2.2)
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul a v).trans (by norm_num)
  generalize #{p : Pairwise.OnHosts.Slot N × Pairwise.OnHosts.Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} = s at b
  have b : (s : ℝ) ≤ 2 ^ 88 := by exact_mod_cast b
  have a : (Fintype.card (Pairwise.OnHosts.Slot N) : ℝ) ≤ 2 ^ 56 := by exact_mod_cast a
  have hb : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have x := mul_le_mul a f f0 (by positivity)
  have y := mul_le_mul b c c0 (by positivity)
  have z : (nb : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 100 := (div_le_div_of_nonneg_right hb (by positivity)).trans (by norm_num)
  have n0 : (0 : ℝ) ≤ n := by positivity
  rw [mul_div_assoc]
  have z := mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ n + 1 by positivity)
  norm_num at x y z ⊢
  linarith
open MoulinUnaided.Whole.Committees.Quit (only_inside atop_last)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed upon cell hosts)
open MoulinUnaided.Whole.Pairwise.KemCode (read)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
attribute [local irreducible] crs Engine.Shared.trapdoors LatticeCommit.comKeys layoutOf placing
variable {G : Box.Setup} {s : Split G} {k : Kit G}
abbrev lined (s : Split G) (k : Kit G) (x : Fin (s.n + 1)) : Parts.Kit G :=
  ⟨k.nb, ⟨id, fun _ _ => 0⟩, s.D x, k.K.checks, k.A fun _ => [], k.f, k.pk⟩
end MoulinUnaided.Whole.Setting.Quit

namespace MoulinUnaided.Whole.Setting
attribute [local irreducible] Layer.run
theorem roomy : Roomy := by
  obtain ⟨G, ⟨nb, N, K, A, f, pk, w, c, i, n⟩, ok, hk, l, u, rfl⟩ := filled Called.Wit.toy.checks
  have ⟨_, _, _, _, _, _, (a : N.count = _), (b : N.cap = _), (e : w = _)⟩ := u
  refine ⟨G, ⟨nb, N, Called.Wit.toy, 3, A, f, pk, w, c, i, n⟩, ok,
    ⟨hk, Called.Wit.plain, Called.Wit.costs, Called.Wit.blank⟩, l, ⟨a.le, b.le, Called.Wit.fail.trans_le (by positivity),
      Called.Wit.clash.trans (by norm_num)⟩, u, Committees.opens u, ?_, by norm_num, fun x y z => ?_⟩
  · show N.count + Fintype.card (Fin N.count × Fin N.cap) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, a, b]; norm_num
  · subst e
    exact and_self_iff.2 (by simp only [List.length_append, List.length_cons, List.length_replicate, List.length_ofFn])
end MoulinUnaided.Whole.Setting
