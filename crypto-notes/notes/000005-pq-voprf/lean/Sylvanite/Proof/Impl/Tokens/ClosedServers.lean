import Sylvanite.Spec.Tokens.Claims
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Impl.Tokens.ForgeOwn
import Sylvanite.Proof.Math.Tokens.Proxy
/-! The server claims of Spec/Tokens/Claims.lean from those about the OPRF. -/
open ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak} {k : Kind} {c : ℕ}

theorem real_true {α} (B : M.Adv Srv (Srv.Ans Leak) α) (p : α → Prop) [DecidablePred p] :
    S.real ((fun x => decide (p x)) <$> B) true = Pr (S.real B) p := by
  rw [real_map, ← pr_true_eq, pr_map]; simp

theorem spentOnce (K : Memory M) (h : Laws S c) (m : Matches k S) (good) : SpentOnce (S.play good M) S k :=
  fun home A => by
    classical
    have := named_spent_once S K h.verify m.kind home A
    rwa [namedLedger, real_map, pr_map, collAdv, ← real_true, ← real_true] at this

theorem over_le (K : Memory M) (h : Laws S c) (m : Matches k S) (home) (A : M.Adv NQ (NQ.Ans Leak) Unit) :
    S.real (forged S k home A) true ≤ S.omuAdv (namedForger S k home A) := by
  classical
  have := named_unforgeable S K h.verify m.kind m.outputs home A
  rw [namedLedger, real_map, pr_map] at this
  exact (@real_true _ _ _ _ S _ _ _ fun _ => Classical.propDecidable _).trans_le this

theorem forger_calls {home} {A : M.Adv NQ (NQ.Ans Leak) Unit} {w : Srv → ℕ} {n}
    (ha : ∀ i t x, w (.eval i t x) = w (.eval 0 [] [])) (hb : ∀ i t x y, w (.check i t x y) = w (.check 0 [] [] []))
    (h : Calls A (fun q => (q.2.calls.map w).sum) n) : Calls (namedForger S k home A) (fun q => ([q].map w).sum) n :=
  (named_calls S k home (fun i t x => (ha i t x).le) (fun i t x y => (hb i t x y).le)
    (h.mono_weight fun q => by cases q.2 <;> simp [FQ.weight, FQ.calls, -List.reduceReplicate])).1.mono_weight fun _ => by simp

theorem forger_within {M : Model Bytes (Bridge.RB Bytes Block)} {S : Scheme Bytes _ Leak} {home}
    {A : M.Adv NQ (NQ.Ans Leak) Unit} {n} (h : Within A (·.2.calls) (fun _ => []) n) : AtServers (namedForger S k home A) n :=
  have z := fun j => (Calls.zero (namedForger S k home A)).mono (Nat.zero_le j)
  ⟨(named_hashes S k home h.hash).1, forger_calls (by intros; rfl) (by intros; rfl) h.key,
    forger_calls (by intros; rfl) (by intros; rfl) h.upkeep, forger_calls (by intros; rfl) (by intros; rfl) h.eval,
    forger_calls (by intros; rfl) (by intros; rfl) h.value, forger_calls (by intros; rfl) (by intros; rfl) h.check,
    forger_calls (by intros; rfl) (by intros; rfl) h.session, forger_calls (by intros; rfl) (by intros; rfl) h.close,
    z _, z _, z _⟩

theorem forgesOprf (K : Memory M) (h : Laws S c) (m : Matches k S) (good) : ForgesOprf (S.play good M) S k :=
  fun home A => ⟨over_le K h m home A, fun n s => by
    refine ⟨(named_hashes S k home s.1).1, fun p hp => forger_calls ?_ ?_ (s.2.1 p hp),
      fun p _ => (Calls.zero _).mono (Nat.zero_le _)⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> rfl⟩

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {x : Numbers}
  (h : Laws S c) (m : Matches k S)
include h m

theorem unforgeable {good X L Y} {C : Z.Setup} {red} (s : Secure (S.play good Rom) S X L Y C red x) :
    Unforgeable S k x (S.play good Rom) C red := fun home A n T w u =>
  have o := over_le .rom h m home A
  ⟨fun t => (s.omuAll _ n T (forger_within w) u t).imp_left o.trans,
    fun a b c t => (s.omu _ n T (forger_within w) u a b c t).imp_left o.trans⟩

end Sylvanite.Impl.Tok
