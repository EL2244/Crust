import Sylvanite.Proof.Math.Uc.QGraded
import Sylvanite.Proof.Math.Uc.QRStrGen
import Sylvanite.Proof.Math.Uc.QMixGlobal
import Sylvanite.Proof.Math.Uc.QMixAlt
import Sylvanite.Proof.Math.Uc.QNumbers
/-! Filters and the table of free strings keep the count under a tariff. -/
namespace Sylvanite.Final.Uc
open Model Quantum
open Sylvanite.Comp hiding pure

section
variable {Q K Leak α : Type} {R : Q → Type} {t : Tariff Q K} {free : Q → Prop} {r g : ℕ}

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

theorem reads_envFree (ht : ∀ q, t.w q ≤ 1) {Z : Env (qrom R M) free Leak α} (h : Model.Reads t Z r)
    (hg : Calls Z Call.wHash g) : Model.Reads t (envFree Z) (r + g) := by
  have a : Model.Reads t (M := qrom R M) (Z.subst unhash) (r + g) := by
    refine Runs.subst (t := (qrom R M).tariff t _) (t' := (qrom R M).tariff t _) (g := id) (s := none) (Nat.le_refl t.e) ?_ ?_ ?_ (Pays.of h hg)
    · rintro ((e | q) | q) x <;> try exact x.elim
      exact .query _ _ (.inl x) fun _ => .pure _
    · rintro ((e | q) | q) k x <;> try cases x
      exact .query _ _ (.inr ⟨nofun, x⟩) fun _ => .pure _
    · rintro (q | q)
      · exact .ask _ (by rcases q with _ | _ <;> exact le_rfl)
      · cases q
        case hash => exact .ask _ (ht _)
        all_goals exact .ask _ le_rfl
  refine (Runs.sim (t := (qrom R M).tariff t _) (t' := (qrom R M).tariff t _) (g := id) (s := none) (Nat.le_refl t.e) ?_ ?_ ?_ a _).map _
  · rintro ((e | q) | q) L x <;> try exact x.elim
    simp only [ownFree]; split_ifs
    exacts [.coin _, .map (.ask (.inl x)) _]
  · rintro ((e | q) | q) k L x <;> try cases x
    simp only [ownFree]; split_ifs
    exacts [.coin _, .map (.ask (.inr ⟨Option.some_ne_none k, x⟩)) _]
  · rintro (((I | q) | q) | q) L
    · exact .map (.ask _ le_rfl) _
    · exact .sample _ _ _ _ fun o => .pay _ _ _ 1 _ le_rfl fun _ => .map (.ask _ le_rfl) _
    · simp only [ownFree]; split_ifs
      exacts [.coin _, .map (.ask _ le_rfl) _]
    · exact .map (.ask _ le_rfl) _
end

variable {Leak α Kl : Type} {M : Reg Bytes} {t : Tariff Bytes Kl} {n : Count} {x h T : ℕ}

variable (t n x h T) in
/-- `Graded` for an environment that answers free strings by itself. -/
structure Sorted (Z : Env (Qrom M) (fun _ => False) Leak α) (g m r : ℕ) : Prop where
  bound : Bound Z (n.hash + g) n.key n.upkeep n.eval (n.value + n.check) n.load n.start n.finish
  corrupts : Calls Z wCorrupts m
  reads : Model.Reads t Z (r + g)
  le : r ≤ n.hash
  light : qmixLight { n with hash := r } g m ≤ h
  all : qmixLight n g m ≤ h + x
  work : qmixWork n g m + 2 ^ 43 ≤ T

variable {free : Bytes → Prop} {E : Env (Qrom M) free Leak α}

theorem Graded.sorted (ht : ∀ q, t.w q ≤ 1) (a : Graded t E n x h T) :
    ∃ g m r, Sorted t n x h T (envFree E) g m r := by
  obtain ⟨w, g, m, r, b, c, d, e₁, e₂, e₃⟩ := a
  refine ⟨g, m, min r n.hash, bound_envFree (bound_within w b), corrupts_envFree (wCorrupt_eq ▸ c),
    reads_envFree ht ?_ b, min_le_right .., le_trans ?_ e₁, e₂, e₃⟩
  · rcases le_total r n.hash with e | e
    · rwa [min_eq_left e]
    · rw [min_eq_right e]; exact w.hash.reads ht
  · have := min_le_left r n.hash
    simp only [qmixLight]; omega

theorem Weighed.graded (ht : ∀ q, t.w q ≤ 1) (a : Weighed E n h T) : Graded t E n 0 h T :=
  let ⟨w, g, m, b, c, d, e⟩ := a
  ⟨w, g, m, n.hash, b, c, w.hash.reads ht, d, d, e⟩

end Sylvanite.Final.Uc
