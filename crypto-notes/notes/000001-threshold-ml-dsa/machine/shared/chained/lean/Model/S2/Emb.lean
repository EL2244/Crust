import Model.S2.Game
import Model.QT.Sim
namespace E2E.S2.Emb
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO
open E2E.QT (fail_eq)
variable {K : Kem1} {α β : Type}
attribute [local irreducible] unifT lazy

theorem via_mapP {Q A Q' A' τ : Type} (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → β) (t : τ) :
    (T.map f).via i t = (T.via i t).map fun r => (f r.1, r.2) := pvia_bind i T _ t

section run
variable (st : KStep K)
noncomputable def run2 (P : OK K α) (t : Tab K) (k : KS K) : OP K ((α × Tab K) × KS K) :=
  (P.via (recT fun _ => True) t).via (kemIn st) k
theorem run2_some {c : Call K} {t : Tab K} {k : KS K} {b : Big} (f : Big ⊕ KemA K.toKem → OK K α) (e : look t c = some b) :
    run2 st (.ask (.inl c) f) t k = run2 st (f (.inl b)) t k := by
  unfold run2; simp only [Prog.via, recT]; rw [if_neg (fun n => n trivial), e]; rfl
theorem run2_none {c : Call K} {t : Tab K} {k : KS K} (f : Big ⊕ KemA K.toKem → OK K α) (e : look t c = none) :
    run2 st (.ask (.inl c) f) t k = .ask c fun b => run2 st (f (.inl b)) ((c, b) :: t) k := by
  unfold run2; simp only [Prog.via, recT]; rw [if_neg (fun n => n trivial), e]; rfl
theorem run2_kem {t : Tab K} {k : KS K} (q : KemQ K.toKem) (f : Big ⊕ KemA K.toKem → OK K α) :
    run2 st (.ask (.inr q) f) t k = .coin (st k q) fun r => run2 st (f (.inr r.1)) t r.2 := rfl
end run

attribute [local irreducible] rctrl envLaw box boxP realE kemIn readAll
theorem zero_bud (P : Prog (RCmd K) (RAns K) α) : Prog.Budget (fun _ => 0) P 0 := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun x _ => ih x
end E2E.S2.Emb
