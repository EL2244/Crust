import Sylvanite.Spec.Lemmas.Math.Quantum.ChainViewMore
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Lemmas.Math.Sample.Small
/-!
Asking the challenge before each absorption (`preQ`) leaves `out` unchanged; `Shows` ties a log to its linked log and
is kept by stream queries with zero error.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
open Sylvanite.Comp hiding pure
variable {St Msg Leaf X D Lk α : Type}

/-- Asks for the challenge before each absorption. -/
def preQ : ∀ q : Q St Msg Leaf D, Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) (Ans St Msg Leaf D X q)
  | .inl (.absorb i h m) => .query (.inr (.chal i h)) fun _ => .query (.inl (.absorb i h m)) .pure
  | q => ask q

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Fintype Lk] [Nonempty Lk]
  [DecidableEq (Q St Msg Leaf D)] [DecidableEq (QL St Msg Leaf D Lk)]

theorem out_preQ (c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α) (L) :
    out (unif _) (c.subst preQ) L = out (unif _) c L := by
  induction c generalizing L with
  | pure a => rfl
  | sample p k ih => simp only [subst, out_sample, ih]
  | query q k ih =>
    have h : ∀ L, out (unif _) (.query q fun r => (k r).subst preQ) L =
        out (unif (Ans St Msg Leaf D X)) (.query q k) L := fun L => by simp only [out_query, ih]
    rcases q with (_ | _ | ⟨i, h', m⟩ | _ | _) | q
    case inl.absorb =>
      rw [← h L]
      exact (out_query (unif (Ans St Msg Leaf D X)) (.inr (.chal i h')) _ L).trans
        (out_ro (unif (Ans St Msg Leaf D X)) (.inr (.chal i h')) _ L)
    all_goals exact h L

/-- The table `L` is what the linked table `L'` shows. -/
structure Shows (L : NLog St Msg Leaf D X) (L' : NLog St (Lk × Msg) Leaf D (X × Lk)) : Prop where
  xof : ∀ q, streams L q = (streams L' q).map Prod.fst
  hash : ∀ q, hashes L q = (Oracle.link ⟨hashes L', streams L'⟩).hash q
  first : ∀ i h m, streams L' (.chal i h) = none → hashes L' (.absorb i h m) = none

theorem Shows.stream {L : NLog St Msg Leaf D X} {L' : NLog St (Lk × Msg) Leaf D (X × Lk)}
    (h : Shows L L') (q : XQ D) :
    Lift (α := X × _) (β := (X × Lk) × _) (fun o o' => o.1 = o'.1.1 ∧ Shows o.2 o'.2 ∧ streams o'.2 q = some o'.1) 0
      (ro (unif _) (.inr q) L) (ro (unif _) (.inr q) L') := by
  cases e : streams L' q with
  | some o =>
    rw [ro_of_some _ (r := o.1) ((h.xof q).trans (by rw [e]; rfl)), ro_of_some _ e]
    exact .pure ⟨rfl, h, e⟩
  | none =>
    rw [ro_of_none _ ((h.xof q).trans (by rw [e]; rfl)), ro_of_none _ e]
    refine .map_iff ((Lift.of_eq_map (ε := 0) (Sample.uniform_map_fst (β := Lk)).symm).mono
      ?_ le_rfl)
    rintro _ o rfl
    refine ⟨rfl, ⟨fun q' => ?_, fun q' => ?_, fun i d m hn => ?_⟩, streams_cons_self ..⟩
    · by_cases e' : q' = q
      · subst e'; rw [streams_cons_self, streams_cons_self]; rfl
      · rw [streams_cons_ne _ _ e', streams_cons_ne _ _ e', h.xof]
    · rw [hashes_cons_inr, hashes_cons_inr, h.hash]
      cases q' with
      | absorb i d m =>
        simp only [Oracle.link]
        by_cases e' : XQ.chal i d = q
        · subst e'; rw [streams_cons_self, e]; exact (h.first _ _ _ e).symm
        · rw [streams_cons_ne _ _ e']
      | _ => rfl
    · rw [hashes_cons_inr]
      by_cases e' : XQ.chal i d = q
      · subst e'; exact h.first _ _ _ e
      · exact h.first _ _ _ ((streams_cons_ne _ _ e').symm.trans hn)

theorem shows_nil : Shows ([] : NLog St Msg Leaf D X) ([] : NLog St (Lk × Msg) Leaf D (X × Lk)) :=
  ⟨fun _ => rfl, fun q => by cases q <;> rfl, fun _ _ _ _ => rfl⟩

end Sylvanite.Nizk
