import Sylvanite.Spec.Math.Nizk.Natural
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.Merkle
/-!
The prover and verifier under a change of monad: evaluated on a log they agree with the log oracle, and lazy runs only
extend the log.
-/
namespace Sylvanite.Nizk
open Merkle
variable {St Wit Coins Msg Part Leaf X D : Type}

section Comp
variable {Q : Type} {R : Q → Type} {α β : Type}

variable [DecidableEq Q]

theorem Extends.trans {L L' L'' : Log Q R} (h : Extends L L') (h' : Extends L' L'') :
    Extends L L'' := fun q r e => h' q r (h q r e)

theorem get_cons_self (L : Log Q R) (q : Q) (r : R q) : Log.get (⟨q, r⟩ :: L) q = some r :=
  List.dlookup_cons_eq ..

theorem extends_cons {L : Log Q R} {q : Q} (h : L.get q = none) (r : R q) :
    Extends L (⟨q, r⟩ :: L) := fun q' r' e => by
  rw [get_cons_ne _ _ (by rintro rfl; simp [h] at e), e]

theorem evalLog_mono {L L' : Log Q R} (h : Extends L L') {c : Comp Q R α} {a : α}
    (e : L.evalLog c = some a) : L'.evalLog c = some a := by
  induction c with
  | pure b => exact e
  | query q k ih =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    exact Option.bind_eq_some_iff.2 ⟨r, h q r h1, ih r h2⟩
  | sample p k ih => cases e

theorem ro_support {Dq : ∀ q, PMF (R q)} {q : Q} {L : Log Q R} {o : R q × Log Q R}
    (h : o ∈ (ro Dq q L).support) : Extends L o.2 ∧ L <:+ o.2 ∧ o.2.get q = some o.1 := by
  unfold ro at h
  split at h
  · rename_i r hr
    obtain rfl : o = (r, L) := by simpa using h
    exact ⟨.refl _, List.suffix_refl _, hr⟩
  · rename_i hr
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨extends_cons hr r, List.suffix_cons .., get_cons_self ..⟩

/-- A lazy run only adds to the log. -/
theorem run_extends {Dq : ∀ q, PMF (R q)} {c : Comp Q R α} {L : Log Q R} {o : α × Log Q R}
    (h : o ∈ (c.run (ro Dq) L).support) : Extends L o.2 ∧ L <:+ o.2 := by
  induction c generalizing L with
  | pure a =>
    obtain rfl : o = (a, L) := by simpa [Comp.run] using h
    exact ⟨.refl _, List.suffix_refl _⟩
  | query q k ih =>
    obtain ⟨o', h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ⟨(ro_support h1).1.trans (ih _ h2).1, (ro_support h1).2.1.trans (ih _ h2).2⟩
  | sample p k ih =>
    obtain ⟨b, -, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ih _ h2

/-- The result of a lazy run of a coin-free program can be read off the final log. -/
theorem run_evalLog {Dq : ∀ q, PMF (R q)} {c : Comp Q R α} (hc : c.Det) {L : Log Q R}
    {o : α × Log Q R} (h : o ∈ (c.run (ro Dq) L).support) : o.2.evalLog c = some o.1 := by
  induction hc generalizing L with
  | pure a =>
    obtain rfl : o = (a, L) := by simpa [Comp.run] using h
    rfl
  | query q k _ ih =>
    obtain ⟨o', h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact Option.bind_eq_some_iff.2 ⟨o'.1, (run_extends h2).1 _ _ (ro_support h1).2.2, ih _ h2⟩

end Comp

/-- A partial run agrees with a total one. -/
def simTotal : Sim Option Id where
  rel x y := ∀ a, x = some a → y.run = a
  pure _ _ h := Option.some.inj h
  bind {_ _ x y f g} h1 h2 b hb := by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 hb
    have := h2 a b hb
    rw [← h1 a ha] at this
    exact this

section Rom
variable (P : Iop St Wit Coins Msg Part Leaf X)

variable [DecidableEq (Q St Msg Leaf D)] (L : Log (Q St Msg Leaf D) (Ans St Msg Leaf D X))

theorem evalLog_prove [Inhabited D] (st w c) :
    L.evalLog (P.prove romOracle st w c) = P.prove (logOracle L) st w c :=
  (rel_log L).prove P st w c
theorem evalLog_verify [DecidableEq D] (st π) :
    L.evalLog (P.verify romOracle st π) = P.verify (logOracle L) st π :=
  (rel_log L).verify P st π
end Rom

end Sylvanite.Nizk
