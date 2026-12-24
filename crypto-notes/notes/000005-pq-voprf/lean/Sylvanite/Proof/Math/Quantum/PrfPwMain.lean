import Sylvanite.Spec.Math.Quantum.PrfPwMain
import Sylvanite.Proof.Math.Quantum.PrfPwIdeal
import Sylvanite.Proof.Math.Quantum.PrfExt
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Final.FocusShape
/-!
Focused adversaries (`Focused`), which corrupt every key but number `n` first, and call bounds for slim adversaries
(`Slimmed`), for search games against one of many keys. Lemmas: the secret of the spared key does not matter, and
every other key is corrupted early.
-/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {X : QExtractor C N u} {M : Reg (TQ C N)} {α : Type} {d : (C.suite N).ServerKey}

/-- Corrupts every key but number `n` first, and none later. -/
def Focused (u n : ℕ) (A : Rest M α) : Prop := ∀ m, m.length = u → ∃ rest,
  A m = (butOne u n).mapM (fun j => srv (.corrupt j)) >>= rest ∧
    ∀ secs, Calls (rest secs) Srv.wCorrupt 0

/-- Bounds on hash queries, requests and direct evaluations. -/
structure Slimmed (A : Rest M α) (qH qE qV : ℕ) : Prop where
  slim : ∀ m, Calls (A m) Srv.wFat 0
  hash : ∀ m, Model.Hashes (A m) qH
  eval : ∀ m, Calls (A m) Srv.wEval qE
  value : ∀ m, Calls (A m) Srv.wValue qV

variable {dl cm : ℕ → ℕ → ℝ≥0∞} (hX : X.Sound (C.suite N).RelCl dl cm) {A : Rest M α} {n : ℕ}

theorem Focused.spare (h : Focused u n A) {ks : List (Made C N)} (hl : ks.length = u)
    {sec sec' : Fin u → Bytes} (e : ∀ j : Fin u, j.1 ≠ n → sec j = sec' j) :
    advB T X d A ks sec = advB T X d A ks sec' := by
  obtain ⟨rest, a, b⟩ := h (shown ks) (by simp [shown, hl])
  let w : Srv → ℕ := fun | .corrupt i => if i = n then 1 else 0 | _ => 0
  have c : Calls (A (shown ks)) w 0 := by
    rw [a]
    refine Calls.bind (m := 0) ?_ fun s => Cost.mono_weight ?_ (b s)
    · have : ∀ i ∈ butOne u n, i ≠ n := by simp [butOne]
      generalize butOne u n = l at this
      induction l with
      | nil => exact .pure ..
      | cons i l ih =>
        rw [List.mapM_cons]
        exact Calls.bind (m := 0) ((Calls.call _ _).mono (by simp [w, this i (by simp)]))
          fun _ => Calls.bind (m := 0) (ih fun j hj => this j (by simp [hj])) fun _ => .pure ..
    · rintro (_ | q)
      · rfl
      · cases q <;> simp [w, Srv.wCorrupt]; split_ifs <;> simp
  unfold advB extracted
  rw [subst_congr_cost (h' := trans T _ _ sec' id) ?_ (advV_calls T c)]
  rintro (x | q) hq
  · cases x <;> rfl
  cases q <;> try rfl
  rename_i i
  simp only [trans, transC]
  cases e' : pos u ks i with
  | none => rfl
  | some j =>
    have : j.1 = i := by
      unfold pos at e'; split_ifs at e'; cases e'; rfl
    simp only [Option.elim, e j (by simpa [w, this] using hq)]

include hX in
theorem extracted_corrupt (at' pub sec i) (f : Option Bytes → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) :
    extracted T at' pub sec X (srv (.corrupt i) >>= f) = (at' i).elim (extracted T at' pub sec X (f none))
      fun j => .query (.inr (.inr (.corrupt j))) fun _ => extracted T at' pub sec X (f (some (sec j))) := by
  have : advV T (srv (.corrupt i) >>= f) = .query (.inr (.corrupt i)) fun r => advV T (f r) := rfl
  unfold extracted
  rw [this]
  simp only [Comp.subst, trans, transC]
  cases at' i with
  | none => rfl
  | some j =>
    simp only [Option.elim, callP, liftR, subst_map, subst_ask]
    erw [sim_query, hX.pass]
    rfl

theorem early_query {M : Reg (Q₂ C N)} {j j' : Fin u}
    {k : Unit → Suite.QPrf.Adv (C.suite N) u (RR C N) M α} (h : j' = j ∨ Early (k ()) j) :
    Early (.query (.inr (.inr (.corrupt j'))) k) j := by
  unfold Early
  simp only [Suite.QPrf.cut]
  split_ifs with e
  exacts [.pure .., .query _ _ 0 fun _ => h.resolve_left e]

include hX in
theorem Focused.early (h : Focused u n A) {ks : List (Made C N)} (hl : ks.length = u) (sec)
    {j : Fin u} (hj : j.1 ≠ n ∨ key? ks j = none) : Early (advB T X d A ks sec) j := by
  have one : ∀ l (k : Unit → Suite.QPrf.Adv (C.suite N) u (RR C N) (X.reg (regV T M)) (α × X.τ)),
      j ∈ l ∨ Early (k ()) j → Early (corruptAll l >>= k) j := fun l k h => by
    induction l with
    | nil => exact h.resolve_left (by simp)
    | cons a l ih =>
      refine early_query (k := fun _ => corruptAll l >>= k) ?_
      by_cases e : a = j
      exacts [.inl e, .inr (ih (h.imp_left fun m => (List.mem_cons.1 m).resolve_left (Ne.symm e)))]
  refine one _ _ ?_
  cases e : key? ks j with
  | none => exact .inl (by simp [failed, e])
  | some k =>
    obtain ⟨rest, a, -⟩ := h (shown ks) (by simp [shown, hl])
    have m : j.1 ∈ butOne u n := by simpa [butOne, e] using hj
    rw [a]
    refine .inr ?_
    generalize butOne u n = l at m
    clear a
    induction l generalizing rest with
    | nil => cases m
    | cons i l ih =>
      rw [List.mapM_cons, bind_assoc, extracted_corrupt hX]
      simp only [bind_assoc]
      by_cases hi : j.1 = i
      · subst hi
        rw [show pos u ks j = some j by simp [pos, e]]
        exact early_query (.inl rfl)
      · have m' := (List.mem_cons.1 m).resolve_left hi
        cases pos u ks i
        exacts [ih _ m', early_query (.inr (ih _ m'))]

end Sylvanite.Final.QPrf

