import Sylvanite.Proof.Math.Quantum.PrfExec
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Quantum.PrfSim
import Sylvanite.Proof.Math.Quantum.PrfTape
/-! Programs of the R4 simulator that the limited random function never refuses. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}

noncomputable abbrev tsch := typed T.W (attempts T.W) T.Good

theorem enc_inj : Injective (enc T (u := u)) := fun p p' h => by
  simp only [enc, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (T.W_ok.tag h.2.1) (T.W_ok.input h.2.2))

/-- The table of the random function. -/
noncomputable def tape (Z : Outs (C.suite N) u) : Table := tapeLog (enc T) encD Z Finset.univ.toList

theorem tape_get (Z : Outs (C.suite N) u) (p) : (tape T Z).get (enc T p) = some (encD (Z p)) :=
  tapeLog_get (enc_inj T) _ _ (by simp)

/-- The outputs that the game with stand-ins sees. -/
noncomputable def mixZ (ks : List (Made C N)) (Z zo : Outs (C.suite N) u) : Outs (C.suite N) u :=
  fun p => if (key? ks p.1).isSome then Z p else zo p

/-- The point is given, and `f` becomes `f'`. -/
def Grants (b : Book) (p : Triple) (f f' : Fn) : Prop :=
  (tsch T).limitedO (M' := rom (Q₂ C N) (R₂ C N)) b p f = (some ·, f') <$> Scheme.readFn p

variable {M : Reg (Q₂ C N)} (ks : List (Made C N)) (Z zo : Outs (C.suite N) u)
  (H : ∀ q, R₂ C N q) (b : Book) (cs : List ℕ) {α β : Type}

/-- On `H`, the program reads outputs only where they are given, and ends in `Φ`. -/
def Fine : SP u (RR C N) M α → Fn → (α → Fn → Prop) → Prop
  | .pure a, f, Φ => Φ a f
  | .sample _ k, f, Φ => ∀ x, Fine (k x) f Φ
  | .query (.inl (.act _)) k, f, Φ => ∀ r, Fine (k r) f Φ
  | .query (.inl (.query q)) k, f, Φ =>
      (∀ w p, q.at' w = some (.inr p) → (key? ks p.1).isSome → p.1.1 ∈ cs) ∧ Fine (k ()) f Φ
  | .query (.inr (.inl (.inl q))) k, f, Φ => Fine (k (H q)) f Φ
  | .query (.inr (.inl (.inr p))) k, f, Φ => ∃ f',
      (if (key? ks p.1).isSome then Grants T b (enc T p) f f' else f' = f) ∧
      Fine (k (some (mixZ ks Z zo p))) f' Φ
  | .query (.inr (.inr _)) _, _, _ => False

variable {T ks Z zo H b cs}

theorem Fine.bind {c : SP u (RR C N) M α} {k : α → SP u (RR C N) M β} {f Φ}
    (h : Fine T ks Z zo H b cs c f fun a f' => Fine T ks Z zo H b cs (k a) f' Φ) :
    Fine T ks Z zo H b cs (c >>= k) f Φ := by
  induction c generalizing f with
  | pure a => exact h
  | sample p k ih => exact fun x => ih x (h x)
  | query x k ih =>
    rcases x with (I | q) | (q | p) | p
    · exact fun r => ih r (h r)
    · exact ⟨h.1, ih _ h.2⟩
    · exact ih _ h
    · exact h.imp fun _ h => ⟨h.1, ih _ h.2⟩
    · exact h

theorem Fine.mono {c : SP u (RR C N) M α} {f} {Φ Φ' : α → Fn → Prop}
    (h : Fine T ks Z zo H b cs c f Φ) (hΦ : ∀ a f, Φ a f → Φ' a f) : Fine T ks Z zo H b cs c f Φ' := by
  induction c generalizing f with
  | pure a => exact hΦ _ _ h
  | sample p k ih => exact fun x => ih x (h x)
  | query x k ih =>
    rcases x with (I | q) | (q | p) | p
    · exact fun r => ih r (h r)
    · exact ⟨h.1, ih _ h.2⟩
    · exact ih _ h
    · exact h.imp fun _ h => ⟨h.1, ih _ h.2⟩
    · exact h

theorem Fine.map {c : SP u (RR C N) M α} {g : α → β} {f Φ}
    (h : Fine T ks Z zo H b cs c f fun a => Φ (g a)) : Fine T ks Z zo H b cs (g <$> c) f Φ :=
  Fine.bind h

variable (Z H) in
/-- The handler of `run4`. -/
noncomputable abbrev h4 (M : Reg (Q₂ C N)) := stepAt (M := reg₂ u M)
  (fun _ => joinH H (some ∘ Z)) fun y (t : Unit) => PMF.pure (ans Z H y, t)

theorem Fine.lift (hc : ∀ i ∈ cs, i ∈ b.corrupt) {c : SP u (RR C N) M α} {f Φ}
    (h : Fine T ks Z zo H b cs c f Φ) (ψ) :
    Lift (fun o o' => o'.1.1 = (o.1, o.2.1) ∧ o'.2 = tape T Z ∧ Φ o.1 o'.1.2) 0
      (c.run (h4 (mixZ ks Z zo) H _) (ψ, ()))
      (runI (tsch T) (reg₅ T u M) H b cs (c.subst (route T ks zo)) ψ f (tape T Z)) := by
  induction c generalizing f ψ with
  | pure a => exact .pure ⟨rfl, rfl, h⟩
  | sample p k ih =>
    refine Lift.mono (ε := 0) ?_ (fun _ _ h => h) le_rfl
    erw [runI_bind (c := coin p), runI_coin, PMF.bind_map]
    exact .bind_same _ fun x _ => ih x (h x) ψ
  | query x k ih =>
    erw [runI_bind (c := route T ks zo x)]
    rcases x with (I | q) | (q | p) | p
    · erw [runI_act, PMF.bind_map]
      simp only [run_query, stepAt, opAt, PMF.bind_map]
      exact .bind_same _ fun x _ => ih x.1 (h x.1) x.2
    · erw [runI_query _ _ _ hc, PMF.pure_bind]
      · simp only [run_query, stepAt, opAt, PMF.pure_map, PMF.pure_bind]
        have e : (routeQ T ks zo q).σ (visible H cs (tape T Z)) = q.σ (joinH H (some ∘ mixZ ks Z zo)) :=
          Equiv.ext fun w => q.reads _ _ w fun c hc => by
            rcases c with c | p
            · rfl
            · by_cases k : (key? ks p.1).isSome
              · have := h.1 w p hc k
                simp only [pull, k, if_true, visible, joinH, Function.comp, mixZ]
                erw [if_pos this, tape_get]
                exact partialInv_left encD_injective _
              · simp only [pull, k, joinH, Function.comp, mixZ]; rfl
        erw [e]
        exact ih _ h.2 _
      · intro p hp
        simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
          false_or, Sum.inr.injEq] at hp
        obtain ⟨p, -, rfl⟩ := hp
        rw [tape_get]; simp
    · erw [runI_hash, PMF.pure_bind]
      simp only [run_query, stepAt, PMF.pure_map, PMF.pure_bind]
      exact ih _ h _
    · obtain ⟨f', hf, h⟩ := h
      simp only [run_query, stepAt, PMF.pure_map, PMF.pure_bind]
      by_cases k : (key? ks p.1).isSome
      · rw [if_pos k] at hf
        simp only [route, k, if_true]
        erw [runI_map, runI_fn _ _ _ _ (tape_get T Z p) hf, PMF.pure_map, PMF.pure_bind]
        have e : (some (encD (Z p))).bind (partialInv encD) = some (mixZ ks Z zo p) := by
          simp only [mixZ, k, if_true]; exact partialInv_left encD_injective _
        erw [e]
        exact ih _ h _
      · rw [if_neg k] at hf
        subst hf
        simp only [route, k]
        erw [runI_pure, PMF.pure_bind]
        have e : zo p = mixZ ks Z zo p := (if_neg k).symm
        erw [e]
        exact ih _ h _
    · exact h.elim

end Sylvanite.Final.QPrf
