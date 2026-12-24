import Sylvanite.Proof.Math.Uc.Ghost
import Sylvanite.Proof.Math.Uc.Fixed
/-! From the renamed world to the audited one, and the count of altered responses. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Comp.Leaves
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type} {p : α → Prop}

theorem then' {q : β → Prop} {c : Comp Q R β} (hc : Leaves q c) {k : β → Comp Q R α}
    (h : ∀ b, q b → Leaves p (k b)) : Leaves p (c >>= k) := by
  induction hc with
  | pure a => exact h _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem of_sim {c : Comp Q R α} (hc : Leaves p c) (h : ∀ q, σ → Comp Q' R' (R q × σ)) (s : σ) :
    Leaves (fun o => p o.1) (c.sim h s) := by
  induction hc generalizing s with
  | pure a => exact .pure a
  | query _ ih => exact bind _ fun o => ih _ _
  | sample _ ih => exact .sample fun r => ih r s

theorem of_subst {c : Comp Q R α} (hc : Leaves p c) (h : ∀ q, Comp Q' R' (R q)) :
    Leaves p (c.subst h) := by
  induction hc with
  | pure a => exact .pure a
  | query _ ih => exact bind _ ih
  | sample _ ih => exact .sample ih

/-- A state invariant indexed by the weight spent so far. -/
theorem sim_count {w : Q → ℕ} {h : ∀ q, σ → Comp Q' R' (R q × σ)} (I : ℕ → σ → Prop)
    (mono : ∀ k n s, I k s → I (k + n) s)
    (step : ∀ q k s, I k s → Leaves (fun o => I (k + w q) o.2) (h q s))
    {c : Comp Q R α} {n} (hc : c.Cost w n) {k s} (hs : I k s) :
    Leaves (fun o => I (k + n) o.2) (c.sim h s) := by
  induction hc generalizing k s with
  | pure a n => exact .pure (mono _ _ _ hs)
  | query q _ n _ ih => exact (step q k s hs).then' fun o ho => Nat.add_assoc .. ▸ ih o.1 ho
  | sample _ _ n _ ih => exact .sample fun r => ih r hs
end Comp.Leaves

namespace Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ} {v : Bool} {lim : ℕ∞} {α : Type}
  {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF m n : ℕ}

omit [DecidableEq Q] [Fintype A] [Nonempty A] in
theorem fst_traced {N β} (c : RProg Q N A β) : Prod.fst <$> traced c = c := by
  unfold traced
  generalize ([] : List (RQ Q N)) = u
  induction c generalizing u with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext fun a => ih a _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a _)

theorem audited_fst : (audited U bytes lim n m Z).map Prod.fst =
    (Rom Q A).run (hon (inside U bytes lim n m Z)) := by
  rw [audited, rom_run_hon, rom_run_hon, run_bind, PMF.map_comp, PMF.map_bind, PMF.map]
  congr 1; funext o
  rw [run_map, PMF.map_comp]
  exact PMF.map_const ..

theorem g2_audited :
    Pr ((Rom Q A).run (hon ((traced (g2 U bytes lim n m Z)).subst RQ.semA)))
      (fun x => x.1.1.short.isSome ∧ ¬ Clash x.2) ≤
      Pr (audited U bytes lim n m Z) fun x => x.1.1.short.isSome := by
  have : ∀ q : Q ⊕ Name Q F, Fintype (SumR (fun _ => A) (fun _ => O) q) := by
    rintro (q | q) <;> infer_instance
  have : ∀ q : Q ⊕ Name Q F, Nonempty (SumR (fun _ => A) (fun _ => O) q) := by
    rintro (q | q) <;> infer_instance
  have a := (rename P.split (g2 U bytes lim n m Z)).1.pr_le
    (E := fun x => x.1.1.short.isSome ∧ ¬ Clash x.2) (E' := fun x => x.1.1.short.isSome)
    fun a b e x => e.resolve_left x.2 ▸ x.1
  refine a.trans (le_of_eq ?_)
  have b := congrArg (Pr · fun x => x.1.short.isSome = true)
    (audited_fst (U := U) (bytes := bytes) (lim := lim) (n := n) (m := m) (Z := Z))
  rw [inside, ← rom_inside, ← fst_traced (g2 ..), subst_map, hon_map, run_map'] at b
  simpa [Pr, PMF.toOuterMeasure_map_apply] using b.symm

omit [Fintype O] [Nonempty O] in
theorem mauled_le (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
    (hZ : Bound Z qH u qU qE qV qL qS qF) : ∀ x ∈ (hybA U bytes v lim Z).support,
    x.1.1.2.mauled ≤ qF ∧ (v → ¬ x.1.1.2.flags.dev → x.1.1.2.mauled = 0) := by
  have key : Leaves (fun o => o.2.mauled ≤ 0 + qF ∧ (v → ¬ o.2.flags.dev → o.2.mauled = 0))
      (hyb U bytes v lim Z) := by
    refine Leaves.sim_count (fun k (s : Hyb C) => s.mauled ≤ k ∧ (v → ¬ s.flags.dev → s.mauled = 0))
      (fun k n s e => ⟨e.1.trans le_self_add, e.2⟩) ?_ hZ.finish ⟨le_rfl, fun _ _ => rfl⟩
    rintro ((e | q) | q) k s hs
    · exact e.elim
    · unfold hybHash
      dsimp only
      split
      · refine .bind _ fun ⟨i, k⟩ => ?_
        dsimp only
        split
        · refine .bind _ fun c => ?_
          split
          · split
            · refine .map _ fun _ => ?_
              dsimp only
              split
              · exact hs
              split <;> exact hs
            · exact .map _ fun _ => hs
          · exact .map _ fun _ => hs
        · exact .map _ fun _ => hs
      · exact .map _ fun _ => hs
    have val : ∀ sk i t x, Leaves (fun o => o.2.mauled ≤ k ∧ (v → ¬ o.2.flags.dev → o.2.mauled = 0))
        (hybValue (P := P) bytes sk i t x s) := fun _ _ _ _ =>
      .bind _ fun _ => .bind _ fun _ => .pure hs
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hybCall]
    · exact .map _ fun _ => hs
    · exact .map _ fun _ => hs
    · exact .map _ fun _ => by dsimp only; split <;> exact hs
    · exact .map _ fun _ => hs
    · exact .map _ fun r => by rcases r with ⟨_, _ | _⟩ <;> exact hs
    · refine .bind _ fun _ => ?_
      split
      · exact (val ..).map' fun _ e => e
      · exact .pure hs
    · refine .bind _ fun _ => ?_
      split
      · exact (val ..).then' fun _ e => .map _ fun _ => e
      · exact .pure hs
    · exact .map _ fun _ => hs
    · split
      · exact .pure hs
      · exact .map _ fun _ => hs
    · have hs' : s.mauled ≤ k + 1 ∧ (v → ¬ s.flags.dev → s.mauled = 0) := ⟨hs.1.trans le_self_add, hs.2⟩
      split
      · split
        · exact .pure hs'
        refine .bind _ fun ⟨⟨l, d⟩, st⟩ => ?_
        dsimp only
        split
        · refine .bind _ fun _ => .pure ⟨?_, fun hv hd => ?_⟩
          · exact Nat.add_le_add hs.1 (by split <;> simp [Cli.wFinish])
          · dsimp only at hd ⊢
            rw [hs.2 hv fun e => hd (.inl e), if_neg]
            rintro ⟨-, a, ha, e⟩
            exact hd (.inr ⟨hv, a, ha, fun e' => e ((h.static.dev_one a).2 e')⟩)
        · exact .pure hs'
      · exact .pure hs'
  intro x hx
  rw [hybA, rom_run_hon] at hx
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  simpa using (((key.of_sim _ _).of_sim _ _).of_subst _).run _ _ o ho

end Final.Uc
end Sylvanite
