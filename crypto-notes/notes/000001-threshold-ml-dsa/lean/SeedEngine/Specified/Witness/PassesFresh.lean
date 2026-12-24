import SeedEngine.Specified.Witness.PassesAbove
import SeedEngine.Setup.Witness.FreshRun
/-! # An honest batch passes on keys from an honest run of the set-up -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming
open SeedEngine.Setting (Has)
open Setup.Setting (Serves Look Wire Hedging Derive reorder hedged unhedged layer onBytes)
open Setup.Witness.Passing (sending shown look_still stored_agree sending_kept le_wired sending_calls)
open Setup.Witness.Served (le_hedged)
open Setup.Proof Setup.Proof.Stored Setup.Proof.Net
open Setup.Proof.Feed (value)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {W : P.Wiring} (D : Hedging W) (τ : P.Terms)
  (run : P.H → P.Id) (c₀ : W.κ.CT)

variable (X p wrap) in
/-- The whole run: an honest coordinator relays the set-up, all holders admit their runs, and the honest batch follows. -/
def freshRun (z : E.H → P.Dg → Y.Beside) : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) (Outcome E) :=
  jointRun X p wrap ((sending τ run c₀).via fun c => .ask (.inl c) .ret) (fun _ => Classical.arbitrary _) (fun j => run (T.same j)) z

/-- The run calls none of the hashes of the set-up. -/
theorem freshRun_calls (hP : p.prog.Shape X) (z) :
    (freshRun T X p wrap D τ run c₀ z).Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) 0 := by
  refine (jointRun_count (a₀ := 1 * 0) (a := 0) (b := 0) (m := 0) hP ?_
    (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (.inl rfl)).mono (by simp)
  rw [via_via]
  refine .via (fun c => ?_) sending_calls
  cases c <;> exact ⟨le_rfl, fun _ => trivial⟩

variable {τ run} in
/-- **An honest batch passes in the specified engine on keys from Algorithm 6.** Let all holders be honest, and take any KEM, hashes and functions under
the keys. Failures of decapsulation and two runs that draw the same fresh bytes add a term each. -/
theorem fresh_passes (hon : E.corrupt = ∅) (ok' : P.Ok) {N : E.Matching} (ok : E.Ok) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) (fit : T.fits τ) (inj : Set.InjOn run (P.holders τ))
    (z) {δ : ℝ} (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal η) ≤ .ofReal δ) :
    1 - Fintype.card P.Slot * W.κ.failure - δ - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤
      hedged D ((above T X I F (Done p <$> freshRun T X p wrap D τ run c₀ z)).via (reorder D)) := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  refine le_trans (sub_le_sub_right (le_wired pos fun s hash right => le_trans ?_ small) _) (le_hedged D _
    (Freshly.reorder_calls D (o := Sum.isRight) ?_ (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  swap
  · refine calls_aside ((inner_calls T F Sum.isRight false (Prog.Calls.map ((freshRun_calls T D τ run c₀ good.shape z).of_le ?_)) _).of_le ?_)
    · rintro (((_ | _) | _) | _ | _ | _ | _ | _) h <;> first | rfl | cases h
    · rintro ((_ | _) | _) h <;> exact h
  let H := Common.under (ev s hash) (layer (onBytes fun k => (s.keys k).1))
  let H' := fun c u => lawWith (Common.under H (keeps (Derive.law D))) (reorder D c) u
  have low (c : Wire W) (Tb u) : H' (.inl (.inl c)) (Tb, u) = (H (.inl c) u).map fun r => (r.1, Tb, r.2) :=
    (lawWith_one ..).trans (under_keeps_inl ..)
  have look (Tb u) (c : P.Look) : H' (.inr c) (Tb, u) = .pure (shown W u.2 c, Tb, u) :=
    (lawWith_one ..).trans ((under_keeps_inl ..).trans ((congrArg _ (look_still s hash _ u c)).trans (PMF.pure_map ..)))
  rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via, above_map, mean_lawWith_map]
  refine above_passes (h := H') T F ok good fits no hw hη fun r hr => ?_
  have e : lawWith H' (((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl c) .ret)
      (fun _ => none, fun _ => none, Setup.Proof.blank P P.K) = (lawWith H ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
        (fun _ => none, Setup.Proof.blank P P.K)).map fun r => (r.1, fun _ => none, r.2) := by
    rw [via_via, lawWith_via, lawWith_via]
    exact (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
      rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ hr)
  obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok' hon' inj right r' hr'
  refine ⟨shown W r'.2.2, P.hashName (naming τ y), fun l => if c : ∃ j, Has j (S.short.keyOf l) then
      value T F (shown W r'.2.2) c.choose (run (T.same c.choose)) l else Classical.arbitrary _, look _ r'.2,
    fun j _ => ⟨_, by simp only [Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩,
    fun j _ w has => ?_, fun j hj => absurd (hon ▸ hj) (notMem_empty j)⟩
  have c : ∃ j, Has j (S.short.keyOf (.inl w)) := ⟨j, has⟩
  simp only [dif_pos c]
  exact stored_agree hash T F ok' fit st (.inl w) _ _ has c.choose_spec

end SeedEngine.Specified.Witness
