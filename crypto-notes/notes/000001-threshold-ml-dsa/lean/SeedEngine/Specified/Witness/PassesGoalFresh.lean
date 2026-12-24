import SeedEngine.Specified.Witness.PassesGoal
import SeedEngine.Specified.Witness.PassesFresh
import SeedEngine.Specified.Witness.PassesGoalFreshRuns
/-! # The batch on keys from a KEM passes in the ideal world of the whole engine -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming
open Setup.Setting (Serves Wire Hedging Derive idealWith freshOpens freshSimulator wiredSimulator Slot.host)
open GyreHelped.Links.Kem (seeds)
open Setup.Witness.Passing (sending)
open Setup.Proof (exists_fits)
open Setup.Proof.Stored (kept_iff lawWith_one)
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {W : P.Wiring} (D : Hedging W) {τ : P.Terms}
  {run : P.H → P.Id} (c₀ : W.κ.CT)

/-- Under the simulator for a KEM all holders store if all are honest. No decapsulation can fail here, since both ends of a ciphertext hold the
same mark. -/
theorem fresh_settles (hon : E.corrupt = ∅) (ok : P.Ok) (fit : T.fits τ) (inj : Set.InjOn run (P.holders τ)) {known} :
    Settles T F (freshOpens D) (freshSimulator D) known (fun j => run (T.same j))
      ((sending τ run c₀).via fun c => .ask (.inl c) .ret) := fun s hs u r hr => by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  obtain ⟨s, h₁, rfl⟩ := (PMF.mem_support_map_iff (·, fun _ => none) (wiredSimulator W).first s).1 hs
  obtain ⟨z, -, h₂⟩ := (PMF.mem_support_bind_iff (seeds W.κ Slot.host) _ s).1 h₁
  obtain rfl : s = (z, fun _ => none, (fun _ => .unused, fun _ => none), fun _ => none) := by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₂
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
    rfl
  rw [via_via, lawWith_via] at hr
  have e : (fun (c : Wire W) s => lawWith (Setup.Proof.Stored.low (freshOpens D) (freshSimulator D) u)
      ((Prog.ask (.inl c) .ret : Prog (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) c.Ans).via fun c => .ask (.inl c) .ret) s) =
      fun c s => Setup.Proof.Stored.low (freshOpens D) (freshSimulator D) u (.inl (.inl c)) s := by
    funext c s
    exact lawWith_one ..
  rw [e] at hr
  obtain ⟨g, hg⟩ := exists_fits r.2.1.1.2.2.1.2
  have b := ((Marked.low_follows u g D _).run _ _ r hr ⟨rfl, hg⟩).2
  obtain ⟨n, st⟩ := Marked.sending_stores _ hon' ok inj c₀ _ _ b
  refine ⟨n, τ, (r.2.2.named n).getD (Classical.arbitrary _), fit, fun j _ => ?_, fun _ i hi => absurd (hon ▸ hi) (notMem_empty i)⟩
  obtain ⟨o, m, k, v⟩ := st _ (mem j)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 v
  exact kept_iff.2 ⟨o, m, by rw [show r.2.2.named n = some v from hv], k⟩

/-- **The batch on keys from Algorithm 6 passes in the ideal world of the whole engine.** Let all holders be honest, and take the premises of the claims, any KEM,
any hashes and any functions under the keys. The run passes on the ideal step with the simulator for the KEM but for `δ`, and with the functionality of the
engine in place of the parties but for `δ` and the price. -/
theorem fresh_goal (hon : E.corrupt = ∅) (ok : P.Ok) {M : E.Program → E.Matching} {C} {s : Sizes} (h : Premises S X M C s) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (fit : T.fits τ) (inj : Set.InjOn run (P.holders τ)) (z) {δ : ℝ}
    (pos : 0 ≤ δ) (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal δ) :
    let A := Done p <$> freshRun T X p wrap D τ run c₀ z
    1 - δ ≤ (idealWith (freshOpens D) (freshSimulator D)).Pr (above T X I F A) ∧
    ∀ N n m, Counted A N n m → 1 - δ - price Y X s N n m ≤ goal T X I F (freshOpens D) (freshSimulator D) C M A :=
  ⟨step_passes h.setting (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1 fits no hw h.suffices'
      (fresh_settles T F D c₀ hon ok fit inj) pos small,
    fun _ _ _ => goal_ge h (fun _ _ => hon ▸ empty_subset _) fits no hw (fresh_settles T F D c₀ hon ok fit inj) pos small⟩

end SeedEngine.Specified.Witness
