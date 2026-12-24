import SeedEngine.Setup.Witness.Passes
import SeedEngine.Setup.Proof.Whole
import SeedEngine.Keyed.Proof.Top
import SeedEngine.Proof.HonestIdeal
import SeedEngine.Witness.ProgramGroup
/-! # The honest run from the KEM on meets the premises of the claim on the whole protocol, at the sizes in use -/
noncomputable section
namespace SeedEngine.Setup.Witness.Passing
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting Serving
open GyreHelped.Links (Key)
open scoped ENNReal

section Counts
variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {K : E.Keying} {P : Setting} {W : P.Wiring} {τ : P.Terms}
  {run : P.H → P.Id} {c₀ : W.κ.CT} {T : Serves E K P} {i : E.H} {p : E.Plan}

omit [E.Chosen] in
theorem admit_calls {B : Type} {RB : B → Type} {o} (h : ∀ j m, o (.inr (.admit j m)) = false) (r : E.H → P.Id) :
    ∀ l, (admitEach (K := K) (B := B) (RB := RB) r l).Calls o 0
  | [] => trivial
  | j :: l => Prog.Calls.bind (b := 0) (.call_zero (h j _) 0) fun _ => admit_calls h r l

theorem sending_calls : (sending τ run c₀).Calls (fun c => Wire.isHash (.inl c)) 0 := by
  have k {β : Type} (f : P.H → Prog (Wire W) Wire.Ans (Option β)) (h : ∀ j, (f j).Calls (fun c => Wire.isHash (.inl c)) 0) :
      (atHolders τ f).Calls (fun c => Wire.isHash (.inl c)) 0 :=
    (Prog.Calls.each (a := 0) fun _ => Prog.Calls.ite (h _) (Prog.Calls.pure _ _)).map
  have a (c : Wire W) (h : Wire.isHash (.inl c) = false) :
      (.ask c .ret : Prog (Wire W) Wire.Ans _).Calls (fun c => Wire.isHash (.inl c)) 0 := Prog.Calls.call_zero (x := c) h 0
  exact (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => (a _ rfl).map).bind (b := 0) fun _ => trivial

/-- The run keeps to the counts of its batch with one more call, has one name, and does not call the hash for pair keys. -/
theorem counted (hP : p.prog.Shape X) :
    Setup.Setting.Counted (honestRun X τ run c₀ T i p) ⟨p.calls + 1, p.calls + 1, p.calls + 1, p.calls + 1, 1⟩ (p.calls + 1) ∧
      (honestRun X τ run c₀ T i p).Calls (Sum.elim Wire.isHash fun _ => false) 0 := by
  have pre (o : E.Call → Bool) : ((sending τ run c₀).via fun c => .ask (.inl (.inl c)) .ret : Joint K P (Wire W) Wire.Ans Unit).Calls
      (Top.mark o) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ 0)
  have all (o : E.Call → Bool) : (honestRun X τ run c₀ T i p).Calls (Top.mark o) (p.calls + 1) := by
    refine .bind_le (b := 1 + (0 + 1 * p.calls)) (pre o) (fun _ => .bind (.call_one _) fun _ =>
      .bind (admit_calls (fun _ _ => rfl) _ _) fun _ => .map (.via (o := o) (fun c => ?_) (SeedEngine.Proof.Honest.run_calls hP))) (by omega)
    rw [one_mul]
    exact .call _
  have ho : ∀ c r, (Top.taken (K := K) (P := P) (B := Wire W) (RB := Wire.Ans) c r).isSome →
      Top.mark SeedEngine.Setting.Call.starts c := by
    rintro (c | c | _ | _) r h
    · cases h
    · cases c <;> first | rfl | exact absurd h (by simp [Top.taken, SeedEngine.Setting.Call.taken])
    all_goals cases h
  refine ⟨⟨⟨all _, all _, all _, all _, ?_⟩, all _⟩, ?_⟩
  · refine .bind ho (pre _) fun _ => .bind ho (.call_zero rfl _) fun _ => .bind ho (admit_calls (fun _ _ => rfl) _ _) fun _ => ?_
    refine Proof.Gated.few_map _ (Keyed.Proof.few_via (fun c => .inr ?_) SeedEngine.Proof.Honest.run_names)
    exact ⟨.inr (.run c), id, rfl, fun _ => rfl⟩
  · refine .bind_le (a := 1 * 0) (b := 0 + (0 + 0 * 0)) (.via (fun c => ?_) sending_calls) (fun _ => .bind (.call_zero rfl _) fun _ =>
      .bind (admit_calls (fun _ _ => rfl) _ _) fun _ => .map (.via (o := fun _ => false) (fun c => .call_zero rfl _) (.none _ 0))) le_rfl
    rw [one_mul]
    exact .call _
end Counts

open SeedEngine.Witness (Names)
open SeedEngine.Witness.Group (G program parse group_ok names)
open Keyed.Witness (bitKeying bits_meet)

theorem node_le {Z : SeedEngine.Witness.Sizes} {n : Names} {P : (Z.setting n).Program} {X} (h : P.Shape X) : P.nodeChance ≤ .ofReal (1 / 2 ^ 243) := by
  have each (c : (Z.setting n).Rg) : ((P.blocks c).length : ℝ≥0∞) * (15 / residues ((Z.setting n).ring c).Λ) ≤ 6 * (15 / 2 ^ 252) := by
    have a : ((P.blocks c).length : ℝ≥0∞) ≤ 6 := by exact_mod_cast (h.blocks c).1
    have b : (2 ^ 252 : ℝ≥0∞) ≤ residues ((Z.setting n).ring c).Λ := by exact_mod_cast (Z.setting_sizes n).2.2.2.2.2 c
    gcongr
  have three : (univ : Finset (Z.setting n).Rg) = {.two, .odd (), .more ()} := by ext c; cases c <;> simp
  rw [SeedEngine.Setting.Program.nodeChance, three, sum_insert (by simp), sum_pair (by simp)]
  refine (add_le_add (each _) (add_le_add (each _) (each _))).trans ?_
  have e : (6 * (15 / 2 ^ 252) : ℝ≥0∞) = .ofReal (90 / 2 ^ 252) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc]; norm_num
  rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable (Z : SeedEngine.Witness.Sizes)

/-- The plan for the program that keeps eleven products. -/
def plan : (G Z).Plan where
  prog := program Z
  known := Classical.arbitrary _
  lasting _ l := l.elim
  priv _ := ()
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := 0

/-- Its profile. -/
abbrev rules : (G Z).Profile := SeedEngine.Witness.Sizes.profile (n := names Z.N) (parse Z) Z.N

theorem plan_fits : (plan Z).Fits (rules Z) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

theorem not_refused (t a) : ¬ (plan Z).Refused t a := by
  rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
  exacts [k trivial, Finset.not_nonempty_empty k]

variable (h₁ h₂ h₃)

/-- The set-up with keys of 32 bytes, digests of 64 bytes and any three hashes. -/
abbrev setup : Setting := under (G Z) (bitKeying (G Z)) (0 : Fin Z.N) Key h₁ h₂ h₃
/-- It serves the engine. -/
def serving : Serves (G Z) (bitKeying (G Z)) (setup Z h₁ h₂ h₃) :=
  serves (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]))

/-- **At the sizes in use the run meets the premises of the claim on the whole protocol, and the batch passes.** Take up to 255 honest holders, the
program that keeps eleven products and checks them by folds, streams of bits, and any KEM, hashes and keyed functions. All targets get a result
in the real world but for `N²` failures of decapsulation and `2⁻²⁴³`. -/
theorem group_passes (hon : Z.corrupt = ∅) (W : (setup Z h₁ h₂ h₃).Wiring) (F) (c₀ : W.κ.CT) :
    let A := honestRun (rules Z) () id c₀ (serving Z h₁ h₂ h₃) (0 : Fin Z.N) (plan Z)
    (setup Z h₁ h₂ h₃).Ok ∧ (∃ M, Premises (bitKeying (G Z)) (rules Z) {(G Z).plus} M (2 ^ 252) 1 1 (1 / 2 ^ 300)) ∧
      (∃ N m, Setup.Setting.Counted A N m) ∧ A.Calls (Sum.elim Wire.isHash fun _ => false) 0 ∧
      1 - Z.N ^ 2 * W.κ.failure - 1 / 2 ^ 243 ≤ wired (above (serving Z h₁ h₂ h₃) (rules Z) F A) := by
  obtain ⟨ok, M, hM⟩ := group_ok Z
  have good := (hM.good 0 _ rfl).1
  have ok' : (setup Z h₁ h₂ h₃).Ok :=
    under_ok (by have := Z.one; have := Z.many; rw [Fintype.card_fin]; show Z.f + 2 ≤ _; omega) fun _ h => (notMem_empty _ h).elim
  refine ⟨ok', ⟨M, ok, hM, Nat.one_le_two_pow, fun c _ => (Z.setting_sizes _).2.2.2.2.2 c, .inl rfl, (bits_meet ..).1,
    mem_singleton_self _, fun U hU => by rw [mem_singleton.1 hU]; exact ok.within⟩, ⟨_, _, (counted good.shape).1⟩,
    (counted good.shape).2, le_trans ?_ (wired_passes c₀ _ F hon ok ok' (Keyed.Proof.shaped_of_ok hM) _ (plan Z) good (plan_fits Z)
      (not_refused Z) (program Z) (fun _ _ _ => rfl) trivial (fun _ _ _ _ => id) _ (by positivity) (node_le good.shape))⟩
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  have c : Fintype.card (setup Z h₁ h₂ h₃).Slot ≤ Z.N ^ 2 := by
    rw [Fintype.card_prod, sq]
    exact Nat.mul_le_mul (Fintype.card_fin _).le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
  have c' : (Fintype.card (setup Z h₁ h₂ h₃).Slot : ℝ) ≤ Z.N ^ 2 := by exact_mod_cast c
  gcongr

/-- Twenty-five honest holders with `f = 12`. -/
def honest25 : SeedEngine.Witness.Sizes :=
  ⟨25, 12, by decide, by decide, by decide, ∅, ⟨univ.filter (·.val < 12), by decide⟩, empty_subset _⟩

/-- **On 25 honest holders and a toy KEM that never fails** the batch passes but for `2⁻²⁴³`. -/
theorem toy_passes (h₁ h₂ h₃ F F') : 1 - 1 / 2 ^ 243 ≤ wired (above (serving honest25 h₁ h₂ h₃) (rules honest25) F
    (honestRun (W := toy _ F') (rules honest25) () id (0 : Key) (serving honest25 h₁ h₂ h₃) (0 : Fin honest25.N) (plan honest25))) := by
  have := (group_passes honest25 h₁ h₂ h₃ rfl (toy _ F') F (0 : Key)).2.2.2.2
  rwa [show (toy (setup honest25 h₁ h₂ h₃) F').κ.failure = 0 from toy_failure, mul_zero, sub_zero] at this

end SeedEngine.Setup.Witness.Passing
