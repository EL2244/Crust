import Sylvanite.Proof.Math.Quantum.Fit
import Sylvanite.Proof.Math.Quantum.ClaimSuites
import Sylvanite.Proof.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Final.LawsSim
/-! Claims under keys that have a witness. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Function (partialInv)
open Suite Seeding Quantum Scheme Bridge Claim
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop)

/-- The key is accepted and has no good witness. -/
noncomputable def badKey (pk : Bytes) : Comp (TQ C N) (TR C N) Bool := liftR do
  let some ck ← (C.seeding N).wValidate W (cut pk) | pure false
  pure (by classical exact decide (¬ ∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w))

/-- A program of `T` queries that names no bad key makes a claim that holds with probability at
most `ε T`. `f` parses the claim. -/
def ClaimFit (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg (TQ C N)) (B : (qrom (TR C N) M).Prog (Option Raw))
    (f : Raw → Option (Claim (C.suite N))) (T : ℕ),
    (∀ r c, f r = some c → partialInv W.pk (cut r.1) = some c.1) →
    B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T →
    Pr ((qrom (TR C N) M).run (B >>= fun c => Model.hon (badClaim (badKey W Good) c))) (· = true) = 0 →
    Pr ((qrom (TR C N) M).run (B >>= fun c =>
      Model.hon (liftR ((C.seeding N).lift (judge (S := C.suite N) Good (c.bind f)))))) (· = true) ≤ ε T

open Classical in
/-- `judge` for keys with a witness. -/
noncomputable def judgeFit {S : Suite} (Good : S.P.PkWit → Prop) : Option (Claim S) → S.M Bool
  | none => pure false
  | some c => do
    let some ck ← S.checkKey c.1.1 c.1.2 | pure false
    if ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Good w then unfit Good ck c.2.1 c.2.2 else pure false

section
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (KQ Z Bq)] [Fintype A] [Nonempty A]
  {M : Reg (KQ Z Bq)} {Fit : S.P.PkWit → Prop} {εpk : ℕ → ℝ≥0∞} {κ εx εT : ℝ≥0∞}

theorem judgeFit_le (hd : ∀ st ctx π, (S.pk.verify st ctx π).Det) (hs : S.H.Spread εx εT)
    (h1 : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ) (h2 : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) (Option (Claim S))} {T : ℕ}
    (hB : B.Cost (weight 1 fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun c => liftR (liftR (Z.lift (judgeFit Fit c))))) (· = true) ≤
      badErr κ εx εT (T + 3 + (3 + S.P.nMain)) := by
  classical
  refine judged_bad (Fit := Fit) hs h1 h2 hB
    (p := fun c => c.elim (.pure []) fun c => readChain c.1 c.2.1 (List.ofFn c.2.2))
    (fun c => by cases c; exacts [.pure _ _, readChain_qbound ..])
    (fun H c => c.elim [] fun c => chainOf H c.1 c.2.1 (List.ofFn c.2.2))
    (fun H c => by cases c <;> rfl) fun H c => ?_
  suffices ∃ b, (judgeFit Fit c).val (induced (ty H)) = some b ∧ (b = true → _) by
    obtain ⟨b, e, h⟩ := this
    exact ⟨b, by rw [eval_liftR]; exact eval_of_val ((val_lift ..).trans e), h⟩
  rcases c with _ | ⟨⟨pk, π⟩, t, xs⟩
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨o, ho, hk⟩ := val_checkKey hd H pk π
  simp only [judgeFit, val_bind, ho, Option.bind_some]
  rcases o with _ | ck
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨a, ha, hv, rfl⟩ := hk ck rfl
  simp only [unfit]
  split_ifs with hw
  swap
  · exact ⟨false, rfl, by simp⟩
  simp only [val_bind, val_hash, Option.bind_some]
  split
  swap
  · exact ⟨false, rfl, by simp⟩
  rename_i h hh
  rw [val_bind, val_forFin (v := fun i => S.H.toX (induced (ty H) (.inl (.h1 _ t (xs i))))) fun _ => rfl]
  refine ⟨_, rfl, fun e => ⟨by simp [chainOf, add_comm, add_left_comm], ?_⟩⟩
  obtain ⟨i, hi⟩ := of_decide_eq_true e
  exact bad_of_zero (k := (pk, π)) (List.mem_ofFn.2 ⟨i, rfl⟩)
    ⟨h, hh, by simpa only [Claim.keyAt, ha, Option.getD_some] using hi⟩
end

theorem claimFit {εx εT} (hd : ∀ st ctx π, (N.pk.verify st ctx π).Det)
    (hs : (C.suite N).H.Spread εx εT) : ClaimFit W Good fun T =>
      badErr (Fintype.card Digest : ℝ≥0∞)⁻¹ εx εT (T + 3 + (3 + P.nMain)) := fun M B f T hf hB h0 => by
  classical
  have a := judgeFit_le (Z := C.seeding N) (Fit := Good) hd hs le_rfl le_rfl
    (cost_weight (B := (·.bind f) <$> B) (hB.map _))
  erw [bind_map_left] at a
  refine ((Model.Pointwise.qrom _ M).pr_le_add (ε := 0) fun H _ τ e t => ?_).trans
    ((add_le_add (add_le_add h0.le a) le_rfl).trans (by rw [zero_add, add_zero]; rfl))
  erw [Model.at_run_bind_hon, Model.at_run_bind_hon, Model.at_run_bind_hon]
  simp only [pr_bind_ex, add_zero, ← ex_add]
  refine ex_mono _ fun c _ => ?_
  rcases hc : c.bind f with _ | ⟨⟨pk, π⟩, t, xs⟩
  · exact le_add_left le_rfl
  obtain ⟨r, rfl, hr⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨o, ho, -⟩ := val_checkKey (Z := C.seeding N) hd H pk π
  have g : ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval (ty H) = PMF.pure o :=
    eval_of_val ((val_lift ..).trans ho)
  simp only [badClaim, badKey, Option.elim_some, eval_liftR, wValidate, hf r _ hr, judge, judgeFit,
    Seeding.lift, subst_bind, eval_bind]
  erw [g]
  simp only [PMF.pure_bind]
  rcases o with _ | ck
  · exact le_add_left le_rfl
  by_cases hw : ∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w
  · exact le_add_left (by dsimp only; erw [if_pos hw])
  · exact le_add_right ((Privacy.Pr_le_one _ _).trans (by simp [hw]))

theorem claimFit_closed (hd : ∀ st ctx π, (N.pk.verify st ctx π).Det) (hp : 2 ^ num(fpBits) ≤ P.p) :
    ClaimFit W Good fun T => 9 * (T + 6 + P.nMain : ℕ) ^ 3 / 2 ^ num(digestBits) := fun M B f T a b c =>
  (claimFit W Good hd C.spread M B f T a b c).trans
    ((badErr_le hp _).trans_eq (by rw [show T + 3 + (3 + P.nMain) = T + 6 + P.nMain by omega]))

theorem Scheme.Free.track {Q R Leak w} {S : Scheme Q R Leak} (h : S.Free w) {test}
    (ht : ∀ k t xs, Cost w (test k t xs) 0) (q s) : (S.track test q s).Cost w 0 := by
  have f : ∀ q s, (S.fullOnly q s).Cost w 0 := by
    rintro ((_ | _) | _ | _) s
    exacts [h.clients ⊤ (.load (.full ..)) s, .pure _ _, h.clients ⊤ (.start ..) s,
      h.clients ⊤ (.finish ..) s]
  rcases q with l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (f _ _).map _
  · refine Cost.bind0 ?_ fun _ => (f _ _).map _
    cases s.1.keys[k]?.bind id
    exacts [.pure _ _, ht ..]
  · exact (f _ _).map _

/-- A claimant whose clients ask no string is as fit against independent oracles. -/
theorem fits_apart (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M : Reg Bytes}
    {Leak α St} {S : Scheme (TQ C N) (TR C N) Leak} {A : Env (qromT β M) Leak α}
    (h : S.Fits (badKey W Good) A) {b f test}
    (free : ∀ q s, ((S.sessions (St := St) b f).track test q s).Cost wStr 0) :
    Pr ((qromI β M).run ((S.sessions b f).claimant test (viaAdv (apart β) β.lower A) >>= fun c =>
      Model.hon (badClaim (badKey W Good) c))) (· = true) = 0 := by
  have := via_serve (raises_bridge β) free (j := fun o => badClaim (badKey W Good) o.2.2.2)
    (fun o => by unfold badClaim; cases o.2.2.2; exacts [.pure _ _, free_liftR _]) A ({}, [], none)
  have h := h St b f test
  rw [claimant, bind_map_left] at h ⊢
  rwa [← this]

variable {T : Setting C N} {Leak} {Y : Parties C N Leak} {H}

/-- Generated keys are not bad. -/
theorem Setting.generated_fit (hY : T.Plain Y) (hL : T.Lens) (k)
    (h : (typed T.W Y T.Good).Generated H k) : Gives H (badKey T.W T.Good k.2) false := by
  obtain ⟨s, -, l, h⟩ := h
  obtain ⟨seed, a, hk, e⟩ := Setting.of_keyGen hY h
  have f := Seeding.keyFacts T.supported hk
  have ex : ∃ w : P.PkWit, w.Encrypts k.1.1.full ∧ T.Good w :=
    ⟨_, by rw [ServerKey.full, f.mat]; exact encrypts_pub _ _, T.determined.cert _ f.cert⟩
  simp only [Gives, badKey, e, eval_zf, eval_bind, T.wValidate_keyGen hL hk, PMF.pure_bind]
  simp [ex]

end Sylvanite.Final
