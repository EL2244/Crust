import Sponge.SignerRed
import Sponge.SignerJudge
import Sponge.SpendRun
import Sponge.Value
import Signer.Uses
import Processor.ReplaceFacts
import OnBinary.Stmt
import Runs.PermFacts
/-! From the machine over the permutation to the machine over the oracles. -/
namespace MlDsa.Sponge
open Skel Skel.Q Skel.Dist
variable {Q A α : Type} {f : Q → A → A} {T : Prog Q A α}
theorem retag_budget {c : Q → Nat} {n : Nat} (h : T.Budget c n) : (retag f T).Budget c n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih _ (h.2 _)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem retag_ends {P : α → Prop} (h : Ends P T) : Ends P (retag f T) := by
  induction T with
  | ret a => exact h
  | ask q k ih => exact fun a => ih _ (h _)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_le {c c' : Q → Nat} (hc : ∀ q, c' q ≤ c q) {n : Nat} (h : T.Budget c n) : T.Budget c' n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨Nat.le_trans (hc q) h.1, fun a => (ih a (h.2 a)).mono (by have := hc q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_less {C : Type} {T : Prog (C ⊕ PQ) A α} {c d : C → Nat} {n : Nat} (h : T.Budget (onCmd fun x => c x + d x) n) :
    T.Budget (onCmd c) n := budget_le (fun x => by cases x <;> simp [onCmd]) h
theorem budget_mix {c₁ c₂ c₃ c : Q → Nat} {a : Nat} (hc : ∀ q, c q ≤ a * (c₁ q + c₂ q) + c₃ q / 136) {k n ℓ : Nat}
    (h₁ : T.Budget c₁ k) (h₂ : T.Budget c₂ n) (h₃ : T.Budget c₃ ℓ) : T.Budget c (a * (k + n) + ℓ / 136) := by
  induction T generalizing k n ℓ with
  | ret a => trivial
  | ask q g ih =>
    have e : a * (k + n) = a * (k - c₁ q + (n - c₂ q)) + a * (c₁ q + c₂ q) := by
      rw [← Nat.mul_add]; congr 1; have := h₁.1; have := h₂.1; omega
    have := hc q
    have := h₃.1
    exact ⟨by omega, fun x => (ih x (h₁.2 x) (h₂.2 x) (h₃.2 x)).mono (by omega)⟩
  | coin d g ih => exact fun b hb => ih b (h₁ b hb) (h₂ b hb) (h₃ b hb)
theorem pv_retag {W : Type} (O : XQ → Problems.Y) {st st' : W → Q → Orc (A × W)} (c : Q → Nat) (I : W → Prop)
    (hs : ∀ w q (g g' : A × W → Rat), c q = 0 → I w → (∀ a u, I u → g (f q a, u) ≤ g' (a, u)) → pv O g (st w q) ≤ pv O g' (st' w q))
    (g : α × W → Rat) (hT : T.Budget c 0) {w : W} (h : I w) : pv O g (T.via st w) ≤ pv O g ((retag f T).via st' w) := by
  induction T generalizing w with
  | ret a => exact Rat.le_refl
  | ask q k ih =>
    simp only [retag, Prog.via, pv_bind]
    exact hs w q _ _ (Nat.le_zero.1 hT.1) h fun a u hu => ih _ ((hT.2 _).mono (Nat.sub_le ..)) hu
  | coin d k ih => exact E_mono_supp fun b hb => ih b (hT b hb) h
end MlDsa.Sponge

namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical Spec Lang Sponge
open Problems (bytesOf)
attribute [local irreducible] Spec.keygen Spec.sign

variable {code : Entry → Proc} {ι : Type} {B : ι → Processor.Binary Entry} {tr : ι → Processor.Trs Entry} {at_ : ι → Nat}
  {G : ι → Dom → List Nat → List (List Nat)}
theorem fit_small {e M sk r} (h : Fit e [[], M, sk, r]) (hM : M.length ≤ 2 ^ 32) : ∀ v ∈ [[], M, sk, r], Processor.Small v := by
  have nil : Processor.Small [] := ⟨Nat.zero_le _, IsBytes.nil⟩
  simp only [List.forall_mem_cons]
  cases e with
  | keygen =>
    obtain ⟨ξ, e, a, b⟩ := h
    cases e
    exact ⟨nil, nil, nil, ⟨by rw [a]; decide, b⟩, nofun⟩
  | sign q x =>
    obtain ⟨_, _, _, e, a, b, c, d, f⟩ := h
    cases e
    exact ⟨nil, ⟨hM, a⟩, ⟨by rw [b]; decide, c⟩, ⟨by rw [d]; decide, f⟩, nofun⟩
/-- One call on both machines. -/
theorem call_on (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) (hG : ∀ i, Processor.Ends.Sponged (at_ i) (B i) code (G i))
    (π : Sponge.St → Sponge.St) {x : ι × Processor.Shell Entry} (hx : x.2.Ok (B x.1) code) {e ins} (h : Fit e ins) (hs : ∀ v ∈ ins, Processor.Small v) :
    ∃ u, Gives (sponge π) (Processor.programs B code x e ins) u ∧ noLeak u = marks (sponge π) (code e) ins ∧
      Processor.resultsOn B code at_ π x e ins = .ret (Processor.replace (G x.1) u) := by
  have n := fine_noFault C (sponge π) h
  cases hf : (code e).head.fits 0 (ins.map (·.length))
  · exact absurd (by rw [trace_of_not_fits _ (code e) _ hf]; exact List.mem_cons_self) n
  · have r := hx e ins hs hf
    obtain ⟨u, a, k, -⟩ := hB x.1 e _ _ _ _ _ r n
    obtain ⟨v, u', b, a', k'⟩ := hG x.1 π e _ _ _ _ r n
    exact ⟨u, a.gives, k, congrArg Prog.ret ((Processor.Ends.result_of b).trans (a.unique a' ▸ k'))⟩
theorem to_oracles (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) (hG : ∀ i, Processor.Ends.Sponged (at_ i) (B i) code (G i))
    {F : Type} (won : F → World → Orc Bool) (A : Prog ((Cmd × ι × Processor.Shell Entry) ⊕ PQ) (Ans ⊕ Sponge.St) F)
    (hA : A.Budget (onCmd fun c => unfit B code c.2 c.1 + c.1.isXof) 0) :
    Sponge.wins (fun π w c => step (Processor.resultsOn B code at_ π c.2) w c.1) {} won A ≤
      Sponge.wins (fun _ w c => step (Processor.programs B code c.2) w c.1) {} won (retag (toSponge G) A) := by
  refine E_mono _ fun π => ?_
  refine Rat.le_trans (le_of_eq' (run_pv _ ind _)) (Rat.le_trans ?_ (le_of_eq' (run_pv _ ind _).symm))
  rw [pv_bind, pv_bind]
  refine pv_retag _ _ Good (fun w q g g' hc hw hg => ?_) _ hA good_start
  rcases q with ⟨c, x⟩ | p
  case inr => exact hg (.inr _) _ hw
  simp only [Quant.Sd.pv_map]
  have hc : unfit B code x c + c.isXof = 0 := hc
  rcases step_cases hw c with ⟨p, rfl⟩ | ⟨n, rfl⟩ | ⟨hx, h⟩ | ⟨β, d, sk, r, hx, hl, hb, hr, hf, h⟩
  · exact absurd hc (by simp [Cmd.isXof])
  · exact hg (.inl (.seen [.reveal _])) _ hw
  · rw [h, h]; exact hg (.inl (.seen [])) _ hw
  · rw [h, h]
    refine E_mono _ fun b => ?_
    have ok := unfit_ok hx (show unfit B code x c = 0 by omega)
    obtain ⟨u, a1, a2, a3⟩ := call_on C hB hG π ok.1 (hf b) (fit_small (hf b) ok.2)
    have gd := fine_good C (sponge π) hw (hf b) (hr b)
    rw [← a2, after_congr w _ c (noLeak_twice _)] at gd
    rw [a3, pv_gives _ a1, pv, Processor.map_replace, after_congr w _ c (Processor.noLeak_replace _ _)]
    exact hg (.inl (.seen _)) _ gd

/-- An entry needs at most a calls of the permutation, beside those for its message, and each call of a function is brief. -/
def Light (a : Nat) (code : Entry → Proc) : Prop :=
  ∀ O e M sk r, Fit e [[], M, sk, r] → price (trace O (code e) [[], M, sk, r]) ≤ a + M.length / 136 ∧
    Brief M.length (trace O (code e) [[], M, sk, r])
theorem judge_noCoin (s o w) : NoCoin (won s o w) := by
  refine (hash_noCoin ..).bind fun tr => (hash_noCoin ..).bind fun μ => ?_
  dsimp only
  repeat' split
  all_goals first | exact (Orc.verify_noCoin ..).bind fun _ => trivial | trivial
def Held (w : World) : Prop := Good w ∧ ∀ k ∈ w.keys, PkOk k
theorem call_spends (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) {a m : Nat} (ha : Light a code) (O : Oracle)
    {x : ι × Processor.Shell Entry} {c : Cmd} (hx : isCall c) (hc : unfit B code x c = 0) (hm : (msgOf c).length ≤ m) {w : World} (hw : Held w) {sk r : Bytes}
    (h : Fit c.entry [[], (msgOf c).nat, sk, r]) (hr : IsSeed r) :
    Spends (Within (depth m)) O (fun l => Held (after w r c l)) (Processor.programs B code x c.entry [[], (msgOf c).nat, sk, r]) [] (a + (msgOf c).length / 136) := by
  have ok := unfit_ok hx hc
  have len : (msgOf c).nat.length = (msgOf c).length := List.length_map _
  refine (events_spends (hB x.1) ok.1 O _ (fit_small h ok.2) (fine_noFault C O h) fun d l n e => ((ha O _ _ _ _ h).2 d l n e).imp_right
    (Nat.le_trans · (by unfold depth; omega))).mono (len ▸ (ha O _ _ _ _ h).1) fun l hl => ?_
  have gd := fine_good C O hw.1 h hr
  rw [← after_congr w _ c (noLeak_twice _), hl]
  refine ⟨gd, ?_⟩
  cases c with
  | make =>
    obtain ⟨ξ, e, -⟩ := id h
    have g := C.refines O _ _ h
    rw [e] at g ⊢
    rw [show exec Cmd.make.entry [[], [], [], ξ] = keygen ξ from rfl] at g
    generalize Lang.marks _ _ _ = u at g ⊢
    exact fun k hk => (List.mem_append.1 hk).elim (hw.2 k) fun m => List.mem_singleton.1 m ▸ (keygen_pk ξ).gives g
  | _ => exact hw.2
theorem step_spends (C : Fine code) (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i)) {a m : Nat} (ha : Light a code) (O : Oracle)
    (w : World) (c : Cmd × ι × Processor.Shell Entry) (hw : Held w) (hc : unfit B code c.2 c.1 + c.1.isXof + (c.1.bytes - m) = 0) :
    Spends (Within (depth m)) O (fun r => Held r.2) (step (Processor.programs B code c.2) w c.1) [] (a * (c.1.isMake + c.1.isSign) + c.1.bytes / 136) := by
  obtain ⟨c, x⟩ := c
  have h0 : unfit B code x c = 0 := by dsimp only at hc; omega
  cases c with
  | xof p => exact absurd hc (by simp [Cmd.isXof])
  | expose g => exact ⟨.nil _, hw⟩
  | make =>
    exact .coin fun ξ _ => .map ((call_spends C hB ha O (c := .make) trivial h0 (Nat.zero_le _) hw ⟨_, rfl, seed_bytes ξ⟩ (seed_bytes ξ)).mono
      (by simp [msgOf, Cmd.isMake, Cmd.isSign, Cmd.bytes]) fun _ h => h)
  | again n =>
    rcases e : w.seeds[n]? with _ | ξ <;> simp only [step, e]
    · exact ⟨.nil _, hw⟩
    · have k := hw.1.2.2 _ (List.mem_of_getElem? e)
      exact .map ((call_spends C hB ha O (c := .again n) trivial h0 (Nat.zero_le _) hw ⟨_, rfl, k⟩ k).mono
        (by simp [msgOf, Cmd.isMake, Cmd.isSign, Cmd.bytes]) fun _ h => h)
  | sign n q t msg rnd =>
    rcases e : w.keys[n]? with _ | ⟨_ | ⟨y, pk⟩, sk⟩ <;> simp only [step, e]
    · exact ⟨.nil _, hw⟩
    · exact ⟨.nil _, hw⟩
    · exact .map ((call_spends C hB ha O (c := .sign n q t msg rnd) trivial h0 (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_add_eq_zero_left hc)) hw (fit_sign hw.1 e ..) (seed_bytes _)).mono
        (by simp [msgOf, Cmd.isMake, Cmd.isSign, Cmd.bytes]) fun _ h => h)
end MlDsa.Signer.Join

namespace MlDsa.Signer
open Skel Sponge Join
variable {code : Entry → Lang.Proc} (C : Fine code) {ι : Type} {B : ι → Processor.Binary Entry} {tr : ι → Processor.Trs Entry}
  {at_ : ι → Nat} {G : ι → Dom → List Nat → List (List Nat)}
/-- The budgets of the adversary in the model of the oracles. -/
theorem onOracles_budget (x : ι × Processor.Shell Entry) {A : AdvP (ι × Processor.Shell Entry)} {q k b m : Nat}
    {c : Cmd × ι × Processor.Shell Entry → Nat} (hc : ∀ p, c (.xof p, x) ≤ b) (hq : A.Budget isPerm q) (hk : A.Budget (onCmd c) k) :
    (onOracles G x m A).Budget c (k + 4 * b * q) := joined_budget hc (retag_budget hq) (retag_budget hk)
include C
theorem machineP_of (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i))
    (hG : ∀ i, Processor.Ends.Sponged (at_ i) (B i) code (G i)) {a : Nat} (ha : Light a code) (h5 : 500 ≤ a) (x : ι × Processor.Shell Entry) :
    SecureP (Processor.resultsOn B code at_) (unfit B code) a (reduceP G x code tr) := fun s A q k n ℓ m h0 hq hk hn hl he => by
  obtain ⟨t1, -⟩ := transfers (fun w c => step (Processor.programs B code c.2) w c.1) (won s) (depth m) {} (fun p => (Cmd.xof p, x)) .y chunkOf
    Held (fun c => a * (c.1.isMake + c.1.isSign) + c.1.bytes / 136) (fun c => unfit B code c.2 c.1 + c.1.isXof + (c.1.bytes - m))
    (·.2.1.length ≤ m) (500 + m / 136) (fun _ _ => rfl) (fun _ => rfl) ⟨good_start, nofun⟩
    (fun π w c => step_spends C hB ha _ w c)
    (fun π w f hw hf => (won_spends s f hw.2 hf).within ((judge_noCoin ..).gives _) in_depth) (retag (toSponge G) A) q
    (a * (k + n) + ℓ / 136) (retag_budget hq) (retag_budget (budget_mix (fun c => by cases c <;> simp [onCmd]) hk hn hl))
    (retag_budget h0) (retag_ends he)
  replace h0 := budget_less h0
  have p := machine_of C hB (Processor.programs_play B code) s (onOracles G x m A) (4 * q) k n
    ((onOracles_budget x (k := 0) (fun _ => Nat.le_refl 0) hq (budget_le (fun c => by cases c <;> simp [onCmd]) h0)).mono (by omega))
    ((onOracles_budget x (k := 0) (fun _ => Nat.le_refl 1) hq (budget_le (fun c => by cases c <;> simp [onCmd]) h0)).mono (by omega))
    ((onOracles_budget x (fun _ => Nat.le_refl 0) hq hk).mono (by omega))
    ((onOracles_budget x (fun _ => Nat.le_refl 0) hq hn).mono (by omega))
  refine ⟨Rat.le_trans (to_oracles C hB hG _ A h0) (Rat.le_trans t1 ?_), p.2⟩
  have z := term_mono (show q + (a * (k + n) + ℓ / 136) + (500 + m / 136) ≤ q + a * (k + n + 1) + (ℓ + m) / 136 by
    rw [Nat.mul_succ]; omega)
  exact Rat.le_trans (Rat.add_le_add_left.2 z) (Rat.add_le_add_right.2 p.1)
/-- **Uses of the table of SampleInBall** by the solver. -/
theorem usesP (R : Q.Reg Bytes Problems.Y) (x : ι × Processor.Shell Entry) (A : AdvP (ι × Processor.Shell Entry)) {q k n : Nat}
    (h0 : A.Budget (onCmd (·.1.isXof)) 0) (hq : A.Budget isPerm q) (hk : A.Budget (onCmd (·.1.isMake)) k)
    (hn : A.Budget (onCmd (·.1.isSign)) n) (m g M t) :
    Quant.Uses (all (4 * q) k n) fun sb => (.ofProg ((reduceP G x code tr m A g).solve sb M t) : Q.QP R Bytes Problems.Y Problems.Sol) :=
  usesM C tr R (onOracles G x m A) ((onOracles_budget x (fun _ => Nat.le_refl 1) hq h0).mono (by omega))
    ((onOracles_budget x (fun _ => Nat.le_refl 0) hq hk).mono (by omega))
    ((onOracles_budget x (fun _ => Nat.le_refl 0) hq hn).mono (by omega)) g M t
end MlDsa.Signer
