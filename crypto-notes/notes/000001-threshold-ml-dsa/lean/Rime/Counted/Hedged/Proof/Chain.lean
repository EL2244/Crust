import Rime.Counted.Hedged.Proof.Cert
import Rime.Counted.Hedged.Proof.Plan
import Rime.Counted.Proof.Chain.Forgery
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
open Cost Rime.Counted.Forgery Rime.Counted.Hedged Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
open Cost.Circuit (lay)
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {c : ℕ → ℕ} {p : ℕ}

open Classical in
theorem lands_hedged {θ : Ghost x} {φ : Fees} (hp : perms x 1 .all ≤ p) (l : 8 ≤ p) (call : (p + 1) * y.g ≤ φ.call) (bit : y.bit ≤ φ.bit)
    (req : y.ζ ≤ φ.req) : Lands (onM θ (library x D y 0) (hedgedPort x φ) idM) (low θ (library x D y 0) (Hedges x.L)) :=
  lands_of (fun z u c => ⟨c.1, by
    rw [c.1]
    rcases z with z | z
    · have a : perms x (code (Sum.inl z : Hash ⊕ Bytes)).snd.fst.nat .all ≤ p := by cases z; exacts [perms_xof.le.trans l, hp]
      have := toll_le y (s := (code (Sum.inl z : Hash ⊕ Bytes)).size) (n := (code z).size)
        (by change 1 + (code z).size + 1 - 1 ≤ _; omega) a
      have := Nat.mul_le_mul_right (code z).size bit
      change ite _ _ _ ≤ φ.call + φ.bit * _ + 70; rw [if_pos (.inr ⟨rfl, rfl⟩), if_neg (by decide)]; omega
    · change ite _ _ y.ζ ≤ φ.req + 70; rw [if_neg (by simp [code, Val.fst])]; omega⟩)
    fun z a l => by cases z; exacts [rfl, ⟨rfl, l⟩]
def HedCovers (c : ℕ → ℕ) (A : Marking) (B : Turning) (p : ℕ) : Prop := let φ := (signL B (signsL p)).up 331
  Passes c p ∧ Prints c ∧ 8 ≤ p ∧ (signsL p).Plain ∧ φ.Plain ∧ A.s + 3 * B.s + 2 ^ 16 + 2000 ≤ c 0 ∧
    Covers c (A.move φ) ((((A.ends φ).plus (B.ends 2 (signsL p))).plus (Counted.Lin.scale 2 βL)).add 260) (one 0 0)
instance {c A B p} : Decidable (HedCovers c A B p) := by unfold HedCovers; infer_instance
theorem hed_solved {A : Marking} {B : Turning} (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (HedCert x))
    (hp : perms x 1 .all ≤ p) (cov : HedCovers c A B p) (use : Bool) (j : HonestParty x.G) :
    Solved x D 0 c (Rime.B 2592) (Hedges x.L) (Bytes × Bytes) Sum.isLeft (heldUf x use j) fun _ => 0 := by
  have caps := H.caps
  obtain ⟨pass, prints, p8, p₁, p₂, c0, cov⟩ := cov
  obtain ⟨pA, eA, hA, a₁, a₂⟩ := hA
  obtain ⟨oB, eB, hB, b₁, b₂⟩ := hB
  obtain ⟨M₁, z₁, C₁⟩ := mark_cert hA (by omega)
  obtain ⟨M₂, z₂, C₂⟩ := hB use j
  have n₂ : 2 * x.N < 2 ^ 290 := by omega
  have z₃ := size_limited (c := .num 0) n₂ z₂ (by decide)
  refine solved_of (Θ := Unit) (δ := 0) (e₁ := 0) (M := M₁.comp (M₂.limited (2 * x.N) (.num 0)) Library.Programs.marker passC)
    (L := (markL x).comp (hedL x use j)) H (fun y => ?_) (_root_.Cost.Plain.mono (c := passC) inferInstance pass.1) leftCall_isLeft
    (by simp only [passC, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one] at *; omega) prints (fun P hP z => ?_)
    fun _ _ => by simp
  swap
  · have hP' : Sends (midMark x) ((Shake.marker x.C x.S).run P) (2 * x.N) := by
      have := (Shake.passedUp x.ρ H.row _ _ _ _ _ x.S x.b wire_wired ⟨H.ok, shows_wire _⟩ P (Gains.counted 0) x.N hP).2
      rwa [show midMark x = Shake.Plan.onHash from funext fun z => by rcases z with (_ | _) | _ <;> rfl]
    refine ((Close.of_same (ε := 0) (hedged_law use j H.row _ hP' z)).trans (.of_alike (ε := 0) ?_)).mono (by simp)
    refine (congrArg (Alike _) (congrFun (comp_run (markL x) (hedL x use j) P) z)).mpr ?_
    exact run_alike _ (fun vk => (limited_alike hP vk).symm) z
  have own := cov.own (x := x) (y := y)
  have m₁ := marking_le (x := x) (y := y) A.n A.q p₂
  have m₂ := B.n₀.le_on (x := x) (y := y) p₁
  have m₃ := le_serve (x := x) (y := y) A.k A.w
  have m₄ := le_serve (x := x) (y := y) B.k₀ B.w
  have a₁ := a₁ (((signL B (signsL p)).up 331).at x y)
  have a₂ := a₂ (((signL B (signsL p)).up 331).at x y)
  have b₂ := b₂ ((signsL p).at x y)
  have call : ((signsL p).at x y).call = (p + 1) * y.g := at_one (by omega)
  have bit : ((signsL p).at x y).bit = y.bit := by simp only [signsL, tollL, Lins.at, afford]; omega
  obtain ⟨S₂, C₂⟩ := @C₂ _ _ (Lins.lends (y := y) H 0 (signsL p)) 0 nofun _ 0 n₂ _ (scheme_of H y 0)
    (fun k => by rw [call, bit]; exact toll_le y (by simp only [Val.size, Nat.size_zero]; omega) hp) (tollL_tolls (p := p) hp).2.2
  obtain ⟨S₁, C₁⟩ := C₁ _ 0 _ (dues y) (eB.at ((signsL p).at x y) + 0 + 6) (Lins.lends (y := y) H 0 ((signL B (signsL p)).up 331))
    (scheme_of H y 0) (Nat.add_le_add_left (Nat.le_add_left ..) _)
  have up : Raised 331 (signing (Rates.at { B.p with op := oB } ((signsL p).at x y)) (B.n.at x (dues y) ((signsL p).at x y))) (((signL B (signsL p)).up 331).at x y) := by
    obtain ⟨a, b, d, e, f, g, h⟩ := signL_raised (x := x) (y := y) p₁ b₁
    rw [Lins.up_at]
    exact ⟨a, Nat.add_le_add_right b _, Nat.add_le_add_right d _, e, f, Nat.add_le_add_right g _, Nat.add_le_add_right h _⟩
  have C₃ := (C₂.capped (d := noMid x) n₂ up.onMid (declines_zero no_mid)).lands (lands_hedged (θ := plain x) hp p8 call.ge bit.ge (tollL_req p).ge)
  have T := (Cert.comp (a := passC) (C₁ (plain x)) C₃ (fits_marker port_tagged) fun z v s t k hz hc _ => by
    cases z; exacts [absurd hc.2.1 Bool.false_ne_true, absurd hz Bool.false_ne_true]).at join_low
  have W := piece_turns (Lins.lends (y := y) H 0 (signsL p))
  have rest : Cert (library x D y 0) 0 _ Sum.isLeft ((markL x).comp (hedL x use j)) (allPort x y c (pA.at (((signL B (signsL p)).up 331).at x y) +
      marking x (dues y) A.n A.q (((signL B (signsL p)).up 331).at x y) + 331 + 21)) _ _ never (sized (x.B + spare)) never _ 0 _ _ :=
    ⟨fun _ _ h => h.elim, fun z w s t k hz hc hS => by
      obtain z | z := z
      swap
      · cases hz
      obtain ⟨⟨⟩, -⟩ := hc
      have := pass.steps (D := D) (y := y) hp z
      exact .ask rfl fun r _ ⟨e, l⟩ => .ret ⟨⟨e, l.trans (by norm_num)⟩, rfl, by
        change 5 + (code (Sum.inl z : Call x)).size + 1 + (0 + (library x D y 0).toll (.inl (code (Sum.inl z : Call x)))) ≤ _ - _; omega⟩,
    fun z w s t k hz hc hS => by
      obtain z | z := z
      exacts [absurd rfl hz, T.host _ w s t k hz ⟨hc.1, rfl, hc.2 rfl⟩ hS],
    fun a w s t k h => T.last a w s t k ⟨h.1, h.2.trans (Nat.le_sub_of_add_le (Nat.add_assoc ..).le)⟩⟩
  refine ⟨_, _, (), _, fun _ => _, _, _, _, _, Circuit.nought, fun _ => 0, ⟨Turns.beside (Z₀ := Empty) (bad := fun _ => false)
    ⟨fun _ => W.inj (plain x), fun _ => W.law _, fun _ _ _ => rfl, nofun⟩ _ _ _, fun _ => rest, fun z w hw => (T.first z w hw.1).mono
      fun u w g ⟨a, k, b, d⟩ => ⟨⟨a, a ▸ keys_size H.row _⟩, (), k, b, d⟩, fun _ => skips_none (by rintro (_ | _ | _) <;> exact Bool.false_ne_true) _⟩,
    fun _ k s t h => ⟨rfl, fun i hi a g w => pass.units hi a g w t, trivial, Nat.zero_le _, _, rest, h, fun _ _ _ _ => ⟨0, trivial, Nat.zero_le _⟩⟩,
    by decide, le_trans ?_ own⟩
  have β : ((signsL p).at x y).β = x.B + wide := rfl
  simp (disch := omega) only [Marking.move, Marking.ends, Turning.ends, at_add, at_plus, at_one, at_scale, at_β, Price.on_at, atom, total, marking, one_mul, β]
  refine le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (?_ : _ ≤ _))) (le_trans (le_of_eq (Nat.add_comm ..))
    ((Nat.add_le_add_left ?_ _).trans (Nat.le_add_right ..))) <;> omega
end Rime.Counted
