import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkBase
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopBill
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemBudget
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemLog
/-! # The solver against ML-KEM as one reduction -/
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof
open Cost.Data (code)
open MoulinMajority.Counted (Caps Prices bits Forgery.steps)
open MoulinMajority.Counted.Join.Keyed (Top)
open MoulinMajority.Counted.Programs (Sim.lands At.left_inj At.right_inj)
open MoulinMajority.Counted.Programs.Flat (comp_run)
open MoulinMajority.Counted.Forgery (Tolls far)
open Counted (Call)
open Counted.Kem (Asked Call.passes)
variable {G : Setup} {k : Kit G} {p : Party G × Party G} {E : Library}

abbrev isPrf : Code := ap .eq (.comp .fst .fst) (.num 13)
/-- The chain Y, with the code a for the queries that pass and the code a' for logged queries. -/
def solver (Y : Reduction) (a a' : Code) : Reduction :=
  ⟨.comp Y.first clipCode, .comp a (.pair .fst (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) .snd)), .ite isPrf (logCode a') Y.host, Y.last⟩
theorem size_solver (Y : Reduction) (a a' : Code) : (solver Y a a').size ≤ Y.size + a.size + a'.size + 2 ^ 20 := by
  have : Nat.size 32769 ≤ 16 ∧ Nat.size 13 ≤ 4 := by decide +kernel
  have h := MoulinMajority.Counted.Programs.size_cap (M := ⟨.id, .id, a', .id⟩) (N := 2 ^ 280) (c := blankCode) (by norm_num) (by decide +kernel)
  simp only [solver, logCode, Reduction.size, Code.size, Nat.size_one] at h ⊢; omega
theorem run_isPrf (z : Call G) (t : Val) : ∃ m ≤ 20, run E isPrf (pair (code z) t) = pure (num (if z.kind = 4 then 1 else 0), m) := by
  have (i : ℕ) (h : i < 16) (w) : ∃ m ≤ 20, run E isPrf (pair (pair (num i) w) t) = pure (num (if i = 13 then 1 else 0), m) := by
    have := Nat.size_le.2 (show i < 2 ^ 4 from h); have : Nat.size 13 = 4 := by decide
    refine ⟨_, ?_, congrArg (fun u => Prog.ret (u, _)) ?_⟩ <;> simp only [Op.run, Val.fst, Val.snd, Val.size, num.injEq]
    omega
  cases z <;> exact this _ (by dsimp only; decide) _
theorem run_test {c a b v w m} (h : run E c v = pure (w, m)) :
    run E (.ite c a b) v = Prog.bind (if w = num 0 then run E b v else run E a v) fun y => .ret (y.1, m + y.2 + 1) := by rw [run, h]; rfl
theorem closes {Y a a' β b₁ b ζ f start out g M B ℓ n} {τ : Call G → ℕ} {S : ℕ → Rep (upper k M noCall noBeneath noSec).σ} {S'} [Tolls E g] [Flips E]
    (C : Top E 0 Y Call.isOra (topPort β b₁ 0) (chain k p M noCall noBeneath noSec) (ontoPort E (gamePort ζ) 64 kemAt kemOf)
      (twice' S (counting' (2 ^ 280) S')) hostKeys any shortKey (sized 2) f start out 0) (peeks : Peeks E (2 ^ 280) S' a')
    (toll : ∀ z : ManyKeys.Ask Unit, E.toll (.inl (code z)) ≤ ζ) (mat : ∀ u, E.law 2 u = (unif Mat).map code) (hβ : B ≤ β)
    (hb : 2 ^ 38 ≤ b ∧ 2 ^ 17 * (b₁ + 300) + 8 ≤ b ∧ 2 ^ 18 * G.n + 1 ≤ b)
    (ha : ∀ j s t, S j s t → ∀ z, Call.passes z → Sim 0 (Port.low E Asked (2 ^ 14) kemAt kemOf)
      (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + (code z).size + g + 14 ≤ τ z) (answers oraK safeK s.2.2.1 z) (run E a (pair (code z) t.snd.snd.fst)))
    {A : Counted.Adversary G Win} (hM : Common.Sends Call.isOra A M) (hB : ∀ i, Law.Calls (fun z => !z.isOra ∧ B < (code z).size) (A i) 0 ∧
      Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ B) (hA : Counted.Kem.Logs A n ℓ) {T b' : ℕ} (hb' : 2 ^ 38 ≤ b')
    (hT : start + 2 ^ 17 + 1 + 2 ^ 16 + (M * (f + 40 + B) + n * (logSteps g ℓ + 400)) + (out + B + 2) ≤ T) :
    let Y' := solver Y a a'
    (Y'.Costs (Unit → Bytes) Bool Asked E Call.passes (2 ^ 14) b A (2 ^ 16) T fun s =>
      Y'.Quick (Call.Reply (G := G)) Asked E Call.passes (2 ^ 14) (2 ^ 18) τ s ∧ ∀ z : Call G, ¬ z.isOra → ¬ z matches .fall _ → (code z).size ≤ B →
        Cost.Ends Asked E (2 ^ 14) (fun r _ => r.1.fst.size ≤ b') (run E Y'.host (pair (code z) s)) 0) ∧
    ∀ i : Unit → Bytes, (code i).size ≤ 2 ^ 16 → Cost.Close (2 ^ 14) 0 ((flat k p M noCall noBeneath noSec).run A i) (Counted.Kem.runs E A Y' i) := by
  intro Y'
  have land : Lands (ontoPort E (gamePort ζ) 64 kemAt kemOf) (Port.low E Asked (2 ^ 14) kemAt kemOf) := fun
    | .inl z, _, h => ⟨h.1, fun _ _ => id, (toll z).trans (by simp only [ontoPort, gamePort]; omega)⟩ | .inr _, _, h => ⟨h, fun _ _ => id, le_rfl⟩
  let good (z : Call G) : Prop := (code z).size ≤ if z.isOra then ℓ else B
  let fee (z : Call G) : ℕ := if z.isOra then logSteps g ℓ + 400 else f + 40 + B
  have host (z s t j) (hz : ¬ Call.passes z) (hg : good z) (hS : twice' S (counting' (2 ^ 280) S') j s t) :
      Sim 0 (Port.low E Asked (2 ^ 14) kemAt kemOf) (fun y (w : Val × ℕ) g' => (sized b y.1 w.1.fst ∧ (¬ z matches .fall _ → w.1.fst.size ≤ 2 ^ 38)) ∧
        ∃ j', twice' S (counting' (2 ^ 280) S') j' y.2 w.1.snd ∧ w.2 + (code z).size + g' + j' ≤ fee z + j)
        ((flat k p M noCall noBeneath noSec).host z s) (run E Y'.host (pair (code z) t)) := by
    obtain ⟨m, hm, e⟩ := run_isPrf (E := E) z t
    rw [show (flat k p M noCall noBeneath noSec).host z s = _ from if_neg hz, show run E Y'.host _ = _ from run_test e]
    by_cases o : z.isOra
    · obtain ⟨key, w, y, i, rfl⟩ : ∃ key w y i, z = .prf key w y i := by cases z <;> first | exact ⟨_, _, _, _, rfl⟩ | exact absurd o hz
      obtain rfl : w = label "pair" := by simpa [Call.passes] using hz
      rw [if_neg (by simp [Call.kind])]
      refine (logs (p := p) peeks key y i hS).right _ fun _ _ _ ⟨u, j', v, l⟩ => ⟨⟨sized_le (by omega) u, fun _ => u.2.trans (by norm_num)⟩, j', v, ?_⟩
      simp only [good, fee, o, if_true] at hg ⊢
      have := Nat.mul_le_mul_left g (Nat.div_le_div_right (c := 1088) hg)
      simp only [logSteps, Nat.mul_add g, Nat.mul_left_comm g] at l ⊢; omega
    · simp only [good, fee, o] at hg ⊢
      rw [show logged k p M noCall noBeneath noSec z s = (chain k p M noCall noBeneath noSec).host z s by cases z <;> first | rfl | exact absurd rfl o,
        show (if z.kind = 4 then 1 else 0) = 0 by cases z <;> first | rfl | exact absurd rfl o, if_pos rfl]
      refine (Sim.lands land (C.2.host z _ s t j o ⟨rfl, o, le_trans hg hβ⟩ hS)).right _ fun _ _ _ ⟨_, l, u, j', v, l'⟩ =>
        ⟨⟨reply_sized u hb.1 fun _ => hb.2.1, fun q => (reply_sized u le_rfl fun e => absurd e q).2⟩, j', v, ?_⟩
      simp only [Bool.false_eq_true, if_false] at hg l' ⊢; omega
  have D : Cost.Bounded E 0 Y' Call.passes good (fun a => (code a).size ≤ B) (flat k p M noCall noBeneath noSec) (Port.low E Asked (2 ^ 14) kemAt kemOf)
      (twice' S (counting' (2 ^ 280) S')) (2 ^ 16) (start + 2 ^ 17 + 1 + 2 ^ 16) b (2 ^ 18) τ (logSteps g ℓ + 400 + (f + 40 + B)) (out + B + 2) := by
    refine ⟨by omega, fun i hi => ?_, ?_, fun z s t j hz hg hS => (host z s t j hz hg hS).mono fun _ _ _ ⟨u, j', v, l⟩ => ⟨u.1, j', v, ?_⟩, fun u s t j hu hS => ?_⟩
    · obtain ⟨w, m, h1, h2, h3⟩ := (ev_clip (E := E) i hi).out
      change Sim _ _ _ _ (Prog.bind (run E clipCode _) _)
      rw [h1]
      exact (Sim.lands land (C.2.first (clip i) w h2)).right _ fun _ _ _ ⟨_, l, u, j, v, l'⟩ => ⟨sized_le hb.2.2 (keys_sized u), j, v, by dsimp only; omega⟩
    · rintro z s t j hz ⟨j₁, j₂, rfl, h₁, -⟩
      rw [show (flat k p M noCall noBeneath noSec).host z s = _ from if_pos hz]
      exact (ha j₁ s.1 _ h₁ z hz).map _ _ fun _ _ _ ⟨u, l⟩ => ⟨u, rfl, by dsimp only; omega⟩
    · simp only [fee] at l; split_ifs at l <;> omega
    · exact (Sim.lands land (C.2.last u _ s t j trivial hS)).mono fun _ _ _ ⟨_, l, u, l'⟩ => ⟨u.1, by have := u.2; omega⟩
  have budget (fee : Call G → ℕ) (a b : ℕ) (h : ∀ z, fee z ≤ if z.isOra then b else a) (i) :
      Budget Call.passes good (fun a => (code a).size ≤ B) fee (A i) (M * a + n * b) :=
    Budget.of_calls (fun z _ u v => by have := h z; cases o : z.isOra <;> simp_all [good]) (hM i) (hA.2.2 i).1 (hB i).1 (hA.2.2 i).2 (hB i).2
  refine ⟨costs_of D low_grounded (fun z s t j hz hg hS => (host z s t j hz hg hS).mono fun _ _ _ h => ⟨h.1.1, h.2⟩) (fun j s t hS =>
    ⟨D.quick low_grounded hS, fun z o q l => Ends.mono (fun _ _ ⟨_, _, h, _⟩ => (h.1.2 q).trans hb') ((host z s t j
      (by cases z <;> first | exact o | exact absurd rfl o) (by simpa [good, o] using l) hS).ends low_grounded 0)⟩) (budget fee _ _ fun _ => le_rfl) hT, fun i hi => ?_⟩
  have := (D.sound (ok := fun _ => True) Lands.rfl (e := kemAt) (m := kemOf) ?_ ?_ (fun i => (budget (fun _ => 1) 1 1 (by simp) i).within) le_rfl).2 i hi
  · rwa [zero_mul] at this
  · refine ((At.right_inj MoulinMajority.Counted.Forgery.Laws.pieceAt_inj).sumElim (Chunk.spot_inj 20) ?_).sumElim (Chunk.spot_inj 21) ?_
    · rintro ((z | z) | z) y
      exacts [z.elim, z.elim, (Chunk.spot_piece (by norm_num) y z).symm]
    · rintro (((z | z) | z) | z) y
      exacts [z.elim, z.elim, (Chunk.spot_piece (by norm_num) y z).symm, Chunk.spot_apart (by decide) z y]
  · rintro ((((z | z) | z) | z) | z)
    exacts [z.elim, z.elim, MoulinMajority.Counted.Join.piece_law E mat z, Chunk.spot_law 20 E z, Chunk.spot_law 21 E z]
end MoulinMajority.Adaptive.OnBytes.Code.Solver
