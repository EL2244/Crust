import Gyre.Band.Reshare.Proof.Core
import Gyre.Band.Engine.Proof.Quantum
import Gyre.Reshare.Proof.LuckQuantum
/-! # The bound for quantum adversaries, and the reduction as a quantum algorithm -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Finset Gyre.Reshare Quantum
open Gyre.Engine (Setup Party Plan View Coins perMove roots_le aside_beside)
open Gyre.Engine.Luck (calls_foldlM_le calls_mapM_le)
open Gyre.Reshare.Count (calls_up)
open Gyre.Band.Engine (band good opens ask Outer short_program)
variable {p : Setup} {Q σ α β : Type} {R : Q → Type} (H : Bytes → Out) (E : Rho → Mat)

theorem short_node (ω : Coins p) (s sid j V) : Gyre.Engine.Luck.Short (p.rows * p.N) (node band H E ω s sid j V).1 := by
  have prog (n s1 τ) (kind : Kind p) : Gyre.Engine.Luck.Short n (program band H E n s1 τ kind) := by
    cases kind with
    | keygen c => exact short_program (p := p) H E s1 τ .keygen
    | sign name w B => exact short_program (p := p) H E s1 τ (.sign ⟨fun _ => none, [], name.key.1, name.key.2⟩ w B)
    | reshare old new => exact iteInduction (motive := Gyre.Engine.Luck.Short n) (fun _ => trivial) fun _ => trivial
  unfold node; split
  · exact ((prog ..).run _).mono (Nat.mul_le_mul (min_le_left _ _)
      ((Nat.sub_le _ _).trans ((card_le_univ _).trans (by simp))))
  · trivial
theorem step_asks (hook : Hook p Q R σ) (ω : Coins p) (n x sid mv s z) :
    (Gyre.Reshare.step band H E hook ω n x sid mv s z).Calls Sum.isRight (perMove p) := by
  have one : 1 ≤ p.N := x.party.pos
  have w : p.N ≤ perMove p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have short := short_node H E ω s sid x.party x.view
  unfold Gyre.Reshare.step
  dsimp only
  generalize node band H E ω s sid x.party x.view = c at short
  split
  · trivial
  · trivial
  · exact .ite trivial (Prog.Calls.bind_le (a := p.N * 1) (b := 0) (.each fun _ => .ite (.call_one _) trivial) (fun _ => trivial) (by simpa))
  · refine .ite trivial ?_
    split
    · rw [show c.1 = _ from ‹c.1 = Plan.sum _ _›] at short
      refine .ite (.map (.mono (calls_mapM_le (k := p.N) _ (fun i => ?_) _) ?_)) trivial
      · split
        · refine .ite (.mono (calls_foldlM_le (k := 1) _ (fun _ _ => .map (.call_one _)) _ _) ?_) trivial
          rw [mul_one, length_toList]; exact (card_le_univ _).trans (by simp)
        · trivial
      · rw [List.length_range]; exact Nat.mul_le_mul_right _ (short.1.trans (Nat.le_succ _))
    · trivial
    · exact .map (.mono (.call_one _) (one.trans w))
    all_goals first | trivial | exact .ite (.map (.mono (calls_up _) (Nat.zero_le _))) trivial | skip
    split
    · trivial
    · exact .ite (.map (.mono (calls_up _) (Nat.zero_le _))) trivial
theorem answer_asks (hook : Hook p Q R σ) (ω : Coins p) (mv s) (hm : ¬ hashes mv) :
    (Gyre.Reshare.answer band H E hook ω mv s).Calls Sum.isRight (perMove p) := by
  have w (i : Party p) : 1 ≤ perMove p := Nat.mul_pos (Nat.succ_pos _) i.pos
  unfold Gyre.Reshare.answer
  split
  · exact (hm rfl).elim
  · rename_i x _ _; exact .ite (.map (.mono (.call_one _) (w x.2.2.2.2.1))) trivial
  · trivial
  · trivial
  · split
    · trivial
    · rename_i x _ _ _ _ _ _
      exact .ite (Prog.Calls.bind_le (a := 1) (b := 0) (.call_one _) (fun _ => trivial) (w (Proc.party ‹_›))) trivial
    · generalize Proc.members _ = M
      cases M
      · trivial
      · exact step_asks ..
/-- Under a layer with no private oracle, both layers together make few calls of oracles. -/
theorem own_comp {J G : Type} {RG : G → Type} (g N : ℕ) (L' : Outer H E J RG β) (e : IsEmpty L'.Z)
    (A : Unit → Adversary p) {M : ℕ} (hM : Sends hashes A M) : ((bandLayer (p := p) H E g N).comp L').Own hashes
      (Sum.elim (fun _ => false) fun _ => true) A (perMove p * (M + 2)) := by
  have right0 {γ : Type} (c : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := Ask.Reply (p := p)) c).Calls
      (Sum.elim (fun _ => false) fun _ => true) 0 := by
    induction c with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (e.false z).elim]
  have inner {γ : Type} {c} {m : ℕ} (h : Prog.Calls Sum.isRight c m) (s) : (Prog.serve (α := γ) (L'.inner (Ask.Reply (p := p))) c s).Calls
      (Sum.elim (fun _ => false) fun _ => true) (1 * m) :=
    Prog.Calls.serve (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) _ ⟨fun i => ?_, fun x s hx _ => ?_, fun a s _ => ?_⟩
  · exact Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (m := 0) (.map (.sample _ _)) _)) (Nat.zero_le _)).law
  · exact Law.calls_iff.1 (Prog.Calls.map ((inner (.map (answer_asks H E _ _ x _ hx)) _).mono (by simp))).law
  · exact ((inner (m := 0) (.pure _ _) _).bind_le (fun _ => right0 _) (Nat.zero_le _)).law
theorem band_run (g N : ℕ) {p : Setup} (𝒜 : Adversary p) (pk) :
    (bandLayer H E g N).run (fun _ => 𝒜) pk = toBand H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Coins p))) (funext fun ω => aside_beside Ask.law
    (fun k : Online.Key × Coins p => Gyre.Reshare.answer band H E (planted band H E g N k.1.1.1 k.1.2 ask k.2) k.2) 𝒜 (pk, ω) _ (·.2))
theorem staysQuantum : StaysQuantum := fun p H E g N => by
  refine ⟨band_run H E g N, ?_⟩
  · intro J G β RG _ L' hz A q d h M caps sends
    let L := (bandLayer (p := p) H E g N).comp L'
    have one : Law.Pointwise hashes (Sum.elim (fun _ => false) fun _ => true) 1 L.host := fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl (.inl x))) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A L hashes (fun _ => false) q d h _
      (own_comp H E g N L' hz A.shadow sends)).1 1 caps one
    rw [Nat.one_mul] at w
    obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
    have s (j) := (s' j).trans ((s'' j).aside L.ν)
    refine ⟨b, fun j => ?_⟩
    rw [← Hop.run_comp]; exact s j
theorem againstQuantum_of (hA : ToMiddleAll) : AgainstQuantum := fun p H E A NG N a q d k L caps ha hL => by
  have l := luck_nonneg p
  have rule : Search.Resists hashes (A.shadow ()) 1 (p.T * a) (luck p) ((8 * d * q + 2 * (k + p.T * a)) * luck p) :=
    fun W X Z Y V Γ ε' R o m f => by
      refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.T * a) (luck p) W X Z Y V Γ ε' R o m f).trans
        (ENNReal.ofReal_le_ofReal ((roots_le (by positivity) (by positivity)).trans_eq ?_))
      push_cast; ring
  refine (hA p band good H E _ NG N).trans (add_le_add ?_ (luckRule band H E _ (by positivity) ha rule))
  simp only [middle_band H E _ N good opens]
  refine (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (starts H E g N _) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Gyre.Band.Reshare
