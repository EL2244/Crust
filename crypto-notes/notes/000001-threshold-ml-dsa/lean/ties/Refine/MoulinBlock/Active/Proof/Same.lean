import Refine.MoulinBlock.Active.Statement
import Refine.MoulinBlock.Proof.GameOnline
import Refine.MoulinBlock.Proof.Joint
import Refine.MoulinBlock.Proof.Sets
import Refine.MoulinUnaided.Active.Proof
/-! # The machines on code follow the model's under the active network -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.MoulinBlock.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open Refine.MoulinUnaided (Setup KeyingFits Sized InPrime)
open Refine.MoulinUnaided.Active (near_via inPrime_zero inPrime_held small_zero wide_le wide_zero)
open IdealSigner (Oracle)
open Refine.Feed
section
variable [Grade] (S : Setup) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ)

def Rel (i : ℕ) (m : Machine × Set ℕ) (s : State × Set ℕ) : Prop := Played.Link i m.1 s.1 ∧ m.2 = s.2
theorem step_near (ok : S.lenient) (i k x r m s) (e : Rel i m s) :
    Near (.random Oracle.law) (fun z => .ask (.inl (.inl (.inl z))) .ret) (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2)
      ((heard Q T L n).step i k x r m) (step S Q T i k x s) := by
  obtain ⟨m, u⟩ := m; obtain ⟨⟨m', κ⟩, _⟩ := s; obtain ⟨⟨rfl, h⟩, e⟩ := e; obtain rfl : u = _ := e
  refine near_via (Q := (Oracle ⊕ Want Q T.engine) ⊕ Act Block.rounds Val F)
    (R := Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans Block.rounds)) (ora := fun z => .ask (.inl (.inl z)) .ret) ?_ (fun _ => rfl)
    fun x => by rcases x with (_ | _) | _ <;> rfl
  refine Near.ite (fun _ => .pure ⟨rfl, ⟨rfl, h⟩, rfl⟩) fun _ => Near.right _ fun b => Near.ite (fun _ => ?_) fun _ => .pure ⟨rfl, ⟨rfl, h⟩, rfl⟩
  exact ((Played.near_step S (fun h => near_fed _ h) h ok x).via (pass Q T.engine) fun _ => rfl).bind
    fun _ _ e => .pure ⟨e.1, e.2, rfl⟩
theorem ruled_alike : modelWith (machines S Q T L n) (wired (board Q T L n)) = capped _ Q := by
  simp only [modelWith, wired, board, capped, started_plain, started_back]
  congr 1
  funext w i n x
  cases x <;> simp
end
theorem sameGame : SameGame := fun S Q Z C R T L n α K₀ X κ σ _ _ _ party F₀ Ψ win A ok => by
  have one : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (_root_.MoulinBlock.Active.game win A) (game S win A) := by
    unfold game _root_.MoulinBlock.Active.game
    rw [← ruled_alike]
    refine near_via (readGame_near (E := .random Oracle.law) (P := heard Q T L n) (Γ := T.suite) (Rel := Rel)
      (first := fun _ m => ((m.1, fun _ => none), m.2)) (step := fun i k x _ m => step S Q T i k x m) (fun z => .ask (.inl z) .ret) (step_near S Q T L n ok)
      (fun _ _ => ⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩) (board Q T L n) C (logged win) (upward A)) (fun _ => rfl) fun x => ?_
    rcases x with ((_ | (_ | _) | _) | _) | _ <;> rfl
  have two : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq
      (_root_.MoulinUnaided.Crossed.gated party (_root_.MoulinBlock.Active.game win A)) (_root_.MoulinUnaided.Crossed.gated party (game S win A)) :=
    (one.serve (_root_.MoulinUnaided.Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) _).bind
      fun _ _ e => .pure (by dsimp only; rw [e.1, e.2])
  exact (Near.pr (Near.right _ fun ⟨keys, cap⟩ => two.via _ fun _ => rfl)).symm
theorem laid : Laid := fun wide _ S T Z C R _ => congrArg _ (funext (Joint.layout_eq wide S T Z C R)).symm

section
variable [Grade] {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem keying_prime (b) (t : Job Z C R) (sh f) : let x := keyingOf b t sh f
    (∀ r, InPrime (x.2.2.1 r)) ∧ (∀ r, InPrime (x.2.2.2.1 r)) ∧ InPrime x.2.2.2.2.1 ∧ ∀ r, InPrime (x.2.2.2.2.2 r) := by
  unfold keyingOf
  split
  exacts [⟨fun _ => inPrime_held _ _, fun _ => inPrime_held _ _, inPrime_held _ _, fun _ => inPrime_held _ _⟩,
    ⟨fun _ => inPrime_held _ _, fun _ => inPrime_held _ _, inPrime_zero, fun _ => inPrime_zero⟩,
    ⟨fun _ => inPrime_zero, fun _ => inPrime_zero, inPrime_zero, fun _ => inPrime_zero⟩]
theorem trim_fits {t live r} {x : Fetched} (h : Fits x) : Fits (trim t live r x) := fun a => by
  show size (ite _ _ _ : Pair).1 ≤ _ ∧ size (ite _ _ _ : Pair).2 ≤ _
  split_ifs
  exacts [h a, ⟨small_zero, small_zero⟩]
theorem trim_keying {t live r} {x : Fetched} (h : KeyingFits (keyed x)) : KeyingFits (keyed (trim t live r x)) := by
  cases t
  exacts [h, ⟨h.1, h.2.1, h.2.2.1, inPrime_zero, fun _ => inPrime_zero⟩, ⟨h.1, h.2.1, h.2.2.1, inPrime_zero, fun _ => inPrime_zero⟩]
theorem kept_fits {P : Fetched → Prop} {C t live f i} (h₀ : P default) (h : P (trim t live (∃ c ∈ t.receivers, i ∈ c.parties) (f i))) :
    P (Joined.kept C t live f i) := by
  unfold Joined.kept; split_ifs; exacts [h, h₀]
theorem default_fits : Fits default ∧ KeyingFits (keyed default) := by
  have p {κ : Type} (r : _root_.MoulinUnaided.Held κ) (h : ∀ k, r.2.1 k = 0) : InPrime r := fun k => ⟨0, (h k).trans (map_zero _).symm⟩
  exact ⟨fun _ => ⟨Finset.sup_le fun _ _ => Nat.zero_le _, Finset.sup_le fun _ _ => Nat.zero_le _⟩,
    wide_le (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _, fun _ => p _ fun _ => rfl, fun _ => p _ fun _ => rfl, p _ fun _ => rfl,
    fun _ => p _ fun _ => rfl⟩
end
theorem takes : Takes := by
  intro g
  refine ⟨fun Z C R v e f hf i => ?_, fun Z C ρ ok ne => ?_⟩
  · obtain ⟨d, hd, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
    obtain ⟨u, hu, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
    have zero : size (0 : Pair).1 ≤ 2 ^ 62 ∧ size (0 : Pair).2 ≤ 2 ^ 62 := ⟨small_zero, small_zero⟩
    have fit : ∀ e ∈ (dither kit.d₁ kit.d₂).support, size e.1 ≤ 2 ^ 62 ∧ size e.2 ≤ 2 ^ 62 := by
      obtain ⟨k⟩ := g; cases k <;> exact fitting _
    have hd (a) : size (d a).1 ≤ 2 ^ 62 ∧ size (d a).2 ≤ 2 ^ 62 := by
      unfold Joined.dithers at hd
      split at hd
      · exact fit _ (Refine.MoulinUnaided.each_mem hd a)
      · rw [(PMF.mem_support_pure_iff ..).1 hd]; exact zero
    have hu (j a) : size (u.2 j a).1 ≤ 2 ^ 62 ∧ size (u.2 j a).2 ≤ 2 ^ 62 := by
      obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
      exact fit _ (Refine.MoulinUnaided.each_mem (Refine.MoulinUnaided.each_mem hw j) a)
    clear hf
    refine kept_fits (P := fun f => Fits f ∧ KeyingFits (keyed { f with wide := 0 }) ∧ ((∀ j l, (e.wide j l).natAbs ≤ 2 ^ 61) → KeyingFits (keyed f)))
      ⟨default_fits.1, ⟨wide_zero, default_fits.2.2⟩, fun _ => default_fits.2⟩ ?_
    have both {t live r} {x : Fetched} {p : Prop} (a : p → size (Refine.MoulinUnaided.wideValues x.wide) ≤ 2 ^ 61) (b : KeyingFits (keyed { x with wide := 0 })) :
        KeyingFits (keyed { trim t live r x with wide := 0 }) ∧ (p → KeyingFits (keyed (trim t live r x))) :=
      ⟨⟨wide_zero, (trim_keying (t := t) (live := live) (r := r) b).2⟩, fun h => trim_keying ⟨a h, b.2⟩⟩
    refine ⟨trim_fits fun a => ?_, both (fun hw => ?_) ⟨wide_zero, ?_⟩⟩
    · simp only [deliver]
      split_ifs
      exacts [hd a, hu _ _]
    · dsimp only
      split_ifs
      · cases Z.member e.t.old i
        exacts [wide_zero, wide_le (fun _ => hw _ _) fun _ => hw _ _]
      · exact wide_zero
    · dsimp only [keyed]
      cases Z.member e.t.old i
      exacts [⟨fun _ => inPrime_zero, fun _ => inPrime_zero, inPrime_zero, fun _ => inPrime_zero⟩, keying_prime _ _ _ _]
  · rcases ok.2 ρ with h | h
    exacts [⟨h.2.1, h.2.2.1⟩, absurd h.1 ne.ne_empty]
end Refine.MoulinBlock.Active
