import Refine.MoulinUnaided.Active.Statement
import Refine.MoulinUnaided.Proof.GameOnline
import Refine.MoulinUnaided.Proof.Fitting
import Refine.Feed.Proof.Reading
import MoulinUnaided.Refused.Active.Main
import MoulinUnaided.Active.Played
/-! # The machines on code follow the model's under the active network -/
noncomputable section
namespace Refine.MoulinUnaided.Active
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined _root_.MoulinUnaided.Active Classical Function
open OneKey (Tools Stream AtCaps)
open EngineWire (Limits naming)
open IdealSigner (Oracle)
open Refine.Feed
variable (S : Setup) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

theorem near_via {O Q Q' α α' : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type} {E : Env O RO} {ora : (z : O) → Prog Q R (RO z)}
    {ora' : (z : O) → Prog Q' R' (RO z)} {Rel : α → α' → Prop} {p p'} {v v' : (x : Q) → Prog Q' R' (R x)} (e : Near E ora Rel p p')
    (hv : ∀ z, (ora z).via v = ora' z) (same : ∀ x, v' x = v x) : Near E ora' Rel (p.via v) (p'.via v') :=
  funext same ▸ e.via v hv
def Rel (i : ℕ) (m : Machine × Set ℕ) (s : State × Set ℕ) : Prop := Played.Link i m.1 s.1 ∧ m.2 = s.2
theorem step_near (ok : S.lenient) (i k x r m s) (e : Rel i m s) :
    Near (.random Oracle.law) (fun z => .ask (.inl (.inl (.inl z))) .ret) (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2)
      ((heard Q T L n).step i k x r m) (step S Q T i k x s) := by
  obtain ⟨m, u⟩ := m; obtain ⟨⟨m', κ⟩, _⟩ := s; obtain ⟨⟨rfl, h⟩, e⟩ := e; obtain rfl : u = _ := e
  refine near_via (Q := (Oracle ⊕ JoinedWhole.Want Q T.engine) ⊕ Act rounds Val F)
    (R := Two (Two Oracle.Answer (JoinedWhole.Want.Ans Q T.engine)) (Act.Ans rounds)) (ora := fun z => .ask (.inl (.inl z)) .ret) ?_ (fun _ => rfl)
    fun x => by rcases x with (_ | _) | _ <;> rfl
  refine Near.ite (fun _ => .pure ⟨rfl, ⟨rfl, h⟩, rfl⟩) fun _ => Near.right _ fun b => Near.ite (fun _ => ?_) fun _ => .pure ⟨rfl, ⟨rfl, h⟩, rfl⟩
  exact ((Played.near_step S (fun h => near_fed _ h) h ok x).via (JoinedWhole.pass Q T.engine) fun _ => rfl).bind
    fun _ _ e => .pure ⟨e.1, e.2, rfl⟩
theorem rules : modelWith (machines S Q T L n) (wired (board Q T L n)) = capped _ Q := by
  simp only [modelWith, wired, _root_.MoulinUnaided.Active.board, capped, started_plain, started_back]
  congr 1
  funext w i n x
  cases x <;> simp
theorem sameGame : SameGame := fun S Q Z C R T L n α K₀ X κ σ _ _ _ party F₀ Ψ win A ok => by
  have one : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (_root_.MoulinUnaided.Active.game win A) (game S win A) := by
    unfold game _root_.MoulinUnaided.Active.game
    rw [← rules]
    exact (readGame_near (E := .random Oracle.law) (Rel := Rel) (fun z => .ask (.inl z) .ret) (step_near S Q T L n ok)
      (fun _ _ => ⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩) (board Q T L n) C (logged win) (upward A)).via _ fun _ => rfl
  have two : Near (.random Oracle.law) (fun z => .ask (.inl (.inl z)) .ret) Eq (Crossed.gated party (_root_.MoulinUnaided.Active.game win A))
      (Crossed.gated party (game S win A)) :=
    (one.serve (Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) _).bind fun _ _ e => .pure (by dsimp only; rw [e.1, e.2])
  exact (Near.pr (Near.right _ fun ⟨keys, cap⟩ => two.via _ fun _ => rfl)).symm
theorem carried : Carried := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w q d b S a ok h₁ h₂ h₃ h₄ h₅ => by
  unfold forgery; rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact Refused.Active.active_secure Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d b a h₁ h₂ h₃ h₄ h₅
theorem figured : Figured := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w q d b S ε ε' ok h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
  unfold forgery; rw [sameGame S Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact (Refused.Active.active_numbers Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d b ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).2
theorem playable : Playable := fun S T num msg K₀ X κ σ _ _ _ party F₀ Ψ a b ok h₁ h₂ h₃ h₄ => by
  unfold forgery
  rw [sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok, sameGame S _ _ _ _ T _ _ _ K₀ X κ σ party F₀ Ψ _ _ ok]
  exact (active_passes T num msg K₀ X κ σ party F₀ Ψ a b h₁ h₂ h₃ h₄).imp_right fun h =>
    h.trans_le (by apply Refused.Active.larger.1)

theorem inPrime_zero {κ : Type} : InPrime (0 : Held κ) := fun _ => ⟨0, (map_zero _).symm⟩
theorem inPrime_held {ι : Type} (b) (r : Box.Row ι Fp) : InPrime (held b r) := fun _ => ⟨_, rfl⟩
theorem small_zero {m c : ℕ} : size (0 : Fin m → ℤ) ≤ c := Finset.sup_le fun _ _ => Nat.zero_le _
theorem keying_prime (b) (t : Job Z C R) (sh f) : let x := keyingOf b t sh f
    (∀ r, InPrime (x.2.2.1 r)) ∧ (∀ r, InPrime (x.2.2.2.1 r)) ∧ InPrime x.2.2.2.2.1 ∧ ∀ r, InPrime (x.2.2.2.2.2 r) := by
  unfold keyingOf
  split
  exacts [⟨fun _ => inPrime_held _ _, fun _ => inPrime_held _ _, inPrime_held _ _, fun _ => inPrime_held _ _⟩,
    ⟨fun _ => inPrime_held _ _, fun _ => inPrime_held _ _, inPrime_zero, fun _ => inPrime_zero⟩,
    ⟨fun _ => inPrime_zero, fun _ => inPrime_zero, inPrime_zero, fun _ => inPrime_zero⟩]
theorem wide_le {w : Wide ℤ} {c : ℕ} (h₁ : ∀ j, (w.1 j).natAbs ≤ c) (h₂ : ∀ j, (w.2 j).natAbs ≤ c) : size (wideValues w) ≤ c :=
  Finset.sup_le fun j _ => by
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · rw [wideValues, Fin.append_left]; exact h₁ _
    · rw [wideValues, Fin.append_right]; exact h₂ _
theorem wide_zero {c : ℕ} : size (wideValues (0 : Wide ℤ)) ≤ c := wide_le (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _
theorem trim_fits {t live r} {x : Fetched} (h : Fits x) : Fits (trim t live r x) := fun a => by
  show size (ite _ _ _ : Pair).1 ≤ _ ∧ size (ite _ _ _ : Pair).2 ≤ _
  split_ifs
  exacts [h a, ⟨small_zero, small_zero⟩]
theorem trim_keying {t live r} {x : Fetched} (h : KeyingFits x) : KeyingFits (trim t live r x) := by
  cases t
  exacts [h, ⟨h.1, h.2.1, h.2.2.1, inPrime_zero, fun _ => inPrime_zero⟩, ⟨h.1, h.2.1, h.2.2.1, inPrime_zero, fun _ => inPrime_zero⟩]
theorem kept_fits {P : Fetched → Prop} {C t live f i} (h₀ : P default) (h : P (trim t live (∃ c ∈ t.receivers, i ∈ c.parties) (f i))) :
    P (kept C t live f i) := by
  unfold kept; split_ifs; exacts [h, h₀]
theorem default_fits : Fits default ∧ KeyingFits default := by
  have p {κ : Type} (r : Held κ) (h : ∀ k, r.2.1 k = 0) : InPrime r := fun k => ⟨0, (h k).trans (map_zero _).symm⟩
  exact ⟨fun _ => ⟨Finset.sup_le fun _ _ => Nat.zero_le _, Finset.sup_le fun _ _ => Nat.zero_le _⟩,
    wide_le (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _, fun _ => p _ fun _ => rfl, fun _ => p _ fun _ => rfl, p _ fun _ => rfl,
    fun _ => p _ fun _ => rfl⟩
theorem takes : Takes := by
  refine ⟨fun Z C R v e f hf i => ?_, fun x hx => (Engine.Base.foldl_size _ 155 (fun _ => Engine.draw_size) _ (pure 0) 0
    (fun y hy => by rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl) _ hx).trans (by decide +kernel), fun Z C ρ ok ne => ?_⟩
  · obtain ⟨d, hd, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
    obtain ⟨u, hu, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
    have zero : size (0 : Pair).1 ≤ 2 ^ 62 ∧ size (0 : Pair).2 ≤ 2 ^ 62 := ⟨small_zero, small_zero⟩
    have hd (a) : size (d a).1 ≤ 2 ^ 62 ∧ size (d a).2 ≤ 2 ^ 62 := by
      unfold Joined.dithers at hd
      split at hd
      · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
        exact fitting _ _ (each_mem (each_mem hw a.1) a.2)
      · rw [(PMF.mem_support_pure_iff ..).1 hd]; exact zero
    have hu (j a b) : size (u.2 j a b).1 ≤ 2 ^ 62 ∧ size (u.2 j a b).2 ≤ 2 ^ 62 := by
      obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
      exact fitting _ _ (each_mem (each_mem (each_mem hw j) a) b)
    clear hf
    refine kept_fits (P := fun f => Fits f ∧ KeyingFits { f with wide := 0 } ∧ ((∀ j l, (e.wide j l).natAbs ≤ 2 ^ 61) → KeyingFits f))
      ⟨default_fits.1, ⟨wide_zero, default_fits.2.2⟩, fun _ => default_fits.2⟩ ?_
    have both {t live r} {x : Fetched} {p : Prop} (a : p → size (wideValues x.wide) ≤ 2 ^ 61) (b : KeyingFits { x with wide := 0 }) :
        KeyingFits { trim t live r x with wide := 0 } ∧ (p → KeyingFits (trim t live r x)) :=
      ⟨⟨wide_zero, (trim_keying (t := t) (live := live) (r := r) b).2⟩, fun h => trim_keying ⟨a h, b.2⟩⟩
    refine ⟨trim_fits fun a => ?_, both (fun hw => ?_) ⟨wide_zero, ?_⟩⟩
    · simp only [deliver]
      split_ifs
      exacts [hd a, hu _ _ _]
    · dsimp only
      split_ifs
      · cases Z.member e.t.old i
        exacts [wide_zero, wide_le (fun _ => hw _ _) fun _ => hw _ _]
      · exact wide_zero
    · dsimp only
      cases Z.member e.t.old i
      exacts [⟨fun _ => inPrime_zero, fun _ => inPrime_zero, inPrime_zero, fun _ => inPrime_zero⟩, keying_prime _ _ _ _]
  · rcases ok.2 ρ with h | h
    exacts [⟨h.2.1, h.2.2.1⟩, absurd h.1 ne.ne_empty]
end Refine.MoulinUnaided.Active
