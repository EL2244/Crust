import Gyre.Async.Links.Proof.StrayIdeal
import Adaptive.Records.Proof.Static
import Gyre.Async.Main
/-! # The joined bounds -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Classical
section
variable {L : Type} {G : Arena L} {κ : Code G}
theorem fits {K C T : Type} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] {Λ : Link (net κ) K C T} {A : Λ.Foe} {s d h m}
    (hA : A.Meets Link.keyed (Law.Plain Link.queried · 1) s d h) (hm : ∀ v, Law.Calls opens'' (A.shadow v) m) (last S) :
    Link.Fits (world G last S) A (fun _ => true) s d h m where
  grows := grows κ
  counts := hA
  opens v := remark (hm v) (by rintro (_ | _ | _ | _ | _) <;> rfl)
  oracle y σ := by
    simp only []
    rcases G.refusal y with _ | r
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  tabled := ⟨{ Ω := Unit, μ := MeasureTheory.Measure.dirac (), part := fun _ => world G last S, still := fun _ _ _ _ => ⟨_, rfl⟩
               mean := fun _ _ _ => by simp }⟩
theorem linked_of {K C T : Type} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] {Λ : Link (net κ) K C T} {A : Λ.Foe} {s d h m}
    {E a} (f : Link.Fits E A a s d h m) {x : ℝ}
    (e : E.Pr ((net κ).ideal ((simulator 0).run ((Λ.relayFor (Λ.hidden {j | G.cor j})).run A.shadow))) ≤ x) :
    Linked E (Λ.hidden {j | G.cor j}) A s d h m x := by
  refine (lastsFixed _ _ _ _ _ _ _ _ Λ E 0 A _ s d h m f {j | G.cor j} fun _ _ => .rfl).trans (add_le_add_right (add_le_add_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt ?_) _) 2) _) _)
  simp only [Nat.cast_zero, add_zero]
  linarith
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {p : Game.Setup L} {H : Bytes → Common.Out} {Ex : Game.Rho → Arith.Mat}
theorem brief {κ : Code (digests p H Ex)} {𝒜 : Claim.Adversary L} {a ℓ} (s : ∀ b, κ.admits b → Quantum.Lazy.short ℓ b)
    (h : ∀ v, (𝒜 v).Calls (!queries (digests p H Ex) ·) a ∧ (𝒜 v).Calls (strange κ) 0) : Solvers.Brief a ℓ 𝒜 := fun v =>
  ⟨coin_of_le (h v).1 (by rintro (((_ | _ | _ | _) | _ | _) | _) <;> exact id), coin_of_le (h v).2 (by
    rintro (((_ | _ | _ | b) | _ | _) | _) e <;> try cases e
    exact decide_eq_true ⟨b, rfl, fun a => by simp [s b a] at e, by rintro i j rfl; cases e⟩)⟩
theorem overFrames : OverFrames L := by
  intro p H Ex κ strong B 𝒜 η k n a passes hB pl pre six
  filter_upwards [Wide.close_broken (H := H) (Ex := Ex) pre.1 pre.2.1 pre.bounded six (Rule.resists_of_bounded _ n a pre.bounded) strong] with S e
  refine (carries digests_sound κ _ S B 𝒜 η hB pl).trans (add_le_add_left (add_le_add_left ?_ _) _)
  have h₁ := Rule.tagged_of p (c := 0) (by rwa [zero_add])
  have h₂ := first_le p pre.2.2.1 n a
  have h₃ := Bind.unbound_le
  have h₄ : (1 : ℝ) / 2 ^ 138 + 1 / 2 ^ 138 = 1 / 2 ^ 137 := by norm_num
  unfold Setup.luck at h₁
  unfold bound
  linarith
theorem simulated {κ : Code (digests p H Ex)} {strong} {C T : Type} [Fintype T] [Nonempty T]
    (A : _ → Prog ((net κ).Real C T) Real.Reply Forgery) {k ℓ n a passes : ℕ} {η} (hη : 0 < η) (rd : Ready κ k ℓ passes)
    (hn : ∀ v, Law.Calls asks' (A v) n) (ha : ∀ v, Law.Calls moves' (A v) a) :
    ∃ 𝒜, Plays η 𝒜 (translate ((simulator 0).run A)) ∧ Lawful κ 𝒜 k n a ℓ ∧ ∀ᶠ S in Filter.atTop,
      (world _ (broken p H Ex strong) S).Pr ((net κ).ideal ((simulator 0).run A)) ≤
        bound p H Ex S 𝒜 k n a passes strong + chance _ (Misfit κ) S 𝒜 + η := by
  have fr := (frugal _ _ _ _ _ _ _ 0 A).1
  obtain ⟨𝒜, pl, counts⟩ := played digests_sound κ ((simulator 0).run A) n a η hη
    (fun v => remark ((fr v n).1 (fun _ => true) (remark (hn v) (by rintro ((_ | _ | _ | _) | _ | _ | _) <;> rfl)))
      (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl))
    fun v => remark ((fr v a).2.1 (remark (ha v) (by rintro ((_ | _ | _ | _) | _ | _ | _) <;> rfl)))
      (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl)
  have pre : Premises p 𝒜 k n a := ⟨rd.1, rd.2.1, rd.2.2.1, fun v => ⟨coin_of_le (counts v).1 (by
    rintro (((_ | _ | _ | _) | _ | _) | _) <;> exact id), coin_of_le (counts v).2.1 (by
    rintro (((_ | _ | _ | _) | _ | _) | _) <;> exact id)⟩⟩
  exact ⟨𝒜, pl, ⟨pre, brief rd.2.2.2.2 fun v => (counts v).2, fun v => (counts v).2.2⟩, overFrames p H Ex κ strong _ 𝒜 η k n a passes
    (fun v => remark (fr v 0).2.2 (by rintro (_ | _ | _) <;> rfl)) pl pre rd.2.2.2.1⟩
theorem onRecords : OnRecords L := by
  intro p H Ex κ strong C T _ _ A k ℓ n a m passes η hη rd hn ha hm
  obtain ⟨𝒜, pl, pre, e⟩ := simulated (strong := strong) A hη rd hn ha
  refine ⟨𝒜, pl, pre, e.mono fun S e => ?_⟩
  have := realizes _ _ _ _ _ _ _ 0 A (world _ (broken p H Ex strong) S) m (grows κ)
    fun v => remark (hm v) (by rintro (_ | _ | _ | _) <;> rfl)
  simp only [Nat.cast_zero, add_zero] at this
  linarith
theorem onLinks : OnLinks L := by
  intro p H Ex κ strong K C T _ _ _ _ Λ A k ℓ h n a m passes η hη rd hA hn ha hm
  have th := (thriftyFixed _ _ _ _ _ _ _ _ Λ _ 0 A _ 0 0 h m (fits hA hm (broken p H Ex strong) ⊥) (Λ.hidden {j | p.cor j})).2 A.shadow
  obtain ⟨𝒜, pl, pre, e⟩ := simulated (strong := strong) ((Λ.relayFor _).run A.shadow) hη rd
    (fun v => remark ((th v n).1 (fun _ => true) fun j => remark (hn j) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> rfl))
      (by rintro ((_ | _ | _ | _) | _ | _ | _) <;> rfl))
    fun v => remark ((th v a).2 fun j => remark (ha j) (by rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> rfl))
      (by rintro ((_ | _ | _ | _) | _ | _ | _) <;> rfl)
  exact ⟨𝒜, pl, pre, e.mono fun S e => linked_of (fits hA hm _ S) e⟩
end Gyre.Async.Links
