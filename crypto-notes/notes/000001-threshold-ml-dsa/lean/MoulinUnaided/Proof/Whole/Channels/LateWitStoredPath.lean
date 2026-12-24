import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitStep
open _root_.Common Moulin.Engine MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical Function
open _root_.Common (Tab lazyT Agrees Ext)
variable {Z β γ : Type} {V : Z → Type} {Ω : (z : Z) → V z}
theorem Walk.split {p : Prog Z V β} {f : β → Prog Z V γ} {b} (h : Walk Ω (p >>= f) b) :
    ∃ a, Walk Ω p a ∧ Walk Ω (f a) b := by
  induction p with
  | ret a => exact ⟨a, .ret a, h⟩
  | draw q g ih => cases h with | draw x hx h => exact (ih x h).imp fun _ h => ⟨.draw x hx h.1, h.2⟩
  | ask z g ih => cases h with | ask h => exact (ih _ h).imp fun _ h => ⟨.ask h.1, h.2⟩
theorem Walk.each {n : ℕ} {f : Fin n → Prog Z V β} {v : Fin n → β} (h : ∀ i, Walk Ω (f i) (v i)) :
    Walk Ω (Common.each n f) v := by
  induction n with
  | zero => rw [show v = Fin.elim0 from Subsingleton.elim _ _]; exact .ret _
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind (Fin.cons_self_tail v ▸ .ret _))
theorem Walk.tabled {ν : (z : Z) → PMF (V z)} (hΩ : ∀ z, Ω z ∈ (ν z).support) {p : Prog Z V β} {a} (h : Walk Ω p a)
    (T : Tab V) (hT : Agrees T Ω) : ∃ T', (a, T') ∈ (lazyT ν p T).support ∧ Agrees T' Ω := by
  induction h generalizing T with
  | ret a => exact ⟨T, (PMF.mem_support_pure_iff _ _).2 rfl, hT⟩
  | draw b hb _ ih => exact (ih T hT).imp fun _ h => ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h.1⟩, h.2⟩
  | @ask z g a _ ih =>
    cases hz : T z with
    | some v => rw [lazyT_ask_some g hz, ← hT z v hz]; exact ih T hT
    | none =>
      rw [lazyT_ask_none g hz]
      refine (ih (update T z (some (Ω z))) fun z' v h => ?_).imp fun _ h =>
        ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨Ω z, hΩ z, h.1⟩, h.2⟩
      by_cases e : z' = z
      · subst e; rw [update_self] at h; exact Option.some.inj h
      · rw [update_of_ne e] at h; exact hT z' v h
theorem asked {ν : (z : Z) → PMF (V z)} (hΩ : ∀ z, Ω z ∈ (ν z).support) (z : Z) (f : V z → β) (T : Tab V) (hT : Agrees T Ω) :
    ∃ T', (f (Ω z), T') ∈ (lazyT ν (.ask z fun v => .ret (f v)) T).support ∧ Agrees T' Ω ∧ T' z = some (Ω z) := by
  cases hz : T z with
  | some v =>
    rw [lazyT_ask_some _ hz, hT z v hz]
    exact ⟨T, (PMF.mem_support_pure_iff _ _).2 rfl, hT, hz⟩
  | none =>
    rw [lazyT_ask_none _ hz]
    refine ⟨_, (PMF.mem_support_bind_iff _ _ _).2 ⟨Ω z, hΩ z, (PMF.mem_support_pure_iff _ _).2 rfl⟩, fun z' v h => ?_, update_self ..⟩
    by_cases e : z' = z
    · subst e; rw [update_self] at h; exact Option.some.inj h
    · rw [update_of_ne e] at h; exact hT z' v h
end MoulinUnaided.Engine.Witness.Walk

namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open _root_.Common (Tab lazyT Agrees Two ofCoins)
open _root_.Common (Nothing)
open MoulinUnaided.Whole.Pairwise.Path (walk_inside)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G}

abbrev Answers (k : Kit G) := (y : Empty ⊕ (linked k idle).Z) → Two Nothing (linked k idle).V y
def Step (Ω : Answers k) (s s' : (linked k idle).σ) : Prop := ∃ x r, Walk Ω ((linked k idle).host x s) (r, s')
abbrev Steps (Ω : Answers k) := Relation.ReflTransGen (Step Ω)
variable {Ω : Answers k} {s s' : (linked k idle).σ}
theorem steps_of {β : Type} {p : Hub k β} {a} (h : Under Ω (linked k idle).host p s a s') : Steps Ω s s' := by
  induction p generalizing s with
  | ret b => cases h; exact .refl
  | draw q g ih => cases h with | draw b _ h => exact ih b h
  | ask x g ih =>
    obtain ⟨r, h1, h2⟩ := Walk.split (p := (linked k idle).host x s) h
    exact .head ⟨x, r.1, h1⟩ (ih _ h2)

variable (hΩ : ∀ z, Ω (.inr z) ∈ ((linked k idle).ν z).support)
include hΩ
omit hΩ
theorem below_asks (z : Box.Ora) (t) : (below k idle true).host (.move (.base (.up ⟨.ora z, trivial⟩))) t =
    .ask (.inr (.inl z)) fun v => .ret ((some ((v, none), []), []), t) := by
  have e (w) : Engine.answer (F := MoulinUnaided.Whole.LatticeCommit.face (MoulinUnaided.Whole.CheckLayer.face G)) (ρ k) t.1.1.1 (real (ρ k) t.1.1.1) (.base (.up ⟨.ora z, trivial⟩)) w =
      (fun r => (some r, w)) <$> Coin.call (Top.base (F := MoulinUnaided.Whole.LatticeCommit.face (MoulinUnaided.Whole.CheckLayer.face G)) (.up ⟨.ora z, trivial⟩)) := if_pos ⟨_, rfl⟩
  change _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _ ((ofCoins (Engine.answer _ _ _ _ _)).serve _ _)) _) _ = _
  rw [e]
  rfl
theorem dig_asks {E : Setup} {It Pad Share Long I Q α : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad]
    [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes E It Pad Share Long} {nb} {Λ : Game I R α}
    {B : Stack E It Pad Share Long Λ.σ R} {x b t z} {f : Λ.V z → R x} (h : B.free x = true)
    (e : Λ.host x t = .ask (.inr z) fun v => .ret (f v, t)) :
    (MoulinUnaided.Whole.DigestLayer.game A nb Λ B).host (.free x) (b, t) = .ask (.inr z) fun v => .ret (some (f v), b, t) := by
  show _ <$> (ofCoins (MoulinUnaided.Whole.DigestLayer.layer A B nb (.free x) b)).serve Λ.host t = _
  rw [MoulinUnaided.Whole.DigestLayer.layer, if_pos h]
  show _ <$> (Λ.host x t).bind _ = _
  rw [e]
  rfl
theorem keyed_asks {E : Setup} {T : Kinds} {I Q α : Type} {R : Q → Type} {B : Net E T I R}
    {N : Hosts E} {Λ : Game I R α} {S : Sight B Λ.σ} {K nb g x d u m t v z} {f : Λ.V z → R x} (h : B.free x = true)
    (e : Λ.host x t = .ask (.inr z) fun v => .ret (f v, t)) :
    (keyed N K nb g Λ S).host (.ora x) (d, u, m, t, v) = .ask (.inr (.inl z)) fun w => .ret (some (f w), d, u, m, t, v) := by
  show _ <$> (ofCoins (MoulinUnaided.Whole.Pairwise.layer K nb true _ _ (.ora x) u)).serve _ _ = _
  rw [MoulinUnaided.Whole.Pairwise.layer, if_pos h]
  show _ <$> Prog.bind (_ <$> inside Λ (Λ.host x t)) _ = _
  rw [e]
  rfl
end Moulin.Proof.Late.Wit
