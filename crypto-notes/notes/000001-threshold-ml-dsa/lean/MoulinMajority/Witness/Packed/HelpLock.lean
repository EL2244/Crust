import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem help_elim_inr {α β γ : Type} (o : Option α) (v : β) (g : α → γ) (f : β)
    (h : Option.elim o (Sum.inr v) (fun x => Sum.inl (g x)) = Sum.inr f) : f = v := by
  cases o <;> simp_all

theorem help_take_inr {a : PrepRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {m : Outgoing G (PartyState G)} {bd : Message G} {f : PreCommit G (PrepResult G)}
    (hw : a.wait = some k) (hl : a.log.head? = some (m, bd)) (hs : m.spread = false)
    (h : a.take tags apart r p = some (.inr f)) : f = k r r.list := by
  simp only [Run.take, hw, hl, Option.bind_eq_bind, Option.bind_some, hs, Bool.false_eq_true, if_false] at h
  have h' := Option.some.inj h
  split_ifs at h' with h1
  exact help_elim_inr _ _ _ _ h'

theorem help_take_some {a : PrepRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {m : Outgoing G (PartyState G)} {bd : Message G}
    (hw : a.wait = some k) (hl : a.log.head? = some (m, bd)) : (a.take tags apart r p).isSome := by
  simp [Run.take, hw, hl]

theorem help_pure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem help_bind {α β : Type} (p : PMF α) (f : α → PMF β) : (p >>= f) = p.bind f := rfl

theorem help_reply_ends {ρ : Task G → Plan} {U : Above G} (μ : Mode G (Laws U)) (w : World G) (σ : U.σ) {c : ℕ}
    {a : PrepRun G} (hc : w.runs[c]? = some a) {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {m : Outgoing G (PartyState G)}
    {bd : Message G} (hw : a.wait = some k) (hl : a.log.head? = some (m, bd)) (hs : m.spread = false) (hkept : a.result = none)
    (hn : a.transcript.past.length ≠ 0) (hf : ∀ r, k r r.list = .fail) (r : Broadcast G) (p : Private G) :
    ∀ y ∈ (step ρ μ (.reply c r p) (w, σ)).support, ∃ b ∈ y.2.1.runs[c]?, b.wait = none ∧ b.result = none := by
  intro y hy
  have hlt : c < w.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  have hset : ∀ (W : World G) (b : PrepRun G), W.runs = w.runs.set c b → b.wait = none → b.result = none →
      ∃ b' ∈ W.runs[c]?, b'.wait = none ∧ b'.result = none :=
    fun W b hW h1 h2 => ⟨b, by rw [hW]; exact List.getElem?_set_self hlt, h1, h2⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (help_take_some (tags := w.tags)
    (apart := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (r := r) (p := p) hw hl)
  simp only [step, answer, hc, hx, hn, false_and, if_false] at hy
  cases x with
  | inl s =>
    simp only [StateT.run_pure, PMF.support_map, help_pure, PMF.support_pure, Set.image_singleton,
      Set.mem_singleton_iff] at hy
    subst hy
    exact hset _ _ rfl rfl hkept
  | inr f =>
    rw [help_take_inr hw hl hs hx, hf] at hy
    simp only [World.settle] at hy
    split at hy
    all_goals try split at hy
    all_goals try split at hy
    all_goals simp [PMF.monad_map_eq_map, help_pure, StateT.run_bind, StateT.run_map, StateT.run_pure] at hy
    all_goals first
      | (subst hy; exact hset _ _ rfl rfl hkept)
      | (obtain ⟨_, _, -, rfl⟩ := hy; exact hset _ _ rfl rfl hkept)
      | (obtain ⟨a1, b, b1, hne, rfl⟩ := hy
         rw [← ne_eq, ← PMF.mem_support_iff, help_bind, PMF.mem_support_bind_iff] at hne
         obtain ⟨p1, -, hp⟩ := hne
         rw [PMF.mem_support_map_iff] at hp
         obtain ⟨p2, -, he⟩ := hp
         simp only [Prod.mk.injEq] at he
         obtain ⟨⟨-, rfl⟩, -⟩ := he
         exact hset _ _ rfl rfl hkept)
end MoulinMajority.Packed.Wit
