import MoulinMajority.Witness.PackedControls.GameFitLost
import MoulinMajority.Witness.PackedControls.WalkRun
import MoulinMajority.Witness.Runs.Move
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member answerC stepC)
open MoulinMajority.Ablation.Game.Fit (U3 pay3)
open MoulinMajority.Packed.Ablation.Walk (hon num runC ridC γC pC oC LW afterW)
variable {G : Setup} {C : Walk.Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {γ : ℕ → Broadcast G}
  {p : ℕ → Party G → Private G} {v : Party G → ℕ → Pair} {o : Party G → PartyState G}

structure R18 (C : Walk.Copy) (ρ : Task G → Plan) (t : Task G) (T : Table G) (γ : ℕ → Broadcast G) (p : ℕ → Party G → Private G)
    (v : Party G → ℕ → Pair) (o : Party G → PartyState G) (l : List (Party G)) (w : World G) : Prop where
  len : w.runs.length = (hon t).length
  pend : ∀ j ∈ l, w.runs[num t j]? = some (runC C ρ t T γ p v 17 j)
  all : ∀ j ∈ hon t, ∃ a, w.runs[num t j]? = some a ∧ a.party = j ∧ a.transcript.sid = some (ridC t γ) ∧ ownT T a = o j
  tags : ∀ i ∈ hon t, ∀ s k, afterW C ρ t i (LW γ 17) = .send s k → i ∈ s.echo →
    (i, (⟨t, (LW γ 17).reverse⟩ : Transcript G), (s.body (ownT T (runC C ρ t T γ p v 17 i))).entry) ∈ w.tags
  look : w.tables.lookup (ridC t γ) = some T

theorem R18.holds {l : List (Party G)} {w : World G} (h : R18 C ρ t T γ p v o l w) {d : Transcript G} (hd : d.sid = some (ridC t γ))
    {j : Party G} (hj : j ∈ hon t) : w.holds d j = o j := by
  have hnd : (hon t).Nodup := sort_nodup _ _
  obtain ⟨a, ha, has, har, hao⟩ := h.all j hj
  have hlt : num t j < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hget : w.runs[num t j] = a := (List.getElem?_eq_some_iff.1 ha).2
  have hm : w.peerRun d j = some a := by
    unfold World.peerRun
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [has, har, hd], num t j, hlt, hget, fun i hi => ?_⟩
    have hi' : i < (hon t).length := by rw [← h.len]; omega
    obtain ⟨b, hb, hbs, -, -⟩ := h.all _ (List.getElem_mem hi')
    rw [show num t (hon t)[i] = i from hnd.idxOf_getElem i hi', List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb
    rw [hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
    intro hs
    rw [hbs] at hs
    have : num t j = i := by rw [← hs]; exact hnd.idxOf_getElem i hi'
    omega
  unfold World.holds
  rw [hm]
  simp only [Option.elim]
  rw [own_eq_ownT T (by rw [har]; simp [h.look]), hao]

theorem R18.not_sound {l : List (Party G)} {w : World G} (h : R18 C ρ t T γ p v o l w) (hC : G.corrupt = ∅) {d : Transcript G}
    (hd : d.sid = some (ridC t γ)) (hdt : d.task = t) (hk : t.slots ≠ 0)
    (hmis : ¬ ∃ c, ∀ j ∈ t.parties, cut (place t false 11, (count t false).2 - 16) (points t j (o j) false) = curve (deg t) c (G.point j))
    (ρ' : Task G → Plan) : ¬ w.Sound ρ' d := by
  rintro ⟨-, hs⟩
  obtain ⟨hc, -⟩ := hs (by rw [hdt]; exact hk)
  obtain ⟨c', hc'⟩ := hc false
  refine hmis ⟨c', fun j hj => ?_⟩
  have hjh : j ∈ hon t := (Walk.mem_hon t).2 (mem_sdiff.2 ⟨hj, by simp [hC]⟩)
  have := hc' j (by rw [hdt]; simp [holders, hj]) (by simp [hC])
  rw [hdt] at this
  simpa [World.pointsK, h.holds hd hjh, hdt, degree] using this

def ToLost {α : Type} (p : Laws (U3 G) α) : Prop := ∀ s, ∀ r ∈ (p s).support, r.2 = true
theorem tl_bind {α β : Type} {p : Laws (U3 G) α} {f : α → Laws (U3 G) β} (hp : ToLost p) (hf : ∀ a, KeepsLost (f a)) :
    ToLost (p >>= f) := fun s r hr => by
  have hr' : r ∈ ((p s).bind fun y => f y.1 y.2).support := hr
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨y, hy, hr⟩ := hr'
  rw [hp s y hy] at hr
  exact hf y.1 r hr
theorem tl_map {α β : Type} (g : α → β) {p : Laws (U3 G) α} (hp : ToLost p) : ToLost (g <$> p) := by
  rw [← bind_pure_comp]; exact tl_bind hp fun a => kl_pure _
theorem tl_lose {α : Type} (x : α) : ToLost ((fun s => pure (x, (U3 G).lose s)) : Laws (U3 G) α) := fun s r hr => by
  have hr' : r ∈ (PMF.pure (x, (U3 G).lose s)).support := hr
  rw [PMF.mem_support_pure_iff] at hr'; rw [hr']; rfl

theorem pass_lost {μ : Mode G (Laws (U3 G))} (hμ : LostMode μ) {ρ' : Task G → Plan} {aim : Aim G} {k0 : ℕ}
    (hfirst : ∀ w a κ, μ.firstCommit w a κ = (mode' ρ' (U3 G) true aim k0).firstCommit w a κ) {w : World G} {a : PrepRun G} {κ : PrepResult G}
    {I : SessionId G} (hI : a.transcript.sid = some I) (hp : w.committed.lookup I = none) (hns : ¬ w.Sound ρ' a.transcript) :
    ToLost (World.commit w μ a κ) := by
  rw [pass_eq μ w (κ := κ) hI]
  refine tl_bind ?_ fun w' => kl_map _ (hμ.enter _)
  unfold World.firstAt
  rw [if_neg (by simp [hp])]
  refine tl_map _ ?_
  rw [hfirst]
  simp only [mode', hns, not_false_eq_true, and_self, if_true]
  exact tl_lose _
end MoulinMajority.Packed.Ablation.Game.Fit
