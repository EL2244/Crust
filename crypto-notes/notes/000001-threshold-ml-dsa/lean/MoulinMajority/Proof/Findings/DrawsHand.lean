import MoulinMajority.Proof.Findings.AuditRunGame
import MoulinMajority.Proof.Findings.DrawsHit
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def Took (t : Task G) (p : Private G) (a : PrepRun G) : Prop :=
  (2 ≤ a.transcript.past.length ∧ t.receives 1 0 a.own.1.received = t.receives 1 0 p.received) ∨ (a.wait = none ∧ a.transcript.past.length < 2)

theorem took_reply {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {y : Response G × World G}
    (mv : Moves Task.plan w (.reply c r p) y) (ha : w.runs[c]? = some a) (h1 : a.transcript.past.length = 1) (hw : a.wait.isSome)
    (hl : a.log ≠ []) : ∀ b ∈ y.2.runs[c]?, Took a.transcript.task p b := by
  have hcl : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  intro b hb
  rcases e : w.hears c r p with _ | x | q
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hl
    simp [World.hears, ha, Run.take, hk, hx] at e
  · obtain ⟨μ', hy⟩ := mv
    rw [← hy, answer_reply_word _ μ' _ ha e] at hb
    change b ∈ (w.runs.set c { a with wait := none })[c]? at hb
    rw [List.getElem?_set_self hcl, Option.mem_some_iff] at hb
    exact hb ▸ .inr ⟨rfl, by show a.transcript.past.length < 2; omega⟩
  · obtain ⟨μ', w₁, v, e₁, -, -, -, -, rfl⟩ := reply_goes mv ha e
    obtain ⟨b', -, h2, h3, h4, -⟩ := settle_own μ' w₁ c (heard a r p v) q
    rw [h4, List.getElem?_set_self (e₁ ▸ hcl), Option.mem_some_iff] at hb
    subst hb
    refine .inl ⟨by rw [h2]; simp [heard, h1], ?_⟩
    rw [h3]
    simp only [heard, h1, hands_hands]

theorem gather_hand {U : Above G} {μ : Mode G (Laws U)} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {t : Task G}
    {m : CoordRuns G} {z : St U} (hz : z.1.Sane Task.plan) {h : RoundLog G} {c : Party G → ℕ}
    (tied : Tied t h c m z.1) (hl : h.rounds.length = 2) :
    Gives μ (gather t h.last (h.rounds.length = 0) (h.hand t h.last c)) m z fun _ _ z' => z'.1.Sane Task.plan ∧
      z.1.Grows z'.1 ∧ ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ z'.1.runs[c j]?, Took t (h.last.priv j) a := by
  have hh0 : ¬ h.rounds.length = 0 := by omega
  unfold RoundLog.hand
  simp only [hh0, if_false, decide_false]
  have there {z' : St U} (g : z.1.Grows z'.1) {j} (hj : j ∈ t.parties \ G.corrupt) : ∃ a, z'.1.runs[c j]? = some a := by
    obtain ⟨-, a, ha, -⟩ := tied.runs j hj
    obtain ⟨b, hb, -⟩ := g.runs _ a ha
    exact ⟨b, hb⟩
  refine (Gives.gather (fun m' z' => z'.1.Sane Task.plan ∧ z.1.Grows z'.1 ∧ ∀ j ∈ t.parties \ G.corrupt, c j ∈ m'.prep)
    (fun j m' z' => Waits t h (c j) j m' z'.1) (fun j _ _ z' => ∀ a ∈ z'.1.runs[c j]?, Took t (h.last.priv j) a)
    (fun j hj m' z' hI hP => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m' m'' z' z'' hf le hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, hI.2.1.trans (free_grows hG hρ hf hI.1),
      fun j hj => le.1 (hI.2.2 j hj)⟩, fun j hj x hw a ha => ?_⟩)
    ⟨hz, .refl _, fun j hj => (tied.runs j hj).1⟩ tied.runs).mono ?_
  · have mv := moves_of hG hρ hr
    rw [← e₁] at hI hP
    have ne {j'} (hj' : j' ∈ t.parties \ G.corrupt) (n : j' ≠ j) (r p) : Move.reply (c j) h.last.broadcast (h.last.priv j) ≠ .reply (c j') r p :=
      fun e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)
    have g1 := grows_step hG hρ hI.1 hr
    rw [e₃, ← e₁]
    refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, hI.2.1.trans g1,
      fun j' hj' => List.subset_append_left _ _ (hI.2.2 j' hj')⟩, ?_, fun j' hj' n =>
      ⟨fun h => h.frame mv (ne hj' n) nofun (List.subset_append_left _ _), fun y' hw a ha => ?_⟩⟩
    · obtain ⟨-, a, ha, -, hd, hw, hlog, -⟩ := hP
      have ht : a.transcript.task = t := by rw [hd]; rfl
      rw [← ht]
      refine took_reply mv ha (by rw [hd]; simp [RoundLog.digest, hl]) hw fun e => ?_
      have := congrArg List.length hlog
      simp [e, hl] at this
    · obtain ⟨a0, ha0⟩ := there hI.2.1 hj'
      rw [(move_frame mv).2 (c j') (List.getElem?_eq_some_iff.1 ha0).1 (ne hj' n) nofun] at ha
      exact hw a ha
  · obtain ⟨a0, ha0⟩ := there hI.2.1 hj
    rw [free_frame hG hρ hf (hI.2.2 j hj) ha0] at ha
    cases Option.mem_some_iff.1 ha
    exact hw _ ha0
  · rintro y' m'' z'' ⟨le, hI, said, hd, hp⟩
    exact ⟨hI.1, hI.2.1, hp⟩

theorem handed_inv {U : Above G} {μ : Mode G (Laws U)} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {t : Task G}
    (key : KeyInfo) (i : Party G) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U) (hz : z.1.Sane Task.plan)
    (htied : Tied t h c m z.1) (hl : h.rounds.length = 2) :
    Gives μ (coordBeforeCommit t key ((t.plan.party t i).after h.gots) h h.last c) m z fun _ _ z' => z'.1.Sane Task.plan ∧
      z.1.Grows z'.1 ∧ ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ z'.1.runs[c j]?, 2 ≤ a.transcript.past.length →
        t.receives 1 0 a.own.1.received = t.receives 1 0 (h.last.priv j).received := by
  let Inv : St U → Prop := fun z' => z'.1.Sane Task.plan ∧ z.1.Grows z'.1 ∧ ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ z'.1.runs[c j]?,
    Took t (h.last.priv j) a
  have steady : Steady μ Inv := by
    intro x z' hz' r hr
    have g1 := grows_step hG hρ hz'.1 hr
    refine ⟨sane_steady hG hρ x z' hz'.1 r hr, hz'.2.1.trans g1, fun j hj a ha => ?_⟩
    obtain ⟨a0, ha0, ht0⟩ : ∃ a0, z'.1.runs[c j]? = some a0 ∧ a0.transcript.task = t := by
      obtain ⟨-, a1, ha1, -, hd, -⟩ := htied.runs j hj
      obtain ⟨a0, ha0, -, e, -⟩ := hz'.2.1.runs (c j) a1 ha1
      exact ⟨a0, ha0, by rw [e, hd]; rfl⟩
    obtain ⟨b, hb, -, -, hbp, -, -, -, -, hbw⟩ := g1.runs (c j) a0 ha0
    rw [hb] at ha
    cases Option.mem_some_iff.1 ha
    rcases hz'.2.2 j hj a0 ha0 with ⟨h2, hh⟩ | ⟨hw, h1⟩
    · exact .inl ⟨le_trans h2 hbp.length_le, (ht0 ▸ grows_deal g1 ha0 hb h2).trans hh⟩
    · rw [hbw hw]
      exact .inr ⟨hw, h1⟩
  obtain ⟨s, k, hs, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.gots) (by simp [RoundLog.gots, hl])
  rw [hs, early_fly_eq]
  refine Gives.bind ((gather_hand hG hρ hz htied hl).mono fun y m' z' hy => ?_)
  refine Gives.steady steady hy fun _ _ z'' hI => ⟨hI.1, hI.2.1, fun j hj a ha h2 => ?_⟩
  rcases hI.2.2 j hj a ha with ⟨-, hh⟩ | ⟨-, h1⟩
  · exact hh
  · omega

theorem hitFixed_of (rid : HitRid) : HitFixed := by
  intro G U μ t m z hG hρ hb hz key i h c n₀ htied hl hrid hown
  refine (Gives.and (rid G U μ t m z hG hρ hb hz key i h c n₀ htied hl hrid hown)
    (handed_inv hG hρ key i h c m z hz htied hl)).mono fun _ _ z' ⟨hh, hs, g, hhand⟩ ho => ?_
  exact bad_of_hit hb hz hs htied hl hrid g hhand (hh ho)

end MoulinMajority.Find
