import MoulinMajority.Proof.Blame.EarlyFly
import MoulinMajority.Proof.Findings.Clean
import MoulinMajority.Proof.Findings.GamePlan
import MoulinMajority.Proof.Packed.FindFold
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {t : Task G} {h : RoundLog G}

theorem ended_heard {w : Party G → Response G} (hne : ¬ (h.ended t w).Nonempty) : ¬ (sortMessages t w shownWord).Nonempty := fun hs => by
  unfold RoundLog.ended at hne
  simp only [hs, if_true] at hne
  exact hne trivial

variable {c : Party G → ℕ} {m : CoordRuns G} {z : St U}

theorem world_hit (hG' : G.Ok) (hz : z.1.Sane Task.plan) (hb : t.Batch) (tied : Tied t h c m z.1) (three : 3 ≤ h.rounds.length)
    {w : Party G → Response G} (hp : ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs[c j]?, w j = .disclosed (z.1.own a).streams a.own.2)
    (hbad : BadOf t (totalsOf t (h.shownOwn t w))) :
    ∃ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs[c j]?, ∃ I : SessionId G, a.transcript.sid = some I ∧ z.1.FindHit I := by
  have hn : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG' hb.1
  obtain ⟨-, a, ha, -, had, -⟩ := tied.runs j₀ hj₀
  have hpast : 2 ≤ (h.digest t).past.length := by simp [RoundLog.digest]; omega
  obtain ⟨I, hI⟩ : ∃ I, (h.digest t).sid = some I := by
    rcases e : (h.digest t).past.getLast? with _ | r
    · rw [List.getLast?_eq_none_iff] at e; rw [e] at hpast; simp at hpast
    · exact Option.isSome_iff_exists.1 (by simp [Transcript.sid, e])
  have hI1 : I.1 = t := by
    have : (h.digest t).sid.map (·.1) = some t := by
      rcases e : (h.digest t).past.getLast? with _ | r
      · rw [List.getLast?_eq_none_iff] at e; rw [e] at hpast; simp at hpast
      · simp [Transcript.sid, e]; rfl
    rw [hI] at this; simpa using this
  have hmate : ∀ j ∈ t.parties \ G.corrupt, ∃ bj, z.1.runs[c j]? = some bj ∧ z.1.peerRun a.transcript j = some bj ∧ bj.transcript = h.digest t ∧
      bj.own.1.received = h.rounds.dropLast.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 := by
    intro j hj
    obtain ⟨-, bj, hbj, hbs, hbd, -, -, -, hh⟩ := tied.runs j hj
    exact ⟨bj, hbj, mate_eq hz.toTidy (List.mem_of_getElem? hbj) hbs (by rw [hbd, hI]; rfl) (by rw [hbd, had]), hbd, hh⟩
  refine ⟨j₀, hj₀, a, ha, I, by rw [had]; exact hI, by rw [hI1]; obtain ⟨ht, S, key, K, rfl⟩ := hb; exact lt_of_lt_of_le (by norm_num) ht.2.2.2.1,
    a, List.mem_of_getElem? ha, by rw [had]; exact hI, fun j hj => ?_, ?_⟩
  · rw [hI1] at hj
    obtain ⟨bj, -, hm, hbd, -⟩ := hmate j hj
    exact ⟨bj, hm, by rw [hbd]; exact hpast⟩
  · rw [hI1]
    refine badOf_congr hn (fun j hj => ?_) hbad
    obtain ⟨bj, hbj, hm, -, hh⟩ := hmate j hj
    obtain ⟨a', ha', hx⟩ := hp j hj
    rw [hbj, Option.mem_some_iff] at ha'
    subst ha'
    obtain ⟨y1, hy1⟩ : ∃ y1, h.rounds[1]? = some y1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hh' : z.1.holds a.transcript j = z.1.own bj := by rw [World.holds, hm]; rfl
    rw [hh']
    unfold RoundLog.shownOwn
    rw [hx]
    refine ⟨rfl, ?_⟩
    show t.receives 1 0 bj.own.1.received = _
    rw [hh, fold_deal j _ hy1, fold_deal j _ (y := y1) (by rw [List.getElem?_dropLast, if_pos (by omega), hy1])]

theorem ending_find (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (hz : z.1.Sane Task.plan)
    (tied : Tied t h c m z.1) (three : 3 ≤ h.rounds.length)
    (open' : t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ))) (short : t.slots ≠ 0 → h.rounds.length ≤ 17)
    {i : Party G} (hi : i ∈ t.signers) (hfail : (t.plan.party t i).after h.gots = .fail ∨
      ∃ l y, h.rounds = l ++ [y] ∧ l.length = 2 ∧ ¬ RoundLog.SquaresOk t { h with rounds := l } y.1) (haud : Drawn' t h) :
    Gives μ (h.discloseAndReplay t c) m z fun f m' _ => m.Le m' ∧
      (¬ f.Nonempty → ∃ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs[c j]?, ∃ I : SessionId G, a.transcript.sid = some I ∧ z.1.FindHit I) := by
  rw [endsSplit]
  refine Gives.map ((showStep' G U μ t m z hG hρ hb hz h c tied (by omega) open' short).mono
    fun y m' z' ⟨le, said, hd, hp⟩ => ⟨le, fun hne => ?_⟩)
  have hc := emptyClean G t h y.2.1 hne
  have hbad := clean_badOf planned hG hb hc tied.formed haud three hi hfail
  exact world_hit hG hz hb tied three (fun j hj => by
    obtain ⟨a, ha, e⟩ := hp j hj
    exact ⟨a, ha, ((taken_none hd (ended_heard hne) hj).1).trans e⟩) hbad

theorem rid_grows {d d' : Transcript G} (ht : d'.task = d.task) (hs : d.past <:+ d'.past) (hne : d.sid.isSome) : d'.sid = d.sid := by
  obtain ⟨k, hk⟩ := hs
  have hne' : d.past ≠ [] := by intro e; simp [Transcript.sid, e] at hne
  simp only [Transcript.sid, ← hk, List.getLast?_append_of_ne_nil _ hne', ht]

theorem findHit_grows {w w' : World G} (hw : w.Tidy Task.plan) (hw' : w'.Tidy Task.plan) (g : w.Grows w') {I : SessionId G}
    (hf : w.FindHit I) : w'.FindHit I := by
  obtain ⟨hK, a, ha, haI, hcore, hbad⟩ := hf
  obtain ⟨ca, hca⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha', -, hat, hpast, -⟩ := g.runs ca a hca
  have hrid : a'.transcript.sid = a.transcript.sid := rid_grows hat hpast (by rw [haI]; rfl)
  have hIa : a.transcript.task = I.1 := by
    have := haI; simp only [Transcript.sid] at this
    obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 this
    rw [← e]
  have hm : ∀ j ∈ I.1.parties \ G.corrupt, ∃ b b', w.peerRun a.transcript j = some b ∧ w'.peerRun a'.transcript j = some b' ∧ 2 ≤ b'.transcript.past.length ∧
      SameDeal I.1 (w.own b) (w'.own b') := by
    intro j hj
    obtain ⟨b, hb, hb2⟩ := hcore j hj
    have hbm := mate_spec (Option.mem_def.1 hb)
    obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hbm.1
    obtain ⟨b', hb', hbs, hbt, hbp, -, hnamed, -⟩ := g.runs cb b hcb
    have hbrid : b'.transcript.sid = b.transcript.sid := rid_grows hbt hbp hbm.2.2.1
    have hne : b.transcript.past ≠ [] := by intro e; rw [e] at hb2; simp at hb2
    have hIb : b.transcript.task = I.1 := by
      have := hbm.2.2.2.trans haI; simp only [Transcript.sid] at this
      obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 this
      rw [← e]
    refine ⟨b, b', hb, mate_eq hw' (List.mem_of_getElem? hb') (hbs.trans hbm.2.1) (by rw [hbrid]; exact hbm.2.2.1)
      (by rw [hbrid, hbm.2.2.2, hrid]), le_trans hb2 hbp.length_le, ?_, hIb ▸ grows_deal g hcb hb' hb2⟩
    rw [← own_of_grows hw hw' g hcb]
    simp only [World.own, hnamed hne, hbrid, hbs]
  refine ⟨hK, a', List.mem_of_getElem? ha', by rw [hrid]; exact haI, fun j hj => ?_, ?_⟩
  · obtain ⟨b, b', -, hb', hb2, -⟩ := hm j hj
    exact ⟨b', hb', hb2⟩
  · have hn : I.1.receivers = ∅ := by
      revert hK; cases I.1 <;> simp [Task.attempts, Task.receivers]
    refine badOf_congr hn (fun j hj => ?_) hbad
    obtain ⟨b, b', hb, hb', -, ho⟩ := hm j hj
    simpa only [World.holds, hb, hb', Option.elim] using ho

theorem steady_grows (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (z₀ : St U) :
    Steady μ fun z : St U => z.1.Sane Task.plan ∧ z₀.1.Grows z.1 :=
  fun x z hz r hr => ⟨sane_steady hG hρ x z hz.1 r hr, hz.2.trans (grows_step hG hρ hz.1 hr)⟩

theorem ending_own {β : Type} (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (hz : z.1.Sane Task.plan)
    (tied : Tied t h c m z.1) (three : 3 ≤ h.rounds.length) {i : Party G} (hi : i ∈ t.signers)
    (hfail : (t.plan.party t i).after h.gots = .fail ∨
      ∃ l y, h.rounds = l ++ [y] ∧ l.length = 2 ∧ ¬ RoundLog.SquaresOk t { h with rounds := l } y.1) (haud : Drawn' t h)
    {n₀ : ℕ} (hc : ∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j) :
    Gives μ (Sum.inl <$> h.discloseAndReplay t c : Coordinator G (Finding G ⊕ β)) m z fun y m' z' => ∀ f, y = .inl f → ¬ f.Nonempty → OwnHit n₀ m' z'.1 := by
  have open' : t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ)) := fun hk echo κ hl => by
    rcases hfail with e | ⟨l, y, -, -, no⟩
    · have st := (member_fail hk).1 e
      obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
      rw [(digest_gots (t := t) e').2.2.1, (digest_gots e').1, (stage_lock hl).2] at st
      cases st
    · exact no fun g _ s hs => absurd hs (by omega)
  have short : t.slots ≠ 0 → h.rounds.length ≤ 17 := fun hk => by
    rcases hfail with e | ⟨l, y, e, hl, -⟩
    · obtain ⟨j, hj⟩ := honest_nonempty hG hb.1
      exact fail_short hG hb.1 hk hz tied hj hi e
    · simp [e, hl]
  refine Gives.map ((ending_find planned hG hρ hb hz tied three open' short hi hfail haud).both (steady_grows hG hρ z)
    ⟨hz, .refl _⟩ fun f m' z' ⟨hz', hg⟩ ⟨le, hf⟩ => ?_)
  intro f' hf' hne
  cases hf'
  obtain ⟨j, hj, a, ha, I, haI, hF⟩ := hf hne
  obtain ⟨hcj, -⟩ := tied.runs j hj
  obtain ⟨b, hb', -, hbt, hbp, -⟩ := hg.runs (c j) a ha
  exact ⟨c j, le.1 hcj, hc j hj, b, hb', I, by rw [rid_grows hbt hbp (by rw [haI]; rfl), haI],
    findHit_grows hz.toTidy hz'.toTidy hg hF⟩

theorem grows_length {w w' : World G} (g : w.Grows w') : w.runs.length ≤ w'.runs.length := by
  rcases Nat.eq_zero_or_pos w.runs.length with h0 | hpos
  · omega
  obtain ⟨b, hb, -⟩ := g.runs (w.runs.length - 1) _ (List.getElem?_eq_getElem (by omega))
  have := (List.getElem?_eq_some_iff.1 hb).1
  omega

theorem first_numbers (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hz : z.1.Sane Task.plan) (h : RoundLog G) (v : View G)
    (c : Party G → ℕ) (opens : Bool) :
    Gives μ (gather t v opens (h.hand t v c)) m z fun y _ _ => ∀ j ∈ t.parties \ G.corrupt, z.1.runs.length ≤ (y.2.2 j).1 := by
  refine (Gives.gather (fun _ z' => z'.1.Sane Task.plan ∧ z.1.runs.length ≤ z'.1.runs.length) (fun _ _ _ => True)
    (fun _ x _ _ => z.1.runs.length ≤ x.2.1) (fun j _ m' z' hI _ => ?_) (fun m' m'' z' z'' hf _ hI => ?_) ⟨hz, le_rfl⟩
    (fun _ _ => trivial)).mono fun y m' z' hh j hj => by obtain ⟨-, -, said, -, hp⟩ := hh; exact hp j hj
  · refine Gives.visit fun z₁ n e₁ => ?_
    have hz₁ : z₁.1.Sane Task.plan := e₁ ▸ hI.1
    have key : ∀ x : Move G, Gives μ (move x) m' z₁ fun w m₁ z₂ => ∀ (z₃ : St U) (n' : ℕ), z₃.1 = z₂.1 →
        m'.Le { m₁ with prep := m₁.prep ++ List.Ico z'.1.runs.length z₂.1.runs.length, online := m₁.online ++ List.Ico n n' } ∧
        (z₃.1.Sane Task.plan ∧ z.1.runs.length ≤ z₃.1.runs.length) ∧ z.1.runs.length ≤ z'.1.runs.length ∧
        ∀ j' ∈ t.parties \ G.corrupt, j' ≠ j → (True → True) ∧ ∀ y' : Response G × ℕ × ℕ, z.1.runs.length ≤ y'.2.1 → z.1.runs.length ≤ y'.2.1 := by
      intro x
      refine Gives.move fun r hr z₃ n' e₃ => ⟨⟨List.subset_append_left _ _, List.subset_append_left _ _, subset_refl _⟩,
        ⟨e₃ ▸ sane_steady hG hρ x z₁ hz₁ r hr, ?_⟩, hI.2, fun _ _ _ => ⟨fun _ => trivial, fun _ h => h⟩⟩
      rw [e₃]
      exact le_trans hI.2 (le_trans (by rw [e₁]) (grows_length (grows_step hG hρ hz₁ hr)))
    unfold RoundLog.hand
    split
    · exact key _
    · exact key _
  · exact ⟨⟨Steady.free (sane_steady hG hρ) hf hI.1, le_trans hI.2 (grows_length (free_grows hG hρ hf hI.1))⟩,
      fun _ _ _ h => h⟩

end MoulinMajority.Find
