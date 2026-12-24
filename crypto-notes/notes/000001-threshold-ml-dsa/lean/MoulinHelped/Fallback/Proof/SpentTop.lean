import MoulinHelped.Fallback.Proof.Ledger
import MoulinHelped.Fallback.Proof.SpentBase
/-! The log holds the attempts that the game counts. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Spend
open Classical Finset Shared.Games Moulin.Proof Common Link
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {t : Task G}

/-- The attempts of all phases of the log. -/
def total (l : Log) : ℕ := (l.map (·.attempts)).sum
/-- The opening of a phase adds its attempts once, at the least honest signer. -/
theorem door_open {I d n} {c : Party G → ℕ} {x : Party G → Coordinator G (Response G)} {ts : List ℕ}
    (hx : ∀ j m (z : St (later G g)) a, z.2.1.runs[c j]? = some a → Gives (strict G g) (x j) m z fun _ m' z' =>
      m' = m ∧ z'.1 = z.1 ∧ z.2.1.Spares (· ≠ c j) z'.2.1 ∧ sp z' ≤ z.2.1.spent a ts)
    (h : ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) (hz : sp z ≤ n) : Door g t (ts.length + n) x m z := fun _ _ => by
  refine Adds.gather (fun z => sp z ≤ ts.length + n) (fun j m z => At I d none j (c j) m z ∧ (d.task.IsSpender j → sp z ≤ n))
    (fun j _ m z hI hP => ?_) (fun _ => id) (hz.trans (Nat.le_add_left ..)) fun j hj => ⟨h j hj, fun _ => hz⟩
  obtain ⟨_, -, -, a, ha, sa, -, da, -⟩ := id hP.1
  refine Gives.visit_late ((hx j m z a ha).mono ?_)
  rintro _ _ z₁ ⟨rfl, e, spare, le⟩
  rw [State.spent, sa, da] at le
  change sp z₁ ≤ sp z + _ at le
  refine ⟨?_, fun j' _ ne h' => ⟨h'.1.keep (e ▸ List.prefix_refl _) spare (List.subset_append_left _ _) (h'.1.ne hP.1 ne), fun lead => ?_⟩⟩
  · split_ifs at le with lead
    · have := hP.2 lead; omega
    · omega
  · split_ifs at le with lead'
    · exact absurd (Option.some.inj (lead.symm.trans lead')) ne
    · exact le.trans (h'.2 lead)
theorem phases_spent (hG : G.Ok) {b : BatchSeen G} {I d} (i S) {c : Party G → ℕ} (n : ℕ) : ∀ {p signed M m} {z : St (later G g)}, Reached g z →
    (∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m z) → sp z ≤ total M.log →
    Adds g (phases t b i S c n p signed M) m z fun y _ z' => sp z' ≤ total y.2.log := by
  induction n with
  | zero => exact fun _ _ h => .pure h
  | succ n ih =>
    intro p signed M m z hz rest cap
    rw [phases_succ]
    refine Adds.bind (.hear fun a z₁ hf e₁ => ?_)
    have hz₁ := reached_steady.free hf hz
    have rest₁ (j) (hj : j ∈ t.parties \ G.corrupt) : At I d none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_free hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rw [← e₁] at cap
    rcases a.request.filter _ with _ | ⟨ts, msg⟩
    · exact .pure cap
    dsimp only
    generalize kind t M a ts msg = k
    have kept : Gives (strict G g) (onePhase t b i S c p (taking k ts) msg a k) m z₁ fun _ m' z' => ∀ j ∈ t.parties \ G.corrupt, At I d none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ fun no => Leaves.one b i S (fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Leaves.wave e m z h) fun j' _ m z h => by
          by_cases e : c j' = c j
          · rw [e]; exact Gives.after_mem fun u hu => ⟨.refl _, brief_run h u hu, trivial⟩
          · exact Leaves.brief e m z h
    have new : Adds g (onePhase t b i S c p (taking k ts) msg a k) m z₁ fun _ _ z' => sp z' ≤ (taking k ts).length + total M.log :=
      .ite (fun _ => .map (seen_spent _ (door_open (fun j m z a ha => Gives.after_mem fun u hu => ⟨rfl, rfl, spares_answer_mem _ _ u hu, wave_spent ha u hu⟩) rest₁ cap)))
        fun _ => .map (short_rounds _ (door_open (fun j m z a ha => Gives.after_mem fun u hu => ⟨rfl, rfl, spares_answer_mem _ _ u hu, brief_spent ha u hu⟩)
          (fun j hj => rest₁ j (mem_sdiff.2 ⟨Leaves.among_sub (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) cap))
    refine Adds.bind (new.join (kept.both reached_steady hz₁ fun _ _ _ h h' => And.intro h h') fun y m₂ z₂ cap₂ ⟨hz₂, rest₂⟩ => .ite (fun _ => .pure cap₂) fun _ => ?_)
    refine Adds.bind ((Idle.oracles _ _ _ _ cap₂).join (gives_oracles _) ?_)
    rintro s _ z₃ cap₃ ⟨rfl, hf⟩
    exact ih (reached_steady.free hf hz₂) (fun j hj => (rest₂ j hj).keep (free_passed hG hz₂ hf) (spares_free hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1) cap₃
theorem batch_spent (hG : G.Ok) (hz : Reached g z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K).holders) (ne : ∃ j ∈ S, j ∉ G.corrupt) (n M)
    (cap : sp z ≤ total M.log) : Adds g (batch S i key K n M) m z fun y _ z' => sp z' ≤ total y.2.log := by
  rw [batch_eq]
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [← ht] at hi ⊢
  by_cases ok : t.Ok
  swap
  · refine Adds.bind ((Idle.earlyAll _ _ _ _ _ _ _ _ cap).join
      (early_bad hG ok (let ⟨j, hj, hc⟩ := ne; ⟨j, mem_sdiff.2 ⟨ht ▸ List.mem_toFinset.2 hj, hc⟩⟩) key i) fun y _ _ cap₁ h => ?_)
    rcases y with y | y
    · exact .pure cap₁
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have io : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  refine Adds.bind ((Idle.earlyAll _ _ _ _ _ _ _ _ cap).join ((earlyAll G _ (strict G g) t m z hG (planned G hG) hb (glob hG (planned G hG) hz).sane key i fun _ => hi).both
    reached_steady hz fun _ _ _ h h' => And.intro h h') fun y m₁ z₁ cap₁ ⟨hz₁, _, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact .pure cap₁
  obtain ⟨I, hI⟩ : ∃ I, (whole t h').sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [Link.whole, Transcript.sid, e]
  obtain ⟨long, door⟩ := door_passL hG hb hz₁ h.1 io h.2 hI
  refine Adds.bind ((seen_spent _ (.mild (fun _ => .move) cap₁)).join ((late_ruleL (t := t.afterCommit) (I := I) (d := (whole t h').afterCommit) (pre := [])
    (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ) (fun _ x z h r hr => ⟨reached_steady x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ => trivial) _ hz₁
    door (absurd rfl) (.inr (loading_flies ..)) (load_two ..).1).both reached_steady hz₁ fun _ _ _ h h' => And.intro h h') fun y m₂ z₂ cap₂ ⟨hz₂, _, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact .pure cap₂
  · exact .pure cap₂
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨-, rfl, -⟩ := path_load io hG (ok.after hG) (by rw [Task.after_new]; exact hb.new) pt
  exact phases_spent hG _ _ n hz₂ (h₃ rfl).2 cap₂
theorem life_spent (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {M m} {z : St (later G g)}, Reached g z → (∀ e ∈ p.disputes, #e ≤ 2) → sp z ≤ total M.log →
    Adds g (lifetime key K n p M) m z fun y _ z' => sp z' ≤ total y.2.log := by
  induction n with
  | zero => exact fun _ _ h => .pure h
  | succ n ih =>
    intro p M m z hz hp cap
    rw [lifetime]
    refine Adds.bind (.hear fun a z₁ hf e₁ => ?_)
    have hz₁ := reached_steady.free hf hz
    rw [← e₁] at cap
    split
    swap
    · exact .pure cap
    rename_i p' i W hpk
    have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by
      have := Find.pick_pairs key.committee p a.search
      rw [hpk] at this
      rw [this]; exact hp
    obtain ⟨pre, nd, pw, on⟩ := Packed.Bound.pick_prefix (ρ := key.committee) (p := p) (z := a.search) (W := i :: W) (by rw [hpk])
    rw [hpk] at pre nd pw on
    obtain ⟨j, hj, hC⟩ := Find.pick_honest hG key.committee p hp a.search (l := i :: W) (by rw [hpk]) (by simp)
    have kp := Packed.Bound.widen_holders (ρ := key.committee) p' key (if p'.failed then 4 else K) _ pre nd pw
      (Find.chosen_in hG pre on a.signers)
    have wb := (Packed.Bound.widen_between (ρ := key.committee) p' pre).1
    generalize p'.widen key.committee (i :: W) = sw at kp wb ⊢
    rcases sw with ⟨S, k', w⟩
    dsimp only at kp wb ⊢
    refine Adds.bind ((batch_spent hG hz₁ (by rw [kp]; simp) ⟨j, wb.subset hj, hC⟩ _ _ cap).join ((gives_of_always (batch_good _ _ _ _ _ _) _ _).both
      reached_steady hz₁ fun _ _ _ h h' => And.intro h h') fun ⟨⟨y, signed⟩, M₂⟩ m₂ z₂ cap₂ ⟨hz₂, good⟩ => Adds.bind ?_)
    have hp'' : ∀ e ∈ (if signed = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by split_ifs <;> exact hp'
    exact (ih hz₂ (by cases y; exacts [hp'', Find.note_pairs _ _ _ _ hp'' (good _ rfl)]) cap₂).mono fun _ _ _ h => .pure h
theorem spentLogged : SpentLogged := fun G B n N hG hB => watched_zero _ _ fun g r hr => by
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Adds g (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y _ z' => sp z' ≤ total y.2.2.log :=
    .bind (.hear fun a z hf e => .bind ((life_spent (M := { limit := N }) hG a.key _ n (reached_steady.free hf start) (fun _ h => by cases h) e.le).mono fun _ _ _ h => .pure h))
  rw [fixed_pure, PMF.pure_apply]
  exact if_neg fun e => not_lt.2 (Wq.sound B hB rule B.first y hy) (of_decide_eq_true e.symm)
theorem shortOpens : ShortOpens := fun G g s c a pool ts msg x ha hp sp ok u hu => by
  simp only [State.answer, ha, hp, if_pos sp] at hu
  rw [if_pos ok] at hu
  exact short_spent _ _ _ _ u hu
theorem sixOpens : SixOpens := fun G g s c a pool ts msg ha hp sp ok u hu => by
  simp only [State.answer, ha, hp, if_pos sp] at hu
  rw [if_pos ok, fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at hu
  subst hu
  exact settle_spent ..
theorem openingCounts : OpeningCounts := ⟨shortOpens, sixOpens, fun _ _ x s hx => answer_spent x hx s⟩
end MoulinHelped.Fallback.Spend
