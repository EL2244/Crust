import MoulinHelped.Fallback.Apart
import MoulinHelped.Fallback.Proof.Ledger
/-! No record is kept twice. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Twice
open Classical Finset Shared.Games Moulin.Proof Common Correct Find Link
variable {G : Setup} {α : Type} {g : Oracles} {m : CoordRuns G} {z : St (later G g)} {t : Task G}

def first (v : (ℕ → Phase G) × ℕ) : Option (Broadcast G) := (v.1 0).d.past.getLast?
def all (M : Memory G) : List ((ℕ → Phase G) × ℕ) := M.ended ++ M.short
/-- Each kept phase names a run below L among its nonces. -/
def Below (L : ℕ) (M : Memory G) : Prop := ∀ v ∈ all M, ∃ r ∈ first v, ∃ j c, r.nonces j = .inl c ∧ c < L
theorem apart_cons {M M' : Memory G} {v} (h : Apart M) (e : (all M').Perm (v :: all M))
    (new : ∀ w ∈ all M, first v = first w → (v.1 0).attempts.Disjoint (w.1 0).attempts) : Apart M' :=
  (e.pairwise_iff fun h e => (h e.symm).symm).2 (List.pairwise_cons.2 ⟨new, h⟩)
theorem at_first (b : BatchSeen G) {r₀} (h₀ : b.transcript.afterCommit.past.getLast? = some r₀) (r) : (b.at r).past.getLast? = some r₀ := by
  show ((r :: _) ++ _).getLast? = _
  rw [List.getLast?_append, h₀]; rfl
theorem onePhase_first (b : BatchSeen G) {r₀} (h₀ : b.transcript.afterCommit.past.getLast? = some r₀) (i S c p ts m a k) :
    HAlways (fun y => (y.2 0).attempts = ts ∧ (y.2 0).d.past.getLast? = some r₀) (onePhase t b i S c p ts m a k) :=
  hAlways_ite (hAlways_map _ _ fun _ => ⟨rfl, at_first b h₀ _⟩) (hAlways_map _ _ fun _ => ⟨rfl, at_first b h₀ _⟩)
theorem phases_apart (b : BatchSeen G) {r₀} (h₀ : b.transcript.afterCommit.past.getLast? = some r₀) (i S c) (n : ℕ) : ∀ p signed (M : Memory G), Apart M →
    (∀ v ∈ all M, first v = some r₀ → ∀ τ ∈ (v.1 0).attempts, p.image τ = none) →
    HAlways (fun y => Apart y.2 ∧ ∀ v ∈ all y.2, v ∈ all M ∨ first v = some r₀) (phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ h _ => hAlways_pure ⟨h, fun _ => .inl⟩
  | succ n ih =>
    intro p signed M h used
    rw [phases_succ]
    refine hAlways_bind _ _ (hAlways_any _) fun a _ => ?_
    rcases e : a.request.filter _ with _ | ⟨ts, msg⟩
    · exact hAlways_pure ⟨h, fun _ => .inl⟩
    have op := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.2
    dsimp only
    generalize kind t M a ts msg = k
    have sub (τ) (u : τ ∈ taking k ts) : τ ∈ ts := by unfold taking at u; split_ifs at u; exacts [u, List.mem_of_mem_take u]
    refine hAlways_bind _ _ (onePhase_first b h₀ i S c _ _ _ a _) fun y ⟨e1, e2⟩ => hAlways_ite (hAlways_pure ⟨h, fun _ => .inl⟩)
      (hAlways_bind _ _ (hAlways_any _) fun s _ => ?_)
    have key {M' : Memory G} (pm : (all M').Perm ((y.2, s) :: all M)) {sg} : HAlways (fun y => Apart y.2 ∧ ∀ v ∈ all y.2, v ∈ all M ∨ first v = some r₀)
        (phases t b i S c n { p with image := fun τ => if τ ∈ taking k ts then none else p.image τ } sg M') := fun m' =>
      always_mono (fun _ u => ⟨u.1, fun v hv => (u.2 v hv).elim (fun e => (List.mem_cons.1 (pm.subset e)).elim (fun e => .inr (e ▸ e2)) .inl) .inr⟩) _
        (ih _ _ _ (apart_cons h pm fun w hw e τ a b => op τ (sub τ (e1 ▸ a)) (used w hw (e.symm.trans e2) τ b)) (fun v hv e τ u => by
          dsimp only
          split_ifs with k'
          · rfl
          · exact (List.mem_cons.1 (pm.subset hv)).elim (fun e' => absurd (by subst e'; exact e1 ▸ u) k') fun hv => used v hv e τ u) m')
    refine key ?_
    unfold all
    split_ifs
    exacts [.refl _, List.perm_middle]
theorem long_stays (hG : G.Ok) (L : ℕ) : Stays g fun z : St (later G g) => L ≤ z.1.runs.length := fun x z hz r hr => ⟨reached_steady x z hz.1 r hr, by
  rcases L with _ | L
  · exact Nat.zero_le _
  obtain ⟨b, hb, -⟩ := (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr).runs L _ (List.getElem?_eq_getElem hz.2)
  exact (List.getElem?_eq_some_iff.1 hb).1⟩
theorem early_keeps (key) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) v c, h.rounds ≠ [] →
    HAlways (fun y => ∀ q ∈ y.getRight?, q.2.2 = c) (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun h v c _ => hAlways_pure fun q hq => by cases hq; rfl
  | fail => exact fun h v c _ => hAlways_map _ _ fun _ => nofun
  | send f k ih =>
    intro h v c ne
    rw [early_fly_eq]
    simp only [if_neg (mt List.length_eq_zero_iff.1 ne)]
    exact hAlways_bind _ _ (hAlways_any _) fun y _ => hAlways_ite (hAlways_pure nofun) (hAlways_bind _ _ (hAlways_any _) fun h₁ _ =>
      hAlways_bind _ _ (hAlways_any _) fun r _ => hAlways_ite (hAlways_pure nofun) (hAlways_ite (hAlways_map _ _ fun _ => nofun) (ih _ _ _ _ _ (by simp [RoundLog.push]))))
theorem early_fresh (hG : G.Ok) (hz : Reached g z) (key i) : Gives (strict G g) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z
    fun y _ _ => ∀ q ∈ y.getRight?, ∀ j ∈ t.parties \ G.corrupt, z.1.runs.length ≤ q.2.2 j := by
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [e, early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ z' => Reached g z' ∧ z.1.runs.length ≤ z'.1.runs.length) (fun _ _ _ => True) (fun _ y _ _ => z.1.runs.length ≤ y.2.1)
    (fun j hj m z' hI _ => Gives.visit_late (Gives.move fun r hr => ⟨le_grown .., long_stays hG _ _ _ hI r hr, hI.2, fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun _ _ _ _ hf _ hI => ⟨(long_stays hG _).free hf hI, fun _ _ _ => id⟩) ⟨hz, le_rfl⟩ fun _ _ => trivial).mono fun y m' z' ⟨_, _, said, _, h⟩ => ?_)
  refine (gives_of_always (P := fun u => ∀ q ∈ Sum.getRight? u, q.2.2 = fun j => (y.2.2 j).1) ?_ m' z').mono fun u _ _ e q hq j hj => e q hq ▸ h j hj
  exact hAlways_ite (hAlways_pure nofun) (hAlways_bind _ _ (hAlways_any _) fun h₁ _ => hAlways_bind _ _ (hAlways_any _) fun r _ =>
    hAlways_ite (hAlways_pure nofun) (hAlways_ite (hAlways_map _ _ fun _ => nofun) (early_keeps _ _ _ _ _ (by simp [RoundLog.push]))))
theorem Below.more {L L' : ℕ} {M : Memory G} (h : Below L M) (le : L ≤ L') : Below L' M := fun v hv =>
  let ⟨r, hr, j, c, e, lt⟩ := h v hv; ⟨r, hr, j, c, e, lt.trans_le le⟩
theorem batch_apart (hG : G.Ok) (hz : Reached g z) {S : List (Party G)} {i key K} (hi : i ∈ (Task.batch S.toFinset key K).holders) (ne : ∃ j ∈ S, j ∉ G.corrupt) (n) {M : Memory G}
    (ap : Apart M) (bl : Below z.1.runs.length M) : Gives (strict G g) (batch S i key K n M) m z fun y _ z' => Apart y.2 ∧ Below z'.1.runs.length y.2 := by
  rw [batch_eq]
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [← ht] at hi ⊢
  obtain ⟨j₀, hj₀⟩ : (t.parties \ G.corrupt).Nonempty := let ⟨j, hj, hc⟩ := ne; ⟨j, mem_sdiff.2 ⟨ht ▸ List.mem_toFinset.2 hj, hc⟩⟩
  by_cases ok : t.Ok
  swap
  · refine Gives.bind (((early_bad hG ok ⟨j₀, hj₀⟩ key i).and ((long_stays hG _).gives hz le_rfl)).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure ⟨ap, bl.more h.2⟩
    · cases h.1
  refine Gives.bind ((((earlyAll G _ (strict G g) t m z hG (planned G hG) ⟨ok, _, _, _, ht⟩ (glob hG (planned G hG) hz).sane key i fun _ => hi).and
    (early_fresh hG hz key i)).and ((long_stays hG _).gives hz le_rfl)).both reached_steady hz fun y m₁ z₁ hz₁ ⟨⟨⟨_, h⟩, fresh⟩, le⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure ⟨ap, bl.more le⟩
  obtain ⟨y₀, l₀, e₀⟩ := List.exists_cons_of_ne_nil h.1.some
  have nonces := h.1.nonces y₀ (by rw [e₀]; rfl)
  obtain ⟨-, a, ha, -⟩ := h.1.runs j₀ hj₀
  refine ((gives_of_always (P := fun y => Apart y.2 ∧ ∀ v ∈ all y.2, v ∈ all M ∨ first v = some y₀.2.broadcast) ?_ m₁ z₁).and
    ((long_stays hG _).gives hz₁ le_rfl)).mono fun y _ z' u => ⟨u.1.1, fun v hv => (u.1.2 v hv).elim (bl.more (le.trans u.2) v) fun e =>
      ⟨_, e, j₀, c j₀, by rw [nonces]; exact if_pos hj₀, (List.getElem?_eq_some_iff.1 ha).1.trans_le u.2⟩⟩
  refine hAlways_bind _ _ (hAlways_any _) fun y' _ => ?_
  split
  · refine phases_apart ⟨t, key, h', _, κ.revealed⟩ ?_ i _ _ n _ _ _ ap fun v hv e => ?_
    · rw [Transcript.after_last fun _ => by simp [BatchSeen.transcript, e₀]]
      simp [BatchSeen.transcript, e₀]
    · obtain ⟨r, hr, j, c', e', lt⟩ := bl v hv
      cases e.symm.trans hr
      rw [nonces] at e'
      dsimp only at e'
      split_ifs at e' with hj
      cases e'
      exact absurd (fresh _ rfl j hj) (not_le.2 lt)
  · exact hAlways_pure ⟨ap, fun _ => .inl⟩
theorem life_apart (hG : G.Ok) (key : KeyInfo) (K n : ℕ) : ∀ {p : Selector G} {M m} {z : St (later G g)}, Reached g z → (∀ e ∈ p.disputes, #e ≤ 2) →
    Apart M → Below z.1.runs.length M → Gives (strict G g) (lifetime key K n p M) m z fun y _ _ => Apart y.2 := by
  induction n with
  | zero => exact fun _ _ h _ => Gives.pure h
  | succ n ih =>
    intro p M m z hz hp ap bl
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steady.free hf hz
    have bl₁ := bl.more ((long_stays hG _).free hf ⟨hz, le_rfl⟩).2
    split
    swap
    · exact Gives.pure ap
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
    refine Gives.bind (((batch_apart hG hz₁ (by rw [kp]; simp) ⟨j, wb.subset hj, hC⟩ _ ap bl₁).and
      (gives_of_always (batch_good _ _ _ _ _ _) _ _)).both reached_steady hz₁ fun ⟨⟨y, signed⟩, M₂⟩ m₂ z₂ hz₂ ⟨gr, good⟩ => Gives.bind ?_)
    have hp'' : ∀ e ∈ (if signed = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by split_ifs <;> exact hp'
    exact (ih hz₂ (by cases y; exacts [hp'', Find.note_pairs _ _ _ _ hp'' (good _ rfl)]) gr.1 gr.2).mono fun r _ _ h => Gives.pure h
theorem keptApart : KeptApart := fun G B n N hG => watched_zero _ _ fun g r hr => by
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y _ _ => Apart y.2.2 :=
    Gives.bind (Gives.hear fun a z hf => Gives.bind ((life_apart (M := { limit := N }) hG a.key _ n (reached_steady.free hf start) (fun _ h => by cases h) .nil nofun).mono
      fun _ _ _ h => Gives.pure h))
  rw [fixed_pure, PMF.pure_apply, decide_eq_false (not_not.2 (Wp.sound B rule B.first y hy)), if_neg nofun]
end MoulinHelped.Fallback.Twice
