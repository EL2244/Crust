import MoulinMajority.Proof.Blame.EarlyStep
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {z : St U} {m : CoordRuns G} {w : World G} {t : Task G} {h : RoundLog G}
  {c : Party G → ℕ}

def RoundLog.shown (t : Task G) (h : RoundLog G) (x : Party G → Response G) (i : Party G) : PartyState G := match x i with
  | .disclosed k d => ⟨k, h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, d⟩
  | _ => ⟨0, 0, 0⟩
abbrev Task.Shares (t : Task G) (i j : Party G) : Prop := j ∈ t.parties.erase i ∧ (i ∈ t.dealers ∨ j ∈ t.dealers ∨ t.slots ≠ 0)
variable (t h) (o : Party G → PartyState G)
def RoundLog.unbound : List (Party G) := t.sortedParties.filter fun i => i ∈ G.corrupt ∧ ((∃ j, t.Shares i j ∧ (o i).streams j ≠ h.streams i j) ∨
  i ∈ t.rounders ∧ ∃ c < t.candidates, (o i).dither c ≠ h.dither i c)
def unequal : List (Finset (Party G)) := (t.sortedParties.product t.sortedParties).filterMap fun (i, j) =>
  if i < j ∧ t.Shares i j ∧ (o i).streams j ≠ ((o j).streams i).swap then some {i, j} else none
def RoundLog.differs (i : Party G) : ℕ := (List.zipWith (fun s y => s.body (o i) ≠ y.1 i)
  (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast))) h.rounds).tail.findIdx id
def RoundLog.verdict : Finding G := if h.unbound t o ≠ [] ∨ unequal t o ≠ [] then { blamed := h.unbound t o, disputes := unequal t o } else
  { blamed := t.sortedParties.filter fun i => h.differs t o i + 1 < h.rounds.length ∧ ∀ j ∈ t.parties, h.differs t o i ≤ h.differs t o j }
abbrev IsShow (x : Response G) : Prop := x matches .disclosed ..
theorem ending_eq (c : Party G → ℕ) : h.discloseAndReplay t c = gather t {} false (fun j => move (.abort (c j))) >>= fun y =>
    pure (if (sortMessages t y.2.1 IsShow).Nonempty then sortMessages t y.2.1 IsShow else h.verdict t (h.shown t y.2.1)) := by
  unfold RoundLog.discloseAndReplay RoundLog.verdict
  congr 1
  funext y
  rw [apply_ite pure, apply_ite pure]
  rfl
variable {t h o}

theorem replayed_eq {β : Type} {p : PreCommit G β} {l : List (Broadcast G)} {s k} (e : p.after (l.map fun r => (r, r.list)) = .send s k)
    (r : Broadcast G) : replayed p (l ++ [r]) = p.sent (l.map fun r => (r, r.list)) := by
  induction l generalizing p with
  | nil => rw [List.map_nil, PartySteps.after_nil] at e; subst e; simp [replayed]
  | cons x l ih =>
    obtain ⟨s', k', rfl⟩ := PartySteps.eq_fly_of_after _ e
    exact congrArg (s' :: ·) (ih e)
theorem named_none (hw : w.Sane Task.plan) (hb : t.Batch) {b : PrepRun G} (hm : b ∈ w.runs) (ht : b.transcript.task = t) {i : Party G}
    (hi : i ∉ G.corrupt) : b.own.1.named i = none := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
  by_contra hne
  have := (hw.runs n b hn).early.2.2.2 i hi hne
  obtain ⟨-, S, key, K, rfl⟩ := hb
  simp [ht, Task.receivers] at this
theorem differs_honest (hG : G.Ok) (hb : t.Batch) (hw : w.Sane Task.plan) (tied : Tied t h c m w) {j a} (hj : j ∈ t.parties \ G.corrupt)
    (ha : w.runs[c j]? = some a) (ho : ∀ z ∈ a.log, z.1.body (o j) = z.1.body (w.own a)) : h.differs t o j + 1 = h.rounds.length := by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨a₁, k, s, ha₁, e₁, hd, hs, len⟩ : ∃ a₁ k s, w.runs[c j]? = some a₁ ∧ a₁.party = j ∧ a₁.transcript = h.digest t ∧
      (t.plan.party t j).after h.gots.dropLast = .send s k ∧ a₁.log.length = l.length + 1 := by
    by_cases hk : t.slots = 0
    · obtain ⟨a₁, σ, k, ha₁, e₁, hd, -, -, hs, -, len, -⟩ := (tied.runs j hj).run hk hw e
      exact ⟨a₁, k, _, ha₁, e₁, hd, hs, len⟩
    · obtain ⟨a₁, k, ha₁, e₁, hd, -, -, -, hs, -, len, -⟩ := Name.waits_run ⟨hG, hb.1, hk⟩ hw e (tied.runs j hj)
      exact ⟨a₁, k, _, ha₁, e₁, hd, hs, len⟩
  obtain ⟨-, a₂, ha₂, -, -, -, hl, -⟩ := tied.runs j hj
  cases ha.symm.trans ha₁
  cases ha.symm.trans ha₂
  have g : h.gots.dropLast = (l.map (·.2.broadcast)).map fun r => (r, r.list) := by simp [RoundLog.gots, e]
  have sent := (hw.runs _ a ha).sent
  simp only [steps, hd, show (h.digest t).task = t from rfl, (digest_gots e).1, e₁] at sent
  have rp : replayed (t.plan.party t j) (h.rounds.map (·.2.broadcast)) = a.log.reverse.map (·.1) := by
    rw [e, List.map_append, List.map_singleton, replayed_eq (g ▸ hs), sent, g]
  have hlen : a.log.length = h.rounds.length := by simpa using congrArg List.length hl
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  rw [RoundLog.differs, rp]
  erw [co]
  rw [List.findIdx_eq_length.2 fun x hx => ?_]
  · simp only [List.length_tail, List.length_zipWith, List.length_map, List.length_reverse, hlen, min_self]
    simp [e]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_tail hp)
    obtain ⟨s, y', h1, h2, rfl⟩ := List.getElem?_zipWith_eq_some.1 hn
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨x, hx', rfl⟩ := h1
    have := congrArg (·[n]?) hl
    simp only [List.getElem?_map, hx', h2, Option.map_some, Option.some.injEq] at this
    rw [id, ← this, ho x (List.mem_reverse.1 (List.mem_of_getElem? hx')),
      hw.seen a (List.mem_of_getElem? ha) x (List.mem_reverse.1 (List.mem_of_getElem? hx'))]
    simp
theorem verdict_holds (hG : G.Ok) (hw : w.Sane Task.plan) (hb : t.Batch) (tied : Tied t h c m w)
    (ho : ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ w.runs[c j]?, (o j).streams = (w.own a).streams ∧ ∀ z ∈ a.log, z.1.body (o j) = z.1.body (w.own a))
    (m' : CoordRuns G) : (h.verdict t o).Holds t m' := by
  unfold RoundLog.verdict
  split_ifs
  · refine ⟨fun i hi => ?_, fun e he => ?_, ⟨List.nodup_nil, nofun⟩, nofun⟩
    · exact ⟨(List.mem_filter.1 hi).1, (of_decide_eq_true (List.mem_filter.1 hi).2).1⟩
    · obtain ⟨⟨i, j⟩, hm, he⟩ := List.mem_filterMap.1 he
      dsimp only at he
      split_ifs at he with hp
      cases he
      obtain ⟨hi, hj⟩ := List.pair_mem_product.1 hm
      refine ⟨card_pair hp.1.ne, insert_subset (List.mem_toFinset.2 hi) (singleton_subset_iff.2 (List.mem_toFinset.2 hj)), fun hd => ?_⟩
      rw [disjoint_insert_left, disjoint_singleton_left] at hd
      have hi' := mem_sdiff.2 ⟨mem_list.1 hi, hd.1⟩
      have hj' := mem_sdiff.2 ⟨mem_list.1 hj, hd.2⟩
      obtain ⟨a, ha, e₁, -⟩ := ho i hi'
      obtain ⟨b, hb', e₂, -⟩ := ho j hj'
      obtain ⟨-, a', ha', s₁, d₁, -⟩ := tied.runs i hi'
      obtain ⟨-, b', hb'', s₂, d₂, -⟩ := tied.runs j hj'
      cases ha.symm.trans ha'
      cases hb'.symm.trans hb''
      refine hp.2.2 ?_
      simp only [e₁, e₂, World.own, named_none hw hb (List.mem_of_getElem? ha) (by rw [d₁]; rfl) hd.2,
        named_none hw hb (List.mem_of_getElem? hb') (by rw [d₂]; rfl) hd.1, d₁, d₂, s₁, s₂, hd.1, hd.2, if_false,
        Option.getD_none, Prod.swap]
  · refine ⟨fun i hi => ⟨(List.mem_filter.1 hi).1, by_contra fun hc => ?_⟩, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩
    have hi' := mem_sdiff.2 ⟨mem_list.1 (List.mem_filter.1 hi).1, hc⟩
    obtain ⟨a, ha, -, e⟩ := ho i hi'
    exact (of_decide_eq_true (List.mem_filter.1 hi).2).1.ne (differs_honest hG hb hw tied hi' ha e)
theorem shown_honest (hk : t.slots = 0) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length) {j a x} (hj : j ∈ t.parties \ G.corrupt)
    (ha : w.runs[c j]? = some a) (hx : x j = .disclosed (w.own a).streams a.own.2) : h.shown t x j = w.own a := by
  obtain ⟨-, a', ha', -, -, -, -, -, h2⟩ := tied.runs j hj
  cases ha.symm.trans ha'
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  have len : l.length ≠ 1 := by rw [e] at three; simp at three; omega
  rw [e, List.dropLast_concat] at h2
  rw [RoundLog.shown, hx, e, List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, zero_add]
  rw [Task.hands_plain hk l.length, if_neg len, ← h2]
  rfl

theorem shown_agrees (hG : G.Ok) (hb : t.Batch) (hw : w.Sane Task.plan) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length)
    {j a x} (hj : j ∈ t.parties \ G.corrupt) (ha : w.runs[c j]? = some a) (hx : x j = .disclosed (w.own a).streams a.own.2) :
    (h.shown t x j).streams = (w.own a).streams ∧ ∀ z ∈ a.log, z.1.body (h.shown t x j) = z.1.body (w.own a) := by
  by_cases hk : t.slots = 0
  · rw [shown_honest hk tied three hj ha hx]; exact ⟨rfl, fun _ _ => rfl⟩
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨a₁, k, ha₁, e₁, hd, lt, go, -, -, -, -, -⟩ := Name.waits_run ok hw e (tied.runs j hj)
  cases ha.symm.trans ha₁
  obtain ⟨-, a', ha', -, -, -, -, -, h2⟩ := tied.runs j hj
  cases ha.symm.trans ha'
  rw [e, List.dropLast_concat] at h2
  refine ⟨by simp [RoundLog.shown, hx], fun z hz => ?_⟩
  have sent := (hw.runs _ a ha).sent
  simp only [steps, hd, show (h.digest t).task = t from rfl, (digest_gots e).1, e₁] at sent
  have st := ((stages G t ok t.plan j (h.digest t) rfl).1 (by rw [(digest_gots e).2.1]; exact lt)
    (by rw [(digest_gots e).2.1]; exact go)).2
  rw [(digest_gots e).1, (digest_gots e).2.1] at st
  obtain ⟨n, hn, hz1⟩ := List.mem_map.1 (show z.1 ∈ (List.range' 1 (l.length + 1)).map (sentAt t (h.digest t).reply j) by
    rw [← st, ← sent]; exact List.mem_map.2 ⟨z, List.mem_reverse.2 hz, rfl⟩)
  rw [List.mem_range'_1] at hn
  rw [← hz1]
  refine causal G t ok (h.digest t).reply j n _ _ (go.mono (by omega)) (by simp [RoundLog.shown, hx])
    (fun _ => by simp [RoundLog.shown, hx, World.own]) fun b x' hx' => ?_
  simp only [RoundLog.shown, hx, World.own, e, List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons,
    List.foldl_nil, zero_add]
  rw [hands_keep hk (Or.inl (lt_of_lt_of_le hx' (place_le_of (by omega)))), h2]
theorem ending_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (hz : z.1.Sane Task.plan) (tied : Tied t h c m z.1)
    (three : 3 ≤ h.rounds.length) (open' : t.slots = 0 → ∀ echo κ, t.plan.stage t h.gots.dropLast ≠ some (.inl (.lock echo κ)))
    (few : t.slots ≠ 0 → h.rounds.length ≤ 17) : Gives μ (h.discloseAndReplay t c) m z fun y m' _ => m.Le m' ∧ y.Holds t m' := by
  rw [ending_eq]
  refine Gives.bind ((showStep' G U μ t m z hG hρ hb hz h c tied (by omega) open' few).mono
    fun y m' z' ⟨le, said, hd, hp⟩ => Gives.pure ⟨le, ?_⟩)
  split_ifs with hs
  · refine taken_holds hd fun j hj => .inr (.inr ?_)
    obtain ⟨a, -, e⟩ := hp j hj
    rw [e]
    exact ⟨rfl, nofun, nofun⟩
  · refine verdict_holds hG hz hb tied (fun j hj => ?_) m'
    obtain ⟨a, ha, e⟩ := hp j hj
    exact ⟨a, ha, shown_agrees hG hb hz tied three hj ha ((taken_none hd hs hj).1.trans e)⟩
end MoulinMajority
