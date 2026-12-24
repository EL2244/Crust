import MoulinHelped.Live.Proof.NoFinding.Opens
import MoulinHelped.Proof.Findings.CleanBase
open MoulinMajority
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {m : CoordRuns G} {w : World G} {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {s₀ s : FaithfulState G}

theorem replayed_of_after {β : Type} {p : PreCommit G β} {L : List (Broadcast G)} {n : ℕ} {f k} (hn : n < L.length)
    (e : p.after ((L.take n).map fun r => (r, r.list)) = .send f k) : (replayed p L)[n]? = some f := by
  induction L generalizing p n with
  | nil => simp at hn
  | cons r L ih =>
    cases p with
    | send s' k' =>
      cases n with
      | zero => simp only [List.take_zero, List.map_nil, PartySteps.after_nil] at e; cases e; rfl
      | succ n =>
        simp only [List.take_succ_cons, List.map_cons, PartySteps.after] at e
        exact ih (by simpa using hn) e
    | done b => cases n <;> simp [PartySteps.after] at e
    | fail => cases n <;> simp [PartySteps.after] at e
    | ask x k' => exact x.elim

theorem Follows.task (hf : Follows t s₀ h s) (ht : s₀.t = t) : s.t = t := by rw [hf.same]; exact ht
theorem Follows.keys' (hf : Follows t s₀ h s) (two : 2 ≤ h.rounds.length) : h.streams = fun j i => (s.T j i, s.T i j) := by
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, h.rounds[1]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact (hf.bound y₁ hy₁).1

theorem deal_body (i : Party G) {o o' : PartyState G} (hk : o.streams = o'.streams) :
    ({ deal := fun b => t.plan.entry t i o b } : Message G) = { deal := fun b => t.plan.entry t i o' b } := by
  obtain ⟨k1, h1, d1⟩ := o; obtain ⟨k2, h2, d2⟩ := o'; cases hk; rfl

theorem honest_replay (hG : G.Ok) (hb : Opens t) (hw : w.Sane Task.plan) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length)
    {x : Party G → Response G} {j a} (hj : j ∈ t.parties \ G.corrupt) (ha : w.runs[c j]? = some a) (hx : x j = .disclosed (w.own a).streams a.own.2) :
    ∀ n, 1 ≤ n → n < h.rounds.length → ∃ s, h.sentOf t j n = some s ∧ ∃ y ∈ h.rounds[n]?, s.body (h.shownOwn t x j) = y.1 j := by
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
  have sh := (shown_agrees_o hG hb hw tied three hj ha hx).2
  intro n _ hn
  have hlen : a.log.length = h.rounds.length := by simpa using congrArg List.length hl
  obtain ⟨z, hz⟩ : ∃ z, a.log.reverse[n]? = some z := ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  obtain ⟨y', hy'⟩ : ∃ y', h.rounds[n]? = some y' := ⟨_, List.getElem?_eq_getElem hn⟩
  refine ⟨z.1, by rw [RoundLog.sentOf, rp, List.getElem?_map, hz]; rfl, y', hy', ?_⟩
  have h1 : z.2 = y'.1 j := by
    have := congrArg (·[n]?) hl
    simp only [List.getElem?_map, hy', Option.map_some] at this
    rw [hz, Option.map_some, Option.some.injEq] at this
    exact this
  have hz' : z ∈ a.log := List.mem_reverse.1 (List.mem_of_getElem? hz)
  rw [← h1, hw.seen a (List.mem_of_getElem? ha) z hz', ← sh z hz']
  rfl

theorem next_after (hf : Follows t s₀ h s) (ht : s₀.t = t) (n : ℕ) (j : Party G) :
    s.stepsAfter ((views h).take n) j = (t.plan.party t j).after (((h.rounds.map (·.2.broadcast)).take n).map fun r => (r, r.list)) := by
  simp only [FaithfulState.stepsAfter, hf.task ht, views, List.map_take, List.map_map]
  rfl
theorem shownOwn_corrupt {w : World G} {j : Party G} (hj : j ∈ G.corrupt) : h.shownOwn t (shows h c w s) j =
    ⟨fun i => (s.T j i, s.T i j), h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0, h.dither j⟩ := by
  simp [RoundLog.shownOwn, shows, hj]
theorem own_plain (hf : Follows t s₀ h s) (ht : s₀.t = t) (hk : t.slots = 0) {w : World G} {j : Party G} (hj : j ∈ G.corrupt) {n : ℕ}
    (two : 2 ≤ n) (hn : n ≤ h.rounds.length) : s.holds ((views h).take n) j = h.shownOwn t (shows h c w s) j := by
  rw [shownOwn_corrupt hj]
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, h.rounds[1]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have e1 : ((views h).take n)[1]? = some y₁.2 := by
    rw [List.getElem?_take_of_lt (by omega), views, List.getElem?_map, hy₁]; rfl
  simp only [FaithfulState.holds, hf.task ht]
  congr 1
  · rw [Find.fold_plain hk (f := fun (v : View G) => (v.priv j).received), Find.fold_plain hk (f := fun (y : (Party G → Message G) × View G) => (y.2.priv j).received),
      e1, hy₁]
    rfl
  · rw [e1]; exact (hf.bound y₁ hy₁).2 j hj
theorem corrupt_replay_plain (hf : Follows t s₀ h s) (ht : s₀.t = t) (hk : t.slots = 0) {w : World G} {j : Party G} (hj : j ∈ t.parties ∩ G.corrupt) :
    ∀ n, 1 ≤ n → n < h.rounds.length → ∃ f, h.sentOf t j n = some f ∧ ∃ y ∈ h.rounds[n]?, f.body (h.shownOwn t (shows h c w s) j) = y.1 j := by
  intro n hn1 hn
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[n]? = some y := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨f, k, hnext, hbody⟩ := hf.sent n y hy j hj
  rw [next_after hf ht] at hnext
  have hs : h.sentOf t j n = some f := replayed_of_after (by simpa using hn) hnext
  refine ⟨f, hs, y, hy, ?_⟩
  rw [hbody]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    rw [Find.sentOf_one hk h j (by omega)] at hs
    cases hs
    exact deal_body j (by rw [shownOwn_corrupt (mem_inter.1 hj).2]; rfl)
  · rw [own_plain hf ht hk (mem_inter.1 hj).2 h2 hn.le]

theorem fold_views (l : List ((Party G → Message G) × View G)) (j : Party G) :
    (l.map (·.2)).zipIdx.foldl (fun x y => t.receives y.2 x (y.1.priv j).received) 0 = l.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 := by
  rw [List.zipIdx_map, List.foldl_map]
  rfl
theorem fold_prefix (hk : t.slots ≠ 0) {α : Type} (L R : List α) (F : α → Bool → Party G → Vals) (b : Bool) (j : Party G) {x : ℕ}
    (hx : x < place t b (L.length + 1)) :
    (L ++ R).zipIdx.foldl (fun x y => t.receives y.2 x (F y.1)) 0 b j x = L.zipIdx.foldl (fun x y => t.receives y.2 x (F y.1)) 0 b j x := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R a ih =>
    rw [← List.append_assoc, Find.fold_hands, hands_keep hk (Or.inl (lt_of_lt_of_le hx (place_le_of (by simp))))]
    exact ih
theorem corrupt_replay_packed (hG : G.Ok) (hb : Opens t) (hk : t.slots ≠ 0) {w : World G} (hw : w.Sane Task.plan) (tied : Tied t h c m w)
    (hf : Follows t s₀ h s) (ht : s₀.t = t) {j : Party G} (hj : j ∈ t.parties ∩ G.corrupt) :
    ∀ n, 1 ≤ n → n < h.rounds.length → ∃ f, h.sentOf t j n = some f ∧ ∃ y ∈ h.rounds[n]?, f.body (h.shownOwn t (shows h c w s) j) = y.1 j := by
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  intro n hn1 hn
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[n]? = some y := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨f, k, hnext, hbody⟩ := hf.sent n y hy j hj
  rw [next_after hf ht] at hnext
  have hs : h.sentOf t j n = some f := replayed_of_after (by simpa using hn) hnext
  refine ⟨f, hs, y, hy, ?_⟩
  obtain ⟨l, y', e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, -, -, -, -, lt, go, -⟩ := Name.waits_run ok hw e (tied.runs j₀ hj₀)
  have hnl : n ≤ l.length := by simp [e] at hn; omega
  set d : Transcript G := ⟨t, ((h.rounds.map (·.2.broadcast)).take n).reverse⟩ with hd
  have dlen : d.past.length = n := by simp [hd]; omega
  have dgots : d.gots = ((h.rounds.map (·.2.broadcast)).take n).map fun r => (r, r.list) := by simp [hd, Transcript.gots]
  have godd : Goes t d.reply n := (goes_congr fun e' he' => by
    simp only [hd, Transcript.reply, List.reverse_reverse, RoundLog.digest, e, List.dropLast_concat, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.map_append, List.getElem?_append_left (by simp; omega)]).2 (go.mono hnl)
  obtain ⟨⟨k', hk'⟩, -⟩ := (stages G t ok t.plan j d rfl).1 (by rw [dlen]; omega) (by rw [dlen]; exact godd)
  rw [dgots, dlen, hnext] at hk'
  cases hk'
  rw [hbody]
  refine (causal G t ok d.reply j (n + 1) _ _ (by simpa using godd) ?_ (fun h3 => ?_) fun b x hx => ?_).symm
  · rw [shownOwn_corrupt (mem_inter.1 hj).2]; rfl
  · obtain ⟨y₁, hy₁⟩ : ∃ y₁, h.rounds[1]? = some y₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [shownOwn_corrupt (mem_inter.1 hj).2]
    simp only [FaithfulState.holds]
    rw [List.getElem?_take_of_lt (by omega), views, List.getElem?_map, hy₁]
    exact (hf.bound y₁ hy₁).2 j (mem_inter.1 hj).2
  · rw [shownOwn_corrupt (mem_inter.1 hj).2]
    simp only [FaithfulState.holds, hf.task ht, views]
    rw [← List.map_take, fold_views]
    have := fold_prefix hk (h.rounds.take n) (h.rounds.drop n) (fun y => (y.2.priv j).received) b j (x := x)
      (by rw [List.length_take, min_eq_left hn.le]; exact hx)
    rw [List.take_append_drop] at this
    exact this.symm

theorem cleanRule : CleanRule := by
  intro G t h c m w s₀ s hG hρ hb hw ht tied hf three
  have two : 2 ≤ h.rounds.length := by omega
  have nok := namedOk_of_tied tied two
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, h.rounds[0]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨act, -, fp⟩ := ((tied.formed 0 y₀ hy₀)).parts
  have keysH (i) (hi : i ∈ t.parties \ G.corrupt) : ∃ a, w.runs[c i]? = some a ∧ (h.shownOwn t (shows h c w s) i).streams = (w.own a).streams ∧
      (∀ j ∈ G.corrupt, (w.own a).streams j = (s.T i j, s.T j i)) ∧
      ∀ j ∉ G.corrupt, (w.own a).streams j = let T := (a.transcript.sid.bind (w.tables.lookup ·)).getD 0; (T i j, T j i) := by
    obtain ⟨-, a, ha, sa, da, -, -, nm, -⟩ := tied.runs i hi
    refine ⟨a, ha, by simp [RoundLog.shownOwn, shows, (mem_sdiff.1 hi).2, ha], fun j hj => ?_, fun j hj => ?_⟩
    · simp only [World.own, nm y₀ hy₀ two, hf.named y₀ hy₀ i j hj, Option.getD_some]
    · obtain ⟨-, b, hb', -, -, nb⟩ := nok i hi
      cases ha.symm.trans hb'
      simp only [World.own, nb j hj, Option.getD_none, if_neg hj, sa]
  refine ⟨fun i hi => ?_, fun i hi j _ => ?_, fun i hi c' _ => ?_, fun i hi j hs => ?_, fun i hi n h1 hn => ?_⟩
  · by_cases hc : i ∈ G.corrupt
    · exact ⟨_, _, if_pos hc⟩
    · obtain ⟨-, a, ha, -⟩ := tied.runs i (mem_sdiff.2 ⟨hi, hc⟩)
      exact ⟨(w.own a).streams, a.own.2, by simp [shows, hc, ha]⟩
  · rw [shownOwn_corrupt (mem_inter.1 hi).2, hf.keys' two]
  · rw [shownOwn_corrupt (mem_inter.1 hi).2]
  · have hj : j ∈ t.parties := mem_of_mem_erase hs.1
    by_cases hi' : i ∈ G.corrupt <;> by_cases hj' : j ∈ G.corrupt
    · rw [shownOwn_corrupt hi', shownOwn_corrupt hj']; rfl
    · obtain ⟨b, -, eb, cb, -⟩ := keysH j (mem_sdiff.2 ⟨hj, hj'⟩)
      rw [shownOwn_corrupt hi', eb, cb i hi']; rfl
    · obtain ⟨a, -, ea, ca, -⟩ := keysH i (mem_sdiff.2 ⟨hi, hi'⟩)
      rw [shownOwn_corrupt hj', ea, ca j hj']; rfl
    · obtain ⟨a, ha, ea, -, na⟩ := keysH i (mem_sdiff.2 ⟨hi, hi'⟩)
      obtain ⟨b, hb', eb, -, nb⟩ := keysH j (mem_sdiff.2 ⟨hj, hj'⟩)
      obtain ⟨-, a', ha', -, da, -⟩ := tied.runs i (mem_sdiff.2 ⟨hi, hi'⟩)
      obtain ⟨-, b', hb'', -, db, -⟩ := tied.runs j (mem_sdiff.2 ⟨hj, hj'⟩)
      cases ha.symm.trans ha'
      cases hb'.symm.trans hb''
      rw [ea, eb, na j hj', nb i hi', da, db]
      rfl
  · by_cases hc : i ∈ G.corrupt
    · by_cases hk : t.slots = 0
      · exact corrupt_replay_plain hf ht hk (mem_inter.2 ⟨hi, hc⟩) n h1 hn
      · exact corrupt_replay_packed hG hb hk hw tied hf ht (mem_inter.2 ⟨hi, hc⟩) n h1 hn
    · obtain ⟨-, a, ha, -⟩ := tied.runs i (mem_sdiff.2 ⟨hi, hc⟩)
      exact honest_replay hG hb hw tied three (mem_sdiff.2 ⟨hi, hc⟩) ha (by simp [shows, hc, ha]) n h1 hn
end MoulinHelped.Live
