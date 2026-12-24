import MoulinHelped.Live.Proof.NoFinding.Blame
import MoulinHelped.Proof.Blame.LateRule
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {β γ : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}

variable (g) in
def saved (o : OutputShares) : PostCommit G β → Vals → Vals
  | .ask x k, y => saved o (k (x.at g)) (shareAfterCall o y x)
  | _, y => y
theorem settle_spec (j : Party G) (o : OutputShares) (p : PostCommit G β) (y : Vals) :
    NoDraw (answerCalls j o p y) ∧ eval g (answerCalls j o p y) = (p.run g, saved g o p y) := by
  induction p generalizing y with
  | ask x k ih =>
    rw [answerCalls]
    exact ⟨noDraw_bind (noDraw_serve' ..) fun _ => (ih _ _).1, by rw [eval_bind, eval_serve]; exact (ih _ _).2⟩
  | _ => exact ⟨trivial, rfl⟩
variable (g) in
def FaithfulState.gone (s : FaithfulState G) (p : Party G → PostCommit G (Option ReadyBatch)) (lead : PostCommit G (Option ReadyBatch)) : FaithfulState G :=
  { s with steps := fun j => (p j).run g, lead := lead.run g
           share := if isKeygen s.t then fun j => saved g (s.keep j) (p j) (s.share j) else s.share }
theorem says_goOn {i p lead} {f : FaithfulState G → β} {y} (h : y ∈ (fixed g (f <$> s.advance i p lead)).support) : y = f (s.gone g p lead) := by
  have n : NoDraw (s.advance i p lead) :=
    noDraw_bind (noDraw_each fun _ => (settle_spec (g := g) ..).1) fun _ => noDraw_bind (settle_spec (g := g) ..).1 fun _ => trivial
  rw [fixed_eval g (noDraw_map _ n), PMF.mem_support_pure_iff, eval_map] at h
  rw [h, FaithfulState.advance]
  simp only [eval_bind, eval_each, eval_pure, (settle_spec (g := g) _ _ _ _).2]
  rfl
def FaithfulState.placed (s : FaithfulState G) (wv : Bool) (i : Party G) : FaithfulState G := if wv then s.afterSessionRound i else s.afterOpeningRound i
section
variable {i : Party G}
theorem loaded_fly {f k} (n : ¬ isKeygen s.t) (e : s.lead = .send f k) (h : f.echo ≠ ∅) : s.afterOpeningRound i = { s with phase := .load i } := by
  unfold FaithfulState.afterOpeningRound; rw [if_neg n]; split
  · rename_i e'; cases e.symm.trans e'; exact if_neg h
  · rename_i e'; cases e.symm.trans e'
  · rename_i e' _; exact absurd e (e' _ _)
theorem loaded_last {f k} (n : ¬ isKeygen s.t) (e : s.lead = .fail ∨ s.lead = .send f k ∧ f.echo = ∅) : s.afterOpeningRound i = s.batchOver none := by
  unfold FaithfulState.afterOpeningRound; rw [if_neg n]; split
  · rename_i e'; rcases e with e | ⟨e, h⟩ <;> cases e.symm.trans e'; exact if_pos h
  · rename_i e'; rcases e with e | ⟨e, h⟩ <;> cases e.symm.trans e'
  · rfl
theorem loaded_done {p} (n : ¬ isKeygen s.t) (e : s.lead = .done (some p)) : s.afterOpeningRound i = FaithfulState.awaitRequest { s with pool := some p } i := by
  unfold FaithfulState.afterOpeningRound; rw [if_neg n]; split
  · rename_i e'; cases e.symm.trans e'
  · rename_i e'; cases e.symm.trans e'; rfl
  · rename_i _ e'; exact absurd e (e' _)
theorem waved_fly {f k} (e : s.lead = .send f k) (h : f.echo ≠ ∅) : s.afterSessionRound i = { s with phase := .wave i } := by
  unfold FaithfulState.afterSessionRound; split
  · rename_i e'; cases e.symm.trans e'; rw [if_neg h]
  · rename_i e'; exact absurd e (e' _ _)
theorem waved_last {f k} (e : s.lead = .fail ∨ s.lead = .send f k ∧ f.echo = ∅) : s.afterSessionRound i = { s with phase := .tell i } := by
  unfold FaithfulState.afterSessionRound; split
  · rename_i e'; rcases e with e | ⟨e, h⟩ <;> cases e.symm.trans e'; rw [if_pos h]
  · rfl
theorem briefed_fly {f k} (e : s.lead = .send f k) (h : ∀ v, f.step = .release v → False) : s.afterShortRound i = { s with phase := .brief i } := by
  unfold FaithfulState.afterShortRound; split
  · rename_i e'; cases e.symm.trans e'; split
    exacts [(h _ ‹_›).elim, rfl]
  · rename_i e'; exact absurd e (e' _ _)
theorem briefed_last {f k v} (e : s.lead = .send f k) (h : f.step = .release v) : s.afterShortRound i = { s with phase := .tell i } := by
  unfold FaithfulState.afterShortRound; split
  · rename_i e'; cases e.symm.trans e'; rw [h]; rfl
  · rfl
theorem briefed_end (e : ∀ f k, s.lead ≠ .send f k) : s.afterShortRound i = { s with phase := .tell i } := by
  unfold FaithfulState.afterShortRound; split
  · rename_i e'; exact absurd e' (e _ _)
  · rfl
end
structure Like (s₀ s : FaithfulState G) : Prop where
  (key : s.key = s₀.key) (plan : s.plan = s₀.plan) (picked : s.picked = s₀.picked) (left : s.left = s₀.left) (fuel : s.fuel = s₀.fuel)
  (signed : s.signed = s₀.signed) (t : s.t = s₀.t) (pool : s.pool = s₀.pool)
  share : ¬ isKeygen s₀.t → s.share = s₀.share
variable (g) (t : Task G) (o : Party G → OutputShares)
structure Rides (s₀ : FaithfulState G) (lead : PostCommit G (Option ReadyBatch)) (q : Party G → PostCommit G (Option ReadyBatch)) (u : FaithfulState G) : Prop where
  like : Like s₀ u
  lead : ¬ isKeygen s₀.t → u.lead = lead.run g
  seats : ∀ j ∈ t.parties ∩ G.corrupt, u.keep j = o j ∧ u.steps j = (q j).run g ∧
    (isKeygen s₀.t → ∃ y, u.share j = saved g (o j) (q j) y)
variable (D) in
def Reacts (i : Party G) (wv : Bool) (s₀ : FaithfulState G) (lead : PostCommit G (Option ReadyBatch)) (q : Party G → PostCommit G (Option ReadyBatch)) (v : View G)
    (s : FaithfulState G) : Prop := ∀ said w s', (∀ j k d, said j ≠ .disclosed k d) → Says g D s { v with said := said } w s' →
  ∃ u, Rides g t o s₀ lead q u ∧ w = u.messages ∧ s' = u.placed wv i
variable {g t o}
theorem reacts_next {i wv s₀ lead q u f k} {f' : Party G → Outgoing G OutputShares}
    {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : Rides g t o s₀ lead q u) (hl : lead.run g = .send f k)
    (hq : ∀ j ∈ t.parties ∩ G.corrupt, (q j).run g = .send (f' j) (k' j) ∧ (f' j).spread = f.spread)
    (mk : isKeygen s₀.t → wv = false) (echo : ¬ isKeygen s₀.t → f.echo ≠ ∅) (v : View G) :
    Reacts g D t o i wv s₀ (k v.broadcast (hubEntries f v i)) (fun j => k' j v.broadcast (hubEntries f v j)) v (u.placed wv i) := by
  intro said w s' _ hs
  obtain ⟨φ, hφ, e⟩ : ∃ φ, (φ = if wv then Phase.wave i else .load i) ∧ u.placed wv i = { u with phase := φ } := by
    refine ⟨_, rfl, ?_⟩
    by_cases n : isKeygen s₀.t
    · cases mk n
      exact if_pos (h.like.t ▸ n)
    have e := (h.lead n).trans hl
    cases wv
    · exact loaded_fly (h.like.t ▸ n) e (echo n)
    · exact waved_fly e (echo n)
  rw [e] at hs
  obtain ⟨δ, go⟩ : ∃ δ, (w, s') = (fun s : FaithfulState G => (s.messages, FaithfulState.placed { s with deposit := δ } wv i)) (FaithfulState.gone g { u with phase := φ }
      (fun j => afterReply { v with said := said } j (u.steps j)) (afterReply { v with said := said } i u.lead)) := by
    subst hφ
    cases wv <;> exact ⟨_, says_goOn hs⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj go
  refine ⟨{ FaithfulState.gone g { u with phase := φ } (fun j => afterReply { v with said := said } j (u.steps j)) (afterReply { v with said := said } i u.lead) with deposit := δ },
    ⟨⟨h.like.key, h.like.plan, h.like.picked, h.like.left, h.like.fuel, h.like.signed, h.like.t, h.like.pool, fun n => ?_⟩,
    fun n => ?_, fun j hj => ⟨(h.seats j hj).1, ?_, fun n => ⟨u.share j, ?_⟩⟩⟩, rfl, rfl⟩
  · simp only [FaithfulState.gone, h.like.t, if_neg n]; exact h.like.share n
  · simp only [FaithfulState.gone, h.lead n, hl]; rfl
  · simp only [FaithfulState.gone, (h.seats j hj).2.1, (hq j hj).1, afterReply, (hq j hj).2]; rfl
  · simp only [FaithfulState.gone, h.like.t, if_pos n, (h.seats j hj).1, (h.seats j hj).2.1, (hq j hj).1, afterReply, (hq j hj).2]; rfl

def stores (t : Task G) (K : KeyInfo) (sh : OutputShares → Vals) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> storing t.parties K sh
def reports (K : KeyInfo) : PostCommit G (Option ReadyBatch) := .ask (.report K) fun _ => .done none
variable (t o) in
def Did (q : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) (s : State G) : Prop :=
  (∀ K sh, (∀ j ∈ t.parties \ G.corrupt, q j = stores t K sh) → (j, K, sh (o j)) ∈ s.stored ∧ s.stored.head?.map (·.2.1) = some K) ∧
    ∀ K, (∀ j ∈ t.parties \ G.corrupt, q j = reports K) → (j, K) ∈ s.reports
variable (g t o) in
def Does (q : Party G → PostCommit G (Option ReadyBatch)) (x : Party G → Coordinator G (Response G)) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (visits t x) m z fun y _ z' => ∀ j ∈ t.parties \ G.corrupt, (∃ i, (y j).1 = .complaint i) ∨ Did t o q j z'.2.1
theorem settle_ask {s : State G} {c a x k} (h : s.runs[c]? = some a) : eval g (State.settle realHooks c (.ask x k) s) =
    eval g (State.settle realHooks c (k (x.at g)) (s.served a x (x.at g))) := by
  rw [State.settle, h]; simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
theorem settle_fly_recs {s : State G} {c f k} : (eval g (State.settle realHooks c (.send f k) s)).2.stored = s.stored := by
  rw [State.settle]; cases s.runs[c]? <;> rfl
variable {d : Transcript G} {c : Party G → ℕ}
theorem does_next {f : Outgoing G OutputShares} {f' : Party G → Outgoing G OutputShares} {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    {b : Party G → Message G} (act : CorruptReply G) (sub : f.echo ⊆ t.parties)
    (shape : ∀ j ∈ t.parties \ G.corrupt, Shaped t f (f' j) j ((f' j).body (o j))) (hb : ∀ j ∈ t.parties \ G.corrupt, b j = (f' j).body (o j))
    (flown : ∀ j ∈ t.parties \ G.corrupt, ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1) :
    let v := formReply t f.spread act b {}
    Does g t o (fun j => k' j v.broadcast (hubEntries f v j)) (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m z := by
  intro v
  have list (j) (hj : j ∈ t.parties) (i) (hi : i ∈ t.parties \ G.corrupt) : hubEntries f v j i = (b i).entry j := by
    rw [hb i hi, (shape i hi).2.2 j hj, ← hb i hi]
    cases e : f.spread <;> simp [hubEntries, v, formReply, e, (mem_sdiff.1 hi).1]
  refine (Gives.each (μ := strict G g) (fun _ z => ∀ i ∈ t.parties \ G.corrupt, i ∈ f.echo → (i, d, (b i).entry) ∈ z.2.1.tags)
    (fun j m z => j ∈ t.parties \ G.corrupt → ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1)
    (fun j y _ z => j ∈ t.parties \ G.corrupt → (∃ i, y.1 = .complaint i) ∨ Did t o (fun j => k' j v.broadcast (hubEntries f v j)) j z.2.1)
    (fun j m z hI hP => ?_) (fun i hi e => ?_) flown).mono fun _ _ _ h => h.2
  swap
  · obtain ⟨x, -, a, -, -, -, -, -, -, -, -, h⟩ := flown i hi
    rw [hb i hi]
    exact h ((shape i hi).1 ▸ e)
  split_ifs with hj
  swap
  · exact Gives.pure ⟨hI, fun e => absurd e hj, fun _ _ => ⟨id, fun _ => id⟩⟩
  refine Gives.visit_late (Gives.after ?_)
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v.broadcast (v.priv j)) z.2.1
  obtain ⟨x, hc, a, ha, rfl, hd, ho, -, hl, hk, kept, -⟩ := hP hj
  obtain ⟨e1, e2, -⟩ := shape _ hj
  have e3 : (if (f' a.party).spread then (v.priv a.party).received false else v.broadcast.list) = hubEntries f v a.party := by rw [e2]; rfl
  have tk := take_cases (tags := z.2.1.tags) (apart := fun _ => False) (r := v.broadcast) (p := v.priv a.party) hk hl
    (fun i hi => (mem_filter.1 hi).1) (by rw [e3, list _ (mem_sdiff.1 hj).1 _ hj, hb _ hj]) fun i hi hc => by
      rw [e1] at hi
      have hi' := mem_sdiff.2 ⟨sub (mem_of_mem_erase hi), hc⟩
      exact ⟨not_false, _, hI i hi' (mem_of_mem_erase hi), rfl, hd.symm, by rw [e3, list _ (mem_sdiff.1 hj).1 _ hi']⟩
  have main : let r := eval g (State.answer realHooks (.next (c a.party) v.broadcast (v.priv a.party)) z.2.1)
      ((∃ i, r.1 = .complaint i) ∧ r.2.stored = z.2.1.stored ∧ r.2.reports = z.2.1.reports) ∨
      (∀ K sh, k' a.party v.broadcast (hubEntries f v a.party) = stores t K sh → r.2.stored = (a.party, K, sh (o a.party)) :: z.2.1.stored) ∧
      ∀ K, k' a.party v.broadcast (hubEntries f v a.party) = reports K → r.2.reports = (a.party, K) :: z.2.1.reports := by
    intro r
    simp only [r, answer_next, ha]
    rcases tk with tk | ⟨i, hi, tk⟩ <;> rw [tk] <;> dsimp only
    · have get := put_get ha (a.took v.broadcast)
      rw [e3]
      refine .inr ⟨fun K sh e => ?_, fun K e => ?_⟩ <;> rw [e]
      · change (eval g (State.settle realHooks _ (.ask (.store K sh) fun _ => .send _ _) _)).2.stored = _
        rw [settle_ask get, settle_fly_recs, ← show a.own.2 = o a.party from ho]; rfl
      · rw [reports, settle_ask get]; rfl
    · exact .inl ⟨⟨i, rfl⟩, rfl, rfl⟩
  refine ⟨fun i hi e => sp.1.1 (hI i hi e), fun _ => main.imp (·.1) fun h => ⟨fun K sh e => ?_, fun K e => ?_⟩, fun j' ne =>
    ⟨fun h hj' => (h hj').imp fun _ h => h.other sp (List.subset_append_left _ _) ha ne.symm, fun y h hj' => (h hj').imp_right fun h => ?_⟩⟩
  · rw [h.1 K sh (e _ hj)]; exact ⟨List.mem_cons_self, rfl⟩
  · rw [h.2 K (e _ hj)]; exact List.mem_cons_self
  · rcases main with ⟨-, e1, e2⟩ | main
    · unfold Did; rw [e1, e2]; exact h
    · refine ⟨fun K sh e => ?_, fun K e => ?_⟩
      · rw [main.1 K sh (e _ hj)]; exact ⟨List.mem_cons_of_mem _ (h.1 K sh e).1, rfl⟩
      · rw [main.2 K (e _ hj)]; exact List.mem_cons_of_mem _ (h.2 K e)

section
variable (keep : Bool) (t) (i : Party G) (S : Finset (Party G))
theorem lateD_fly (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G β) (v x new opens c due) :
    coordAfterCommitWith keep t i S (.send f k) v x new opens c due = gather t v opens x >>= fun y =>
      let b := bodies y.2.1; let c := if new then fun j => (y.2.2 j).2 else c
      let names := t.sortedParties.filter fun j => ∃ d ∈ due, shownAt f b j ≠ codeword t.f d (G.point j)
      if (sortMessages t y.2.1 Sends S).Nonempty then pure (.inl (sortMessages t y.2.1 Sends S)) else
      if names ≠ [] then pure (.inl { blamed := names }) else
      (tested t f b).elim (pure (.inl { misfit := some (shownAt f b) })) fun e =>
        if f.echo = ∅ then pure (.inr (none, c)) else
          let v := formReply t f.spread y.1 b {}
          coordAfterCommitWith keep t i S (k v.broadcast (hubEntries f v i)) v (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) false false c
            (if keep ∧ f.spread then some (e 0) else none) := by
  rw [coordAfterCommitWith]
  congr 1
  funext ⟨a, w, at'⟩
  dsimp only
  refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
  change (match tested t f (bodies w) with | some e => _ | _ => _) = _
  cases tested t f (bodies w) <;> rfl
theorem lateD_done (b : β) (v x new opens c due) : coordAfterCommitWith keep t i S (.done b) v x new opens c due = lastReply t S keep (some b) v x c := by
  cases keep <;> rw [coordAfterCommitWith] <;> rfl
theorem lateD_fail (v x new opens c due) : coordAfterCommitWith keep t i S (.fail : PostCommit G β) v x new opens c due = lastReply t S false none v x c := by
  cases keep <;> rw [coordAfterCommitWith] <;> first | rfl | nofun
theorem late_eq_lateD (p : PostCommit G β) : ∀ v x new opens c due, coordAfterCommit t i S p v x new opens c due = coordAfterCommitWith true t i S p v x new opens c due := by
  induction p with
  | done b => intros; rw [late_done, lateD_done]
  | fail => intros; rw [late_fail, lateD_fail]
  | ask y k ih => intros; rw [coordAfterCommit, coordAfterCommitWith]; simp only [ih]
  | send f k ih => intros; rw [late_fly, lateD_fly]; simp only [ih, true_and]
end
variable {key : KeyInfo} {u : ℕ → Vals} {i : Party G} {S : Finset (Party G)}
theorem word_ne_blame {O Q : Type} {R : Q → Type} (o : O) (p : PartySteps G O Q R β) (i : Party G) : firstMessage o p ≠ .complaint i := by cases p <;> nofun
theorem settled_unshown {d j c p x} {s : State G} (h : Settled o d j c p x m s) (k e) : x ≠ .disclosed k e := by
  obtain ⟨-, a, -, -, -, -, h⟩ := h
  cases p with
  | done b => rw [h.1]; split <;> nofun
  | _ => rw [h.1]; nofun
def nextWord (t : Task G) (j : Party G) (o : OutputShares) : PostCommit G (Option ReadyBatch) → Response G
  | .done (some p) => if j ∈ t.signers then .quiet else .sent { sum := depositShare t j p o }
  | q => firstMessage o q
theorem messages_eq (s : FaithfulState G) (j : Party G) : s.messages j = nextWord s.t.afterCommit j (s.keep j) (s.steps j) := by
  unfold FaithfulState.messages nextWord; rcases s.steps j with (_ | _) | _ | _ | _ <;> rfl
theorem next_ne_blame (t : Task G) (j o q) (i : Party G) : nextWord t j o q ≠ .complaint i := by
  unfold nextWord; split
  · split_ifs <;> nofun
  · exact word_ne_blame _ _ _
variable (g D t o) in
def Went (i : Party G) (wv : Bool) (s₀ : FaithfulState G) (lead : PostCommit G (Option ReadyBatch)) (q : Party G → PostCommit G (Option ReadyBatch)) (d : Transcript G)
    (c : Party G → ℕ) (new : Bool) (fr : Frame G) (y : CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)) (m : CoordRuns G) (z : St (later G g))
    (s : FaithfulState G) : Prop :=
  (y.1.spoil = fun _ => ∅) ∧ (∃ u, Rides g t o s₀ lead q u ∧ s = u.placed wv i) ∧ (∀ j ∈ t.parties ∩ G.corrupt, y.2.1 j = nextWord s₀.t.afterCommit j (o j) ((q j).run g)) ∧
  ∀ j ∈ t.parties \ G.corrupt, Framed o j fr m z.2.1 ∧ Settled o d j (if new then (y.2.2 j).2 else c j) ((q j).run g) (y.2.1 j) m z.2.1 ∧
    (new = false → Did t o q j z.2.1)
theorem went {wv s₀ lead q d c new opens fr v x} (door : Door t g o d key u v x new opens c fr True q m z S) (hx : ∀ j, Alone (x j))
    (cl : ∀ j, Clear g (x j)) (re : Reacts g D t o i wv s₀ lead q v s) (does : new = false → Does g t o q x m z) :
    GivesF g D (gather t v opens x) m z s fun y m' z' s' => Bad g key u z' ∨
      (opens = true ∧ ¬ m'.missed ⊆ G.corrupt ∧ ∃ j ∈ t.parties, y.2.1 j = .quiet) ∨ Went g t o i wv s₀ lead q d c new fr y m' z' s' := by
  have dz : GivesF g D (gather t v opens x) m z s fun y _ z' _ => new = false → ∀ j ∈ t.parties \ G.corrupt,
      (∃ i, y.2.1 j = .complaint i) ∨ Did t o q j z'.2.1 := by
    cases new
    · exact (GivesF.gather (R := fun y z' => ∀ j ∈ t.parties \ G.corrupt, (∃ i, (y j).1 = .complaint i) ∨ Did t o q j z'.2.1) hx (does rfl)).mono
        fun _ _ _ _ ⟨_, _, h₂, h₃⟩ _ j hj => by have := h₂ j hj; rwa [h₃ j hj] at this
    · exact (GivesF.gathered hx).mono fun _ _ _ _ _ => nofun
  refine (((GivesF.of door).and (GivesF.unblamed hx cl)).and dz).mono fun y m' z' s' ⟨⟨⟨_, h⟩, ga, un⟩, dd⟩ => h.imp_right fun ⟨said, hd, raw⟩ => ?_
  by_cases q0 : opens = true ∧ ∃ j ∈ t.parties \ G.corrupt, said j = .quiet
  · obtain ⟨op, j, hj, e⟩ := q0
    exact .inl ⟨op, fun sub => (mem_sdiff.1 hj).2 (sub (hd.2.2 j (mem_sdiff.1 hj).1 op e)), j, (mem_sdiff.1 hj).1,
      (ga.said hd (mem_sdiff.1 hj).2).trans e⟩
  have on (j) (hj : j ∈ t.parties \ G.corrupt) := ((raw j hj).resolve_left fun h => q0 ⟨h.1, j, hj, h.2⟩).resolve_left fun ⟨⟨i, hi, e⟩, _⟩ =>
    un j hj i ((ga.said hd (mem_sdiff.1 hj).2).trans e) (mem_inter.1 hi).2
  have sp := ga.mute.2
  have sd := fun j => ga.said hd (j := j)
  obtain ⟨w, hw, -, hc⟩ := ga
  obtain ⟨u', ri, rfl, rfl⟩ := re _ _ _ (by
    intro j k e hj
    split_ifs at hj with e
    exact settled_unshown (on j e).2.2 _ _ ((sd j (mem_sdiff.1 e).2).symm.trans hj)) hw
  refine .inr ⟨sp, ⟨u', ri, rfl⟩, fun j hj => ?_, fun j hj => ⟨(on j hj).2.1, ?_, fun e => (dd e j hj).resolve_left fun ⟨i, e⟩ => ?_⟩⟩
  · rw [hc j (mem_inter.1 hj).2, messages_eq, (ri.seats j hj).1, (ri.seats j hj).2.1, ri.like.t]
  · rw [sd j (mem_sdiff.1 hj).2]; exact (on j hj).2.2
  · exact settled_word (on j hj).2.2 i ((sd j (mem_sdiff.1 hj).2).symm.trans e)
theorem Went.calm {wv s₀ lead q d c new fr y} (h : Went g t o i wv s₀ lead q d c new fr y m z s) (due) : (sortMessages t y.2.1 due S).disputes = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
  obtain ⟨j, hj, i, -, e, -⟩ := mem_pairs.1 he
  by_cases hc : j ∈ G.corrupt
  · exact next_ne_blame _ _ _ _ _ ((h.2.2.1 j (mem_inter.2 ⟨hj, hc⟩)).symm.trans e)
  · exact settled_word (h.2.2.2 j (mem_sdiff.2 ⟨hj, hc⟩)).2.1 i e
theorem calm_last {load : Bool} {t' : Task G} {w : Party G → Response G} (h : load = true → ∀ j ∈ t'.parties, ∃ b, w j = .sent b) :
    ¬ Finding.Nonempty { (if load then sortMessages t' w Sends S else {} : Finding G) with disputes := [] } := by
  cases load
  · simp [Finding.Nonempty]
  rintro (n | n | n | n)
  · exact n (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b, e⟩ := h rfl j (mem_list.1 hj); rw [e]; simp)
  · exact n rfl
  · exact n (List.filter_eq_nil_iff.2 fun j hj => by obtain ⟨b, e⟩ := h rfl j (mem_list.1 hj); rw [e]; nofun)
  · cases n
variable (g t o) in
def Ended (i : Party G) (wv : Bool) (s₀ : FaithfulState G) (φ : β → Option ReadyBatch) (fin : β → (Party G → PostCommit G (Option ReadyBatch)) → Prop) (t₀ : Task G)
    (c₀ : Option (Party G → ℕ)) (fr : Frame G) (m : CoordRuns G) (z : St (later G g)) (s : FaithfulState G) : Finding G ⊕ Option β × (Party G → ℕ) → Prop
  | .inl _ => False
  | .inr (b, c) => (∀ c' ∈ c₀, c = c') ∧ (∀ j ∈ t.parties \ G.corrupt, Framed o j fr m z.2.1) ∧ ∃ lead q u, Rides g t o s₀ lead q u ∧ s = u.placed wv i ∧
      match b with
      | none => lead.run g = .fail ∨ ∃ f k, lead.run g = .send f k ∧ f.echo = ∅
      | some b => lead = .done (φ b) ∧ fin b q ∧ ∃ d : Transcript G, d.task = t₀ ∧
          ∀ j ∈ t.parties \ G.corrupt, (∃ x, Settled o d j (c j) ((q j).run g) x m z.2.1) ∧ Did t o q j z.2.1
theorem late_ruleF (φ : β → Option ReadyBatch) (fin : β → (Party G → PostCommit G (Option ReadyBatch)) → Prop) (hS : t.parties ⊆ S) {wv s₀} (keep : Bool)
    (mk : isKeygen s₀.t → wv = false)
    (dep : keep = true → s₀.t.afterCommit = t ∧ ∀ b q, fin b q → ∀ j ∈ t.parties, ∃ p, (q j).run g = .done (some p)) (p : PostCommit G β) :
    ∀ {v x new opens c due d q fr m z s}, Door t g o d key u v x new opens c fr True q m z S → (∀ j, Alone (x j)) → (∀ j, Clear g (x j)) →
    Reacts g D t o i wv s₀ (φ <$> p) q v s → (new = false → Does g t o q x m z) → AlikeA g t i o fin keep p q due →
    ((new = false ∧ opens = false) ∨ ∃ f k, p.run g = .send f k) → (∀ y ∈ fr, y.2.1.past.length < d.past.length) → d.task = t →
    GivesF g D (coordAfterCommitWith keep t i S p v x new opens c due) m z s fun y m' z' s' => Bad g key u z' ∨ (opens = true ∧ ¬ m'.missed ⊆ G.corrupt) ∨
      Ended g t o i wv s₀ φ fin d.task (if new then none else some c) fr m' z' s' y := by
  induction p with
  | done b =>
    rintro v x new opens c due d q fr m z s door hx cl re does alike (⟨rfl, rfl⟩ | ⟨f, k, e⟩) - hd
    · rw [lateD_done]
      refine GivesF.bind ((went door hx cl re does).mono fun y m' z' s' h => GivesF.pure (h.imp_right (Or.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ?_)))
      rw [h.calm, if_neg (calm_last fun k j hj => ?_)]
      swap
      · obtain ⟨e, fn⟩ := dep k
        have hj' := Task.among_old t sdiff_subset hj; have hk := Task.among_keepers hj
        obtain ⟨p, ep⟩ := fn b q alike j hj'
        by_cases hc : j ∈ G.corrupt
        · exact ⟨_, by rw [h.2.2.1 j (mem_inter.2 ⟨hj', hc⟩), ep, e, nextWord, if_neg hk]⟩
        · obtain ⟨-, a, -, -, -, -, u⟩ := (h.2.2.2 j (mem_sdiff.2 ⟨hj', hc⟩)).2.1
          rw [ep] at u
          exact ⟨_, u.1.trans (if_pos ⟨rfl, hd ▸ hk⟩)⟩
      obtain ⟨-, ⟨u', ri, e⟩, -, h⟩ := h
      exact ⟨by simp, fun j hj => (h j hj).1, _, _, u', ri, e, rfl, alike, d, rfl, fun j hj => ⟨⟨_, (h j hj).2.1⟩, (h j hj).2.2 rfl⟩⟩
    · cases e
  | fail =>
    rintro v x new opens c due d q fr m z s door hx cl re does - (⟨rfl, rfl⟩ | ⟨f, k, e⟩) - -
    · rw [lateD_fail]
      refine GivesF.bind ((went door hx cl re does).mono fun y m' z' s' h => GivesF.pure (h.imp_right (Or.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ?_)))
      rw [h.calm, if_neg (calm_last (load := false) nofun)]
      obtain ⟨-, ⟨u', ri, e⟩, -, h⟩ := h
      exact ⟨by simp, fun j hj => (h j hj).1, _, _, u', ri, e, .inl rfl⟩
    · cases e
  | ask y k ih =>
    intro v x new opens c due d q fr m z s door hx cl re does alike first short hd
    rw [coordAfterCommitWith]
    refine GivesF.bind ((GivesF.alone (.oracles _) (Gives.oracles_eval (Q := fun a m' z' => a.1 = y.at g ∧ m' = m ∧ z' = z)
      (noDraw_serve' ..) ⟨by rw [eval_serve], rfl, rfl⟩)).mono ?_)
    rintro a _ _ _ ⟨⟨e, rfl, rfl⟩, rfl⟩
    rw [e]
    exact ih _ door hx cl (fun said w s' n h => let ⟨u', ri, e⟩ := re said w s' n h; ⟨u', ⟨ri.like, ri.lead, ri.seats⟩, e⟩) does alike first short hd
  | send f k ih =>
    intro v x new opens c due d q fr m z s door hx cl re does alike _ short hd
    rw [lateD_fly]
    refine GivesF.bind ((went door hx cl re does).mono fun y m₁ z₁ s₁ h => ?_)
    rcases h with bad | ⟨op, miss, j, hj, e⟩ | h
    · exact (GivesF.of (Gives.steady (bad_steady key u) bad fun _ _ _ h => h)).mono fun _ _ _ _ => .inl
    · dsimp only
      rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 hj, by rw [e]⟩)))))]
      exact GivesF.pure (.inr (.inl ⟨op, miss⟩))
    obtain ⟨sub, s', k', h', rest⟩ := alike
    have said (j) (hj : j ∈ t.parties) : y.2.1 j = .sent ((s' j).body (o j)) := by
      by_cases hc : j ∈ G.corrupt
      · rw [h.2.2.1 j (mem_inter.2 ⟨hj, hc⟩), (h' j hj).1]; rfl
      · obtain ⟨-, a, -, -, -, -, e⟩ := (h.2.2.2 j (mem_sdiff.2 ⟨hj, hc⟩)).2.1
        rw [(h' j hj).1] at e; exact e.1
    have hb (j) (hj : j ∈ t.parties) : bodies y.2.1 j = (s' j).body (o j) := by rw [bodies, said j hj]; rfl
    obtain ⟨due', fits, next⟩ := rest _ hb
    obtain ⟨c', e⟩ := Option.isSome_iff_exists.1 fits
    dsimp only
    rw [if_neg, if_neg, e, Option.elim]
    rotate_left
    · refine fun n => n (List.filter_eq_nil_iff.2 fun j hj hn => ?_)
      obtain ⟨d', hd', hn⟩ := of_decide_eq_true hn
      exact hn (due' j (mem_list.1 hj) d' hd')
    · rintro (n | n | n | n)
      · exact n (List.filter_eq_nil_iff.2 fun j hj => by rw [said j (mem_list.1 hj)]; simp)
      · exact n (h.calm _)
      · exact n (List.filter_eq_nil_iff.2 fun j hj => by rw [said j (mem_list.1 hj)]; nofun)
      · cases n
    obtain ⟨sp, ⟨u', ri, rfl⟩, -, h⟩ := h
    refine GivesF.ite (fun e0 => GivesF.pure (.inr (.inr ⟨by cases new <;> simp, fun j hj => (h j hj).1, _, _, u', ri, rfl,
      .inr ⟨f, _, rfl, e0⟩⟩))) fun h2 => ?_
    have flown (j) (hj : j ∈ t.parties \ G.corrupt) : Settled o d j ((if new then fun j => (y.2.2 j).2 else c) j) (.send (s' j) (k' j)) (y.2.1 j) m₁ z₁.2.1 := by
      have := (h j hj).2.1
      rw [(h' j (mem_sdiff.1 hj).1).1] at this
      cases new <;> exact this
    have sh (j) (hj : j ∈ t.parties \ G.corrupt) := (h' j (mem_sdiff.1 hj).1).2
    have hb' (j) (hj : j ∈ t.parties \ G.corrupt) := hb j (mem_sdiff.1 hj).1
    refine (ih _ _ (door_next y.1 sub trivial sh hb' short (fun j hj => ⟨(h j hj).1, _, flown j hj⟩) hS) (fun _ => .move _)
      (fun _ => clear_next (by simp [formReply, sp])) (reacts_next ri rfl
        (fun j hj => ⟨(h' j (mem_inter.1 hj).1).1, (h' j (mem_inter.1 hj).1).2.2.1⟩) mk (fun _ => h2) _)
      (fun _ => does_next y.1 sub sh hb' fun j hj => ⟨_, flown j hj⟩) (next y.1 c' e h2) (.inl ⟨rfl, rfl⟩)
      (fun y hy => (short y hy).trans (Nat.lt_succ_self _)) hd).mono fun y' m' z' s' h => h.imp_right (Or.imp (nomatch ·.1) fun h => ?_)
    rcases y' with y' | ⟨b, c''⟩
    · exact h
    · exact ⟨by cases new; exacts [h.1, nofun], h.2⟩
end MoulinHelped.Live
