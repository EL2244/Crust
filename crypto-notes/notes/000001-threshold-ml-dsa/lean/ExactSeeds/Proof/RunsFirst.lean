import ExactSeeds.Proof.RunsValues
import ExactSeeds.Proof.RunsBatch
/-! # The approval, the first batch and the first run -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes Loop
open LowerBounds.Exact (law fixedHash)

variable {E : Scene}

/-! ## The wires of a batch -/

section Wires
variable {q : BatchReq E.Γ.N} {b i : ℕ} {named : ℕ → Vec 6 ℤ} {h : Held E.ρ} {k f g ω ζ}
/-- The slots of a kept part are those of its values. -/
def KeptLaid (h : Held E.ρ) (y : Name) : Prop := Laid E.Γ.σ.kept 32 (spotsY (h.kept y)) (h.slot y .kept)
theorem keptLaid_new : KeptLaid (laid E q b named h k f g ω ζ) (b, i) :=
  ⟨_, _, fun j => by simp only [laid, grown, here, if_true]; rfl⟩
theorem keptLaid_old {y : Name} (c : y.1 ≠ b) (x : KeptLaid h y) : KeptLaid (laid E q b named h k f g ω ζ) y := by
  simpa only [KeptLaid, laid, grown, here, if_neg c] using x
/-- An attempt of the batch on a new fresh part is wired. -/
theorem wired_laid {y : Name} {j : ℕ} (hi : i < q.attempts.length) (e : q.attempts.getD i default = (y, (b, j)))
    (x : KeptLaid (laid E q b named h k f g ω ζ) y) :
    Wired E.Γ.σ E.a.2 (laid E q b named h k f g ω ζ) (b, i) ∧
      (laid E q b named h k f g ω ζ).nonce (b, i) = join ((laid E q b named h k f g ω ζ).kept y) (f j) := by
  have e1 : (laid E q b named h k f g ω ζ).parts (b, i) = (y, (b, j)) := by simp only [laid, grown, here, if_true, e]
  have e2 : (laid E q b named h k f g ω ζ).nonce (b, i) = join ((laid E q b named h k f g ω ζ).kept y) (f j) := by
    rw [Held.nonce, e1]; simp only [laid, grown, here, if_true]
  refine ⟨⟨?_, ?_, ?_⟩, e2⟩
  · have : (madeOf E q b named h k f g).nonces i = (laid E q b named h k f g ω ζ).nonce (b, i) := if_pos hi
    rw [← this]
    exact ⟨_, _, fun j => by simp only [Held.slots, laid, here, if_true]; rfl⟩
  · rw [e2, keptOf_join]; simp only [Held.slots, e1]; exact x
  · rw [e2, freshOf_join]; simp only [Held.slots, e1]
    exact ⟨_, _, fun j => by simp only [laid, grown, here, if_true]; rfl⟩
end Wires

/-! ## The first batch -/

variable {x : Session E.Γ E.ρ} {k g : ℕ}
/-- The state after the approval. -/
def approvedBy (P : Finset (Fin E.Γ.N)) (msg : Bytes) (st : E.St) : E.St :=
  E.putAll st (P \ E.C) fun _ p => { p with approves := msg :: p.approves }
theorem ends_approve (P : Finset (Fin E.Γ.N)) (msg : Bytes) (st : E.St) :
    E.Ends (toAll E.Γ E.ρ E.C P (.approve · msg)) st fun _ s => s = approvedBy P msg st :=
  ends_put P _ _ fun _ _ _ c _ => by rw [← c]; rfl
/-- Nothing has happened but approvals. -/
structure Blank (st : E.St) : Prop where
  same : st = { State.start (Held.empty E.ρ) with party := st.party }
  party : ∀ j, st.party j = ⟨(st.party j).approves, [], fun _ _ => .gone, fun _ => false, fun _ => none, []⟩
theorem Blank.start : Blank (E := E) (State.start (Held.empty E.ρ)) := ⟨rfl, fun _ => rfl⟩
theorem Blank.approve {st : E.St} (h : Blank st) (P msg) : Blank (approvedBy P msg st) :=
  ⟨by rw [h.same]; rfl, fun j => by
    by_cases c : j ∈ P \ E.C
    · rw [approvedBy, putAll_in c, h.party j]
    · rw [approvedBy, putAll_out c]; exact h.party j⟩
theorem approves_approvedBy {P msg j} {st : E.St} (h : j ∈ P \ E.C) : msg ∈ ((approvedBy P msg st).party j).approves := by
  rw [approvedBy, putAll_in h]; exact List.mem_cons_self

theorem partsOf_first (i : Item) (c : i ≠ .gate) : partsOf (x.first k g) i = (List.range k).map (0, ·) := by
  cases i <;> simp_all [partsOf, Session.first]
theorem nodup_names (k : ℕ) : ((List.range k).map fun i => ((0, i) : Name)).Nodup :=
  List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2
theorem online_fits (sets : x.O ⊆ x.prep ∧ #x.O = E.Γ.T) :
    if E.Γ.fixed then ∃ O ∈ x.online, O ⊆ x.prep ∧ #O = E.Γ.T else x.online = none := by
  unfold Session.online
  split_ifs
  exacts [⟨x.O, rfl, sets⟩, rfl]
theorem mayBatch_first {st : E.St} (h : Blank st) (card : #x.prep = E.Γ.M) (sets : x.O ⊆ x.prep ∧ #x.O = E.Γ.T)
    (named : ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ E.Γ.f * 1023) (hc : k ≤ E.cap) : MayBatch st (x.first k g) x.named := by
  refine ⟨fun j hj => ⟨(mem_sdiff.1 hj).1, card, ?_, online_fits sets, fun i => ?_⟩, card, ?_, named⟩
  · show (st.party j).joined _ = none
    rw [h.party j]
  · rw [h.same]
    cases i
    · rw [partsOf_first .kept nofun]; simp [nodup_names, State.start, newOf, Session.first]
    · rw [partsOf_first .fresh nofun]; simp [nodup_names, State.start, newOf, Session.first]
    · simp [partsOf]
  · rw [h.same]; simpa [State.start, Session.first] using hc

theorem batched_in {st : E.St} {q w p j} (hj : j ∈ q.prep \ E.C) : (batched st q w p).party j =
    (joinedTo st.batches.length q (st.party j)).verdict st.batches.length q true := if_pos hj
/-- The memory of an honest preparer after the first batch. -/
def prepared (x : Session E.Γ E.ρ) (k g : ℕ) (l : List Bytes) : Local E.Γ.N :=
  (joinedTo 0 (x.first k g) ⟨l, [], fun _ _ => .gone, fun _ => false, fun _ => none, []⟩).verdict 0 (x.first k g) true
theorem batched_party {st : E.St} (h : Blank st) {w p j} (hj : j ∈ x.prep \ E.C) :
    (batched st (x.first k g) w p).party j = prepared x k g (st.party j).approves := by
  have e : st.batches.length = 0 := by rw [h.same]; rfl
  rw [batched_in hj, e, h.party j]; rfl
/-- A run on all attempts and gates of the first batch may start, under each online set that fits. -/
theorem ready_first {st : E.St} (h : Blank st) {w p} {r : RunReq E.Γ.N} (hon : Online r) (hk : 0 < k) (hg : 0 < g)
    (e : r.attempts = (List.range k).map (0, ·) ∧ r.gates = (List.range g).map (0, ·) ∧ r.again = false)
    (sets : r.O ⊆ x.prep ∧ r.S ⊆ r.O ∧ #r.S = E.Γ.approvers ∧ x.online = if E.Γ.fixed then some r.O else none)
    (ok : ∀ j ∈ r.S \ E.C, r.msg ∈ (st.party j).approves) : Ready r 0 (batched st (x.first k g) w p) := by
  have e0 : st.batches = [] := by rw [h.same]; rfl
  have sub {j} (hj : j ∈ r.O \ E.C) : j ∈ x.prep \ E.C := mem_sdiff.2 ⟨sets.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine ⟨hon, fun j hj => ?_, fun j hj => by rw [batched_party h (sub hj)]; rfl, fun y hy => ⟨y, ?_⟩, fun a d => ?_⟩
  · unfold MayStart
    rw [batched_party h (sub hj), e.1, e.2.1, e.2.2]
    refine ⟨(mem_sdiff.1 hj).1, hon.card, sets.2.1, sets.2.2.1, by simpa using hk.ne', nodup_names k, by simpa using hg.ne',
      nodup_names g, ?_, ?_, ⟨x.prep, sets.1, fun y hy => ⟨⟨x.first k g, true, false, p⟩, ?_, rfl, sets.2.2.2⟩⟩,
      fun c => ok j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩), nofun⟩
    · simp +contextual [prepared, Local.verdict, Session.first]
    · simp +contextual [prepared, Local.verdict, Session.first, newOf, partsOf]
    · have : y.1 = 0 := by
        simp only [List.mem_append, List.mem_map] at hy
        obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := hy <;> rfl
      simp [batched, this, e0]
  · rw [e.1] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have : ((List.range k).map fun i => ((0, i) : Name)).idxOf (0, i) = i := by
      have := (nodup_names k).idxOf_getElem i (by simpa using hi)
      rwa [List.getElem_map, List.getElem_range] at this
    simp only [batched, partsOf_first .kept nofun, if_pos hy, e0, this, List.length_nil]
  · rw [show (batched st (x.first k g) w p).errors = st.errors from rfl, h.same]; rfl

/-- The values that the first batch gives its attempts and gates. -/
theorem values_first {kp f m ω ζ} {i : ℕ} (hi : i < k) :
    Wired E.Γ.σ E.a.2 (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f m ω ζ) (0, i) ∧
      (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f m ω ζ).nonce (0, i) = join (kp i) (f i) :=
  wired_laid (y := (0, i)) (j := i) (by simpa [Session.first] using hi) (by simp [Session.first, hi]) keptLaid_new
theorem output_first (M : Marks) (key : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127)
    (named : ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ E.Γ.f * 1023) {r : RunReq E.Γ.N}
    (e : r.attempts = (List.range k).map (0, ·) ∧ r.gates = (List.range g).map (0, ·)) (kp f m ω ζ) :
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) ((List.range k).map fun i => join (kp i) (f i))
      ((List.range g).map fun i p => (m i p).val + x.named i p) =
    pure (output r (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f m ω ζ)) := by
  rw [← output_eq M key small, e.1, e.2, List.map_map, List.map_map]
  · congr 1
    exact List.map_congr_left fun i hi => (values_first (List.mem_range.1 hi)).2.symm
  · rw [e.1]; intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact (values_first (List.mem_range.1 hi)).1
  · rw [e.2]; intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact gate_range (named i) (m i)

theorem small_of_valid {Γ : Profile} (h : Γ.Valid) : Γ.f ≤ 127 := by
  have := h.online; have := h.small; omega
theorem online_of_fits (F : Fits E.C E.s x) {r : RunReq E.Γ.N} (e : r.O = x.O) : Online r := by
  refine ⟨?_, e ▸ F.sets.2.2.1, fun k => (F.valid.opens _ k).1⟩
  rw [e, sdiff_nonempty]
  intro c
  have := card_le_card c
  have := F.corrupt; have := F.sets.2.2.1; have := F.valid.online; omega
/-- The approval and the first batch, before any program `K` whose result depends on the new parts and gates alone. -/
theorem same_first {α β : Type} (F : Fits E.C E.s x) (hc : k ≤ E.cap) (K : Driver E.Γ E.ρ α) (G : α × E.St → β)
    (ν : (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → (ℕ → Gate) → Prog Empty (fun _ => Unit) β)
    (hν : ∀ kp f m ω ζ p, (G <$> K.serve E.host (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first k g)
      (laid E (x.first k g) 0 x.named (Held.empty E.ρ) kp f m ω ζ) p)).Same (ν kp f m)) :
    (G <$> (toAll E.Γ E.ρ E.C x.S (.approve · x.msg) >>= fun _ => batch E.Γ E.ρ E.C 0 (x.first k g) x.z x.named >>= fun _ => K).serve
      E.host (State.start (Held.empty E.ρ))).Same (do
        ν (← several k (nonce 3) 0) (← several k (nonce 2) 0) (← several g (unif Gate) 0)) := by
  obtain ⟨_, _, e, rfl⟩ := ends_approve (E := E) x.S x.msg (State.start (Held.empty E.ρ))
  rw [serve_seq, e, pure_bind]
  exact law_batch (z := x.z) (mayBatch_first (Blank.start.approve _ _) F.sets.1 ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc) K G ν hν
/-- The outcome after runs on one message, from the start. -/
theorem outcome_eq {msg : Bytes} {o : Option Sig} {s : E.St} (given : ∀ y, y ∈ s.given ↔ ∃ σ ∈ o, y = (msg, σ))
    (only : ∀ m ∈ s.signed, m = msg) (signed : msg ∈ s.signed) :
    ((o, {y | y ∈ s.given}, {m | m ∈ s.signed}) : Outcome) = (o, {y | ∃ σ ∈ o, y = (msg, σ)}, {msg}) := by
  congr 2
  exacts [Set.ext given, Set.ext fun m => ⟨only m, fun e => e ▸ signed⟩]
theorem ready_request (F : Fits E.C E.s x) (hk : 0 < k) (hg : 0 < g) (w p) :
    Ready (x.request k g) 0 (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first k g) w p) :=
  ready_first (Blank.start.approve _ _) (online_of_fits F rfl) hk hg ⟨rfl, rfl, rfl⟩
    ⟨F.sets.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, rfl⟩ fun _ => approves_approvedBy
end Runs

open Runs Common Completes in
theorem signs_of (M : Protocol.Marks) : Signs := fun H Γ ρ C cap a s x k g F hk hg hc => by
  let E : Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  have := same_first (E := E) (g := g) F hc (Prod.fst <$> run H Γ ρ C E.pk (x.request k g) 0)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome))
    (fun kp f m => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> inTurn (LowerBounds.Exact.fixedHash H) Γ.σ Γ.setting.B a.2 s
      (E.mu x.msg) ((List.range k).map fun i => join (kp i) (f i)) ((List.range g).map fun i p => (m i p).val + x.named i p))
    fun kp f m ω ζ p => by
      obtain ⟨o, st, e, R⟩ := ends_run (ready_request (E := E) F hk hg (laid E (x.first k g) 0 x.named (Held.empty ρ) kp f m ω ζ) p)
      rw [serve_map, e]
      erw [output_first (E := E) (r := x.request k g) M F.short.2 (small_of_valid F.valid) F.named ⟨rfl, rfl⟩ kp f m ω ζ]
      simp only [map_pure]
      erw [← R.out]
      refine .of_eq (congrArg pure (outcome_eq (fun y => (R.given y).trans (or_iff_right List.not_mem_nil))
        (fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil) ?_))
      exact R.settles.new (0, 0) rfl (R.settled _ (List.mem_map.2 ⟨0, List.mem_range.2 hk, rfl⟩))
  unfold outcome expected sign opening
  simp only [map_bind] at this ⊢
  exact this.env_law _
end ExactSeeds.Proof
