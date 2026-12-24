import ExactSeeds.Robust.Proof.RunsValues
import ExactSeeds.Robust.Proof.RunsBatch
import ExactSeeds.Proof.RunsFirst
/-! # The approval, the two first batches and the first run -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)
open Protocol (Marks)
open Turns
open ExactSeeds.Completes (Outcome expected)
open ExactSeeds.Proof.Runs (Laid Wired here nodup_names)
open ExactSeeds.Proof (keptOf_join freshOf_join)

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
/-- An attempt of another batch, on its own parts, stays wired. -/
theorem wired_old {y : Name} (c : y.1 ≠ b) (e : h.parts y = (y, y)) (x : Wired E.Γ.σ E.a.2 h y) :
    Wired E.Γ.σ E.a.2 (laid E q b named h k f g ω ζ) y ∧ (laid E q b named h k f g ω ζ).nonce y = h.nonce y := by
  have e1 : (laid E q b named h k f g ω ζ).nonce y = h.nonce y := by simp only [Held.nonce, laid, grown, here, if_neg c, e]
  have e2 (P) : (laid E q b named h k f g ω ζ).slots y P = h.slots y P := by
    cases P <;> simp only [Held.slots, laid, grown, here, if_neg c, e]
  exact ⟨⟨by rw [e1, e2]; exact x.low, by rw [e1, e2]; exact x.kept, by rw [e1, e2]; exact x.fresh⟩, e1⟩
end Wires

/-! ## The two first batches -/

variable {x : Session E.Γ E.ρ} {k g : ℕ}
/-- The state after the honest members of `P` have approved the message. -/
def approvedBy (P : Finset (Fin E.Γ.N)) (msg : Bytes) (st : E.St) : E.St :=
  E.putAll st (P \ E.C) fun _ p => { p with approves := msg :: p.approves }
theorem ends_approve (P : Finset (Fin E.Γ.N)) (msg : Bytes) (st : E.St) :
    E.Ends (toAll E.Γ E.ρ E.C P (.approve · msg)) st fun _ s => s = approvedBy P msg st :=
  ends_put P _ _ fun _ _ _ c _ => by rw [← c]; rfl
/-- The batch of attempts. -/
abbrev first (x : Session E.Γ E.ρ) (k : ℕ) : BatchReq E.Γ.N := ⟨x.prep, none, k, k, 0, (List.range k).map fun i => ((0, i), (0, i))⟩
/-- The batch of gates. -/
abbrev gated (x : Session E.Γ E.ρ) (g : ℕ) : BatchReq E.Γ.N := ⟨x.prep', none, 0, 0, g, []⟩
/-- The state after the approval. -/
abbrev agreed (x : Session E.Γ E.ρ) : E.St := approvedBy x.O x.msg (State.start (Held.empty E.ρ))
/-- The state after the approval and the two batches, with the wires `w`. -/
abbrev opened (x : Session E.Γ E.ρ) (k g : ℕ) (w : Held E.ρ) (p p' : Bool) : E.St :=
  batched (batched (agreed x) (first x k) w p) (gated x g) w p'
/-- The memory of a party that has become ready on batch `b` if it is an honest preparer. -/
def readyOn (j : Fin E.Γ.N) (b : ℕ) (q : BatchReq E.Γ.N) (p : Local E.Γ) : Local E.Γ :=
  if j ∈ q.prep \ E.C then (joinedTo b q p).verdict b q true else p
theorem batched_party {st : E.St} {q w p} (j) : (batched st q w p).party j = readyOn j st.batches.length q (st.party j) := rfl
/-- The memory of a party after the approval. -/
def blank (x : Session E.Γ E.ρ) (j : Fin E.Γ.N) : Local E.Γ :=
  ⟨if j ∈ x.O \ E.C then [x.msg] else [], fun _ _ => .gone, fun _ => false, fun _ => none, [], [], []⟩
theorem agreed_party (j) : (agreed x).party j = blank x j := by
  unfold blank
  split_ifs with c
  exacts [putAll_in c, putAll_out c]
theorem approves_blank {j} (hj : j ∈ x.O \ E.C) : x.msg ∈ (blank x j).approves := by
  rw [blank, if_pos hj]; exact List.mem_cons_self
theorem opened_party {w p p'} (j) :
    (opened x k g w p p').party j = readyOn j 1 (gated x g) (readyOn j 0 (first x k) (blank x j)) := by
  rw [← agreed_party]; rfl

theorem partsOf_first (i : Item) (c : i ≠ .gate) : partsOf (first x k) i = (List.range k).map (0, ·) := by
  cases i <;> simp_all [partsOf]
theorem nodup_gates (g : ℕ) : ((List.range g).map fun i => ((1, i) : Name)).Nodup :=
  List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2
theorem mayBatch_first {cap} (F : Fits E.C cap E.s x k g) (hc : k ≤ E.cap) : MayBatch (agreed x) (first x k) 0 := by
  have card := F.sets.1.trans (card_le_card F.sets.2.1)
  refine ⟨fun j hj => ⟨(mem_sdiff.1 hj).1, card, ?_, fun i => ?_⟩, card, by simpa [approvedBy, Scene.putAll, State.start] using hc,
    fun _ _ => ⟨le_rfl, by simp⟩⟩
  · show ((agreed x).party j).joined _ = none
    rw [agreed_party]; rfl
  · cases i
    · rw [partsOf_first .kept nofun]; simp [nodup_names, approvedBy, Scene.putAll, State.start, newOf]
    · rw [partsOf_first .fresh nofun]; simp [nodup_names, approvedBy, Scene.putAll, State.start, newOf]
    · simp [partsOf]
theorem mayBatch_gated {cap} (F : Fits E.C cap E.s x k g) (hc : k ≤ E.cap) (w p) :
    MayBatch (batched (agreed x) (first x k) w p) (gated x g) x.named := by
  have card := F.sets.1.trans (card_le_card F.sets.2.2)
  refine ⟨fun j hj => ⟨(mem_sdiff.1 hj).1, card, ?_, fun i => by cases i <;> simp [partsOf]⟩, card,
    by simpa [batched, approvedBy, Scene.putAll, State.start] using hc, F.named⟩
  show (readyOn j 0 (first x k) ((agreed x).party j)).joined 1 = none
  rw [agreed_party, readyOn]
  split_ifs <;> simp [Local.verdict, joinedTo, blank]

theorem small_of_valid {Γ : Profile} (h : Γ.Valid) : Γ.f ≤ 127 := by
  have := h.holders; have := h.small; omega
theorem online_of_fits {cap} (F : Fits E.C cap E.s x k g) {r : Request E.Γ} (e : r.O = x.O) : Online r := by
  refine ⟨?_, e ▸ F.sets.1⟩
  rw [e, sdiff_nonempty]
  intro c
  have := card_le_card c
  have := F.corrupt; have := F.sets.1; omega
theorem gates_pos {cap} (F : Fits E.C cap E.s x k g) : 0 < g :=
  let ⟨_, h, _⟩ := mem_image.1 (F.slots ▸ mem_image_of_mem x.slot (mem_range.2 F.count.1)); Nat.zero_lt_of_lt (mem_range.1 h)
theorem gated_request {cap} (F : Fits E.C cap E.s x k g) : Gated (x.request k g) := fun a ha c => by
  obtain ⟨i, hi, e⟩ := mem_image.1 (F.slots ▸ mem_image_of_mem x.slot (mem_range.2 (show a < k by simpa [Session.request] using ha)))
  exact List.find?_eq_none.1 c i (by simpa [Session.request] using hi) (decide_eq_true e)
/-- A run on all attempts and gates of the two batches may start. -/
theorem ready_request {cap} (F : Fits E.C cap E.s x k g) (w p p') : Ready (x.request k g) 0 (opened x k g w p p') := by
  have sub {j} (hj : j ∈ x.O \ E.C) : j ∈ x.prep \ E.C ∧ j ∈ x.prep' \ E.C :=
    ⟨mem_sdiff.2 ⟨F.sets.2.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩, mem_sdiff.2 ⟨F.sets.2.2 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩⟩
  refine ⟨online_of_fits F rfl, fun j hj => ?_, fun j hj => ?_, fun y hy => ⟨y, ?_⟩, fun a d => rfl⟩
  · unfold MayStart
    rw [opened_party, readyOn, readyOn, if_pos (sub hj).1, if_pos (sub hj).2]
    refine ⟨(mem_sdiff.1 hj).1, F.sets.1, by simpa [Session.request] using F.count.1.ne', nodup_names k, nodup_gates g,
      ⟨by simpa [Session.request] using (gates_pos F).ne', by simpa [Session.request] using F.slots.ge⟩, ?_, ?_, fun y hy => ?_,
      F.admits, ?_⟩
    · simp +contextual [Local.verdict, joinedTo, Session.request]
    · simp +contextual [Local.verdict, joinedTo, Session.request, newOf, partsOf]
    · simp only [Session.request, List.mem_append, List.mem_map] at hy
      obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := hy
      exacts [⟨x.prep, rfl, F.sets.2.1⟩, ⟨x.prep', rfl, F.sets.2.2⟩]
    · exact approves_blank hj
  · rw [opened_party, readyOn, readyOn, if_pos (sub hj).1, if_pos (sub hj).2]; rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have : ((List.range k).map fun i => ((0, i) : Name)).idxOf (0, i) = i := by
      have := (nodup_names k).idxOf_getElem i (by simpa using hi)
      rwa [List.getElem_map, List.getElem_range] at this
    show (if (0, i) ∈ partsOf (first x k) .kept then some (0, (partsOf (first x k) .kept).idxOf (0, i)) else none) = _
    rw [partsOf_first .kept nofun, if_pos (List.mem_map.2 ⟨i, hi, rfl⟩), this]

/-- The values that the two batches give their attempts and gates. -/
structure Stocked (x : Session E.Γ E.ρ) (k : ℕ) (kp : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (m : ℕ → Gate) (h : Held E.ρ) : Prop where
  wired : ∀ i < k, Wired E.Γ.σ E.a.2 h (0, i) ∧ h.nonce (0, i) = join (kp i) (f i)
  kept : ∀ i, KeptLaid h (0, i) ∧ h.kept (0, i) = kp i
  gate : ∀ i, h.gate (1, i) = fun p => (m i p).val + x.named i p
theorem stocked_laid {kp f m ω ζ kp' f' m' ω' ζ'} : Stocked x k kp f m' (laid E (gated x g) 1 x.named
    (laid E (first x k) 0 0 (Held.empty E.ρ) kp f m ω ζ) kp' f' m' ω' ζ') := by
  refine ⟨fun i hi => ?_, fun i => ⟨keptLaid_old (by simp) keptLaid_new, rfl⟩, fun i => rfl⟩
  obtain ⟨w, e⟩ := wired_laid (q := first x k) (named := 0) (h := Held.empty E.ρ) (k := kp) (f := f) (g := m) (ω := ω) (ζ := ζ)
    (y := (0, i)) (j := i) (i := i) (by simpa using hi) (by simp [hi]) keptLaid_new
  obtain ⟨w', e'⟩ := wired_old (q := gated x g) (b := 1) (named := x.named) (k := kp') (f := f') (g := m') (ω := ω') (ζ := ζ')
    (by simp) (by simp [laid, grown, here, hi]) w
  exact ⟨w', e'.trans e⟩
theorem output_first (M : Marks) {cap} (F : Fits E.C cap E.s x k g) {kp f m h} (S : Stocked x k kp f m h) :
    inTurn (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu x.msg) (fun i => join (kp i) (f i))
      (fun i p => (m i p).val + x.named i p) x.slot x.gateSlot (List.range k) (List.range g) = pure (output (x.request k g) h) := by
  have := output_eq (r := x.request k g) (h := h) (y := fun i => join (kp i) (f i)) (m := fun i p => (m i p).val + x.named i p) M
    F.short.2 (small_of_valid F.valid) (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact (S.wired i (List.mem_range.1 hi)).1)
    (fun i hi => by
      replace hi : i < k := by simpa [Session.request] using hi
      rw [← (S.wired i hi).2]; simp [Request.name, Session.request, hi])
    (fun i hi => by
      replace hi : i < g := by simpa [Session.request] using hi
      rw [← S.gate i]; simp [Session.request, hi])
    fun i => gate_range (F.named i) (m i)
  simpa only [Session.request, List.length_map, List.length_range] using this

theorem several_zero {α Q : Type} {R : Q → Type} (p : PMF α) (d : α) : (several 0 p d : Prog Q R (ℕ → α)) = pure fun _ => d := by
  simp only [several, each_zero, map_pure, Nat.not_lt_zero, dif_neg, not_false_eq_true]
/-- The approval and the two batches, before any program `K` whose result depends on the new parts and gates alone. -/
theorem same_first {α β : Type} (F : Fits E.C E.cap E.s x k g) (K : Driver E.Γ E.ρ α) (G : α × E.St → β)
    (ν : (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → (ℕ → Gate) → Prog Empty (fun _ => Unit) β)
    (hν : ∀ kp f m h p p', Stocked x k kp f m h → (G <$> K.serve E.host (opened x k g h p p')).Same (ν kp f m)) :
    (G <$> (toAll E.Γ E.ρ E.C x.O (.approve · x.msg) >>= fun _ => batch E.Γ E.ρ E.C 0 (first x k) x.z 0 >>= fun _ =>
      batch E.Γ E.ρ E.C 1 (gated x g) x.z' x.named >>= fun _ => K).serve E.host (State.start (Held.empty E.ρ))).Same (do
        ν (← several k (nonce 3) 0) (← several k (nonce 2) 0) (← several g (unif Gate) 0)) := by
  obtain ⟨_, _, e, rfl⟩ := ends_approve (E := E) x.O x.msg (State.start (Held.empty E.ρ))
  rw [serve_seq, e, pure_bind]
  refine (law_batch (z := x.z) (mayBatch_first F F.count.2) _ G (fun kp f _ => several g (unif Gate) 0 >>= ν kp f)
    fun kp f m ω ζ p => ?_).trans (.of_eq (by simp only [several_zero, pure_bind]))
  exact (law_batch (z := x.z') (mayBatch_gated F F.count.2 _ p) K G (fun _ _ m => ν kp f m)
    fun kp' f' m' ω' ζ' p' => hν kp f m' _ p p' stocked_laid).trans (.of_eq (by simp only [several_zero, pure_bind]))
/-- The outcome after runs on one message, from the start. -/
theorem outcome_eq {msg : Bytes} {o : Option Sig} {s : E.St} (given : ∀ y, y ∈ s.given ↔ ∃ σ ∈ o, y = (msg, σ))
    (only : ∀ m ∈ s.signed, m = msg) (signed : msg ∈ s.signed) :
    ((o, {y | y ∈ s.given}, {m | m ∈ s.signed}) : Outcome) = (o, {y | ∃ σ ∈ o, y = (msg, σ)}, {msg}) := by
  congr 2
  exacts [Set.ext given, Set.ext fun m => ⟨only m, fun e => e ▸ signed⟩]
end Runs

open Runs Common Robust.Completes ExactSeeds.Proof.Loop in
theorem signs_of (M : Protocol.Marks) : Signs := fun H Γ ρ C cap a s x k g F => by
  let E : Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  have := same_first (E := E) F (Prod.fst <$> run H Γ ρ C E.pk (x.request k g) 0)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : ExactSeeds.Completes.Outcome))
    (fun kp f m => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> inTurn (LowerBounds.Exact.fixedHash H) Γ.σ Γ.setting.B a.2 s
      (E.mu x.msg) (fun i => join (kp i) (f i)) (fun i p => (m i p).val + x.named i p) x.slot x.gateSlot (List.range k) (List.range g))
    fun kp f m h p p' S => by
      obtain ⟨o, st, e, R⟩ := ends_run (ready_request (E := E) F h p p')
      rw [serve_map, e]
      erw [output_first (E := E) M F S]
      simp only [map_pure]
      erw [← R.out]
      refine .of_eq (congrArg pure (outcome_eq (fun y => (R.given y).trans (or_iff_right List.not_mem_nil))
        (fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil) ?_))
      exact R.settles.new (0, 0) rfl (R.settled _ (List.mem_map.2 ⟨0, List.mem_range.2 F.count.1, rfl⟩))
  unfold outcome play ExactSeeds.Completes.expected sign opening
  rw [← law_map]
  simp only [map_bind] at this ⊢
  exact this.env_law _
end ExactSeeds.Robust.Proof
