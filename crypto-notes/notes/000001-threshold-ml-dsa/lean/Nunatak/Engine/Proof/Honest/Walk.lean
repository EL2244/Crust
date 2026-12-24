import Nunatak.Engine.Proof.Honest.Step
/-! # Each step of the engine is a chain of small moves -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

section Notes
variable (c : Corruption) (Θ : SeedTable F M) (p : Party) (rq : Request) (sd : Sid) (st : EagerState F M)
theorem noteAt_cases : st.noteAt c Θ p (some rq) sd = st ∧ (hiddenKey c p → (p, sd) ∈ st.readSeeds) ∨
    st.noteAt c Θ p (some rq) sd = { st with
      readSeeds := st.readSeeds ++ [(p, sd)]
      hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) (Θ (p, sd)) } := by
  unfold EagerState.noteAt EagerState.note
  by_cases h : hiddenKey c p
  · by_cases h' : (p, sd) ∈ st.readSeeds
    · exact .inl ⟨by simp only [h, h', if_true], fun _ => h'⟩
    · exact .inr (by simp only [h, h', if_true, if_false])
  · exact .inl ⟨if_neg h, fun h' => absurd h' h⟩
theorem noteAt_keys : st.hiddenKeys <+: (st.noteAt c Θ p (some rq) sd).hiddenKeys := by
  rcases noteAt_cases c Θ p rq sd st with h | h
  · rw [h.1]
  · rw [h]; exact List.prefix_append _ _
theorem noteAt_proto : (st.noteAt c Θ p (some rq) sd).proto = st.proto := by
  rcases noteAt_cases c Θ p rq sd st with h | h
  · rw [h.1]
  · rw [h]
theorem noteAt_mem (h : hiddenKey c p) : (p, sd) ∈ (st.noteAt c Θ p (some rq) sd).readSeeds := by
  rcases noteAt_cases c Θ p rq sd st with h' | h'
  · rw [h'.1]; exact h'.2 h
  · rw [h']; simp
theorem noteAt_held {N : List (Request × Sid)} (hn : (rq, sd) ∈ N)
    (h : ∀ p sd, (p, sd) ∈ st.readSeeds → ∃ rq, (rq, sd) ∈ N ∧ keysOf (pieceLackedBy rq.plan.roles p) (Θ (p, sd)) ⊆ st.hiddenKeys) :
    ∀ p' sd', (p', sd') ∈ (st.noteAt c Θ p (some rq) sd).readSeeds → ∃ rq', (rq', sd') ∈ N ∧
      keysOf (pieceLackedBy rq'.plan.roles p') (Θ (p', sd')) ⊆ (st.noteAt c Θ p (some rq) sd).hiddenKeys := by
  rcases noteAt_cases c Θ p rq sd st with h' | h'
  · rw [h'.1]; exact h
  · rw [h']
    intro p' sd' hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨rq', a, b⟩ := h p' sd' hm
      exact ⟨rq', a, List.subset_append_of_subset_left _ b⟩
    · obtain ⟨rfl, rfl⟩ : p' = p ∧ sd' = sd := by simpa using hm
      exact ⟨rq, hn, List.subset_append_right _ _⟩
theorem fetch_keys : st.hiddenKeys <+: (st.fetch c Θ rq sd).hiddenKeys :=
  ((noteAt_keys ..).trans (noteAt_keys ..)).trans (noteAt_keys ..)
theorem fetch_proto : (st.fetch c Θ rq sd).proto = st.proto := by simp only [EagerState.fetch, noteAt_proto]
end Notes
theorem grows {α : Type} {p : Ask F M α} {T T' : Table F M} {a : α} (h : (a, T') ∈ (lr p T).support) : Extends T T' :=
  replayGrows _ _ _ _ h
theorem slip_keys (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).forgerKeys = z.forgerKeys := by
  unfold RState.slip; split_ifs <;> rfl
theorem named_dealt (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).dealt = z.dealt := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem named_keys (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).forgerKeys = z.forgerKeys := by
  unfold RState.named; split_ifs <;> simp [RState.reads, slip_keys]
theorem named_sub (z : RState F M) (rq : Request) (sd : Sid) : z.names ⊆ (z.named rq sd).names := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem live_of_prefix {z z' : RState F M} (h : z.slips <+: z'.slips) (hl : z'.Live) : z.Live := by
  unfold RState.Live at *; rw [hl] at h; exact List.prefix_nil.1 h
theorem length_ideal (c : Corruption) (A : Mat) (piece : Party → ModPair) (seed : Piece → Sid → Seed F M) (rq : Request)
    (sd : Sid) (z : RState F M) (p : Protocol.State M) : (ideal c A piece seed rq sd z p).2.length = rq.plan.fresh := by
  simp [ideal]

namespace Setup
variable [EarlyRule] {S : Setup F M} {Θ : SeedTable F M} {π : Play F M} {z z' : RState F M} {st st' : EagerState F M}
  {T T' : Table F M}
theorem Moves.slips {u u' : U F M} (h : S.Moves Θ π u u') : u.1.1.slips <+: u'.1.1.slips := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ m ih => exact ih.trans m.slips
theorem Moves.names {u u' : U F M} (h : S.Moves Θ π u u') : u.1.1.names ⊆ u'.1.1.names := by
  induction h with
  | refl => exact fun _ x => x
  | tail _ m ih => exact fun _ x => m.names (ih x)
/-- A property that each small move keeps on live states holds after a chain of them. -/
theorem Moves.keeps {Inv : U F M → Prop} (hi : ∀ u u', S.Move Θ π u u' → u'.1.1.Live → Inv u → Inv u') {u u' : U F M}
    (h : S.Moves Θ π u u') (hl : u'.1.1.Live) (hu : Inv u) : Inv u' := by
  induction h with
  | refl => exact hu
  | tail _ m ih => exact hi _ _ m hl (ih (live_of_prefix m.slips hl))
/-- A note on the engine's state alone, with at least the forger's keys. -/
theorem move_note (hr : z'.runs = z.runs) (hk : z'.kept = z.kept) (hd : z'.dealt = z.dealt) (hf : z.forgerKeys ⊆ z'.forgerKeys)
    (hg : z.Good S.c → z'.Live → z'.Good S.c) (hs : z.slips <+: z'.slips) (hn : z.names ⊆ z'.names) :
    S.Move Θ π ((z, st), T) ((z', st), T) :=
  ⟨.note hr hk hd fun _ _ h => ⟨fun k i tr e => (h.1 k i tr e).imp_right fun x => hf x,
    fun p sd e => let ⟨rq, a, b⟩ := h.2 p sd e; ⟨rq, hn a, b⟩⟩, fun _ => hg, hs, hn, extends_refl _⟩
theorem move_slip (k : SlipKind) (b : Prop) : S.Move Θ π ((z, st), T) ((z.slip k b, st), T) :=
  move_note (by simp) (by simp) (by simp) (by rw [slip_keys]) (fun h _ => h.slip k b)
    (RState.slips_slip ..) (by simp)
theorem move_named (rq : Request) (sd : Sid) : S.Move Θ π ((z, st), T) ((z.named rq sd, st), T) :=
  move_note (by simp) (by simp) (named_dealt ..) (by rw [named_keys]) (fun h hl => h.named rq sd hl)
    (RState.slips_named ..) (named_sub _ _ _)
theorem move_call {q : Call F M} {v : q.Reply F M} (h : (v, T') ∈ (ro (ν F M) q T).support)
    (hq : ∀ k, EndIn (· = k) q → k ∈ z.forgerKeys) : S.Move Θ π ((z, st), T) ((z, st), T') := by
  refine ⟨.note rfl rfl rfl fun _ _ hk => ⟨fun k i tr e => ?_, hk.2⟩, fun _ h _ => h, List.prefix_refl _, fun _ x => x,
    extends_ro _ h⟩
  by_cases e' : Call.mac k (.fin i tr) = q
  · exact .inr (hq k (e' ▸ rfl))
  · have := (mem_ro _ h).1
    dsimp only at this e
    rw [this, update_of_ne e'] at e
    exact hk.1 k i tr e
theorem move_proto (p : Protocol.State M) : S.Move Θ π ((z, st), T) ((z, { st with proto := p }), T) :=
  ⟨.note rfl rfl rfl fun _ _ h => h, fun _ h _ => h, List.prefix_refl _, fun _ x => x, extends_refl _⟩
variable (S Θ) in
theorem readZ_frame (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    z.Frame (S.readZ Θ rq sd z st) ∧ (S.readZ Θ rq sd z st).dealt = z.dealt ∧ z.forgerKeys ⊆ (S.readZ Θ rq sd z st).forgerKeys :=
  ⟨⟨by simp [readZ, RState.keyCheck, RState.known], by simp [readZ, RState.keyCheck, RState.known],
    by simp [readZ, RState.keyCheck, RState.known], by simp [readZ, RState.keyCheck, RState.known],
    by simp [readZ, RState.keyCheck, RState.known], by simp [readZ, RState.keyCheck, RState.known],
    RState.slips_slip (z.known _ rq sd _) .key _⟩, by simp [readZ, RState.keyCheck, RState.known],
    by simp only [readZ, RState.keyCheck, slip_keys, RState.known, List.append_assoc]; exact List.subset_append_left _ _⟩
theorem move_fetch (rq : Request) (sd : Sid) (hn : z.Good S.c → (rq, sd) ∈ z.names) :
    S.Move Θ π ((z, st), T) ((S.readZ Θ rq sd z st, st.fetch S.c Θ rq sd), T) := by
  obtain ⟨f, d, k⟩ := S.readZ_frame Θ rq sd z st
  refine ⟨.note f.1 f.2.2.2.1 d fun hg _ h => ⟨fun k' i tr e => (h.1 k' i tr e).imp (fun x => (fetch_keys ..).subset x) fun x => k x, ?_⟩,
    fun _ h _ => f.good h, f.2.2.2.2.2.2, f.2.1 ▸ fun _ x => x, extends_refl _⟩
  dsimp only
  rw [f.2.1]
  exact noteAt_held _ _ _ _ _ _ (hn hg) (noteAt_held _ _ _ _ _ _ (hn hg) (noteAt_held _ _ _ _ _ _ (hn hg) h.2))
theorem fetched_readZ (rq : Request) (sd : Sid) : S.Fetched Θ (S.readZ Θ rq sd z st) (st.fetch S.c Θ rq sd) rq sd := by
  refine ⟨fun h => noteAt_mem _ _ _ _ _ _ h, fun h => ?_, fun hl k hk hk' => ?_⟩
  · have h' : ¬ hiddenKey S.c (rq.plan.roles (lacking 2)) := h
    simp [readZ, RState.keyCheck, slip_keys, RState.known, h', keysOf]
  · refine (RState.live_of_slip hl).1 (.inl ⟨k, ?_, hk'⟩)
    simpa only [readZ, RState.keyCheck, slip_keys] using hk
theorem Fetched.slip {rq : Request} {sd : Sid} (h : S.Fetched Θ z st rq sd) (k : SlipKind) (b : Prop) :
    S.Fetched Θ (z.slip k b) st rq sd :=
  ⟨h.1, by rw [slip_keys]; exact h.2.1, fun hl => by rw [slip_keys]; exact h.2.2 (RState.live_of_slip hl).2⟩
theorem move_failRun {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) : S.Move Θ π ((z, st), T) ((z.failRun i r, st), T) := by
  have e : (z.failRun i r).runs = z.runs.set i { r with st := { r.st with failed := true } } ∧ (z.failRun i r).kept = z.kept ∧
      (z.failRun i r).dealt = z.dealt ∧ (z.failRun i r).forgerKeys = z.forgerKeys ∧ (z.failRun i r).names = z.names := by
    unfold RState.failRun; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨.fail i r hi e.1 e.2.1 e.2.2.1 e.2.2.2.1, fun _ h _ => h.failRun hi, by rw [RState.slips_failRun],
    e.2.2.2.2 ▸ fun _ x => x, extends_refl _⟩

variable {α β : Type}
theorem mem_run_seq {p : Ask F M α} {k : α × EagerState F M → S.Prog β} {r : β × Table F M}
    (h : r ∈ (S.lo ((S.hook Θ).run p st >>= k) T).support) :
    ∃ a T₁, (a, T₁) ∈ (lr p T).support ∧ r ∈ (S.lo (k (a, st)) T₁).support := by
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  rw [← lo, lo_run, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y.1, y.2, hy, h⟩
theorem mem_ora_seq {q : Call F M} {k : q.Reply F M × EagerState F M → S.Prog β} {r : β × Table F M}
    (h : r ∈ (S.lo ((S.hook Θ).ora (.inr q) st >>= k) T).support) :
    ∃ a T₁, (a, T₁) ∈ (ro (ν F M) q T).support ∧ r ∈ (S.lo (k (a, st)) T₁).support := by
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  rw [← lo, lo_ora, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y.1, y.2, hy, h⟩

theorem decodes_pick {r : Run F M} {I x P} (hd : Decodes π) (hP : (π.pick S.c r).plain I x = some P) :
    (Part.tags F M P).isSome := by
  unfold Play.pick at hP
  split at hP
  · exact hd I x P hP
  · simp only [Play.real, Inputs.unpad] at hP
    split_ifs at hP with h
    exact Option.some.inj hP ▸ h
theorem moves_partCore {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {x' : Part F M} {mac : B32} (hi : z.runs[i]? = some r)
    (hq : r.request = some rq) (hs : r.sid = some sd) (hp : r.st.part = none) (hf : r.st.failed = false)
    (hF : S.Fetched Θ z st rq sd) {w : MacIn F M} {giv : Prop} (hw : ∀ k k', ¬ EndIn (· = k) (.mac k' w))
    (hx' : x'.isLeft ↔ r.me = 0) (hgiv : giv → ¬ S.c.At rq.plan.roles 0 → Given z rq sd x') {y}
    (h : y ∈ (S.lo (partCore (π.pick S.c r) (S.hook Θ) S.c (S.inp Θ π r rq sd) i r rq sd x' w giv mac z st) T).support) :
    S.Moves Θ π ((z, st), T) (y.1.2, y.2) := by
  unfold partCore at h
  obtain ⟨mac', T₁, h₁, h⟩ := mem_run_seq h
  rw [lr, ask', lawWith_call] at h₁
  have m₁ : S.Move Θ π ((z, st), T) ((z, st), T₁) := move_call h₁ fun k e => absurd e (hw _ _)
  dsimp only at h
  generalize hg : (mac = mac' ∧ ¬ giv) = bad at h
  have hi' : (z.slip .part bad).runs[i]? = some r := by simpa using hi
  have m₂ := (Relation.ReflTransGen.single m₁).tail (move_slip .part bad)
  have hr : r ∈ (z.slip .part bad).runs := List.mem_of_getElem? hi'
  split at h
  · rename_i P hP
    split at hP
    swap; · cases hP
    rename_i hm
    obtain ⟨gs, T₂, h₂, h⟩ := mem_run_seq h
    have hgiv' : (z.slip .part bad).Live → ¬ S.c.At rq.plan.roles 0 → Given (z.slip .part bad) rq sd x' := fun hl hc => by
      have := (RState.live_of_slip hl).1
      rw [← hg, not_and, not_not] at this
      simpa only [Given, RState.slip_dealt] using hgiv (this hm) hc
    dsimp only at h
    split at h
    · rename_i hme'
      have hme : r.me = 0 := Fin.ext hme'
      obtain ⟨⟨out, s'⟩, T₃, h₃, h⟩ := mem_run_seq h
      obtain ⟨h₄, h₅⟩ := mem_send h₃
      dsimp only at h₄ h₅ h
      subst h₅
      rw [mem_lawWith_pure.1 h]
      refine m₂.tail ⟨.part i r rq sd x' P gs _ hi' hq hs hp hf hx' (hF.slip ..) hgiv' hP h₂ (.inl ⟨hme, out, h₄, rfl⟩),
        fun hd hg _ => hg.setRun' (r := r) hi' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [hs]) (.inr ⟨hp, _, rfl, decodes_pick hd hP⟩)
          (List.prefix_append _ _) (fun _ => rfl) (.inl rfl) (fun h => by simp at h) rfl, List.prefix_refl _, fun _ x => x,
        extends_trans (grows h₂) (grows h₄)⟩
    · rename_i hme'
      have hme : r.me ≠ 0 := fun e => hme' (congrArg Fin.val e)
      rw [mem_lawWith_pure.1 h]
      refine m₂.tail ⟨.part i r rq sd x' P gs _ hi' hq hs hp hf hx' (hF.slip ..) hgiv' hP h₂ (.inr ⟨hme, rfl, rfl⟩),
        fun hd hg _ => hg.setRun' (r := r) hi' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [hs]) (.inr ⟨hp, _, rfl, decodes_pick hd hP⟩)
          (List.prefix_refl _) (fun _ => rfl) (.inl rfl) (fun h => by simp at h) rfl, List.prefix_refl _, fun _ x => x,
        grows h₂⟩
  · rw [mem_lawWith_pure.1 h]
    refine m₂.tail ⟨.fail i r hi' rfl rfl rfl rfl, fun _ hg _ => ?_, List.prefix_refl _, fun _ x => x, extends_refl _⟩
    obtain ⟨a₁, a₂, a₃⟩ := hg.noPart r hr hp
    exact hg.setRun' (r := r) hi' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [hs]) (.inl rfl) (List.prefix_refl _)
      (fun h => absurd a₁ h) (.inl rfl) (fun _ => ⟨a₁, a₂, a₃⟩) rfl
theorem moves_part {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {x : Part F M} {mac : B32} (hi : z.runs[i]? = some r)
    (hq : r.request = some rq) (hs : r.sid = some sd) (hp : r.st.part = none) (hf : r.st.failed = false)
    (hx : x.isLeft ↔ r.me = 0) (hF : S.Fetched Θ z st rq sd) {y}
    (h : y ∈ (S.lo ((π.pick S.c r).partAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) i r rq sd x mac z st)
      T).support) : S.Moves Θ π ((z, st), T) (y.1.2, y.2) := by
  rw [partAfter_eq] at h
  refine moves_partCore hi hq hs hp hf hF (fun _ _ => by rcases x with p | p <;> exact id) (by rcases x with p | p <;> exact hx) (fun hg hc => ?_) h
  obtain ⟨d, a₁, a₂, a₃, a₄⟩ := hg hc
  refine ⟨d, a₁, a₂, a₃, ?_⟩
  rcases x with p | p
  · exact congrArg Sum.inl (congrArg Prod.fst a₄).symm
  · exact congrArg Sum.inr (congrArg Prod.fst a₄).symm

theorem moves_take {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} {b : Body F} (hi : z.runs[i]? = some r)
    (hq : r.request = some rq) (hs : r.sid = some sd) (hp : r.st.part = some P) (hf : r.st.failed = false) (hd : r.done = false)
    (hF : S.Fetched Θ z st rq sd) (ho : BothHonest S.c r.plan.roles → Relayed z r sd b) {seedS} {y}
    (h : y ∈ (S.lo ((π.pick S.c r).takeAfter (S.hook Θ) S.a.2 S.c ((π.pick S.c r).view (S.seeds Θ rq sd)) seedS i r rq sd P b
      z st) T).support) : S.Moves Θ π ((z, st), T) (y.1.2, y.2) := by
  unfold Play.takeAfter at h
  obtain ⟨⟨out, s'⟩, T₁, h₁, h⟩ := mem_run_seq h
  have ht := took_of_mem h₁
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := ht.facts
  dsimp only at h ht f₁ f₂ f₃ f₄ f₅ f₆
  generalize hz : RState.slip (RState.slip (RState.slip z _ _) _ _) _ _ = z₁ at h
  have e : z₁.runs = z.runs ∧ z₁.names = z.names ∧ z₁.read = z.read ∧ z₁.kept = z.kept ∧ z₁.dealt = z.dealt ∧
      z₁.forgerKeys = z.forgerKeys ∧ z₁.settled = z.settled ∧ z₁.index = z.index ∧ z.slips <+: z₁.slips := by
    subst hz
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp [slip_keys], by simp, by simp,
      ((RState.slips_slip ..).trans (RState.slips_slip ..)).trans (RState.slips_slip ..)⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
  have fin {z' : RState F M} {st₂ : EagerState F M}
      (a₁ : z'.runs = z₁.runs.set i { r with st := s', done := decide (s'.delivered ∧ ¬ s'.failed) })
      (a₂ : z'.names = z₁.names) (a₃ : z'.read = z₁.read) (a₄ : z'.kept = if out.isSome ∧ s'.delivered then
        z₁.kept ++ (List.range r.plan.fresh).map fun k =>
          (r.party, sd, k, r.plan.roles, (π.pick S.c r).g (S.inp Θ π r rq sd) s' (toCap k)) else z₁.kept)
      (a₅ : z'.dealt = z₁.dealt) (a₆ : z'.forgerKeys = z₁.forgerKeys) (a₇ : z'.slips = z₁.slips)
      (a₈ : st₂.readSeeds = st.readSeeds) (a₉ : st₂.hiddenKeys = st.hiddenKeys)
      (hj : (z'.settled = z₁.settled ∧ z'.index = z₁.index ∧ (out.isSome → s'.delivered → ¬ z'.ready S.c rq sd)) ∨
        ∃ idx : List ℕ, idx.length = rq.plan.fresh ∧ z'.settled = z₁.settled ++ [sd] ∧
          z'.index = z₁.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) idx) :
      S.Moves Θ π ((z, st), T) ((z', st₂), T₁) := by
    rw [e₁] at a₁; rw [e₂] at a₂; rw [e₃] at a₃; rw [e₄] at a₄; rw [e₇, e₈] at hj
    exact .single ⟨.take i r rq sd P b out s' hi hq hs hp hf hd hF ho ht a₁ a₄ (a₅.trans e₅) (a₆.trans e₆) a₈ a₉,
      fun _ hg _ => good_take hg hi hq hs hp hf hd ho f₁ f₂ f₃ f₄ f₅ a₁ a₂ a₃ _ a₄ hj, a₇ ▸ e₉, a₂ ▸ fun _ x => x, f₆⟩
  rcases out with _ | o
  · rw [mem_lawWith_pure.1 h]
    dsimp only
    split_ifs <;> exact fin rfl rfl rfl (if_neg (by simp)).symm rfl rfl rfl rfl rfl (.inl ⟨rfl, rfl, by simp⟩)
  · dsimp only at h
    split_ifs at h with hdl hry
    · obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
      rw [← lo, lo_settle, PMF.mem_support_map_iff] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      have hl : w.2.length = rq.plan.fresh := by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
        exact length_ideal ..
      rw [mem_lawWith_pure.1 h]
      exact fin rfl rfl rfl (if_pos ⟨rfl, hdl⟩).symm rfl rfl rfl rfl rfl (.inr ⟨w.2, hl, rfl, rfl⟩)
    · rw [mem_lawWith_pure.1 h]
      exact fin rfl rfl rfl (if_pos ⟨rfl, hdl⟩).symm rfl rfl rfl rfl rfl (.inl ⟨rfl, rfl, fun _ _ => hry⟩)
    · rw [mem_lawWith_pure.1 h]
      exact fin rfl rfl rfl (if_neg fun h => hdl h.2).symm rfl rfl rfl rfl rfl (.inl ⟨rfl, rfl, fun _ h => absurd h hdl⟩)
theorem moves_opTake {i : ℕ} {r : Run F M} {b : Body F} (hi : z.runs[i]? = some r)
    (ho : ∀ sd, r.sid = some sd → BothHonest S.c r.plan.roles → Relayed z r sd b) {y}
    (h : y ∈ (S.lo ((S.ops Θ π).take i r b (z, st)) T).support) : S.Moves Θ π ((z, st), T) (y.1.2, y.2) := by
  simp only [ops, Ops.play] at h
  split at h
  · rename_i rq sd P hq hs hp
    split_ifs at h with hc
    · rw [seedsZ_eq, pure_bind] at h
      obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
      refine .head (move_fetch rq sd fun hg => named_of_run hg (List.mem_of_getElem? hi) hq hs) (moves_take (f.1 ▸ hi) hq hs hp
        (by simpa using hc.1) (by simpa using hc.2) (fetched_readZ rq sd) (fun hb => ?_) h)
      unfold Relayed; rw [f.1]; exact ho sd hs hb
    · rw [mem_lawWith_pure.1 h]
  · rw [mem_lawWith_pure.1 h]

/-- **Each step of the engine is a chain of small moves.** -/
theorem moves_step (x : FCall S.W F M) (u : U F M) {y} (h₀ : y ∈ (S.host Θ π x u).support) : S.Moves Θ π u y.2 := by
  obtain ⟨⟨z, st⟩, T⟩ := u
  obtain ⟨w, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀
  show S.Moves Θ π ((z, st), T) (w.1.2, w.2)
  change w ∈ (S.lo (engineWith S.c (S.ops Θ π) x (z, st)) T).support at h
  have stay {a} (h : w ∈ (S.lo (pure (a, z, st)) T).support) : S.Moves Θ π ((z, st), T) (w.1.2, w.2) := by
    rw [mem_lawWith_pure.1 h]
  rcases x with (y | q) | x
  · exact y.elim
  · obtain ⟨v, T₁, h₁, h⟩ := mem_ora_seq (Θ := Θ) h
    rw [mem_lawWith_pure.1 h]
    have keys (k : B32) : S.Move Θ π ((z, st), T) (({ z with forgerKeys := z.forgerKeys ++ [k] }, st), T) :=
      move_note rfl rfl rfl (List.subset_append_left _ _) (fun h _ => h.congr rfl rfl (fun _ x => x) rfl rfl rfl)
        (List.prefix_refl _) fun _ x => x
    cases q with
    | sid rq => exact .head (move_call h₁ fun _ e => e.elim) (.head (move_named rq v) (.single (move_slip ..)))
    | coin => exact .head (move_call h₁ fun _ e => e.elim) (.single (move_slip ..))
    | weights => exact .head (move_call h₁ fun _ e => e.elim) (.single (move_slip ..))
    | digest salt => exact .head (keys salt) (.head (move_call h₁ fun _ e => e.elim) (.single (move_slip ..)))
    | mac k m =>
      refine .head (keys k) (.head (move_call h₁ fun k' e => ?_) (.single (move_slip ..)))
      rcases m with _ | _ | _ | _ <;> first | exact e.elim | exact List.mem_append_right _ (List.mem_singleton.2 e.symm)
  cases x with
  | start plan =>
    simp only [engineWith] at h
    split_ifs at h with hc
    · obtain ⟨⟨n, T₁⟩, h₁, h'⟩ := mem_lawWith_seq.1 h
      obtain rfl : T = T₁ := (mem_lawWith_sample.1 h₁).2.symm
      replace h := h'
      rw [mem_lawWith_pure.1 h]
      refine .head (move_slip .fresh (∃ r ∈ z.runs, r.own = n)) (.head (b := (((z.slip .fresh _).reads plan, st), T))
        (move_note rfl rfl rfl (fun _ x => x) (fun h _ => h.congr rfl rfl (List.subset_append_left _ _) rfl rfl rfl)
          (List.prefix_refl _) fun _ x => x) (.single ⟨.add _ rfl rfl rfl ?_ ?_, fun _ hg hl => ?_, List.prefix_refl _,
          fun _ x => x, extends_refl _⟩))
      · funext j; simp [RState.gOf, RState.reads]
      · exact fun o ho => by simpa [RState.reads] using (hc.2.2 o ho).1
      · refine hg.addRun _ ?_ ⟨rfl, hc.1, hc.2.1⟩ (fun o ho => by simpa [RState.reads] using (hc.2.2 o ho).1)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ h => by simp at h)
        have := (RState.live_of_slip (z := z) (k := .fresh) (b := ∃ r ∈ z.runs, r.own = n) hl).1
        simp only [RState.reads, RState.slip_runs, List.mem_map, not_exists, not_and]
        exact fun r hr e => this ⟨r, hr, e⟩
    · exact stay h
  | join plan n₁ =>
    simp only [engineWith] at h
    split_ifs at h with hc
    · obtain ⟨⟨n, T₁⟩, h₁, h'⟩ := mem_lawWith_seq.1 h
      obtain rfl : T = T₁ := (mem_lawWith_sample.1 h₁).2.symm
      replace h := h'
      obtain ⟨sd, T₂, h₂, h⟩ := mem_ora_seq (Θ := Θ) h
      change w ∈ (S.lo ((S.hook Θ).seedsZ _ _ _ _ _ >>= _) _).support at h
      rw [seedsZ_eq, pure_bind] at h
      rw [mem_lawWith_pure.1 h]
      obtain ⟨f, -, -⟩ := S.readZ_frame Θ ⟨plan, n₁, n⟩ sd ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd) st
      have hk : ∀ o ∈ plan.old, ∃ g, (plan.roles 2, o.1, o.2.val, plan.roles, g) ∈ (S.readZ Θ ⟨plan, n₁, n⟩ sd
          ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd) st).kept := fun o ho => by
        rw [f.2.2.2.1]; simpa using (hc.2.2 o ho).1
      refine .head (move_call h₂ fun _ e => e.elim) (.head (move_slip .fresh (∃ r ∈ z.runs, r.own = n))
        (.head (move_named ⟨plan, n₁, n⟩ sd) (.head (move_fetch ⟨plan, n₁, n⟩ sd fun _ => RState.named_names ..)
        (.single ⟨.add _ rfl rfl rfl ?_ hk, fun _ hg hl => ?_, List.prefix_refl _, fun _ x => x, extends_refl _⟩))))
      · funext j; simp only [RState.gOf, f.2.2.2.1, RState.named_kept, RState.slip_kept]
      · have := (RState.live_of_slip (RState.live_of_named (f.live hl))).1
        refine hg.addRun _ ?_ ⟨rfl, hc.1, hc.2.1⟩ hk ⟨rfl, rfl, rfl, rfl⟩ ⟨fun h => by simp at h, fun h => by simp at h⟩ ?_
        · rw [f.1]; simp only [RState.named_runs, RState.slip_runs, List.mem_map, not_exists, not_and]
          exact fun r hr e => this ⟨r, hr, e⟩
        · intro sd' e
          obtain rfl := Option.some.inj e
          exact ⟨⟨plan, n₁, n⟩, by simp [Run.request], f.2.1 ▸ RState.named_names ..⟩
    · exact stay h
  | adopt i n₂ =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split_ifs at h with hc
      · obtain ⟨sd, T₂, h₂, h⟩ := mem_ora_seq (Θ := Θ) h
        change w ∈ (S.lo ((S.hook Θ).seedsZ _ _ _ _ _ >>= _) _).support at h
        rw [seedsZ_eq, pure_bind] at h
        rw [mem_lawWith_pure.1 h]
        obtain ⟨f, -, -⟩ := S.readZ_frame Θ ⟨r.plan, r.own, n₂⟩ sd (z.named ⟨r.plan, r.own, n₂⟩ sd) st
        have hr' : (S.readZ Θ ⟨r.plan, r.own, n₂⟩ sd (z.named ⟨r.plan, r.own, n₂⟩ sd) st).runs[i]? = some r := by
          rw [f.1, RState.named_runs]; exact hr
        refine .head (move_call h₂ fun _ e => e.elim) (.head (move_named ⟨r.plan, r.own, n₂⟩ sd)
          (.head (move_fetch ⟨r.plan, r.own, n₂⟩ sd fun _ => RState.named_names ..)
          (.single ⟨.adopt i r n₂ sd hr' hc.2, fun _ hg hl => ?_, List.prefix_refl _, fun _ x => x, extends_refl _⟩)))
        exact hg.nameRun hr' (hg.otherName r (List.mem_of_getElem? hr') hc.2) n₂ sd
          ⟨⟨r.plan, r.own, n₂⟩, by simp [Run.request, hc.1], f.2.1 ▸ RState.named_names ..⟩
      · exact stay h
    · exact stay h
  | deal rq t₁ t₂ =>
    simp only [engineWith] at h
    split_ifs at h with hc
    · obtain ⟨sd, T₂, h₂, h⟩ := mem_ora_seq (Θ := Θ) h
      change w ∈ (S.lo ((S.hook Θ).seedsZ _ _ _ _ _ >>= _) _).support at h
      rw [seedsZ_eq, pure_bind] at h
      have m : S.Moves Θ π ((z, st), T) ((S.readZ Θ rq sd (z.named rq sd) st, st.fetch S.c Θ rq sd), T₂) :=
        .head (move_call h₂ fun _ e => e.elim) (.head (move_named rq sd) (.single (move_fetch rq sd fun _ => RState.named_names ..)))
      dsimp only at h
      split_ifs at h
      · obtain ⟨out, T₃, h₃, h⟩ := mem_run_seq h
        rw [mem_lawWith_pure.1 h]
        exact m.tail ⟨.deal rq sd out h₃, fun _ hg _ => hg.congr rfl rfl (fun _ x => x) rfl rfl rfl, List.prefix_refl _,
          fun _ x => x, grows h₃⟩
      · rw [mem_lawWith_pure.1 h]; exact m
    · exact stay h
  | part i x mac =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i rq sd hq hs
        split_ifs at h with hc
        · change w ∈ (S.lo ((S.hook Θ).seedsZ _ _ _ _ _ >>= _) _).support at h
          rw [seedsZ_eq, pure_bind] at h
          obtain ⟨f, -, -⟩ := S.readZ_frame Θ rq sd z st
          refine .head (move_fetch rq sd fun hg => named_of_run hg (List.mem_of_getElem? hr) hq hs)
            (moves_part (f.1 ▸ hr) hq hs hc.1 (by simpa using hc.2.1) ?_ (fetched_readZ rq sd) h)
          have := hc.2.2
          rcases x with p | p
          · exact ⟨fun _ => this, fun _ => rfl⟩
          · exact ⟨fun h => by simp at h, fun h => by simp [show r.me = 1 from this] at h⟩
        · exact stay h
      · exact stay h
    · exact stay h
  | body i b =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i rq hq
        split_ifs at h with hc
        · exact moves_opTake hr (fun _ _ hb => absurd hc ((Run.request_some hq).1 ▸ both_other hb _)) h
        · exact stay h
      · exact stay h
    · exact stay h
  | relay i =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i rq sd hq hs
        split_ifs at h with hc
        · exact stay h
        · split at h
          · rename_i r' hr'
            split at h
            · rename_i b hb
              split_ifs at h with hg
              · have hp := List.find?_some hr'
                simp only [decide_eq_true_eq] at hp
                refine moves_opTake hr (fun sd' e _ => ?_) h
                obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans e)
                exact ⟨r', List.mem_of_find?_eq_some hr', hp.1, hp.2, hb, hg⟩
              · rw [mem_lawWith_pure.1 h]; exact .single (move_failRun hr)
            · exact stay h
          · exact stay h
      · exact stay h
    · exact stay h
  | sign x =>
    have sg (x : Protocol.Ask M) {w} (h : w ∈ (S.lo ((fun r => (r.1, (z, r.2))) <$> (S.hook Θ).sign x st) T).support) :
        S.Moves Θ π ((z, st), T) (w.1.2, w.2) := by
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 h
      rw [← lo, lo_sign, PMF.mem_support_map_iff] at hy
      obtain ⟨y, -, rfl⟩ := hy
      exact .single (move_proto _)
    cases x with
    | batch => exact stay h
    | nonce => exact stay h
    | prepare => exact stay h
    | _ => exact sg _ h
  | spoil i =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split_ifs at h
      · rw [mem_lawWith_pure.1 h]; exact .single (move_failRun hr)
      · exact stay h
    · exact stay h
  | view i => exact stay h
  | onlineKey i =>
    simp only [engineWith] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i rq sd hq hs
        change w ∈ (S.lo ((S.hook Θ).seedsZ _ _ _ _ _ >>= _) _).support at h
        rw [seedsZ_eq, pure_bind] at h
        rw [mem_lawWith_pure.1 h]
        exact .single (move_fetch rq sd fun hg => named_of_run hg (List.mem_of_getElem? hr) hq hs)
      · exact stay h
    · exact stay h
end Setup
end Nunatak.Engine.Honest
