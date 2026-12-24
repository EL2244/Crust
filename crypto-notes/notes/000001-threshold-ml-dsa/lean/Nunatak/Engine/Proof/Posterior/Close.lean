import Nunatak.Engine.Proof.Posterior.Link
/-! # A batch joins signing, in the book and in the engine

When a delivered run makes its batch ready, the question for its signing fields is in order, and the book follows the engine's
state afterwards. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.Toward Inputs
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}
attribute [local instance] sidEq

section Tables
variable (I : Inputs F M) {st st' : RunState F M} (h : halvesOf st = halvesOf st')
include h
theorem openedOn_halves : I.openedOn st = I.openedOn st' := by
  funext s k c p; simp only [openedOn, opened, h]
theorem gFresh_halves : I.gFresh st = I.gFresh st' := by
  funext k; unfold gFresh; rw [openedOn_halves I h]
theorem secondTables_halves (j : Signer) : I.secondTables st j = I.secondTables st' j := by
  have e : I.indices st = I.indices st' := by
    funext s k c
    cases s
    · rfl
    · simp only [indices, gAt, gFresh_halves I h]
  unfold Inputs.secondTables sentOn
  rw [e, openedOn_halves I h, h]
omit h
theorem halvesOf_runState (st : RunState F M) :
    halvesOf st = halvesOf (runState (F := F) (M := M) (halvesOf st true) (halvesOf st false)) := by
  funext b; cases b
  · rw [halvesOf_false]
  · rw [halvesOf_true]
end Tables

variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey} {piece : Party → ModPair} {A : Mat}
  {z : RState F M} {pst pst' : Protocol.State M} {G : Store F M} {b b' : Book F M}

theorem firstTables_known {rq : Request} {sd : Sid} {j : Signer} {seed : Piece → Sid → Seed F M}
    (hs : seed (pieceOf j) = namedSeeds Fpr keys rq sd (pieceOf j)) (h : Dealt) :
    (known Fpr keys piece rq sd j).firstTables A h = ownTabs A rq sd seed h j := by
  have e : (known Fpr keys piece rq sd j).firstTables A h = batchTables rq fun s k c => Engine.Adder.signerRel₁ s.shape j
      (Facts.localWith A rq sd (seed (pieceOf j)) (seed (pieceOf j)) h j s k c) := by
    have e (v w : Sid → Seed F M) (key) : (⟨rq, sd, j, v, w, key⟩ : Known F M).firstTables A h = batchTables rq fun s k c =>
        Engine.Adder.signerRel₁ s.shape j (Facts.localWith A rq sd v v h j s k c) := rfl
    rw [hs]
    unfold known
    rw [e]
  rw [e]
  unfold ownTabs
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · rw [localWith_zero A rq sd (seed 0) (seed 1) (seed (pieceOf 0)) h h]; rfl
  · rw [localWith_one A rq sd (seed 0) (seed (pieceOf 1)) (seed 1) h]; rfl
theorem secondTables_known {rq : Request} {sd : Sid} {r : Run F M} {seed : Piece → Sid → Seed F M}
    (hs : seed 2 = namedSeeds Fpr keys rq sd 2) (st : RunState F M) :
    (known Fpr keys piece rq sd (1 - r.me)).secondTables A r.gOld (halvesOf st true) (halvesOf st false) =
      (Run.inputs F M A r rq sd seed).secondTables st (1 - r.me) := by
  have e : 1 - (1 - r.me) = r.me := by generalize r.me = a; fin_cases a <;> rfl
  rw [secondTables_halves _ (halvesOf_runState st)]
  unfold Known.secondTables Setting.secondP Setting.inputs Setting.honest Run.inputs
  simp only [setting_A, setting_rq, setting_sid, setting_i, setting_seedC, setting_gOld, known, e, hs]
  exact secondTables_seedD ..
theorem opened_known {rq : Request} {sd : Sid} {r : Run F M} {seed : Piece → Sid → Seed F M} {V : View F M} {st : RunState F M}
    (hD : V.D.rq = rq) (hm : V.m = halvesOf st true) (ht : V.t = halvesOf st false) :
    (Run.inputs F M A r rq sd seed).gFresh st = V.opened A := by
  rw [gFresh_halves _ (halvesOf_runState st), ← hm, ← ht]
  rfl
theorem pieces_known {rq rq' : Request} {sd : Sid} {j : Signer} {x : Sid × Fin cap} (hx : x ∈ rq.plan.old)
    (hr : rq'.plan.roles = rq.plan.roles) :
    (known Fpr keys piece rq sd j).pieces x.1 x.2 = (known Fpr keys piece rq' x.1 j).pieces x.1 x.2 := by
  have e (K) : namedSeeds Fpr keys rq sd K x.1 = namedSeeds Fpr keys rq' x.1 K x.1 := by
    unfold namedSeeds cutAt
    rw [if_pos (old_mem_namesOf hx), if_pos (self_mem_namesOf _ _), hr]
  funext y K
  have e₁ : (known Fpr keys piece rq sd j).own x.1 = (known Fpr keys piece rq' x.1 j).own x.1 := by simp only [known, e]
  have e₂ : (known Fpr keys piece rq sd j).seedC x.1 = (known Fpr keys piece rq' x.1 j).seedC x.1 := by simp only [known, e]
  unfold Known.pieces
  rw [e₁, e₂, known_i, known_i]

/-- Signing holds the hidden piece that the box gave for each fresh nonce of a batch that joined. -/
theorem Link.held {z' : RState F M} (L : Link c Fpr keys piece A z' pst G b) (hz : z.Good c) (hn : z'.names = z.names)
    (hs : z'.settled = z.settled) (hi : z'.index = z.index) {z'' : RState F M} (hi' : z''.index = z.index) {s : Sid} {rq : Request}
    (hrq : (rq, s) ∈ z.names) {ω} (ho : b.out s = some ω) {n : Fin cap} (hlt : n.val < rq.plan.fresh) :
    heldAt (hiddenPiece c rq.plan.roles) z'' pst s n = some (ω.nonce n) := by
  obtain ⟨x, hx, e, hk⟩ := hz.settledFull s (hs ▸ (L.outs s).1 (by simp [ho]))
  have := hz.names.one _ hx _ hrq e
  simp only at this
  obtain ⟨k, hk⟩ := hk n.val (this ▸ hlt)
  unfold heldAt RState.indexOf
  rw [hi']
  generalize he : List.find? _ z.index = o
  cases o with
  | none => exact absurd (List.find?_eq_none.1 he _ hk) (by simp)
  | some y =>
    have h1 := List.find?_some he
    simp only [decide_eq_true_eq] at h1
    obtain ⟨rq', ω', X, a₁, a₂, a₃, a₄⟩ := L.index y (hi ▸ List.mem_of_find?_eq_some he)
    rw [h1] at a₁ a₂ a₄
    rw [hn] at a₁
    have := hz.names.one _ a₁ _ hrq rfl
    simp only at this a₂ a₄; subst this
    rw [ho] at a₂; cases a₂
    rw [List.getElem?_map] at a₃
    obtain ⟨rec, a₅, rfl⟩ := Option.map_eq_some_iff.1 a₃
    simp only [Option.map_some, List.getD_eq_getElem?_getD, a₅, Option.getD_some, a₄, toCap_val]

section Join
variable {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {st : RunState F M} (hz : z.Good c) (hi : z.runs[i]? = some r)
  (hrq : r.request = some rq) (hsd : r.sid = some sd)
include hz hi hrq hsd
theorem named_run : (rq, sd) ∈ z.names := by
  obtain ⟨rq', e, n⟩ := hz.names.runs r (List.mem_of_getElem? hi) sd hsd
  rw [hrq] at e; cases e; exact n
omit hrq in
theorem took_unique (hb : ¬ BothHonest c r.plan.roles) {y : Run F M} (hy : y ∈ z.runs.set i (r.took st)) (hs : y.sid = some sd) :
    y = r.took st := by
  rcases hz.mem_set hi hy with e | ⟨hy', hne⟩
  · exact e
  · exact absurd (run_unique hz (List.mem_of_getElem? hi) hy' hsd hs hb ▸ rfl) hne
omit hrq in
theorem runAt_took (hb : ¬ BothHonest c r.plan.roles) {z' : RState F M} (hr : z'.runs = z.runs.set i (r.took st)) :
    runAt z' sd = some (r.took st) := by
  unfold runAt
  rw [hr]
  generalize he : List.find? _ (z.runs.set i (r.took st)) = o
  cases o with
  | none =>
    exact absurd (List.find?_eq_none.1 he _ (List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _)) (by simp [Run.took, hsd])
  | some y =>
    have h1 := List.find?_some he
    simp only [decide_eq_true_eq] at h1
    rw [took_unique hz hi hsd hb (List.mem_of_find?_eq_some he) h1]

/-- The question for the signing fields of a batch with a corrupt signer is in order. -/
theorem Link.join_inOrder (L : Link c Fpr keys piece A (z.setRun i (r.took st)) pst G b) (hb : ¬ BothHonest c r.plan.roles)
    (hp : st.part ≠ none) (hdel : st.delivered) (hns : sd ∉ z.settled)
    (hrel : ∀ S, G sd = some S → ¬ FalseRel ((known Fpr keys piece rq sd (1 - r.me)).firstTables A S.dealt)
      ((known Fpr keys piece rq sd (1 - r.me)).secondTables A r.gOld (halvesOf st true) (halvesOf st false)))
    {z' : RState F M} (hi' : z'.index = z.index) :
    InOrder A b (.join (known Fpr keys piece rq sd (1 - r.me)) r.gOld (halvesOf st true) (halvesOf st false)
      (heldAt (pieceOf (1 - (1 - r.me))) z' pst)) := by
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hr' : r.took st ∈ (z.setRun i (r.took st)).runs := List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _
  have hn := named_run hz hi hrq hsd
  have hplan : rq.plan = r.plan := (Run.request_some hrq).1
  have hc : c.At rq.plan.roles (roleOf (1 - r.me)) := hplan ▸ at_other hb (hz.honest r hr).2.1
  obtain ⟨hcnt, hend, hG, hfol⟩ := L.runs _ hr' sd hsd hb
  obtain ⟨rq₁, n₁, hv⟩ := L.stored sd (hG hp)
  have := hz.names.one _ n₁ _ hn rfl
  simp only at this; subst this
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 (hv (hplan ▸ hb))
  obtain ⟨rq₂, j, S, n₂, -, hc₂, hD, hS, hh⟩ := L.views sd V hV
  have := hz.names.one _ n₂ _ hn rfl
  simp only at this; subst this
  obtain rfl := at_unique hc₂ hc
  have hlen : (halvesOf st true).length = openings r.plan := hcnt.sent (hend hdel.1)
  obtain ⟨hm, hrest⟩ := hfol V hV
  have hm' : V.m = halvesOf st true := hm
  have hne : V.m ≠ [] := fun e => by rw [← hm', e] at hlen; simp [openings] at hlen
  obtain ⟨hg, hpre⟩ := hrest.resolve_left hne
  refine ⟨V, hV, hD, hm', hg, hpre, by rw [hlen, ← hplan]; rfl, ?_, hh ▸ hrel S hS, fun x hx => ?_⟩
  · by_contra h; exact hns ((L.outs sd).1 h)
  · obtain ⟨g, V', a₁, a₂, a₃, a₄, -⟩ := L.olds _ hr' hb x (hplan ▸ hx)
    obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 a₂
    obtain ⟨rq', j', -, n', -, hc', hD', -⟩ := L.views x.1 V' a₁
    have hro : rq'.plan.roles = rq₂.plan.roles := by rw [hD'] at a₃; rw [hplan]; exact a₃
    obtain rfl := at_unique (hro ▸ hc') hc
    refine ⟨V', ω, a₁, hω, a₄, hD' ▸ pieces_known hx hro, ?_, fun k hk => ?_⟩
    · rw [← hidden_of_at hc, ← hro]
      exact L.held hz rfl rfl rfl hi' n' hω (by rw [hD'] at a₄; exact a₄)
    · obtain ⟨V'', b₁, -, -, -, b₂⟩ := L.gOld _ hr' hb k x (hplan ▸ hk)
      rw [a₁] at b₁; cases b₁
      rw [toCap_val] at b₂
      exact b₂

omit hi hrq hsd in
/-- The question for the signing fields of a batch with no corrupt signer is in order. -/
theorem Link.free_inOrder {z' : RState F M} (L : Link c Fpr keys piece A z' pst G b) (hn' : z'.names = z.names)
    (hn : (rq, sd) ∈ z.names) (hb : BothHonest c rq.plan.roles) (hns : sd ∉ z'.settled) : InOrder A b (.free sd) := by
  refine ⟨?_, by by_contra h; exact hns ((L.outs sd).1 h)⟩
  cases h : b.view sd with
  | none => rfl
  | some V =>
    obtain ⟨rq', j, -, n, -, hc, -⟩ := L.views sd V h
    rw [hn'] at n
    have := hz.names.one _ n _ hn rfl
    simp only at this; subst this
    exact absurd hb (not_bothHonest hc)

/-- The book follows the engine's state once a batch joined signing with the fields `ω`. -/
theorem Link.joined (L : Link c Fpr keys piece A (z.setRun i (r.took st)) pst G b) (hd : (r.took st).done) (hns : sd ∉ z.settled)
    (g : ℕ → Vec 5 (ZMod 8)) (ω : Fields M) (hl : ¬ b'.spoiled) (ho : b'.out = update b.out sd (some ω))
    (hv : ∀ s, s ≠ sd → b'.view s = b.view s) (hv' : b'.view sd = (b.view sd).map fun V => { V with t := halvesOf st false })
    (hg : ¬ BothHonest c r.plan.roles → ∃ V, b.view sd = some V ∧ V.D.rq = rq ∧ V.m = halvesOf st true ∧
      ∀ k, g k = View.opened A { V with t := halvesOf st false } (toCap k))
    (seedP : Piece → Sid → Seed F M) (z₁ : RState F M) :
    let y := ideal c A piece (seedsWith c rq.plan.roles sd seedP ω) rq sd z₁ pst
    Link c Fpr keys piece A (((z.setRun i (r.took st)).keepAt (r.took st) sd g).join rq sd y.2) y.1 G b' := by
  intro y
  have hr' : r.took st ∈ (z.setRun i (r.took st)).runs := List.mem_set (List.getElem?_eq_some_iff.1 hi).1 _
  have hn := named_run hz hi hrq hsd
  have hplan : rq.plan = r.plan := (Run.request_some hrq).1
  have ho0 : b.out sd = none := by by_contra h; exact hns ((L.outs sd).1 h)
  have hos (s) (hs : s ≠ sd) : b'.out s = b.out s := by rw [ho, update_of_ne hs]
  have hosd : b'.out sd = some ω := by rw [ho, update_self]
  have op {roles s n g} (h : OpenedAt A b roles s n g) : OpenedAt A b' roles s n g := by
    have : b.out s ≠ none → s ≠ sd := fun h e => h (e ▸ ho0)
    exact h.mono (fun h => hv s (this h)) fun h => hos s (this h) ▸ h
  have hy : y.1.nonces.map (·.X) = pst.nonces.map (·.X) ++ (List.range rq.plan.fresh).map fun k K =>
      (seedsWith c rq.plan.roles sd seedP ω K sd).nonce (toCap k) := by
    simp only [y, ideal, List.map_append, List.map_map]; rfl
  have hy2 : y.2 = (List.range rq.plan.fresh).map (pst.nonces.length + ·) := rfl
  refine ⟨hl, fun s V h => ?_, fun s h => ?_, fun w hw s hs hb => ?_, fun s V h h' => ?_, fun s => ?_, fun s h => ?_, fun x hx => ?_,
    fun e he hb => ?_, fun w hw hb j x hj => op (L.gOld w hw hb j x hj), fun w hw hb x hx => (L.olds w hw hb x hx).imp fun _ => op⟩
  · by_cases e : s = sd
    · subst e
      rw [hv'] at h
      obtain ⟨V₀, a, rfl⟩ := Option.map_eq_some_iff.1 h
      exact L.views s V₀ a
    · exact L.views s V (hv s e ▸ h)
  · obtain ⟨rq', a, a'⟩ := L.stored s h
    refine ⟨rq', a, fun hb => ?_⟩
    by_cases e : s = sd
    · subst e; rw [hv']; simpa using a' hb
    · rw [hv s e]; exact a' hb
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := L.runs w hw s hs hb
    refine ⟨a₁, a₂, a₃, fun V hV => ?_⟩
    by_cases e : s = sd
    · subst e
      rw [hv'] at hV
      obtain ⟨V₀, a, rfl⟩ := Option.map_eq_some_iff.1 hV
      have hwp : w.plan = r.plan := by
        rcases hz.mem_set hi hw with rfl | ⟨hw', -⟩
        · rfl
        · exact (plan_of_name hz hw' hs hn).trans hplan
      obtain rfl := took_unique hz hi hsd (hwp ▸ hb) hw hs
      obtain ⟨b₁, b₂⟩ := a₄ V₀ a
      exact ⟨b₁, b₂.imp id fun h => ⟨h.1, List.prefix_refl _⟩⟩
    · exact a₄ V (hv s e ▸ hV)
  · by_cases e : s = sd
    · subst e; exact ⟨_, hr', hsd⟩
    · exact L.sent s V (hv s e ▸ h) h'
  · show _ ↔ s ∈ z.settled ++ [sd]
    by_cases e : s = sd
    · subst e; simp [hosd]
    · rw [hos s e, L.outs s]; simp [e, RState.setRun]
  · rcases List.mem_append.1 h with h | h
    · exact L.settled s h
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨_, hr', hsd, hd⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨rq', ω', X, a₁, a₂, a₃, a₄⟩ := L.index x hx
      refine ⟨rq', ω', X, a₁, (hos _ fun e => by rw [e, ho0] at a₂; cases a₂).trans a₂, ?_, a₄⟩
      rw [hy, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a₃).1]; exact a₃
    · rw [hy2, List.zipWith_map_right, List.zipWith_self] at hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      refine ⟨rq, ω, fun K => (seedsWith c rq.plan.roles sd seedP ω K sd).nonce (toCap k), hn, hosd, ?_, ?_⟩
      · rw [hy, List.getElem?_append_right (by simp)]
        simp [List.mem_range.1 hk]
      · simp only [seedsWith, and_self, if_true, Seed.withFields]
  · rcases List.mem_append.1 he with he | he
    · exact op (L.kept e he hb)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      obtain ⟨V, a₁, a₂, -, a₄⟩ := hg hb
      refine ⟨{ V with t := halvesOf st false }, by rw [hv', a₁]; rfl, by simp [hosd], ?_, ?_, a₄ k⟩
      · show V.D.rq.plan.roles = r.plan.roles
        rw [a₂, hplan]
      · show k < V.D.rq.plan.fresh
        rw [a₂, hplan]; exact List.mem_range.1 hk
end Join
end Nunatak.Engine.Posterior
