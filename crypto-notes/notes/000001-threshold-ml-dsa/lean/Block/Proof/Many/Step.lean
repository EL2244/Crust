import Block.Proof.Many.Hosts
/-! # One step of a party in two worlds that agree on its session -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {σ σ' : Type} {D : Kind σ} {D' : Kind σ'} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {s : Option ℕ} {m m' : Machine} {w : World σ}
  {w' : World σ'}

/-- A first draw reads a session that was drawn. -/
def Reads (s : Option ℕ) (b : Prep) (t : Task) : Prop :=
  ∀ sid N, s = some sid → b.named sid = some (t, N) → b.drawn sid = none → ∀ o, t.old = some o → b.drawn o ≠ none
theorem fetch_fails {α : Type} {sid t new} (h : ¬ ∃ N, w.1.1.named sid = some (t, N)) (k : Option Machine → Party α) :
    (m.fetch sid t new >>= k).serve (host D Q bad i) w = (k none).serve (host D Q bad i) w := by
  have e : w.1.1.may bad i sid t new = none := by
    cases e : w.1.1.may bad i sid t new; exacts [rfl, (h ⟨_, (may_some e).1⟩).elim]
  obtain ⟨⟨b, k⟩, B⟩ := w
  show (host D Q bad i (.inl (.inr (.fetch sid t new))) _).bind _ = _
  simp only [host, Prep.answer, show b.may bad i sid t new = none from e]; rfl
theorem passes_fails {a p} (h : ¬ w.2.Passes bad a) : (m.given (act (.passes a)) p).serve (host D Q bad i) w = pure (((none, []), m), w) := by
  show Prog.serve _ (if (w.2.act bad i (.passes a)).1 then p else m.quiet) (w.1, (w.2.act bad i (.passes a)).2) = _
  have e : w.2.act bad i (.passes a) = (False, w.2) := if_neg fun c => h c.2
  rw [e, if_neg not_false]; rfl
theorem fit_honest {t : Task} (f : t.Fit bad) {o} (e : t.old = some o) : ∃ j ∈ t.S, ¬ bad j := by
  have key {c : Committee τ} {S : Finset ℕ} (f : Fit bad c) (sub : S ⊆ c.parties) (le : c.T ≤ S.card) : ∃ j ∈ S, ¬ bad j := by
    by_contra! all
    exact absurd (Finset.card_le_card fun j h => Finset.mem_filter.2 ⟨sub h, all j h⟩) (not_le.2 (f.2.2.2.trans_le le))
  cases t with
  | keygen => cases e
  | reshare => exact key f.1 f.2.1 f.2.2.1
  | batch => exact key f.1 f.2.1 f.2.2
/-- What the left world keeps true. -/
structure Sound (bad : ℕ → Prop) (i : ℕ) (m : Machine) (w : World σ) : Prop where
  fit : ∀ sid t N, w.1.1.named sid = some (t, N) → t.Fit bad
  counted : ∀ (a : rounds.At) j, w.1.1.drawn a.1.sid = none → w.2.counted a j = none
  stored : ∀ o, w.1.1.drawn o = none → m.stored o = none
  facts : Facts w.1.1.named i m
theorem Sound.reads (h : Sound bad i m w) {sid t L} (p : w.2.Passes bad (Place.at ⟨sid, t, none, L⟩)) : Reads (some sid) w.1.1 t := by
  rintro _ N ⟨⟩ nm d o e
  obtain ⟨j, hj, hon⟩ := fit_honest (h.fit _ _ _ nm) e
  obtain ⟨δ, -, p⟩ := p
  obtain ⟨x, c, -⟩ := p j (Finset.mem_filter.2 ⟨hj, hon⟩)
  exact nomatch (h.counted (Place.at ⟨sid, t, none, L⟩) j d).symm.trans c
/-- The two worlds agree on what the step reads. -/
structure Meets (D : Kind σ) (D' : Kind σ') (s : Option ℕ) (n : ℕ) (m m' : Machine) (w : World σ) (w' : World σ') : Prop where
  part : ∀ o, s = some o → part m' o = part m o
  old : ∀ sid t N o, s = some sid → w.1.1.named sid = some (t, N) → t.old = some o → Many.part m' o = Many.part m o
  run : m'.runs n = m.runs n
  prep : ∀ o, s = some o → PrepCell o w.1.1 w'.1.1
  board : ∀ o, s = some o → BoardCell o w.2 w'.2
  offer : w'.2.offer = w.2.offer
  leave : w'.2.leave = w.2.leave
  keys : KeysAgree D D' s (Reads s w.1.1) w w'
def Signs (i : ℕ) (x : Command τ ⊕ In) : Prop := ∃ r, x = .inl (.sign r) ∧ i ∈ r.signers
abbrev Stepped (D : Kind σ) (D' : Kind σ') (Q : Caps) (bad : ℕ → Prop) (i : ℕ) (s : Option ℕ) (n : ℕ) (m m' : Machine) (w : World σ) (w' : World σ')
    (V : Prop) (p p' : Machine.Result) : Prop :=
  Sim (fun r r' => Ends w.1.1.named i s n m m' V r.1 r'.1 ∧ InStep D D' s (Reads s w.1.1) w w' r.2 r'.2)
    (p.serve (host D Q bad i) w) (p'.serve (host D' Q bad i) w')
variable (e : Meets D D' s n m m' w w') {V : Prop}
include e
theorem Meets.twin {p p'} (t : Tw w.1.1.named i s (Reads s w.1.1) n m m' V p p') : Stepped D D' Q bad i s n m m' w w' V p p' :=
  t.serve (fun c z z' => host_step e.offer e.leave e.keys c z z') (.start e.prep e.board)
theorem Meets.both (f : Facts w.1.1.named i m) (h : ∀ ρ, m.runs n = some ρ → runSession ρ = s) : Both w.1.1.named i s n m m' m m' :=
  ⟨.refl, .refl, e.part, e.run, f, h⟩
theorem step_start (h : Sound bad i m w) (idle : m.runs n = none) (c : Command τ) (hs : session c = s)
    (fits : ∀ sid old, c = .other (.coin sid old) → home sid = old) :
    Stepped D D' Q bad i s n m m' w w' (Signs i (.inl c)) (m.start i n c) (m'.start i n c) := by
  have b := e.both h.facts fun ρ x => nomatch idle.symm.trans x
  have q {V} : Stepped D D' Q bad i s n m m' w w' V m.quiet m'.quiet := e.twin (.quiet b)
  have reads {sid t old x} (hs : s = some sid) (o : t.old = some old) (st : m.stored old = some x) : Reads s w.1.1 t :=
    fun _ _ _ _ _ o' e' d => by cases o.symm.trans e'; exact nomatch (h.stored _ d).symm.trans st
  unfold Machine.start
  split
  · cases hs
    exact e.twin (.fetch (fun _ _ _ _ _ _ => nofun) b (.quiet b) fun _ _ _ c => tw_keying c fun _ => by simp [Task.weight])
  · cases hs; exact e.twin (.quiet (b.set _ (fun _ x => by cases x; rfl) nofun))
  · rename_i hd c sid old S; cases hs
    by_cases nm : ∃ N, w.1.1.named sid = some (.reshare old hd S c, N)
    · obtain ⟨N, nm⟩ := nm
      have o := e.old _ _ _ _ rfl nm rfl
      rw [part_stored o]
      exact e.twin (.ite (fun ⟨x, st, _⟩ => .fetch (reads rfl rfl st) b (.quiet b) fun _ _ _ c => tw_keying c fun _ =>
        congrArg _ (part_sh (c.old o))) (.quiet b))
    · have nm' : ¬ ∃ N, w'.1.1.named sid = some (.reshare old hd S c, N) := by rwa [(e.prep _ rfl).named]
      unfold Stepped
      split_ifs <;> (try rw [fetch_fails nm]) <;> (try rw [fetch_fails nm']) <;> exact q
  · rename_i sid old; cases hs
    rw [part_stored (e.part _ rfl)]
    exact e.twin (.ite (fun _ => .ask _ (congrArg some (fits _ _ rfl).symm) fun _ _ => .ret ⟨rfl, b, by simp⟩) (.quiet b))
  · rename_i sid old S k; cases hs
    by_cases nm : ∃ t N, w.1.1.named sid = some (t, N) ∧ t.old = some old
    · obtain ⟨t, N, nm, ot⟩ := nm
      have o := e.old _ _ _ _ rfl nm ot
      rw [part_stored o]
      cases st : m.stored old with
      | none => exact q
      | some x => exact e.twin (.fetch (reads rfl rfl st) b (.quiet b) fun _ _ g c => tw_batch c ⟨g.1, rfl, g.2 rfl⟩ fun _ => part_sh (c.old o))
    · have no (h) : ¬ ∃ N, w.1.1.named sid = some (.batch old h S k, N) := fun ⟨N, x⟩ => nm ⟨_, N, x, rfl⟩
      have no' (h) : ¬ ∃ N, w'.1.1.named sid = some (.batch old h S k, N) := by rw [(e.prep _ rfl).named]; exact no h
      unfold Stepped
      cases m.stored old <;> cases m'.stored old <;> simp only [Option.elim] <;>
        (try rw [fetch_fails (no _)]) <;> (try rw [fetch_fails (no' _)]) <;> exact q
  · rename_i hd S msg sid a; cases hs
    have o := e.part _ rfl
    simp only [part_loaded o, part_spent o]
    refine e.twin (.ite (fun ⟨⟨x, l, _, hS⟩, _⟩ => tw_online (b.spend a) (fun t old f => ?_) fun _ => ⟨_, rfl, ?_⟩) (.quiet b))
    · obtain ⟨⟨N, nm⟩, ot, -⟩ := f; exact e.old _ _ _ _ rfl nm ot
    · exact hS ▸ (h.facts.1 _ _ l).2.2
  · cases hs; exact e.twin (.quiet (b.set _ (fun _ x => by cases x; rfl) nofun))
  · exact q
theorem step_message (h : Sound bad i m w) (hs : ∀ ρ, m.runs n = some ρ → runSession ρ = s) (y : In) :
    Stepped D D' Q bad i s n m m' w w' V (m.step i n (.inr y)) (m'.step i n (.inr y)) := by
  have b := e.both h.facts hs
  simp only [Machine.step, e.run]
  split
  · rename_i v; cases hs _ v; exact e.twin (tw_keying b nofun)
  · rename_i sid t hd l L v; cases hs _ v
    cases l
    swap; · exact e.twin (tw_join b)
    unfold Machine.join
    split
    · rename_i sd x _
      by_cases g : Reads (some sid) w.1.1 t
      · exact e.twin (.passes rfl b (tw_listing b g))
      · have no : ¬ w.2.Passes bad (Place.at ⟨sid, t, none, [.seed sd, x]⟩) := fun p => g (h.reads p)
        unfold Stepped
        rw [passes_fails no, passes_fails (((e.board _ rfl).passes rfl).not.2 no)]
        exact e.twin (Q := Q) (bad := bad) (.quiet b)
    · contradiction
    · exact e.twin (.quiet b)
  · rename_i v; cases hs _ v; exact e.twin (tw_batch b (h.facts.2 _ _ _ _ _ _ v) nofun)
  · rename_i v; cases hs _ v
    exact e.twin (tw_online b (fun t old ⟨⟨N, nm⟩, ot, _⟩ => e.old _ _ _ _ rfl nm ot) nofun)
  · exact e.twin (tw_gather b)
  · exact e.twin (.quiet b)
end Block.Many
