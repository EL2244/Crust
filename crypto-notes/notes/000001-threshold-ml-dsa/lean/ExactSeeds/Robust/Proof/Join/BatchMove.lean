import ExactSeeds.Robust.Proof.Join.BatchBase
/-! # What calls of the batches keep -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
/-- How calls on one run, or on none, move the world with true values. -/
structure Moved (run : Option (J.E.H × ℕ)) (d d' : J.Desk h) : Prop where
  records : ∀ rid, (d'.state.1.records rid).map (fun B => (B.x, B.req, B.priv, B.car)) =
    (d.state.1.records rid).map fun B => (B.x, B.req, B.priv, B.car)
  held : ∀ rid y, d.state.2 rid = some y → d'.state.2 rid = some y
  first : ∀ rid B B', d.state.1.records rid = some B → d'.state.1.records rid = some B' → B'.first = B.first ∨
    (B.first = none ∧ ∃ i n r out, run = some (i, n) ∧ d.state.1.stand i n = .going rid r ∧ d'.state.1.stand i n = .passed out)
  others : ∀ j n, run ≠ some (j, n) → d'.state.1.stand j n = d.state.1.stand j n
  runs : ∀ j n rid, RunsOn d j n rid → RunsOn d' j n rid

variable {run : Option (J.E.H × ℕ)} {d d' d'' : J.Desk h}
theorem Moved.refl (run) (d : J.Desk h) : Moved run d d :=
  ⟨fun _ => rfl, fun _ _ e => e, fun _ _ _ e e' => .inl (by rw [e] at e'; cases e'; rfl), fun _ _ _ => rfl, fun _ _ _ e => e⟩
theorem moves_moved {c : J.extra.Call} (m : Moves c d d') : Moved (runOf c) d d' :=
  ⟨m.records, m.held, fun rid B B' e e' => (m.first rid B B' e e').imp id fun ⟨z, i, n, _, r, out, hc, g, p⟩ =>
    ⟨z, i, n, r, out, by rw [hc]; rfl, g, p⟩, m.others, m.runs⟩
theorem Moved.fore (m : Moved run d d') {rid B} (e : d.state.1.records rid = some B) :
    ∃ B', d'.state.1.records rid = some B' ∧ B'.x = B.x ∧ B'.req = B.req ∧ B'.priv = B.priv := by
  have := m.records rid
  rw [e] at this
  obtain ⟨B', e', q⟩ := Option.map_eq_some_iff.1 this
  simp only [Prod.mk.injEq] at q
  exact ⟨B', e', q.1, q.2.1, q.2.2.1⟩
theorem Moved.back (m : Moved run d d') {rid B'} (e : d'.state.1.records rid = some B') :
    ∃ B, d.state.1.records rid = some B ∧ B'.x = B.x ∧ B'.req = B.req ∧ B'.priv = B.priv := by
  have := (m.records rid).symm
  rw [e] at this
  obtain ⟨B, e', q⟩ := Option.map_eq_some_iff.1 this
  simp only [Prod.mk.injEq] at q
  exact ⟨B, e', q.1.symm, q.2.1.symm, q.2.2.1.symm⟩
theorem Moved.quiet (m : Moved run d d') (m' : Moved none d' d'') : Moved run d d'' := by
  refine ⟨fun rid => (m'.records rid).trans (m.records rid), fun rid y e => m'.held _ _ (m.held _ _ e), fun rid B B'' e e'' => ?_,
    fun j n hn => (m'.others j n (by simp)).trans (m.others j n hn), fun j n rid e => m'.runs _ _ _ (m.runs _ _ _ e)⟩
  obtain ⟨B', e', -⟩ := m.fore e
  have h2 : B''.first = B'.first := (m'.first rid B' B'' e' e'').elim id fun ⟨_, _, _, _, _, q, _⟩ => by cases q
  rw [h2]
  exact (m.first rid B B' e e').imp id fun ⟨z, i, n, r, out, q, g, p⟩ => ⟨z, i, n, r, out, q, g, (m'.others i n (by simp)).trans p⟩
theorem Moved.passedOn (m : Moved run d d') {j rid o} (p : PassedOn d j rid o) : PassedOn d' j rid o := by
  obtain ⟨B, held, y, e, hv, hf, ho⟩ := p
  obtain ⟨B', e', -, q, -⟩ := m.fore e
  have hf' : B'.first = B.first := (m.first rid B B' e e').elim id fun z => by rw [hf] at z; cases z.1
  refine ⟨B', held, y, e', by rw [q]; exact m.held _ _ hv, hf'.trans hf, ?_⟩
  simp only [valueOf, q] at ho ⊢
  exact ho

/-- Views read the requests, and the last digests that stand. -/
theorem seens_keep {φ} {m m' : G.Mem noRule} {r x} {y y' : G.Seen} (z : Seens φ m r x y y') (e : m'.reqs = m.reqs)
    (g : ∀ b, m.digest b ≠ none → m'.digest b = m.digest b) : Seens φ m' r x y y' :=
  ⟨z.same, ⟨z.own.1, by rw [z.own.2.1]; simp only [Engine.Mem.tag, g _ z.own.2.2.2], by rw [e]; exact z.own.2.2.1,
    by rw [g _ z.own.2.2.2]; exact z.own.2.2.2⟩, z.names, z.gate⟩
theorem sights_keep {φ} {m m' : G.Mem noRule} {u u' : G.Sight} (z : Sights φ m u u') (e : m'.reqs = m.reqs)
    (g : ∀ b, m.digest b ≠ none → m'.digest b = m.digest b) : Sights φ m' u u' :=
  ⟨z.task, z.same, z.seen, fun r l e₁ a x e₂ => seens_keep (z.run r l e₁ a x e₂) e g,
    fun l e₁ a y e₂ => seens_keep (z.audit l e₁ a y e₂) e g⟩
/-- The relation between the open views of a party in the two games. -/
abbrev Views (φ : ℕ → ℕ) (m : G.Mem noRule) : List (Option G.Sight) → List (Option G.Sight) → Prop :=
  List.Forall₂ fun u u' => match u, u' with
    | some u, some u' => Sights φ m u u'
    | none, none => True
    | _, _ => False
/-- The relation between the attempts that a party has closed for an audit in the two games. -/
abbrev Closes (φ : ℕ → ℕ) (m : G.Mem noRule) : List (Refusal Γ × G.Dg × G.Seen) → List (Refusal Γ × G.Dg × G.Seen) → Prop :=
  List.Forall₂ fun y y' => y'.1 = onRefusal φ y.1 ∧ y'.2.1 = y.2.1 ∧ Seens φ m y.1.req y.1.name y.2.2 y'.2.2
theorem views_keep {φ} {m m' : G.Mem noRule} {l l'} (z : Views φ m l l') (e : m'.reqs = m.reqs)
    (g : ∀ b, m.digest b ≠ none → m'.digest b = m.digest b) : Views φ m' l l' := z.imp fun
  | some _, some _, w => sights_keep w e g
  | none, none, _ => trivial
theorem closes_keep {φ} {m m' : G.Mem noRule} {l l'} (z : Closes φ m l l') (e : m'.reqs = m.reqs)
    (g : ∀ b, m.digest b ≠ none → m'.digest b = m.digest b) : Closes φ m' l l' := z.imp fun _ _ w => ⟨w.1, w.2.1, seens_keep w.2.2 e g⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

/-- The requests of ideal batches stand. -/
def SameReqs (x x' : Ideal J h) : Prop := ∀ b : ℕ, (x'.2.1.batches[b]?).map (·.req) = (x.2.1.batches[b]?).map (·.req)
theorem still_reqs {x x' : Ideal J h} (st : Still x x') : SameReqs x x' := fun b => by
  have := congrArg (fun l => (l[b]?).map Prod.fst) st.state.2.2.2.2
  simpa [Option.map_map, Function.comp_def] using this
theorem still_refl (x : Ideal J h) : Still x x := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem still_trans {x x' x'' : Ideal J h} (z : Still x x') (z' : Still x' x'') : Still x x'' :=
  ⟨⟨z'.mem.1.trans z.mem.1, z'.mem.2.1.trans z.mem.2.1, z'.mem.2.2.1.trans z.mem.2.2.1, z'.mem.2.2.2.1.trans z.mem.2.2.2.1,
    z'.mem.2.2.2.2.trans z.mem.2.2.2.2⟩, z'.state.1.trans z.state.1, z'.state.2.1.trans z.state.2.1, z'.state.2.2.1.trans z.state.2.2.1,
    z'.state.2.2.2.1.trans z.state.2.2.2.1, z'.state.2.2.2.2.trans z.state.2.2.2.2⟩
theorem SameReqs.fore {x x' : Ideal J h} (e : SameReqs x x') {b : ℕ} {T} (hT : x.2.1.batches[b]? = some T) :
    ∃ T' ∈ x'.2.1.batches[b]?, T'.req = T.req := by
  have := e b
  rw [hT] at this
  exact Option.map_eq_some_iff.1 this
theorem SameReqs.back {x x' : Ideal J h} (e : SameReqs x x') {b : ℕ} {T'} (hT : x'.2.1.batches[b]? = some T') :
    ∃ T ∈ x.2.1.batches[b]?, T.req = T'.req := by
  have := (e b).symm
  rw [hT] at this
  exact Option.map_eq_some_iff.1 this

theorem number_congr {A : Mat} {k k' : Clerk J h A} {i : G.H} (hb : k'.books i = k.books i) (hn : k'.names = k.names) :
    k'.number i = k.number i := by
  funext n; simp only [Clerk.number, hb, hn]
/-- The ideal game holds the requests of a party. -/
theorem stands {d : (J a.2).Desk (h a.2)} {k : Clerk J h a.2} {x x' : Ideal J h} {i : G.H} {p : (J a.2).Party} (hb : Beside d k x i p)
    (e : SameReqs x x') : Stands (k.number i) (p.books.map (·.req)) x'.2.1 := fun b q eq => by
  obtain ⟨A, eA, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans eq)
  obtain ⟨-, -, ⟨V, eV, z⟩, -⟩ := hb.record b A eA
  obtain ⟨V', eV', z'⟩ := e.fore eV
  refine ⟨⟨V', eV', z'.trans z⟩, fun y hy => ?_⟩
  obtain ⟨y1, y2⟩ := (hb.usable.carried b A eA).2 y hy
  exact ⟨(eq_or_ne y.1.1 b).elim le_of_eq fun z => (y1 z).1.le, (eq_or_ne y.2.1 b).elim le_of_eq fun z => (y2 z).1.le⟩

theorem beside_move {run} {d d' : (J a.2).Desk (h a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h} {i : G.H}
    {p : (J a.2).Party} (hb : Beside d k x i p) (m : Moved run d d') (σ : ℕ) (h1 : k'.books i = k.books i)
    (h2 : k'.names = k.names) (h3 : k'.waits i = k.waits i ∧ k'.notes i = k.notes i) (h4 : x'.2.1.party i = x.2.1.party i)
    (h5 : (∀ au, x'.1.tasks au i = x.1.tasks au i) ∧ x'.1.ended i = x.1.ended i)
    (h6 : SameReqs x x') (h7 : k'.salts i = σ ∧ d'.state.1.count ((J a.2).holder i) = σ)
    (h8 : ∀ n o, d'.state.1.stand ((J a.2).holder i) n = .passed o → d.state.1.stand ((J a.2).holder i) n = .passed o) :
    Beside d' k' x' i { p with salts := σ } := by
  have hn := number_congr h1 h2
  refine ⟨h7, by rw [h3.1]; exact hb.waits, by rw [h1]; exact hb.books, h3.2.trans hb.notes, fun n B e => ?_, fun rid R e hp => ?_,
    by rw [hn, h4]; exact hb.minds, fun au => by rw [hn, h5.1]; exact hb.tasks au, by rw [hn, h5.2]; exact hb.ended, { hb.usable with }⟩
  · obtain ⟨c1, ⟨R, eR, c2, c3⟩, ⟨T, eT, c4⟩, c5, c6, c7, c8⟩ := hb.record n B e
    obtain ⟨R', eR', q1, -, q3⟩ := m.fore eR
    obtain ⟨T', eT', q4⟩ := h6.fore eT
    rw [hn]
    exact ⟨c1, ⟨R', eR', q1.trans c2, by rw [q3]; exact c3⟩, ⟨T', eT', q4.trans c4⟩, m.runs _ _ _ c5,
      fun o ho => m.passedOn (c6 o ho), fun hj o ho => c7 hj o (h8 _ _ ho), c8⟩
  · obtain ⟨R₀, e₀, -, -, q⟩ := m.back e
    exact hb.joined rid R₀ e₀ (by rw [← q]; exact hp)

theorem room_move {run} {w w' : (J a.2).Inner' (h a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h} (r : Room cap w k x)
    (m : Moved run w.desk w'.desk) (h2 : k'.names = k.names) (st : Still x x') : Room cap w' k' x' := by
  have joined {B B' : (J a.2).E.Record} (q2 : B'.req = B.req) (q3 : B'.priv = B.priv) (hj : B'.Joined) : B.Joined := by
    simpa only [SeedEngine.Setting.Record.Joined, q2, q3] using hj
  refine ⟨fun rid B' T' e hj eT => ?_, fun F hF => ?_⟩
  · obtain ⟨B, e₀, q1, q2, q3⟩ := m.back e
    obtain ⟨T, eT₀, q⟩ := (still_reqs st).back eT
    rw [h2, q1] at eT₀
    rw [h2, q1, st.state.1, ← q]
    exact r.joined rid B T e₀ (joined q2 q3 hj) eT₀
  · refine le_of_eq_of_le (sum_congr rfl fun b _ => ?_) (r.cap F fun b hb => ?_)
    · have := still_reqs st b
      cases e : x.2.1.batches[b]? <;> cases e' : x'.2.1.batches[b]? <;> simp_all
    · obtain ⟨rid, B', e, hj, q⟩ := hF b hb
      obtain ⟨B, e₀, q1, q2, q3⟩ := m.back e
      exact ⟨rid, B, e₀, joined q2 q3 hj, by rw [← q1, ← h2]; exact q⟩

/-- A call of the batches that makes nobody ready keeps the relation. Salts may be drawn. -/
theorem rel_quiet {run} {q : Quiet (J a.2)} {T : Tapes (J a.2)} {T' : Tape G} {w w' : (J a.2).Inner' (h a.2) × Flags (J a.2)}
    {k k' : Clerk J h a.2} {x x' : Ideal J h} (r : Rel H s (q, T, w) (k, x, T', ())) (tidy : Tidy w'.1 w'.2) (m : Moved run w.1.desk w'.1.desk)
    (desks : Desks w'.1 k' x') (still : Still x x') (σ : G.H → ℕ) (hk : k' = { k with inner := k'.inner, salts := σ })
    (hσ : ∀ i, w'.1.desk.state.1.count ((J a.2).holder i) = σ i)
    (none : ∀ j n o, w'.1.desk.state.1.stand j n = .passed o → w.1.desk.state.1.stand j n = .passed o) :
    Rel H s ({ q with st := { q.st with party := fun i => { q.st.party i with salts := σ i } } }, T, w') (k', x', T', ()) := by
  have e1 : k'.names = k.names := by rw [hk]
  refine ⟨by rw [hk]; exact r.tape, tidy, desks, by rw [hk]; exact r.known, by rw [hk]; exact r.said,
    ⟨still.state.2.2.2.1.trans r.tally.1, by rw [hk]; exact r.tally.2⟩, fun i => beside_move (r.party i) m (σ i) (by rw [hk]) e1
    ⟨by rw [hk], by rw [hk]⟩ (congrFun still.state.1 i) ⟨fun au => by rw [still.mem.2.2.2.1], congrFun still.mem.2.2.2.2 i⟩
    (still_reqs still) ⟨by rw [hk], hσ i⟩ fun n o => none _ n o,
    fun l c y hy => ?_, fun rid B' g y e hf => ?_, r.closed, fun i au => ⟨(r.walked i au).1, ?_⟩, fun z hz => ?_, fun z hz => ?_,
    fun i => ⟨(r.shut i).1, by rw [show x'.1.ended = x.1.ended from still.mem.2.2.2.2]; exact (r.shut i).2⟩⟩
  · exact (congrFun (congrFun (congrFun still.mem.1 l) c) y).trans (r.key l c y hy)
  · obtain ⟨B, e₀, q1, -⟩ := m.back e
    have : B'.first = B.first := (m.first rid B B' e₀ e).elim id fun ⟨_, i, n, _, o, _, g, p⟩ => by
      rw [none i n o p] at g; cases g
    dsimp only
    rw [e1, q1, still.mem.1, still.mem.2.2.1]
    exact r.named rid B g y e₀ (this ▸ hf)
  · dsimp only; rw [still.mem.2.2.2.1]; exact (r.walked i au).2
  · exact r.signed z (still.state.2.1 ▸ hz)
  · exact r.given z (still.state.2.2.1 ▸ hz)
/-- The relation reads the tables of the oracles of runs and accounts in one place. -/
theorem rel_tape {q : Quiet (J a.2)} {T T₁ : Tapes (J a.2)} {T' T₁' : Tape G} {w} {k : Clerk J h a.2} {x : Ideal J h}
    (r : Rel H s (q, T, w) (k, x, T', ())) {t} (e : T₁' = fun z => T₁ (.inl z)) (e' : t = fun z => T₁ (.inr z)) :
    Rel H s (q, T₁, w) ({ k with table := t }, x, T₁', ()) :=
  { r with tape := ⟨e, e'⟩, desks := { r.desks with }, party := fun i => { r.party i with } }
end ExactSeeds.Robust.Join.Proof.Batching
