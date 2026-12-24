import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Blame.VerdictsTools

/-! # Verdicts: paths with no bad event, and single calls -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame.Verdict (leads_snoc leads_prefix leads_det stops_append calm_front calm_told)
open RobustTables.Blame (Quorum)
set_option linter.unusedSectionVars false
namespace Verdict
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {s : X.State} {F : X.Front} {O : Set Name} {u u' u'' : Sim J C} {α : Type}

/-- What grows along a path. -/
structure More (u u' : Sim J C) : Prop where
  count : u.count.2.2 ≤ u'.count.2.2
  note : u.note ⊆ u'.note
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ x v, u.chains.2 x = some v → u'.chains.2 x = some v
  key : u'.book.key = u.book.key
  signed : u.book.signed ⊆ u'.book.signed
  shown : u.book.shown ⊆ u'.book.shown
  said : ∀ j sm l v, u.log.said j sm l = some v → u'.log.said j sm l = some v
  fixed : ∀ k, u.oath.fixed = some k → u'.oath.fixed = some k
  known : ∀ k, u.track.known = some k → u'.track.known = some k
  offers : ∀ b o, u.track.offers b = some o → u'.track.offers b = some o
theorem More.of (h : Grows u u') : More u u' := ⟨h.count.2.2, h.note, h.table, h.vals, h.key, h.signed, h.shown, h.said, h.fixed, h.known, h.offers⟩
theorem More.refl (u : Sim J C) : More u u :=
  ⟨le_rfl, List.Subset.refl _, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ _ _ _ => id, fun _ => id, fun _ => id, fun _ _ => id⟩
theorem More.trans (h : More u u') (k : More u' u'') : More u u'' :=
  ⟨h.count.trans k.count, List.Subset.trans h.note k.note, fun z a e => k.table z a (h.table z a e), fun z a e => k.vals z a (h.vals z a e), k.key.trans h.key,
    List.Subset.trans h.signed k.signed, h.shown.trans k.shown, fun j sm l v e => k.said j sm l v (h.said j sm l v e), fun a e => k.fixed a (h.fixed a e),
    fun a e => k.known a (h.known a e), fun z a e => k.offers z a (h.offers z a e)⟩
theorem More.passes (h : More u u') {j m σ} (k : Blame.Passes u.book j m σ) : Blame.Passes u'.book j m σ :=
  ⟨by rw [h.key]; exact k.1, k.2.imp (fun e => h.shown e) fun e => h.signed e⟩
variable (U w key g s F O) in
/-- The invariant, with the holders at rest. -/
structure On (u : Sim J C) : Prop where
  up : Upheld U w key g u
  good : ¬ u.Bad
  calm : Calm s u.state
  front : u.front = F
  begun : ∀ n ∈ O, u.board.offers n ≠ none
theorem On.names (h : On U w key g s F O u) : F.names = u.state.1.names := h.front ▸ h.up.tracks.1.1
theorem offers_more (h : Upheld U w key g u) (h' : Upheld U w key g u') (m : More u u') {n} (e : u.board.offers n ≠ none) : u'.board.offers n = u.board.offers n := by
  have a : u.board.offers n = (u.track.offers n).map (·.1) := congrFun h.tracks.2.2 n
  have b : u'.board.offers n = (u'.track.offers n).map (·.1) := congrFun h'.tracks.2.2 n
  cases k : u.track.offers n with
  | none => exact (e (by rw [a, k]; rfl)).elim
  | some o => rw [a, b, k, m.offers n o k]
/-- A matter that stands in the record of the network stands on the board. -/
theorem On.stands (h : On U w key g s F O u) {src runs} (a : J.Y.Stands F src) (b : ∀ n ∈ runs, n ∈ O) : u.board.Stands src runs :=
  ⟨(show u.board.front = F from h.front) ▸ a, (h.up.first (h.front ▸ a.1)).2, fun n hn => h.begun n (b n hn)⟩
theorem world_more (h : On U w key g s F O u) (h' : On U w key g s F O u') (m : More u u') {src runs} (a : J.Y.Stands F src) (b : ∀ n ∈ runs, n ∈ O) :
    worldAt g u' src runs = worldAt g u src runs := by
  obtain ⟨f₁, f₂⟩ := h.up.first (h.front ▸ a.1)
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 f₁
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 f₂
  have e₁ : u'.oath.fixed = u.oath.fixed := (m.fixed k hk).trans hk.symm
  have e₂ : u'.board.known = u.board.known := (h'.up.tracks.2.1.trans (m.known y (h.up.tracks.2.1.symm.trans hy))).trans hy.symm
  have e₃ : u'.board.front = u.board.front := h'.front.trans h.front.symm
  have e₄ : (fun n => if n ∈ runs then (u'.board.offers n).map (·, (0 : J.R.Masks)) else none) = fun n => if n ∈ runs then (u.board.offers n).map (·, 0) else none :=
    funext fun n => by
      split_ifs with c
      · rw [offers_more h.up h'.up m (h.begun n (b n c))]
      · rfl
  simp only [worldAt, falseOf, streams, e₁, e₂, e₃, e₄]
theorem given_more (h : On U w key g s F O u) (h' : On U w key g s F O u') (m : More u u') {j c t σ} (k : Given g u j c t σ) : Given g u' j c t σ := by
  have e : u'.state.1 = u.state.1 := (calm_front h'.calm).trans (calm_front h.calm).symm
  exact ⟨k.leads, e ▸ k.goes, e ▸ k.length, e ▸ m.passes k.passes⟩
theorem said_calm {t : X.State} (h : Calm s t) (j) (c : J.Matter) : Said t j c ↔ Said s j c := by
  cases c with
  | inl c => exact calm_told h j c
  | inr _ => rfl
variable (U w Q key g) in
/-- A path on which no call ends in a bad state. -/
abbrev Runs' (c : J.Player C α) (u : Sim J C) (a : α) (u' : Sim J C) : Prop :=
  Path (fun x u r u' => Step U w Q key g x u r u' ∧ ¬ u'.Bad) c u a u'
variable (J C U ε) in
/-- The claims and premises that the proof uses. -/
structure Kit : Prop where
  (fine : X.Fine C U.1 ε) (ok : J.Ok C)
  (along : Along) (tells : Tells) (keeps : Keeps) (recorded : Recorded) (quorum : Quorum)
  (moves : OnMoves) (small : OnSmall) (prove : OnProve) (answer : OnAnswer)
variable (K : Kit J C U ε)
include K
theorem Kit.rec' {x r} (h : Step U w Q key g x u r u') : u'.count = u.count + deedFee x ∧ (u.Bad → u'.Bad) :=
  let k := K.recorded p X J C U w Q ε key g K.fine K.ok x u r u' h; ⟨k.1, k.2.1⟩
theorem Kit.runs {c : J.Player C α} {a} (h : Acts U w Q key g c u a u') (n : ¬ u'.Bad) : Runs' U w Q key g c u a u' := by
  induction c generalizing u with
  | ret _ => exact h
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨r, v, h1, h2⟩ := h
    exact ⟨r, v, ⟨h1, fun b => n (Path.keeps (I := Sim.Bad) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ e i => ⟨(K.rec' e).2 i, trivial⟩) h2 b).1⟩, ih r h2⟩
/-- One call that leaves the holders and the named points as they are. -/
theorem Kit.step {x r} (h : Step U w Q key g x u r u' ∧ ¬ u'.Bad) (i : On U w key g s F O u) (fair : Fair u x) (e : u'.state = u.state) (e' : u'.front = u.front) :
    On U w key g s F O u' ∧ More u u' := by
  have k := K.keeps p X J C U w Q ε key g K.fine K.ok x u r u' trivial i.up fair h.1
  have up := k.2.resolve_left h.2
  exact ⟨⟨up, h.2, e ▸ i.calm, e'.trans i.front, fun n hn => by rw [offers_more i.up up (.of k.1) (i.begun n hn)]; exact i.begun n hn⟩, .of k.1⟩
/-- The cheaters act. -/
theorem Kit.tell {Z : J.Cheats C} {x} {N : J.Net Z.σ} {r} (h : Runs' U w Q key g (Knit.tell Z x N) u r u') (i : On U w key g s F O u) (e : N.front = F) (e' : N.begun = O)
    (named : ∀ y, F.names (some y) ≠ none → y ∈ N.fixed) : On U w key g s F O u' ∧ More u u' ∧ ∃ o T, r.2 = { N with own := o, asked := T } := by
  have good : ¬ u'.Bad := (Path.keeps (I := fun u : Sim J C => ¬ u.Bad) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ e _ => ⟨e.2, trivial⟩) h i.good).1
  have safe := (K.tells p X J C Z x N s fun _ => False).mono (ok' := Fitting N.fixed O s u.front fun _ => False)
    (fun x h => by rw [i.front, ← e, ← e']; exact h.1) fun _ => id
  obtain ⟨a, b, c, d, f⟩ := (K.along p X J C U w Q ε key g K.fine K.ok _ _ _ _ _ _ _ u r u' safe i.up i.calm (i.front ▸ named) i.begun
    (h.mono fun _ _ _ _ k => k.1)).resolve_left good
  exact ⟨⟨b, good, d, f.trans i.front, fun n hn => by rw [offers_more i.up b (.of c) (i.begun n hn)]; exact i.begun n hn⟩, .of c, a⟩
/-- A call of a further oracle. -/
theorem Kit.ask {z : J.More C} {r} (hz : ∀ l e k, z ≠ .pad l e k) (h : Runs' U w Q key g (Knit.does (.ask z)) u r u') (i : On U w key g s F O u)
    (fair : Fair u (.inr (.ask z))) : On U w key g s F O u' ∧ More u u' ∧ r = more g z ∧ u'.note = Knitting.noted z r u.note ∧ Step U w Q key g (.inr (.ask z)) u r u' := by
  have h := path_call.1 h
  obtain ⟨a, b, c⟩ := (K.small p X J C U w Q ε key g K.fine K.ok u u').1 z r hz h.1
  obtain ⟨d, e⟩ := K.step h i fair (congrArg (·.1.1.1) b.2.2.2) (congrArg (·.1.1.front) b.1)
  exact ⟨d, e, a, c, h.1⟩
theorem Kit.keys {r} (h : Runs' U w Q key g (Knit.does .keys) u r u') (i : On U w key g s F O u) :
    On U w key g s F O u' ∧ More u u' ∧ (r = fun j => (u.book.key j).1) ∧ u.count.2.2 + 1 ≤ u'.count.2.2 := by
  have h := path_call.1 h
  obtain ⟨a, b⟩ := (K.small p X J C U w Q ε key g K.fine K.ok u u').2.2.2.1 r h.1
  obtain ⟨d, e⟩ := K.step h i trivial (congrArg (·.2.2.2.2.1.1.1) b) (congrArg (·.1.1.1.front) b)
  exact ⟨d, e, a, by rw [(K.rec' h.1).1]; exact le_rfl⟩
/-- A move that reads a public oracle. -/
theorem Kit.move {x : X.Move} {v : x.Reply} (hx : Passed (.inr x)) (fair : Fair u (.inr (.move (.inl x))))
    (still : ∀ a t, Plays C U.1 Q key (low g) (Firm.play x) u.state a t → a = v ∧ t = u.state) {r}
    (h : Step U w Q key g (.inr (.move (.inl x))) u r u' ∧ ¬ u'.Bad) (i : On U w key g s F O u) : On U w key g s F O u' ∧ More u u' ∧ r = some v := by
  obtain ⟨e, -, a, rfl, m⟩ := ((K.moves p X J C U w Q ε key g K.fine K.ok u u' i.up).2.1 x r h.1).2.2.2.2 hx
  obtain ⟨rfl, e'⟩ := still a _ (path_call.2 m)
  obtain ⟨d, f⟩ := K.step h i fair e' e
  exact ⟨d, f, rfl⟩
/-- The coordinator forms the statement. -/
theorem Kit.statement {F' j c r} (h : Runs' U w Q key g (passed (Ledger.statement (Y := J.Y) (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) F' j c)) u r u')
    (i : On U w key g s F O u) : On U w key g s F O u' ∧ More u u' ∧ r = some (Sworn.statementOf J.Y (low g) F' j c) := by
  rcases c with (⟨a, k, z, y⟩ | _) | ⟨v, n, c, z, y⟩ | ⟨d, mine, ψ⟩
  · obtain ⟨r, v, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .ask (.blend a k z)) ⟨⟨id, nofun⟩, nofun, nofun⟩ trivial (fun _ _ e => plays_ask.1 e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i, .refl _, rfl⟩
  · obtain ⟨r, _, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .late (.ask (.lanes v n z))) ⟨⟨id, nofun⟩, nofun, nofun⟩ trivial (fun _ _ e => plays_asked e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
  · obtain ⟨r, _, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .late (.ask (.weights d))) ⟨⟨id, nofun⟩, nofun, nofun⟩ trivial (fun _ _ e => plays_asked e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
theorem Kit.claimed {F' j c r} (h : Runs' U w Q key g (claimed F' j c) u r u') (i : On U w key g s F O u) :
    On U w key g s F O u' ∧ More u u' ∧ r = claimOf (low g) F' j c := by
  cases c with
  | inl c =>
    obtain ⟨_, h₁, rfl⟩ := path_map.1 h
    obtain ⟨a, b, rfl⟩ := K.statement h₁ i
    exact ⟨a, b, rfl⟩
  | inr y => obtain ⟨rfl, rfl⟩ := h; exact ⟨i, .refl _, rfl⟩
/-- The coordinator forms the chain from the parts `m`. On the parts of a chain that meets no node it gets this chain again. -/
theorem Kit.talk {S : J.toJoint.Statement} {m : List (J.accounting C).Part} {x st} (n : ℕ) {d t r}
    (h : Runs' U w Q key g (Checks.talk (G := (J.accounting C).toChecks) S (fun r g e => Knit.does (.ask (.step r g e))) (fun t => pure (m.getD t.length 0)) n d t) u r u')
    (i : On U w key g s F O u) (l : Leads u.chains.1 x st d t) : On U w key g s F O u' ∧ More u u' ∧
      (∀ t' ∈ r, (∃ d', Leads u'.chains.1 x st d' t') ∧ t'.length = t.length + n) ∧
      ∀ rest d', rest.length = n → m = (t ++ rest).map (·.1) → Leads (full g) x st d' (t ++ rest) →
        ¬ Checks.Stops (G := (J.accounting C).toChecks) S (t ++ rest) → r = some (t ++ rest) := by
  induction n generalizing d t u with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨i, .refl _, fun t' e => ?_, fun rest _ e _ _ _ => by rw [List.length_eq_zero_iff.1 e, List.append_nil]⟩
    cases e; exact ⟨⟨d, l⟩, rfl⟩
  | succ n ih =>
    simp only [Checks.talk, pure_bind, path_bind] at h
    obtain ⟨a, v, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl, -, a₃⟩ := K.ask (z := .step (t.length + 1) d (m.getD t.length 0)) nofun h1 i trivial
    have cell : v.chains.1 (.step (t.length + 1) d (m.getD t.length 0)) = some (more g (.step (t.length + 1) d (m.getD t.length 0))) := by
      have e := (K.recorded p X J C U w Q ε key g K.fine K.ok _ u _ v a₃).2.2.2.2
      have b : v.chains.1 (.step (t.length + 1) d (m.getD t.length 0)) ≠ none := by
        rw [e]; dsimp only; rw [update_self]; cases u.chains.1 _ <;> simp [full]
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
      exact hy.trans (a₁.up.table _ _ hy).symm
    have next (rest d') (e : rest.length = n + 1) (em : m = (t ++ rest).map (·.1)) (c : Leads (full g) x st d' (t ++ rest)) :
        ∃ rest', rest'.length = n ∧ t ++ rest = t ++ [(m.getD t.length 0, (more g (.step (t.length + 1) d (m.getD t.length 0))).2)] ++ rest' := by
      obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one e
      have ey : m.getD t.length 0 = y.1 := by simp [em]
      obtain ⟨d₁, c₁⟩ := leads_prefix (l := t ++ [(y.1, y.2)]) (rest := rest) (by simpa using c)
      obtain ⟨d₂, c₂, c₃⟩ := leads_snoc c₁
      obtain rfl := leads_det c₂ (l.mono i.up.table)
      refine ⟨rest, by simpa using e, ?_⟩
      rw [ey, Option.some.inj c₃]; simp
    rcases path_ite.1 h2 with ⟨stop, rfl, rfl⟩ | ⟨-, h2⟩
    · refine ⟨a₁, a₂, nofun, fun rest d' e em c no => ?_⟩
      obtain ⟨rest', -, k⟩ := next rest d' e em c
      exact (no (k ▸ stops_append stop)).elim
    · obtain ⟨b₁, b₂, b₃, b₄⟩ := ih h2 a₁ (.step (l.mono a₂.table) cell)
      refine ⟨b₁, a₂.trans b₂, fun t' e => ⟨(b₃ t' e).1, by rw [(b₃ t' e).2]; simp; omega⟩, fun rest d' e em c no => ?_⟩
      obtain ⟨rest', e', k⟩ := next rest d' e em c
      rw [k] at em c no ⊢
      exact b₄ rest' d' e' em c no

end Verdict

end RobustTables.Passes.Onward
