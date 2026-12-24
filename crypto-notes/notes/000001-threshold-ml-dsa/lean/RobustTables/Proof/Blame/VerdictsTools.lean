import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Sound.Small

/-! # Verdicts: paths with no bad event, and single calls -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Verdict

section General
variable {Z σ α : Type} {V : Z → Type} {step : (x : Z) → σ → V x → σ → Prop} {s t : σ}
/-- A loop over all parties, with facts that stay and a measure that grows. -/
theorem path_each_grow {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} {I : σ → Prop} {L : σ → σ → Prop} (refl : ∀ s, L s s)
    (trans : ∀ s t u, L s t → L t u → L s u) {P : Fin n → α → σ → Prop} {μ : σ → ℕ} {w : Fin n → ℕ} (mono : ∀ i a s t, P i a s → L s t → P i a t)
    (h : ∀ i s a t, I s → Path step (f i) s a t → I t ∧ L s t ∧ P i a t ∧ μ s + w i ≤ μ t) (hx : Path step (each n f) s v t) (i : I s) :
    I t ∧ L s t ∧ (∀ i, P i (v i) t) ∧ μ s + ∑ i, w i ≤ μ t := by
  induction n generalizing s with
  | zero => obtain ⟨-, rfl⟩ := hx; exact ⟨i, refl _, fun i => i.elim0, by simp⟩
  | succ n ih =>
    simp only [each_succ, path_bind, path_pure] at hx
    obtain ⟨a, u, h1, x, u', h2, rfl, rfl⟩ := hx
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h 0 s a u i h1
    obtain ⟨b₁, b₂, b₃, b₄⟩ := ih (P := fun i => P i.succ) (w := fun i => w i.succ) (fun i => mono i.succ) (fun i => h i.succ) h2 a₁
    exact ⟨b₁, trans _ _ _ a₂ b₂, Fin.cases (mono _ _ _ _ a₃ b₂) b₃, by rw [Fin.sum_univ_succ]; omega⟩
variable {Name Dg Str Coins : Type} {T : Tb Name Dg Str Coins} {x : Name} {g₀ d d' : Dg} {l : List (Str × Coins)}
theorem leads_snoc {e c} (h : Leads T x g₀ d (l ++ [(e, c)])) : ∃ d', Leads T x g₀ d' l ∧ T (.step (l.length + 1) d' e) = some (d, c) := by
  generalize k : l ++ [(e, c)] = m at h
  cases h with
  | base => simp at k
  | step a b =>
    obtain ⟨rfl, k'⟩ := List.append_inj' k rfl
    cases k'
    exact ⟨_, a, b⟩
theorem leads_prefix {rest : List (Str × Coins)} (h : Leads T x g₀ d (l ++ rest)) : ∃ d', Leads T x g₀ d' l := by
  induction rest using List.reverseRecOn generalizing d with
  | nil => exact ⟨d, by simpa using h⟩
  | append_singleton rest y ih =>
    rw [← List.append_assoc] at h
    obtain ⟨d', a, -⟩ := leads_snoc (e := y.1) (c := y.2) h
    exact ih a
theorem leads_det (h : Leads T x g₀ d l) (h' : Leads T x g₀ d' l) : d = d' := by
  induction h generalizing d' with
  | base => exact (h'.nil rfl).symm
  | step _ b ih =>
    obtain ⟨d₁, a', b'⟩ := leads_snoc h'
    rw [← ih a', b] at b'
    exact (Prod.mk.inj (Option.some.inj b')).1
theorem stops_append {G : Checks} {S : G.Statement} {t rest : G.Talk} (h : Checks.Stops S t) : Checks.Stops S (t ++ rest) := by
  obtain ⟨c, n, a, b, e⟩ := h
  refine ⟨c, n, a, by simp; omega, ?_⟩
  rwa [Checks.coin, List.getElem?_append_left b]
end General

/-! ## States -/
theorem calm_eq {s t : X.State} (h : Calm s t) : ∃ T a b, t = (s.1, { s.2.1 with signed := a, opened := b }, { s.2.2 with shifts := T }) := by
  obtain ⟨T, e⟩ := h
  obtain ⟨F, ⟨core, a₁, a₂, a₃, a₄, a₅⟩, V⟩ := t
  obtain ⟨F', ⟨core', b₁, b₂, b₃, b₄, b₅⟩, V'⟩ := s
  simp only [bare, Prod.mk.injEq, Held.mk.injEq] at e
  obtain ⟨rfl, ⟨rfl, rfl, rfl, -, -, rfl⟩, rfl⟩ := e
  exact ⟨T, a₃, a₄, rfl⟩
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {s t : X.State} {F : X.Front} {u u' u'' : Sim Y C} {α : Type}
theorem calm_front (h : Calm s t) : t.1 = s.1 := by obtain ⟨_, _, _, rfl⟩ := calm_eq h; rfl
theorem calm_told (h : Calm s t) (j c) : Sworn.Told t j c ↔ Sworn.Told s j c := by obtain ⟨_, _, _, rfl⟩ := calm_eq h; cases c <;> rfl
theorem calm_laid (h : Calm s t) (l) : Laid t.2.1.desk l ↔ Laid s.2.1.desk l := by obtain ⟨_, _, _, rfl⟩ := calm_eq h; rfl
theorem calm_true (h : Calm s t) (a : X.Fixed) (j c) : True' C' key a t j c ↔ True' C' key a s j c := by
  obtain ⟨_, _, _, rfl⟩ := calm_eq h; rcases c with (_ | _) | _ | _ <;> rfl
theorem statement_congr {F' : X.Front} (e : F'.names = F.names) (a j c) : statementOf Y a F' j c = statementOf Y a F j c := by
  rcases c with (_ | _) | _ | _ <;> simp only [statementOf, Front.at', e]
/-- What grows along a path. -/
structure More (u u' : Sim Y C) : Prop where
  count : u.count.2.2 ≤ u'.count.2.2
  note : u.note ⊆ u'.note
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ x v, u.chains.2 x = some v → u'.chains.2 x = some v
  key : u'.book.key = u.book.key
  signed : u.book.signed ⊆ u'.book.signed
  shown : u.book.shown ⊆ u'.book.shown
  said : ∀ j sm l v, u.log.said j sm l = some v → u'.log.said j sm l = some v
theorem More.of (h : Grows u u') : More u u' := ⟨h.count.2.2, h.note, h.table, h.vals, h.key, h.signed, h.shown, h.said⟩
theorem More.refl (u : Sim Y C) : More u u := .of (Grows.refl u)
theorem More.trans (h : More u u') (k : More u' u'') : More u u'' :=
  ⟨h.count.trans k.count, List.Subset.trans h.note k.note, fun z a e => k.table z a (h.table z a e), fun z a e => k.vals z a (h.vals z a e), k.key.trans h.key,
    List.Subset.trans h.signed k.signed, h.shown.trans k.shown, fun j sm l v e => k.said j sm l v (h.said j sm l v e)⟩
theorem More.passes (h : More u u') {j m σ} (k : Passes u.book j m σ) : Passes u'.book j m σ :=
  ⟨by rw [h.key]; exact k.1, k.2.imp (fun e => h.shown e) fun e => h.signed e⟩
variable (C' key g s F) in
/-- The invariant, with the holders at rest. -/
structure On (u : Sim Y C) : Prop where
  up : Upheld C' key g u
  good : ¬ u.Bad
  calm : Calm s u.state
  front : u.front = F
theorem On.names (h : On C' key g s F u) : F.names = u.state.1.names := h.front ▸ h.up.tracks.1
theorem given_more (h : On C' key g s F u) (h' : On C' key g s F u') (m : More u u') {j c t σ} (k : Given g u j c t σ) : Given g u' j c t σ := by
  have e : u'.state.1 = u.state.1 := (calm_front h'.calm).trans (calm_front h.calm).symm
  exact ⟨k.leads, e ▸ k.goes, e ▸ k.length, e ▸ m.passes k.passes⟩
variable (C' Q key g) in
/-- A path on which no call ends in a bad state. -/
abbrev Runs (c : Y.Player C α) (u : Sim Y C) (a : α) (u' : Sim Y C) : Prop :=
  Path (fun x u r u' => Step C' Q key g x u r u' ∧ ¬ u'.Bad) c u a u'
variable (X Y C C' ε) in
/-- The claims and premises that the proof uses. -/
structure Kit : Prop where
  (fine : X.Fine C C' ε) (ok : Y.Ok C)
  (along : Along) (tells : Tells) (keeps : Keeps) (recorded : Recorded) (quorum : Quorum) (converse : Converse)
  (moves : OnMoves) (small : OnSmall) (prove : OnProve) (answer : OnAnswer)
variable (K : Kit X Y C C' ε)
include K
theorem Kit.rec' {x r} (h : Step C' Q key g x u r u') : u'.count = u.count + deedFee x ∧ (u.Bad → u'.Bad) :=
  let k := K.recorded p X Y C C' Q ε key g K.fine K.ok x u r u' h; ⟨k.1, k.2.1⟩
theorem Kit.runs {c : Y.Player C α} {a} (h : Acts C' Q key g c u a u') (n : ¬ u'.Bad) : Runs C' Q key g c u a u' := by
  induction c generalizing u with
  | ret _ => exact h
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨r, w, h1, h2⟩ := h
    exact ⟨r, w, ⟨h1, fun b => n (Path.keeps (I := Sim.Bad) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ e i => ⟨(K.rec' e).2 i, trivial⟩) h2 b).1⟩, ih r h2⟩
/-- One call that leaves the holders and the named points as they are. -/
theorem Kit.step {x r} (h : Step C' Q key g x u r u' ∧ ¬ u'.Bad) (i : On C' key g s F u) (fair : Fair u x) (e : u'.state = u.state) (e' : u'.front = u.front) :
    On C' key g s F u' ∧ More u u' :=
  let k := K.keeps p X Y C C' Q ε key g K.fine K.ok x u r u' trivial i.up fair h.1
  ⟨⟨k.2.resolve_left h.2, h.2, e ▸ i.calm, e'.trans i.front⟩, .of k.1⟩
/-- The cheaters act. -/
theorem Kit.tell {Z : Y.Cheats C} {w} {N : Y.Net Z.σ} {r} (h : Runs C' Q key g (Ledger.tell Z w N) u r u') (i : On C' key g s F u) (e : N.front = F)
    (named : ∀ y, F.names (some y) ≠ none → y ∈ N.fixed) : On C' key g s F u' ∧ More u u' ∧ ∃ o T, r.2 = { N with own := o, asked := T } := by
  have good : ¬ u'.Bad := (Path.keeps (I := fun u : Sim Y C => ¬ u.Bad) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ e _ => ⟨e.2, trivial⟩) h i.good).1
  have safe := (K.tells p X Y C Z w N s fun _ => False).mono (ok' := Fitting N.fixed s u.front fun _ => False)
    (fun x h => by rwa [i.front, ← e]) fun _ => id
  obtain ⟨a, b, c, d, f⟩ := (K.along p X Y C C' Q ε key g K.fine K.ok _ _ _ _ _ _ u r u' safe i.up i.calm (i.front ▸ named)
    (h.mono fun _ _ _ _ k => k.1)).resolve_left good
  exact ⟨⟨b, good, d, f.trans i.front⟩, .of c, a⟩
/-- A call of a further oracle. -/
theorem Kit.ask {z : Y.More C} {r} (hz : ∀ l e k, z ≠ .pad l e k) (h : Runs C' Q key g (Ledger.does (.ask z)) u r u') (i : On C' key g s F u)
    (fair : Fair u (.inr (.ask z))) : On C' key g s F u' ∧ More u u' ∧ r = more g z ∧ u'.note = Sworn.noted z r u.note ∧ Step C' Q key g (.inr (.ask z)) u r u' := by
  have h := path_call.1 h
  obtain ⟨a, b, c⟩ := (K.small p X Y C C' Q ε key g K.fine K.ok u u').1 z r hz h.1
  obtain ⟨d, e⟩ := K.step h i fair b.2.2.2 (congrArg (·.1.1) b.1)
  exact ⟨d, e, a, c, h.1⟩
theorem Kit.keys {r} (h : Runs C' Q key g (Ledger.does .keys) u r u') (i : On C' key g s F u) :
    On C' key g s F u' ∧ More u u' ∧ (r = fun j => (u.book.key j).1) ∧ u.count.2.2 + 1 ≤ u'.count.2.2 := by
  have h := path_call.1 h
  obtain ⟨a, b⟩ := (K.small p X Y C C' Q ε key g K.fine K.ok u u').2.2.2.1 r h.1
  obtain ⟨d, e⟩ := K.step h i trivial (congrArg (·.2.2.2.2) b) (congrArg (·.1.1.1) b)
  exact ⟨d, e, a, by rw [(K.rec' h.1).1]; exact le_rfl⟩
/-- A move that reads a public oracle. -/
theorem Kit.move {x : X.Move} {v : x.Reply} (hx : Passed (.inr x)) (fair : Fair u (.inr (.move x)))
    (still : ∀ a t, Plays C C' Q key (low g) (Firm.play x) u.state a t → a = v ∧ t = u.state) {r}
    (h : Step C' Q key g (.inr (.move x)) u r u' ∧ ¬ u'.Bad) (i : On C' key g s F u) : On C' key g s F u' ∧ More u u' ∧ r = some v := by
  obtain ⟨e, a, rfl, m⟩ := ((K.moves p X Y C C' Q ε key g K.fine K.ok u u' i.up).2.1 x r h.1).2.2.2 hx
  obtain ⟨rfl, e'⟩ := still a _ (path_call.2 m)
  obtain ⟨d, f⟩ := K.step h i fair e' e
  exact ⟨d, f, rfl⟩
/-- The coordinator forms the statement. -/
theorem Kit.statement {F' j c r} (h : Runs C' Q key g (passed (statement (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) F' j c)) u r u')
    (i : On C' key g s F u) : On C' key g s F u' ∧ More u u' ∧ r = some (statementOf Y (low g) F' j c) := by
  rcases c with (⟨a, k, z, y⟩ | _) | ⟨v, n, c, z, y⟩ | ⟨d, mine, ψ⟩
  · obtain ⟨r, w, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .ask (.blend a k z)) ⟨id, nofun⟩ trivial (fun _ _ e => plays_ask.1 e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨i, .refl _, rfl⟩
  · obtain ⟨r, w, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .late (.ask (.lanes v n z))) ⟨id, nofun⟩ trivial (fun _ _ e => plays_asked e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
  · obtain ⟨r, w, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl⟩ := K.move (x := .late (.ask (.weights d))) ⟨id, nofun⟩ trivial (fun _ _ e => plays_asked e) h1 i
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a₁, a₂, rfl⟩
/-- The coordinator forms the chain from the parts `m`. On the parts of a chain that meets no node it gets this chain again. -/
theorem Kit.talk {S : Y.Statement} {m : List (Y.accounting C).Part} {x st} (n : ℕ) {d t r}
    (h : Runs C' Q key g (Checks.talk (G := (Y.accounting C).toChecks) S (fun r g e => Ledger.does (.ask (.step r g e))) (fun t => pure (m.getD t.length 0)) n d t) u r u')
    (i : On C' key g s F u) (l : Leads u.chains.1 x st d t) : On C' key g s F u' ∧ More u u' ∧
      (∀ t' ∈ r, (∃ d', Leads u'.chains.1 x st d' t') ∧ t'.length = t.length + n) ∧
      ∀ rest d', rest.length = n → m = (t ++ rest).map (·.1) → Leads (full g) x st d' (t ++ rest) →
        ¬ Checks.Stops (G := (Y.accounting C).toChecks) S (t ++ rest) → r = some (t ++ rest) := by
  induction n generalizing d t u with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨i, .refl _, fun t' e => ?_, fun rest _ e _ _ _ => by rw [List.length_eq_zero_iff.1 e, List.append_nil]⟩
    cases e; exact ⟨⟨d, l⟩, rfl⟩
  | succ n ih =>
    simp only [Checks.talk, pure_bind, path_bind] at h
    obtain ⟨a, w, h1, h2⟩ := h
    obtain ⟨a₁, a₂, rfl, -, a₃⟩ := K.ask (z := .step (t.length + 1) d (m.getD t.length 0)) nofun h1 i trivial
    have cell : w.chains.1 (.step (t.length + 1) d (m.getD t.length 0)) = some (more g (.step (t.length + 1) d (m.getD t.length 0))) := by
      have e := (K.recorded p X Y C C' Q ε key g K.fine K.ok _ u _ w a₃).2.2.2.2
      have b : w.chains.1 (.step (t.length + 1) d (m.getD t.length 0)) ≠ none := by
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
end RobustTables.Blame
