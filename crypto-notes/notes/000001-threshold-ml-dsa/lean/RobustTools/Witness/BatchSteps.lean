import RobustTools.Statement.BatchSimulator
import SeedEngine.Witness.GameTools
import SeedEngine.Proof.ChainTable
/-! # Played batches: rules that follow an environment call by call, for each function in place of the hashes -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting Extra
open scoped ENNReal

section Sure
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z}
/-- All runs under the function end in the test. -/
def Sure (g : (z : Z) → V z) : Prog Z V α → (α → Prop) → Prop
  | .ret a, Q => Q a
  | .draw _ k, Q => ∀ b, Sure g (k b) Q
  | .ask z k, Q => Sure g (k (g z)) Q
theorem sure_pure {a : α} {Q} : Sure g (pure a) Q ↔ Q a := Iff.rfl
theorem sure_call {z Q} : Sure g (call z) Q ↔ Q (g z) := Iff.rfl
theorem sure_sample {p : PMF α} {Q} : Sure g (sample p) Q ↔ ∀ a, Q a := Iff.rfl
theorem sure_bind {p : Prog Z V α} {f : α → Prog Z V β} {Q} : Sure g (p >>= f) Q ↔ Sure g p fun a => Sure g (f a) Q := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask z k ih => exact ih _
theorem sure_map {p : Prog Z V α} {f : α → β} {Q} : Sure g (f <$> p) Q ↔ Sure g p fun a => Q (f a) := sure_bind (f := fun a => pure (f a))
theorem sure_via {p : Prog Z' V' α} {k : (z : Z') → Prog Z V (V' z)} {g' : (z : Z') → V' z} (e : ∀ z Q, Sure g (k z) Q ↔ Q (g' z)) {Q} :
    Sure g (p.via k) Q ↔ Sure g' p Q := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact forall_congr' ih
  | ask z f ih => exact sure_bind.trans ((e z _).trans (ih _))
theorem Sure.mono {p : Prog Z V α} {Q Q' : α → Prop} (h : Sure g p Q) (k : ∀ a, Q a → Q' a) : Sure g p Q' := by
  induction p with
  | ret a => exact k a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact ih _ h
end Sure

variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile}
abbrev Fn (E : Extra G) := (z : G.Hash ⊕ E.Hash) → Two (Setting.Hash.Ans G) (fun _ => G.Dg) z
abbrev Code (E : Extra G) := Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg)

/-- The three random oracles as one host. -/
def oracles (E : Extra G) : (c : G.Hash ⊕ E.Hash) → Tab (Setting.Hash.Ans G) × (E.Hash → Option G.Dg) →
    PMF (Two (Setting.Hash.Ans G) (fun _ => G.Dg) c × Tab (Setting.Hash.Ans G) × (E.Hash → Option G.Dg)) := (E.beside G.oracle).answer

theorem Sure.support {α : Type} {p : Code E α} {Q} (h : ∀ g, Sure g p Q) : ∀ a ∈ ((E.beside G.oracle).law p).support, Q a := by
  have key (p : Code E α) (s : Tab (Setting.Hash.Ans G) × (E.Hash → Option G.Dg)) :
      ∀ r ∈ (lawWith (oracles E) p s).support, ((∀ z a, s.1 z = some a → r.2.1 z = some a) ∧
        ∀ z a, s.2 z = some a → r.2.2 z = some a) ∧ ∀ g : Fn E, (∀ z a, r.2.1 z = some a → g (.inl z) = a) →
          (∀ z a, r.2.2 z = some a → g (.inr z) = a) → Sure g p Q → Q r.1 := by
    induction p generalizing s with
    | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨fun _ _ => id, fun _ _ => id⟩, fun _ _ _ => id⟩
    | draw l k ih =>
      intro r hr
      obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨(ih b s r hr).1, fun g a a' k => (ih b s r hr).2 g a a' (k b)⟩
    | ask x k ih =>
      intro r hr
      obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨h1, h2⟩ := ih o.1 o.2 r hr
      rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      · exact ⟨⟨fun z a e => h1.1 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e), h1.2⟩, fun g a a' k => h2 g a a' (a x _ (h1.1 _ _ (SeedEngine.Proof.Chain.ro_holds hy)) ▸ k)⟩
      · exact ⟨⟨h1.1, fun z a e => h1.2 _ _ (SeedEngine.Proof.Chain.ro_extends hy z a e)⟩, fun g a a' k => h2 g a a' (a' x _ (h1.2 _ _ (SeedEngine.Proof.Chain.ro_holds hy)) ▸ k)⟩
  intro a ha
  obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact (key p s r hr).2 (fun | .inl z => (r.2.1 z).getD (Hash.law G z).support_nonempty.some | .inr z => (r.2.2 z).getD (Classical.arbitrary _))
    (fun z a e => by simp [e]) (fun z a e => by simp [e]) (h _)

def hashOf (z : G.Hash) : Code E (Setting.Hash.Ans G z) := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
def hashOf' (z : E.Hash) : Code E G.Dg := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inr z)
/-- The honest parties as a host. -/
def host (X : G.Profile) : (c : E.Call) → E.Mem × E.Held → Code E (Call.Ans E c × E.Mem × E.Held) :=
  Extra.front X hashOf hashOf' (parties X hashOf) False
def begin (t : G.Table × E.Marks) : E.Mem × E.Held :=
  (.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)
theorem real_support {α : Type} {A : Prog E.Call (Call.Ans E) α} {Q : α → Prop}
    (h : ∀ t g, Sure g (A.serve (host X) (begin t)) fun r => Q r.1) : ∀ a ∈ (E.real X A).support, Q a := fun a ha => by
  obtain ⟨t, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  exact Sure.support (fun g => sure_map.2 (h t g)) a ha

variable {g : Fn E} {m : E.Mem} {s : E.Held} {i : G.H} {n : ℕ} {u : Course G} {Q : E.Answer × E.Mem × E.Held → Prop}
theorem via_tally {α : Type} {p : E.commits.Code α} {Q} :
    Sure g (p.via fun z => hashOf' (.inl z)) Q ↔ Sure (fun z => g (.inr (.inl z))) p Q := sure_via fun _ _ => Iff.rfl
theorem via_lock {α : Type} {p : E.locks.Code α} {Q} :
    Sure g (p.via fun z => hashOf' (.inr z)) Q ↔ Sure (fun z => g (.inr (.inr z))) p Q := sure_via fun _ _ => Iff.rfl
theorem via_engine {α : Type} {p : Prog G.Hash (Setting.Hash.Ans G) α} {Q} :
    Sure g (p.via hashOf) Q ↔ Sure (fun z => g (.inl z)) p Q := sure_via fun _ _ => Iff.rfl

theorem sure_leaves {h : E.commits.Hash → G.Dg} (κ l) (ls : List G.H) {Q} : Sure h (Committing.leaves (S := E.commits) κ l ls) Q ↔
    Q fun j => if j ∈ ls then some (h (.commit κ j (l j).1 (l j).2)) else none := by
  induction ls generalizing Q with
  | nil => simp only [Committing.leaves, sure_pure, List.not_mem_nil, if_false]
  | cons a ls ih =>
    simp only [Committing.leaves, sure_bind, sure_call, ih, sure_pure]
    refine iff_of_eq (congrArg Q (funext fun j => ?_))
    by_cases e : j = a
    · subst e; simp
    · simp [e]
theorem sure_opens {h : E.locks.Hash → G.Dg} (x notes pre) (ls : List G.H) {Q} (k : ∀ j ∈ ls, h (x, j, pre j) = notes j) (q : Q True) :
    Sure h (Locking.opens (S := E.locks) x notes pre ls) Q := by
  induction ls generalizing Q with
  | nil => exact q
  | cons a ls ih =>
    simp only [Locking.opens, sure_bind, sure_call, sure_pure]
    exact ih (fun j hj => k j (List.mem_cons_of_mem _ hj)) (by rwa [eq_true (k a List.mem_cons_self), and_self])

/-- One run and one seat have changed. -/
structure Next (m m' : E.Mem) (i : G.H) (n : ℕ) (u : Course G) (κ : E.commits.Key) (x : E.commits.Seat) : Prop where
  (run : m'.runs i n = some u) (runs : ∀ j ≠ i, m'.runs j = m.runs j) (seat : m'.tally.seat κ i = some x)
  (seats : ∀ j ≠ i, m'.tally.seat κ j = m.tally.seat κ j) (keys : ∀ κ' ≠ κ, m'.tally.seat κ' = m.tally.seat κ')
theorem next {κ x} {T : E.commits.State} (e : T.seat = m.tally.seat) (k : E.locks.State) :
    Next m ⟨Setting.put m.runs i n (some u), T.put κ i x, k⟩ i n u κ x :=
  ⟨by simp [Setting.put], fun j h => by simp [Setting.put, h], by simp [Committing.State.put],
    fun j h => by simp [Committing.State.put, h, e], fun j h => by simp [Committing.State.put, h, e]⟩
theorem sure_commits {b L} {Q : Option G.Dg × E.Mem × E.Held → Prop} (o : m.tally.Open (tag b u.view) i (frame X b u.req.prog u.view))
    (hL : s.runs i n = some L) (h : ∀ z m', let y := entryOf X b u.req.prog u.view (L.world (s.table u.req.prog)) s.marks i
      Next m m' i n u (tag b u.view) ⟨frame X b u.req.prog u.view, y, z, none, False, False, False⟩ → m'.locks = m.locks →
      Q (some (g (.inr (.inl (.commit (tag b u.view) i y z)))), m', s)) :
    Sure g (commits' X hashOf' (parties X hashOf) m i n b u s) Q := by
  simp only [commits', if_pos o, parties, hL, sure_bind, sure_pure, via_tally, Committing.State.commitTo, sure_sample, sure_call]
  exact fun z => h z _ (next (T := { m.tally with tight := update m.tally.tight (tag b u.view) True }) rfl _) rfl

theorem sure_root {ρ x} (hu : m.runs i n = some u) (ph : u.phase = .joining ∨ u.phase = .closing)
    (e : m.tally.seat (tag (u.phase = .closing) u.view) i = some x) (new : x.root = none ∧ ¬ x.gone)
    (h : ∀ full, Q (.reveal (x.m, x.salt), { m with tally := m.tally.put (tag (u.phase = .closing) u.view) i { x with root := some ρ, full := full } }, s)) :
    Sure g (host X (.inr (.root i n ρ)) (m, s)) Q := by
  simp only [host, Extra.front, hu, Option.elim, if_pos ph, Committing.State.reveal, e, if_pos new]
  exact h _

/-- The list gives the root and sums to zero. -/
def Gives (g : Fn E) (κ : E.commits.Key) (a : E.commits.Frame) (ρ : G.Dg) (l : G.H → E.tallies.Entry × E.Salt) : Prop :=
  g (.inr (.inl (.root κ fun j => if j ∈ a.P then some (g (.inr (.inl (.commit κ j (l j).1 (l j).2)))) else none))) = ρ ∧
    ∀ c ∈ a.rings, ∑ j ∈ a.P, (l j).1 c = 0
theorem sure_test {κ x ρ l} {Q} (e : m.tally.seat κ i = some x) (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone)
    (own : l i = (x.m, x.salt)) (fit : Gives g κ x.frame ρ l) (h : Q (some True, m.tally.put κ i { x with listed := True })) :
    Sure g ((m.tally.test κ False i l).via fun z => hashOf' (.inl z)) Q := by
  rw [via_tally]
  simp only [Committing.State.test, e, root, if_pos new, sure_map, Committing.fits, sure_bind, sure_leaves, sure_call, sure_pure, ← own,
    update_eq_self, mem_toList, false_implies, and_true]
  rw [root] at h
  convert h using 3
  exact iff_true_intro ⟨Eq.trans (by congr; funext j; exact if_congr mem_toList rfl rfl) fit.1, fit.2⟩

theorem sure_join {x ρ l L} (hu : m.runs i n = some u) (ph : u.phase = .joining) (e : m.tally.seat (tag false u.view) i = some x)
    (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone) (own : l i = (x.m, x.salt)) (fit : Gives g (tag false u.view) x.frame ρ l)
    (hi : i ∉ G.corrupt) (fresh : m.locks.noted (u.view.rid, true) i = none) (hL : s.runs i n = some L) (hd : L.req.prog.dealers = ∅)
    (lt : L.view.len < L.req.prog.last)
    (h : ∀ y m', let a := L.message (s.table L.req.prog) i E.entry 0
      let b := g (.inr (.inr ((u.view.rid, true), i, y)))
      Next m m' i n { u with phase := .live, rounds := 1 } (tag false u.view) { x with listed := True } →
      m'.locks.noted (u.view.rid, true) i = some (y, b) → (∀ j ≠ i, m'.locks.noted (u.view.rid, true) j = m.locks.noted (u.view.rid, true) j) →
      Q (.round a (some b), m', { s with runs := Setting.put s.runs i n (some { L with sent := a }) })) :
    Sure g (host X (.inr (.list i n l)) (m, s)) Q := by
  simp only [host, Extra.front, hu, Option.elim, ph, true_or, if_true, reduceCtorEq, decide_false, sure_bind]
  refine sure_test e root new own fit ?_
  simp only [reduceCtorEq, if_false, ne_eq, not_true_eq_false, sure_bind, latches, sure_map, via_lock, Locking.steps,
    if_pos (And.intro hi fresh), sure_sample, sure_call, sure_pure, parties, hL, Option.elim, via_engine, speaks, if_pos lt,
    SeedEngine.Witness.send_eq hd, SeedEngine.Witness.sending]
  exact fun y => h y _ (next rfl _) (by simp [Mem.put]) fun j e => by simp [Mem.put, e]

theorem sure_lock {x ρ l y} (hu : m.runs i n = some u) (ph : u.phase = .closing) (e : m.tally.seat (tag true u.view) i = some x)
    (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone) (own : l i = (x.m, x.salt)) (fit : Gives g (tag true u.view) x.frame ρ l)
    (noted : m.locks.noted (u.view.rid, true) i = some y)
    (h : ∀ m', Next m m' i n { u with phase := .locked } (tag true u.view) { x with listed := True } → m'.locks.noted = m.locks.noted →
      Q (.locked (some y.1), m', s)) : Sure g (host X (.inr (.list i n l)) (m, s)) Q := by
  simp only [host, Extra.front, hu, Option.elim, ph, or_true, if_true, decide_true, sure_bind]
  refine sure_test e root new own fit ?_
  simp only [reduceCtorEq, if_false, ne_eq, not_true_eq_false, latches, sure_map, via_lock, Locking.steps, sure_pure, noted]
  exact h _ (next rfl _) rfl

theorem sure_ready {pre L} (hu : m.runs i n = some u) (ph : u.phase = .locked) (hL : s.runs i n = some L)
    (k : ∀ j ∈ u.req.prog.preparers, g (.inr (.inr ((u.view.rid, true), j, pre j))) = u.notes j)
    (h : let out := L.result (s.table L.req.prog) i
      Q (.done, m.put i n { u with phase := .ready },
        { s with out := Setting.put s.out i n (some out), memory := update s.memory i (update (s.memory i) out.digest out.held) })) :
    Sure g (host X (.inr (.ready i n pre)) (m, s)) Q := by
  simp only [host, Extra.front, hu, Option.elim, ph, if_true, sure_bind, latches, sure_map, via_lock, Locking.steps]
  refine sure_opens _ _ _ _ (fun j hj => k j (mem_toList.1 hj)) ?_
  simp only [false_implies, and_self, if_true, sure_map, parties, hL, Option.elim, sure_pure]
  exact h

theorem sure_fix {k k'} (h : Q (.done, m, { s with known := some (s.known.getD (k, k')) })) : Sure g (host X (.inr (.fix k k')) (m, s)) Q := h
theorem sure_draw (hi : i ∉ G.corrupt) (hk : s.known.isSome) (h : ∀ a, Q (.salt (some a), m,
    { s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a) })) : Sure g (host X (.inr (.draw i)) (m, s)) Q := by
  simp only [host, Extra.front, parties, if_pos (And.intro hi hk)]
  exact h

theorem sure_start {x priv y} (hn : s.count i = n) (hx : X.parse x = some y)
    (hf : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) fun _ _ => none) (none' : ∀ k c, y.prog.reads k c = none)
    (h : let rid : G.Dg := g (.inl (.name x))
      Sure g (commits' X hashOf' (parties X hashOf) m i n false ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩
        { s with
          salt := update s.salt i none
          runs := Setting.put s.runs i n (some ⟨y, priv, fun _ _ => none, 0, 0, ⟨rid, []⟩, 0, fun _ => none⟩) })
        fun r => Q (.started rid r.1, r.2)) : Sure g (host X (.inr (.start i x priv)) (m, s)) Q := by
  subst hn
  simp only [host, Extra.front, sure_bind]
  conv => enter [2]; simp only [parties, hx, if_pos hf, none', Option.bind_none, Option.map_none, Option.getD_none]
  change Sure g (_ <$> commits' _ _ _ _ _ _ _ _ _) Q
  exact sure_map.2 h

theorem sure_last {e L a} (hu : m.runs i n = some u) (ph : u.phase = .live) (len : u.view.len = 0) (hL : s.runs i n = some L)
    (note : (m.locks.noted (u.view.rid, true) i).map (·.2) = some (E.notes e i)) (hd : L.req.prog.dealers = ∅)
    (hb : ∀ c, L.req.prog.blocks c = []) (one : L.view.len + 1 = L.req.prog.last) (hm : X.read L.req.prog (L.view.len + 1) e = some a)
    (own : ∀ x, L.req.prog.owner x ≠ some i) (test : ∀ r e, L.req.prog.test r e)
    (h : let b : G.Dg × G.Coins × G.Tail := g (.inl (.chain (L.view.len + 1) L.view.now e))
      let v := L.view.snoc (L.req.prog.keep (L.view.len + 1) a) (b.1, L.req.prog.coins (L.view.len + 1) b.2)
      Sure g (commits' X hashOf' (parties X hashOf) m i n true { u with view := v, phase := .closing, notes := E.notes e }
        { s with runs := Setting.put s.runs i n (some { L with view := v }) }) fun r => Q (.commit r.1, r.2)) :
    Sure g (host X (.inr (.reply i n e)) (m, s)) Q := by
  have nl : ¬ L.req.prog.Linked := by simp [Program.Linked, hd]
  simp only [host, Extra.front, hu, Option.elim, ph, if_true, len, note, ne_eq, not_true_eq_false, if_false, sure_bind]
  conv => enter [2]; simp only [parties, hL, Option.elim]
  simp only [sure_map, via_engine, hears, sure_bind, advance, hm, own, false_and, and_false, exists_false, if_false, nl, hd, toList_empty,
    trees, ite_self, test, not_true, hb, List.length_nil, Nat.not_lt_zero, or_self, sure_call, sure_pure, speaks]
  rw [if_neg (by simp only [View.len, List.length_append, List.length_singleton] at one ⊢; omega)]
  exact sure_map.2 h

theorem sure_open {L} (hu : m.runs i n = some u) (ph : u.phase = .live) (hL : s.runs i n = some L)
    (h : ∀ m', Q (.opened (opened L (s.table u.req.prog) (s.marks.2 u.view.rid) i), m', s)) : Sure g (host X (.inr (.open i n)) (m, s)) Q := by
  simp only [host, Extra.front, hu, Option.elim, ph, true_or, if_true, sure_map, parties, hL, sure_pure, Option.map_some]
  exact h _

end RobustTools.Witness.Batch
