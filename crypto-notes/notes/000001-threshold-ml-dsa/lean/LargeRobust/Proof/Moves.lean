import LargeRobust.Statement.Claims
import OutsideTables.Proof.Use.Moves
import LargeTables.Proof.Signer.Use.Strong
import Common.Tools.Law

/-! # The moves of the book -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit pickAt)
open LargeTables (Profile Listing Long)
open OutsideTables (After Runs anyReply anyReply_mono runs_any)
variable {p : Profile} {W : Wires p}

abbrev all (l : Listing p) : List Item := LargeTables.Listing.all l
abbrev base (W : Wires p) (l : Listing p) : View W := { list := l }
def head (l : Listing p) : Position := l.positions.headD ⟨0, 0, 0⟩
theorem one_position {l : Listing p} (h : l.positions.length = 1) : l.positions = [head l] := by
  obtain ⟨x, e⟩ := List.length_eq_one_iff.1 h; simp [head, e]
theorem all_eq {l : Listing p} (h : l.positions.length = 1) : all l = [.coin l.coin, .attempt (head l).attempt, .kit (head l).kit] := by
  simp only [all, LargeTables.Listing.all, MoulinTables.Listing.items]; rw [one_position h]; rfl
theorem coin_mem (l : Listing p) : .coin l.coin ∈ all l := List.mem_cons_self
namespace View
def tossed (v : View W) (t : p.Toss) (c : Option Chal) : View W := { v with toss := some t, chal := c }
def third (v : View W) (P : W.F[X]) : View W := { v with poly := some P }
theorem second_eq {v : View W} (h : v.poly = none) : v.second = v := by cases v; cases h; rfl
end View

namespace Book
variable (C C' : Finset p.Party) (Q : ℕ) (B : Book W)
def holding (j : p.Party) (y : Item) : Book W := B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free)))
def taken (j : p.Party) (a : Name) (w : Moulin.Digits) : Book W :=
  { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) }
def listed (j : p.Party) (l : Listing p) : Book W := (B.markAll j l (.listed l.coin)).send j (base W l)
def completed (j : p.Party) (l : Listing p) (t : p.Toss) : Book W := { (B.listed j l).note { list := l, toss := t } with signed := l.msg :: B.signed }
def numbered (j : p.Party) (v : View W) (r : Record W) (t : p.Toss) (y : W.F) : Book W :=
  (B.send j v).note { r with numbered := some (v, y), live := t = r.toss ∧ v ∉ B.opened }
def burnt (j : p.Party) (v : View W) : Book W := (B.markAll j v.list (.burnt v)).vote j (.burn v)
def spent (j : p.Party) (y : Item) : Book W := B.setMarks j (update (B.mark j) y (some .spent))
def restarted (j : p.Party) : Book W := { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none }
def helped (j : p.Party) (v : View W) : Book W := { B.spent j (.attempt v.attempt) with released := insert v B.released }
def Joins (j : p.Party) (l : Listing p) : Prop := j ∈ l.signers ∧ B.Valid j l ∧ B.All j l .free
/-- The tests of Number. -/
structure Numbers (j : p.Party) (n : Name) (v : View W) : Prop where (list : B.lists j n = some v) (toss : v.toss = none) (holds : B.Holds j v)
/-- This Number shows no value. -/
def Open (j : p.Party) (n : Name) (v : View W) : Prop := B.records n = none ∨ v.chal = none ∨ ¬ (B.send j v).Agreed C v
/-- The key of j has shown. -/
def Keyed (n : Name) (v : View W) : Prop := v ∈ B.opened ∨ ∃ r ∈ B.records n, ∃ y ∈ r.numbered, y.1 = v ∧ v.toss = some r.toss
structure Releases (j : p.Party) (n : Name) (v : View W) (c : Chal) : Prop where
  (list : B.lists j n = some v) (chal : v.chal = some c) (poly : v.poly = none) (holds : B.Holds j v) (keyed : B.Keyed n v)
/-- A burn with no test of a point. -/
def Burns (j : p.Party) (v : View W) : Prop := v.toss ≠ none ∧ B.Holds j v ∨ v.poly = none ∧ B.Witness j v ∧ B.All j v.list .free
/-- A burn after votes of members. -/
structure Joined (j : p.Party) (v : View W) (G : Finset p.Party) (c : Chal) (P : W.F[X]) : Prop where
  (chal : v.chal = some c) (poly : v.poly = some P) (role : B.Holds j v.second ∨ B.Witness j v ∧ B.All j v.list .free)
  (sub : G ⊆ v.list.signers) (votes : B.Counts C G (p.f + 1) (.burn v))
structure Passes (j : p.Party) (v : View W) (R : W.E[X]) : Prop where
  (told : v ∈ B.told j) (burnt : B.All j v.list (.burnt v)) (new : ∀ R', .pass v R' ∉ B.votes j) (deg : R.natDegree ≤ p.f) (one : R.eval W.slotE = 1)
structure Helps (j : p.Party) (v : View W) (G : Finset p.Party) : Prop where
  (witness : B.Witness j v) (poly : v.poly ≠ none) (sub : G ⊆ v.list.signers) (votes : B.Counts C G (p.f + 1) (.unlock v))
  mark : B.mark j (.attempt v.attempt) = some .free ∨ B.mark j (.attempt v.attempt) = some (.burnt v)

/-- The moves that call no step of the vault. -/
inductive Quiet (B : Book W) : Book W → Prop
  | same : Quiet B B
  | hold {j y} : j ∉ C → y ∈ B.made → B.mark j y = none → Quiet B (B.holding j y)
  | take {j a w} : B.mark j (.attempt a) = some .waits → a ∈ B.committed → Quiet B (B.taken j a w)
  | list {j l} : B.Joins j l → ¬ (B.listed j l).Agreed C (base W l) → Quiet B (B.listed j l)
  | burn {j v} : B.Burns j v → Quiet B (B.burnt j v)
  | unlock {j n v r} : B.lists j n = some v → v.poly ≠ none → B.records n = some r → r.list = v.list → r.passed = some true → Quiet B (B.vote j (.unlock v))
  | drop {j n} : Quiet B (B.drop j n)
  | spend {j y} : B.mark j y = some .waits ∨ B.mark j y = some .free ∨ B.mark j y = some .spent → Quiet B (B.spent j y)
  | restart {j} : Quiet B (B.restarted j)
inductive Next (B : Book W) : Book W → Prop
  | quiet {B'} : Quiet C B B' → Next B B'
  | key {k} : B.key = none → Next B { B with key := k, keyed := _root_.True }
  | made {y} : y ∉ B.made → Next B { B with made := insert y B.made }
  | commit {a} : .attempt a ∈ B.made → Next B { B with committed := insert a B.committed, tries := B.tries + 1 }
  | complete {j l t} : B.Joins j l → (B.listed j l).Agreed C (base W l) → Next B (B.completed j l t)
  | number {j n v t c} : B.Numbers j n v → (∀ c' ∈ c, Fit c') → B.Open C j n (v.tossed t c) → Next B (B.send j (v.tossed t c))
  | numbered {j n v t c r y} : B.Numbers j n v → Fit c → B.records n = some r → (B.send j (v.tossed t (some c))).Agreed C (v.tossed t (some c)) →
      Next B (B.numbered j (v.tossed t (some c)) r t y)
  | release {j n v c P} : B.Releases j n v c → Next B (B.send j (v.third P))
  | ask {n r b} : B.records n = some r → r.live → r.passed = none → Next B (B.note { r with passed := some b })
  | joined {j v G c P} : B.Joined C j v G c P → Next B (B.burnt j v)
  | opens {j v G} : B.All j v.list (.burnt v) → B.Counts C G (p.N - p.f) (.burn v) → v.poly = none → Next B { B with opened := insert v B.opened }
  | tells {j v G} : B.All j v.list (.burnt v) → B.Counts C G (p.N - p.f) (.burn v) → v.poly ≠ none →
      Next B { B with told := update B.told j (insert v (B.told j)) }
  | pass {j v R} : B.Passes j v R → Next B (B.vote j (.pass v R))
  | finish {j v R G} : .pass v R ∈ B.votes j → B.Counts C G (p.N - p.f) (.pass v R) → Next B { B with released := insert v B.released }
  | help {j v G} : B.Helps C j v G → Next B (B.helped j v)
end Book

section Runs
variable {σ α : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) σ}
theorem runs_map (m : w.Mono) {β : Type} {Φ : β → σ → Prop} {x s} {f} (h : w (.inr x) s fun r s => Φ (f r) s) : Runs w Φ (f <$> vault x) s :=
  m _ _ _ _ (fun _ _ a => a) h
theorem runs_each {n : ℕ} {β : Type} (m : w.Mono) {f : Fin n → Code W β} {P : Fin n → β → Prop} {s} (h : ∀ i (Φ : β → σ → Prop), (∀ b, P i b → Φ b s) → Runs w Φ (f i) s)
    (Φ : (Fin n → β) → σ → Prop) (hΦ : ∀ g, (∀ i, P i (g i)) → Φ g s) : Runs w Φ (each n f) s := by
  induction n with
  | zero => exact hΦ _ fun i => i.elim0
  | succ n ih =>
    rw [each_succ]
    refine Runs.bind m (h 0 _ fun b hb => Runs.bind m (ih (fun i => h i.succ) _ fun g hg => hΦ _ fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    exacts [hb, hg i]
attribute [local irreducible] each sampleInBall w1Encode in
/-- Pick, where the replies of the hash meet Hs. -/
theorem pick_runs (m : w.Mono) (Hs : Bytes → Out → Prop) (hash' : ∀ x s (Φ : Out → σ → Prop), (∀ r, Hs x r → Φ r s) → w (.inl x) s Φ) {k l t s}
    {Φ : Option Chal → σ → Prop} (h : w (.inr (.plus t l 0)) s fun y s => ∀ (a b : Out) (o o' : Fin 16 → Out), Hs k.pk.encode a → Hs (take 64 a ++ l.msg) b →
      (∀ i, Hs (take 64 b ++ w1Encode (p.base.candidate k.1.2 (head l).commit y i)) (o i) ∧ Hs (take 48 (o i)) (o' i)) →
      Φ (MoulinTables.firstAdmitted fun i => sampleInBall (o' i)) s) : Runs w Φ (pick k l t) s := by
  have hh {x s} {Φ : Out → σ → Prop} (z : ∀ r, Hs x r → Φ r s) : Runs w Φ (hash x) s := hash' x s Φ z
  unfold pick
  refine Runs.bind m (m _ _ _ _ (fun y s z => ?_) h)
  refine Runs.bind m (Runs.bind m (hh fun a ha => Runs.bind m (hh fun b hb => ?_)))
  have one (i) (Φ : Chal → σ → Prop) (hΦ : ∀ c, (∃ o o', Hs (take 64 b ++ w1Encode (p.base.candidate k.1.2 (head l).commit y i)) o ∧ Hs (take 48 o) o' ∧
      c = sampleInBall o') → Φ c s) : Runs w Φ (Prod.snd <$> challengeOf hash (take 64 b) (p.base.candidate k.1.2 (head l).commit y i)) s := by
    generalize p.base.candidate k.1.2 (head l).commit y i = u at hΦ
    unfold challengeOf
    refine Runs.bind m (Runs.bind m (hh fun o ho => ?_))
    refine Runs.bind m (hh fun o' ho' => ?_)
    exact hΦ _ ⟨o, o', ho, ho', rfl⟩
  refine Runs.bind m (runs_each m one _ fun g hg => ?_)
  choose o o' h₁ h₂ h₃ using hg
  rw [show g = _ from funext h₃]
  exact z a b o o' ha hb fun i => ⟨h₁ i, h₂ i⟩
end Runs

attribute [local irreducible] pick
namespace Book
variable {C C' : Finset p.Party} {Q : ℕ} {B : Book W} {σ : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) σ}
/-- What one call asks of the host, for the claim Φ on the book and the state of the host after it. -/
structure Asks (C C' : Finset p.Party) (Q : ℕ) (w : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) σ) (Φ : Book W → σ → Prop) (B : Book W) (s : σ) : Prop where
  quiet : ∀ B', Quiet C B B' → Φ B' s
  key : B.key = none → w (.inr .key) s fun k s => Φ { B with key := k, keyed := _root_.True } s
  nonce : ∀ a, .attempt a ∉ B.made → w (.inr (.nonce a)) s fun _ s => Φ { B with made := insert (.attempt a) B.made } s
  kit : ∀ κ, .kit κ ∉ B.made → w (.inr (.kit κ)) s fun _ s => Φ { B with made := insert (.kit κ) B.made } s
  coin : ∀ n, .coin n ∉ B.made → w (.inr (.coin n)) s fun _ s => Φ { B with made := insert (.coin n) B.made } s
  commit : ∀ a (split : LargeTables.Split p), .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q →
    w (.inr (.commit a C (split.fixed C a))) s fun _ s => Φ { B with committed := insert a B.committed, tries := B.tries + 1 } s
  plus : ∀ t l i, w (.inr (.plus t l i)) s fun _ s => Φ B s
  complete : ∀ j l, B.Joins j l → (B.listed j l).Agreed C (base W l) → w (.inr (.complete l)) s fun t s => Φ (B.completed j l t) s
  number : ∀ k j n v t, B.key = some k → B.Numbers j n v → Runs w (fun c s => (∀ c' ∈ c, Fit c') → (B.Open C j n (v.tossed t c) → Φ (B.send j (v.tossed t c)) s) ∧ ∀ r c', c = some c' → B.records n = some r →
    (B.send j (v.tossed t c)).Agreed C (v.tossed t c) → w (.inr (.number v.attempt v.kit c' true)) s fun y s => Φ (B.numbered j (v.tossed t c) r t y) s) (pick k v.list t) s
  release : ∀ j n v c P, B.Releases j n v c → P.natDegree ≤ p.f →
    w (.inr (.onP j v.attempt v.kit c C' P)) s fun ok s => Φ (if ok then B.send j (v.third P) else B) s
  ask : ∀ n r y c, B.records n = some r → r.numbered = some y → y.1.chal = some c → r.live → r.passed = none →
    w (.inr (.verdict y.1.attempt y.1.kit c (W.tr y.2))) s fun z s => Φ (B.note { r with passed := some z.isSome }) s
  joined : ∀ j v G c P, B.Joined C j v G c P → P.natDegree ≤ p.f →
    w (.inr (.onP j v.attempt v.kit c C' P)) s fun ok s => Φ (if ok then B.burnt j v else B) s
  opens : ∀ j v G, B.All j v.list (.burnt v) → B.Counts C G (p.N - p.f) (.burn v) → v.poly = none → w (.inr (.toss v.list.coin)) s fun _ s =>
    (v.chal = none → Φ { B with opened := insert v B.opened } s) ∧
    ∀ c, v.chal = some c → w (.inr (.number v.attempt v.kit c false)) s fun _ s => Φ { B with opened := insert v B.opened } s
  tells : ∀ j v G, B.All j v.list (.burnt v) → B.Counts C G (p.N - p.f) (.burn v) → v.poly ≠ none →
    w (.inr (.bit v.attempt v.kit (v.chal.getD 0) v.number)) s fun _ s => Φ { B with told := update B.told j (insert v (B.told j)) } s
  pass : ∀ j v R, B.Passes j v R →
    w (.inr (.onB j v.attempt v.kit v.number C' R)) s fun ok s => Φ (if ok then B.vote j (.pass v R) else B) s
  finish : ∀ j v R G, .pass v R ∈ B.votes j → B.Counts C G (p.N - p.f) (.pass v R) →
    w (.inr (.response v.attempt (v.chal.getD 0))) s fun _ s => Φ { B with released := insert v B.released } s
  help : ∀ j v G, B.Helps C j v G → w (.inr (.response v.attempt (v.chal.getD 0))) s fun _ s => Φ (B.helped j v) s

theorem pick_fit (k l t) : Runs (anyReply _) (fun c _ => ∀ c' ∈ c, Fit c') (pick (W := W) k l t) () :=
  pick_runs anyReply_mono (fun _ _ => _root_.True) (fun _ _ _ a r => a r trivial) fun _ _ _ _ _ _ _ _ _ e => LargeTables.Signer.Using.fit_first e
theorem runs_and {Z α : Type} {V : Z → Type} {w : After V σ} (m : w.Mono) {Φ : α → σ → Prop} {P : α → Prop} {c : Prog Z V α} {s} (h : Runs w Φ c s) (l : Leaves P c) :
    Runs w (fun a s => Φ a s ∧ P a) c s := by
  induction c generalizing s with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact m _ _ _ _ (fun r s a => ih r a (l r)) h
theorem Asks.call (m : w.Mono) {x Φ s} (h : Asks C C' Q w Φ B s) : Runs w (fun o s => Φ o.2 s) (B.step C C' Q x) s := by
  have same := h.quiet _ .same
  have test {ok : Prop} {B' s} {γ : Type} {a b : γ} (z : Φ (if ok then B' else B) s) : Φ (if ok then (a, B') else (b, B)).2 s := by split_ifs at z ⊢ <;> exact z
  have meets {j v c P B'} {γ : Type} {a b : γ} (z : P.natDegree ≤ p.f → w (.inr (.onP j v.attempt v.kit c C' P)) s
      fun ok s => Φ (if ok then B' else B) s) : Runs w (fun o s => Φ o.2 s) ((fun ok => if ok then (a, B') else (b, B)) <$> Book.meets C' j v c P) s := by
    unfold Book.meets; split_ifs with d
    · exact runs_map m (m _ _ _ _ (fun _ _ => test) (z d))
    · exact test (by rwa [if_neg not_false])
  unfold Book.step
  split
  case h_2 e =>
    split
    · split_ifs; exacts [same, runs_map m (h.key e)]
    · exact same
  case h_1 k e =>
  cases x with
  | key => exact same
  | nonce a => simp only [act]; split_ifs with c; exacts [same, runs_map m (h.nonce a c)]
  | kit κ => simp only [act]; split_ifs with c; exacts [same, runs_map m (h.kit κ c)]
  | coin n => simp only [act]; split_ifs with c; exacts [same, runs_map m (h.coin n c)]
  | commit a split => simp only [act]; split_ifs with c; exacts [runs_map m (h.commit a split c.1 c.2.1 c.2.2), same]
  | plus t l i => exact runs_map m (h.plus t l i)
  | hold j y => simp only [act]; split_ifs with c; exacts [h.quiet _ (.hold c.1 c.2.1 c.2.2), same]
  | take j a w' => simp only [act]; split_ifs with c; exacts [h.quiet _ (.take c.1 c.2), same]
  | list j l => simp only [act]; split_ifs with c d; exacts [runs_map m (h.complete j l c d), h.quiet _ (.list c d), same]
  | number j n t =>
    simp only [act]
    rcases ho : B.lists j n with _ | v
    · exact same
    simp only [Option.elim]
    split_ifs with c
    swap; · exact same
    refine Runs.bind m ((runs_and m (h.number k j n v t e ⟨ho, c.1, c.2⟩) (pick_fit ..).leaves).mono m fun c' s ⟨a, fit⟩ => ?_)
    change Runs w _ ((B.records n).elim _ _) s
    rcases hr : B.records n with _ | r
    · exact (a fit).1 (.inl hr)
    rcases c' with _ | c'
    · exact (a fit).1 (.inr (.inl rfl))
    simp only [Option.elim]
    split_ifs with d
    exacts [runs_map m ((a fit).2 r c' rfl hr d), (a fit).1 (.inr (.inr d))]
  | release j n P =>
    simp only [act]
    rcases ho : B.lists j n with _ | v
    · exact same
    simp only [Option.elim]
    rcases hc : v.chal with _ | c
    · exact same
    dsimp only
    split_ifs with d
    · rw [← hc]; exact meets (h.release j n v c P ⟨ho, hc, d.1, d.2.1, d.2.2⟩)
    · exact same
  | ask n =>
    simp only [act]
    rcases hr : B.records n with _ | r
    · exact same
    simp only [Option.elim]
    rcases hy : r.numbered with _ | y
    · exact same
    dsimp only
    rcases hc : y.1.chal with _ | c
    · exact same
    dsimp only
    split_ifs with d
    · rw [← hy]; exact runs_map m (h.ask n r y c hr hy hc d.1 d.2)
    · exact same
  | burn j v G =>
    simp only [act]
    by_cases d : B.Burns j v
    · exact (if_pos d).symm ▸ h.quiet _ (.burn d)
    erw [if_neg d]
    rcases hc : v.chal with _ | c
    · exact same
    rcases hP : v.poly with _ | P
    · exact same
    simp only [Option.elim]
    split_ifs with g
    · exact meets (h.joined j v G c P ⟨hc, hP, g.1, g.2.1, g.2.2⟩)
    · exact same
  | dispute j v G =>
    simp only [act]
    split_ifs with d g
    · refine m _ _ _ _ (fun _ s a => ?_) (h.opens j v G d.1 d.2 g)
      rcases hc : v.chal with _ | c
      · exact a.1 hc
      · exact m _ _ _ _ (fun _ _ z => z) (a.2 c hc)
    · exact runs_map m (h.tells j v G d.1 d.2 g)
    · exact same
  | pass j v R =>
    simp only [act]
    split_ifs with d
    · exact runs_map m (m _ _ _ _ (fun _ _ => test) (h.pass j v R ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩))
    · exact same
  | finish j v R G => simp only [act]; split_ifs with d; exacts [runs_map m (h.finish j v R G d.1 d.2.2), same]
  | «show» j n =>
    simp only [act]
    rcases ho : B.lists j n with _ | v
    · exact same
    simp only [Option.elim]
    split_ifs with d
    · obtain ⟨r, a, b, c⟩ := d.2; exact h.quiet _ (.unlock ho d.1 a b c)
    · exact same
  | help j v G => simp only [act]; split_ifs with d; exacts [runs_map m (h.help j v G ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩), same]
  | close j n => exact h.quiet _ .drop
  | spend j y =>
    refine h.quiet _ ?_
    dsimp only
    rcases hm : B.mark j y with _ | _ | _ | _ | _ | _
    exacts [.same, .spend (.inl hm), .spend (.inr (.inl hm)), .drop, .drop, .spend (.inr (.inr hm))]
  | restart j => exact h.quiet _ .restart
theorem ite_next {ok : Prop} {B'} (h : Next C B B') : Next C B (if ok then B' else B) := by split_ifs; exacts [h, .quiet .same]
/-- **Each call ends in one of the moves,** on all replies. -/
theorem step_next (x : Call W) (B : Book W) : Leaves (fun o => Next C B o.2) (B.step C C' Q x) :=
  Runs.leaves <| Asks.call (Φ := fun B' _ => Next C B B') anyReply_mono
    ⟨fun _ => .quiet, fun a _ => .key a, fun _ a _ => .made a, fun _ a _ => .made a, fun _ a _ => .made a, fun _ _ a _ _ _ => .commit a,
      fun _ _ _ _ => .quiet .same, fun _ _ a b _ => .complete a b,
      fun _ _ _ _ _ _ a => (runs_any _).mono anyReply_mono fun _ _ _ f => ⟨.number a f, by rintro r c rfl b d _; exact .numbered a (f c rfl) b d⟩,
      fun _ _ _ _ _ a _ _ => ite_next (.release a), fun _ _ _ _ a _ _ b c _ => .ask a b c, fun _ _ _ _ _ a _ _ => ite_next (.joined a),
      fun _ _ _ a b c _ => ⟨fun _ => .opens a b c, fun _ _ _ => .opens a b c⟩, fun _ _ _ a b c _ => .tells a b c, fun _ _ _ a _ => ite_next (.pass a),
      fun _ _ _ _ a b _ => .finish a b, fun _ _ _ a _ => .help a⟩
end Book

end LargeRobust
