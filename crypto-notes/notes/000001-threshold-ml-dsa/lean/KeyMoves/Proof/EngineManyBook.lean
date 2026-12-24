import KeyMoves.Proof.EngineCallsTools
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The translator's copy of a book agrees with the book on the key, the items and the attempts -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs)
open MoulinTables (Book Call Item Profile)
open MoulinTables.Wire (Move Desk Notes Table relay copy pass)
open MoulinTables.Wire.Ends (costs_fake costs_unlock costs_look costs_foldlM leaves_via)

theorem inv_zero {Y α σ : Type} {A : Y → Type} {c : Y → ℕ} {h : (x : Y) → σ → PMF (A x × σ)} {I : σ → Prop}
    (hh : ∀ x s, c x = 0 → I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Y A α} (hp : Costs c p 0) {s : σ} (hs : I s) :
    ∀ r ∈ (lawWith h p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) hs r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 ((hp.2 y.1).le (Nat.sub_le ..)) (hh x s (Nat.le_zero.1 hp.1) hs y hy) r hb

theorem leaves_ite {Y α : Type} {A : Y → Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Prog Y A α} (h : Leaves P a) (h' : Leaves P b) :
    Leaves P (if c then a else b) := by split <;> assumption
theorem leaves_elim {Y α β : Type} {A : Y → Type} {P : α → Prop} {o : Option β} {a : Prog Y A α} {f : β → Prog Y A α} (h : Leaves P a)
    (h' : ∀ b, Leaves P (f b)) : Leaves P (o.elim a f) := by cases o; exacts [h, h' _]

variable {p : Profile} (C F : Finset p.Party) (Q : ℕ)
structure Core where (key : Option Public) (keyed : Prop) (made : Set Item) (committed : Set ℕ) (tries : ℕ)
def core (B : Book p) : Core := ⟨B.key, B.keyed, B.made, B.committed, B.tries⟩
def keyOf : (y : Call p) → y.Reply → Option Public | .key, r => r | _, _ => none
def Core.make (c : Core) (y : Item) : Core := if c.key ≠ none ∧ y ∉ c.made then { c with made := insert y c.made } else c
/-- These parts after a call, where `k` is the reply to a call for the key. -/
def Core.next (c : Core) (k : Option Public) : Call p → Core
  | .key => if c.key = none ∧ ¬ c.keyed then { c with key := k, keyed := True } else c
  | .nonce a _ => c.make (.attempt a) | .kit κ _ => c.make (.kit κ) | .coin n => c.make (.coin n)
  | .commit a u => if c.key ≠ none ∧ .attempt a ∈ c.made ∧ a ∉ c.committed ∧ c.tries < Q ∧ u.Sums C a then
      { c with committed := insert a c.committed, tries := c.tries + 1 } else c
  | _ => c
theorem step_core (y : Call p) (B : Book p) : Leaves (fun r => core r.2 = (core B).next C Q (keyOf y r.1) y) (Book.step C F Q y B) := by
  rcases hk : B.key with _ | k
  · simp only [Book.step, hk]
    split
    · split
      · exact (if_neg (fun e => e.2 ‹_›)).symm
      · exact Spend.leaves_map _ fun r => (if_pos ⟨hk, ‹_›⟩).symm
    · rename_i hy
      cases y <;> first | exact (hy rfl HEq.rfl).elim | exact (hy rfl).elim | rfl | exact (if_neg fun e => absurd hk e.1).symm
  · have ne : (core B).key ≠ none := by simp [core, hk]
    simp only [Book.step, hk]
    cases y <;> simp only [Book.act]
    case key => exact (if_neg fun e => ne e.1).symm
    case nonce | kit | coin =>
      split
      · exact (if_neg fun e => e.2 ‹_›).symm
      · exact Spend.leaves_map _ fun _ => (if_pos ⟨ne, ‹_›⟩).symm
    case commit =>
      split
      · exact Spend.leaves_map _ fun _ => (if_pos ⟨ne, ‹_›⟩).symm
      · exact (if_neg fun e => ‹¬ _› e.2).symm
    case plus => exact Spend.leaves_map _ fun _ => rfl
    case hold | take => show core _ = _; split <;> rfl
    case close | restart => rfl
    case spend => show core _ = _; split <;> rfl
    case reclaim =>
      show core _ = _
      split
      · split <;> rfl
      · rfl
    case list =>
      split
      · split
        exacts [Spend.leaves_map _ fun _ => rfl, rfl]
      · rfl
    case ask n =>
      cases B.records n with
      | none => rfl
      | some r =>
        simp only [Option.elim]
        split
        · split
          exacts [Spend.leaves_map _ fun _ => rfl, rfl]
        · rfl
    case step j n toss reply more =>
      exact leaves_elim rfl fun o => leaves_ite (Spend.leaves_seq _ fun picks => leaves_ite rfl (leaves_elim rfl fun r =>
        leaves_ite (Spend.leaves_seq _ fun _ => by rfl) rfl)) rfl
theorem step_cap (N : ℕ) {y : Call p} (hy : ∀ a u, y ≠ .commit a u) (B : Book p) : Book.step C F Q y B = Book.step C F N y B := by
  cases y <;> first | rfl | exact (hy _ _ rfl).elim
theorem step_commit (N : ℕ) (a u) {B : Book p} (h : a ∉ B.committed → (B.tries < Q ↔ B.tries < N)) :
    Book.step C F Q (.commit a u) B = Book.step C F N (.commit a u) B := by
  simp only [Book.step, Book.act]
  split
  · exact if_congr (and_congr_right fun _ => and_congr_right fun e => and_congr_left' (h e)) rfl rfl
  · rfl

variable {R : MoulinTables.Wire.Rings p}
theorem copy_core (y : Call p) (r) (B : Book p) : Leaves (fun o => core o.2 = (core B).next C Q (keyOf y r) y) (copy (R := R) C Q F y r B) := by
  cases y
  case key =>
    simp only [copy, Book.step]
    split
    · rename_i e; exact (if_neg fun a => by simp [core, e] at a).symm
    · split
      exacts [(if_neg fun e => e.2 ‹_›).symm, (if_pos ⟨‹_›, ‹_›⟩).symm]
  all_goals exact leaves_via _ (step_core C F Q _ B)
/-- The calls that can change these parts. -/
def loud : Bytes ⊕ Call p → ℕ | .inr .key | .inr (.nonce ..) | .inr (.kit ..) | .inr (.coin _) | .inr (.commit ..) => 1 | _ => 0
theorem copy_quiet (y : Call p) (r) (B : Book p) : Costs (Sum.elim loud fun _ => 0) (copy (R := R) C Q F y r B) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero _ _)
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> cases y <;> first | trivial | exact Costs.call le_rfl
def Core.Fine (c : Core) : Prop := ¬ (c.key = none ∧ c.keyed)
def Core.Same (c c' : Core) : Prop := c'.committed = c.committed ∧ c'.tries = c.tries
/-- A Commit on the attempt `a`, which was sent if `sent` holds. -/
def Core.Commits (c c' : Core) (a : ℕ) (sent : Prop) : Prop :=
  (c.Same c' ∨ a ∉ c.committed ∧ sent ∧ c'.committed = insert a c.committed ∧ c'.tries = c.tries + 1) ∧ (sent → a ∈ c'.committed)
def Grows (c c' : Core) : (x : Move R) → x.Reply → Prop
  | .commit _ a, r => c.Commits c' a r.isSome
  | .call .key _, r => c.Same c' ∧ r.1 ≠ none
  | _, _ => c.Same c'
theorem next_fine {c : Core} (h : c.Fine) {y : Call p} {k} (hk : y = .key → k ≠ none) : (c.next C Q k y).Fine := by
  cases y <;> simp only [Core.next, Core.make] <;> first | exact h | (split <;> first | exact h | exact fun e => hk rfl e.1)
theorem next_same (c : Core) {y : Call p} (hy : ∀ a u, y ≠ .commit a u) (k) : c.Same (c.next C Q k y) := by
  cases y <;> simp only [Core.next, Core.make] <;> first | exact (hy _ _ rfl).elim | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)

variable {τ : Type} {G : (z : (Bytes ⊕ Call p) ⊕ Table R) → τ → PMF (Two (Two (fun _ => Out) Call.Reply) Table.Val z × τ)} {bk : τ → Book p}
  (book : ∀ y s, ∀ r ∈ (G (.inl (.inr y)) s).support, core (bk r.2) = (core (bk s)).next C Q (keyOf y r.1) y ∧
    ((core (bk s)).Fine → y = .key → keyOf y r.1 ≠ none))
  (other : ∀ z s, (∀ y, z ≠ .inl (.inr y)) → ∀ r ∈ (G z s).support, bk r.2 = bk s)
include book other
theorem quiet_run {α : Type} {d : MoulinTables.Wire.Relay R α} (hd : Costs (Sum.elim loud fun _ => 0) d 0) (s : τ) :
    ∀ r ∈ (lawWith G d s).support, core (bk r.2) = core (bk s) := by
  refine inv_zero (I := fun u => core (bk u) = core (bk s)) ?_ hd rfl
  rintro ((z | y) | z) u hz hu r hr
  · rw [other (.inl (.inl z)) u nofun r hr, hu]
  · rw [(book y u r hr).1, hu]; cases y <;> first | rfl | cases hz
  · rw [other (.inr z) u nofun r hr, hu]
theorem relay_keeps (x : Move R) (W : Desk R) (M : Notes R) (s : τ) (e : core W.book = core (bk s)) (f : (core (bk s)).Fine) :
    ∀ r ∈ (lawWith G (relay C F Q x (W, M)) s).support,
      core r.1.2.1.book = core (bk r.2) ∧ (core (bk r.2)).Fine ∧ Grows (core (bk s)) (core (bk r.2)) x r.1.1 := by
  have quiet {α} {d : MoulinTables.Wire.Relay R α} (hd) (s) := quiet_run C Q book other (d := d) hd s
  intro r hr
  cases x with
  | hash z =>
    have := quiet (d := relay C F Q (.hash z) (W, M)) (Costs.map (by cases M.set z; exacts [costs_look _, trivial])) s r hr
    obtain ⟨o, -, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨e.trans this.symm, this ▸ f, by rw [this]; exact ⟨rfl, rfl⟩⟩
  | commit j a =>
    simp only [MoulinTables.Wire.relay] at hr
    split at hr
    swap
    · cases mem_lawWith_pure.1 hr; exact ⟨e, f, .inl ⟨rfl, rfl⟩, nofun⟩
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o', ho', hr⟩ := mem_lawWith_seq.1 hr
    have a₁ := (book (.commit a ((W.at' (some (.attempt a))).split F a)) s o ((lawWith_call (h := G) _ s) ▸ ho)).1
    have a₂ := lawWith_leaves (copy_core C F Q _ o.1 W.book) _ o' ho'
    have a₃ := quiet (copy_quiet C F Q _ o.1 W.book) _ o' ho'
    have a₄ : core o'.1.2 = core (bk o'.2) := by rw [a₂, a₃, a₁, e]
    have fine : (core (bk o'.2)).Fine := by rw [a₃, a₁]; exact next_fine C Q f nofun
    have grow : (core (bk s)).Same (core (bk o'.2)) ∨ a ∉ (core (bk s)).committed ∧ (core (bk o'.2)).committed = insert a (core (bk s)).committed ∧
        (core (bk o'.2)).tries = (core (bk s)).tries + 1 := by
      rw [a₃, a₁, Core.next]; split
      · rename_i c; exact .inr ⟨c.2.2.1, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    split at hr
    · rename_i ha
      obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
      cases mem_lawWith_pure.1 hr
      have a₅ := quiet (costs_fake C F ..) _ u hu
      refine ⟨a₄.trans a₅.symm, a₅ ▸ fine, ?_⟩
      rw [a₅]
      exact ⟨grow.imp_right fun g => ⟨g.1, rfl, g.2⟩, fun _ => a₄ ▸ ha⟩
    · rename_i ha
      cases mem_lawWith_pure.1 hr
      have same : core (bk o'.2) = core (bk s) := by
        rw [a₃, a₁, Core.next]; split
        · refine (ha ?_).elim
          change a ∈ (core o'.1.2).committed
          rw [a₂, e, Core.next, if_pos ‹_›]; exact Set.mem_insert ..
        · rfl
      exact ⟨e.trans same.symm, fine, .inl (by rw [same]; exact ⟨rfl, rfl⟩), nofun⟩
  | «show» j n i k =>
    have cost : Costs (Sum.elim loud fun _ => 0) (relay C F Q (.show j n i k) (W, M)) 0 := by
      simp only [MoulinTables.Wire.relay]
      cases W.kitAt j n i with
      | none => trivial
      | some κ => exact Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (Costs.call le_rfl)
          (fun _ => (copy_quiet C univ Q ..).map) le_rfl) trivial) le_rfl
    have same : Leaves (fun r => core r.2.1.book = core W.book) (relay C F Q (.show j n i k) (W, M)) := by
      simp only [MoulinTables.Wire.relay]
      cases W.kitAt j n i with
      | none => rfl
      | some κ =>
        refine Spend.leaves_seq _ fun _ => ?_
        split
        exacts [Spend.leaves_seq _ fun _ => Spend.leaves_bind (f := fun _ => pure _) (copy_core C univ Q (.reclaim j n i) () W.book) fun _ e => e, rfl]
    have := quiet cost s r hr
    exact ⟨(lawWith_leaves same s r hr).trans (e.trans this.symm), this ▸ f, by rw [this]; exact ⟨rfl, rfl⟩⟩
  | call x named =>
    simp only [MoulinTables.Wire.relay] at hr
    split at hr
    swap
    · cases mem_lawWith_pure.1 hr
      exact ⟨e, f, by cases x <;> first | exact ⟨rfl, rfl⟩ | exact (‹¬ _› trivial).elim⟩
    rename_i ad
    have nc (a u) : x ≠ .commit a u := by rintro rfl; exact ad
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o', ho', hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a₁, k₁⟩ := book _ s o ((lawWith_call (h := G) _ s) ▸ ho)
    have a₂ := lawWith_leaves (copy_core C F Q _ o.1 W.book) _ o' ho'
    have a₃ := quiet (copy_quiet C F Q _ o.1 W.book) _ o' ho'
    have nb (r) : (W.note named o'.1.2 x r).1.book = o'.1.2 := by cases x <;> first | rfl | (cases r <;> rfl)
    have last (z : τ) (a₅ : core (bk z) = core (bk o'.2)) (m) : core (W.note named o'.1.2 x (if MoulinTables.Wire.Late x then o'.1.1 else o.1)).1.book = core (bk z) ∧
        (core (bk z)).Fine ∧ Grows (R := R) (core (bk s)) (core (bk z)) (.call x named) (if MoulinTables.Wire.Late x then o'.1.1 else o.1, m) := by
      rw [nb, a₂, a₅, a₃, a₁, e]
      refine ⟨rfl, next_fine C Q f (k₁ f), ?_⟩
      have := next_same C Q (core (bk s)) nc (keyOf x o.1)
      cases x <;> first | exact this | exact ⟨this, k₁ f rfl⟩
    split at hr
    · rename_i j l chals _
      obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
      have a₅ := quiet (costs_fake C F ..) _ u hu
      cases l with
      | step v =>
        obtain ⟨u', hu', hr⟩ := mem_lawWith_seq.1 hr
        cases mem_lawWith_pure.1 hr
        refine last _ ((quiet (Costs.le (costs_foldlM (a := 0) (fun M i => ?_) _ _) (by simp)) _ u' hu').trans a₅) _
        refine Costs.ite (Costs.bind (a := 0) (b := 0) ⟨le_rfl, fun _ => trivial⟩ (fun z => ?_) le_rfl) trivial
        cases z
        exacts [trivial, costs_unlock C F ..]
      | _ => cases mem_lawWith_pure.1 hr; exact last _ a₅ _
    · cases mem_lawWith_pure.1 hr; exact last _ rfl _

end KeyMoves.OnEngine
