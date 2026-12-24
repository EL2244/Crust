import HelpedWhiteout.Witness.LedgerDecide
/-! # The ledger machine on small types: a copy of the step that computes, and runs as lists of moves -/
noncomputable section
namespace HelpedWhiteout.Book
open Finset Function
variable {n : ℕ} (B : Board n) (keeps : Rule → Bool) (s : St n)

def writeC (p : ℕ) (a : Proc n ℕ Unit Unit) (l : Led n) (e : Saved n ℕ Unit → Ev n) : St n :=
  if keeps .compare → s.disk a.i = a.last then
    { s.put p { a with last := l :: a.last } [e (l :: a.last)] with disk := update s.disk a.i (l :: a.last) }
  else { s with procs := update s.procs p none }
def holdC (a : Proc n ℕ Unit Unit) (rid : ℕ) (h : Option (Held n ℕ Unit Unit)) : Proc n ℕ Unit Unit :=
  { a with held := update a.held rid h }
def closingC (h : Held n ℕ Unit Unit) (j : Unit) : ℕ :=
  (h.report j + if keeps .pending then B.E * #{k ∈ range h.b.K | ∃ t ∈ h.token k, t.bound ≠ none} else 0) ⌈/⌉ B.u
def settledC (t : Triple n ℕ) (R : Option (Finset (Fin n) × (Fin n → Unit → ℕ))) (j : Unit) : ℕ :=
  R.elim (B.E * t.K) fun x => min (B.u * if keeps .largest then x.1.sup (x.2 · j) else
    if h : x.1.Nonempty then x.1.inf' h (x.2 · j) else 0) (B.E * t.K)
def nextC : Mv n → St n
  | .deal p b keep cm => (s.procs p).elim s fun a =>
      let a := { a with nonce := if keeps .spend then none else a.nonce }
      if keeps .room → B.Room b.toOrder then
        writeC keeps s p (holdC a b.rid (some ⟨b, false, fun k => if a.i ∈ b.S ∧ k < b.K then some ⟨cm k, none⟩ else none, 0⟩))
          ⟨b.led.U, insert b.triple b.led.O⟩ (.dealt a.i b · a.old)
      else if keep then writeC keeps s p a b.led (.wrote a.i) else s.put p a
  | .admit p rid all => s.onHeld p rid fun a h => s.put p (holdC a rid (some { h with ready := true })) (if all then [.sure a.i h.b] else [])
  | .reveal p msg rq => s.onHeld p rq.rid fun a h =>
      s.put p (holdC a rq.rid (some { h with token := update h.token rq.k (some ⟨rq.L a.i, rq⟩) })) [.bound a.i h.b msg rq]
  | .answer p rid k e => s.onHeld p rid fun a h => ((h.token k).bind (·.bound)).elim s fun rq =>
      s.put p (holdC a rid (some { h with
        token := update h.token k none, report := h.report + e.getD fun _ => if keeps .spoil then B.E else 0 }))
        (e.toList.map (.answered a.i rq))
  | .close p rid => s.onHeld p rid fun a h =>
      s.put p (if keeps .erase then holdC a rid none else a) [.closed a.i rid (closingC B keeps h)]
  | .settle p t R => (s.procs p).elim s fun a => writeC keeps s p a
      ⟨a.led.U + settledC B keeps t R, if keeps .single then a.led.O.erase t else a.led.O.filter (·.rid ≠ t.rid)⟩ (.wrote a.i)
  | x => next B keeps s x

theorem write_eq : State.write keeps s = writeC keeps s := by
  funext p a l e; unfold State.write writeC; congr
theorem hold_eq : (Proc.hold : Proc n ℕ Unit Unit → _) = holdC := by
  funext a rid h; unfold Proc.hold holdC; congr!
theorem closing_eq : Held.closing B keeps = closingC B keeps := by
  funext h j; unfold Held.closing closingC; congr
theorem settled_eq : settled B keeps = settledC B keeps := by
  funext t R j; unfold settled settledC
  rcases R with _ | x
  · rfl
  · simp only [Option.elim_some]
    congr
    split_ifs with h
    · exact (inf'_eq_csInf_image _ h _).symm
    · rw [not_nonempty_iff_eq_empty.1 h]; simp
theorem next_eq (x : Mv n) : next B keeps s x = nextC B keeps s x := by
  cases x <;> simp only [next, nextC, write_eq, hold_eq, closing_eq, settled_eq] <;> congr!

/-- Each move of the list passes its tests and is ideal, in order from the state. -/
def Plays : St n → List (Mv n) → Prop
  | _, [] => True
  | s, x :: r => (Ok B keeps s x ∧ Ideal B keeps s x) ∧ Plays (nextC B keeps s x) r
instance plays : ∀ (s : St n) (r : List (Mv n)), Decidable (Plays B keeps s r)
  | _, [] => isTrue trivial
  | _, _ :: r => @instDecidableAnd _ _ _ (plays _ r)
theorem Plays.reach {B : Board n} {keeps} {r : List (Mv n)} {s : St n} (p : Plays B keeps s r) (h : Reach B keeps s) :
    Reach B keeps (r.foldl (nextC B keeps) s) := by
  induction r generalizing s with
  | nil => exact h
  | cons x r ih => exact ih p.2 (next_eq B keeps s x ▸ h.step x p.1.1 p.1.2)
/-- The history at the end of a run from the start. -/
def ends (r : List (Mv n)) : List (Ev n) := (r.foldl (nextC B keeps) .start).log
variable (l : List (Ev n))
/-- The list numbers the dealt batches. -/
def LinedBy (bs : List (Bat n)) : Prop := (∀ j b sv o, .dealt j b sv o ∈ l → Dealt B l b → b ∈ bs) ∧ bs.IsChain (InTurn l)
/-- Two batches are dealt, and no party deals twice on one line. -/
def Split (b b' : Bat n) : Prop := b ≠ b' ∧ Dealt B l b ∧ Dealt B l b' ∧
  ∀ j b sv o, Event.dealt j b sv o ∈ l → ∀ j' b' sv' o', Event.dealt j' b' sv' o' ∈ l → j' = j → ¬ sv <:+ sv'.tail
/-- The requests are complete, none was answered under the peak, and their peaks pass the limit. -/
def Over (F : Finset (Req n)) : Prop :=
  (∀ rq ∈ F, Complete B l rq) ∧ (∀ i rq e, Event.answered i rq e ∈ l → B.E ≤ e ()) ∧ B.cap < #F * B.E
instance (bs) : Decidable (LinedBy B l bs) := by unfold LinedBy; infer_instance
instance (b b') : Decidable (Split B l b b') := by unfold Split; infer_instance
instance (F) : Decidable (Over B l F) := by unfold Over; infer_instance
variable {B keeps l}
theorem LinedBy.lined {bs} (h : LinedBy B l bs) : Lined B l :=
  ⟨bs, fun b d => (d.1.choose_spec |> d.2 _).elim fun sv ⟨o, e⟩ => h.1 _ b sv o e d, h.2⟩
theorem Split.not_lined {b b'} (h : Split B l b b') : ¬ Lined B l := by
  rintro ⟨bs, hb, hc⟩
  obtain ⟨ne, d, d', no⟩ := h
  have m := hb b d
  have m' := hb b' d'
  rcases bs with _ | ⟨x, _ | ⟨y, bs⟩⟩
  · simp at m
  · exact ne ((List.mem_singleton.1 m).trans (List.mem_singleton.1 m').symm)
  · obtain ⟨j, sv, o, sv', o', e, e', s⟩ := (List.isChain_cons_cons.1 hc).1
    exact no _ _ _ _ e _ _ _ _ e' rfl s
theorem Over.not_within {F} (h : Over B l F) : ¬ Within B l := fun w => by
  have := w () F (fun _ => B.E) h.1 (fun _ => le_rfl) h.2.1
  rw [sum_const, smul_eq_mul] at this
  exact absurd h.2.2 (not_lt.2 this)
theorem not_counts {r : List (Mv n)} {bs F}
    (h : B.Sound ∧ Plays B keeps .start r ∧ LinedBy B (ends B keeps r) bs ∧ Over B (ends B keeps r) F) : ¬ Counts keeps :=
  fun c => h.2.2.2.not_within (c _ _ _ _ _ B h.1 _ (h.2.1.reach .start) h.2.2.1.lined)
theorem not_shares {r : List (Mv n)} (g : ℕ) {b b'}
    (h : B.Sound ∧ Plays B keeps .start r ∧ (n + B.f + g < 2 * B.m ∧ (Steady B (ends B keeps r) g ∨ Recovers B (ends B keeps r) g)) ∧
      Split B (ends B keeps r) b b') : ¬ Shares keeps :=
  fun c => h.2.2.2.not_lined (c _ _ _ _ _ B h.1 _ (h.2.1.reach .start) ⟨g, h.2.2.1⟩)
theorem not_knows {r : List (Mv n)} {i b}
    (h : B.Sound ∧ Plays B keeps .start r ∧ .sure i b ∈ ends B keeps r ∧ ¬ Dealt B (ends B keeps r) b) : ¬ Knows keeps :=
  fun c => h.2.2.2 (c _ _ _ _ _ B h.1 _ (h.2.1.reach .start) i b h.2.2.1)

/-! ## Words for runs. A batch's digest is also each maker's nonce, and the digest of each honest token is 0. -/
def led (U : ℕ) (O : Finset (Triple n ℕ)) : Led n := ⟨fun _ => U, O⟩
def bat (rid : ℕ) (M S : Finset (Fin n)) (K : ℕ := 1) (l : Led n := .empty) (x : ℕ := rid) : Bat n := ⟨⟨M, S, K, fun _ => x, l⟩, rid⟩
/-- The request at a place, with the digest that the last party, who is corrupt, chose for its token. -/
def req (rid : ℕ) (k c : ℕ := 0) : Req n := ⟨rid, k, fun i => if i.val + 1 = n then c else 0, ()⟩
def deal (p : ℕ) (b : Bat n) : Mv n := .deal p b false fun _ => 0
def bind (p rid : ℕ) (k c : ℕ := 0) : Mv n := .reveal p () (req rid k c)
/-- The processes draw their nonces and deal the batch. -/
def make (ps : List ℕ) (b : Bat n) : List (Mv n) := ps.map (.hello · b.rid) ++ ps.map (deal · b)
/-- The process tests the helpers' tags and binds the request at the first place. -/
def sign (p rid : ℕ) (c : ℕ := 0) : List (Mv n) := [.admit p rid false, bind p rid 0 c]
end HelpedWhiteout.Book
