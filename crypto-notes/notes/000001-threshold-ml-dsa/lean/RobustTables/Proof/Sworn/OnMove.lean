import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Blind
import RobustTables.Proof.Sworn.Follows

/-! # Calls of the hash, moves of the game below, and the short calls -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_maps)
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g g' : Fns Y C} {ε : ℝ}

theorem moved {β : Type} (fine : X.Fine C C' ε) (k : Linked g g') (x : X.Move) (hx : ¬ Gone x) (hm : ∀ y m n, x = .name y m n → Residues m) (f : x.Reply → β)
    (v : x.Reply → X.Front × Set Item × Prop) {O L L' b u N s} (h : Tied C' key g' ((unsign s, O), L, b, ()) ((u, O), L', b, N, s, ()))
    (hv : ∀ r ∈ (fixed (low g') (Firm.move C C' Q key x s)).support, Tracks (v r.1) r.2) :
    Coupled (fun a c => a.1.1 = c.1.1 ∧ Tied C' key g' (a.1.2, a.2) (c.1.2, c.2)) 1 0
      (lawWith (tower extra (byFun g)) ((fun r => (f r.1, r.2, O)) <$> port (routed (Firm.move C C' Q key x (unsign s)))) (L, b, ()))
      (lawWith (tower (own (V := Extra.Val)) (inner C' Q key g')) ((fun r => (f r, v r, O)) <$> port (play x)) (L', b, N, s, ())) := by
  rw [lawWith_map, lawWith_map, tower_port, tower_port, law_byFun, blind p X Y C C' Q key g g' x s k hx, inner_play]
  simp only [PMF.map_comp]
  refine coupled_maps _ fun r hr => ⟨rfl, ?_⟩
  obtain ⟨a, c⟩ := (keeps p X C C' Q ε key (low g') fine).2 x s h.kept hm r hr
  exact ⟨rfl, rfl, h.said, rfl, hv r hr, a, h.books.grow (List.Subset.refl _) c⟩

theorem onMove : OnMove := by
  rintro p X Y C C' Q ε key g g' x fine ok k hx ⟨⟨s₀, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = unsign s := h.state
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rcases hx with ⟨z, rfl⟩ | ⟨x, rfl⟩
  · simp only [left, right, under, Ledger.host, feigned']
    rw [tower_port_map _ _ _ _ _ (lawWith_call (byFun g) (.inl (.inl (.inl (.inl z)))) ()), tower_port_map _ _ _ _ _ (inner_hash C' Q key g' N s z),
      PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨k.base _ (by rintro ⟨l, e | e⟩ <;> cases e), h⟩)
  by_cases hx : Gone x
  · simp only [left, right, under, Ledger.host, feigned', if_pos hx, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  have tr := follows p X C C' Q key (low g')
  by_cases e : ∃ y m n, x = .name y m n
  · obtain ⟨y, m, n, rfl⟩ := e
    simp only [left, right, under, Ledger.host, feigned', if_neg hx]
    refine Coupled.map ((moved fine k (trimmed (.name y m n)) id ?_ (fun _ => some ()) (fun _ => (u.1.note u.2.1 (trimmed (.name y m n)), u.2)) h
      fun r hr => (tr _ s u h.tracks r hr).1 _ _ _ rfl).mono (fun _ _ e => .inr e) le_rfl le_rfl)
    rintro _ _ _ ⟨⟩
    exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · have e' : ∀ y m n, x ≠ .name y m n := fun y m n c => e ⟨y, m, n, c⟩
    have a : Ledger.host C' Q key (.inr (.move x)) (unsign s, O₀) = (fun r => (some r.1, r.2, O₀)) <$> port (routed (Firm.move C C' Q key x (unsign s))) := by
      cases x <;> first | exact if_neg hx | exact (e' _ _ _ rfl).elim
    have c : feigned' C' (.inr (.move x)) (u, O₀) = (fun r => (some r, (u.1, seenBy u.2 x r), O₀)) <$> port (play x) := by
      cases x <;> first | exact if_neg hx | exact (e' _ _ _ rfl).elim
    simp only [left, right, under, a, c]
    exact Coupled.map ((moved fine k x hx (fun y m n c => (e' y m n c).elim) some (fun r => (u.1, seenBy u.2 x r)) h
      fun r hr => (tr _ s u h.tracks r hr).2 e').mono (fun _ _ e => .inr e) le_rfl le_rfl)

theorem onSmall : OnSmall := by
  rintro p X Y C C' Q ε key g g' x fine ok k hx ⟨⟨s₀, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = unsign s := h.state
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rcases hx with ⟨z, rfl⟩ | rfl | rfl | ⟨j, rfl⟩ | ⟨a, w, rfl⟩ <;> rw [left_deed (fun _ e => by cases e), right_deed (fun _ e => by cases e)] <;>
    simp only [deed]
  · erw [tower_port_map _ _ _ _ _ (true_extra (.inl z) ()), PMF.pure_map]
    by_cases e : ∃ l e u, z = .pad l e u
    · obtain ⟨l, e, v, rfl⟩ := e
      have w := k.pad l e v
      by_cases c : Meets C e ∧ v = keysIn g' e
      · have : lawWith (inner C' Q key g') ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s, ()) = .pure (latesOf (low g') (.inl (.known l)) e, N, s, ()) := by
          simp only [falsePorts]
          rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
          erw [false_late]; exact PMF.pure_map _ _
        rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
        exact .pure (.inr ⟨w.trans ((if_pos c.2).trans (if_pos c.1)), h⟩)
      · have : lawWith (inner C' Q key g') ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s, ()) =
            .pure (more g' (.pad l e v), ⟨.pad l e v, more g' (.pad l e v)⟩ :: N, s, ()) := by
          simp only [falsePorts]
          rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
          exact inner_more ..
        rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
        by_cases d : v = keysIn g' e
        · subst d
          exact .pure (.inl (.inr (.inr ⟨l, e, _, List.mem_cons_self, fun m => c ⟨m, rfl⟩⟩)))
        · exact .pure (.inr ⟨w.trans (if_neg d), h.note (List.subset_cons_self ..)⟩)
    · have e' : ∀ l e u, z ≠ .pad l e u := fun l w u c => e ⟨l, w, u, c⟩
      rw [tower_port_map _ _ _ _ _ (false_more u.1 e' N s), PMF.pure_map]
      exact .pure (.inr ⟨k.rest z e', h.note (subset_noted ..)⟩)
  · erw [tower_port_map _ _ _ _ _ (true_extra (.inr ()) ()), tower_port_map _ _ _ _ _ (inner_keys C' Q key g' N s), PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨congrArg (fun t : PairKeys X => fun e => if Meets C e then t e else 0) k.keys, h⟩)
  · rw [lawWith_map, lawWith_map, tower_keys, tower_keys]
    simp only [PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  · split_ifs with e
    · rw [lawWith_map, lawWith_map, tower_show, tower_show]
      simp only [PMF.pure_map]
      refine .pure (.inr ⟨rfl, rfl, rfl, h.said, rfl, h.tracks, h.kept, h.books.fair, ?_, h.books.signed, h.books.proved, h.books.first⟩)
      rintro l (rfl | c)
      exacts [e, h.books.shown l c]
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, h⟩)
  · simp only [lawWith_pure, PMF.pure_map]
    have c {y} (e : O₀.fixed = some y) : some (O₀.fixed.getD (a, w)) = some y := by rw [e]; rfl
    exact .pure (.inr ⟨trivial, rfl, rfl, h.said, rfl, h.tracks, h.kept, h.books.fair, h.books.shown,
      fun j m e => (h.books.signed j m e).imp_left fun ⟨x₁, x₂, x₃, x₄, x₅, y₁, y₂, y₃, y₄⟩ => ⟨x₁, x₂, x₃, x₄, x₅, y₁, y₂, c y₃, y₄⟩, h.books.proved,
      fun j sm y e => let ⟨x₁, x₂, y₁, y₂, y₃, y₄, y₅⟩ := h.books.first j sm y e; ⟨x₁, x₂, y₁, y₂, y₃, c y₄, y₅⟩⟩)

end RobustTables.Sworn
