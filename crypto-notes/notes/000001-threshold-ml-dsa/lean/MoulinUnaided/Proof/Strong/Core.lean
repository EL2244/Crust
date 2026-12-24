import MoulinUnaided.Statement.Strong
import MoulinUnaided.Proof.Core.All
import Common.Hops.Proof.Basic
/-! # The core's list of answered marks holds each mark that the ideal signer released -/
noncomputable section
namespace MoulinUnaided.Strong
open Common Moulin Finset Classical Function MoulinUnaided.Core
open IdealSigner (Oracle)
open IdealSigner.Strong (entry)
open scoped ENNReal
variable {α : Type} (O : Table) (Q : Caps)
attribute [local irreducible] pick digest

/-! ## The two hosts with their books -/
abbrev Ideal := IdealSigner.Strong.Book
def booked (s : Pair) (x : IdealSigner.Call) (σ : IdealSigner.State × Ideal) :
    Prog Oracle Oracle.Answer (x.Reply × IdealSigner.State × Ideal) :=
  (fun y => (y.1, y.2, σ.2.note (entry y.2 x) x y.1)) <$> IdealSigner.answer Q.signer s x σ.1
def srv' (s : Pair) (p : Boxed α) (σ : IdealSigner.State × Ideal) := fixed O (p.serve (booked Q s) σ)
def both' (x : Call) (z : Joint × Ideal) : PMF (x.Reply × Joint × Ideal) :=
  (srv' O Q z.1.s (simulate Q x (z.1.p, z.1.n)) (z.1.box, z.2)).map fun r => (r.1.1, ⟨r.1.2.1, r.1.2.2, z.1.s, r.2.1⟩, r.2.2)
theorem srv'_fst (s) (p : Boxed α) (σ) : (srv' O Q s p σ).map (fun r => (r.1, r.2.1)) = srv O Q s p σ.1 := by
  rw [srv', srv, ← fix_map]
  exact congrArg _ (serve_abs (h := booked Q s) Prod.fst (fun x σ => by rw [booked, Functor.map_map]; exact id_map _) p σ)
theorem both'_fst (x z) : (both' O Q x z).map (fun r => (r.1, r.2.1)) = both O Q x z.1 := by
  rw [both_eq, ← srv'_fst O Q z.1.s _ (z.1.box, z.2), both', PMF.map_comp, PMF.map_comp]; rfl
theorem srv'_bind {β : Type} (s) (p : Boxed α) (f : α → Boxed β) (σ) :
    srv' O Q s (p >>= f) σ = (srv' O Q s p σ).bind fun r => srv' O Q s (f r.1) r.2 := by
  rw [srv', serve_seq, fix_bind]; rfl
theorem srv'_call (s) (x : IdealSigner.Call) (σ) : srv' O Q s (call x) σ =
    (srv O Q s (call x) σ.1).map fun y => (y.1, y.2, σ.2.note (entry y.2 x) x y.1) := by
  rw [srv', serve_call, booked, fix_map, srv_call]
def markAt (p : Public) : Call → Option (Bytes × Bytes)
  | .test sid a W => match p.batch sid, p.tries sid a with
    | some (_, _, pub, _), .opened msg => (pickAt O (p.key.getD default) msg (unpack W + pub a)).map (msg, ·.ct)
    | _, _ => none
  | _ => none
theorem fix_mark (p x) : fixed O (mark p x) = .pure (markAt O p x) := by
  cases x <;> try rfl
  simp only [mark, markAt]; split
  · simp only [*, fix_map, fix_pickOn, PMF.pure_map]
  · rename_i h; split
    · exact (h _ _ _ _ _ ‹_› ‹_›).elim
    · rfl
theorem fix_answer (x σ) : fixed O (answer Q x σ) = (real O Q x σ.1).map fun y => (y.1, y.2, σ.2.note (markAt O σ.1.1 x) x y.1) := by
  rw [answer, fix_bind, fix_mark, PMF.pure_bind, fix_bind]; rfl

/-! ## Programs that make calls of some kinds only -/
def Asks (ok : IdealSigner.Call → Prop) : Boxed α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks ok (k b)
  | .ask x k => ok x ∧ ∀ r, Asks ok (k r)
variable {ok : IdealSigner.Call → Prop}
theorem Asks.bind {β : Type} {p : Boxed α} {f : α → Boxed β} (h : Asks ok p) (h' : ∀ a, Asks ok (f a)) : Asks ok (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Asks.each {n : ℕ} {f : Fin n → Boxed α} (h : ∀ i, Asks ok (f i)) : Asks ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h _).bind fun _ => (ih fun _ => h _).bind fun _ => trivial
theorem Asks.one {x : IdealSigner.Call} (h : ok x) : Asks ok (call x : Boxed x.Reply) := ⟨h, fun _ => trivial⟩
theorem Asks.check (c : Prop) : Asks ok (checkValue c) := by unfold checkValue; split_ifs; exacts [trivial, fun _ => trivial]
theorem Asks.pick (h : ∀ z, ok (.oracle z)) (key msg w) : Asks ok (pickOn viaBox key msg w) := by
  unfold pickOn
  refine Asks.bind (Asks.one (h _)) fun _ => Asks.bind ?_ fun _ => ?_
  · unfold digest; exact ⟨h _, fun _ => ⟨h _, fun _ => trivial⟩⟩
  unfold Moulin.pick
  refine Asks.bind (Asks.each fun _ => ?_) fun _ => Asks.bind (Asks.each fun _ => ?_) fun _ => ?_
  exacts [⟨h _, fun _ => trivial⟩, ⟨h _, fun _ => trivial⟩, trivial]
theorem asks_keep {I : IdealSigner.State × Ideal → Prop} {s} (hI : ∀ x σ, ok x → I σ → Leaves (I ·.2) (booked Q s x σ)) {p : Boxed α}
    (h : Asks ok p) : ∀ σ, I σ → ∀ r ∈ (srv' O Q s p σ).support, I r.2 := by
  induction p with
  | ret a => intro σ i b hb; cases (PMF.mem_support_pure_iff _ _).1 hb; exact i
  | draw d k ih => intro σ i b hb; obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb; exact ih c (h c) σ i b hc
  | ask x k ih =>
    intro σ i b hb
    rw [show srv' O Q s (.ask x k) σ = _ from fix_bind O (booked Q s x σ) _] at hb
    obtain ⟨c, hc, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c.1 (h.2 c.1) c.2 (fix_leaves O (hI x σ h.1 i) c hc) b hb
/-- Calls that write nothing in the book, and those that also move no attempt. -/
def Unbooked : IdealSigner.Call → Prop | .commit .. | .release .. => False | _ => True
def Still : IdealSigner.Call → Prop | .commit .. | .test .. | .release .. => False | _ => True
theorem book_stays {s K} {p : Boxed α} (h : Asks Unbooked p) (σ) : ∀ r ∈ (srv' O Q s p (σ, K)).support, r.2.2 = K :=
  asks_keep O Q (I := (·.2 = K)) (fun x σ hx e => leaves_map _ fun _ => by cases x <;> first | exact e | exact hx.elim) h _ rfl
theorem held_stays {s K σ₀} {p : Boxed α} (h : Asks Still p) : ∀ r ∈ (srv' O Q s p (σ₀, K)).support,
    r.2.2 = K ∧ ∀ no j τ, σ₀.attempt no j = some τ → r.2.1.attempt no j = some τ := by
  refine asks_keep O Q (I := fun σ => σ.2 = K ∧ ∀ no j τ, σ₀.attempt no j = some τ → σ.1.attempt no j = some τ) (fun x σ hx e => ?_) h _
    ⟨rfl, fun _ _ _ => id⟩
  refine Hop.leaves_bind (P := fun y : x.Reply × IdealSigner.State => ∀ no j τ, σ.1.attempt no j = some τ → y.2.attempt no j = some τ) ?_
    fun y u => ⟨by cases x <;> first | exact e.1 | exact hx.elim, fun no j τ c => u no j τ (e.2 no j τ c)⟩
  cases x <;> simp only [IdealSigner.answer] <;> try exact hx.elim
  case oracle z => exact leaves_map _ fun _ _ _ _ => id
  case mask => split_ifs; exacts [leaves_seq _ fun _ _ _ _ => id, fun _ _ _ => id]
  case seed => split; exacts [leaves_seq _ fun _ _ _ _ => id, fun _ _ _ => id]
  case sums => split; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ _ _ _ => id, fun _ _ _ => id]
  case publish => split; exacts [leaves_seq _ fun _ => leaves_seq _ fun _ _ _ _ => id, fun _ _ _ => id]
  case block =>
    split_ifs
    swap; · exact fun _ _ _ => id
    refine leaves_seq _ fun _ => leaves_seq _ fun _ no j τ c => ?_
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 c
    simp only [IdealSigner.State.attempt, List.lookup_append, hb, Option.some_or, Option.map_some]

/-! ## The link between the books -/
structure Linked (J : Joint) (K : Ideal) (B : Book) : Prop where
  released : ∀ e ∈ K.released, (e.msg, e.ct) ∈ B.answered
  opened : ∀ sid a, ∀ e ∈ K.opened (block sid (J.size sid) a.1, a.2), match J.p.tries sid a with
    | .opened msg => e.msg = msg ∧ ∃ p, (J.held sid a).stage = .opened (some p) ∧ p.ct = e.ct
    | .tested .. | .masked _ => (J.n.tries sid a).ok → B.marked (sid, a) = some (e.msg, e.ct)
    | _ => True
variable {O Q} {J J' : Joint} {K : Ideal} {B : Book}
/-- The calls on key generation, resharing and batches. -/
def Calm : Call → Prop | .commit .. | .test .. | .mask .. | .respond .. => False | _ => True
theorem calm_asks {x} (h : Calm x) (σ) : Asks Still (simulate Q x σ) := by
  obtain ⟨p, n⟩ := σ
  cases x <;> simp only [simulate] <;> try exact h.elim
  case oracle => exact ⟨trivial, fun _ => trivial⟩
  case keying sid old =>
    cases old <;> split_ifs <;> first | trivial | contradiction | skip
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩⟩
  case seed =>
    split
    · refine (Asks.check _).bind fun _ => ?_
      split; exacts [⟨trivial, fun _ => trivial⟩, trivial]
    · trivial
  case opened => split; exacts [⟨trivial, fun _ => (Asks.check _).bind fun _ => trivial⟩, trivial]
  case batch =>
    split_ifs
    · refine Asks.bind (Asks.each fun _ => ?_) fun _ => ?_
      exacts [⟨trivial, fun _ => trivial⟩, fun _ => trivial]
    · trivial
  case loaded => split; exacts [(Asks.check _).bind fun _ => trivial, trivial]
theorem calm_leaves {x} (h : Calm x) (p : Public) (n : Notes) : Leaves (fun r => r.2.1.tries = p.tries ∧ ∀ sid, (p.batch sid).isSome →
    (r.2.1.batch sid).map (·.2.1) = (p.batch sid).map (·.2.1) ∧ r.2.2.tries sid = n.tries sid) (simulate Q x (p, n)) := by
  have same : p.tries = p.tries ∧ ∀ sid, (p.batch sid).isSome →
    (p.batch sid).map (·.2.1) = (p.batch sid).map (·.2.1) ∧ n.tries sid = n.tries sid := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  cases x <;> simp only [simulate] <;> try exact h.elim
  case oracle z => exact leaves_map _ fun _ => same
  case keying sid old => split_ifs <;> first | exact same | (repeat (first | exact same | refine leaves_seq _ fun _ => ?_))
  case seed sid D sd τ =>
    split
    · rename_i gen _
      refine leaves_seq _ fun _ => ?_
      split
      · exact leaves_seq _ fun _ => by cases gen <;> exact same
      · cases gen <;> exact same
    · exact same
  case opened =>
    split
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
      simp only [Public.finish]; split <;> exact same
    · exact same
  case batch sid old k a pub =>
    split_ifs with c
    · refine leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, fun j hj => ?_⟩
      have : j ≠ sid := by rintro rfl; rw [c.1] at hj; cases hj
      exact ⟨congrArg _ (update_of_ne this ..), update_of_ne this ..⟩
    · exact same
  case loaded sid D dw τ =>
    split
    · rename_i e
      refine leaves_seq _ fun _ => ⟨rfl, fun j _ => ⟨?_, rfl⟩⟩
      by_cases c : j = sid
      · subst c; simp only [Public.setBatch, update_self, e, Option.map_some]
      · exact congrArg _ (update_of_ne c ..)
    · exact same
theorem Linked.moves (L : Linked J K B) {sid a} (m : J.Moves J' sid a) {K' : Ideal} {B' : Book}
    (rel : ∀ e ∈ K'.released, (e.msg, e.ct) ∈ B'.answered)
    (off : ∀ c, c ≠ (block sid (J.size sid) a.1, a.2) → K'.opened c = K.opened c) (off' : ∀ c, c ≠ (sid, a) → B'.marked c = B.marked c)
    (here : ∀ e ∈ K'.opened (block sid (J.size sid) a.1, a.2), match J'.p.tries sid a with
      | .opened msg => e.msg = msg ∧ ∃ p, (J'.held sid a).stage = .opened (some p) ∧ p.ct = e.ct
      | .tested .. | .masked _ => (J'.n.tries sid a).ok → B'.marked (sid, a) = some (e.msg, e.ct)
      | _ => True) : Linked J' K' B' := by
  refine ⟨rel, fun sid' a' => ?_⟩
  rw [m.size]
  by_cases c : sid' = sid ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := c; exact here
  · rw [off _ fun e => c ⟨(block_inj (Prod.mk.inj e).1).1, Prod.ext (block_inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2⟩, m.p.tries _ _ c,
      m.held_other c, m.notes _ _ c, off' _ fun e => c (Prod.mk.inj e)]
    exact L.opened sid' a'
theorem Linked.step (F : J.Facts O Q) (L : Linked J K B) (x : Call) :
    ∀ r ∈ (both' O Q x (J, K)).support, Linked r.2.1 r.2.2 (B.note (markAt O J.p x) x r.1) := by
  intro r hr
  have hr' : (r.1, r.2.1) ∈ (both O Q x J).support := both'_fst O Q x (J, K) ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  have refused {y : x.Reply} (e : simulate Q x (J.p, J.n) = pure (y, J.p, J.n)) (n : ∀ e, B.note e x y = B) :
      Linked r.2.1 r.2.2 (B.note (markAt O J.p x) x r.1) := by
    rw [both', e, show srv' O Q _ (pure _) _ = PMF.pure _ from rfl, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    rw [hr, n]; exact L
  have stays (h : Asks Unbooked (simulate Q x (J.p, J.n))) : r.2.2 = K := by
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact book_stays O Q h _ c hc
  by_cases calm : Calm x
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, b⟩ := held_stays O Q (calm_asks calm _) c hc
    obtain ⟨d, e⟩ := (srv_leaves O Q J.s (I := fun _ => True) (fun _ _ _ => leaves_true _) (calm_leaves calm J.p J.n) J.box trivial
      (c.1, c.2.1) (srv'_fst O Q J.s _ (J.box, K) ▸ (PMF.mem_support_map_iff ..).2 ⟨c, hc, rfl⟩)).1
    rw [show B.note (markAt O J.p x) x c.1.1 = B by cases x <;> first | rfl | exact calm.elim]
    refine ⟨a ▸ L.released, fun sid k => ?_⟩
    dsimp only at d e ⊢
    rcases ready_or J.p sid k with ⟨old, z, pub, u, dw, hb⟩ | n
    swap; · rw [d, F.idle sid n k]; exact fun _ _ => trivial
    obtain ⟨e1, e2⟩ := e sid (by rw [hb]; rfl)
    have s : Joint.size ⟨c.1.2.1, c.1.2.2, J.s, c.2.1⟩ sid = J.size sid := congrArg (·.getD .small) e1
    have h : Joint.held ⟨c.1.2.1, c.1.2.2, J.s, c.2.1⟩ sid k = J.held sid k := by
      rw [Joint.held, s, Joint.size_of hb, b _ _ _ (F.held hb k)]; rfl
    rw [s, a, d, h, e2]; exact L.opened sid k
  rcases x with _ | _ | _ | _ | _ | _ | ⟨sid, a, msg⟩ | ⟨sid, a, W⟩ | ⟨sid, a, v⟩ | ⟨sid, a, σ, known⟩ <;> try exact (calm trivial).elim
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ J.p.tries sid a = .fresh ∧ J.p.signed.length < Q.attempts
    swap; · exact refused ((commit_refused (O := O) c).2 _) fun _ => rfl
    obtain ⟨⟨old, k, pub, d, dw, hb⟩, ht, cap⟩ := c
    have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
    simp only [Joint.Fits, ht] at fit
    have h := F.held hb a
    obtain ⟨mu, e⟩ := srv_commit (s := J.s) (msg := msg) (F.kept_key (F.batch _ _ _ _ _ hb).1) h fit
      (by rwa [← F.log.1, List.length_map] at cap) (dw a - (J.n.tries sid a).dw) (pub a)
    simp only [both', simulate, hb, ht, if_pos cap, srv'_bind] at hr
    rw [srv'_call O Q J.s (.commit ..), e, PMF.pure_map, PMF.pure_bind, show srv' O Q _ (pure _) _ = PMF.pure _ from rfl, PMF.pure_map,
      PMF.mem_support_pure_iff] at hr
    subst hr
    obtain rfl := Joint.size_of hb
    generalize pickAt O _ msg _ = pk
    generalize pack _ - (J.n.tries sid a).dw = mw
    refine L.moves (J.moves_move (st := .opened msg) (l := msg :: J.p.signed) (x := { J.n.tries sid a with mw := mw }) (z := .opened pk)
      (lg := (msg, mu) :: J.box.log) h rfl) L.released (fun c n => update_of_ne n ..) (fun _ _ => rfl) fun y hy => ?_
    rw [Joint.held_move h]
    simp only [Joint.move, Public.setTry, update_self]
    simp only [IdealSigner.Strong.Book.note, update_self, entry, List.head?_cons] at hy
    erw [attempt_set, h] at hy
    cases pk <;> simp at hy
    subst hy; exact ⟨rfl, _, rfl, rfl⟩
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ msg, J.p.tries sid a = .opened msg
    swap; · exact refused ((test_refused (O := O) c).2 _) fun _ => rfl
    obtain ⟨⟨old, k, pub, d, dw, hb⟩, msg, ht⟩ := c
    rw [stays (by
      simp only [simulate, hb, ht]
      exact (Asks.pick (fun _ => trivial) ..).bind fun r => by cases r; exacts [trivial, ⟨trivial, fun _ => trivial⟩])]
    cases hp : pickAt O (J.p.key.getD default) msg (unpack W + pub a) with
    | none =>
      rw [both_test_none hb ht hp, PMF.mem_support_pure_iff] at hr'
      obtain ⟨e1, e2⟩ := Prod.mk.inj hr'
      rw [e1, e2]
      exact L.moves (J.moves_same .done) L.released (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by simp only [Public.setTry_self]
    | some c =>
      rw [both_test_some F hb ht hp, PMF.mem_support_pure_iff] at hr'
      obtain ⟨e1, e2⟩ := Prod.mk.inj hr'
      rw [e1, e2]
      have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
      simp only [Joint.Fits, ht] at fit
      refine L.moves (J' := J.tested O sid a W (dw a) (pub a) msg c.c) (B' := B.note (markAt O J.p (.test sid a W)) (.test sid a W) (some _)) (J.moves_move (Joint.size_of hb ▸ F.held hb a) rfl)
        L.released (fun _ _ => rfl) (fun c n => update_of_ne n ..) fun y hy => ?_
      have o := L.opened sid a y hy
      simp only [ht] at o
      obtain ⟨m, p, st, ct⟩ := o
      simp only [Joint.tested, Joint.move, Public.setTry, Notes.setTry, update_self, Book.note, markAt, hb, ht, hp, Option.map_some]
      rintro rfl
      cases (IdealSigner.Stage.opened.inj (st.symm.trans fit.2)).trans hp
      rw [m, ct]
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ W c, J.p.tries sid a = .tested W c
    swap; · exact refused ((mask_refused (O := O) c).2 _) fun _ => rfl
    obtain ⟨⟨old, k, pub, d, dw, hb⟩, W, c, ht⟩ := c
    rw [stays (by simp only [simulate, hb, ht]; exact fun _ => trivial)]
    rw [both_mask hb ht, PMF.mem_support_map_iff] at hr'
    obtain ⟨y, -, e⟩ := hr'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1, ← e2]
    refine L.moves (J' := J.masked sid a c v y) (J.moves_still rfl) L.released (fun _ _ => rfl) (fun _ _ => rfl) fun z hz => ?_
    have o := L.opened sid a z hz
    simp only [ht] at o
    simp only [Joint.masked, Public.setTry_self, Notes.setTry_self]
    exact fun u => o u.1
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ c, J.p.tries sid a = .masked c
    swap; · exact refused ((respond_refused (O := O) c).2.1 _) fun _ => rfl
    obtain ⟨⟨old, k, pub, d, dw, hb⟩, c, ht⟩ := c
    obtain ⟨J', m, hp, -, e⟩ := both_respond (σ := σ) (known := known) F hb ht
    rw [e, PMF.mem_support_map_iff] at hr'
    obtain ⟨y, -, e⟩ := hr'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have book : r.2.2.opened = K.opened ∧ ∀ z ∈ r.2.2.released, z ∈ K.released ∨
        (J.n.tries sid a).ok ∧ K.opened (block sid k a.1, a.2) = some z := by
      by_cases go : (J.n.tries sid a).ok ∧ σ = (J.n.tries sid a).sum
      swap; · rw [stays (by simp only [simulate, hb, ht, if_neg go]; exact fun _ => trivial)]; exact ⟨rfl, fun _ => .inl⟩
      simp only [both', simulate, hb, ht, if_pos go, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind, srv'_bind] at hr
      rw [srv'_call O Q J.s (.release ..)] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, hv, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      obtain ⟨v', hv', hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
      cases (PMF.mem_support_pure_iff ..).1 hu
      rw [book_stays O Q (by cases y.1.join; exacts [fun _ => trivial, trivial]) _ v' hv']
      rcases y with ⟨_ | _ | _, _⟩
      exacts [⟨rfl, fun _ => .inl⟩, ⟨rfl, fun _ => .inl⟩,
        ⟨rfl, fun z hz => (List.mem_append.1 hz).symm.imp_right fun q => ⟨go.1, Option.mem_toList.1 q⟩⟩]
    rw [← e1, ← e2]
    refine L.moves m (fun z hz => List.mem_append.2 ((book.2 z hz).symm.imp (fun q => ?_) (L.released z))) (fun _ _ => by rw [book.1])
      (fun _ _ => rfl) fun _ _ => by rw [hp, Public.setTry_self]; trivial
    have o := L.opened sid a z (Joint.size_of hb ▸ q.2)
    simp only [ht] at o
    exact Option.mem_toList.2 (o q.1)

/-! ## The run -/
variable (O Q)
abbrev Rest := Prog Call Call.Reply ((Bytes × Sig) × Sig)
def realS (k : Rest) (σ : (Public × Secrets) × Book) : ℝ≥0∞ := Hop.val (fun x σ => fixed O (answer Q x σ))
  (fun a σ => fixed O (wins a σ.1.1.key σ.2.answered) true) k σ
def idealS (k : Rest) (z : Joint × Ideal) : ℝ≥0∞ := Hop.val (both' O Q) (fun a z => fixed O
  (IdealSigner.Strong.wins (call <| Oracle.hash ·) .message (⟨some a.1, z.1.n.guesses⟩, a.2) z.1.box.key z.2.released) true) k z
theorem realS_le (k : Rest) (σ) : realS O Q k σ ≤ 1 := mean_le_one _ fun _ => PMF.coe_le_one _ _
theorem realS_ask (x : Call) (k : x.Reply → Rest) (σ B) :
    realS O Q (.ask x k) (σ, B) = mean (real O Q x σ) fun r => realS O Q (k r.1) (r.2, B.note (markAt O σ.1 x) x r.1) := by
  refine (Hop.val_ask ..).trans ?_
  rw [fix_answer]; exact mean_map ..
theorem realS_draw {β : Type} (d : PMF β) (k : β → Rest) (σ) :
    realS O Q (.draw d k) σ = mean d fun b => realS O Q (k b) σ := Hop.val_draw ..
theorem idealS_ask (x : Call) (k : x.Reply → Rest) (z) :
    idealS O Q (.ask x k) z = mean (both' O Q x z) fun r => idealS O Q (k r.1) r.2 := Hop.val_ask ..
theorem idealS_draw {β : Type} (d : PMF β) (k : β → Rest) (z) :
    idealS O Q (.draw d k) z = mean d fun b => idealS O Q (k b) z := Hop.val_draw ..
variable {O Q}
theorem mem_both {x : Call} {z r} (h : r ∈ (both' O Q x z).support) : (r.1, r.2.1) ∈ (both O Q x z.1).support :=
  both'_fst O Q x z ▸ (PMF.mem_support_map_iff ..).2 ⟨r, h, rfl⟩
theorem realS_agree (k : Rest) : ∀ B p u u', Agree p u u' → realS O Q k ((p, u), B) = realS O Q k ((p, u'), B) := by
  induction k with
  | ret a => intro B p u u' _; simp only [realS, Hop.val_ret]
  | draw d k ih => intro B p u u' h; simp only [realS_draw, ih _ B p u u' h]
  | ask x k ih =>
    intro B p u u' h
    rw [realS_ask, realS_ask]
    exact (steps x O Q).2.2 p u u' h _ ⟨fun _ => realS_le .., fun a => ih a (B.note (markAt O p x) x a)⟩
theorem wins_ideal (a : (Bytes × Sig) × Sig) (gs l pk t) :
    fixed O (IdealSigner.Strong.wins (call <| Oracle.hash ·) .message (⟨some a.1, gs⟩, a.2) (some (pk, t)) l) =
      (fixed O (accepts (call <| Oracle.hash ·) 55 pk a.1.1 a.1.2)).bind fun ok => (fixed O (accepts (call <| Oracle.hash ·) 55 pk a.1.1 a.2)).map
        fun ok' => decide ((ok ∧ ((∀ x ∈ l, ¬ (x.msg = a.1.1 ∧ x.ct = a.1.2.ct)) ∨ ok' ∧ a.2.ct = a.1.2.ct ∧ a.2 ≠ a.1.2)) ∨
          ∃ g ∈ gs, IdealSigner.ValidKey pk.A t g) := by
  simp only [IdealSigner.Strong.wins, Option.elim, fix_bind, fix_digest, fix_pure, PMF.pure_bind, PMF.bind_bind, IdealSigner.Strong.New,
    PMF.map, comp_def]
  congr! 6
theorem found_strong (k : Rest) : ∀ (J : Joint) K, J.Facts O Q → J.Found → idealS O Q k (J, K) = 1 := by
  induction k with
  | ret a =>
    rintro J K - ⟨⟨pk, t⟩, hk, g, hg, v⟩
    have e : ∃ g ∈ J.n.guesses, IdealSigner.ValidKey pk.A t g := ⟨g, hg, v⟩
    rw [idealS, Hop.val_ret, show J.box.key = _ from hk, wins_ideal]
    simp only [e, or_true, decide_true, show (fun _ : Prop => true) = const _ true from rfl, PMF.map_const, PMF.bind_const, PMF.pure_apply_self]
  | draw d k ih => intro J K F h; exact (idealS_draw ..).trans ((mean_congr _ fun b _ => ih b J K F h).trans (mean_const _ 1))
  | ask x k ih =>
    intro J K F h
    rw [idealS_ask]
    refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 1)
    have hr' := mem_both hr
    exact ih r.1 r.2.1 r.2.2 ((steps x O Q).2.1 J F _ hr').1 (found_stays F h hr')
theorem last_strong (a) (F : J.Facts O Q) (L : Linked J K B) (u) : realS O Q (.ret a) ((J.p, u), B) ≤ idealS O Q (.ret a) (J, K) := by
  simp only [realS, idealS, Hop.val_ret, wins]
  cases e : J.p.key with
  | none => simp [fix_pure]
  | some k =>
    rw [F.key k e, wins_ideal]
    simp only [Option.elim, fix_bind, fix_pure]
    rw [fix_call, PMF.pure_bind, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ok => mul_le_mul_right ?_ _
    rw [PMF.map, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ok' => mul_le_mul_right ?_ _
    by_cases h : ok ∧ ((a.1.1, a.1.2.ct) ∉ B.answered ∨ ok' ∧ a.2.ct = a.1.2.ct ∧ a.2 ≠ a.1.2)
    · have : ok ∧ ((∀ x ∈ K.released, ¬ (x.msg = a.1.1 ∧ x.ct = a.1.2.ct)) ∨ ok' ∧ a.2.ct = a.1.2.ct ∧ a.2 ≠ a.1.2) :=
        ⟨h.1, h.2.imp_left fun n x hx c => n (c.1 ▸ c.2 ▸ L.released x hx)⟩
      simp only [comp, decide_eq_true h, decide_eq_true (Or.inl this), le_refl]
    · simp only [decide_eq_false h, PMF.pure_apply_of_ne false true (by decide), zero_le]
theorem run_strong (k : Rest) : ∀ (J : Joint) K B (l : List ℕ), J.Facts O Q → Linked J K B → Covers l J.p →
    mean (noise l) (fun ν => mean (unif F) fun χ => realS O Q k ((J.p, J.plus O χ ν), B)) ≤ idealS O Q k (J, K) + budget Q J.p * unit := by
  induction k with
  | ret a => intro J K B l F L _; exact (mean_le _ fun _ _ => mean_le _ fun _ _ => last_strong a F L _).trans le_self_add
  | draw d k ih =>
    intro J K B l F L c
    simp only [realS_draw, idealS_draw]
    rw [← mean_add_const, mean_congr _ fun ν _ => mean_comm .., mean_comm]
    exact mean_mono _ fun b _ => ih b J K B l F L c
  | ask x k ih =>
    intro J K B l F L c
    have wide : mean (noise l) (fun ν => mean (unif Moulin.F) fun χ => realS O Q (.ask x k) ((J.p, J.plus O χ ν), B)) =
        mean (noise (x.sid :: l)) fun ν => mean (unif Moulin.F) fun χ => realS O Q (.ask x k) ((J.p, J.plus O χ ν), B) := by
      by_cases m : x.sid ∈ l
      · exact (noise_redraw m _).symm
      · rw [mean_noise_cons]
        refine congrArg _ (funext fun ν => ?_)
        simp only [← realS_agree _ _ _ _ _ (agree_unused J _ ν (c _ m) _), mean_const]
    let G (r : x.Reply × Public × Secrets) := realS O Q (k r.1) (r.2, B.note (markAt O J.p x) x r.1)
    have fair : Fair G := ⟨fun _ => realS_le .., fun a => realS_agree (k a) (B.note (markAt O J.p x) x a)⟩
    rw [wide, mean_noise_cons, idealS_ask]
    refine (mean_mono _ fun ν _ => (le_of_eq ?_).trans ((steps x O Q).1 J F ν G fair)).trans ?_
    · rw [mean_unif_prod (α := Moulin.F), mean_comm]; simp only [realS_ask, G]
    rw [mean_add_const, mean_comm, ← both'_fst O Q x (J, K), mean_map, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    have hr' := mem_both hr
    obtain ⟨F', pay⟩ := (steps x O Q).2.1 J F _ hr'
    by_cases fd : r.2.1.Found
    · simp only [after, if_pos fd, mean_const, show idealS O Q (k r.1) r.2 = 1 from found_strong _ _ r.2.2 F' fd]
      exact add_le_add le_rfl (mul_le_mul_left (le_add_self.trans pay) _)
    · have c' : Covers (x.sid :: l) r.2.1.p := fun i hi => by
        rw [List.mem_cons, not_or] at hi
        obtain ⟨a, b⟩ := (both_only hr').1.1 i hi.1
        exact ⟨a.trans (c i hi.2).1, b.trans (c i hi.2).2⟩
      have := ih r.1 r.2.1 r.2.2 _ _ F' (L.step F x r hr) c'
      rw [mean_noise_cons] at this
      simp only [after, if_neg fd]
      refine (add_le_add ((le_of_eq ?_).trans this) le_rfl).trans ?_
      · exact congrArg _ (funext fun ν => by rw [mean_unif_prod (α := Moulin.F), mean_comm])
      · rw [add_assoc, ← add_mul]; exact add_le_add le_rfl (mul_le_mul_left pay _)
variable (O Q)
abbrev keyedS (x : IdealSigner.Call) (σ : Pair × IdealSigner.State × Ideal) :
    Prog Oracle Oracle.Answer (x.Reply × Pair × IdealSigner.State × Ideal) :=
  (fun y => (y.1, σ.1, y.2, σ.2.2.note (entry y.2 x) x y.1)) <$> IdealSigner.answer Q.signer σ.1 x σ.2.1
theorem ideal_strong (k : Rest) (J : Joint) (K) :
    fixed O ((((fun r => ((⟨some r.1.1, r.2.2.guesses⟩ : IdealSigner.Output), r.1.2)) <$> k.serve (simulate Q) (J.p, J.n)).serve (keyedS Q)
      (J.s, J.box, K)) >>= fun r => IdealSigner.Strong.wins (call <| Oracle.hash ·) .message r.1 r.2.2.1.key r.2.2.2.released) true =
      idealS O Q k (J, K) := by
  have keyed {α : Type} (p : Boxed α) (s σ) : p.serve (keyedS Q) (s, σ) = (fun r => (r.1, s, r.2)) <$> p.serve (booked Q s) σ :=
    (serve_abs (fun σ => (s, σ)) (fun _ _ => by rw [booked, Functor.map_map]) p σ).symm
  induction k generalizing J K with
  | ret a => rw [idealS, Hop.val_ret]; rfl
  | draw d k ih => rw [idealS_draw]; exact (Hop.bind_true _ _).trans (congrArg _ (funext fun b => ih b J K))
  | ask x k ih =>
    rw [idealS_ask, both', mean_map, show (Prog.ask x k).serve (simulate Q) (J.p, J.n) =
      simulate Q x (J.p, J.n) >>= fun r => (k r.1).serve (simulate Q) r.2 from rfl, _root_.map_bind, serve_seq, keyed, LawfulMonad.bind_assoc,
      bind_map_left, fix_bind, Hop.bind_true]
    exact congrArg _ (funext fun r => ih r.1.1 ⟨r.1.2.1, r.1.2.2, J.s, r.2.1⟩ r.2.2)
theorem simulated : Simulated := fun Q A => by
  rw [core, IdealSigner.Strong.game, Hop.chance_on, Hop.chance_on, ← budget_init]
  refine toReal_le_add (PMF.apply_ne_top _ _) (budget_ne_top Q) ?_
  have := Hop.lazy_le Oracle.law (Hop.play ((fun s => ((), ((Public.init, (⟨s, default, default, 0⟩ : Secrets)), (⟨fun _ => none, []⟩ : Book)))) <$>
      sample Stock.key) (answer Q) (fun o σ => wins o σ.1.1.key σ.2.answered) A)
    (Hop.play ((fun s => ((), s, IdealSigner.State.empty, IdealSigner.Strong.Book.empty)) <$> sample Stock.key) (keyedS Q)
      (fun o σ => IdealSigner.Strong.wins (call <| Oracle.hash ·) .message o σ.2.1.key σ.2.2.released) (simulator Q A))
    (pure false) 1 (budget Q .init * unit) fun O => by
    rw [Hop.play, Hop.play, fix_bind, fix_bind, Hop.bind_true, Hop.bind_true, fix_map, fix_map, fix_sample, one_mul,
      fix_pure, PMF.pure_apply, if_neg (by simp), add_zero]
    change mean _ _ ≤ mean _ _ + _
    rw [mean_map, mean_map, ← mean_add_const]
    refine mean_mono _ fun s hs => ?_
    refine le_trans (le_of_eq ((Hop.fixed_run O (answer Q) (fun o σ => wins o σ.1.1.key σ.2.answered) _ _).trans ?_))
      ((run_strong (A ()) (.init s) .empty ⟨fun _ => none, []⟩ [] (facts_init O Q hs) ⟨nofun, fun _ _ => nofun⟩ fun _ _ => ⟨rfl, rfl⟩).trans
      (add_le_add (ideal_strong O Q (A ()) (.init s) _).ge le_rfl))
    have e (χ : F) : realS O Q (A ()) (((Joint.init s).p, (Joint.init s).plus O χ 0), ⟨fun _ => none, []⟩) =
        realS O Q (A ()) (((Joint.init s).p, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) :=
      realS_agree (A ()) _ _ _ _ ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    simp only [noise, mean_pure, e, mean_const]
    rfl
  rwa [show lazy Oracle.law (pure false : Prog Oracle Oracle.Answer Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg (by simp), add_zero, one_mul] at this
end MoulinUnaided.Strong
