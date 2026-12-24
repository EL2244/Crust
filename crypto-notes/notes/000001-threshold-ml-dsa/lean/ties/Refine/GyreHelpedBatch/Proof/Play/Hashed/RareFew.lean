import Refine.GyreHelpedBatch.Proof.Play.Hashed.RareMid
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Runs
/-! # The spots that a request reads -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β σ : Type} {u : (s : Spot c) → s.V} {P : Spot c → Prop}

/-- New reads are among `P`, and new names come from them. -/
def Adds (u : (s : Spot c) → s.V) (P : Spot c → Prop) (t t' : Trace c) : Prop :=
  (∀ s ∈ t'.read, s ∈ t.read ∨ P s) ∧ ∀ x ∈ t'.named, x ∈ t.named ∨ ∃ s, P s ∧ x ∈ s.parts ++ (s.value (u s)).toList
theorem Adds.same {t t' : Trace c} (r : t'.read = t.read) (n : t'.named = t.named) : Adds u P t t' :=
  ⟨fun _ h => .inl (r ▸ h), fun _ h => .inl (n ▸ h)⟩
theorem Adds.trans {t t' t'' : Trace c} (h : Adds u P t t') (h' : Adds u P t' t'') : Adds u P t t'' :=
  ⟨fun s m => (h'.1 s m).elim (h.1 s) .inr, fun x m => (h'.2 x m).elim (h.2 x) .inr⟩
/-- The program reads among `P` alone, and its result meets `Φ`. -/
def Only (u : (s : Spot c) → s.V) (P : Spot c → Prop) (p : Traced c α) (Φ : α → Prop) : Prop :=
  ∀ t a t', Go u false p t a t' → Φ a ∧ Adds u P t t'
abbrev Any : α → Prop := fun _ => True
namespace Only
variable {p : Traced c α} {Φ Φ' : α → Prop} {Ψ : β → Prop}
theorem pure {a : α} (h : Φ a) : Only u P (Pure.pure a) Φ := fun _ _ _ g => by
  obtain ⟨rfl, rfl⟩ := go_pure.1 g; exact ⟨h, .same rfl rfl⟩
theorem bind {f : α → Traced c β} (h : Only u P p Φ) (hf : ∀ a, Φ a → Only u P (f a) Ψ) : Only u P (p >>= f) Ψ := fun _ _ _ g =>
  let ⟨a, _, g1, g2⟩ := go_bind.1 g
  ⟨(hf a (h _ _ _ g1).1 _ _ _ g2).1, (h _ _ _ g1).2.trans (hf a (h _ _ _ g1).1 _ _ _ g2).2⟩
theorem imp (h : Only u P p Φ) (i : ∀ a, Φ a → Φ' a) : Only u P p Φ' := fun _ _ _ g => ⟨i _ (h _ _ _ g).1, (h _ _ _ g).2⟩
theorem any (h : Only u P p Φ) : Only u P p Any := h.imp fun _ _ => trivial
theorem map (f : α → β) (h : Only u P p fun a => Ψ (f a)) : Only u P (f <$> p) Ψ := fun _ _ _ g => by
  obtain ⟨a, g', rfl⟩ := go_map.1 g; exact h _ _ _ g'
theorem ite {Q : Prop} [Decidable Q] {p' : Traced c α} (h : Only u P p Φ) (h' : Only u P p' Φ) : Only u P (if Q then p else p') Φ := by
  split_ifs <;> assumption
theorem use {s : Spot c} (h : P s) : Only u P (use s) (· = u s) := fun _ _ _ g => by
  obtain ⟨rfl, rfl⟩ := go_use.1 g
  refine ⟨rfl, fun y m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ h)) .inl, fun x m => ?_⟩
  rw [Trace.used, List.append_assoc] at m
  exact (List.mem_append.1 m).imp_right fun m => ⟨s, h, m⟩
theorem fresh (s : Spot c) : Only u P (fresh s) Any := fun _ _ _ g => ⟨trivial, (go_fresh.1 g).2 ▸ .same rfl rfl⟩
theorem draw (l : PMF α) : Only u P (draw l) Any := fun _ _ _ g => ⟨trivial, go_draw.1 g ▸ .same rfl rfl⟩
theorem flag (Q) : Only u P (flag Q) Any := fun _ _ _ g => ⟨trivial, go_flag.1 g ▸ .same rfl rfl⟩
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Only u P (h x s) Any) (p : Prog Q R α) (s : σ) :
    Only u P (serveT h p s) Any := by
  induction p generalizing s with
  | ret a => exact pure trivial
  | draw l k ih => exact (draw l).bind fun b _ => ih b s
  | ask x k ih => exact (hh x s).bind fun r _ => ih r.1 r.2
theorem each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Only u P (f i) Any) : Only u P (each n f) Any := by
  induction n with
  | zero => exact pure trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => pure trivial
theorem mapM {f : β → Traced c α} {l : List β} (h : ∀ x ∈ l, Only u P (f x) Any) : Only u P (l.mapM f) Any := by
  induction l with
  | nil => exact pure trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x List.mem_cons_self).bind fun _ _ => (ih fun y m => h y (List.mem_cons_of_mem _ m)).bind fun _ _ => pure trivial
theorem foldlM {f : α → β → Traced c α} (h : ∀ a x, Only u P (f a x) Any) (l : List β) (a : α) : Only u P (l.foldlM f a) Any := by
  induction l generalizing a with
  | nil => exact pure trivial
  | cons x l ih => exact (h a x).bind fun b _ => ih b
theorem hidden (r z) : Only u P (hidden r z) Any := by cases r; exacts [draw _, fresh _]
theorem pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r S d) (f : Stream → Γ) : Only u P (pairsAt r S d f) Any :=
  each fun _ => each fun _ => ite (map _ (hidden _ _)) (draw _)
theorem frontAt (n z) : Only u P (frontAt n z) Any := by unfold Hashed.frontAt; split_ifs; exacts [map _ (fresh _), draw _]
theorem digAt {z} (h : P (.dig z)) : Only u P (digAt z) (· = ofFn (u (.dig z))) := map _ ((use h).imp fun _ e => e ▸ rfl)
end Only
/-- The digest of a round, and the inputs of its chain. -/
def linkVal (u : (s : Spot c) → s.V) (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Bytes
  | [] => ofFn (u (.dig (firstInp n msg)))
  | x :: l => ofFn (u (.dig (nextInp (linkVal u n msg l) x)))
def linkSpots (u : (s : Spot c) → s.V) (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → List (Spot c)
  | [] => [.dig (firstInp n msg)]
  | x :: l => .dig (nextInp (linkVal u n msg l) x) :: linkSpots u n msg l
theorem only_linkAt {n msg l} (h : ∀ s ∈ linkSpots u n msg l, P s) : Only u P (linkAt n msg l) (· = linkVal u n msg l) := by
  induction l with
  | nil => exact .digAt (h _ List.mem_cons_self)
  | cons x l ih => exact (ih fun s m => h s (List.mem_cons_of_mem _ m)).bind fun d e => e ▸ .digAt (h _ List.mem_cons_self)
structure Where.Only (u : (s : Spot c) → s.V) (P : Spot c → Prop) (w : Where c) : Prop where
  coin : ∀ V t, Hashed.Only u P (w.coinIn V t) Any
  lock : ∀ y, Hashed.Only u P (w.lockIn y) Any
  label : Hashed.Only u P w.labelIn Any
  link : Hashed.Only u P w.link Any
  rid : Hashed.Only u P w.rid Any
theorem only_none : (Where.none : Where c).Only u P := ⟨fun _ _ => .pure trivial, fun _ => .pure trivial, .pure trivial, .pure trivial, .pure trivial⟩
variable {w : Where c} (ω : Table c.p lock)
theorem only_cached (h : w.Only u P) (x T) : Only u P (cached w x T) Any := by
  rcases x with y | x
  · exact y.elim
  simp only [cached]
  split
  · exact .pure trivial
  refine .map _ ?_
  rcases x with ⟨y | y, t⟩ | y | _ | _ | _ | _
  · exact (h.coin _ _).bind fun _ _ => .frontAt _ _
  · exact .draw _
  · exact (h.lock _).bind fun _ _ => .frontAt _ _
  · refine h.label.bind fun l _ => ?_
    cases l
    exacts [.draw _, .map _ (.hidden _ _)]
  all_goals exact h.link.bind fun _ _ => .pairsAt _ _ _ _
theorem only_back (h : w.Only u P) (mv B) : Only u P (back ω w mv B) Any := by
  have plain {γ : Type} (p : Act c.p lock W.Q W.R γ) (T) : Only u P (serveT (cached w) p T) Any := .serve (only_cached h) p T
  cases mv with
  | join n ns =>
    refine (plain _ _).bind fun y _ => ?_
    split
    · refine h.rid.bind fun _ _ => Only.bind (Φ := Any) ?_ fun _ _ => .pure trivial
      unfold takeCells
      refine Only.foldlM (fun _ _ => ?_) _ _
      split_ifs
      exacts [.pure trivial, .map _ (.hidden _ _)]
    · exact .pure trivial
  | round3 a j psi psi' =>
    simp only [back]
    split_ifs
    · exact h.link.bind fun d _ => (Only.hidden _ _).bind fun _ _ => (Only.flag _).bind fun _ _ => (Only.pure (Φ := Any) trivial).bind fun _ _ =>
        (plain _ _).bind fun _ _ => .pure trivial
    · exact (Only.pure (Φ := Any) trivial).bind fun _ _ => (plain _ _).bind fun _ _ => .pure trivial
  | _ => exact (plain _ _).bind fun _ _ => .pure trivial

/-! ## Programs of the reduction -/
/-- The spots behind a call of a table. -/
def Fits (P : Spot c → Prop) : Point ⊕ Run c.p × Point → Prop
  | .inl (.dig z) => P (.dig z)
  | .inl (.mac z) => P (.mac z)
  | .inl (.val z) => P (.back z) ∧ P (.front z)
  | .inr x => P (.hid x.1 x.2)
/-- The program calls the tables at spots among `P` when digests are those of `u`, and its result meets `Φ`. -/
def Asks (u : (s : Spot c) → s.V) (P : Spot c → Prop) (Φ : α → Prop) : Steps c α → Prop
  | .ret a => Φ a
  | .draw _ k => ∀ b, Asks u P Φ (k b)
  | .ask (.inl _) k => ∀ v, Asks u P Φ (k v)
  | .ask (.inr x) k => Fits P x ∧ ∀ v, (∀ z, x = .inl (.dig z) → HEq v (u (.dig z))) → Asks u P Φ (k v)
namespace Asks
variable {p : Steps c α} {Φ Φ' : α → Prop} {Ψ : β → Prop}
theorem bind {f : α → Steps c β} (h : Asks u P Φ p) (hf : ∀ a, Φ a → Asks u P Ψ (f a)) : Asks u P Ψ (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with mv | x; exacts [fun v => ih v (h v), ⟨h.1, fun v e => ih v (h.2 v e)⟩]
theorem imp (h : Asks u P Φ p) (i : ∀ a, Φ a → Φ' a) : Asks u P Φ' p := by
  simpa using h.bind (f := Pure.pure) (Ψ := Φ') i
theorem map (f : α → β) (h : Asks u P (fun a => Ψ (f a)) p) : Asks u P Ψ (f <$> p) := h.bind (f := fun a => Pure.pure (f a)) fun _ e => e
theorem play (mv : Move c.p lock) : Asks u P Any (play mv) := fun _ => trivial
theorem moves (p : Moves c α) : Asks u P Any (moves p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem look {z} (h : Fits P (.inl z)) : Asks u P Any (look z) := ⟨h, fun _ _ => trivial⟩
theorem keep {r z} (h : P (.hid r z)) : Asks u P Any (keep r z) := ⟨h, fun _ _ => trivial⟩
theorem hashed (k : Notes c) {z} (h : P (.dig z)) : Asks u P (fun y => y.1 = u (.dig z) ∧ y.2.strange = k.strange) (hashed k z) :=
  ⟨h, fun _ e => ⟨eq_of_heq (e z rfl), rfl⟩⟩
theorem fetch (r) {l : List (Point × Bool)} (h : ∀ x ∈ l, Fits P (.inl x.1) ∧ P (.hid r x.1)) : Asks u P Any (fetch r l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨z, o⟩ := x
    have := h _ List.mem_cons_self
    refine bind (Φ := Any) ?_ fun _ _ => map _ (ih fun y m => h y (List.mem_cons_of_mem _ m))
    cases o
    exacts [look this.1, keep this.2]
theorem served (hw : w.Only u P) (h : Asks u P Φ p) (B) : Only u P (serveT (serve ω w) p B) fun y => Φ y.1 := by
  induction p generalizing B with
  | ret a => exact .pure h
  | draw l k ih => exact (Only.draw l).bind fun b _ => ih b (h b) B
  | ask x k ih =>
    rcases x with mv | x
    · exact (only_back ω hw mv B).bind fun r _ => ih r.1 (h r.1) r.2
    refine Only.bind (Φ := fun y => ∀ z, x = .inl (.dig z) → HEq y.1 (u (.dig z))) (.map _ ?_) fun r e => ih r.1 (h.2 r.1 e) r.2
    rcases x with (z | z | z) | x
    · exact (Only.use h.1).imp fun a e z' e' => by cases e'; exact heq_of_eq e
    · exact (Only.use h.1).imp fun a e z' e' => by cases e'
    · exact (Only.use h.1.1).bind fun _ _ => .map _ ((Only.use h.1.2).imp fun a e z' e' => by cases e')
    · exact (Only.use h.1).imp fun a e z' e' => by cases e'
end Asks

/-! ## Counts -/
/-- Digests among `A`, and a stream with a long first part or under the label of `G` only at `X`. -/
def Among (A : List (Spot c)) (X : Option Inp) : Spot c → Prop
  | .back z => (z.2.headD []).length = 64 → X = some z
  | .front z => z.1 = label "lock" → X = some z
  | s => isDig s → s ∈ A
theorem Adds.counts {A X} {t t' : Trace c} (h : Adds u (Among A X) t t') :
    digs t' ≤ digs t + A.length ∧ locks t' ≤ locks t + X.toList.length ∧ wide t'.named ≤ wide t.named + 3 * A.length + X.toList.length := by
  have le {γ : Type} {s s' : Finset γ} {l : List γ} (h : ∀ x ∈ s', x ∈ s ∨ x ∈ l) : #s' ≤ #s + l.length :=
    (card_le_card (t := s ∪ l.toFinset) fun x m => by simpa using h x m).trans ((card_union_le _ _).trans (by gcongr; exact l.toFinset_card_le))
  refine ⟨le fun s m => ?_, ?_, ?_⟩
  · simp only [mem_filter, List.mem_toFinset] at m ⊢
    refine (h.1 s m.1).imp (⟨·, m.2⟩) fun a => ?_
    rcases s with _ | _ | _ | _ | _ <;> first | exact a m.2 | exact m.2.elim
  · rw [← List.length_map (f := Spot.front (c := c))]
    refine le fun s m => ?_
    simp only [mem_filter, List.mem_toFinset] at m ⊢
    refine (h.1 s m.1).imp (⟨·, m.2⟩) fun a => ?_
    obtain ⟨z, rfl, e⟩ := m.2
    simp [a e]
  · have : (A.flatMap fun s => (s.parts ++ (s.value (u s)).toList).take 3).length ≤ 3 * A.length := by
      clear h
      induction A with
      | nil => simp
      | cons s A ih => rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_take]; omega
    refine (le (s := t.named.toFinset.filter (·.length = 64)) (l := (A.flatMap fun s => (s.parts ++ (s.value (u s)).toList).take 3) ++ X.toList.map (·.2.headD [])) fun x m => ?_).trans
      (by rw [List.length_append, List.length_map, wide]; omega)
    simp only [mem_filter, List.mem_toFinset] at m ⊢
    refine (h.2 x m.1).imp (⟨·, m.2⟩) fun ⟨s, a, b⟩ => List.mem_append.2 ?_
    rcases s with z | z | z | z | ⟨r, z | z | z⟩
    · exact .inl (List.mem_flatMap.2 ⟨_, a trivial, b⟩)
    · cases b
    · cases b
    · obtain rfl : x = z.2.headD [] := by simpa [Spot.parts, Spot.value] using b
      exact .inr (by simp [a m.2])
    · exact .inl (List.mem_flatMap.2 ⟨_, a trivial, b⟩)
    · cases b
    · cases b
end Refine.GyreHelpedBatch.Play.Hashed
