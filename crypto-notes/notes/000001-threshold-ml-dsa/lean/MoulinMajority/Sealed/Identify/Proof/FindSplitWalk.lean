import MoulinMajority.Sealed.Identify.Proof.FindPlan
/-! # Paths of the coordinator's code, with the salts that it got -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
abbrev Trace (G : Setup) := List (Shot G × Dig)
abbrev Fair (D : Form G V) := (x : Threshold.Move (layered D)) → x.Reply → Prop
abbrev Code (D : Form G V) := Prog (Threshold.Move (layered D) ⊕ Held G × Seen G V) (Two Threshold.Move.Reply fun _ => Answer G)
abbrev Opened (D : Form G V) := Prog (Threshold.Move (layered D) ⊕ Shot G) (Two Threshold.Move.Reply fun _ => Dig)
variable (fair : Fair D)
/-- On each path on which moves get fair replies, P holds of the salts, newest first, and the result. -/
def Along (P : Trace G → α → Prop) : Opened D α → Trace G → Prop
  | .ret a, L => P L a
  | .draw p k, L => ∀ b ∈ p.support, Along P (k b) L
  | .ask (.inl x) k, L => ∀ r, fair x r → Along P (k r) L
  | .ask (.inr x) k, L => ∀ u, Along P (k u) ((x, u) :: L)
def Walk : Code D α → Trace G → (α → Trace G → Prop) → Prop
  | .ret a, L, Q => Q a L
  | .draw p k, L, Q => ∀ b ∈ p.support, Walk (k b) L Q
  | .ask (.inl x) k, L, Q => ∀ r, fair x r → Walk (k r) L Q
  | .ask (.inr x) k, L, Q => ∀ a : Answer G, Walk (k a) (x.2.salt.elim L fun u => (u, a.salt) :: L) Q
def Gives (p : Coordinator D α) (m : Held G) (L : Trace G) (Q : α → Held G → Trace G → Prop) : Prop := Walk fair (p m) L fun r => Q r.1 r.2
/-- The code draws no salt and notes no disclosure, and its result meets P. -/
def Keeps (p : Coordinator D α) (P : α → Prop) : Prop := ∀ m L, Gives fair p m L fun a m' L' => P a ∧ m'.salts = m.salts ∧ m'.shown = m.shown ∧ L' = L
def Oracular (o : (z : Oracle G) → Oracle.Ans G z) : Prop := ∀ z a, fair (.oracle z) a → a = o z
def Refusing : Prop := ∀ j p t s r, fair (.step j 0 (.inr (.start p t s))) r → ¬ t.Ok → r.elim Word.nothing (·.1.1) = .nothing
variable {fair}
theorem Along.mono {P P' : Trace G → α → Prop} (h : ∀ L a, P L a → P' L a) : ∀ (p : Opened D α) L, Along fair P p L → Along fair P' p L
  | .ret _, _, u => h _ _ u
  | .draw _ k, L, u => fun b m => Along.mono h (k b) L (u b m)
  | .ask (.inl _) k, L, u => fun r f => Along.mono h (k r) L (u r f)
  | .ask (.inr _) k, _, u => fun v => Along.mono h (k v) _ (u v)
theorem Along.bind {P : Trace G → β → Prop} {f : α → Opened D β} : ∀ (p : Opened D α) L, Along fair (fun L a => Along fair P (f a) L) p L → Along fair P (p.bind f) L
  | .ret _, _, u => u
  | .draw _ k, L, u => fun b m => Along.bind (k b) L (u b m)
  | .ask (.inl _) k, L, u => fun r e => Along.bind (k r) L (u r e)
  | .ask (.inr _) k, _, u => fun v => Along.bind (k v) _ (u v)
theorem Along.moves {P : Trace G → α → Prop} {L} (h : ∀ a, P L a) (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) :
    Along fair P (p.via fun m => .ask (.inl m) .ret) L := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact fun r _ => ih r
theorem Walk.serve {σ : Type} (act : Held G × Seen G V → σ → Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Answer G × σ))
    {Q : α → Trace G → Prop} (p : Code D α) : ∀ L s, Walk fair p L Q → Along fair (fun L y => Q y.1 L) (p.serve (fun
      | .inl x, s => .ask (.inl x) fun y => .ret (y, s)
      | .inr x, s => do
        let y ← (act x s).via fun m => .ask (.inl m) .ret
        x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2)) s) L := by
  induction p with
  | ret a => exact fun _ _ h => h
  | draw q k ih => exact fun L s h b m => ih b L s (h b m)
  | ask x k ih =>
    rcases x with x | x
    · exact fun L s h r f => ih r L s (h r f)
    · intro L s h
      refine Along.bind _ _ (Along.bind _ _ (Along.moves (fun y => ?_) _))
      obtain ⟨m, v⟩ := x
      cases e : v.salt with
      | none => have := h y.1; simp only [e, Option.elim] at this; exact ih _ _ _ this
      | some u => intro w; have := h { y.1 with salt := w }; simp only [e, Option.elim] at this; exact ih _ _ _ this
theorem Walk.mono {Q Q' : α → Trace G → Prop} (h : ∀ a L, Q a L → Q' a L) : ∀ (p : Code D α) L, Walk fair p L Q → Walk fair p L Q'
  | .ret _, _, u => h _ _ u
  | .draw _ k, L, u => fun b m => Walk.mono h (k b) L (u b m)
  | .ask (.inl _) k, L, u => fun r f => Walk.mono h (k r) L (u r f)
  | .ask (.inr _) k, _, u => fun v => Walk.mono h (k v) _ (u v)
theorem Walk.bind {Q : β → Trace G → Prop} {f : α → Code D β} : ∀ (p : Code D α) L, Walk fair p L (fun a L => Walk fair (f a) L Q) → Walk fair (p.bind f) L Q
  | .ret _, _, u => u
  | .draw _ k, L, u => fun b m => Walk.bind (k b) L (u b m)
  | .ask (.inl _) k, L, u => fun r e => Walk.bind (k r) L (u r e)
  | .ask (.inr _) k, _, u => fun v => Walk.bind (k v) _ (u v)
section
variable {p : Coordinator D α} {m : Held G} {L : Trace G} {Q Q' : α → Held G → Trace G → Prop} {P P' : α → Prop}
theorem Gives.mono (h : Gives fair p m L Q) (u : ∀ a m' L', Q a m' L' → Q' a m' L') : Gives fair p m L Q' := Walk.mono (fun _ _ => u _ _ _) _ _ h
theorem Gives.bind {f : α → Coordinator D β} {Q : β → Held G → Trace G → Prop} (h : Gives fair p m L fun a m' L' => Gives fair (f a) m' L' Q) :
    Gives fair (p >>= f) m L Q := Walk.bind _ _ h
theorem Gives.map {f : α → β} {Q : β → Held G → Trace G → Prop} (h : Gives fair p m L fun a => Q (f a)) : Gives fair (f <$> p) m L Q := Walk.bind _ _ h
theorem Gives.pure {a : α} (h : Q a m L) : Gives fair (Pure.pure a) m L Q := h
/-- A step that keeps the logs, and then more. -/
theorem Keeps.then {f : α → Coordinator D β} {Q : β → Held G → Trace G → Prop} (h : Keeps fair p P)
    (u : ∀ a m', P a → m'.salts = m.salts → m'.shown = m.shown → Gives fair (f a) m' L Q) : Gives fair (p >>= f) m L Q :=
  Gives.bind ((h m L).mono fun a m' _ ⟨x, y, z, e⟩ => e ▸ u a m' x y z)
theorem Keeps.mono (h : Keeps fair p P) (u : ∀ a, P a → P' a) : Keeps fair p P' := fun m L => (h m L).mono fun a _ _ x => ⟨u a x.1, x.2⟩
theorem Keeps.bind {f : α → Coordinator D β} {R : β → Prop} (h : Keeps fair p P) (u : ∀ a, P a → Keeps fair (f a) R) : Keeps fair (p >>= f) R :=
  fun _ L => h.then fun a m' x y z => (u a x m' L).mono fun _ _ _ w => ⟨w.1, w.2.1.trans y, w.2.2.1.trans z, w.2.2.2⟩
theorem Keeps.pure {a : α} (h : P a) : Keeps fair (Pure.pure a : Coordinator D α) P := fun _ _ => ⟨h, rfl, rfl, rfl⟩
theorem Keeps.map {f : α → β} {R : β → Prop} (h : Keeps fair p fun a => R (f a)) : Keeps fair (f <$> p) R := fun m L => Gives.map (h m L)
theorem Keeps.ite {c : Prop} [Decidable c] {q : Coordinator D α} (h : c → Keeps fair p P) (h' : ¬ c → Keeps fair q P) : Keeps fair (if c then p else q) P := by
  split_ifs with e; exacts [h e, h' e]
theorem Keeps.move (x : Threshold.Move (layered D)) : Keeps fair (Identify.move x) (fair x) := fun _ _ _ f => ⟨f, rfl, rfl, rfl⟩
theorem Keeps.point (x : Point G) : Keeps fair (Identify.point x : Coordinator D _) (fair (.oracle (.inr x))) := Keeps.move _
theorem Keeps.drawn (q : PMF α) : Keeps fair (Identify.drawn q : Coordinator D _) (· ∈ q.support) := fun _ _ _ f => ⟨f, rfl, rfl, rfl⟩
theorem Keeps.hear {v : Seen G V} (h : v.salt = none) : Keeps fair (askCorrupt v) fun _ => True := fun _ _ a => by
  show Walk fair _ (v.salt.elim _ _) _; rw [h]; exact ⟨trivial, rfl, rfl, rfl⟩
theorem Keeps.modify {f : Held G → Held G} (h : ∀ s, (f s).salts = s.salts ∧ (f s).shown = s.shown) :
    Keeps fair (_root_.modify f : Coordinator D _) fun _ => True := fun m _ => ⟨trivial, (h m).1, (h m).2, rfl⟩
theorem Keeps.oracles (q : X α) : Keeps fair (Identify.oracles q : Coordinator D _) fun _ => True := fun m L => by
  refine Walk.bind (q.via _) _ ?_
  induction q with
  | ret a => exact ⟨trivial, rfl, rfl, rfl⟩
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact fun r _ => ih r
theorem Keeps.each {n : ℕ} {f : Fin n → Coordinator D α} {P : Fin n → α → Prop} (h : ∀ j, Keeps fair (f j) (P j)) :
    Keeps fair (Common.each n f) fun y => ∀ j, P j (y j) := by
  induction n with
  | zero => exact .pure fun j => j.elim0
  | succ n ih => exact (h 0).bind fun a x => (ih fun j => h j.succ).bind fun y u => .pure (Fin.cases x u)
theorem Keeps.mapM {γ : Type} {f : γ → Coordinator D α} {R : γ → α → Prop} (h : ∀ j, Keeps fair (f j) (R j)) (l : List γ) :
    Keeps fair (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ x => ih.bind fun _ u => .pure (.cons x u)
theorem Keeps.filterMapM {γ : Type} {f : γ → Coordinator D (Option α)} (h : ∀ j, Keeps fair (f j) fun _ => True) (l : List γ) :
    Keeps fair (l.filterMapM f) fun _ => True := by
  induction l with
  | nil => exact .pure trivial
  | cons a l ih =>
    rw [List.filterMapM_cons]
    exact (h a).bind fun x _ => by cases x <;> first | exact ih | exact ih.bind fun _ _ => .pure trivial
theorem Keeps.any (h : Keeps fair p P) : Keeps fair p fun _ => True := h.mono fun _ _ => trivial
end

/-- The private part of the reply to round 2 for party j. -/
def handedAt (x : Shot G) (j : Party G) : Bool → Party G → Vals :=
  if x.t.slots = 0 then ((replyTo x.t false x.b {}).priv j).received else fun d _ => x.h.log.gives x.t 2 x.b d j
/-- The record h goes on from the shot and its salt. -/
structure Follows (t : Task G) (h : Record G) (x : Shot G × Dig) : Prop where
  (task : x.1.t = t) (no : x.1.h.no = h.no) (nonces : x.1.h.nonces = h.nonces) (rid : x.1.h.rid = h.rid) (seeds : x.1.h.seeds = h.seeds)
  (keys : x.1.h.keys = h.keys) (salt : x.2 = h.salt) (first : x.1.h.log.rounds = [(fun _ => {}, {})])
  (head : h.log.rounds.head? = some (fun _ => {}, {}))
  deal : ∃ y ∈ h.log.rounds[1]?, y.1 = x.1.b ∧ ∀ j, (y.2.priv j).received = handedAt x.1 j
/-- Salts are numbered in order, and each disclosure goes on from the shot with its number, which is below b. -/
structure Logs (m : Held G) (L : Trace G) (b : ℕ) : Prop where
  (count : m.salts = L.length) (nos : L.map (·.1.h.no) = (List.range L.length).reverse)
  (follows : ∀ d ∈ m.shown, ∃ x ∈ L, Follows d.t d.h x) (order : m.shown.Pairwise (·.h.no > ·.h.no)) (below : ∀ d ∈ m.shown, d.h.no < b)
end MoulinMajority.Sealed.Identify.Split
