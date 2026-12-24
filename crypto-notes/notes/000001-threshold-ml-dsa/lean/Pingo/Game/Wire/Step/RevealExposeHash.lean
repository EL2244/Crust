import Pingo.Game.Wire.Logic

/-! # Pingo: the picks that the true game computes when the last state of a content opens -/
noncomputable section
namespace Pingo.Game.Expose
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {α β : Type}

/-- On the table, the program draws nothing and returns `a`. -/
def Yields (g : Table Γ) (q : Common.P α) (a : α) : Prop := ∀ L : Rec Γ, ∃ l : List Bytes,
  hashed g q L = .pure (a, (l.map fun y => ⟨.fips y, hashOn g y⟩) ++ L)
namespace Yields
theorem pure (a : α) : Yields g (pure a) a := fun _ => ⟨[], rfl⟩
theorem call (y : Bytes) : Yields g (call y) (hashOn g y) := fun _ => ⟨[y], rfl⟩
theorem bind {q : Common.P α} {f : α → Common.P β} {a b} (h : Yields g q a) (h' : Yields g (f a) b) : Yields g (q >>= f) b := fun L => by
  obtain ⟨l, e⟩ := h L
  obtain ⟨l', e'⟩ := h' ((l.map fun y => ⟨.fips y, hashOn g y⟩) ++ L)
  exact ⟨l' ++ l, by rw [hashed_seq, e, PMF.pure_bind, e', List.map_append, List.append_assoc]⟩
theorem map {q : Common.P α} (f : α → β) {a} (h : Yields g q a) : Yields g (f <$> q) (f a) := h.bind (pure _)
theorem each : ∀ {n : ℕ} {f : Fin n → Common.P α} {a : Fin n → α}, (∀ i, Yields g (f i) (a i)) → Yields g (each n f) a
  | 0, _, a, _ => by rw [Subsingleton.elim a Fin.elim0]; exact pure _
  | n + 1, f, a, h => by
    have := (h 0).bind (f := fun x => Common.each n (fun i => f i.succ) >>= fun v => Pure.pure (Fin.cons x v : Fin (n + 1) → α))
      ((each fun i => h i.succ).bind (pure _))
    rwa [show (Fin.cons (a 0) fun i => a i.succ : Fin (n + 1) → α) = a from Fin.cons_self_tail a] at this
theorem below {n : Serial} {z : α} {f : Serial → Common.P α} {a : Serial → α} (h : ∀ k < n, Yields g (f k) (a k)) :
    Yields g (below n z f) fun k => if k < n then a k else z := by
  have := (each (a := fun k : Fin n.val => a (k.castLE n.2.le)) fun k => h (k.castLE n.2.le) k.2).map
    fun v (k : Serial) => if h : k.val < n.val then v ⟨k, h⟩ else z
  exact this
theorem digest (k : PK) (msg : Bytes) : Yields g (digest Common.call k msg) (take 64 (hashOn g (take 64 (hashOn g k.encode) ++ msg))) :=
  (call _).bind ((call _).bind (pure _))
theorem steer (key : KeyOnly.Public) (mu : Bytes) (x : Pad 10) : Yields g (steer Γ.rules key mu x) (pickOn g key mu x) :=
  (each fun _ => call _).bind ((each fun _ => (call _).map _).bind (pure _))
end Yields

/-- The cells of the nonce of an attempt. -/
def nonceCells (key : KeyOnly.Public) (t : Truth Γ) (pid : Dig) (b : Serial) (j : Place Γ) (k : Serial) : Pad 10 :=
  JointTest.cells (image key.1.2 (JointTest.parts ((t.att pid b k j).elim 0 (·.nonce))))
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Party Γ → Finset (Party Γ) → Part} {l : Ledger Γ} {t : Truth Γ}
  {ct pid : Dig} {b : Serial} {Y : Layout Γ} {j : Place Γ}
theorem opens_none (e : l.place ct = some (pid, b, Y)) :
    Yields g (truth C key part l (.opens ct j none) t) ((t.sd pid b j, t.pad pid b j), t) := by
  simp only [truth, e, Option.elim_some, Option.elim_none]; exact .pure _
theorem opens_some (e : l.place ct = some (pid, b, Y)) (msg : Bytes) (c : Cells) :
    Yields g (truth C key part l (.opens ct j (some (msg, c))) t) ((t.sd pid b j, t.pad pid b j), { t with
      pick := update t.pick pid (update (t.pick pid) b fun k => if k < Y.size then (pickOn g key
        (take 64 (hashOn g (take 64 (hashOn g key.pk.encode) ++ msg))) (nonceCells key t pid b j k + c k)).map (·.c) else none)
      msgs := msg :: t.msgs }) := by
  simp only [truth, e, Option.elim_some]
  refine (Yields.below (a := fun k => (pickOn g key (take 64 (hashOn g (take 64 (hashOn g key.pk.encode) ++ msg)))
    (nonceCells key t pid b j k + c k)).map (·.c)) fun k _ => ?_).bind (.pure _)
  exact (Yields.digest key.pk msg).bind ((Yields.steer key _ (nonceCells key t pid b j k + c k)).bind (.pure _))
end Pingo.Game.Expose
