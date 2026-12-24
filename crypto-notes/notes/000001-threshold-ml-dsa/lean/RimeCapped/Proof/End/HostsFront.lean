import RimeCapped.Statement
import RimeCapped.Proof.End.HostsBase
/-! # The front makes at most two calls of H for a move -/
noncomputable section
namespace RimeCapped.Count
open Classical Function Common
section Steps
variable {Q α β σ : Type} {R : Q → Type} {o : Q → Bool} {k n : ℕ}
/-- The step makes at most k marked calls, from any state. -/
def Few (o : Q → Bool) (k : ℕ) (x : StateT σ (Prog Q R) α) : Prop := ∀ s, (x.run s).Calls o k
/-- The same for a step that may fail. -/
def FewOp (o : Q → Bool) (k : ℕ) (x : Op σ Q R α) : Prop := Few o k x.run

theorem Few.pure (a : α) : Few o k (pure a : StateT σ (Prog Q R) α) := fun _ => trivial
theorem Few.get : Few o k (get : StateT σ (Prog Q R) σ) := fun _ => trivial
theorem Few.modify (f : σ → σ) : Few o k (modify f : StateT σ (Prog Q R) Unit) := fun _ => trivial
theorem Few.lift {p : Prog Q R α} (h : p.Calls o k) : Few o k (liftM p : StateT σ (Prog Q R) α) := fun s => by
  rw [st_lift]; exact h.map
theorem Few.add {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} (hx : Few o k x) (hf : ∀ a, Few o n (f a)) :
    Few o (k + n) (x >>= f) := fun s => by
  rw [st_bind]; exact (hx s).bind fun r => hf r.1 r.2
theorem Few.first {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} (hx : Few o k x) (hf : ∀ a, Few o 0 (f a)) :
    Few o k (x >>= f) := hx.add hf
theorem Few.bind {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} (hx : Few o 0 x) (hf : ∀ a, Few o k (f a)) :
    Few o k (x >>= f) := by simpa using hx.add hf
theorem Few.mono {x : StateT σ (Prog Q R) α} (hx : Few o k x) (l : k ≤ n) : Few o n x := fun s => (hx s).mono l
theorem Few.discard {x : StateT σ (Prog Q R) α} (hx : Few o k x) : Few o k (discard x) := fun s => (hx s).bind (b := 0) fun _ => trivial
theorem Few.ite {c : Prop} [Decidable c] {x y : StateT σ (Prog Q R) α} (hx : Few o k x) (hy : Few o k y) :
    Few o k (if c then x else y) := by split <;> assumption
theorem Few.elim {v : Option β} {x : StateT σ (Prog Q R) α} {f : β → StateT σ (Prog Q R) α} (hx : Few o k x)
    (hf : ∀ b, Few o k (f b)) : Few o k (v.elim x f) := by
  cases v
  exacts [hx, hf _]
theorem Few.each {f : Fin n → StateT σ (Prog Q R) α} (hf : ∀ i, Few o 0 (f i)) : Few o 0 (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => .pure _

theorem FewOp.run {x : Op σ Q R α} (hx : FewOp o k x) : Few o k x.run := hx
theorem FewOp.mk {x : StateT σ (Prog Q R) (Option α)} (hx : Few o k x) : FewOp o k (OptionT.mk x) := hx
theorem FewOp.pure (a : α) : FewOp o k (pure a : Op σ Q R α) := fun _ => trivial
theorem FewOp.failure : FewOp o k (failure : Op σ Q R α) := fun _ => trivial
theorem FewOp.need (v : Option α) : FewOp o k (need v : Op σ Q R α) := fun _ => trivial
theorem FewOp.test (p : Prop) : FewOp o k (test p : Op σ Q R Unit) := fun _ => trivial
theorem FewOp.lift {x : StateT σ (Prog Q R) α} (hx : Few o k x) : FewOp o k (liftM x : Op σ Q R α) := hx.first fun _ => .pure _
theorem FewOp.get : FewOp o k (get : Op σ Q R σ) := fun _ => trivial
theorem FewOp.modify (f : σ → σ) : FewOp o k (modify f : Op σ Q R Unit) := fun _ => trivial
theorem FewOp.add {x : Op σ Q R α} {f : α → Op σ Q R β} (hx : FewOp o k x) (hf : ∀ a, FewOp o n (f a)) :
    FewOp o (k + n) (x >>= f) := fun s => by
  rw [op_bind]
  refine (hx s).bind fun r => ?_
  cases r.1
  exacts [trivial, hf _ _]
theorem FewOp.first {x : Op σ Q R α} {f : α → Op σ Q R β} (hx : FewOp o k x) (hf : ∀ a, FewOp o 0 (f a)) :
    FewOp o k (x >>= f) := hx.add hf
theorem FewOp.bind {x : Op σ Q R α} {f : α → Op σ Q R β} (hx : FewOp o 0 x) (hf : ∀ a, FewOp o k (f a)) :
    FewOp o k (x >>= f) := by simpa using hx.add hf
theorem FewOp.discard {x : Op σ Q R α} (hx : FewOp o k x) : FewOp o k (discard x) := hx.first fun _ => .pure _
theorem FewOp.each {f : Fin n → Op σ Q R α} (hf : ∀ i, FewOp o 0 (f i)) : FewOp o 0 (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => .pure _
end Steps

variable {ρ : Row} {D : Draws ρ} {β : Type} {k : ℕ}
open Front
theorem few_core (c : Core.Call ρ) : Few Core.Call.isHash c.isHash.toNat (core D c) := .lift (.call c)
theorem few_draw (p : PMF β) : Few Core.Call.isHash 0 (draw D p) := .lift (.sample p 0)
theorem few_fresh (p : PMF β) : FewOp Core.Call.isHash 0 (fresh D p) := FewOp.lift (few_draw p)
theorem few_write (c : Cell ρ) (v : c.Ans D) : Few Core.Call.isHash 0 (write D c v) := .modify _
theorem few_look (c : Cell ρ) : Few Core.Call.isHash 0 (look D c) :=
  Few.get.bind fun _ => .elim ((few_draw _).bind fun _ => (few_write _ _).bind fun _ => .pure _) fun _ => .pure _
theorem few_take {h n : ℕ} {step : Shadow ρ → Dig → OptionT (Front.Code D) (β × Shadow ρ)}
    (hs : ∀ u gid, FewOp Core.Call.isHash k (step u gid)) : Few Core.Call.isHash k (Front.take D h n step) :=
  Few.get.bind fun _ => Few.first
    (FewOp.run ((FewOp.need _).bind fun _ => (FewOp.test _).bind fun _ => (FewOp.need _).bind fun _ => hs _ _)) fun _ =>
    (Few.modify _).bind fun _ => .ite
      ((Few.each fun _ => .elim (.pure _) fun _ => few_core _).discard.bind fun _ => .pure _) (.pure _)
theorem few_digest (pk : PK) (msg : Bytes) : Few Core.Call.isHash 2 (digest (fun y => core D (.hash y)) pk msg) :=
  (few_core (.hash _)).add (n := 1) fun _ => (few_core (.hash _)).first fun _ => .pure _

theorem few_answer (i : Fin ρ.T) (a : Rho × Mat) (m : Move ρ) :
    Few Core.Call.isHash (if m.isOracle then 1 else 2) (Front.answer D i a m) := by
  have two {α : Type} {x : Front.Code D α} (h : Few Core.Call.isHash 0 x) : Few Core.Call.isHash 2 x := h.mono (by omega)
  cases m with
  | hash y => exact few_core (.hash y)
  | ask c => exact (few_look c).mono (by simp)
  | deal rest => exact two ((few_core _).bind fun _ => (Few.modify _).bind fun _ => .pure _)
  | name gid => exact .modify _
  | commit =>
    exact two (FewOp.run (FewOp.get.bind fun _ => (FewOp.need _).bind fun _ => (FewOp.lift (.each fun _ => few_draw _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (few_fresh _).bind fun _ => (few_fresh _).bind fun _ => (FewOp.test _).bind fun _ =>
      (few_fresh _).bind fun _ => (FewOp.modify _).bind fun _ => .pure _))
  | «open» h list S =>
    exact two (few_take fun _ _ => (FewOp.lift (few_core _)).bind fun _ => (FewOp.test _).bind fun _ =>
      (FewOp.lift (few_look _)).bind fun _ => (few_fresh _).bind fun _ => FewOp.get.bind fun _ =>
      (FewOp.lift (.each fun _ => few_core _)).discard.bind fun _ => (FewOp.lift (.each fun _ => few_core _)).bind fun _ =>
      (FewOp.need _).bind fun _ => (FewOp.lift (few_write _ _)).bind fun _ =>
      (FewOp.lift (.each fun _ => .elim (.pure _) fun _ => few_write _ _)).discard.bind fun _ => .pure _)
  | refine h sds es =>
    exact two (few_take fun _ _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (.each fun _ => FewOp.run ((FewOp.need _).bind fun _ =>
        (FewOp.lift (few_core _)).bind fun _ => (FewOp.test _).bind fun _ => few_fresh _))).bind fun _ => .pure _)
  | reveal h msg live =>
    exact few_take fun _ _ => (FewOp.test _).bind fun _ => FewOp.get.bind fun _ => (FewOp.need _).bind fun _ =>
      (FewOp.lift (few_digest _ _)).first fun _ => (few_fresh _).bind fun _ => FewOp.get.bind fun _ =>
      (FewOp.lift (.each fun _ => few_core _)).bind fun _ => (FewOp.need _).bind fun _ => (few_fresh _).bind fun _ =>
      (FewOp.lift (few_write _ _)).bind fun _ => .pure _
  | sign h sds =>
    exact two (few_take fun _ _ =>
      (FewOp.each fun _ => (FewOp.lift (few_look _)).bind fun _ => (FewOp.test _).bind fun _ => .need _).discard.bind fun _ =>
      (FewOp.test _).bind fun _ => (FewOp.lift (.each fun _ => .ite (few_core _) (.pure _))).bind fun _ => .pure _)
  | respond h j =>
    exact two (few_take fun _ _ => (FewOp.test _).bind fun _ => (FewOp.mk (few_core _)).bind fun _ => .pure _)
  | expire h => exact two (few_take fun _ _ => .failure).discard

theorem front_calls (i : Fin ρ.T) (𝒜 : Adversary D) {q n : ℕ} (h : Counted D 𝒜 q n) (x) :
    Law.Calls Core.Call.isHash (front D i 𝒜 x) (q + 2 * n) := by
  obtain ⟨a, s⟩ := x
  intro r _
  cases r with
  | none => trivial
  | some r =>
    have := calls_serve_two (o' := Core.Call.isHash) (k := 1) (k' := 2) (fun m s => (few_answer i a m s).law)
      (h (a, r.2.dropLast ++ [s])).1 (h (a, r.2.dropLast ++ [s])).2 ⟨fun _ => none, none, none, []⟩
    rw [one_mul] at this
    exact calls_map this
end RimeCapped.Count
