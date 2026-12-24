import Graupel.Keygen.Joins.Witness.Spec
import Graupel.Keygen.Links.Witness.Orders
/-! # Orders to the parties before any later game, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Relay
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins Links.Relay Links.Relay.Store
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_all)
open _root_.Graupel.Keygen.Links.Joins.Control (order asks)
variable {Λ : Tools} (T N : ℕ) {α : Type} (F : After Λ.Hist α)

abbrev Player := Control.Player F
abbrev Spot := Links.Relay.Spot
abbrev Stage := Bool × Floor Λ F × Ring Λ
/-- The answers of the game for the sum w of all shares, where the calls to the key store pass through cut. -/
def answers (cut : (x : Prim Λ) → Steps Λ x.Ans) (w : Held) :
    (x : Call Λ F ⊕ Names) → Stage F → Base Λ (Tamper.Named (Call.Ans Λ F) Names x × Stage F)
  | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
      ((front Λ T N ∅ (fun _ => True) F x s.2.1).via (lower cut)).serve (below Λ N ∅) s.2.2
  | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> (wire Λ T N ∅ (fun _ => True) F).enter (handed N ∅ σ w) s.2
variable (K : Store Λ) {β γ : Type} (w : Held)
/-- Each result of the coordinator's program meets P. -/
def Plays (p : Player F β) (u : Stage F) (P : β → Stage F → Prop) : Prop :=
  Sure K.g (p.serve (answers T K.N F (cutting K.mark K.pads) w) u) fun r => P r.1 r.2
variable (X : Party → RQ) (t : Table)
/-- The list l holds the stores of the parties that A shows as stored, each with the table t and the shares X. -/
def Lists (A : Party → Spot Λ) (l : List (Stored Λ.Hist)) : Prop :=
  (∀ y ∈ l, ∃ i : Party, i.val < K.N ∧ (A i).kept = some y.secrets ∧ y.origin = (A i).seat.hist ∧ y.secrets.table = t ∧
    ∀ j : Party, j.val < K.N → y.formed j = some (X j)) ∧
  ∀ i : Party, i.val < K.N → ∀ p ∈ (A i).kept, ∃ y ∈ l, y.secrets = p ∧ y.origin = (A i).seat.hist
variable {F} in
/-- The parties of the committee are as A says, and the later game has taken their stores alone. -/
def At (A : Party → Spot Λ) (u : Stage F) : Prop :=
  (∃ l, u.2.1.2.2 = l.foldr F.store F.init ∧ Lists K X t A l) ∧ ∀ i, i.val < K.N → u.2.1.1 i = (A i).seat ∧
    ((A i).seat.round ≠ 22 → u.2.2.names i = K.names i) ∧ u.2.2.vowed i = (A i).vowed ∧ (29 ≤ (A i).seat.round → u.2.1.2.1 i = some (X i))
/-- The order moves party i from a to a', and the party forms the share X i in round 29. -/
def Goes (i : Party) (o : Order Λ) (a : Spot Λ) (m : Message) (a' : Spot Λ) : Prop := K.Does T t i o a m a' ∧ a.kept = none ∧
  (29 ≤ a'.seat.round → 29 ≤ a.seat.round ∨ a.seat.round = 28 ∧ a'.seat.round = 29 ∧ stake a'.seat = X i)
def Late (A : Party → Spot Λ) : Prop := ∀ j : Party, j.val < K.N → 29 ≤ (A j).seat.round
variable {T F K w X t} {u : Stage F} {A A' : Party → Spot Λ} {p : Player F β}
theorem Plays.mono {P P' : β → _ → Prop} (h : Plays T F K w p u P) (l : ∀ a u, P a u → P' a u) : Plays T F K w p u P' :=
  Sure.mono h fun _ => l _ _
theorem Plays.bind {f : β → Player F γ} {P P'} (h : Plays T F K w p u P) (l : ∀ a u, P a u → Plays T F K w (f a) u P') :
    Plays T F K w (p >>= f) u P' := sure_serve_bind.2 (h.mono l)
theorem Plays.map {f : β → γ} {P} (h : Plays T F K w p u fun a => P (f a)) : Plays T F K w (f <$> p) u P := h.bind fun _ _ => id
theorem At.congr (h : At K X t A u) (e : ∀ i, i.val < K.N → A' i = A i) : At K X t A' u := by
  obtain ⟨⟨l, s, a, b⟩, c⟩ := h
  refine ⟨⟨l, s, fun y m => ?_, fun i v => e i v ▸ b i v⟩, fun i v => e i v ▸ c i v⟩
  obtain ⟨i, v, v'⟩ := a y m
  exact ⟨i, v, e i v ▸ v'⟩

/-! ## Calls that keep the state -/
theorem plays_code {p : Whole.Code β} {P} (hp : Sure K.shown p P) : Plays T F K w (asks F p) u fun a u' => P a ∧ u' = u := by
  induction p with
  | ret a => exact ⟨hp, rfl⟩
  | draw q k ih => exact fun b m => ih b (hp b m)
  | ask z k ih => exact ih _ hp
theorem plays_hash (x) : Plays T F K w (.ask (.inl (.inr (.inr (.inl x)))) .ret) u fun a u' => a = K.hash x ∧ u' = u := ⟨rfl, rfl⟩

/-! ## Orders -/
theorem plays_front {i o} {P : Message → _ → Prop} (h : K.Runs (front Λ T K.N ∅ (fun _ => True) F (.inr (.inr (.inr (i, o)))) u.2.1) u.2.2
    fun y r => P (y.1.getD {}) (u.1, y.2, r)) : Plays T F K w (order F i o) u P := sure_bind.2 (sure_map.2 h)
theorem plays_outside {i : Party} {o} (hi : ¬ i.val < K.N) : Plays T F K w (order F i o) u fun m u' => m = {} ∧ u' = u :=
  plays_front (runs_pos (mt mem_all.1 hi) ⟨rfl, rfl⟩)
theorem plays_order {i : Party} {o m a} (h : At K X t A u) (hi : i.val < K.N) (goes : Goes T K X t i o (A i) m a)
    (late : a.kept.isSome → Late K A) : Plays T F K w (order F i o) u fun m' u' => m' = m ∧ At K X t (update A i a) u' := by
  obtain ⟨b, ⟨s, f, g⟩, r⟩ := u
  obtain ⟨does, fresh, forms⟩ := goes
  obtain ⟨⟨l, held, la, lb⟩, now⟩ := h
  obtain ⟨seat, names, vowed, -⟩ := now i hi
  refine plays_front (runs_neg (not_not.2 (mem_all.2 hi)) (runs_map ?_))
  rw [show s i = (A i).seat from seat]
  refine (does r names vowed).mono ?_
  rintro ⟨y, k, s'⟩ r' ⟨⟨e₁, e₂, e₃⟩, table, names', vowed', frame⟩
  dsimp only at e₂ e₃ held
  have old (y) (m : y ∈ l) : ∃ j : Party, j.val < K.N ∧ (update A i a j).kept = some y.secrets ∧ y.origin = (update A i a j).seat.hist ∧
      y.secrets.table = t ∧ ∀ j : Party, j.val < K.N → y.formed j = some (X j) := (la y m).imp fun j v =>
    ⟨v.1, by rw [update_of_ne fun e => by rw [e, fresh] at v; cases v.2.1]; exact v.2⟩
  have others {l' : List (Stored Λ.Hist)} (sub : l ⊆ l') (j : Party) (hj : j.val < K.N) (e : j ≠ i) : ∀ p ∈ (update A i a j).kept,
      ∃ y ∈ l', y.secrets = p ∧ y.origin = (update A i a j).seat.hist := by
    rw [update_of_ne e]; exact fun p m => (lb j hj p m).imp fun _ v => ⟨sub v.1, v.2⟩
  refine ⟨e₁, ?_, fun j hj => ?_⟩
  · cases k with
    | none =>
      refine ⟨l, held, old, fun j hj => ?_⟩
      by_cases e : j = i
      · rw [e, update_self, ← e₃]; nofun
      · exact others (fun _ => id) j hj e
    | some p =>
      refine ⟨⟨p, f, s'.hist⟩ :: l, congrArg _ held, List.forall_mem_cons.2 ⟨⟨i, hi, ?_⟩, old⟩, fun j hj => ?_⟩
      · rw [update_self]
        exact ⟨e₃.symm, congrArg Seat.hist e₂, table p rfl, fun j hj => (now j hj).2.2.2 (late (e₃ ▸ rfl) j hj)⟩
      by_cases e : j = i
      · rw [e, update_self, ← e₃, ← e₂]
        exact fun q m => ⟨_, List.mem_cons_self, Option.some.inj m, rfl⟩
      · exact others (List.subset_cons_self ..) j hj e
  by_cases e : j = i
  · subst e
    rw [update_self]
    refine ⟨(update_self ..).trans e₂, fun _ => names', vowed', fun n => ?_⟩
    dsimp only
    rcases forms n with c | ⟨c, c', c''⟩
    · rw [if_neg fun v => by omega]; exact (now j hj).2.2.2 c
    · rw [if_pos ⟨c, e₂ ▸ c'⟩, update_self, e₂, c'']
  · rw [update_of_ne e]
    obtain ⟨a₁, a₂, a₃, a₄⟩ := now j hj
    refine ⟨(update_of_ne e ..).trans a₁, fun n => (frame j e).1.trans (a₂ n), (frame j e).2.trans a₃, fun n => ?_⟩
    dsimp only
    split_ifs
    exacts [(update_of_ne e ..).trans (a₄ n), a₄ n]
/-- One round, in which some parties may get no order. -/
theorem plays_round {f : Party → Player F Message} {m : Party → Message} (h : At K X t A u)
    (late : ∀ i, (A' i).kept.isSome → Late K A ∧ Late K A')
    (hf : ∀ i, f i = pure {} ∧ m i = {} ∧ A' i = A i ∨
      ∃ o, f i = order F i o ∧ if i.val < K.N then Goes T K X t i o (A i) (m i) (A' i) else m i = {}) :
    Plays T F K w (each 128 f) u fun m' u' => m' = m ∧ At K X t A' u' := by
  refine Sure.mono (Whole.Relay.sure_each (I := fun k u => At K X t (fun j => if j.val < k then A' j else A j) u) (P := fun i a _ => a = m i)
    (fun i u h => ?_) h) fun r e => ⟨funext e.2, e.1.congr fun i _ => (if_pos i.isLt).symm⟩
  have other {j : Party} (e : j ≠ i) : (if j.val < i.val + 1 then A' j else A j) = if j.val < i.val then A' j else A j :=
    if_congr (by have := Fin.val_ne_of_ne e; omega) rfl rfl
  rcases hf i with ⟨e, e', same⟩ | ⟨o, e, does⟩ <;> rw [e]
  · refine ⟨h.congr fun j _ => ?_, e'.symm, fun _ _ _ => id⟩
    by_cases c : j = i
    · rw [c, same, ite_self, ite_self]
    · exact other c
  by_cases hi : i.val < K.N
  · rw [if_pos hi] at does
    refine Sure.mono (plays_order h hi (by rwa [if_neg (lt_irrefl _)]) fun c j hj => ?_) fun r e =>
      ⟨e.2.congr fun j _ => ?_, e.1, fun _ _ _ => id⟩
    · split_ifs
      exacts [(late i c).2 j hj, (late i c).1 j hj]
    by_cases c : j = i
    · rw [c, update_self, if_pos (Nat.lt_succ_self _)]
    · rw [update_of_ne c, other c]
  · rw [if_neg hi] at does
    exact Sure.mono (plays_outside hi) fun r e => ⟨e.2 ▸ h.congr fun j l => other fun c => hi (c ▸ l), e.1.trans does.symm, fun _ _ _ => id⟩
theorem plays_orders {o : Party → Order Λ} {m : Party → Message} (h : At K X t A u) (late : ∀ i, (A' i).kept.isSome → Late K A ∧ Late K A')
    (does : ∀ i, i.val < K.N → Goes T K X t i (o i) (A i) (m i) (A' i)) (rest : ∀ i, ¬ i.val < K.N → m i = {}) :
    Plays T F K w (each 128 fun i => order F i (o i)) u fun m' u' => m' = m ∧ At K X t A' u' :=
  plays_round h late fun i => .inr ⟨o i, rfl, by split_ifs with c; exacts [does i c, rest i c]⟩
end Graupel.Keygen.Links.Joins.Relay
