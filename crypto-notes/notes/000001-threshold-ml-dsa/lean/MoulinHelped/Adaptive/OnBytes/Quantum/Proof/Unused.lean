import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Quantum.Puncture.Main
import Common.Hops.Main
/-! # The two table games differ only on calls that name the ciphertext of an unused place -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open Common (Layer Game Nothing)
open Quantum.Textbook (pr)
variable {G : Setup} {α S Z : Type} {RS : S → Type} {k : Kit G}

variable {ok ok' : Book k → Spot k → Prop}
theorem point_eq (all : ∀ b e, ok b e) (used : ∀ b e, e ∈ b.made → ok' b e) (s : Eager k) (x : (box k).Place × (box k).X)
    (h : ∀ e, s.2.pub.2 e ∈ tails x.2.1 → e ∈ s.1.made) : tablePoint ok s x = tablePoint ok' s x := by
  obtain ⟨p, x⟩ := x
  refine Prod.ext (funext fun j => ?_) rfl
  cases p with
  | sent e => rfl
  | got e => rfl
  | str key =>
    refine congrArg (fun P => (pickOne P).elim (Sum.inr key) Sum.inl) (funext fun e => propext ?_)
    exact ⟨fun u => ⟨⟨u.1.1, used _ _ (h e u.2.1.2)⟩, u.2⟩, fun u => ⟨⟨u.1.1, all _ _⟩, u.2⟩⟩
theorem inOpen_rest (key y : Bytes) : (inOpen (k := k) key y).2.1 = y := by unfold inOpen; split_ifs <;> rfl
theorem under_rest (b : Book k) (n : ℕ) (y : Bytes) : (b.under n y).2.1 = y := by
  unfold Book.under; cases b.made[n]?; exacts [inOpen_rest .., rfl]
theorem direct_eq (all : ∀ b e, ok b e) (used : ∀ b e, e ∈ b.made → ok' b e) (s : Eager k) (x : RingCall G) (h : ¬ NamesUnused s x) :
    direct (tablePoint ok) ok x s = direct (tablePoint ok') ok' x s := by
  cases x with
  | ask key y =>
    dsimp only [direct]
    rw [point_eq all used s _ fun e m => by_contra fun u => h ⟨e, u, by rwa [inOpen_rest] at m⟩]
  | mine n y =>
    dsimp only [direct]
    rw [point_eq all used s _ fun e m => by_contra fun u => h ⟨e, u, by rwa [under_rest] at m⟩]
  | theirs g ct y =>
    have e1 : (fun e : Spot k => ok s.1 e ∧ e.1.1.2 = g ∧ s.2.pub.2 e = ct) = fun e : Spot k => ok' s.1 e ∧ e.1.1.2 = g ∧ s.2.pub.2 e = ct :=
      funext fun e => propext ⟨fun u => ⟨used _ _ (by_contra fun v => h ⟨e, v, u.2.2 ▸ List.mem_cons_self ..⟩), u.2⟩, fun u => ⟨all _ _, u.2⟩⟩
    have e2 (p : (box k).Place) : tablePoint ok s (p, y, none) = tablePoint ok' s (p, y, none) :=
      point_eq all used s _ fun e (m : s.2.pub.2 e ∈ tails y) => by_contra fun u => h ⟨e, u, List.mem_cons.2 (.inr m)⟩
    dsimp only [direct]
    rw [e1, e2]
  | enc g h' c => rfl
  | fall g => rfl
theorem plus_pointwise {U : Upper G α} (pt : Eager k → (box k).Place × (box k).X → Z) (ok : Book k → Spot k → Prop) :
    Law.Pointwise (queried (U := U)) (Sum.elim Sum.isRight fun _ => true) 1 (plus (eager pt ok) (Side.Reply U)).host := by
  rintro ((⟨key, y⟩ | _ | _ | _ | _) | (_ | y)) s o <;> try cases o
  · by_cases c : s.2.Allows (fun _ => (inOpen (k := k) key y).1) (inOpen (k := k) key y).2
    · refine ⟨.ask (.inr (pt s (inOpen key y))) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, ?_⟩
      show (Hop.raise (Hop.lower (direct pt ok (.ask key y) s))).via _ = _
      simp only [direct, if_pos c]
      rfl
    · refine ⟨.ret 0, trivial, ?_⟩
      show (Hop.raise (Hop.lower (direct pt ok (.ask key y) s))).via _ = _
      simp only [direct, if_neg c]
      rfl
  · exact ⟨.ask (.inl (.inr y)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
theorem table_pointwise {U : Upper G α} (only : Bool) :
    Law.Pointwise (queried (U := U)) (Sum.elim Sum.isRight fun _ => true) 1 (plus (tableBox k only) (Side.Reply U)).host :=
  plus_pointwise (tablePoint fun b e => only → e ∈ b.made) fun b e => only → e ∈ b.made
theorem table_agree (s : Eager k) (x : RingCall G) (h : ¬ NamesUnused s x) :
    (plus (tableBox k false) RS).host (.inl x) s = (plus (tableBox k true) RS).host (.inl x) s := by
  have e := direct_eq (ok := fun b e => false → e ∈ b.made) (ok' := fun b e => true → e ∈ b.made) (fun _ _ => nofun) (fun _ _ m _ => m) s x h
  exact congrArg (fun p : Prog (tableBox k true).Z (tableBox k true).V (x.Reply × Eager k) => (Hop.raise (Hop.lower p)).via fun z =>
    (.ask (.inr z) .ret : Prog (S ⊕ (tableBox k true).Z) (Two RS (tableBox k true).V) ((tableBox k true).V z))) e

theorem unused_of (rare : NamesRare) : Unused := by
  intro G k c s α U A₁ E q d n sp meets tab
  let L := plus (tableBox k true) (Side.Reply U)
  let hit (s : L.σ) (x : RingCall G ⊕ Side U) : Prop := ∃ y, x = .inl y ∧ NamesUnused s y
  have fits : Quantum.Puncture.Fits L E A₁ queried counted Sum.isRight 1 q d n := ⟨meets, table_pointwise true, tab⟩
  have one := (Quantum.Puncture.main.2.2.1 _ _ _ _ _ _ _ _ L E () A₁ _ _ _ _ _ _ _ fits (plus (tableBox k false) (Side.Reply U)).host hit (· = true)
    (table_pointwise false) (by
      rintro s (y | y) u
      · exact table_agree s y fun v => u ⟨y, rfl, v⟩
      · rfl)).2.1.2.2
  have two := Quantum.Puncture.main.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ L E () A₁ _ _ _ _ _ _ _ fits hit (3 * places k * c)
    (by rintro s _ ⟨y, rfl, u⟩; cases y <;> first | rfl | cases u) fun p => rare G k c s _ _ E p sp
  have f1 : 0 ≤ Quantum.Puncture.finds L E () A₁ hit Quantum.Puncture.none' true := ENNReal.toReal_nonneg
  have f2 : 0 ≤ Quantum.Puncture.finds L E () A₁ hit Quantum.Puncture.none' false := ENNReal.toReal_nonneg
  refine le_trans one (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))) zero_le_two)) <;> unfold unused <;> linarith
end MoulinHelped.Adaptive.OnBytes.Superposed
