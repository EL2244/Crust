import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
/-! # Calls under keys that falls have shown -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type}

/-- The private oracles that a shown key, draw or secret leads to. -/
def Leaf : Cell G → Prop | .key .. | .drawn .. | .nonce .. | .secret .. | .seeds .. | .beside .. => True | _ => False
theorem vault_leaf {m : Type → Type 1} [Monad m] (k : Vault G) {rd : (c : Cell G) → m c.Ans} {rest : (x : Spot G) → m x.Ans}
    (P : (γ : Type) → m γ → Prop) (h : ∀ c, Leaf c → P _ (rd c)) (x) (h' : P _ (rest x)) : P _ (k.ask rd rest x) := by
  unfold Vault.ask
  split
  · cases k.fallen.find? _
    exacts [h', h (.drawn ..) trivial]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.nonce ..) trivial, h (.beside _ _ (.nonce ..)) trivial]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.secret ..) trivial, h (.beside _ _ (.secret ..)) trivial]]
  · cases k.draws.find? _
    exacts [h', by dsimp only [Option.elim]; split; exacts [h (.seeds ..) trivial, h (.beside _ _ (.seeds ..)) trivial]]
  · exact h'
theorem locked_leaf {m : Type → Type 1} {a : (x : Spot G) → m x.Ans} (P : (γ : Type) → m γ → Prop) (h : ∀ k u, P _ (a (.keyed k u))) (k o R u) : P _ (locked a k o R u) := by
  cases u
  exacts [h k (.run ..), h k (.echo ..), h k (.mark ..)]
/-- The private oracles that are uniform. -/
def Even : Extra G → Prop | .given .. => False | _ => True
section
variable {m : Type → Type 1} [Monad m] (s : Chest G) {rd : (c : Cell G) → m c.Ans} {rx : (c : Extra G) → m c.Ans} (P : (γ : Type) → m γ → Prop)
  (h : ∀ c, Leaf c → P _ (rd c)) (h' : ∀ c, Even c → P _ (rx c)) (ret : ∀ γ a, P γ (pure a))
include h h' in
omit [Monad m] in
theorem own_leaf (hid o R u) : P _ (s.own rd rx hid o R u) := by
  cases u
  exacts [by rw [Chest.own]; split; exacts [h (.key ..) trivial, h' (.run ..) trivial], h' (.echo ..) trivial, h' (.mark ..) trivial]
include h h' in
omit [Monad m] in
theorem ownAt_leaf (hid o p u) : P _ (s.ownAt rd rx hid o p u) := by
  cases u
  exacts [by rw [Chest.ownAt]; split; exacts [h (.key ..) trivial, h' (.run ..) trivial], h' (.echo ..) trivial, h' (.mark ..) trivial]
include h' in
omit [Monad m] in
theorem read_leaf (x) : P _ (Chest.read rx x) := by
  obtain ⟨k | n, y⟩ := x
  exacts [h' (.base (.half k y)) trivial, h' (.table n y) trivial]
include h' ret in
theorem late_leaf (o rid x n) : P _ (s.late rx o rid x n) := by
  rw [Chest.late]; cases s.lates.lookup _
  exacts [h' (.pad ..) trivial, ret _ _]
include h h' ret in
theorem chest_leaf (hid) {rest : (x : Spot G) → m x.Ans} (x) (k : P _ (rest x)) : P _ (s.ask rd rx hid rest x) := by
  refine vault_leaf s.vault P h x ?_
  split
  · cases s.route _
    exacts [k, ownAt_leaf s P h h' ..]
  · cases s.flows.lookup _
    exacts [k, ret _ _]
  · exact k
include h' ret in
theorem more_leaf (x) : P _ (s.more rx x) := by
  cases x with
  | half => exact read_leaf P h' _
  | coins =>
    rw [Chest.more]; cases s.vault.draws.find? _
    exacts [h' (.base (.coins ..)) trivial, by dsimp only [Option.elim]; split; exacts [h' (.coins ..) trivial, h' (.beside _ _ (.coins ..)) trivial]]
  | source =>
    rw [Chest.more]; cases s.wides.lookup _
    exacts [h' (.base (.source _)) trivial, ret _ _]
  | wide =>
    rw [Chest.more]; cases s.wides.find? _
    exacts [h' (.base (.wide _)) trivial, ret _ _]
  | pad =>
    rw [Chest.more]; cases s.route _
    exacts [h' (.base (.pad ..)) trivial, late_leaf s P h' ret ..]
  | context => exact h' (.base (.context ..)) trivial
end

/-! ## The shelf -/
/-- The cells that the books read themselves. -/
def Cell.Plain : Cell G → Prop
  | .base (.streams ..) | .base (.bindKey ..) | .base (.bindSeed ..) | .base (.dither ..) | .key .. | .bindKey .. | .streams .. | .seeds .. | .bindSeed ..
  | .dither .. => False
  | _ => True
/-- The calls by which the books answer a call of the adversary. -/
def Aid.Answers : Aid G → Prop | .cell c => c.Plain | .ask _ | .runKey .. | .seedsOf .. => True | _ => False
/-- A value, or the answer of one cell. -/
def OneCell (p : Cells G α) : Prop := (∃ r, p = .ret r) ∨ ∃ (c : Cell G) (e : c.Ans = α), p = .ask c fun r => .ret (cast e r)
theorem single_read (c : Cell G) : OneCell (read c) := .inr ⟨c, rfl, rfl⟩
theorem single_ask (t : Shelf G) (x : Spot G) : OneCell (t.ask x) := by
  cases x with
  | streams rk n =>
    rw [Shelf.ask]; cases List.find? _ t.keys with
    | none => exact single_read _
    | some z => dsimp only [Option.elim]; cases t.streams.lookup _; exacts [single_read _, .inl ⟨_, rfl⟩]
  | bindKey => rw [Shelf.ask]; cases List.find? _ t.keys <;> exact single_read _
  | bindSeed y n i c => rw [Shelf.ask]; cases Shelf.seed t y i c <;> exact single_read _
  | dither y rid salt i c =>
    rw [Shelf.ask]; cases Shelf.seed t y i c with
    | none => exact single_read _
    | some z =>
      dsimp only [Option.elim]; split_ifs
      · rw [Shelf.dither]; cases t.dithers.lookup (z, salt, c); exacts [single_read _, .inl ⟨_, rfl⟩]
      · exact single_read _
  | _ => exact single_read _
/-- The shelf answers such a call by a value or by one cell, and stays as it is. -/
theorem serve_single (y : Aid G) (a : y.Answers) (t : Shelf G) : ∃ p, OneCell p ∧ y.serve t = (·, t) <$> p := by
  cases y with
  | cell c => exact ⟨_, single_read c, rfl⟩
  | ask x => exact ⟨_, single_ask t x, rfl⟩
  | runKey rid p =>
    rw [Aid.serve]; split_ifs
    exacts [⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩, ⟨_, single_read (.key rid p), rfl⟩, ⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩]
  | seedsOf i s th =>
    rw [Aid.serve]; split_ifs
    exacts [⟨_, single_read (.seeds i s th), rfl⟩, ⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩]
  | _ => exact a.elim
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
