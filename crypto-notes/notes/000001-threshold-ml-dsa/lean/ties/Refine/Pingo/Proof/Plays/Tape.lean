import Refine.Pingo.Proof.Plays.Does
/-! # What the table answers -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ} (A : W.Agree) {α : Type}

theorem sure_of {α : Type} [Nonempty α] {p : PMF α} {a : α} (h : p = pure a) : sure p = a := by
  have e : (pure (sure p) : PMF α) = pure a := (Classical.epsilon_spec (p := fun a => p = pure a) ⟨a, h⟩).symm.trans h
  have := congrArg PMF.support e
  simpa [pure] using this
section Facts
include A
theorem facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ 1 ≤ Γ.row.extra :=
  (by decide : ∀ r ∈ Coin.rows.take 10, r.f + 1 ≤ r.active ∧ r.active ≤ r.T ∧ 5 ≤ r.T ∧ r.T ≤ 17 ∧ 1 ≤ r.extra) _ A.row
theorem turns_le : 0 < Γ.turns ∧ Γ.turns ≤ Γ.row.T := by have := facts A; unfold Family.turns; split <;> omega
theorem seat_inj (j : Place Γ) (b : ℕ) : Function.Injective (Γ.seat j b) := by
  intro a a' h
  have := facts A; have := a.2; have := a'.2
  have e : (b % Γ.turns + a.val) % Γ.row.T = (b % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
theorem slot_iff (b : ℕ) (a : Slot Γ) : W.K.slot b = some a ↔ Γ.seat W.K.j b a = W.K.j := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro h
    obtain ⟨a', e⟩ := Option.isSome_iff_exists.1 (show (W.K.slot b).isSome from List.find?_isSome.2 ⟨a, List.mem_finRange a, by simpa using h⟩)
    rw [e, seat_inj A _ b ((by simpa using List.find?_some e : Γ.seat W.K.j b a' = W.K.j).trans h.symm)]
theorem slotOf_seat (b : ℕ) (a : Slot Γ) : W.slotOf b (W.L.S (Γ.seat W.K.j b a)) = a := by
  unfold World.slotOf
  rw [List.findIdx_eq (by simp)]
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.getElem_finRange, decide_eq_false_iff_not]
  intro e
  have := congrArg Fin.val (seat_inj A _ b (W.L.S.injective e))
  simp at this; omega
theorem party_eq (p : Place Γ) : W.K.party p = (W.L.S p).val := by rw [Signer.party, A.layout.1]; rfl
theorem turnOf_val (b : Serial) : (turnOf W.K.j b).val = b.val % Γ.turns :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ (turns_le A).1).trans_le (turns_le A).2)
theorem turnOf_ofNat (n : ℕ) (h : n < Γ.turns) : (turnOf W.K.j (.ofNat _ n)).val = n := by
  have := turns_le A; have := facts A
  rw [turnOf_val A, Fin.val_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 16 by omega), Nat.mod_eq_of_lt h]
theorem depth_eq : W.K.depth = W.L.depth := by rw [Signer.depth, A.layout.2.2.1]; rfl
end Facts
theorem seat_any (j j' : Place Γ) (b : ℕ) : Γ.seat j b = Γ.seat j' b := rfl
theorem active_mod (b : ℕ) (p : Place Γ) : Γ.Active (b % Γ.turns) p ↔ Γ.Active b p := by simp only [Family.Active, seat_mod]
theorem team_mod (L : Layout Γ) (b : ℕ) : L.team (b % Γ.turns) = L.team b := by simp only [Layout.team, Family.actives, active_mod]

/-! ## Tapes -/
variable {b : ℕ} {res : Option (Coins × Dig)}
theorem group_inj : Function.Injective W.L.group := fun _ _ h =>
  Subtype.ext (compl_injective (Finset.map_injective _ h))
theorem read_set (U) (c : Cell Γ) : ∃ t, W.table b res (.inr (.read (W.L.group U) c)) = W.cell b (fun l x => W.K.ofSet l x U) t c := by
  have h : ∃ U', W.L.group U' = W.L.group U := ⟨U, rfl⟩
  have e : (fun l x => if h : ∃ U', W.L.group U' = W.L.group U then W.K.ofSet l x h.choose else 0) = fun l x => W.K.ofSet l x U :=
    funext₂ fun l x => by rw [dif_pos h, group_inj h.choose_spec]
  exact ⟨_, by rw [World.table, e]⟩
theorem read_pair (p : Place Γ) (G) (hG : {W.L.S W.K.j, W.L.S p} = G) (c : Cell Γ) :
    ∃ s, W.table b res (.inr (.read G c)) = W.cell b s (fun l x => W.K.ofPair l x p) c := by
  have h : ∃ p', ({W.L.S W.K.j, W.L.S p'} : Finset (Party Γ)) = G := ⟨p, hG⟩
  have e := h.choose_spec.trans hG.symm
  have : h.choose = p := by
    have m1 : W.L.S h.choose ∈ ({W.L.S W.K.j, W.L.S p} : Finset _) := e ▸ by simp
    have m2 : W.L.S p ∈ ({W.L.S W.K.j, W.L.S h.choose} : Finset _) := e.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, W.L.S.injective.eq_iff] at m1 m2
    rcases m1 with m1 | m1
    · rcases m2 with m2 | m2
      · rw [m1, m2]
      · exact m2.symm
    · exact m1
  have e' : (fun l x => if h : ∃ p', {W.L.S W.K.j, W.L.S p'} = G then W.K.ofPair l x h.choose else 0) = fun l x => W.K.ofPair l x p :=
    funext₂ fun l x => by rw [dif_pos h, this]
  exact ⟨_, by rw [World.table, e']⟩
theorem can_ask (x : Ask Γ) : Can (W.table b res) (ask x) (W.table b res (.inr x)) := Can.ask (g := W.table b res) (.inr x)
theorem can_ora (z : Other Γ) : Can (W.table b res) (ora z) (W.oracle (.other z)) := Can.ask (g := W.table b res) (.inl (.other z))
theorem can_cells (c : Cell Γ) (r : Sets Γ.row.T Γ.row.f → c.Ans) (h : ∀ U t, W.cell b (fun l x => W.K.ofSet l x U) t c = r U) :
    Can (W.table b res) (cells W.L c) r :=
  Can.forAll _ _ fun U => (can_ask (.read (W.L.group U) c)).to (let ⟨t, e⟩ := read_set (b := b) (res := res) U c; e.trans (h U t))
theorem can_pairs (c : Cell Γ) (r : Place Γ → c.Ans) (h : ∀ p s, W.cell b s (fun l x => W.K.ofPair l x p) c = r p) :
    Can (W.table b res) (_root_.Pingo.pairs W.L W.K.j c) r :=
  Can.forAll _ _ fun p => (can_ask (.read _ c)).to (let ⟨s, e⟩ := read_pair (b := b) (res := res) p _ rfl c; e.trans (h p s))
theorem read_from (f : Flow) (m : List ℕ) (e k : ℕ) (hk : m[e]! = k) (h : k ≤ 63) :
    Masks.read (k + 43) (Masks.fill (World.from256 f m e)) 0 = piece f m e := by
  have q (i : ℕ) (hi : i < 32 + 2 * (k + 43)) : Masks.fill (World.from256 f m e) i = bitsOf f (place m e + i) := by
    simp [Masks.fill, show i < 256 by omega, World.from256, hk, Masks.width, hi]
  have o : Masks.ones (Masks.fill (World.from256 f m e)) 0 32 = Masks.ones (bitsOf f) (place m e) 32 :=
    Finset.sum_congr rfl fun i hi => by rw [q _ (by simp at hi; omega), Nat.zero_add]
  have n (a : ℕ) (ha : a ≤ 32 + (k + 43)) : Masks.number (Masks.fill (World.from256 f m e)) a (k + 43) = Masks.number (bitsOf f) (place m e + a) (k + 43) :=
    Finset.sum_congr rfl fun i hi => by rw [q _ (by simp at hi; omega), Nat.add_assoc]
  rw [piece, hk, Masks.read, Masks.read, o, n _ (by omega), n _ (by omega)]
  simp only [Nat.zero_add, Nat.add_assoc]
theorem size_at (e : Entry) : sizes[e.index]! = e.size := order_get _ e
theorem leaf_size (e : Leaf) : (sizes.take 258)[e.index]! = e.size ∧ e.size ≤ 63 := by
  have h : e.index < 258 := by rcases e with t | _ <;> simp [Leaf.index]; omega
  refine ⟨?_, by rcases e with t | _ <;> simp [Leaf.size]⟩
  rw [← show sizes[e.index]! = e.size from size_at (.inl e), getElem!_pos _ _ (by simp [sizes_length]; omega),
    getElem!_pos _ _ (by simp [sizes_length]; omega), List.getElem_take]
theorem later_size (e : Later) : (sizes.drop 258)[e.index - 258]! = e.size ∧ e.size ≤ 63 := by
  have h : 258 ≤ e.index ∧ e.size ≤ 63 := by revert e; decide +kernel
  have h' : e.index < 311 := index_lt (.inr e)
  refine ⟨?_, h.2⟩
  rw [← show sizes[e.index]! = e.size from size_at (.inr e), getElem!_pos _ _ (by simp [sizes_length]; omega),
    getElem!_pos _ _ (by simp [sizes_length]; omega), List.getElem_drop]
  simp only [show 258 + (e.index - 258) = e.index by omega]
include A
theorem can_kappa (pid : Dig) (n p : Place Γ) (t : Fin 128) :
    Can (W.table b res) (pieces W.L (.kappa pid n (W.L.S p) t)) (W.K.kappaPieces (ofFn pid) n p t) :=
  ((can_cells _ _ fun _ _ => rfl).on _).to (funext fun U => by
    rw [Signer.kappaPieces, party_eq A]; exact read_from _ _ _ 14 (by rw [getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl) (by decide))
theorem can_leaf (pid : Dig) (n : Serial) (p : Place Γ) (e : Leaf) :
    Can (W.table b res) (pieces W.L (.leaf pid n (W.L.S p) e)) (W.K.leafPieces (ofFn pid) n p e) :=
  ((can_cells _ _ fun _ _ => rfl).on _).to (funext fun U => by
    rw [Signer.leafPieces, party_eq A]; exact read_from _ _ _ _ (leaf_size e).1 (leaf_size e).2)
theorem can_bits (pid : Dig) (n k : Serial) (a : Slot Γ) :
    Can (W.table b res) (bits W.L pid n k (Γ.seat W.K.j n a)) (W.K.bit (ofFn pid) n k a) :=
  Can.forAll _ _ fun l => can_cells _ _ fun U t => by simp only [World.cell, slotOf_seat A]; rfl
theorem can_masks (pid ct : Dig) (n k : Serial) (pick) (a : Slot Γ) : let p := Γ.seat W.K.j n a
    Can (W.table b res) (masksOf W.L ⟨pid, n, W.L.S p, ct, k, pick⟩ (turnOf W.K.j n) p) (W.K.masks (ofFn pid) n (ofFn ct) k a) := by
  intro p
  refine (Can.forAll _ _ fun t => can_kappa A pid _ p t).seq ((Can.forAll _ _ fun e => can_leaf A pid n p e).seq
    ((Can.forAll _ (fun e U => piece (W.K.ofSet "pingo/late" (input (ofFn ct) [k, W.K.party p]) U) (sizes.drop 258) (e.index - 258)) fun e => ?_).seq
      ((can_bits A pid n k a).seq ((Can.ret _).to ?_))))
  · exact ((can_cells _ _ fun _ _ => rfl).on _).to (funext fun U => by
      rw [party_eq A]; exact read_from _ _ _ _ (later_size e).1 (later_size e).2)
  · rw [turnOf_val A]; rfl
/-- The place of a mask of the folding in the list of 19. -/
def at19 (m : Option (Fin 9 × Bool)) : ℕ := m.elim 18 fun x => 2 * x.1 + x.2.toNat
theorem can_folds (pid ct : Dig) (n k : Serial) (pick) (p : Place Γ) :
    Can (W.table b res) (foldsOf W.L ⟨pid, n, W.L.S p, ct, k, pick⟩) fun m => W.K.foldPieces (ofFn ct) k p (at19 m) :=
  Can.forAll _ _ fun m => can_cells _ _ fun U t => by rw [Signer.foldPieces, party_eq A]; rfl
omit A
theorem levels_list (μ : ℕ → F) : Pingo.levels (fun m => μ (at19 m)) = Pingo.pairs ((List.range 19).map μ) ∧
    ((List.range 19).map μ)[18]! = μ 18 := by
  refine ⟨funext fun l => ?_, rfl⟩
  fin_cases l <;> rfl
theorem can_oracles {p : Prog (Ora Γ) Ora.Ans α} {a} (h : Can W.oracle p a) : Can (W.table b res) (onOracles p) a :=
  Can.thru (fun x => Can.ask (g := W.table b res) (.inl x)) h

/-! ## The public steps -/
/-- The public program, served by the vault v under the table, can give a and leave v'. -/
abbrev Act' (W : World Γ) (b : ℕ) (res : Option (Coins × Dig)) (p : Acts Γ α) (v : Vault Γ) (a : α) (v' : Vault Γ) : Prop :=
  Does (W.table b res) (Vault.serve W.key.1.2 W.part W.L W.K.j) p v a v'
variable {v : Vault Γ}
theorem does_ora (z : Ora Γ) : Act' W b res (call (R := Two Ora.Ans Act.Ans) (.inl z)) v (W.oracle z) v :=
  Does.ask (x := Sum.inl z) ((can_oracles (Can.ask z)).on _)
theorem does_hash (z : Other Γ) : Act' W b res (Pingo.hash z) v (W.oracle (.other z)) v := does_ora (.other z)
theorem does_dig (p : Point Γ) : Act' W b res (_root_.Pingo.dig p) v (fix 64 (W.point p)) v := does_ora (.other (.digest p))
theorem does_act {x : Act Γ} {r v'} (h : Can (W.table b res) (v.answer W.key.1.2 W.part W.L W.K.j x) (r, v')) : Act' W b res (act x) v r v' :=
  Does.ask (x := Sum.inr x) h
theorem does_oracles {p : Prog (Ora Γ) Ora.Ans α} {a} (h : Can W.oracle p a) : Act' W b res (onOracles p) v a v := Does.thru does_ora h
theorem does_fips {p : Common.P α} {a} (h : Can (fun y i => Fips204.real.H y i.val) p a) : Act' W b res (fips p) v a v :=
  Does.thru (fun y => does_hash (.fips y)) h
end Pl

end Refine.Pingo
