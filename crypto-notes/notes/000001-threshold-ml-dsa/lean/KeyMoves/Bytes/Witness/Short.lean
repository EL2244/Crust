import KeyMoves.Bytes.Witness.Suite
import KeyMoves.Witness.Instance
import Common.Tools.Calls

/-! # Short environments, and the small frame

An environment is *short* if it makes at most `m` moves on each path and no move holds a long list. `clip` makes each environment short: it ends the run at the first
move that is too long or too late.

* `clip_short`: a clipped environment is short.
* `picks_ok`: the written sets meet `PicksOk` in each frame.
* `small_within`: the small frame has at most seven lines in a committee and 35 nodes in a forest. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {α σ : Type}

/-- Sets and lists of lines have at most `a` members, on each side of a run. -/
def shortAct (a : ℕ) : Act (On T) → Bool
  | .invite _ v _ => v.invited.length ≤ 2 * a
  | .hear _ _ l _ => l.length ≤ 2 * a
  | .takeTask _ _ t => #t.sets.1 ≤ a ∧ #t.sets.2 ≤ a
  | .admit _ _ Q .. | .store _ _ _ Q | .mend _ _ _ Q | .holdBare _ _ _ _ _ Q | .holdPadded _ _ _ Q => #Q ≤ a
  | .sendTerm _ o => o.preparers.length ≤ a
  | .answer _ q => q.names.length ≤ a
  | .file _ _ x => x.cells.length ≤ a ∧ ∀ y ∈ x.cells, y.2.2.keys.length ≤ a
  | _ => true
/-- The move holds short lists and at most `2 ^ 14` strings, which is the number in a reply to round 3. -/
def shortMove (a : ℕ) : @Move T → Bool
  | .act x _ => shortAct a x && match x with | .openCoin .. => true | x => x.strings.length ≤ 2 ^ 14
  | .str o => o.strings.length ≤ 2 ^ 14
  | .check _ _ w _ => w.strings.length ≤ 2 ^ 14
  | _ => true
/-- At most `m` moves on each path, all of them short. -/
def Short (a : ℕ) : Prog (@Move T) (fun _ => @Answer T) α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, m => ∀ b, Short a (k b) m
  | .ask x k, m => shortMove a x = true ∧ 0 < m ∧ ∀ r, Short a (k r) (m - 1)

/-- The message with a string in each place where a symbol may stand. -/
def tidyKey (x : Key (On T)) : Key (On T) := .own (bits x)
def tidyCt (c : Ct (On T)) : Ct (On T) := ⟨0, tidyKey c.secret⟩
def tidySeal (h : Seal (On T)) : Seal (On T) := .honest (.own h.string)
def tidyWrap (w : Wrap (On T)) : Wrap (On T) := ⟨.own 0, w.keys.map tidyKey⟩
def tidySheet (s : Sheet (On T)) : Sheet (On T) := { s with seals := s.seals.map fun y => (y.1, y.2.map fun z => (z.1, tidySeal z.2)) }
def tidyAct : Act (On T) → Act (On T)
  | .hear p n l leaf => .hear p n l fun r => { leaf r with ct := tidyCt (leaf r).ct, half := tidyKey (leaf r).half, tagKey := tidyKey (leaf r).tagKey }
  | .roots p n part => .roots p n fun g => tidyWrap (part g)
  | .bind p n seeds got => .bind p n (fun i => tidyKey (seeds i)) got
  | .openCoin p n h => .openCoin p n fun j u => tidySeal (h j u)
  | .answer p q => .answer p { q with ct := tidyCt q.ct }
  | .file p n a => .file p n { a with ct := a.ct.map tidyCt, cells := a.cells.map fun y => (y.1, y.2.1, tidyWrap y.2.2) }
  | .testCell p s X j => .testCell p (tidySheet s) X j
  | .mend p s X Q => .mend p (tidySheet s) X Q
  | x => x
def tidy : @Move T → @Move T | .act x ev => .act (tidyAct x) ev | m => m
theorem tidy_wire (x : Act (On T)) : Wire (tidyAct x) := by
  have wrap (w : Wrap (On T)) : (tidyWrap w).stream = .own 0 ∧ ∀ x ∈ (tidyWrap w).keys, x = .own (bits x) :=
    ⟨rfl, List.forall_mem_map.2 fun _ _ => rfl⟩
  have sheet (s : Sheet (On T)) : ∀ y ∈ (tidySheet s).seals, ∀ z ∈ y.2, ∃ d, z.2 = .honest (.own d) :=
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩
  cases x
  case hear => exact fun _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  case roots => exact fun _ => wrap _
  case bind => exact fun _ => rfl
  case openCoin => exact fun _ _ => ⟨_, rfl⟩
  case answer => exact ⟨rfl, rfl⟩
  case file => exact ⟨fun c e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, rfl⟩, List.forall_mem_map.2 fun _ _ => wrap _⟩
  case testCell | mend => exact sheet _
  all_goals trivial
/-- The environment, ended with `none` at the first move that is not short or comes after `m` moves. Its messages hold strings only. -/
def clip (a : ℕ) : Prog (@Move T) (fun _ => @Answer T) α → ℕ → Prog (@Move T) (fun _ => @Answer T) (Option α)
  | .ret x, _ => .ret (some x)
  | .draw p k, m => .draw p fun b => clip a (k b) m
  | .ask x k, m => cond (shortMove a (tidy x) && !m.beq 0) (.ask (tidy x) fun r => clip a (k r) m.pred) (.ret none)
theorem clip_short (a : ℕ) (B : Prog (@Move T) (fun _ => @Answer T) α) (m : ℕ) : Short a (clip a B m) m := by
  induction B generalizing m with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b m
  | ask x k ih =>
    rw [clip]
    cases e : shortMove a (tidy x) && !m.beq 0
    · trivial
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      exact ⟨e.1, Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e.2), fun r => ih r _⟩
theorem Short.map {a β} {B : Prog (@Move T) (fun _ => @Answer T) α} {m} (h : Short a B m) (f : α → β) : Short a (f <$> B) m := by
  induction B generalizing m with
  | ret x => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem serve_clip {Q : Type} {R : Q → Type} {h h' : @Move T → σ → Prog Q R (@Answer T × σ)} (e : ∀ x s, h (tidy x) s = h' (tidy x) s) (a : ℕ)
    (B : Prog (@Move T) (fun _ => @Answer T) α) (m : ℕ) (s : σ) : (clip a B m).serve h s = (clip a B m).serve h' s := by
  induction B generalizing m s with
  | ret x => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b m s)
  | ask x k ih =>
    rw [clip]
    cases shortMove a (tidy x) && !m.beq 0
    · rfl
    · exact congrArg₂ _ (e x s) (funext fun r => ih ..)

/-- Committees have at most `a` lines, and their forests have at most `ν` nodes, all of them tops. -/
structure Within (F : Frame T) (a ν : ℕ) : Prop where
  room : ∀ π, (F.rings π).room ≤ a
  nodes : ∀ π K kind L, K.N ≤ a → #L ≤ a → (F.layout π K kind L).nodes.length ≤ ν
  tops : ∀ π K kind L W, (F.layout π K kind L).parent W = none
/-- The bad lines with the least other lines, and the first member over the bad lines. -/
def picks (F : Frame T) (P : Public) : Picks (On T) := ⟨fun K => bad P F K ∪ least (K.f - #(bad P F K)) (K.all \ bad P F K),
  fun K L => ((F.design.forest K .own L).members.find? (bad P F K ∩ L ⊆ ·)).getD ∅⟩
theorem plus_subset (F : Frame T) (P K) : (picks F P).plus K ⊆ K.all := union_subset (filter_subset _ _) ((least_subset ..).trans sdiff_subset)
theorem picks_ok (F : Frame T) (P : Public) : PicksOk F P (picks F P) where
  plus K h := by
    have hb : bad P F K ⊆ K.all := filter_subset _ _
    have hN := K.card_all
    refine ⟨subset_union_left, plus_subset .., ?_⟩
    have := h.1.2.2.1; have := h.2
    rw [picks, card_union_of_disjoint (disjoint_sdiff.mono_right (least_subset ..)), card_least (by rw [card_sdiff_of_subset hb]; omega)]
    omega
  own K L h hF := by
    obtain ⟨h1, -, h2, h3⟩ := hF.2.2.1 rfl
    obtain ⟨X, hX, hL, hc⟩ := exists_subsuperset_card_eq (s := bad P F K ∩ L) (t := L) inter_subset_right
      ((card_le_card inter_subset_left).trans h.2) (by omega)
    obtain ⟨U, hU, hXU⟩ := h2 X (mem_powersetCard.2 ⟨hL, hc⟩)
    rcases e : (F.design.forest K .own L).members.find? (bad P F K ∩ L ⊆ ·) with _ | V
    · exact absurd (hX.trans hXU) (by simpa using List.find?_eq_none.1 e U (List.mem_filter.2 ⟨hF.2.2.2.2.2.1 U hU, by simpa using hU⟩))
    · simp only [picks, e, Option.getD_some]
      exact ⟨by simpa using (List.mem_filter.1 (List.mem_of_find?_eq_some e)).2, by simpa using List.find?_some e⟩

open KeyMoves.Witness (T₀ rings layout)
/-- The small frame: `n` honest places with `cap` nonces each, strings of 256 bits, and the rings with seven points. Each four places share an epoch. -/
def small (n cap : ℕ) (S : Suite) : Frame T₀ := ⟨n, cap, 256, S, fun _ => rings, id, layout, fun p => (⟨0, false⟩, p / 4)⟩
theorem small_within (n cap S) : Within (small n cap S) 7 35 where
  room _ := le_rfl
  nodes π K kind L hK hL := by
    have choose (x : Finset ℕ) (h : #x ≤ 7) (f) : (((rising x).sublistsLen f).map List.toFinset).length ≤ 35 := by
      rw [List.length_map, List.length_sublistsLen, length_rising]
      exact ((Nat.choose_le_choose f h).trans (Nat.choose_le_middle f 7)).trans (by decide)
    cases kind
    · exact choose _ (K.card_all.trans_le hK) _
    · show (ite ..: Layout).nodes.length ≤ _
      split
      exacts [show 7 ≤ 35 by decide, choose _ hL _]
    · exact Nat.zero_le _
  tops π K kind L W := by
    cases kind; · rfl
    · show (ite ..: Layout).parent W = _
      split <;> rfl
    · rfl

end KeyMoves.Bytes.Witness
