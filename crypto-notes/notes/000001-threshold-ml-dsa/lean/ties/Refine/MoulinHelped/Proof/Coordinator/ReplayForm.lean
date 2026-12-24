import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Proof.Channel.Send
import Refine.MoulinHelped.Proof.Coordinator.Parts
import MoulinHelped.Proof.Packed.CallPlan
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The message of a replay, and the game's test of a message -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {H : Here G} {b : Message G} {l : Link G} {t : MoulinHelped.Task G} {j : Party G} {p : ByteBlame.Parts G} {n : ℕ}

/-- The fields of round n + 1 of a batch, before the commit point. -/
def Before (t : MoulinHelped.Task G) (n : ℕ) : MoulinHelped.Field G → Prop
  | .nonces => n = 0 | .ciphertexts .. | .batched .. => False | .sum .. => t.receivers = ∅
  | .octets s => (n = 0 ∨ n = 3) ∧ s = t.rounders.sort (· ≤ ·) ∨ n = 1 ∧ s = t.partyList | _ => True
theorem kinds (hb : Road.Batch t) : (∃ S key K T, t = .batch S key ⟨K, 0, 0, T⟩) ∨ ∃ S key K k w T, t = .batch S key ⟨K, k + 1, w, T⟩ := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  · cases hb.2
  · obtain ⟨-, rfl⟩ | ⟨a, -⟩ := hb.1.2.2.2.2.2.2
    · exact .inl ⟨S, key, K, T, rfl⟩
    · cases a
  · exact .inr ⟨S, key, K, k, w, T, rfl⟩
  · cases hb.2
theorem before (hb : Road.Batch t) (hn : n ≤ Road.lockAt t) : (∀ f ∈ t.rounds.getD n [], Before t n f) ∧
    (t.rounds.getD n []).countP (· matches .octets _) ≤ 1 := by
  obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds hb
  · change n ≤ 16 at hn
    interval_cases n <;> simp [Task.rounds, checkRounds, Before, Task.receivers]
  · change n ≤ 17 at hn
    interval_cases n <;> simp [Task.rounds, Before, Task.receivers]
theorem batch_new (hb : Road.Batch t) : t.receivers = ∅ := by obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds hb <;> rfl
theorem batch_parties (hb : Road.Batch t) : partyList t = t.partyList := by simp [partyList, Task.receiverList, batch_new hb]

def bareOf (x : MoulinHelped.Field G × List Bytes) : Bytes := match x.1 with | .echo .. | .batched .. => x.2.headD [] | _ => x.2.flatten
def sameAt (t : MoulinHelped.Task G) (i : Party G) (b : Message G) (x : MoulinHelped.Field G × List Bytes) : Prop := match x.1 with
  | .sum _ f => x.2.take 1 ⊆ [MoulinHelped.pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [MoulinHelped.pack f b.toCoordinator]
  | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => MoulinHelped.pack (dealForm t d) (b.deal d j)
  | .packed n => x.2 = (packing t i n b).map fun y => MoulinHelped.pack [y.1] y.2
  | .list _ | .echo .. => x.2.take 1 ⊆ [MoulinHelped.pack (x.1.entry t i) (b.entry i)] | _ => True
theorem flatten_forms : ∀ {L : List (Form × Vals)} {x : List Bytes}, List.Forall₂ FitsPiece (L.map fun y => (y.1, 0)) x →
    x.flatten.length = (L.flatMap fun y => MoulinHelped.pack y.1 y.2).length ∧ (x.flatten = L.flatMap (fun y => MoulinHelped.pack y.1 y.2) ↔ x = L.map fun y => MoulinHelped.pack y.1 y.2)
  | [], _, h => by cases h; simp
  | y :: L, _, h => by
    cases h with
    | cons u h =>
      obtain ⟨v, rfl⟩ := u.pack
      have e : (MoulinHelped.pack y.1 v).length = (MoulinHelped.pack y.1 y.2).length := by rw [Byte.pack_length, Byte.pack_length]
      obtain ⟨a, c⟩ := flatten_forms h
      refine ⟨by simp only [List.flatten_cons, List.flatMap_cons, List.length_append, e, a], ?_⟩
      rw [List.flatten_cons, List.flatMap_cons, List.map_cons, List.cons.injEq, ← c]
      exact ⟨fun u => List.append_inj u e, fun u => by rw [u.1, u.2]⟩
theorem packing_forms (t : MoulinHelped.Task G) (j n) (b b' : Message G) : (packing t j n b).map (·.1) = (packing t j n b').map (·.1) := by
  unfold packing; split_ifs <;> simp [Function.comp_def]
theorem packed_form (t : MoulinHelped.Task G) (j n) (b : Message G) : ((packing t j n {}).map fun x => (([x.1], 0) : Form × ℕ)) =
    ((packing t j n b).map fun y => (([y.1], y.2) : Form × Vals)).map fun y => (y.1, 0) := by
  have := congrArg (List.map fun x => (([x], 0) : Form × ℕ)) (packing_forms t j n {} b)
  simpa only [List.map_map, Function.comp_def] using this
theorem flatMap_each {α β : Type} {f g : α → List β} : ∀ (L : List α), (∀ x ∈ L, (f x).length = (g x).length) → L.flatMap f = L.flatMap g →
    ∀ x ∈ L, f x = g x
  | [], _, _, _, hx => nomatch hx
  | a :: L, hl, e, x, hx => by
    have := List.append_inj e (hl a (by simp))
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [this.1, flatMap_each L (fun y hy => hl y (by simp [hy])) this.2 x hx]
theorem fits_pack (F : Form) (v : Vals) : FitsPiece (F, 0) (MoulinHelped.pack F v) := ⟨v, [], by simp, rfl⟩
theorem fits_packs : ∀ L : List (Form × Vals), List.Forall₂ FitsPiece (L.map fun y => (y.1, 0)) (L.map fun y => MoulinHelped.pack y.1 y.2)
  | [] => .nil
  | _ :: L => .cons (fits_pack _ _) (fits_packs L)
theorem fits_bytes (w : ℕ) : ∀ (k : ℕ) (y : Bytes), y.length = w * k →
    ∃ q : List Bytes, List.Forall₂ FitsPiece (List.replicate k ([], w)) q ∧ q.flatten = y
  | 0, y, e => ⟨[], .nil, (List.length_eq_zero_iff.1 e).symm⟩
  | k + 1, y, e => by
    obtain ⟨q, a, c⟩ := fits_bytes w k (y.drop w) (by rw [List.length_drop, e, Nat.mul_succ]; omega)
    exact ⟨y.take w :: q, .cons ⟨0, _, rfl, List.length_take_of_le (by rw [e, Nat.mul_succ]; omega)⟩ a, by rw [List.flatten_cons, c, List.take_append_drop]⟩
variable (ht : H.l.task = l.task) (hj : H.l.party = j) (n1 : 1 ≤ n)
include ht hj n1
theorem piece_iff (ho : j ∈ l.task.partyList) {x : MoulinHelped.Field G × List Bytes} (hf : Before l.task n x.1) (u : List.Forall₂ FitsPiece (formH l j x.1) x.2)
    (oct : x.1 matches .octets _ → j ∈ x.1.senders l.task → x.2.flatten = H.entryAt X b x.1) :
    let e := if j ∈ x.1.senders l.task then H.entryAt X b x.1 else []
    (bareOf x).length = e.length ∧ (bareOf x = e ↔ sameAt l.task j b x) := by
  obtain ⟨f, x⟩ := x
  dsimp only at *
  by_cases c : j ∈ f.senders l.task
  swap
  · rw [formH_none c] at u; cases u; rw [if_neg c]; cases f <;> first | exact hf.elim | exact (c ho).elim | simp [bareOf, sameAt]
  rw [if_pos c]
  have one {F : Form} {y : Bytes} {v} (w : FitsPiece (F, 0) y) : y.length = (MoulinHelped.pack F v).length ∧ (y = MoulinHelped.pack F v ↔ [y] ⊆ [MoulinHelped.pack F v]) := by
    obtain ⟨v', rfl⟩ := w.pack
    exact ⟨by rw [Byte.pack_length, Byte.pack_length], by simp⟩
  cases f
  all_goals simp only [formH, sentForm, c, not_true, if_false, if_true] at u
  case nonces => exact absurd hf (by simp only [Before]; omega)
  case ciphertexts => exact hf.elim
  case batched => exact hf.elim
  case clear => cases c
  case word => cases c
  case image => cases c
  case octets s => have := oct rfl c; simp only [bareOf, sameAt, this, and_self]
  case packed m =>
    rw [packed_form l.task j m b] at u
    simpa only [bareOf, sameAt, Here.entryAt, ht, hj, List.flatMap_map, List.map_map, Function.comp_def] using flatten_forms u
  case deal d =>
    obtain ⟨a, e⟩ := flatten_forms (L := ((Field.deal d).targets l.task j).map fun i => (dealForm l.task d, b.deal d i)) (x := x) (by rwa [List.map_map])
    simp only [bareOf, sameAt, Here.entryAt, ht, hj, List.flatMap_map, List.map_map, Function.comp_def] at a e ⊢
    refine ⟨a, e.trans ⟨.inr, fun h => h.elim (fun h => ?_) id⟩⟩
    obtain rfl := List.subset_nil.1 h
    rw [List.map_eq_nil_iff.1 (List.forall₂_nil_right_iff.1 u)]; rfl
  case sum => cases u with | cons w u => cases u; simpa [bareOf, sameAt, Here.entryAt, ht, show l.task.receivers = ∅ from hf] using one w
  case toCoordinator => cases u with | cons w u => cases u; simpa [bareOf, sameAt, Here.entryAt] using one w
  case list => cases u with | cons w u => cases u; simpa [bareOf, sameAt, Here.entryAt, ht, hj] using one w
  case echo => cases u with | cons w u => simpa [bareOf, sameAt, Here.entryAt, ht, hj] using one w
/-- The entries of a message in a row. -/
def entriesAt (X : Tables) (H : Here G) (b : Message G) (l : Link G) (j : Party G) : Bytes :=
  (l.fields.filter (j ∈ ·.senders l.task)).flatMap (H.entryAt X b)
omit ht hj n1 in
theorem filter_flatMap' {α β : Type} (c : α → Prop) [DecidablePred c] (g : α → List β) (L : List α) :
    (L.filter (c ·)).flatMap g = L.flatMap fun x => if c x then g x else [] := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases u : c x <;> simp [u, ih]
omit ht hj n1 in
theorem Parted.fields (F : Parted l j p) : p.map (·.1) = l.fields ∧ ∀ x ∈ p, List.Forall₂ FitsPiece (formH l j x.1) x.2 := by
  unfold Parted at F
  generalize l.fields = fs at F
  induction F with
  | nil => simp
  | cons a _ ih => exact ⟨by rw [List.map_cons, a.1, ih.1], List.forall_mem_cons.2 ⟨a.1 ▸ a.2, ih.2⟩⟩
/-- The message less its tags is the replay's just when the game's test passes. -/
theorem met_iff (ho : j ∈ l.task.partyList) (F : Parted l j p) (hf : ∀ f ∈ l.fields, Before l.task n f)
    (oct : ∀ x ∈ p, x.1 matches .octets _ → j ∈ x.1.senders l.task → x.2.flatten = H.entryAt X b x.1) :
    untagged p = entriesAt X H b l j ↔ Same l.task j b p := by
  obtain ⟨F1, F2⟩ := F.fields
  have each (x) (hx : x ∈ p) := piece_iff (X := X) (b := b) ht hj n1 ho (hf _ (F1 ▸ List.mem_map_of_mem hx)) (F2 x hx) (oct x hx)
  rw [entriesAt, filter_flatMap', ← F1, List.flatMap_map]
  exact ⟨fun e x hx => (each x hx).2.1 (flatMap_each (f := bareOf) p (fun x hx => (each x hx).1) e x hx),
    fun s => List.flatMap_congr (f := bareOf) fun x hx => (each x hx).2.2 (s x hx)⟩
omit ht hj in
/-- The message of a replay has the due forms, and without its tags it is its entries. -/
theorem sent_parted (hn : H.l.n = n) (hl : H.l.last = b) (hz : H.Sized X) (hf : ∀ f ∈ H.l.fields, Before H.l.task n f) :
    ∃ p, Parted H.l H.l.party p ∧ whole p = sentAt X .replay H b ∧ untagged p = entriesAt X H b H.l H.l.party := by
  have one (f) (u : f ∈ H.l.fields) : ∃ q, List.Forall₂ FitsPiece (formH H.l H.l.party f) q ∧
      q.flatten = (if H.l.party ∈ f.senders H.l.task then H.entryAt X b f ++
        List.replicate (if isTagged f then 32 * (f.targets H.l.task H.l.party).length else 0) 0 else []) ∧
      bareOf (f, q) = if H.l.party ∈ f.senders H.l.task then H.entryAt X b f else [] := by
    by_cases c : H.l.party ∈ f.senders H.l.task
    swap
    · exact ⟨[], formH_none c ▸ .nil, by simp [c], by cases f <;> simp [c, bareOf]⟩
    have bf := hf f u; have sz := hz f u c
    simp only [c, if_true]
    cases f
    all_goals simp only [formH, sentForm, c, not_true, if_false, if_true, isTagged, Bool.false_eq_true, List.replicate_zero, List.append_nil]
    case nonces => exact absurd bf (by simp only [Before]; omega)
    case ciphertexts => exact bf.elim
    case batched => exact bf.elim
    case clear => cases c
    case word => cases c
    case image => cases c
    case octets s =>
      have sz := sz rfl
      rw [hl, if_neg (by simp [routeOf]), one_mul] at sz
      simp only [entryShape, shapeSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_const'] at sz ⊢
      split_ifs at sz ⊢ <;> exact (fits_bytes _ _ _ sz).imp fun q a => ⟨a.1, a.2, a.2⟩
    case packed m =>
      refine ⟨_, packed_form H.l.task H.l.party m b ▸ fits_packs _, ?_, ?_⟩ <;> simp [bareOf, Here.entryAt, List.flatMap_def, Function.comp_def]
    case deal d =>
      refine ⟨_, by simpa only [List.map_map, Function.comp_def, Field.piece] using fits_packs (((Field.deal d).targets H.l.task H.l.party).map fun i => (dealForm H.l.task d, b.deal d i)), ?_, ?_⟩ <;>
        simp [bareOf, Here.entryAt, List.flatMap_def, Function.comp_def]
    case sum =>
      have : H.l.task.receivers = ∅ := bf
      exact ⟨_, .cons (fits_pack _ b.sum) .nil, by simp [Here.entryAt, this], by simp [bareOf, Here.entryAt, this]⟩
    case toCoordinator => exact ⟨_, .cons (fits_pack _ b.toCoordinator) .nil, by simp [Here.entryAt], by simp [bareOf, Here.entryAt]⟩
    case list => exact ⟨_, .cons (fits_pack _ (b.entry H.l.party)) .nil, by simp [Here.entryAt], by simp [bareOf, Here.entryAt]⟩
    case echo w s s' F M =>
      obtain ⟨q, a, c⟩ := fits_bytes 32 _ (List.replicate (32 * ((Field.echo w s s' F M).targets H.l.task H.l.party).length) 0) List.length_replicate
      exact ⟨_ :: q, .cons (fits_pack _ _) (by rwa [List.map_const']), by rw [List.flatten_cons, c]; rfl, rfl⟩
  rw [sentAt, entriesAt, filter_flatMap', filter_flatMap']
  unfold Parted
  generalize H.l.fields = fs at one
  induction fs with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨q, a1, a2, a3⟩ := one f (by simp)
    obtain ⟨p, b1, b2, b3⟩ := ih fun g u => one g (by simp [u])
    exact ⟨(f, q) :: p, .cons ⟨rfl, a1⟩ b1, by rw [List.flatMap_cons, ← a2, ← b2]; rfl, by rw [List.flatMap_cons, ← a3, ← b3]; rfl⟩
end Refine.Helped.Coordinator
