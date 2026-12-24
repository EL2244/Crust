import Refine.OutsideTables.Proof.Honest.Parts
/-! # An honest hand-off is taken, and its sums fit -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open Refine.Frazil (chunk)
open Refine.Frazil.Desk (shownBytes)

instance : Nonempty Kept := ⟨⟨0, 0, 0, 0, 0, []⟩⟩
theorem total_isSome {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} (h : ∀ a ∈ l, (f a).isSome) : ∃ y, total l f = some y :=
  ⟨_, total_some.2 ⟨h, rfl⟩⟩
theorem read_residues {n : ℕ} {b : Bytes} {w : Vals} (h : readVals (n, 0) b = some w) : ∃ l, unpackP n b = some l ∧ w.1 = cast l := by
  unfold readVals at h
  dsimp only at h
  split at h
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨l, by rwa [List.take_of_length_le (by rw [‹b.length = _›, valLen]; simp)] at e, rfl⟩
  · cases h
theorem sum_nat {R : Type} [AddCommMonoid R] (l : List ℕ) (f : ℕ → ℕ → R) (i : ℕ) : (l.map f).sum i = (l.map (f · i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
/-- A row that goes round the slots, as a map of sums. -/
def spreadHom (p : Profile) (O : List ℕ) (a w : ℕ) : Vals →+ ℕ → Fp where
  toFun x := spread p O a w x.1
  map_zero' := funext fun _ => zero_mul _
  map_add' _ _ := funext fun _ => add_mul ..
section
variable {p : Profile} (h : Row p) {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {O O' : List ℕ} (k : Paired2 layer O O') (me : ∀ a ∈ O, (sh a).me.val = a)
include k me
/-- Rows that are read and weighed, and the shares of all signers. -/
theorem rows_fit {z v l s} {x : ℕ → Vals} {b : ℕ → Bytes} (hb : ∀ a ∈ O, row (sh a) (layer a) O' z v l (x a) = some (b a)) :
    ∃ y, total O (fun a => (readVals l (b a)).map (· * weightAt p O a s)) = some y ∧ ∀ σ : ℕ → Vals,
      (∀ j ∈ O', share p (layer j) j z v O s l.1 = some (σ j)) → upTo l (y + (O'.map σ).sum) = upTo l (O.map fun a => x a * weightAt p O a s).sum := by
  choose! r w hr hw e1 e2 using fun a ha => row_read (hb a ha)
  refine ⟨_, total_of fun a ha => by rw [hw a ha]; rfl, fun σ hσ => ?_⟩
  rw [← rows_shares (x := x) k (fun a ha => by simpa only [me a ha] using hr a ha) hσ]
  refine Prod.ext (funext fun i => if_ctx_congr .rfl (fun hi => ?_) fun _ => rfl) (funext fun i => if_ctx_congr .rfl (fun hi => ?_) fun _ => rfl)
  · simp only [Prod.fst_add, Pi.add_apply, (sum_at ..).1]
    exact congrArg (· + _) (congrArg _ (List.map_congr_left fun a ha => congrArg (· * _) (e1 a ha i hi)))
  · simp only [Prod.snd_add, Pi.add_apply, (sum_at ..).2]
    exact congrArg (· + _) (congrArg _ (List.map_congr_left fun a ha => congrArg (· * _) (e2 a ha i hi)))
include h
/-- The same for rows that go round the slots. -/
theorem round_fit {it : Item} {w u : ℕ} (hw : w = 1 ∨ w = 4) {n} (hn : n = w * rows p) {x : ℕ → Vals} {b : ℕ → Bytes}
    (hb : ∀ a ∈ O, row (sh a) (layer a) O' (.hand it) (if w = 1 then 0 else 2, u) (n, 0) (x a) = some (b a)) :
    ∃ y, total O (fun a => (unpackP n (b a)).map fun l => spread p O a w (cast l)) = some y ∧ ∀ σ : ℕ → ℕ → Fp,
      (∀ j ∈ O', roundShare p (layer j) j it O w = some (σ j)) →
        ∀ i < 256 * w, y i + (O'.map (σ · i)).sum = (O.map fun a => spread p O a w (x a).1 i).sum := by
  have z := sizes h
  choose! r v hr hv e1 e2 using fun a ha => row_read (hb a ha)
  choose! l hl el using fun a ha => read_residues (hv a ha)
  refine ⟨_, total_of fun a ha => by rw [hl a ha]; rfl, fun σ hσ i hi => ?_⟩
  have := masks_cancel (O := O) (O' := O') (f := fun a j => pairOf (layer a)[j]! (.hand it) (if w = 1 then 0 else 2, u) a j n) (spreadHom p O · w)
    (fun a ha => by simpa only [me a ha] using hr a ha) fun j hj => (total_congr fun a ha => by
      rw [k a ha j hj, pairOf, Option.map_map, hn]; rfl).trans (hσ j hj)
  rw [← sum_nat, this, sum_nat, sum_nat, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  have lt : w * (i / w / slots p) + i % w < n := by
    have pos : 0 < w := hw.elim (· ▸ one_pos) (· ▸ four_pos)
    have a : i / w < 256 := (Nat.div_lt_iff_lt_mul pos).2 hi
    have b : i / w / slots p + 1 ≤ rows p := by
      rw [rows, Frazil.ceilDiv, Nat.le_div_iff_mul_le (by omega), Nat.add_mul]
      have := Nat.div_mul_le_self (i / w) (slots p); omega
    have := Nat.mul_le_mul_left w b
    have := Nat.mod_lt i (show 0 < w by omega)
    rw [Nat.mul_succ] at *; omega
  simp only [spreadHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, spread, ← el a ha, e1 a ha _ lt, Prod.fst_sub, Pi.sub_apply]
  ring
end
theorem piece_in (f : ℕ → Bytes) {W n y i k : ℕ} (r : Bytes) (hf : ∀ y < n, (f y).length = W) (hy : y < n) (hk : i + k ≤ W) :
    piece ((List.range n).flatMap f ++ r) (y * W + i) k = piece (f y) i k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = y + 1 + m := ⟨n - (y + 1), by omega⟩
  have l : ((List.range y).flatMap f).length = y * W := by
    rw [List.length_flatMap, List.map_congr_left fun j hj => hf j (by have := List.mem_range.1 hj; omega)]; simp
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, piece, piece, List.append_assoc, List.append_assoc,
    ← List.drop_drop, List.drop_left' l, List.drop_append_of_le_length (by rw [hf y hy]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, hf y hy]; omega)]
theorem piece_skip (l r : Bytes) {n : ℕ} (h : l.length = n) (i k : ℕ) : piece (l ++ r) (n + i) k = piece r i k := by
  rw [piece, piece, ← List.drop_drop, List.drop_left' h]
theorem flat_len (f : ℕ → Bytes) {W n : ℕ} (hf : ∀ y < n, (f y).length = W) : ((List.range n).flatMap f).length = n * W := by
  rw [List.length_flatMap, List.map_congr_left fun j hj => hf j (List.mem_range.1 hj)]; simp
/-- The commitments of helper a in a message to a signer. -/
theorem shownBy_eq {p : Profile} {o : Order} (w : ℕ → Bytes) (s c : ℕ → ℕ → Bytes) (mac : Bytes) (a : ℕ) (hw : ∀ y, (w y).length = 2688)
    (hs : ∀ y < count o 0, ∀ x ∈ keepersOf p o.turn.val y, (s y x).length = 64) (hc : ∀ i < count o 2, ∀ x ∈ keepersOf p o.turn.val i, (c i x).length = 64)
    (zs : ∀ y < count o 0, a ∉ keepersOf p o.turn.val y → s y a = []) (zc : ∀ i < count o 2, a ∉ keepersOf p o.turn.val i → c i a = []) :
    let b := (List.range (count o 0)).flatMap (fun y => w y ++ (keepersOf p o.turn.val y).flatMap (s y)) ++
      (List.range (count o 2)).flatMap fun i => (keepersOf p o.turn.val i).flatMap (c i)
    b.length + 32 = takeLen p o ∧ shownBy p o (b ++ mac) a = (List.range (count o 0)).flatMap (s · a) ++ (List.range (count o 2)).flatMap (c · a) := by
  intro b
  have len {f : ℕ → Bytes} {y} (h : ∀ x ∈ keepersOf p o.turn.val y, (f x).length = 64) : ((keepersOf p o.turn.val y).flatMap f).length = 64 * keepers p := by
    rw [List.length_flatMap, List.map_congr_left h]; simp [keepersOf, mul_comm]
  have lA : ∀ y < count o 0, (w y ++ (keepersOf p o.turn.val y).flatMap (s y)).length = 2688 + 64 * keepers p := fun y hy => by
    rw [List.length_append, hw, len (hs y hy)]
  have lC : ∀ i < count o 2, ((keepersOf p o.turn.val i).flatMap (c i)).length = 64 * keepers p := fun i hi => len (hc i hi)
  refine ⟨by rw [List.length_append, flat_len _ lA, flat_len _ lC, takeLen]; ring, ?_⟩
  rw [shownBy, List.range_add, List.flatMap_append, List.flatMap_map]
  refine congrArg₂ _ (List.flatMap_congr fun y hy => ?_) (List.flatMap_congr fun i hi => ?_)
  · have hy := List.mem_range.1 hy
    simp only [if_pos hy, toldShown, b, List.append_assoc]
    rw [piece_in _ _ lA hy le_rfl, ← Nat.add_zero 2688, piece_skip _ _ (hw y), piece, List.drop_zero, List.take_of_length_le (len (hs y hy)).le]
    split
    exacts [chunk_at (hs y hy) ‹_›, (zs y hy ‹_›).symm]
  · have hi := List.mem_range.1 hi
    simp only [if_neg (show ¬ count o 0 + i < count o 0 by omega), Nat.add_sub_cancel_left, toldShown, b, List.append_assoc]
    rw [show count o 0 * 2688 + (count o 0 + i) * (64 * keepers p) = count o 0 * (2688 + 64 * keepers p) + (i * (64 * keepers p) + 0) by ring,
      piece_skip _ _ (flat_len _ lA), piece_in _ _ lC hi (by omega), piece, List.drop_zero, List.take_of_length_le (lC i hi).le]
    split
    exacts [chunk_at (hc i hi) ‹_›, (zc i hi ‹_›).symm]

theorem handFit_all : HandFit := by
  intro p sh layer o rid made fresh m O' crew hm
  have h := crew.row; have z := sizes h
  have f : Fits p o := by have := (hm 0 (by omega)).1.order; rwa [(hm 0 (by omega)).2.1] at this
  have me : ∀ a < p.m.val, (sh a).me.val = a := fun a ha => (crew.shares a ha).2.2.1
  have at' : ∀ a < p.m.val, ((everyone p).map m)[a]! = m a := fun a ha => by simp [everyone, ha]
  let part (a : ℕ) := partOf (handLens p o a) ((everyone p).map m)[a]!
  have sent : ∀ a < p.m.val, Sent (sh a) (layer a) (made a) (m a) (part a) := fun a ha => by
    obtain ⟨-, e, -⟩ := crew.shares a ha
    obtain ⟨-, eo, -, hb⟩ := hm a ha
    have := hand_parts (e ▸ h) (by rw [e, eo]; exact f) hb
    rw [e, eo, me a ha] at this
    simpa only [part, at' a ha] using this
  have same : ∀ a < p.m.val, pro (sh a) = p ∧ (made a).order = o ∧ ∀ k y, itemOf (made a) k y = ⟨rid, k, y⟩ := fun a ha =>
    ⟨(crew.shares a ha).2.1, (hm a ha).2.1, fun _ _ => by rw [itemOf, (hm a ha).2.2.1]⟩
  have keys {O : List ℕ} (n : Among p O) : Paired2 layer O O' := fun a ha => crew.keys a (List.mem_range.2 (n.2 a ha))
  have kept : ∀ y < count o 0, ∃ k, keptOf p o part y = some k ∧ k.shown = (keepersOf p o.turn.val y).flatMap (part · (shownAt p o + y)) ∧
      (∀ σ : ℕ → ℕ → Fp, (∀ j ∈ O', roundShare p (layer j) j ⟨rid, 0, y⟩ (sendersOf p o.turn.val y) 1 = some (σ j)) → ∀ i < 256 * 1, k.u i + (O'.map (σ · i)).sum =
        ((sendersOf p o.turn.val y).map fun a => spread p (sendersOf p o.turn.val y) a 1 (packedSecond (sh a) (made a) y).1 i).sum) ∧
      ∀ τ : ℕ → ℕ → Fp, (∀ j ∈ O', roundShare p (layer j) j ⟨rid, 0, y⟩ (everyone p) 4 = some (τ j)) → ∀ i < 256 * 4, k.lu i + (O'.map (τ · i)).sum =
        ((everyone p).map fun a => spread p (everyone p) a 4 (packedLocked (sh a) (made a) y).1 i).sum := fun y hy => by
    have one : ∀ a < p.m.val, (a ∈ makersOf p 1 o.turn.val y → (unpack p.digits.val 1536 (part a (5 * y))).isSome) ∧
        (a ∈ makersOf p 0 o.turn.val y → (unpackQ 1280 (part a (5 * y + 1))).isSome) ∧
        (a ∈ sendersOf p o.turn.val y → row (sh a) (layer a) O' (.hand ⟨rid, 0, y⟩) (0, 1) (rows p, 0) (packedSecond (sh a) (made a) y) = some (part a (5 * y + 2))) ∧
        row (sh a) (layer a) O' (.hand ⟨rid, 0, y⟩) (2, 3) (4 * rows p, 0) (packedLocked (sh a) (made a) y) = some (part a (5 * y + 3)) ∧
        (a ∈ keepersOf p o.turn.val y → (readVals (0, 2 * keepers p) (part a (5 * y + 4))).isSome) := fun a ha => by
      obtain ⟨e1, e2, e3⟩ := same a ha
      obtain ⟨l, ⟨-, a0, a1, a2, a3, a4⟩, el⟩ := (sent a ha).attempts y (e2 ▸ hy)
      rw [e1, e2, me a ha] at a0 a1 a2 a4; rw [e1, e2] at a3; rw [e3] at a2 a3
      rw [show part a (5 * y) = l[0]! from el 0 (by omega), el 1 (by omega), el 2 (by omega), el 3 (by omega), el 4 (by omega)]
      exact ⟨a0, a1, a2, a3, a4⟩
    obtain ⟨J, eJ⟩ := total_isSome (f := fun a => (unpack p.digits.val 1536 (part a (5 * y))).map fun l (i : ℕ) => l[i]!) fun a ha => by
      simpa using (one a ((among_makers h _ _).2 a ha)).1 ha
    obtain ⟨Y, eY⟩ := total_isSome (f := fun a => (unpackQ 1280 (part a (5 * y + 1))).map (cast (m := q))) fun a ha => by
      simpa using (one a ((among_wide h _ _).2 a ha)).2.1 ha
    obtain ⟨u, eu, hu⟩ := round_fit h (keys (among_senders h o.turn.val y)) (fun a ha => me a ((among_senders h _ _).2 a ha)) (.inl rfl) (one_mul _).symm
      fun a ha => (one a ((among_senders h _ _).2 a ha)).2.2.1 ha
    obtain ⟨lu, elu, hlu⟩ := round_fit h (keys among_all) (fun a ha => me a (among_all.2 a ha)) (w := 4) (.inr rfl) rfl
      fun a ha => (one a (among_all.2 a ha)).2.2.2.1
    obtain ⟨V, eV⟩ := total_isSome (f := fun a => readVals (0, 2 * keepers p) (part a (5 * y + 4))) fun a ha =>
      (one a ((among_keepers h _ _).2 a ha)).2.2.2.2 ha
    exact ⟨_, by simp only [keptOf, eJ, eY, eu, elu, eV]; rfl, rfl, hu, hlu⟩
  have kits : ∀ y < count o 1, ∃ k, kitOf p o part y = some k ∧ let b := y / slots p; let s := y % slots p; let O := sendersOf p o.turn.val b
      (∀ σ : ℕ → Vals, (∀ j ∈ O', share p (layer j) j (.hand ⟨rid, 1, b⟩) (0, 1) O s (wireLens p).1 = some (σ j)) →
        upTo (wireLens p) (k.1 + (O'.map σ).sum) = upTo (wireLens p) (O.map fun a => packedWires (sh a) (made a) b * weightAt p O a s).sum) ∧
      ∀ τ : ℕ → Vals, (∀ j ∈ O', share p (layer j) j (.hand ⟨rid, 1, b⟩) (2, 3) (everyone p) s (productLens p).1 = some (τ j)) →
        upTo (productLens p) (k.2 + (O'.map τ).sum) =
          upTo (productLens p) ((everyone p).map fun a => packedProducts (sh a) (made a) b * weightAt p (everyone p) a s).sum := fun y hy => by
    have hb : y / slots p < bundles p o := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_mul_cancel f.2.2.2.2.1]; exact hy
    have one : ∀ a < p.m.val, (a ∈ sendersOf p o.turn.val (y / slots p) → row (sh a) (layer a) O' (.hand ⟨rid, 1, y / slots p⟩) (0, 1) (wireLens p)
          (packedWires (sh a) (made a) (y / slots p)) = some (part a (5 * count o 0 + 2 * (y / slots p)))) ∧
        row (sh a) (layer a) O' (.hand ⟨rid, 1, y / slots p⟩) (2, 3) (productLens p) (packedProducts (sh a) (made a) (y / slots p)) =
          some (part a (5 * count o 0 + 2 * (y / slots p) + 1)) := fun a ha => by
      obtain ⟨e1, e2, e3⟩ := same a ha
      obtain ⟨l, ⟨-, a0, a1⟩, el⟩ := (sent a ha).bundles (y / slots p) (by rwa [e1, e2])
      rw [e1, e2, me a ha, e3] at a0; rw [e1, e2, e3] at a1; rw [e2] at el
      rw [show part a (5 * count o 0 + 2 * (y / slots p)) = l[0]! from el 0 (by omega), el 1 (by omega)]
      exact ⟨a0, a1⟩
    obtain ⟨u, eu, hu⟩ := rows_fit (p := p) (s := y % slots p) (keys (among_senders h o.turn.val (y / slots p))) (fun a ha => me a ((among_senders h _ _).2 a ha))
      fun a ha => (one a ((among_senders h _ _).2 a ha)).1 ha
    obtain ⟨v, ev, hv⟩ := rows_fit (p := p) (s := y % slots p) (keys among_all) (fun a ha => me a (among_all.2 a ha)) fun a ha => (one a (among_all.2 a ha)).2
    exact ⟨(u, v), by simp only [kitOf, eu, ev]; rfl, hu, hv⟩
  choose! K eK sK uK luK using kept
  choose! T eT hT using kits
  have len : ∀ a < p.m.val, ((everyone p).map m)[a]!.length = (handLens p o a).sum := fun a ha => by
    have := (sent a ha).length
    rwa [(same a ha).1, (same a ha).2.1, me a ha, ← at' a ha] at this
  have get {α : Type} {g : ℕ → α} {n y k} (e : k ∈ ((List.range n).map g)[y]?) : y < n ∧ k = g y := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨by simpa using lt, by simpa using e.symm⟩
  refine ⟨_, by
    rw [handSums, if_neg (by simp [everyone])]
    simp only [guard, if_pos len, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [mapM_range eK, mapM_range eT]; rfl, fun s mac hp hl mem => ?_, fun y k hk σ τ hσ => ?_, fun y k hk σ τ hσ => ?_⟩
  · have lens {i y} (hi : i < macsAt p o) (e : ∀ a, (handLens p o a)[i]! = ifIn a (keepersOf p o.turn.val y) 64) (a) (ha : a < p.m.val) :
        (part a i).length = ifIn a (keepersOf p o.turn.val y) 64 := by rw [part_length (len a ha) (by rw [lens_length]; omega), e]
    have l1 (y) (hy : y < count o 0) := lens (i := shownAt p o + y) (by unfold macsAt shownAt; omega) fun a => lens_shown p a hy
    have l2 (i) (hi : i < count o 2) := lens (i := 6 * count o 0 + 2 * bundles p o + i) (by unfold macsAt; omega) fun a => lens_coin p a hi
    have key (a) (ha : a < p.m.val) := shownBy_eq (p := p) (o := o) (fun y => shownBytes (K y).w) (fun y a => part a (shownAt p o + y))
      (fun i a => part a (6 * count o 0 + 2 * bundles p o + i)) mac a (fun y => by rw [shownBytes, pack_len, List.length_ofFn])
      (fun y hy x hx => by rw [l1 y hy x ((among_keepers h _ _).2 x hx), ifIn, if_pos hx])
      (fun y hy x hx => by rw [l2 y hy x ((among_keepers h _ _).2 x hx), ifIn, if_pos hx])
      (fun y hy c => List.length_eq_zero_iff.1 (by rw [l1 y hy a ha, ifIn, if_neg c])) fun y hy c => List.length_eq_zero_iff.1 (by rw [l2 y hy a ha, ifIn, if_neg c])
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem mem
    simp only [List.length_zip, List.length_map, List.length_range, lt_min_iff] at hi
    rw [List.getElem_zip, Prod.mk.injEq, List.getElem_map, List.getElem_range] at e
    have mine : s.me.val ∈ O' := e.1 ▸ List.getElem_mem _
    have macs : ∀ a ∈ everyone p, piece (part a (macsAt p o)) (32 * i) 32 = verdictMac (layer s.me.val)[a]! rid
        ((List.range (count o 0)).flatMap (fun y => part a (shownAt p o + y)) ++
          (List.range (count o 2)).flatMap fun i => part a (6 * count o 0 + 2 * bundles p o + i)) a s.me.val := fun a ha => by
      have lt := among_all.2 a ha
      have := (sent a lt).macs
      rw [(same a lt).1, (same a lt).2.1, me a lt, (hm a lt).2.2.1] at this
      have idx : O'.idxOf s.me.val = i := by rw [← e.1]; exact (numbers_nodup p _).idxOf_getElem i _
      rw [this, ← crew.keys a ha _ mine, ← idx]
      exact chunk_at (w := 32) (fun _ _ => mac_length ..) mine
    have em : mac = xorAll ((everyone p).map fun a => piece (part a (macsAt p o)) (32 * i) 32) := e.2.symm
    have lm : mac.length = 32 := by
      rw [em, List.map_congr_left macs]
      exact xorAll_length fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact mac_length ..
    simp only [List.flatMap_map, List.flatMap_congr fun y hy => congrArg (shownBytes (K y).w ++ ·) (sK y (List.mem_range.1 hy)), ← List.flatMap_def]
    rw [takes, hp, hl, if_neg (by rw [List.length_append, lm, (key 0 (by omega)).1]; simp), List.length_append, lm, Nat.add_sub_cancel, List.drop_left,
      if_pos (em.trans (congrArg _ (List.map_congr_left fun a ha => by rw [macs a ha, (key a (among_all.2 a ha)).2])))]
  · obtain ⟨hy, rfl⟩ := get hk
    exact ⟨uK y hy σ fun j hj => (hσ j hj).1, luK y hy τ fun j hj => (hσ j hj).2⟩
  · obtain ⟨hy, rfl⟩ := get hk
    exact ⟨(hT y hy).1 σ fun j hj => (hσ j hj).1, (hT y hy).2 τ fun j hj => (hσ j hj).2⟩

end Refine.OutsideTables.Proof
