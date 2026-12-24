import Refine.MoulinHelped.Core.Proof.Encode.Decode
import Refine.MoulinHelped.Core.Proof.Field.RootsCode
import Refine.MoulinHelped.Proof.Coordinator.Chron
import Refine.MoulinHelped.Proof.Coordinator.ReplayForm
import Refine.MoulinHelped.Proof.Coordinator.Take
import Refine.MoulinHelped.Proof.Packed.Field
import Refine.MoulinHelped.Proof.Sign.Round2
open MoulinHelped MoulinHelped.ByteBlame
/-! # What an early round reads and keeps of the messages -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G} {l : Link G} {m : Party G → ByteBlame.Parts G} {n : ℕ} {j : Party G} {p : ByteBlame.Parts G} {h : ByteBlame.RoundLog G}

/-- The fields that the coordinator reads by their places. -/
theorem places (hb : Road.Batch t) : let R := t.rounders.sort (· ≤ ·)
    t.rounds.getD 0 [] = [.nonces, .octets R] ∧ (2 ≤ (t.rounds.getD 1 []).length ∧ (t.rounds.getD 1 [])[(t.rounds.getD 1 []).length - 2]? = some (.octets t.partyList)) ∧
    ((t.rounds.getD 2 [])[2]? = some (.toCoordinator R [(true, 2816 * t.candidates)]) ∧ .packed 2 ∉ t.rounds.getD 2 []) ∧
    ((t.rounds.getD 3 [])[1]? = some (.octets R) ∧ (t.rounds.getD 3 [])[2]? = some (.toCoordinator (t.holders.sort (· ≤ ·)) [(false, 40), (true, 40)]) ∧ ∀ f ∈ (t.rounds.getD 3 [])[0]?, ∀ s, f ≠ .octets s) ∧
    ∀ n ≤ Road.lockAt t, ∀ e, .packed e ∈ t.rounds.getD n [] ↔ t.slots ≠ 0 ∧ e = n + 1 ∧ 1 ≤ n ∧ n ≤ 10 := by
  obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds hb
  · refine ⟨rfl, ⟨by simp [Task.rounds], rfl⟩, ⟨?_, by simp [Task.rounds]⟩, ⟨rfl, rfl, by simp [Task.rounds]⟩, fun n hn e => ?_⟩
    · simp only [Task.rounds, Task.candidates, Task.audits, Task.attempts, Task.slots, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
      simp; omega
    · change n ≤ 16 at hn
      interval_cases n <;> simp [Task.rounds, checkRounds, Task.slots]
  · refine ⟨rfl, ⟨by simp [Task.rounds], rfl⟩, ⟨rfl, by simp [Task.rounds]⟩, ⟨rfl, rfl, by simp [Task.rounds]⟩, fun n hn e => ?_⟩
    change n ≤ 17 at hn
    interval_cases n <;> simp [Task.rounds, Task.slots]
theorem Parted.octets (h : Parted l j p) {s} (hf : l.fields[n]? = some (.octets s)) (first : ∀ k < n, ∀ f ∈ l.fields[k]?, ∀ s, f ≠ .octets s) :
    p[n]? = some (.octets s, p.octets) ∧ entryOf p n = p.octets.flatten := by
  obtain ⟨y, e, -⟩ := h.at hf
  obtain ⟨hn, e'⟩ := List.getElem?_eq_some_iff.1 e
  have : p.octets = y := by
    unfold Parts.octets
    rw [(List.find?_eq_some_iff_append (b := (.octets s, y))).2 ⟨rfl, p.take n, p.drop (n + 1),
      by rw [← e', ← List.drop_eq_getElem_cons hn, List.take_append_drop], fun x hx => ?_⟩]
    · rfl
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk' : k < n ∧ k < p.length := by simp at hk; omega
      obtain ⟨z, ez, -⟩ := h.at (List.getElem?_eq_getElem (h.length ▸ hk'.2))
      have := first k hk'.1 _ (List.getElem?_eq_getElem (h.length ▸ hk'.2))
      rw [List.getElem_take, (List.getElem?_eq_some_iff.1 ez).2]
      generalize l.fields[k]'(h.length ▸ hk'.2) = f at this
      cases f <;> first | rfl | exact absurd rfl (this _)
  rw [this]; exact ⟨e, by simp [entryOf, e, entryPart, isTagged]⟩
/-- The pieces of a field of bytes have one length. -/
theorem Parted.blocks (h : Parted l j p) {s y} (hf : l.fields[n]? = some (.octets s)) (e : p[n]? = some (.octets s, y)) (hj : j ∈ s) :
    y.length = (if l.n = 0 then l.task.candidates else if l.n = 1 then (l.task.partners j).length else l.task.audits) ∧
      ∀ x ∈ y, x.length = if l.n = 0 ∨ l.n = 1 then 192 else 64 := by
  obtain ⟨y', e', a⟩ := h.at hf
  obtain rfl : y' = y := by simpa [e] using e'.symm
  simp only [formH, sentForm, Field.senders, hj, not_true, if_false, List.map_const'] at a
  split_ifs at a ⊢ <;> first | omega | exact ⟨(fits_replicate a).1, fun x hx => ((fits_replicate a).2 x hx).length⟩
theorem body_told (h : Parted l j p) (hp : .packed 2 ∉ l.fields) (t : MoulinHelped.Task G) : (p.body t j).toCoordinator = p.toCoordinator := by
  unfold Parts.body
  split
  · rename_i y e
    have := List.mem_of_find?_eq_some e
    exact absurd (h.fields.1 ▸ List.mem_map_of_mem (f := (·.1)) this) hp
  all_goals rfl
theorem typed_snoc (y : Staged G) : (typed t (h ++ [y])).rounds = (typed t h).rounds ++ [(fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 })] := by
  simp [typed]
theorem dy_snoc (h3 : 3 ≤ h.length) (y : Staged G) : (typed t (h ++ [y])).roundingSum t = (typed t h).roundingSum t := by
  funext k; simp only [RoundLog.roundingSum, typed_snoc]; rw [List.getElem?_append_left (by simp only [typed, List.length_map]; omega)]
theorem column_snoc (y : Staged G) (e : ℕ) (φ) : column t (h ++ [y]) e φ =
    column t h e φ ++ if h.length = e then t.partyList.map fun j => entryOf (y.2.1 j) (φ y.1) else [] := by
  unfold column
  rcases lt_trichotomy e h.length with c | rfl | c
  · rw [List.getElem?_append_left c, if_neg (by omega), List.append_nil]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega), if_neg (by omega)]; rfl
theorem owned_push {v : List (alloc.vec.Vec U8)} {a : alloc.vec.Vec U8} : owned (v ++ [a]) = owned v ++ [bytes a.val] := by simp [owned]
/-- The loop that keeps digests, nonces and commitments. -/
theorem keep_spec (ok : RoundOk l) (hn : l.task.receivers = ∅) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) {cuts : alloc.vec.Vec wire.Cut}
    (hc : CutsAre l cuts.val m) {round : Usize} (h1 : round.val = 1 ∨ round.val = 2 → 2 ≤ l.fields.length)
    (a b c : alloc.vec.Vec (alloc.vec.Vec U8)) (hl : a.val.length ≤ 128 ∧ b.val.length ≤ 128 ∧ c.val.length ≤ 128) :
    coordinator.Preparing.early_loop (X := X.ext) ⟨0#usize, cuts.len⟩ false a b c fields cuts round (alloc.vec.Vec.new _) ⦃ r =>
      let col (q : Prop) [Decidable q] (n : ℕ) := if q then l.task.partyList.map fun j => entryOf (m j) n else []
      r.1 = false ∧ owned r.2.1.val = owned a.val ++ col (round.val = 1) 0 ∧ owned r.2.2.1.val = owned b.val ++ col (round.val = 1) 1 ∧
      owned r.2.2.2.1.val = owned c.val ++ col (round.val = 2) (l.fields.length - 2) ∧
      r.2.2.2.2.val.map (bytes ·.val) = l.task.partyList.map fun j => List.ofFn (digestOf X (untagged (m j))) ⦄ := by
  have hw := ok.sound.max
  have few := ok.few
  have so := parties_olds hn
  have sz := ok.sound.olds_le
  have len := hf.length_eq
  unfold coordinator.Preparing.early_loop
  refine index_loop _ (fun k (s : Bool × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8) ×
      alloc.vec.Vec (Std.Array U8 64#usize)) =>
      let col (q : Prop) [Decidable q] (n : ℕ) := if q then (l.task.partyList.take k).map fun j => entryOf (m j) n else []
      s.1 = false ∧ owned s.2.1.val = owned a.val ++ col (round.val = 1) 0 ∧ owned s.2.2.1.val = owned b.val ++ col (round.val = 1) 1 ∧
      owned s.2.2.2.1.val = owned c.val ++ col (round.val = 2) (l.fields.length - 2) ∧
      s.2.2.2.2.val.map (bytes ·.val) = (l.task.partyList.take k).map fun j => List.ofFn (digestOf X (untagged (m j))))
    _ 0#usize cuts.len _ (by simp) ⟨rfl, by simp, by simp, by simp, rfl⟩ ?_ ?_
  · rintro k it it' ⟨_, a', b', c', d⟩ hk ek ⟨rfl, e1, e2, e3, e4⟩
    dsimp only at e1 e2 e3 e4
    have hk' : k.val < l.task.partyList.length := by rw [← so, ← hc.length]; simpa using hk
    obtain ⟨q, hm⟩ := forall₂_at hc (show (partyList l.task)[k.val]? = some l.task.partyList[k.val] by rw [so]; exact List.getElem?_eq_getElem hk')
    have tk : (l.task.partyList.take k.val).length ≤ 128 := by simp; omega
    have la : ∀ {v v₀ : List (alloc.vec.Vec U8)} {q : Prop} [Decidable q] {n}, v₀.length ≤ 128 →
        owned v = owned v₀ ++ (if q then (l.task.partyList.take k.val).map fun j => entryOf (m j) n else []) → v.length ≤ 256 := by
      intro v v₀ q _ n h0 e
      have := congrArg List.length e
      simp only [owned, List.length_map, List.length_append] at this
      split at this <;> simp only [List.length_map, List.length_nil] at this <;> omega
    have l1 := la hl.1 e1; have l2 := la hl.2.1 e2; have l3 := la hl.2.2 e3
    have l4 : d.val.length ≤ 128 := by have := congrArg List.length e4; simp only [List.length_map] at this; omega
    have keep (v : alloc.vec.Vec (alloc.vec.Vec U8)) (lv : v.val.length ≤ 256) (i : Usize) (n : ℕ) (hn : n < l.fields.length) (ei : i.val = 2 * n)
        {β : Type} {go : alloc.vec.Vec (alloc.vec.Vec U8) → Result β} {Q} (next : ∀ v', owned v'.val = owned v.val ++ [entryOf (m l.task.partyList[k.val]) n] → go v' ⦃ Q ⦄) :
        (do let s ← wire.Cut.at cuts.val[k.val] i
            let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let v4 ← alloc.vec.Vec.push v v3
            go v4) ⦃ Q ⦄ :=
      spec_bind (hm.entry_spec hn ei) fun s es => spec_bind (to_vec_spec s) fun v3 e3 =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v4 e4 => next v4 (by rw [e4, owned_push, e3, es])
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Cut) cuts k = .ok cuts.val[k.val] := by
      obtain ⟨r, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec cuts k q); simpa using e
    simp only [coordinator.Preparing.early_loop.body, ek, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair, idx]
    refine spec_bind (digest_spec X ok hm (by simpa using len)) fun dg edg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun d1 ed1 => ?_
    have e4' : d1.val.map (bytes ·.val) = (l.task.partyList.take (k.val + 1)).map fun j => List.ofFn (digestOf X (untagged (m j))) := by
      rw [ed1, List.take_succ_eq_append_getElem hk', List.map_append, List.map_append, e4]; simp [edg]
    simp only [List.take_succ_eq_append_getElem hk', List.map_append, List.map_singleton] at e4' ⊢
    by_cases r1 : round.val = 1
    · rw [if_pos (UScalar.eq_of_val_eq r1)]
      have := h1 (.inl r1)
      refine keep a' l1 _ 0 (by omega) rfl fun a1 f1 => keep b' l2 _ 1 (by omega) rfl fun b1 f2 => (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_, ?_, e4'⟩
      · simp only [f1, e1, r1, if_true, List.append_assoc]
      · simp only [f2, e2, r1, if_true, List.append_assoc]
      · simpa [r1] using e3
    rw [if_neg fun x => r1 (congrArg UScalar.val x)]
    by_cases r2 : round.val = 2
    · have := h1 (.inr r2)
      simp only [show round = 2#usize from UScalar.eq_of_val_eq r2, if_true]
      step as ⟨i2, ei2⟩
      step as ⟨i3, ei3⟩
      refine keep c' l3 _ (l.fields.length - 2) (by omega) (by rw [ei3, ei2]; simp [len]) fun c1 f3 => (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_, ?_, e4'⟩
      · simpa [r1] using e1
      · simpa [r1] using e2
      · simp only [f3, e3, r2, if_true, List.append_assoc]; simp
    · simp only [show ¬ round = 2#usize from fun x => r2 (congrArg UScalar.val x), if_false]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [r1] using e1, by simpa [r1] using e2, by simpa [r2] using e3, e4'⟩
  · rintro it it' ⟨_, a', b', c', d⟩ ek ⟨rfl, e⟩
    simp only [coordinator.Preparing.early_loop.body, ek, bind_tc_ok]
    rw [show cuts.len.val = l.task.partyList.length by rw [← so, ← hc.length]; simp, List.take_length] at e
    exact (spec_ok _).2 ⟨_, rfl, rfl, e⟩
end Refine.Helped.Coordinator
