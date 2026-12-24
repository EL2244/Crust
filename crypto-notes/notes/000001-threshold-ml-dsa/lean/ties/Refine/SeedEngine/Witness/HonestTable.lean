import Refine.SeedEngine.Witness.Run
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Honest.Forms
import Refine.SeedEngine.Proof.Honest.Keeps
import Refine.SeedEngine.Proof.Honest.Replies
/-! # Keys that agree, and a sound table for the plan flat -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)

/-- Keys of zeros agree, on all valid terms. -/
theorem agree (t : keys.Terms) (h : Valid t) : ∃ (k : ℕ → keys.Keys) (id : Array U8 64#usize), Agree t (bytes id.val) (fun _ => List.replicate 32 0) k ∧
    (∀ j < t.n.val, (k j).«name» = id) ∧ ∀ j, (k j).«seal» = none := by
  have big := @usize_big
  have hn := h.2.2.1
  have each : ∀ j, ∃ k : keys.Keys, k.«seal» = none ∧ (j < t.n.val → Fit k ∧ k.terms = t ∧ k.me.val = j ∧ k.«name» = Array.repeat 64#usize 0#u8 ∧
      keyList k.pairs = List.replicate t.n.val (List.replicate 32 0) ∧ keyList k.seeds = List.replicate k.sets.val.length (List.replicate 32 0) ∧
      keyList k.covers = List.replicate k.crews.val.length (List.replicate 32 0)) := fun j => by
    by_cases hj : j < t.n.val
    swap
    · obtain ⟨k, F, -⟩ := Refine.SeedEngine.Witness.fits t h 0#usize (by have := h.2.1; simp; omega)
      exact ⟨k, F.plain, fun c => absurd c hj⟩
    obtain ⟨k, F, e1, e2⟩ := Refine.SeedEngine.Witness.fits t h (u ⟨j, by omega⟩) hj
    have z : ∀ n hn, keyList (Refine.SeedEngine.Witness.zeroKeys n hn) = List.replicate n (List.replicate 32 0) := fun n hn => by
      simp [keyList, Refine.SeedEngine.Witness.zeroKeys, bytes]
      exact .inr rfl
    refine ⟨{ k with
        terms := t, «name» := Array.repeat 64#usize 0#u8, origin := .Run, salt := Array.repeat 64#usize 0#u8, pairs := Refine.SeedEngine.Witness.zeroKeys t.n.val (by omega)
        seeds := Refine.SeedEngine.Witness.zeroKeys _ k.sets.property, covers := Refine.SeedEngine.Witness.zeroKeys _ k.crews.property }, F.plain, fun _ =>
      ⟨⟨h, e1 ▸ F.me, by simp [Refine.SeedEngine.Witness.zeroKeys], ?_, e1 ▸ F.sets, by simp [Refine.SeedEngine.Witness.zeroKeys], e1 ▸ F.crews,
        by simp [Refine.SeedEngine.Witness.zeroKeys], e1 ▸ F.tag, by simp [NameFits, bytes]; rfl, F.plain⟩, rfl, by rw [e2]; rfl, rfl, z _ (by omega), z _ k.sets.property, z _ k.crews.property⟩⟩
    have : k.me.val < t.n.val := e1 ▸ F.me
    simp [z, this]
  choose k hp hk using each
  refine ⟨k, Array.repeat 64#usize 0#u8, ⟨fun j hj => ⟨(hk j hj).1, (hk j hj).2.1, (hk j hj).2.2.1, by rw [(hk j hj).2.2.2.1]⟩,
    fun j hj l hl _ => by simp [(hk j hj).2.2.2.2.1, (hk l hl).2.2.2.2.1, hj, hl], fun j hj => by rw [(hk j hj).2.2.2.2.2.1, List.map_const', nats_length],
    fun _ => List.replicate 32 0, fun j hj => by rw [(hk j hj).2.2.2.2.2.2, List.map_const', nats_length]⟩, fun j hj => (hk j hj).2.2.2.1, hp⟩

variable (aes : Cipher) (setup : Bytes) (seed : ℕ → Bytes) (k : ℕ → keys.Keys) (id : Bytes)
def empty : Mem := ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
/-- The points and values of drawn wires. -/
def pointAt (j w : ℕ) : Vec := match (node flat w).op with
  | .Drawn r _ => (drawn aes flat (k j) (region flat r.val).stream id empty).points w
  | _ => .none
def valueAt (w : ℕ) : Vec := match (node flat w).op with
  | .Drawn r a => pieceSum aes flat.terms setup seed id (region flat r.val) (node flat w) a.val
  | _ => .none
/-- The products a b and a b c, and their differences from the masks. -/
def table : Table :=
  let v := valueAt aes setup seed id
  let values (w : ℕ) := if w = 4 then (v 0).mul (v 1) else if w = 6 then ((v 0).mul (v 1)).mul (v 2) else v w
  ⟨fun j w => if w = 4 ∨ w = 6 then (pointAt aes k id j (w - 1)).add ((values w).sub (v (w - 1))) else pointAt aes k id j w, values,
    fun p => (values (4 + 2 * p)).sub (v (3 + 2 * p)), fun _ => .none⟩

theorem flat_ok : RunOk flat := (rules_met flat (by simp [plans])).1
theorem flat_fields : OnFields flat := fields_met flat (by simp [plans])
theorem flat_bits : ∀ w < 7, (node flat w).ring = .Bit ∧ (node flat w).count.val = 70000 := by decide +kernel
theorem flat_slot : ∀ w < 8, (node flat w).slot.val = 0 := by decide +kernel
theorem flat_deg : Degree (deg flat) := flat_ok.plain.degree
theorem row_kept (T : Table) (L : Line) (a b o : Wire) (h : L.ring = .Bit ∧ L.form.products.val = [(a, b)] ∧ L.form.linear = none ∧
    L.wire = some o ∧ L.public = none ∧ L.form.star = none) (r : ℕ) : Check.row Check.checkK T.mem L r =
      (T.values a.val).ks.getD r 0 * (T.values b.val).ks.getD r 0 - (T.values o.val).ks.getD r 0 := by
  simp [Check.row, Check.plain, Check.entry, Check.checkK, Table.mem, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, sub_eq_add_neg]
variable {setup seed k} (A : Agree flat.terms setup seed k)
include A
theorem drawn_shares {w : ℕ} (hw : w < 8) (h : w ≠ 4 ∧ w ≠ 6) :
    Shares flat (node flat w).ring (node flat w).count.val 0 31 1 (pointAt aes k id · w) (valueAt aes setup seed id w) := by
  have : ∃ r a, (node flat w).op = .Drawn r a := by revert w; decide +kernel
  obtain ⟨r, a, e⟩ := this
  have s : (node flat w).slot.val = 0 := by clear e; revert w; decide +kernel
  have := (drawShares_holds aes flat setup seed k _ id (fun _ => empty) flat_fields A w (by exact hw) r a e rfl).1 31 (by decide +kernel)
  simp only [pointAt, valueAt, e]
  rw [s] at this
  exact this
theorem table_shares {w : ℕ} (hw : w < 8) : Shares flat (node flat w).ring (node flat w).count.val 0 31 1
    ((table aes setup seed k id).points · w) ((table aes setup seed k id).values w) := by
  have d (w : ℕ) (hw : w < 7) (h : w ≠ 4 ∧ w ≠ 6) : Shares flat .Bit 70000 0 31 1 (pointAt aes k id · w) (valueAt aes setup seed id w) := by
    have := drawn_shares aes id A (w := w) (by omega) h
    rwa [(flat_bits w hw).1, (flat_bits w hw).2] at this
  have m1 := (d 0 (by omega) (by omega)).1.mul flat_deg (.inl rfl) (d 1 (by omega) (by omega)).1
  have m2 := m1.mul flat_deg (.inl rfl) (d 2 (by omega) (by omega)).1
  by_cases h4 : w = 4
  · subst h4
    exact ((d 3 (by omega) (by omega)).add flat_deg (.const flat_deg (m1.sub flat_deg (.inl rfl) (d 3 (by omega) (by omega)).1) ..)).congr
      (fun _ _ => rfl) (add_sub_self flat_deg (d 3 (by omega) (by omega)).1 m1)
  by_cases h6 : w = 6
  · subst h6
    exact ((d 5 (by omega) (by omega)).add flat_deg (.const flat_deg (m2.sub flat_deg (.inl rfl) (d 5 (by omega) (by omega)).1) ..)).congr
      (fun _ _ => rfl) (add_sub_self flat_deg (d 5 (by omega) (by omega)).1 m2)
  simpa only [table, h4, h6, or_self, if_false] using drawn_shares aes id A hw ⟨h4, h6⟩
theorem table_bits {w : ℕ} (hw : w < 7) : Shares flat .Bit 70000 0 31 1
    ((table aes setup seed k id).points · w) ((table aes setup seed k id).values w) := by
  have := table_shares aes id A (w := w) (by omega)
  rwa [(flat_bits w hw).1, (flat_bits w hw).2] at this

theorem table_sound : (table aes setup seed k id).Sound flat := by
  have ns : ∀ w, ¬ Spread flat w := fun w ⟨L, hL, e, _⟩ => by
    have : ∀ L ∈ flat.lines.val, L.slot ≠ none := by decide +kernel
    exact this L hL e
  refine ⟨fun w hw _ => ?_, fun w h => absurd h (ns w), fun f hf w hw => ?_, fun f hf => ?_⟩
  · have := (table_shares aes id A (w := w) hw).subset (S' := preparers flat) (by decide +kernel)
    rwa [Table.Shares, flat_slot w hw]
  · have : ∀ f ∈ flat.folds.val, f.further.val = [] := by decide +kernel
    simp [this f hf] at hw
  · obtain rfl : f = flat.folds.val[0]! := by revert f; exact fun f hf => List.mem_singleton.1 hf
    rw [if_pos (by decide +kernel)]
    have b (w) (hw : w < 7) := (table_bits aes id A hw).1
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide +kernel
    · intro r _
      rw [row_kept _ _ (u 0) (u 1) (u 4) (by decide +kernel)]
      exact sub_eq_zero.2 ((b 0 (by omega)).mul_at (b 1 (by omega)) r).1.symm
    · intro r _
      rw [row_kept _ _ (u 4) (u 2) (u 6) (by decide +kernel)]
      exact sub_eq_zero.2 ((b 4 (by omega)).mul_at (b 2 (by omega)) r).1.symm
omit A
theorem table_draws {j : ℕ} (me : (k j).me.val = j) (s : Use) : (table aes setup seed k id).Draws aes flat (k j) s id := fun x w => by
  have fam : ∀ r, (region flat r).family = .All := fun r => by
    by_cases c : r < 3
    · revert r; decide +kernel
    · rw [region, getElem!_neg flat.regions.val r (by exact c)]; rfl
  have o4 : (node flat 4).op = .Shown := by decide +kernel
  have o6 : (node flat 6).op = .Shown := by decide +kernel
  constructor
  · simp only [drawn, drawnOn, me]
    split
    · rename_i r a e
      split
      · rename_i d
        have : ¬ (w = 4 ∨ w = 6) := by rintro (rfl | rfl) <;> simp [o4, o6] at e
        right
        simp only [table, this, if_false, pointAt, e, drawn, drawnOn, me, if_true]
      · exact .inl rfl
    · rename_i r a e
      have : ∀ w < flat.nodes.val.length, ∀ G a, (node flat w).op = .Drawn G a ∨ (node flat w).op = .Second G a →
          ∃ r i, (node flat w).op = .Drawn r i := by decide +kernel
      by_cases c : w < flat.nodes.val.length
      · obtain ⟨_, _, q⟩ := this w c r a (.inr e); cases e.symm.trans q
      · rw [node, getElem!_neg flat.nodes.val w c] at e; cases e
    · exact .inl rfl
  · left
    simp only [drawn, drawnOn]
    split
    · simp [fam, Owns]
    · rfl

end Refine.SeedEngine.Batch.Witness
