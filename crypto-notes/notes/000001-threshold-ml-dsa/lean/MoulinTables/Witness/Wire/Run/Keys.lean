import MoulinTables.Witness.Wire.Run.Hosts
import MoulinTables.Proof.Wire.Locks.Views

/-! # What the sums of a view show, and how a position opens -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open Honest (Guide)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (G : Guide p) (V : Vault p) (C C' : Finset p.Party)

def pickOf (l : Listing p) (toss : Toss) (i : ℕ) : Option Chal := l.positions[i]?.bind fun x => firstAdmitted (chalAt H key l x (G (toss, l, i)))
def chalOf (v : View p) (i : ℕ) : Chal := (pickOf H key G v.list v.toss i).getD 0
def chalsOf (v : View p) : List Chal := (List.range v.total).map (chalOf H key G v)
variable (R) in
def jobOf (v : View p) : Job R := ⟨⟨key.1.2, {}, fun _ => {}, chalsOf H key G v⟩, values key V, V.coins v.list.coin, 0⟩
def numberOf (v : View p) (i : ℕ) : Fp := statistic key.2 (V.nonces (position v i).attempt) (chalOf H key G v i) + (V.kits (position v i).kit).mask
/-- The reported coin and numbers are true. -/
def TrueView (v : View p) : Prop := (v.steps ≠ [] → v.toss = V.coins v.list.coin) ∧ ∀ i < done v, reported v i = numberOf H key G V v i
def kitKeys (l : Listing p) (i : ℕ) : KitKeys R := g (.kitKeys (l.positions.getD i ⟨0, 0, 0⟩).kit)
/-- The summed keys up to a view are the keys of its chains. -/
def Keyed (T : Tally R) (v : View p) : Prop := (0 < done v → ∀ j ∈ v.list.signers, T.gate v j = Named.gateKey C' {} (g (.coinKeys v.list.coin)) j) ∧
  ∀ j ∈ keepers v.list.signers, (T.guards v).map (· j) =
    (starts 0 (v.steps.dropLast.map (·.2))).map fun n => Named.guardKey C' {} (kitKeys g v.list (Fin.ofNat 16 n)) j
/-- All honest signers have sent their messages on a view of a valid list. -/
structure Heard (T : Tally R) (v : View p) : Prop where
  valid : v.list.Valid
  total : v.total ≤ v.list.positions.length
  msg : ∀ j ∈ v.list.signers \ C, T.msg (labelOf v) j = sentAt g C C' (jobOf R H key G V v) j (labelOf v)

variable {H g key G V C C'} {ε : ℝ} {T : Tally R} {v : View p}
theorem chals_get {i : ℕ} (hi : i < v.total) : (chalsOf H key G v).getD i 0 = chalOf H key G v i := by simp [chalsOf, List.getD, hi]
theorem number_eq {i : ℕ} (hi : i < v.total) : (jobOf R H key G V v).number v i = numberOf H key G V v i := by
  have e (a : Fp) (x y : Fin 256 → ℤ) : ∑ l, (x l : Fp) * (a * y l) = a * (∑ l, x l * y l : ℤ) := by
    rw [Int.cast_sum, mul_sum]; exact sum_congr rfl fun _ _ => by rw [Int.cast_mul]; ring
  simp only [Job.number, jobOf, chals_get hi, values, numberOf, statistic, e]
theorem passes_iff {i : ℕ} : (jobOf R H key G V v).Passes v i ↔ (V.kits (position v i).kit).Passes .three (index p.seeds (reported v i)) := by
  have e (κ : Kit p.seeds) (D) : κ.Passes .three (cellOf p D).val ↔ κ.Passes .three (index p.seeds D) := by
    simp only [Kit.Passes, cellOf, Fin.val_ofNat, Row.cells, Row.k₀]
    omega
  simp only [Job.Passes, jobOf, values, e]
  split_ifs with h <;> simp [h]
theorem fine (l : Listing p) (h : l = v.list) : (jobOf R H key G V v).Fine l :=
  ⟨h ▸ rfl, fun κ b => by simp only [jobOf, values]; split_ifs <;> simp⟩
theorem zero_job : Zero (jobOf R H key G V v).setting := ⟨rfl, fun _ => rfl⟩

section
variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (h : Heard H g key G V C C' T v)
include hp hR hC hf h
theorem sum_list (e : v.steps = []) : invFun R.enc (T.sum C (.list v.list) v.list.signers) = V.coins v.list.coin := by
  have m := h.msg
  rw [show labelOf v = .list v.list from if_pos e] at m
  have := sum_plain hp hR hC hf (J := jobOf R H key G V v) zero_job 0 (l := .list v.list) ⟨h.valid.2.1, fine _ rfl⟩ (g (.pads _))
    (P := v.list.signers \ C) (O := v.list.signers) (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1⟩) subset_rfl
  simp only [Sums.entry, if_true, AddMonoidHom.id_apply] at this
  rw [Tally.sum, sum_congr rfl fun j hj => show (T.msg (.list v.list) j).1 =
    Pads.plain C C' (jobOf R H key G V v) 0 j (.list v.list) (g (.pads _)) by rw [m j hj]; exact add_zero _, this]
  simp only [Job.total, Notes.total, Job.notes, update_self]
  exact leftInverse_invFun hR.enc _
/-- The terms before the streams sum to the totals. -/
theorem sum_inner : Sums.keep v (∑ j ∈ v.list.signers \ C, Pads.plain C C' (jobOf R H key G V v) (secretsAt g (.step v)) j (.step v) (g (.pads _))) =
    Sums.keep v ((jobOf R H key G V v).total C C' (secretsAt g (.step v)) (.step v)) := by
  have := sum_plain hp hR hC hf (J := jobOf R H key G V v) zero_job (secretsAt g (.step v)) (l := .step v)
    ⟨h.valid.2.1, fine _ rfl, h.valid.2.2.2.2, h.total⟩ (g (.pads _))
    (P := v.list.signers \ C) (O := v.list.signers) (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1⟩) subset_rfl
  simpa only [Sums.entry, if_true] using this
variable (e : v.steps ≠ [])
include e
omit hp hR hC hf in
theorem msg_step {j} (hj : j ∈ v.list.signers \ C) : T.msg (.step v) j = sentAt g C C' (jobOf R H key G V v) j (.step v) := by
  have m := h.msg
  rw [show labelOf v = .step v from if_neg e] at m
  exact m j hj
/-- The entries in the clear. -/
theorem sum_clear : let m : Terms R := T.sum C (.step v) v.list.signers
    let t : Terms R := Sums.keep v ((jobOf R H key G V v).total C C' (secretsAt g (.step v)) (.step v))
    (Sums.keep v m).1 = t.1 ∧ (Sums.keep v m).2.1 = t.2.1 ∧ (Sums.keep v m).2.2.1 = t.2.2.1 := by
  intro m t
  have : m = ∑ j ∈ v.list.signers \ C, Pads.plain C C' (jobOf R H key G V v) (secretsAt g (.step v)) j (.step v) (g (.pads _)) +
      ∑ j ∈ v.list.signers \ C, (streamsAt g C' (jobOf R H key G V v) j (.step v)).1 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j hj => by rw [msg_step h e hj]; rfl
  rw [this, map_add, sum_inner hp hR hC hf h]
  refine ⟨?_, ?_, ?_⟩ <;> simp [t, streamsAt, Label.gather, Sums.keep, Prod.fst_sum, Prod.snd_sum] <;> ext <;> simp
theorem sum_mask {i : Fin 16} (hi : Masked v i) : (T.sum C (.step v) v.list.signers : Terms R).2.1 i = numberOf H key G V v i := by
  have := congrFun (sum_clear hp hR hC hf h e).2.1 i
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hi, Job.total, Notes.total] at this
  rw [this, Sums.notes_mask _ _ h.valid.2.2.2.2 (hi.2.trans_le h.total), number_eq hi.2]
theorem sum_gate (tr : TrueView H key G V v) (first : sent v = 0 ∧ 0 < done v) {j} (hj : j ∈ v.list.signers) :
    (T.sum C (.step v) v.list.signers : Terms R).1 j = Named.gateKey C' {} (g (.coinKeys v.list.coin)) j := by
  have := congrFun (sum_clear hp hR hC hf h e).1 j
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos (show _ ∧ _ ∧ _ from ⟨first.1, first.2, hj⟩), Job.total, Notes.total] at this
  rw [this]
  simp [Job.notes, jobOf, tr.1 e, secretsAt, Setting.coin]
theorem sum_guard (tr : TrueView H key G V v) (lt : sent v < done v) {j} (hj : j ∈ keepers v.list.signers) :
    (T.sum C (.step v) v.list.signers : Terms R).2.2.1 j = Named.guardKey C' {} (kitKeys g v.list (Fin.ofNat 16 (sent v))) j := by
  have := congrFun (sum_clear hp hR hC hf h e).2.2 j
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos (show _ ∧ _ from ⟨lt, hj⟩), Job.total, Notes.total] at this
  rw [this, sum_eq_zero fun i hi => ?_, add_zero]
  · rfl
  · have lt := (mem_filter.1 hi).2.2
    have l2 := lt.trans_le (Sums.done_le v)
    rw [Sums.notes_mask _ _ h.valid.2.2.2.2 (l2.trans_le h.total), number_eq l2, tr.2 i lt, sub_self, map_zero, mul_zero]

/-- **A released position opens.** -/
theorem law_opens (Q : ℕ) (k : Keyed g C' T v) {i : Fin 16} (hi : Released v i)
    (old : ∀ n < i.val, ∀ j ∈ v.list.signers, T.seed v.list.coin n j = (Named.seeds C' {} (kitKeys g v.list n) j).1) (s) :
    ∃ seeds : p.Party → R.K, (∀ j ∈ v.list.signers, seeds j = if (jobOf R H key G V v).Passes v i then Named.accept C' {} (kitKeys g v.list i) j
        else (Named.seeds C' {} (kitKeys g v.list i) j).1) ∧
      lawWith (wire H g key C C' Q) (T.opens C i v) s = .pure ((seeds,
        (V.nonces (position v i).attempt).mask + scale (chalOf H key G v i) (modq key.2.1) + decode (R := R) C v.list.signers fun j =>
          lockAt g v i j (Named.accept C' {} (kitKeys g v.list i) j) - lockAt g v i j (seeds j)), s) := by
  let J := jobOf R H key G V v
  let ch (j) : Chain R := (T.gate v j, if j ∈ keepers v.list.signers then (T.guards v).map (· j) else [],
    (List.range i).map fun k => T.seed v.list.coin k j)
  have c {j} (hj : j ∈ v.list.signers) : bodyAt g v i j (ch j) = streamAt g C' J v j i := by
    rw [streamAt, if_pos hi]
    refine congrArg _ (Prod.ext (k.1 (Nat.zero_le _ |>.trans_lt hi.2) j hj) (Prod.ext ?_ (List.map_congr_left fun n hn => ?_)))
    · simp only [ch, Setting.chain]; split_ifs with a
      exacts [k.2 j a, rfl]
    · have hn := List.mem_range.1 hn
      rw [old n hn j hj]
      show _ = (Named.seeds C' {} (kitKeys g v.list (n % 16)) j).1
      rw [Nat.mod_eq_of_lt (hn.trans i.2)]
  refine ⟨fun x => ∑ j ∈ v.list.signers \ C, ((T.msg (.step v) j).1.2.2.2 i x - (bodyAt g v i j (ch j)).1 x), fun x hx => ?_, ?_⟩
  · have := congrFun (congrFun (congrArg (·.2.2.2) (sum_inner hp hR hC hf h)) i) x
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos (show _ ∧ _ from ⟨hi, hx⟩), Job.total, Prod.snd_sum, Finset.sum_apply] at this
    refine Eq.trans (sum_congr rfl fun j hj => ?_) this
    rw [msg_step h e hj, c (mem_sdiff.1 hj).1]
    simp [sentAt, streamsAt, Label.gather, hi, hx, J]
  · rw [Tally.opens, lawWith_seq, Honest.law_each (a := fun j => bodyAt g v i j (ch j)) fun j => wire_hash .., PMF.pure_bind, lawWith_seq,
      Honest.law_each (a := fun j => lockAt g v i j (∑ l ∈ v.list.signers \ C, ((T.msg (.step v) l).1.2.2.2 i j - (bodyAt g v i l (ch l)).1 j)))
        fun j => wire_hash .., PMF.pure_bind, lawWith_pure, ← decode_response hR hC hf h.valid.2.1, ← decode_add]
    refine congrArg (fun z => PMF.pure ((_, z), s)) (decode_congr fun j hj => ?_)
    show (T.msg (.step v) j).2 i - (bodyAt g v i j (ch j)).2 - _ = _
    rw [msg_step h e hj, c (mem_sdiff.1 hj).1]
    have l2 := hi.2.trans_le (Sums.done_le v)
    simp only [sentAt, streamsAt, lockedAt, if_pos hi, Prod.snd_add, Pi.add_apply, J, add_sub_cancel_right, Setting.response, jobOf, chals_get l2]
    exact add_sub_assoc ..
end

end MoulinTables.Wire.Witness
