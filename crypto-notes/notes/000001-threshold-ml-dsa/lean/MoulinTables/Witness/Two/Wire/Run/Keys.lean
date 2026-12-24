import MoulinTables.Witness.Two.Wire.Run.Hosts
import MoulinTables.Proof.Two.Wire.Values

/-! # What the sums of a view show, and how a position opens -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open Honest (Guide)
open MoulinTables.Honest (law_each)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (G : Guide p) (V : Vault p) (C C' : Finset p.Party)

def pickOf (l : Listing p) (toss : Toss) (i : ℕ) : Option Chal := l.positions[i]?.bind fun x => firstAdmitted (chalAt H key l x (G (toss, l, i)))
def chalOf (v : View p) (i : ℕ) : Chal := (pickOf H key G v.list v.toss i).getD 0
def chalsOf (v : View p) : List Chal := (List.range v.steps.sum).map (chalOf H key G v)
variable (R) in
def jobOf (v : View p) : Job R := plainJob R key V v.list.coin (chalsOf H key G v)
/-- The key `k_j^b` of an attempt. -/
def keyOf (a : Name) (j : p.Party) (b : Bool) : Bunch R := Named.bunch C C' {} (hiddenAt g a) a j b
def gateOf (n : Name) (j : p.Party) : R.K := Named.gateKey C' {} (g (.coinKeys n)) j
/-- All honest signers have sent their messages on a view. -/
structure Heard (T : Tally R) (v : View p) : Prop where
  size : #v.list.signers = p.T
  msg : ∀ j ∈ v.list.signers \ C, T.msg (labelOf v) j = sentAt g C C' (jobOf R H key G V v) j (labelOf v)

variable {H g key G V C C'} {ε : ℝ} {T : Tally R} {v : View p}
theorem chals_get {i : ℕ} (hi : i < v.steps.sum) : (chalsOf H key G v).getD i 0 = chalOf H key G v i := by simp [chalsOf, List.getD, hi]
theorem zero_job {n chals} : Zero (plainJob R key V n chals).setting := ⟨rfl, fun _ => rfl⟩

section
variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hp hR hC hf
/-- The rows of a committed attempt sum to the seeds, beside the streams of the honest garblers. -/
theorem sum_rows {B : Book p} (st : Stored g key C C' V B T) {a : Name} (ha : a ∈ B.committed) (pan : R.panel a ⊆ p.preparers) (t : Cell p)
    {o : p.Party} (ho : o ∈ R.garblers a) : (T.sum C (.commit a) (R.panel a)).2.2 t o =
      Named.seedAt C' {} (hiddenAt g a) o (decide ((values (R := R) key V).bit a t = 1)) +
        ∑ k ∈ R.garblers a \ C, rowAt g a k t o (((hiddenAt g a).1 k).2.2.2.2.2 t) := by
  have := congrFun (congrFun (congrArg (·.2.2) (sum_padded (g := g) hp hR hC hf (J := plainJob R key V 0 []) zero_job (l := .commit a)
    (values_bits key V) (P := R.panel a \ C) (O := R.panel a) (fun j hj => ⟨(mem_sdiff.1 hj).2, trivial⟩) subset_rfl)) t) o
  simp only [Sums.entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ho, and_self, if_true, Job.total, Prod.snd_sum, Finset.sum_apply] at this
  simp only [Tally.sum, Prod.snd_sum, Finset.sum_apply]
  rw [sum_congr rfl fun j hj => congrFun (congrFun (st a ha j (sdiff_subset_sdiff pan Subset.rfl hj)).1 t) o]
  simp only [sentAt, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
  refine congrArg₂ _ this ?_
  rw [← sum_subset (sdiff_subset_sdiff (hR.roles a).2.1 Subset.rfl) fun j hj hn => ?_]
  · refine sum_congr rfl fun j hj => ?_
    have := (mem_sdiff.1 hj).1
    simp [streamsAt, Label.gather, this, ho, (hR.roles a).2.1 this]
  · have : j ∉ R.garblers a := fun x => hn (mem_sdiff.2 ⟨x, (mem_sdiff.1 hj).2⟩)
    simp [streamsAt, this]
variable (h : Heard H g key G V C C' T v)
include h
theorem sum_list (e : v.steps = []) : invFun R.enc (T.sum C (.list v.list) v.list.signers) = V.coins v.list.coin := by
  have m := h.msg
  rw [show labelOf v = .list v.list from if_pos e] at m
  have := sum_padded (g := g) hp hR hC hf (J := jobOf R H key G V v) zero_job (l := .list v.list) ⟨h.size, rfl⟩
    (P := v.list.signers \ C) (O := v.list.signers) (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1⟩) subset_rfl
  simp only [Sums.entry, if_true, AddMonoidHom.id_apply] at this
  rw [Tally.sum, sum_congr rfl fun j hj => show (T.msg (.list v.list) j).1 = padded g C C' (jobOf R H key G V v) j (.list v.list) by
    rw [m j hj]; exact add_zero _, this]
  exact leftInverse_invFun hR.enc _
/-- The terms before the streams sum to the totals. -/
theorem sum_inner : Sums.keep v (∑ j ∈ v.list.signers \ C, padded g C C' (jobOf R H key G V v) j (.step v)) =
    Sums.keep v ((jobOf R H key G V v).total C C' (secretsAt g (.step v)) (.step v)) := by
  have := sum_padded (g := g) hp hR hC hf (J := jobOf R H key G V v) zero_job (l := .step v) ⟨h.size, rfl⟩
    (P := v.list.signers \ C) (O := v.list.signers) (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1⟩) subset_rfl
  simpa only [Sums.entry, if_true] using this
variable (e : v.steps ≠ [])
include e
omit hp hR hC hf in
theorem msg_step {j} (hj : j ∈ v.list.signers \ C) : T.msg (.step v) j = sentAt g C C' (jobOf R H key G V v) j (.step v) := by
  have m := h.msg
  rw [show labelOf v = .step v from if_neg e] at m
  exact m j hj
theorem sum_gate (tr : v.toss = V.coins v.list.coin) (first : v.steps.length = 1) {j} (hj : j ∈ v.list.signers) :
    (T.sum C (.step v) v.list.signers).1 j = gateOf g C' v.list.coin j := by
  have := congrFun (congrArg (·.1) (sum_inner hp hR hC hf h)) j
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos (show _ ∧ _ from ⟨first, hj⟩), Job.total, Notes.total, Prod.fst_sum,
    Finset.sum_apply] at this
  simp only [Tally.sum, Prod.fst_sum, Finset.sum_apply]
  rw [sum_congr rfl fun l hl => show (T.msg (.step v) l).1.1 j = (padded g C C' (jobOf R H key G V v) l (.step v)).1 j by
    rw [msg_step h e hl]; simp [sentAt, streamsAt, Label.gather], this]
  simp [Job.notes, jobOf, plainJob, tr, secretsAt, Setting.coin, gateOf]

/-- **A released position opens.** -/
theorem law_opens (Q : ℕ) {B : Book p} (st : Stored g key C C' V B T) {i : Fin 16} (hi : Released v i) (ha : attemptAt v i ∈ B.committed)
    (pan : R.panel (attemptAt v i) ⊆ p.preparers) (gate : ∀ j ∈ v.list.signers, T.gate v.list.coin j = gateOf g C' v.list.coin j)
    (old : ∀ n < i.val, ∀ j, T.keys (attemptAt v n) j = keyOf g C C' (attemptAt v n) j false) (s) :
    let a := attemptAt v i; let t := V.attempts a; let c := chalOf H key G v i; let b := t.Passes (arc p.row p.digit (t.value c))
    ∃ keys : Bool → p.Party → Bunch R, (∀ j, keys (decide b) j = keyOf g C C' a j (decide b)) ∧ (¬ b → ∀ j, keys true j = wrong C C' g a j) ∧
      lawWith (wire H g key C C' Q) (T.opens C i v) s = .pure ((residues (t.value c), keys,
        t.mask + scale c (modq key.2.1) + decode (R := R) C v.list.signers fun j =>
          lockAt g v i j (keyOf g C C' a j true) - lockAt g v i j (keys true j)), s) := by
  intro a t c b
  let J := jobOf R H key G V v; let hd := hiddenAt g a; let x := residues (t.value c); let d := ∑ n, stride R n (x n); let cell := cellAt R d
  let ch (j) : Chain R := (T.gate v.list.coin j, (List.range i).map fun n => T.keys (attemptAt v n) j)
  have hc {j} (hj : j ∈ v.list.signers) : bodyAt g v i j (ch j) = streamAt g C C' J v j i := by
    rw [streamAt, if_pos hi]
    refine congrArg _ (Prod.ext (gate j hj) (List.map_congr_left fun n hn => ?_))
    have hn := List.mem_range.1 hn
    rw [old n hn j]
    show _ = Named.bunch C C' {} (hiddenAt g (attemptAt v (n % 16))) _ j false
    rw [Nat.mod_eq_of_lt (hn.trans i.2)]; rfl
  have num : J.number v i = t.value c := by
    simp only [Job.number, J, jobOf, plainJob, chals_get hi.2]; exact values_number ..
  let total : Body R := ∑ j ∈ v.list.signers \ C, ((T.msg (.step v) j).1.2 i - (bodyAt g v i j (ch j)).1)
  have tot : total.1 = x ∧ ∀ k ∈ R.garblers a, total.2 k = Named.labelAt C' {} hd k x := by
    have := congrFun (congrArg (·.2) (sum_inner hp hR hC hf h)) i
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hi, Job.total, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.mk.injEq] at this
    refine ⟨Eq.trans ?_ (this.1.trans (congrArg residues num)), fun k hk => ?_⟩
    · simp only [total, Prod.fst_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [msg_step h e hj, hc (mem_sdiff.1 hj).1]
      simp [sentAt, streamsAt, Label.gather, hi, J]
    · have u := congrFun this.2 k
      rw [if_pos hk, if_pos hk, num] at u
      refine Eq.trans ?_ u
      simp only [total, Prod.snd_sum, Finset.sum_apply]
      refine sum_congr rfl fun j hj => ?_
      rw [msg_step h e hj, hc (mem_sdiff.1 hj).1]
      simp [sentAt, streamsAt, Label.gather, hi, J, show k ∈ R.garblers (attemptAt v i) from hk]
  have tab {k} (hk : k ∈ R.garblers a \ C) : (T.msg (.commit a) k).2.2 = garbledAt g C C' {} a k := by
    have m := (mem_sdiff.1 hk).1
    rw [(st a ha k (mem_sdiff.2 ⟨pan ((hR.roles a).2.1 m), (mem_sdiff.1 hk).2⟩)).2]
    simp [sentAt, streamsAt, bareAt, m, plainJob]
  let out (k : p.Party) : R.K := let y : Garbled R := (T.msg (.commit a) k).2.2
    y.2.1 d - lastAt g a k d (∑ n, (y.1 n (x n) - firstAt g a k n (x n) (total.2 k n)))
  have walk (k s) : lawWith (wire H g key C C' Q) (T.walk a x k (total.2 k)) s = .pure (out k, s) := by
    rw [Tally.walk, lawWith_seq, law_each (a := fun n => (T.msg (.commit a) k).2.2.1 n (x n) - firstAt g a k n (x n) (total.2 k n)) fun n => by
      rw [lawWith_map, wire_hash, PMF.pure_map]; rfl, PMF.pure_bind, lawWith_map, wire_hash, PMF.pure_map]; rfl
  have ho {k} (hk : k ∈ R.garblers a \ C) : out k = (hd.1 k).2.2.2.2.2 cell := by
    have : ∑ n, ((garbledAt g C C' {} a k).1 n (x n) - firstAt g a k n (x n) (total.2 k n)) = Own.exit (hd.1 k).2.2.2 d := by
      rw [tot.2 k (mem_sdiff.1 hk).1, sum_congr rfl fun n _ => show (garbledAt g C C' {} a k).1 n (x n) -
        firstAt g a k n (x n) (Named.labelAt C' {} hd k x n) = Own.step (hd.1 k).2.2.2 n (x n) from add_sub_cancel_right ..]
      funext y; simp only [Own.step, Own.exit, Finset.sum_apply, sum_add_distrib, d, sum_mul]
    simp only [out, tab hk, this]
    exact add_sub_cancel_right ..
  let seed (o : p.Party) : R.K := (T.sum C (.commit a) (R.panel a)).2.2 cell o - ∑ k ∈ R.garblers a \ C, rowAt g a k cell o (out k)
  have hs {o} (m : o ∈ R.garblers a) : seed o = Named.seedAt C' {} hd o (decide b) := by
    simp only [seed]
    rw [sum_congr rfl fun k hk => by rw [ho hk], sum_rows hp hR hC hf st ha pan cell m, add_sub_cancel_right]
    exact congrArg _ (decide_eq_decide.2 (bit_cell key V a _))
  let keys (c : Bool) (l : p.Party) : Bunch R := fun k =>
    if k ∈ R.garblers a \ C then (T.msg (.commit a) k).2.2.2.2 c l - bundleAt g a k c (seed k) l else 0
  refine ⟨keys, fun j => funext fun k => ?_, fun nb j => funext fun k => ?_, ?_⟩
  · simp only [keys, keyOf, Named.bunch]
    by_cases m : k ∈ R.garblers a \ C
    · rw [if_pos m, if_pos (mem_sdiff.1 m).1, tab m, hs (mem_sdiff.1 m).1]; exact add_sub_cancel_right ..
    · rw [if_neg m]; split_ifs with u; swap; · rfl
      have kc : k ∈ C := by_contra fun x => m (mem_sdiff.2 ⟨u, x⟩)
      simp only [Named.rho, Named.seedAt, Named.seeds, kc, hC kc, true_or, if_true]
      split_ifs <;> simp
  · simp only [keys, wrong]
    split_ifs with m; swap; · rfl
    rw [tab m, hs (mem_sdiff.1 m).1, decide_eq_false nb]; rfl
  · rw [Tally.opens, lawWith_seq, law_each (a := fun j => bodyAt g v i j (ch j)) fun j => wire_hash .., PMF.pure_bind]
    have t1 : (∑ j ∈ v.list.signers \ C, ((T.msg (.step v) j).1.2 i - (bodyAt g v i j (ch j)).1)).1 = x := tot.1
    dsimp only
    rw [t1]
    rw [lawWith_seq, law_each (a := out) fun k => walk k s, PMF.pure_bind, lawWith_seq,
      law_each (a := fun k o => rowAt g a k cell o (out k)) fun k => law_each fun o => wire_hash .., PMF.pure_bind, lawWith_seq,
      law_each (a := fun k => (bundleAt g a k false (seed k), bundleAt g a k true (seed k))) fun k => by
        rw [lawWith_seq, wire_hash, PMF.pure_bind, lawWith_seq, wire_hash, PMF.pure_bind]; rfl, PMF.pure_bind, lawWith_seq,
      law_each (a := fun j => lockAt g v i j (keys true j)) fun j => wire_hash .., PMF.pure_bind, lawWith_pure, ← decode_response hR hC hf h.size,
      ← decode_add]
    refine congrArg (fun z => PMF.pure (z, s)) (Prod.ext rfl (Prod.ext (funext fun y => by cases y <;> rfl) (decode_congr fun j hj => ?_)))
    show (T.msg (.step v) j).2.1 i - (bodyAt g v i j (ch j)).2 - _ = _
    rw [msg_step h e hj, hc (mem_sdiff.1 hj).1]
    simp only [sentAt, streamsAt, bareAt, if_pos hi, Prod.snd_add, Prod.fst_add, Pi.add_apply, J, add_sub_cancel_right, Setting.response, jobOf, plainJob,
      chals_get hi.2]
    refine (add_sub_assoc ..).trans (congrArg (fun y => _ + (lockAt g v i j y - _)) ?_)
    show Named.bunch C C' {} (hiddenAt g (attemptAt v (i % 16))) _ j true = _
    rw [Nat.mod_eq_of_lt i.2]; rfl
end

end MoulinTables.Two.Wire.Witness
