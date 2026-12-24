import Refine.Pingo.Proof.LateSteps.Stands
/-! # Answer under late binding: sizes and the list of proofs -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open _root_.Pingo.Relation (Entry)
namespace Late.As
open An
variable {Γ : Family}

abbrev table : List ℕ := listOf Entry.size (size ·)
theorem table_length : table.length = 327 := by simp [table, listOf, order]
theorem table_take : table.take 258 = sizes.take 258 := by
  rw [table, listOf, List.append_assoc, List.take_left' (by simp [order])]; rfl
theorem table_drop : table.drop 274 = sizes.drop 258 := by
  rw [table, listOf, List.drop_left' (by simp [order])]; rfl
theorem table_le : ∀ k ∈ table, k ≤ 63 := by
  intro k hk
  simp only [table, listOf, List.mem_append, List.mem_ofFn] at hk
  rcases hk with (h | ⟨l, rfl⟩) | h
  · exact An.sizes_le k (List.mem_of_mem_take h)
  · unfold size; split_ifs <;> omega
  · exact An.sizes_le k (List.mem_of_mem_drop h)
theorem piece_take (f : Flow) (m : List ℕ) {n e : ℕ} (h : e < n) : piece f (m.take n) e = piece f m e := by
  simp only [piece, place, List.take_take, min_eq_left h.le, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem within_bind {β δ : Type} (b : Bytes) (p : P β) (f : β → P δ) (s : Bytes) :
    ((within b p >>= f) s).run = ((p >>= fun x => done >>= fun _ => (fun _ => f x s : P δ)) b).run := by
  rw [run_bind, Pingo.run_within, run_bind]
  rcases (p b).run with _ | _ | v
  · rfl
  · rfl
  · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, run_bind, run_done]
    split_ifs <;> rfl
def listed (K : Signer Γ) (own : Option Proved) (b k : ℕ) (hash : Bytes) (o : List ℕ) (a : Slot Γ) : P Bytes :=
  match if Γ.seat K.j b a = K.j then own else none with
  | some p => do need (k = p.k ∧ hash = p.hash ∧ o[a.val]! = p.sent) .Refused; pure p.proof
  | none => take (proofLength K)

variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {ℓ} (hl : IsLayout K ℓ)
include c
theorem widths_eq {a : Slice U8} (ha : nats a.val = table) :
    Pingo.widths a.val key.group.val.d.extra = widths Γ ∧ Narrow a.val key.group.val.d.extra := by
  have e : Pingo.widths a.val key.group.val.d.extra = widths Γ := by
    rw [Pingo.widths, ha, c.isKey.row.1.1.extra]; rfl
  refine ⟨e, ?_⟩
  unfold Narrow
  rw [e]
  intro n hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := table_le k hk
  have := Nm.row_small c.isKey.row.1
  omega
theorem widths_le : ∀ n ∈ widths Γ, 1 ≤ n ∧ n ≤ 120 := by
  obtain ⟨a, -, ha⟩ := spec_imp_exists sizes_spec
  have := widths_eq c (a := a.to_slice) (by rw [to_slice_val]; exact ha)
  rw [← this.1]; exact this.2
include hl
theorem proof_len_eq : names.bound.proof_len key.group.val.d ℓ true ⦃ r => r.val = proofLength K ∧ r.val < 2 ^ 32 ⦄ := by
  have mx := c.words.max
  have top := depth_le c
  have s : (widths Γ).sum ≤ 327 * 120 := by
    have := List.sum_le_card_nsmul _ 120 fun n hn => (widths_le c n hn).2
    rwa [show (widths Γ).length = 327 by rw [widths, List.length_map, table_length], smul_eq_mul] at this
  obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_spec
  obtain ⟨n, en, -⟩ := spec_imp_exists leaf_spec
  obtain ⟨w1, w2⟩ := widths_eq c (a := a.to_slice) (by rw [to_slice_val]; exact ha)
  unfold names.bound.proof_len names.bound.sizes
  simp only [if_true, ea, en, lift, bind_tc_ok, to_vec_eq, uncurry_apply_pair]
  step with depth_spec c.words ℓ.attempts (by have := c.size; have := hl.2; omega) as ⟨i, hi⟩
  rw [hl.2] at hi
  replace hi : i.val = K.depth := hi
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step with masked_len_spec c.words (alloc.vec.Vec.deref ⟨a.to_slice⟩) key.group.val.d.extra (by simp) (by rw [deref_val]; exact w2) as ⟨u, hu⟩
  replace hu : u.val = ((widths Γ).sum + 7) / 8 := by rw [← w1, hu, deref_val]; rfl
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  step as ⟨r, hr⟩
  unfold proofLength
  omega

variable {call : session.Call} {b k : ℕ} {ct hash : Bytes} {o : List ℕ} (hc : CallIs Γ call b k ct hash o)
  {pid} {own own'} {L : Loose} (ho : @OwnIs Γ L K O pid b own own')
include hc ho
theorem proofs_read {r s} (h : Left r s) (x : Slice Usize) (hx : nats x.val = List.ofFn fun a => (Γ.seat K.j b a).val) :
    Reading (fun u y => owned u.val = y ∧ y.length = Γ.row.active ∧ (∀ v ∈ y, v.length < 2 ^ 32) ∧ ∀ p ∈ own', k = p.k)
      (session.bound.late.read_proofs key ℓ call x own r) r ((List.finRange _).mapM (listed K own' b k hash o)) s := by
  have xl : x.val.length = Γ.row.active := by simpa using congrArg List.length hx
  have := row_sizes c.isKey.row.1
  have := @usize_big
  unfold session.bound.late.read_proofs session.bound.late.read_proofs_loop Reading
  refine map_loop _ _ _ (fun l s z => z.1.b = r.b ∧ Left z.1 s ∧ owned z.2.val = l ∧ (∀ v ∈ l, v.length < 2 ^ 32) ∧
    ∀ a : Slot Γ, a.val < l.length → Γ.seat K.j b a = K.j → ∀ p ∈ own', k = p.k) _ _ (by simp [xl]) _ _ ⟨rfl, h, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i hi it it' ⟨r1, v⟩ l s1 e hl' ⟨q0, q1, q2, q3, q4⟩
    simp only [session.bound.late.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Glaze.Runs.step ?_
    step as ⟨y, hy⟩
    have vy : y.val = Γ.seat K.j b ⟨i.val, hi⟩ := by
      have := congrArg (·[i.val]!) hx
      simp only [getElem!_pos (nats x.val) i.val (by simpa [xl] using hi), getElem!_pos (List.ofFn _) i.val (by simpa using hi)] at this
      simpa [nats, hy] using this
    have fin (u : alloc.vec.Vec U8) (r2 w s2) (p0 : r2.b = r1.b) (p1 : bytes u.val = w ∧ w.length < 2 ^ 32 ∧ (Γ.seat K.j b ⟨i.val, hi⟩ = K.j → ∀ p ∈ own', k = p.k))
        (p2 : Left r2 s2) : alloc.vec.Vec.push v u ⦃ v1 => r2.b = r.b ∧ Left r2 s2 ∧ owned v1.val = l ++ [w] ∧ (∀ z ∈ l ++ [w], z.length < 2 ^ 32) ∧
          ∀ a : Slot Γ, a.val < (l ++ [w]).length → Γ.seat K.j b a = K.j → ∀ p ∈ own', k = p.k ⦄ := by
      have vl : v.val.length = i.val := by rw [← hl', ← q2]; simp [owned]
      step as ⟨v1, hv⟩
      refine ⟨p0.trans q0, p2, by simp [hv, ← q2, ← p1.1, owned], fun z hz => ?_, fun a ha => ?_⟩
      · rcases List.mem_append.1 hz with hz | hz
        · exact q3 z hz
        · rw [List.mem_singleton.1 hz]; exact p1.2.1
      · rcases Nat.lt_or_ge a.val l.length with lt | ge
        · exact q4 a lt
        · obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext (by simp at ha; dsimp only; omega)
          exact p1.2.2
    by_cases e : Γ.seat K.j b ⟨i.val, hi⟩ = K.j
    · have same : listed K own' b k hash o ⟨i.val, hi⟩ = An.listed K own' b k hash o ⟨i.val, hi⟩ := by
        rcases own with _ | p <;> rcases own' with _ | y <;> first | exact ho.elim | exact (ho ⟨_, e⟩).elim | skip
        simp only [listed, An.listed, if_pos e]
      rw [if_pos (UScalar.eq_of_val_eq (by rw [vy, e, c.isKey.set.2])), same, ← bind_some (An.listed K own' b k hash o ⟨i.val, hi⟩ s1).run]
      refine Glaze.Runs.step ?_
      step as ⟨y', hy'⟩
      refine (listed_reads c hl hc ho q1 ⟨i.val, hi⟩ i y' rfl (by rw [hy', ← hy]; exact vy)).bind (g := some) (fun u r2 w s2 p0 p1 p2 _ => ?_) fun e _ p0 => by
        simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, p0.trans q0, rfl⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Glaze.Runs.step (spec_mono (fin u r2 w s2 p0 p1 p2) fun v1 g => Glaze.Runs.ok ⟨_, rfl, g⟩)
    rw [if_neg fun q => e (Fin.ext (by rw [← vy, q, c.isKey.set.2])), listed, if_neg e]
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine Glaze.Runs.step (spec_mono (proof_len_eq c hl) fun n hn => ?_)
    rw [← hn.1, ← bind_some (take n.val s1).run]
    refine (take_reads q1 n).bind (g := some) (fun u r2 w s2 p0 p1 p2 _ => ?_) fun e _ p0 => by
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, p0.trans q0, rfl⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
    exact Glaze.Runs.step (spec_mono (fin ⟨u⟩ r2 w s2 p0 ⟨p1.1, by omega, fun q => (e q).elim⟩ p2) fun v1 g => Glaze.Runs.ok ⟨_, rfl, g⟩)
  · rintro it it' ⟨r1, v⟩ l s1 e hl' ⟨q0, q1, q2, q3, q4⟩
    simp only [session.bound.late.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q0, ⟨q2, hl', q3, fun p hp => ?_⟩, q1⟩
    rcases own with _ | p' <;> cases hp
    · exact ho.elim
    · obtain ⟨a, ha⟩ := ho.1
      exact q4 a (by rw [hl']; exact a.2) ha p rfl

end Late.As
end Refine.Pingo
