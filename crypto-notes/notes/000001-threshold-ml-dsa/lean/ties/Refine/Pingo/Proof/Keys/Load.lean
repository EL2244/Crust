import Refine.Pingo.Proof.Keys.Deal
/-! # Enrol, verify and load -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace Kg
theorem flat_slices (l : List ℕ) (hl : l.Nodup) (b : Bytes) (h : b.length = 32 * l.length) :
    (l.flatMap fun H => slice b 32 (l.idxOf H)) = b ∧ ∀ H ∈ l, (slice b 32 (l.idxOf H)).length = 32 := by
  refine ⟨?_, fun H m => ?_⟩
  · have (n : ℕ) (hn : n ≤ l.length) : ((l.take n).flatMap fun H => slice b 32 (l.idxOf H)) = b.take (32 * n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.take_add_one, List.getElem?_eq_getElem hn, List.flatMap_append, ih (by omega), mul_add, List.take_add]
        simp [hl.idxOf_getElem, slice]
    simpa [← h] using this _ le_rfl
  · have := List.idxOf_lt_length_iff.2 m
    simp [slice, h]; omega
theorem take_at {r s} (h : Left r s) (n : Usize) (N : ℕ) (e : n.val = N) :
    Reading (fun a b => bytes a.val = b ∧ b.length = N) (wire.Reader.take r n) r (take N) s := e ▸ take_reads h n
theorem kid_spec (x : Slice U8) : key.kid x ⦃ r => bytes r.val = hashed "pingo/key-id" (bytes x.val) 64 ⦄ := by
  unfold key.kid
  simp only [lift, bind_tc_ok]
  refine spec_bind (Mldsa.labelled_spec _ (by decide +kernel) (by simp)) fun y hy => ?_
  have : Hx y "pingo/key-id" [] := ⟨by decide, by
    rw [List.append_nil, ← show bytes (Array.make 12#usize [112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8, 45#u8, 105#u8,
      100#u8]).to_slice.val = label "pingo/key-id" by decide +kernel]; exact hy⟩
  step with with_spec this x as ⟨z, hz⟩
  exact digest64_spec hz
theorem bind_ok {β δ : Type} {p : P β} {f : β → P δ} {s y} (h : ((p >>= f) s).run = some (.ok y)) :
    ∃ v, (p s).run = some (.ok v) ∧ (f v.1 v.2).run = some (.ok y) := by
  rw [run_bind] at h
  obtain ⟨v, e, h⟩ := Option.bind_eq_some_iff.1 h
  rcases v with _ | v
  · cases h
  · exact ⟨v, e, h⟩
/-- p ends, and refuses only bytes of another form. -/
def Soft {β : Type} (p : P β) : Prop := ∀ s, (p s).run = some (.error .Malformed) ∨ ∃ x, (p s).run = some (.ok x)
theorem Soft.bind {β δ : Type} {p : P β} {f : β → P δ} (hp : Soft p) (hf : ∀ a, Soft (f a)) : Soft (p >>= f) := fun s => by
  rw [run_bind]
  rcases hp s with e | ⟨x, e⟩ <;> rw [e]
  exacts [.inl rfl, hf _ _]
theorem Soft.take (n) : Soft (take n) := fun s => by rw [run_take]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem Soft.orElse {β : Type} (x : Option β) : Soft (orElse .Malformed x) := fun s => by rw [run_orElse]; cases x; exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem Soft.need (c) : Soft (need c .Malformed) := fun s => by rw [run_need]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem Soft.done : Soft Pingo.done := fun s => by rw [run_done]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem Soft.pure {β : Type} (a : β) : Soft (pure a) := fun _ => .inr ⟨_, rfl⟩
theorem got_bits {w : List ℕ} {b s v} (h : (orElse .Malformed (getBits w b) s).run = some (.ok v)) : b = putBits w v.1 ∧ v.2 = s := by
  rw [run_orElse] at h
  rcases e : getBits w b with _ | x <;> rw [e] at h <;> cases h
  exact ⟨((getBits_iff ..).1 e).2.2, rfl⟩
theorem took {n s v} (h : (take n s).run = some (.ok v)) : s = v.1 ++ v.2 := by
  obtain ⟨-, h1, h2, -⟩ := take_length (v := v.1) (s' := v.2) h
  rw [h1, h2, List.take_append_drop]
theorem record_run (b : Bytes) : (record' b).run = some (.error .Malformed) ∨ ∃ x, (record' b).run = some (.ok (x, [])) ∧ x.bytes = b := by
  have : Soft record' := by
    unfold record' image'
    exact .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ =>
      .bind (.take _) fun _ => .bind (.orElse _) fun _ => .bind (.bind (.take _) fun _ => .bind (.orElse _) fun _ => .bind (.need _) fun _ => .pure _)
      fun _ => .bind .done fun _ => .pure _
  refine (this b).imp_right fun ⟨x, h⟩ => ⟨x.1, ?_⟩
  have h0 := h
  unfold record' image' at h
  generalize e₁ : List.replicate 2816 10 = w1, e₂ : List.replicate 1536 23 = w2 at h
  obtain ⟨v1, e1, h⟩ := bind_ok h
  obtain ⟨v2, e2, h⟩ := bind_ok h
  obtain ⟨v3, e3, h⟩ := bind_ok h
  obtain ⟨v4, e4, h⟩ := bind_ok h
  obtain ⟨v5, e5, h⟩ := bind_ok h
  obtain ⟨v6, e6, h⟩ := bind_ok h
  obtain ⟨v7, e7, h⟩ := bind_ok h
  obtain ⟨v8, e8, h⟩ := bind_ok h
  obtain ⟨v9, e9, h⟩ := bind_ok h
  obtain ⟨u1, f1, e8⟩ := bind_ok e8
  obtain ⟨u2, f2, e8⟩ := bind_ok e8
  obtain ⟨u3, f3, e8⟩ := bind_ok e8
  rw [run_need] at f3
  rw [run_done] at e9
  split_ifs at f3 e9 with c1 c2 <;> cases f3 <;> cases e9
  cases e8; cases h
  dsimp only at c2
  refine ⟨by rw [h0, c2], ?_⟩
  rw [took e1, took e2, took e3, took e4, took e5, took e6, (got_bits e7).1, ← (got_bits e7).2, took f1, (got_bits f2).1, ← (got_bits f2).2, c2]
  unfold Record.bytes
  rw [e₁, e₂]
  simp only [List.append_assoc, List.append_nil]
/-- A call that compares the hash of the record with kid, and then reads the record. -/
theorem under_kid {α β : Type} {R : α → β → Prop} {S : α → β × Bytes → Prop} {y : Result (core.result.Result α Abort)} {p : P β} (kidOf : α → Digest)
    (kid : Digest) (x : Slice U8) (h : Doing R y p) (hn : ∀ g v, R g v → bytes (kidOf g).val = hashed "pingo/key-id" (bytes x.val) 64)
    (hs : ∀ g v, R g v.1 → kidOf g = kid → S g v) :
    Runs (do
      let a ← key.kid x
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a kid
      if b then ok (.Err .Refused) else y) (underKid (bytes kid.val) (bytes x.val) p []).run (Res S) := by
  unfold underKid
  refine Runs.step ?_; step with kid_spec x as ⟨a, ha⟩
  have e (b : Digest) : b = kid ↔ bytes b.val = bytes kid.val := by rw [bytes_inj, Array.eq_iff]
  simp only [array_ne, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, ← ha, ← e, decide_eq_true_eq]
  by_cases c : a = kid
  swap
  · rw [if_pos c, if_neg c]; exact Runs.ok rfl
  rw [if_neg (not_not.2 c), if_pos c]
  exact (h []).mono fun
    | .Ok g, .ok v, _, q => hs g v q.1 ((e _).2 (by rw [hn g _ q.1, ← ha, c]))
    | .Err _, .error _, _, q => q | .Ok _, .error _, _, q => q | .Err _, .ok _, _, q => q
theorem under_ok {β : Type} {kid x : Bytes} {p : P β} {s v} (h : (underKid kid x p s).run = some (.ok v)) : (p s).run = some (.ok v) := by
  rw [underKid, run_bind, run_need, Option.bind_eq_bind, Option.bind_some] at h
  split_ifs at h
  · exact h
  · cases h
theorem record_reads (x : Record) (h : x.did.length = 64 ∧ x.sid.length = 64 ∧ x.lst.length = 64 ∧ x.salt.length = 64 ∧ x.rho.length = 32)
    (hs : x.steps.length = 2816 ∧ ∀ v ∈ x.steps, v < 1024) (ht : x.t.length = 1536 ∧ ∀ v ∈ x.t, v < Common.q) :
    (record' x.bytes).run = some (.ok (x, [])) := by
  have tk (a b : Bytes) (n) (h : a.length = n) : (take n (a ++ b)).run = some (.ok (a, b)) := by
    rw [run_take, if_pos (by simp [h]), List.take_left' h, List.drop_left' h]
  have gb (n w) (l : List ℕ) (h1 : l.length = n) (h2 : ∀ v ∈ l, v < 2 ^ w) : getBits (.replicate n w) (putBits (.replicate n w) l) = some l := by
    refine (getBits_iff ..).2 ⟨by simpa using h1, fun i hi => ?_, rfl⟩
    rw [List.length_replicate] at hi
    rw [getElem!_pos l i (by omega), getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; exact h2 _ (List.getElem_mem _)
  have e : x.bytes = x.did ++ (x.sid ++ (x.lst ++ (x.salt ++ (x.rho ++ (putBits (.replicate 2816 10) x.steps ++ (putBits (.replicate 1536 23) x.t ++ [])))))) := by
    unfold Record.bytes
    generalize putBits (List.replicate 2816 10) _ = a, putBits (List.replicate 1536 23) _ = c
    simp only [List.append_assoc, List.append_nil]
  have g1 := gb _ 10 _ hs.1 hs.2
  have g2 := gb _ 23 _ ht.1 fun v m => (ht.2 v m).trans (by decide)
  have l1 : (putBits (.replicate 2816 10) x.steps).length = 3520 := by rw [putBits_length, List.sum_replicate, smul_eq_mul]
  have l2 : (putBits (.replicate 1536 23) x.t).length = 4416 := by rw [putBits_length, List.sum_replicate, smul_eq_mul]
  rw [e]
  unfold record' image'
  have oe {o : Option (List ℕ)} {l s} (h : o = some l) : (orElse .Malformed o s).run = some (.ok (l, s)) := by rw [h]; rfl
  have be {β δ : Type} {p : P β} {f : β → P δ} {s a s'} (h : (p s).run = some (.ok (a, s'))) : ((p >>= f) s).run = (f a s').run := by
    rw [run_bind, h]; rfl
  refine (be (tk _ _ _ h.1)).trans <| (be (tk _ _ _ h.2.1)).trans <| (be (tk _ _ _ h.2.2.1)).trans <| (be (tk _ _ _ h.2.2.2.1)).trans <|
    (be (tk _ _ _ h.2.2.2.2)).trans <| (be (tk _ _ _ l1)).trans <| (be (oe g1)).trans <|
    (be (a := x.t) (s' := []) ?_).trans <| (be (by rw [run_done, if_pos rfl])).trans (run_pure ..)
  refine (be (tk _ _ _ l2)).trans ?_
  refine (be (oe g2)).trans ?_
  exact (be (by rw [run_need, if_pos ht.2])).trans (run_pure ..)
variable [Keys] {C : Crypto} (hC : Obeys C)
include hC
theorem enrol_spec (s : Digest) : keygen.enrol s ⦃ r => bytes r.val = enrolled C (bytes s.val) ⦄ := by
  unfold keygen.enrol
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, keys_eq]
  refine spec_bind (hash_spec "pingo/enrol-identity" _ (by decide +kernel) (by decide) (by decide) _) fun x hx => ?_
  step with secret_spec hx 32#usize as ⟨z, hz⟩
  step with hC.identity z.val as ⟨o, ho, lo⟩
  refine spec_bind (hash_spec "pingo/enrol-kem" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  step with secret_spec hy 64#usize as ⟨w, hw⟩
  step with hC.kemKey w.val as ⟨v, hv, lv⟩
  refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity] at lo ⊢)) fun u hu => ?_
  replace hu : u.val = o.val := by simpa [alloc.vec.Vec.with_capacity] using hu
  refine spec_mono (extend_spec _ _ (by simp [hu] at lo lv ⊢; scalar_tac)) fun r hr => ?_
  rw [hr, bytes_append, hu, ho, deref_val, hv, hz, hw, enrolled]; simp
variable (hw : Words64) (ht : Tabulates)
include hw ht
theorem verify_does (desc x cert : Slice U8) (kid : Digest) : Doing (fun g y => IsRecord g y.1 y.2 ∧ g.kid = kid)
    (keygen.verify desc kid x cert) (underKid (bytes kid.val) (bytes x.val) (verified C (bytes desc.val) (bytes x.val) (bytes cert.val))) := by
  intro m
  unfold keygen.verify underKid verified
  refine Runs.step ?_; step with kid_spec x as ⟨a, ha⟩
  have same (b : Digest) : b = kid ↔ bytes b.val = bytes kid.val := by rw [bytes_inj, Array.eq_iff]
  rw [array_ne, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases ck : a = kid
  swap
  · rw [if_pos (by simpa using ck), if_neg fun q => ck ((same a).2 (ha.trans q))]; exact Runs.ok rfl
  subst ck
  rw [if_neg (by simp), if_pos ha.symm]
  dsimp only
  rw [run_bind]
  refine An.doing_bind (read_does hC desc) m (fun s ρ ⟨h, _⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, record_eq, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length]
  by_cases c : x.val.length = 8224
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg fun e => c e.1]; exact Runs.ok rfl
  rw [if_neg (by simp; scalar_tac)]
  refine Runs.step ?_; step with certified_spec hC h a cert as ⟨r, hr⟩
  rw [hr, ha]
  by_cases c1 : cert.val.length = 4627 * ρ.N
  swap
  · rw [if_neg c1, if_neg fun e => c1 e.2]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos c1, if_pos (And.intro c c1)]
  dsimp only
  split_ifs with c2
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Pingo.run_within]
  obtain ⟨m1, -, -, d, -, e, hd⟩ := h.row
  have := records hw ht d ρ hd (e ▸ m1) s.did x
  rw [e, h.did] at this
  rcases record_run (bytes x.val) with q | ⟨y, q, eb⟩ <;> rw [q] at this ⊢
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; exact Runs.ok rfl
  simp only [Option.map_some, if_true, Option.bind_some] at this ⊢
  split_ifs at this ⊢
  · obtain ⟨_, e, g, rfl, hg⟩ := spec_imp_exists this
    rw [e]; exact Runs.ok (by exact And.intro hg (And.intro ((same _).2 (by rw [hg.names.2.2, eb, ha])) rfl))
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; exact Runs.ok rfl
set_option maxRecDepth 40000 in
theorem load_runs (desc x cert : Slice U8) (kid : Digest) (j : Usize) : Runs (keygen.load desc (kid, j) x cert)
    (loaded C (bytes desc.val) (bytes kid.val) j.val (bytes cert.val) (bytes x.val)).run
    (Res fun s y => IsStore s y.1.1 y.1.2.1 y.1.2.2) := by
  have err {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Runs.ok rfl
  unfold keygen.load loaded
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  simp only [run_bind, run_get, Option.bind_eq_bind, Option.bind_some, record_eq, bind_tc_ok, lift]
  refine (number_reads hr).bind (fun i r1 i' s1 _ ⟨hi, li⟩ h1 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hi
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (take_at h1 8224#usize 8224 (by simp)).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨u, hu⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  have : (core.num.Usize.saturating_sub x.len v).val = (bytes x.val).length - 8258 := by
    simp [core.num.Usize.saturating_sub, UScalar.saturating_sub, hv, hu]
    exact Nat.mod_eq_of_lt (by have := x.property; have := hw.max; rw [show System.Platform.numBits = 64 from hw]; omega)
  rw [← this]
  refine (take_reads h2 _).bind (fun b r3 b' s3 _ ⟨hb, _⟩ h3 _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases cj : i.val = j.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using cj), if_neg cj]; exact err _
  rw [if_neg (by simpa [UScalar.eq_equiv] using cj), if_pos cj]
  dsimp only
  refine An.doing_bind (verify_does hC hw ht desc a cert kid) s3 (fun g ⟨ρ, y⟩ ⟨hg, hk⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, run_bind]
  refine Runs.step ?_; step with tag_spec g.kid i b as ⟨z, hz⟩
  refine (take_at h3 32#usize 32 (by simp)).bind (fun t r4 t' s4 _ ⟨et, lt⟩ _ _ => ?_) fun e _ _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst et
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with same_spec z.val.to_slice t (by simpa using lt.symm) as ⟨e, he⟩
  rw [to_slice_val, hz, hk, eq_comm (b := bytes t.val)] at he
  by_cases c : e = true
  swap
  · rw [if_neg c, if_neg (mt he.2 c)]; exact err _
  rw [if_pos c, if_pos (he.1 c)]
  simp only [alloc.sync.Arc.new, Mem.copy_eq, bind_assoc, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨w, ew⟩
  unfold key.Store.new
  simp only [arc_deref, bind_tc_ok]
  have n := hg.row.1.1.N
  dsimp only at n hg
  by_cases c2 : i.val < ρ.N
  swap
  · rw [if_pos (by scalar_tac), dif_neg c2]; exact err _
  rw [if_neg (by scalar_tac), dif_pos c2]
  let k : Keyed ρ := ⟨y.sid, y.salt, bytes kid.val, ⟨i.val, c2⟩, fun _ => []⟩
  refine Runs.step (spec_mono (held_spec hg.row.1 hg.row.2 k i rfl) ?_)
  rintro _ ⟨hl, rfl, eh⟩
  simp only [branch_ok, bind_tc_ok]
  have lh : hl.val.length = k.held.length := by simpa [nats] using congrArg List.length eh
  have := held_length (row_facts hg.row.1).2.2.2.2 k
  refine Runs.step ?_; step as ⟨n2, e2⟩
  simp only [run_bind, run_need, run_pure, Option.bind_eq_bind, Option.bind_some, bytes_length]
  by_cases c3 : b.val.length = 32 * k.held.length
  · rw [if_pos (by rw [UScalar.eq_equiv, e2]; simp [ew, c3, lh]), if_pos c3]
    obtain ⟨f1, f2⟩ := flat_slices k.held (held_nodup k) (bytes b.val) (by simpa using c3)
    exact Runs.ok ⟨hg, rfl, rfl, by rw [hk], rfl, eh, by rw [ew]; exact f1.symm, f2⟩
  · rw [if_neg (by rw [UScalar.eq_equiv, e2]; simpa [ew, lh] using c3), if_neg c3]; exact err _

end Kg

end Refine.Pingo
