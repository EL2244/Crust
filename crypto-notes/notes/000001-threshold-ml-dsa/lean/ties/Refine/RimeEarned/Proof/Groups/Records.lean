import Refine.RimeEarned.Proof.Groups.Store
import Refine.RimeEarned.Statement.GroupsCalls
import Refine.Mldsa.Proof.Verify
/-! # The loads and the groups of both uses -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {x : groups.describe.Description} {d : Description}
theorem named_record (h : IsDesc x d) (kid) (b : Slice U8) : groups.deal.named x kid b
    ⦃ (Gives (fun r y => IsRecord r y ∧ y.d = d) · (d.named (bytes kid.val) (bytes b.val))) ⦄ := by
  unfold groups.deal.named Description.named
  refine spec_bind (record_read h b) fun r hr => try_then hr residual_err fun a y _ ha => spec_bind (record_name ha.1) fun n hn => ?_
  rw [array_eq, bind_tc_ok]
  exact gate' (by rw [← hn, decide_eq_true_iff, bytes_inj]; exact ⟨fun e => e ▸ rfl, Aeneas.Std.Array.ext _ _⟩) rfl fun _ => (spec_ok _).2 ha
theorem dealt_group (C : Laws φ) (d b : Slice U8) (kid) :
    groups.deal.group d kid b ⦃ (Gives IsGroup · (dealtGroup φ (bytes d.val) (bytes kid.val) (bytes b.val))) ⦄ := by
  unfold groups.deal.group dealtGroup
  refine spec_bind (for_deal_spec C d) fun r hr => try_then hr residual_err fun a y _ ha => ?_
  refine spec_bind (named_record ha kid b) fun r hr => try_then hr residual_err fun u z _ hu => ?_
  exact spec_mono (record_group hu.1 kid) fun g hg => gives_mono hg fun _ _ _ c => c.1
theorem dealt_load (C : Laws φ) (d b : Slice U8) (kid) (i : U16) (host) : groups.deal.load d kid i b host
    ⦃ (Gives IsSigner · (dealtLoad φ (bytes d.val) (bytes kid.val) i.val (bytes b.val) (bytes host.val))) ⦄ := by
  have := usize_big; have := seal_val
  have e2 : groups.deal.DEALT.val = 2 := by unfold groups.deal.DEALT; rfl
  unfold groups.deal.load dealtLoad
  refine spec_bind (for_deal_spec C d) fun r hr => try_then hr residual_err fun a y _ ha => ?_
  refine spec_bind (record_len ha.cls) fun n ⟨hn, hn'⟩ => spec_bind (size_spec ha.cls) fun z ⟨hz, hz'⟩ => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  refine gate (by rw [ne_len, h4, h3, hn, hz, seal_val]) rfl fun hl => ?_
  have hl' : b.val.length = recordLen y.ρ + storeLen y.ρ + 32 := by simpa using hl
  refine spec_bind (unseal_spec C host _ b (by simp only [Slice.length]; omega)) fun r1 g1 => ?_
  rw [e2] at g1
  refine try_then g1 residual_err fun e _ _ he => spec_bind (slice_to rfl n (by omega)) fun s _ => ?_
  simp only [ct.open_slice, lift, bind_tc_ok]
  refine spec_bind (slice_to rfl n (by omega)) fun s1 h1 => spec_bind (named_record ha kid s1) fun r2 g2 => ?_
  rw [h1, hn] at g2
  refine try_then g2 residual_err fun u w _ hu => ?_
  have he : e.val = b.val.length - 32 := he
  refine spec_bind (slice_part rfl n e (n := storeLen y.ρ) (by omega) (by omega)) fun s2 h2 => ?_
  exact spec_mono (store_load C hu.1 kid _ s2) fun r hr => by rw [h2, hn] at hr; simpa using hr
theorem run_len (h : IsDesc x d) : groups.public.record_len x ⦃ r => r.val = 288 + 736 * d.ρ.k ⦄ := by
  have := usize_big; have := h.cls.three.nums
  unfold groups.public.record_len groups.public.PACKED groups.public.NAMES
  refine spec_bind (k2_spec h.cls.row) fun k hk => ?_
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem Words.push {n v X} (h : Words n v X) {w : Poly} (hw : ∀ c < 256, ((w.val[c]!).val : ℤ) = X (256 * n + c)) :
    Words (n + 1) (v ++ [w]) X := .of_at (by simp [h.1]) fun l hl c hc => by
  have := h.1
  by_cases e : l = n
  · rw [e, ← hw c hc, getElem!_pos (v ++ [w]) _ (by simp; omega), List.getElem_append_right (by omega)]; simp [this]
  · rw [← h.at (by omega) hc, getElem!_pos (v ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos v l (by omega)]
theorem unpack_spec (b : Slice U8) (a n : Usize) (hn : n.val ≤ 8) (hb : a.val + 736 * n.val ≤ b.val.length) :
    groups.public.unpack b a n ⦃ r => Words n.val r.val (unpacked 23 ((bytes b.val).drop a.val)) ⦄ := by
  have := usize_big; have := b.property
  have pk : groups.public.PACKED.val = 736 := by unfold groups.public.PACKED; rfl
  unfold groups.public.unpack groups.public.unpack_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => Words k r.val (unpacked 23 ((bytes b.val).drop a.val))) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_
  · intro l it it' r hl e hr
    simp only [groups.public.unpack_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [pk] at hi
    step as ⟨i1, h1⟩
    refine spec_bind (unpack_at rfl i1 23#u32 (by decide) (a := a.val) (l := l.val) (by simp; omega) (by simp; omega)) fun w hw => ?_
    have lr := hr.1
    step as ⟨r', hr'⟩
    exact ⟨_, rfl, hr' ▸ hr.push hw.2⟩
  · intro it it' r e hr
    simp only [groups.public.unpack_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem run_inner (h : IsDesc x d) (b : Slice U8) :
    groups.public.inner x b ⦃ (Gives (fun r y => IsRecord r y ∧ y.d = d) · (d.inner (bytes b.val))) ⦄ := by
  have nums := h.cls.three.nums
  have nm : groups.public.NAMES.val = 288 := by unfold groups.public.NAMES; rfl
  unfold groups.public.inner Description.inner
  refine spec_bind (run_len h) fun n hn => gate (by rw [ne_len, hn]) rfl fun hl => spec_bind (k2_spec h.cls.row) fun k hk => ?_
  have hl' : b.val.length = 288 + 736 * d.ρ.k := by simpa using hl
  refine spec_bind (unpack_spec b _ k (by omega) (by omega)) fun t ht => ?_
  rw [nm, show k.val = 8 by omega] at ht
  refine spec_bind (Mldsa.reduced_spec _ _ (by simp)) fun f hf => gate' ?_ rfl fun hq => ?_
  · rw [hf, deref_val, vec_len_val, ht.1, nums.2.2.2.2.2.2.2.2]
    refine ⟨fun r p hp => ?_, fun r => ⟨ht.1.ge, fun l hl c hc => ?_⟩⟩
    · rw [← ht.2 p hp]; exact_mod_cast r.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
    · have := r (256 * l + c) (by omega)
      rw [← ht.at hl hc] at this; exact_mod_cast this
  refine spec_bind (slice_to rfl _ (by simp; omega)) fun s1 h1 => ?_
  rw [slice_array_ne, bind_tc_ok]
  refine gate (by rw [decide_eq_true_iff, Ne, ← bytes_inj, h1, h.did]; rfl) rfl fun _ => ?_
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  refine spec_bind (slice_part rfl _ _ (n := 32) (by simp [nm]) (by omega)) fun s3 h3 => ?_
  refine spec_bind (copy_into _ h3 (part_length _ (by simp; omega))) fun s4 h4 => ?_
  refine spec_bind (digest_at_spec b _ (by simp; omega)) fun a ha => spec_bind (digest_at_spec b _ (by simp; omega)) fun a1 ha1 => ?_
  refine spec_mono (record_new h a a1 _ _ (by simpa using ht) fun p hp => hq p (by omega)) fun r hr => ?_
  rwa [ha, ha1, h4, bytes_part, bytes_part] at hr
theorem number_spec (i : Usize) (hi : i.val < 2 ^ 16) : groups.public.number i ⦃ a => bytes a.val = le 2 i.val ⦄ := by
  unfold groups.public.number
  simp only [lift, bind_tc_ok]
  exact (spec_ok _).2 (le_two i hi)
theorem kid_spec (b : Slice U8) : groups.public.kid b ⦃ a => bytes a.val = first (Hk "id" [bytes b.val]) 64 ⦄ := by
  unfold groups.public.kid
  simp only [lift, bind_tc_ok]
  exact spec_bind (hk_spec _ "id" (by rw [Array.val_to_slice]; decide) (by simp)) fun x hx => spec_bind (hx.with b) fun y hy => hy.digest
theorem IsHk.secret {z t l} (h : IsHk z t l) (N : Usize) : groups.public.secret N z ⦃ a => bytes a.val = first (Hk t l) N.val ⦄ := by
  unfold groups.public.secret
  step as ⟨o, ho⟩
  exact spec_bind h.finish fun s hs => squeeze_array hs o
theorem run_tag (kid) (i : Usize) (hi : i.val < 2 ^ 16) (b : Slice U8) :
    groups.public.tag kid i b ⦃ a => bytes a.val = first (Hk "store" [bytes kid.val, le 2 i.val, bytes b.val]) 32 ⦄ := by
  unfold groups.public.tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "store" (by rw [Array.val_to_slice]; decide) (by simp)) fun x hx => spec_bind (hx.with _) fun x1 h1 =>
    spec_bind (number_spec i hi) fun a ha => spec_bind (h1.with _) fun x2 h2 => spec_bind (h2.with b) fun x3 h3 =>
      spec_mono (h3.secret _) fun r hr => by rw [hr, ← ha]; simp
theorem certifies_spec (kid) (j : Usize) (hj : j.val < 2 ^ 16) : groups.public.certifies kid j ⦃ v => bytes v.val = bytes kid.val ++ le 2 j.val ⦄ := by
  unfold groups.public.certifies
  simp only [lift, bind_tc_ok]
  exact spec_bind (number_spec j hj) fun a ha => join_bytes (arr_bytes rfl) (arr_bytes ha) (by simp)
theorem context_val : bytes groups.public.CONTEXT.val = ascii "glaze/certify" := by
  unfold groups.public.CONTEXT; rw [Array.val_to_slice]; decide
theorem all_certify_spec (C : Laws φ) (h : IsDesc x d) (kid) (cert : Slice U8) (hc : cert.val.length = 4627 * d.ρ.N) :
    groups.public.all_certify x kid cert ⦃ r => r = true ↔ ∀ j < d.ρ.N,
      φ.verify (d.identity j) (ascii "glaze/certify") (bytes kid.val ++ le 2 j) (part (bytes cert.val) (4627 * j) 4627) ⦄ := by
  have := usize_big; have := h.cls.three.nums; have := signature_val
  unfold groups.public.all_certify groups.public.all_certify_loop
  refine spec_bind (class_n h.cls) fun n hn => ?_
  refine spec_mono (all_loop _ (fun j => φ.verify (d.identity j) (ascii "glaze/certify") (bytes kid.val ++ le 2 j)
    (part (bytes cert.val) (4627 * j) 4627)) _ _ _ (by simp) ?_ ?_) fun r hr => by rw [hr, hn]; simp
  · intro j it it' f _ hj e
    simp only [groups.public.all_certify_loop.body, e, bind_tc_ok]
    split_ifs with c
    · step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      rw [signature_val] at hi h2
      refine spec_bind (slice_part rfl i i2 (n := 4627) (by omega) (by simp; omega)) fun s hs => ?_
      unfold groups.public.signed_by
      simp only [bind_assoc]
      refine spec_bind (identity_spec h j (by omega)) fun u hu => spec_bind (certifies_spec kid j (by omega)) fun v hv =>
        spec_bind (C.verify _ _ _ _) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb, hu, context_val, deref_val, hv, hs, hi]; simp [c]
    · exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
  · intro it it' f e
    simp only [groups.public.all_certify_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem certified_spec (C : Laws φ) (h : IsDesc x d) (kid) (b cert : Slice U8) : groups.public.certified x kid b cert
    ⦃ (Gives (fun r y => IsRecord r y ∧ y.d = d) · (d.certified φ (bytes kid.val) (bytes b.val) (bytes cert.val))) ⦄ := by
  have := usize_big; have := h.cls.three.nums
  unfold groups.public.certified Description.certified
  refine spec_bind (run_inner h b) fun r hr => try_then hr residual_err fun a y _ ha => spec_bind (kid_spec b) fun k hk => ?_
  rw [array_ne, bind_tc_ok]
  refine gate (by rw [← hk, decide_eq_true_iff, bytes_inj]; exact not_congr ⟨fun e => e ▸ rfl, Aeneas.Std.Array.ext _ _⟩) rfl fun _ =>
    spec_bind (class_n h.cls) fun n hn => ?_
  step as ⟨i, hi⟩
  · rw [signature_val]; omega
  rw [signature_val, hn] at hi
  exact gate (by rw [ne_len, hi]) rfl fun hl => spec_bind (all_certify_spec C h kid cert (by simpa using hl)) fun f hf =>
    gate' hf rfl fun _ => (spec_ok _).2 ha
theorem run_group (C : Laws φ) (d b cert : Slice U8) (kid) : groups.public.group d kid b cert
    ⦃ (Gives IsGroup · (runGroup φ (bytes d.val) (bytes kid.val) (bytes b.val) (bytes cert.val))) ⦄ := by
  unfold groups.public.group runGroup
  refine spec_bind (for_runs_spec C d) fun r hr => try_then hr residual_err fun a y _ ha => ?_
  refine spec_bind (certified_spec C ha kid b cert) fun r hr => try_then hr residual_err fun u z _ hu => ?_
  exact spec_mono (record_group hu.1 kid) fun g hg => gives_mono hg fun _ _ _ c => c.1
theorem run_load (C : Laws φ) (d b cert : Slice U8) (kid) (i : U16) (host) : groups.public.load d kid i b host cert
    ⦃ (Gives IsSigner · (runLoad φ (bytes d.val) (bytes kid.val) i.val (bytes b.val) (bytes host.val) (bytes cert.val))) ⦄ := by
  have := usize_big; have := seal_val
  have e1 : groups.public.OF_RUN.val = 1 := by unfold groups.public.OF_RUN; rfl
  have ei : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
  have li : i.val < 2 ^ 16 := i.hBounds
  unfold groups.public.load runLoad
  refine spec_bind (for_runs_spec C d) fun r hr => try_then hr residual_err fun a y _ ha => ?_
  have := ha.cls.three.nums
  refine spec_bind (run_len ha) fun n hn => ?_
  step as ⟨t, ht⟩
  have ht : t.val = 2 + 288 + 736 * y.ρ.k := by omega
  refine spec_bind (size_spec ha.cls) fun z ⟨hz, hz'⟩ => ?_
  step as ⟨e, he⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [← ht]
  refine gate (by rw [ne_len, h5, h4, he, hz, seal_val]) rfl fun hl => ?_
  have hl' : b.val.length = t.val + storeLen y.ρ + 32 + 32 := by simpa using hl
  refine spec_bind (unseal_spec C host _ b (by simp only [Slice.length]; omega)) fun r1 g1 => ?_
  rw [e1] at g1
  refine try_then g1 residual_err fun _ _ _ _ => spec_bind (slice_to rfl t (by omega)) fun s _ => ?_
  simp only [ct.open_slice, lift, bind_tc_ok]
  refine spec_bind (slice_to rfl _ (by simp; omega)) fun s1 h1 => ?_
  rw [slice_array_ne, bind_tc_ok]
  refine gate (by rw [decide_eq_true_iff, Ne, ← bytes_inj, h1, u16_to_le]; rfl) rfl fun _ => ?_
  refine spec_bind (slice_part rfl _ t (n := t.val - 2) (by simp; omega) (by omega)) fun s2 h2 =>
    spec_bind (certified_spec C ha kid s2 cert) fun r2 g2 => ?_
  rw [h2] at g2
  refine try_then g2 residual_err fun u w _ hu => ?_
  refine spec_bind (slice_part rfl t e (n := storeLen y.ρ) (by omega) (by omega)) fun s3 h3 =>
    spec_bind (run_tag kid _ (by omega) s3) fun tg htg => ?_
  simp only [whole_index, bind_tc_ok]
  step as ⟨i7, h7⟩
  refine spec_bind (slice_part rfl e i7 (n := 32) h7 (by omega)) fun s5 g5 => spec_bind (same_bytes (arr_bytes htg) g5) fun f hf =>
    gate' (by rw [hf, h3, ei, he, hz, eq_comm]) rfl fun _ => ?_
  refine spec_bind (slice_part rfl t e (n := storeLen y.ρ) (by omega) (by omega)) fun s6 h6 => ?_
  exact spec_mono (store_load C hu.1 kid _ s6) fun r hr => by rwa [h6, ei] at hr
omit [rime_earned.Ext] in
theorem loads_all : Loads := fun _ C =>
  ⟨fun s => spec_mono (dealer_key_spec C s) fun _ h => gives_mono h fun _ _ _ c => c.1, enrol_spec C,
    fun _ _ use serial keys h hk => by cases use <;> exact describe_spec h _ serial keys hk, did_spec,
    dealt_load C, dealt_group C, run_load C, run_group C⟩
end Refine.RimeEarned.Groups
