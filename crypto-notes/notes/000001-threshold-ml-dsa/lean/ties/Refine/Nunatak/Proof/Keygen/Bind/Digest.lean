import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Proof.Keygen.Kem
import Refine.Nunatak.Proof.Keygen.Relay
import Refine.Nunatak.Proof.Keygen.RoundsLate
/-! # The digest of a run, the head of a reply and the tests on them -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)
open nunatak.keygen (Job)

variable {H : Hashes} [nunatak.Ext]
theorem head_len : nunatak.keygen.HEAD = ok 85#usize := by
  unfold nunatak.keygen.HEAD nunatak.keygen.RUN
  obtain ⟨n, e, h⟩ := spec_imp_exists (show (21#usize + 64#usize : Result Usize) ⦃ n => n.val = 85 ⦄ by step*)
  rw [e]; exact congrArg ok (by scalar_tac)
theorem head_spec (a : Usize) {p : Party} (ha : a.val = p) (d : Std.Array U8 64#usize) :
    nunatak.keygen.head a d ⦃ v => bytes v.val = headOf p (bytes d.val) ∧ v.val.length = 85 ⦄ := by
  have big := usize_big
  unfold nunatak.keygen.head
  step as ⟨l, hl⟩
  have : (alloc.vec.Vec.new U8).val.length + l.val.length ≤ Usize.max := by simp [hl]; omega
  step as ⟨v, hv⟩
  have el : bytes l.val = ascii "nunatak/keygen-bound" := by rw [hl]; decide
  have ev : bytes v.val = ascii "nunatak/keygen-bound" := by rw [hv, bytes_append, el]; rfl
  have lv : v.val.length = 20 := by simp [hv, hl]
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  have : w.val.length + s.val.length ≤ Usize.max := by simp [hw, hs, lv]; omega
  step as ⟨z, hz⟩
  refine ⟨?_, by simp [hz, hw, hs, lv]⟩
  rw [hz, bytes_append, hw, bytes_append, ev, hs, headOf]
  refine congrArg₂ (· ++ ·) (congrArg (_ ++ [·]) (Fin.ext ?_)) (by simp)
  have := p.isLt
  change i.val = p.val % 256
  scalar_tac
theorem distinct_spec (keys : Std.Array (alloc.vec.Vec U8) 3#usize) :
    nunatak.keygen.distinct keys ⦃ b => (b = true ↔ Distinct (identityKeys keys)) ⦄ := by
  unfold nunatak.keygen.distinct nunatak.keygen.distinct_loop
  refine index_loop (fun y : Span × Bool => nunatak.keygen.distinct_loop.body keys y.1 y.2)
    (fun k b => b = true ↔ ∀ j < k, (keys.val[j]!).val ≠ [] ∧ (keys.val[j]!).val ≠ (keys.val[(j + 1) % 3]!).val) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro k it it' b hk en hb
    have hk : k.val < 3 := hk
    simp only [nunatak.keygen.distinct_loop.body, en, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨e, he⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v2, hv2⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [bang _ rfl] at hv hv1
    rw [bang _ (show i2.val = (k.val + 1) % 3 by omega)] at hv2
    rw [Nat.forall_lt_succ_right, ← hb, ← hv, ← hv2]
    rw [deref_val, deref_val, bytes_inj, hv1, ← hv] at hs
    simp [he, ← hs]
  · intro it it' b en hb
    simp only [nunatak.keygen.distinct_loop.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hb.trans ⟨fun a => ⟨fun p e => (a p p.isLt).1 (bytes_injective e), fun p r e => ?_⟩, fun a j hj => ⟨fun e => a.1 ⟨j, hj⟩ ?_, fun e => ?_⟩⟩⟩
    · have a₀ := (a 0 (by simp)).2
      have a₁ := (a 1 (by simp)).2
      have a₂ := (a 2 (by simp)).2
      replace e : (keys.val[p.val]!).val = (keys.val[r.val]!).val := bytes_injective e
      fin_cases p <;> fin_cases r
      exacts [rfl, absurd e a₀, absurd e.symm a₂, absurd e.symm a₀, rfl, absurd e a₁, absurd e a₂, absurd e.symm a₁, rfl]
    · exact congrArg bytes e
    · have hj : j < 3 := hj
      have := congrArg Fin.val (a.2 (a₁ := ⟨j, hj⟩) (a₂ := ⟨(j + 1) % 3, by omega⟩) (congrArg bytes e))
      dsimp only at this
      omega
theorem run_digest_spec (R : Runs H) {job} {b : ℕ} (hj : JobByte job (.ofNat 256 b)) (keys heard : Std.Array (alloc.vec.Vec U8) 3#usize)
    (short : ∀ p, (identityKeys keys p).length < 2 ^ 30) (small : ∀ j < 3, (heard.val[j]!).val.length ≤ 4000) :
    nunatak.keygen.run_digest job keys heard ⦃ s =>
      bytes s.val = H.sha (runInput b (identityKeys keys) fun p => bytes (heard.val[p.val]!).val) ⦄ := by
  have big := usize_big
  have short' (j : ℕ) (h : j < 3) : (keys.val[j]!).val.length < 2 ^ 30 := by simpa [identityKeys] using short ⟨j, h⟩
  unfold nunatak.keygen.run_digest
  step as ⟨l, hl⟩
  have : (alloc.vec.Vec.new U8).val.length + l.val.length ≤ Usize.max := by simp [hl]; omega
  step as ⟨v, hv⟩
  have el : bytes l.val = ascii "nunatak/keygen-run" := by rw [hl]; decide
  have ev : bytes v.val = ascii "nunatak/keygen-run" := by rw [hv, bytes_append, el]; rfl
  have lv : v.val.length = 18 := by simp [hv, hl]
  have mid : (match job with
      | .Generate roles => (do let i ← nunatak.Roles.byte roles; alloc.vec.Vec.push v i)
      | .Import => alloc.vec.Vec.push v 0#u8) ⦃ w => bytes w.val = ascii "nunatak/keygen-run" ++ [.ofNat 256 b] ⦄ := by
    rcases hj with ⟨rfl, e⟩ | ⟨roles, ρ, rfl, ⟨a, c, -⟩, e⟩ <;> rw [e]
    · step as ⟨w, hw⟩
      rw [hw, bytes_append, ev]; rfl
    · have := (ρ 0).isLt
      have := (ρ 1).isLt
      simp only [nunatak.Roles.byte, LawfulMonad.bind_assoc, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      rw [hw, bytes_append, ev]
      refine congrArg (_ ++ [·]) (Fin.ext ?_)
      change (UScalar.cast .U8 i1).val = (3 * (ρ 0).val + (ρ 1).val) % 256
      scalar_tac
  step with mid as ⟨w, hw⟩
  have lw : w.val.length = 19 := by rw [← bytes_length, hw, ← ev]; simp [lv]
  have one : nunatak.keygen.run_digest_loop0 ⟨0#usize, 3#usize⟩ keys w ⦃ z => z.val.length ≤ 19 + 3 * (2 ^ 30 + 8) ∧
      bytes z.val = bytes w.val ++ (List.range 3).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val ⦄ := by
    unfold nunatak.keygen.run_digest_loop0
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.run_digest_loop0.body keys y.1 y.2)
      (fun k z => z.val.length ≤ 19 + k * (2 ^ 30 + 8) ∧ bytes z.val = bytes w.val ++
        (List.range k).flatMap fun j => le 8 (keys.val[j]!).val.length ++ bytes (keys.val[j]!).val) _ _ _ _ (by simp)
      (by simp [lw]) ?_ ?_
    · intro k it it' z hk en ⟨lz, hz⟩
      have hk : k.val < 3 := hk
      simp only [nunatak.keygen.run_digest_loop0.body, en, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      have ly := short' _ hk
      rw [← hy] at ly
      step as ⟨n, hn⟩
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 8 := by simp [hs]
      have room : z.val.length + 8 + 2 ^ 30 ≤ 19 + (k.val + 1) * (2 ^ 30 + 8) := by omega
      have top : 19 + (k.val + 1) * (2 ^ 30 + 8) ≤ 2 ^ 32 - 1 := by omega
      have : z.val.length + s.val.length ≤ Usize.max := by omega
      step as ⟨u, hu⟩
      step as ⟨y1, hy1⟩
      rw [bang _ rfl, ← hy] at hy1
      have lu : u.val.length = z.val.length + 8 := by rw [hu, List.length_append, ls]
      have : u.val.length + y1.deref.val.length ≤ Usize.max := by rw [deref_val, hy1]; omega
      step as ⟨t, ht⟩
      refine ⟨_, rfl, by rw [ht, List.length_append, deref_val, hy1]; omega, ?_⟩
      have en : n.val = y.val.length := by scalar_tac
      have ea : bytes a.val = le 8 n.val := by rw [ha]; exact toLE_bytes 8 n.bv
      rw [ht, bytes_append, hu, bytes_append, hz, List.range_succ, List.flatMap_append, deref_val, hy1, hs, Array.val_to_slice, ea,
        en, hy]
      simp
    · intro it it' z en hz
      simp only [nunatak.keygen.run_digest_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hz⟩
  step with one as ⟨z, lz, hz⟩
  have two : nunatak.keygen.run_digest_loop1 ⟨0#usize, 3#usize⟩ heard z ⦃ t =>
      bytes t.val = bytes z.val ++ (List.range 3).flatMap fun j => bytes (heard.val[j]!).val ⦄ := by
    unfold nunatak.keygen.run_digest_loop1
    refine index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.keygen.run_digest_loop1.body heard y.1 y.2)
      (fun k t => t.val.length ≤ z.val.length + 4000 * k ∧
        bytes t.val = bytes z.val ++ (List.range k).flatMap fun j => bytes (heard.val[j]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' t hk en ⟨lt, ht⟩
      have hk : k.val < 3 := hk
      simp only [nunatak.keygen.run_digest_loop1.body, en, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [bang _ rfl] at hy
      have := small _ hk
      rw [← hy] at this
      have : t.val.length + y.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
      step as ⟨u, hu⟩
      exact ⟨_, rfl, by rw [hu, List.length_append, deref_val]; omega,
        by rw [hu, bytes_append, ht, List.range_succ, List.flatMap_append, deref_val, hy]; simp⟩
    · intro it it' t en ht
      simp only [nunatak.keygen.run_digest_loop1.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ht.2⟩
  step with two as ⟨t, ht⟩
  refine spec_mono (R.sha _) fun s hs => ?_
  rw [hs, deref_val, ht, hz, hw, runInput, ← finRange_flatMap, ← finRange_flatMap]
  simp only [identityKeys, bytes_length]
theorem others_spec (a : Usize) {p : Party} (ha : a.val = p) :
    nunatak.keygen.others a ⦃ l h => l.val = lower p ∧ h.val = higher p ⦄ := by
  unfold nunatak.keygen.others
  rw [ha]
  fin_cases p <;> exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem names_spec (y : nunatak.keygen.Bound) {len last} (L : Lengths y.state.job len last) {me p : Party} (hm : y.state.party.val = me)
    (a : Usize) (ha : a.val = p) (n : len 1 p me = p.val * 1568) (x : Slice U8) :
    nunatak.keygen.Bound.names_this_run y a x ⦃ r =>
      Gives r (named p (p.val * 1568) (bytes y.digest.val) (bytes x.val)) fun _ _ => x.val.length = 85 + p.val * 1568 ⦄ := by
  have big := usize_big
  have := p.isLt
  unfold nunatak.keygen.Bound.names_this_run named
  step with L.at ha hm 1#usize as ⟨m, hm'⟩
  replace hm' : m.val = p.val * 1568 := hm'.trans n
  simp only [head_len, bind_tc_ok]
  step as ⟨t, ht⟩
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have lx : x.val.length = 85 + p.val * 1568 := by scalar_tac
  rw [if_neg (by rw [bytes_length]; omega)]
  step as ⟨s, hs, _⟩
  have es : s.val = x.val.take 85 := by rw [hs]; simp [List.slice]
  step with head_spec a ha as ⟨v, hv, _⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  rw [deref_val, hv, es, bytes_take, ← hb1] at hb
  split
  · rw [if_pos (hb.1 ‹_›)]; exact (spec_ok _).2 lx
  · rw [if_neg (mt hb.2 ‹_›)]; exact (spec_ok _).2 rfl

end Refine.Nunatak.Keygen
