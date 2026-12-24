import Sylvanite.TCB.Traces.Decl
import Meta.Decl
import Meta.Instrument
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.Grind
/-! Grinding and the query positions declassify verdicts and the values tried. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Leak hiding Word
open Sampler Impl Impl.Challenge Hash Classical
open Leak.Of.sylvanite_core

/-- A step that the program and its `dec` form share. -/
theorem both {α β γ : Type} {m : Result α} {dk : α → Result γ} {k : α → Result β} {Q : γ → β → Prop}
    (h : m ⦃ a => dk a ⦃ d => k a ⦃ r => Q d r ⦄ ⦄ ⦄) : (m >>= dk) ⦃ d => (m >>= k) ⦃ r => Q d r ⦄ ⦄ := by
  obtain ⟨a, e, h'⟩ := WP.spec_imp_exists h
  simpa only [e, bind_tc_ok] using h'

/-- The verdicts on `s, s + 1, ..`, at most `r` of them, up to the first success. -/
noncomputable def scan (P : ℕ → Prop) : ℕ → ℕ → Words
  | 0, _ => []
  | r + 1, s => if P s then [[1]] else [0] :: scan P r (s + 1)

variable {P : ℕ → Prop}
theorem scan_hit {r s} (hr : 0 < r) (h : P s) : scan P r s = [[1]] := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [scan, if_pos h]
theorem scan_miss {r s r' s'} (hr : r = r' + 1) (hs : s' = s + 1) (h : ¬ P s) : scan P r s = [0] :: scan P r' s' := by
  subst hr hs; rw [scan, if_neg h]
theorem scan_add_miss {a b s} (h : ∀ k < s + a, s ≤ k → ¬ P k) : scan P (a + b) s = scan P a s ++ scan P b (s + a) := by
  induction a generalizing s with
  | zero => simp [scan]
  | succ a ih =>
    have := h s (by omega) le_rfl
    rw [scan_miss (by omega : _ = a + b + 1) rfl this, scan_miss rfl rfl this,
      ih fun k h1 h2 => h k (by omega) (by omega), show s + 1 + a = s + (a + 1) by omega]; rfl
theorem scan_add_hit {a b s n} (h1 : s ≤ n) (h2 : n < s + a) (h : P n) : scan P (a + b) s = scan P a s := by
  induction a generalizing s with
  | zero => omega
  | succ a ih =>
    by_cases c : P s
    · rw [scan_hit (by omega) c, scan_hit (by omega) c]
    · have : s ≠ n := fun e => c (e ▸ h)
      rw [scan_miss (by omega : _ = a + b + 1) rfl c, scan_miss rfl rfl c, ih (by omega) (by omega)]

theorem grind_range_dec (tag : U64) (h : Array U64 num(digestWords)#usize) (m lo : U64) (P : ℕ → Prop)
    (hP : ∀ n w v : U64, v.val = (w &&& m).val → w.bv = hashFn (streamIn tag.bv (digestV h) n.bv 0) 0 →
      (v = 0#u64 ↔ P n.val)) (hlo : lo.val % 4 = 0) (hb : lo.val ≤ 2 ^ 32) :
    transcript.grind_range.dec tag h m lo ⦃ d => d = scan P 512 lo.val ⦄ := by
  unfold transcript.grind_range.dec transcript.GRIND_STEP
  step as ⟨t, ht⟩
  unfold transcript.grind_range_loop.dec
  refine WP.spec_mono (Dec.loop_spec (fun (p : Option U64 × U64) => t.val - p.2.val)
    (fun p => p.2.val ≤ t.val ∧ p.2.val % 4 = 0) (fun p => scan P (t.val - p.2.val) p.2.val) _ _ _ ?_
    ⟨by simp only; omega, hlo⟩) fun d e => by rw [e]; congr 1; simp only; omega
  rintro ⟨r, n⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold transcript.grind_range_loop.body.dec transcript.grind_range_loop.body
  simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq, lift]
  split
  · rename_i hlt
    have hlt : n.val < t.val := hlt
    apply both; step as ⟨n1, hn1⟩
    apply both; step as ⟨n2, hn2⟩
    apply both; step as ⟨n3, hn3⟩
    apply both; step with Xof.block4_spec as ⟨a, ha⟩
    apply both; step as ⟨w, hw⟩
    have hl := w.property
    have key : ∀ l (hl : l < 4), (w.val[l]'(by simpa using hl)).bv = hashFn (streamIn tag.bv (digestV h)
        ([n, n1, n2, n3][l]!).bv 0) 0 := by
      intro l hl
      have := ha l hl 0
      rw [getElem!_pos a.val _ (by simp), getElem!_pos _ l (by simpa using hl)] at this
      subst hw
      refine this.trans ?_
      interval_cases l <;> rfl
    apply both; step as ⟨w0, hw0⟩
    have e0 := hP n w0 _ rfl (hw0 ▸ key 0 (by decide))
    split
    · rename_i c
      simp only [WP.spec_ok, Nat.sub_self, c]
      exact ⟨le_rfl, by omega, by omega, scan_hit (by omega) (e0.1 c)⟩
    rename_i c0
    have s0 := scan_miss (P := P) (r := t.val - n.val) (r' := t.val - n1.val) (by omega) hn1 (mt e0.2 c0)
    apply both; step as ⟨w1, hw1⟩
    have e1 := hP n1 w1 _ rfl (hw1 ▸ key 1 (by decide))
    split
    · rename_i c
      simp only [WP.spec_ok, Nat.sub_self, c, c0]
      exact ⟨le_rfl, by omega, by omega, by rw [s0, scan_hit (by omega) (e1.1 c)]; rfl⟩
    rename_i c1
    have s1 := scan_miss (P := P) (r := t.val - n1.val) (r' := t.val - n2.val) (s' := n2.val) (by omega) (by omega) (mt e1.2 c1)
    apply both; step as ⟨w2, hw2⟩
    have e2 := hP n2 w2 _ rfl (hw2 ▸ key 2 (by decide))
    split
    · rename_i c
      simp only [WP.spec_ok, Nat.sub_self, c, c0, c1]
      exact ⟨le_rfl, by omega, by omega, by rw [s0, s1, scan_hit (by omega) (e2.1 c)]; rfl⟩
    rename_i c2
    have s2 := scan_miss (P := P) (r := t.val - n2.val) (r' := t.val - n3.val) (s' := n3.val) (by omega) (by omega) (mt e2.2 c2)
    apply both; step as ⟨w3, hw3⟩
    have e3 := hP n3 w3 _ rfl (hw3 ▸ key 3 (by decide))
    try simp only [WP.spec_ok]
    split
    · rename_i c
      simp only [WP.spec_ok, Nat.sub_self, c, c0, c1, c2]
      exact ⟨le_rfl, by omega, by omega, by rw [s0, s1, s2, scan_hit (by omega) (e3.1 c)]; rfl⟩
    rename_i c3
    step as ⟨n4, hn4⟩
    have s3 := scan_miss (P := P) (r := t.val - n3.val) (r' := t.val - n4.val) (s' := n4.val) (by omega) (by omega) (mt e3.2 c3)
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [s0, s1, s2, s3]; simp [c0, c1, c2, c3]
  · rename_i hlt
    have hlt : ¬ n.val < t.val := hlt
    simp only [WP.spec_ok, show t.val - n.val = 0 by omega]; rfl

theorem find_dec (job : transcript.Grind) (P : ℕ → Prop)
    (hP : ∀ n w v : U64, v.val = (w &&& job.mask).val →
      w.bv = hashFn (streamIn job.tag.bv (digestV job.h) n.bv 0) 0 → (v = 0#u64 ↔ P n.val))
    (i : Usize) (hi : i.val < 2 ^ 23) :
    transcript.Grind.Insts.Sylvanite_coreParSearchU64.find.dec job i ⦃ d => d = scan P 512 (i.val * 512) ⦄ := by
  unfold transcript.Grind.Insts.Sylvanite_coreParSearchU64.find.dec
  have hc : (UScalar.cast .U64 i).val = i.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp [*])
  have hs : transcript.GRIND_STEP.val = 512 := by unfold transcript.GRIND_STEP; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨lo, hlo⟩
  rw [hc, hs] at hlo
  exact hlo ▸ grind_range_dec job.tag job.h job.mask lo P hP (by omega) (by omega)

theorem grind_dec (tag : U64) (h : Array U64 num(digestWords)#usize) (g : U32) (hg : g.val < 64) :
    transcript.grind.dec tag h g ⦃ d => d = scan (grindOk hashFn tag.bv (digestV h) g.val) (2 ^ 32) 0 ⦄ := by
  unfold transcript.grind.dec
  step as ⟨i, hi, _⟩
  have := one_le_shift g hg
  step as ⟨m, hm⟩
  step with jobs_spec as ⟨n, hn⟩
  generalize hP : grindOk hashFn tag.bv (digestV h) g.val = P
  have key : ∀ n w v : U64, v.val = (w &&& m).val → w.bv = hashFn (streamIn tag.bv (digestV h) n.bv 0) 0 →
      (v = 0#u64 ↔ P n.val) := fun n w v => hP ▸ grindOk_iff tag n h g hg i m w v hi hm
  refine WP.spec_mono (Dec.loop_spec (fun (p : Option U64 × Usize) => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val) (fun p => scan P ((n.val - p.2.val) * 512) (p.2.val * 512)) _ _ _ ?_
    (by simp)) fun d e => by rw [e, hn]; rfl
  rintro ⟨r, j⟩ h1
  dsimp only at h1 ⊢
  unfold par.first_loop.body
  split
  · have hj : j.val < n.val := by scalar_tac
    apply WP.spec_mono (find_dec ⟨tag, h, m⟩ P key j (hn ▸ hj))
    rintro _ rfl
    obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (find_spec ⟨tag, h, m⟩ P key j (hn ▸ hj))
    have e' : transcript.Grind.Insts.Sylvanite_coreParSearchU64.find ⟨tag, h, m⟩ j = .ok o := e
    simp only [e', bind_tc_ok]
    rw [show (n.val - j.val) * 512 = 512 + (n.val - (j.val + 1)) * 512 by omega]
    cases o with
    | none =>
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [scan_add_miss ho, hj1, Nat.add_mul j.val 1, Nat.one_mul]
    | some x =>
      simp only [WP.spec_ok, Nat.sub_self, Nat.zero_mul]
      exact ⟨le_rfl, by omega, (scan_add_hit ho.1 ho.2.1 ho.2.2.1).trans (List.append_nil _).symm⟩
  · have hj : j.val = n.val := by scalar_tac
    simp only [WP.spec_ok, hj, Nat.sub_self, Nat.zero_mul]; rfl

theorem freshL_run (logN : ℕ) (v : List ℕ) (t : ℕ) (s : ℕ → Word) :
    (((freshL logN v t).run s).1.2, ((freshL logN v t).run s).2) =
      (tries (fun w => if low logN w ∈ v then none else some (low logN w)) t).run s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [freshL, tries, run, run]
    split_ifs
    · dsimp only; rw [run_bind', ← ih]; rfl
    · rfl

theorem freshL_step (logN : ℕ) (v : List ℕ) (t : ℕ) (ht : t < 256) (s : ℕ → Word) :
    ((freshL logN v (256 - t)).run s).1.1 = [low logN (s 0)] :: if low logN (s 0) ∈ v then
      ((freshL logN v (256 - (t + 1))).run fun n => s (n + 1)).1.1 else [] := by
  rw [show 256 - t = 256 - (t + 1) + 1 by omega, freshL, run]
  split_ifs
  · rw [run_bind']; rfl
  · rfl

variable {X : Type} {inst : xof.Xof X} (S : XofSpec inst)

omit [Hashing 𝒪] in
theorem fresh_dec (x : X) (logn : U32) (v : alloc.vec.Vec Usize) (hb : logn.val ≤ 32) (hx : S.inv x) :
    transcript.fresh.dec inst x logn v ⦃ d =>
      d = ((freshL logn.val (v.val.map (·.val)) cap).run (S.view x)).1.1 ⦄ := by
  unfold transcript.fresh.dec
  step as ⟨i, hi, _⟩
  have := one_le_shift logn (by omega)
  step as ⟨m, hm⟩
  unfold transcript.fresh_loop.dec
  apply Dec.loop_spec (fun (p : X × Option Usize × Usize) => 256 - p.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.2.val ≤ 256)
    (fun p => ((freshL logn.val (v.val.map (·.val)) (256 - p.2.2.val)).run (S.view p.1)).1.1)
  · rintro ⟨y, r, t⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold transcript.fresh_loop.body.dec transcript.fresh_loop.body
    have ht := tries_val
    split
    · obtain ⟨⟨w, y1⟩, e, hy1, hw, hv⟩ := WP.spec_imp_exists (S.word y h1)
      have hlt : t.val < 256 := by scalar_tac
      have hl := mask_spec logn (by omega) i m w (w &&& m) hi hm rfl
      simp only [e, bind_tc_ok, uncurry_apply_pair, lift, sylvanite_ct.public64, WP.spec_ok]
      generalize w &&& m = u at hl ⊢
      have hcu : (UScalar.cast .Usize u).val = u.val := by
        have h32 : u.val < 2 ^ 32 := by
          rw [hl]
          exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hb)
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        refine lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) ?_)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      generalize UScalar.cast .Usize u = c at hcu
      have hmem : c.val ∈ v.val.map (·.val) ↔ c ∈ v.val := by
        refine ⟨fun h => ?_, fun h => List.mem_map_of_mem h⟩
        obtain ⟨z, hz, e⟩ := List.mem_map.1 h
        rwa [← UScalar.eq_of_val_eq e]
      step as ⟨b, hbb⟩
      rw [freshL_step _ _ _ hlt, ← hw, ← hl, ← hv, ← hcu]
      split
      · rename_i hq
        step as ⟨t1, ht1⟩
        rw [if_pos (hmem.2 (by simpa [hbb] using hq)), ht1]
        exact ⟨hy1, by omega, by omega, rfl⟩
      · rename_i hq
        have hq : c ∉ v.val := by simpa [hbb] using hq
        simp only [WP.spec_ok]
        rw [if_neg (fun h => hq (hmem.1 h)), ht]
        exact ⟨hy1, le_rfl, by omega, rfl⟩
    · have : t.val = 256 := by scalar_tac
      simp only [WP.spec_ok, this]; rfl
  · exact ⟨hx, by simp⟩

theorem positionsL_succ (logN l : ℕ) (v : List ℕ) (s : ℕ → Word) :
    ((positionsL logN (l + 1) v).run s).1 = ((freshL logN v cap).run s).1.1 ++
      (((fresh logN v).run s).1.elim [] fun c =>
        ((positionsL logN l (v.orderedInsert (· ≤ ·) c)).run ((fresh logN v).run s).2).1) := by
  rw [positionsL, run_bind', fresh, ← freshL_run]
  rcases ((freshL logN v cap).run s).1 with ⟨w, _ | c⟩
  · simp [run]
  · dsimp only; rw [run_bind']; rfl

omit [Hashing 𝒪] in
theorem positions_dec (x : X) (logn : U32) (l : Usize) (hb : logn.val ≤ 32) (hx : S.inv x) :
    transcript.positions.dec inst x logn l ⦃ d => d = ((positionsL logn.val l.val []).run (S.view x)).1 ⦄ := by
  unfold transcript.positions.dec transcript.positions_loop.dec
  apply Dec.loop_spec (fun (p : X × alloc.vec.Vec Usize × Bool × Usize) => l.val - p.2.2.2.val)
    (fun p => S.inv p.1 ∧ p.2.1.length ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ l.val ∧
      (p.2.1.val.map (·.val)).Pairwise (· ≤ ·))
    (fun p => ((positionsL logn.val (l.val - p.2.2.2.val) (p.2.1.val.map (·.val))).run (S.view p.1)).1)
  · rintro ⟨y, v, b, i⟩ ⟨h1, h2, h3, hs⟩
    dsimp only at h1 h2 h3 hs ⊢
    unfold transcript.positions_loop.body.dec transcript.positions_loop.body
    split
    · have hlt : i.val < l.val := by scalar_tac
      apply WP.spec_mono (fresh_dec S y logn v hb h1)
      rintro _ rfl
      have hu := fresh_spec S y logn v hb h1
      step with hu as ⟨r, y1, hy1, hn, hr⟩
      rw [show l.val - i.val = l.val - (i.val + 1) + 1 by omega, positionsL_succ, hr]
      cases r with
      | none =>
        simp only [WP.spec_ok, Nat.sub_self]
        exact ⟨hy1, by omega, le_rfl, hs, by omega, rfl⟩
      | some c =>
        dsimp only
        have hi := insert_sorted_spec v c (by scalar_tac) hs (hn c rfl)
        step with hi as ⟨v1, hv1⟩
        step as ⟨i1, hi1⟩
        have hlen := congrArg List.length hv1
        rw [List.orderedInsert_length, List.length_map, List.length_map] at hlen
        refine ⟨hy1, by scalar_tac, by omega, ?_, by omega, ?_⟩
        · rw [hv1]; exact hs.orderedInsert _ _
        · rw [hi1, hv1]; rfl
    · have : i.val = l.val := by scalar_tac
      simp only [WP.spec_ok, this, Nat.sub_self]; rfl
  · exact ⟨hx, by simp, by simp, by simp⟩

theorem queries_dec (tag : U64) (h : Array U64 num(digestWords)#usize) (nonce : U64) (g logn : U32) (l : Usize)
    (hg : g.val < 64) (hn : logn.val ≤ 32) (hlt : nonce.val < 2 ^ 32)
    (ok : low g.val (stream hashFn tag.bv (digestV h) nonce.bv 0) = 0) :
    transcript.queries.dec tag h nonce g logn l ⦃ d => d = [1] ::
      ((positionsL logn.val l.val []).run fun n => stream hashFn tag.bv (digestV h) nonce.bv (n + 1)).1 ⦄ := by
  unfold transcript.queries.dec
  simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq]
  step with Xof.new_spec as ⟨x, hx, hv⟩
  have hw := Xof.streamSpec.word x hx
  step with hw as ⟨w, x1, hx1, hw0, hv1⟩
  step as ⟨t, ht, _⟩
  have ht : t.val = 2 ^ 32 := by rw [ht]; simp [U64.size, U64.numBits]
  rw [if_pos (show nonce < t from (ht ▸ hlt : nonce.val < t.val))]
  step as ⟨i, hi, _⟩
  have := one_le_shift g hg
  step as ⟨m, hm⟩
  step as ⟨v, hv2, _⟩
  have hl := mask_spec g hg i m w v hi hm hv2
  rw [← hv, ← hw0, ← hl] at ok
  have h0 : v = 0#u64 := UScalar.eq_of_val_eq ok
  rw [if_pos h0]
  step with positions_dec Xof.streamSpec x1 logn l hn hx1 as ⟨d, hd⟩
  rw [hd, ← hv, hv1, h0]; rfl

end Sylvanite.LeakCode
