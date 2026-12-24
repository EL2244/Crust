import Refine.MoulinUnaided.Proof.Engine.Expand
import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Engine.Params
/-! # src/crs.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable [X : Ext] {H : Calls} {c : crs.Crs} {seed : Option (Std.Array U8 64#usize)}

/-- The string holds the matrix of this number under this seed. -/
def HasKey (c : crs.Crs) (seed : Option (Std.Array U8 64#usize)) (n : ℕ) : Prop := ∃ k ∈ c.keys.val, k.seed = seed ∧ k.number.val = n
theorem crs_names : ∀ s ∈ ["ka", "ca", "cb", "cm", "ae", "w", "ct"], bytes (Rust.toStr s).val = ascii s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h <;> subst h <;> rw [toStr_bytes _ (by decide)] <;> decide
theorem expand_one (hH : Serves H) (m : Modulus) {s : String} (hs : bytes (Rust.toStr s).val = ascii s) (k : Usize) (hk : k.val < 2 ^ 16) :
    crs.expand m ring.N (Rust.toStr s) none k 1#usize 1#usize ⦃ r => Residues r m 16384 (co (crsElem H m 1 s none k 0)) ⦄ := by
  refine spec_mono (expand_spec hH hs m ring.N none k 1#usize 1#usize (by rw [n_val]; decide) ⟨by decide, hk⟩ (by decide)) fun r hr => ?_
  rw [n_val] at hr
  refine Residues.eq (n := 16384) hr fun i hi => ?_
  have := coefs_elem (.inl rfl : Stride 1) (filledIn m (16384 / 1) (source H s none k 0)) i
  rw [coefs, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, one_mul] at this
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  exact this.symm
theorem expand_rows (hH : Serves H) {s : String} (hs : bytes (Rust.toStr s).val = ascii s) (seed) (a R : Usize)
    (h : 0 < R.val ∧ R.val ≤ 32 ∧ a.val + R.val ≤ 2 ^ 16) :
    crs.expand .Q3 ring.ESCROW (Rust.toStr s) seed a R engine.params.RANK ⦃ r => Residues r .Q3 (1024 * R.val * 6)
      (coefs 16 fun n => crsElem H .Q3 16 s (seed.map (bytes ·.val)) (a + n / 6) (n % 6)) ⦄ := by
  have e : ring.ESCROW.val = 1024 := by unfold ring.ESCROW; rfl
  have six : engine.params.RANK.val = 6 := by unfold engine.params.RANK; rfl
  refine spec_mono (expand_spec hH hs .Q3 ring.ESCROW seed a R engine.params.RANK (by rw [e]; decide) ⟨h.1, h.2.2⟩ (by rw [six]; omega)) fun r hr => ?_
  rw [e, six] at hr
  refine Residues.eq hr fun i _ => ?_
  have lt : i % 1024 < 1024 := Nat.mod_lt _ (by decide)
  have := coefs_elem (.inr (.inl rfl) : Stride 16) (filledIn .Q3 (16384 / 16) (source H s (seed.map (bytes ·.val)) (a + i / 1024 / 6) (i / 1024 % 6))) (i % 1024)
  rw [coefs, show i % 1024 / (16384 / 16) = 0 from Nat.div_eq_of_lt lt, show i % 1024 % (16384 / 16) = i % 1024 from Nat.mod_eq_of_lt lt] at this
  exact this.symm
theorem find_spec (c : crs.Crs) (seed) (n : U16) : c.find seed n ⦃ r => r.val ≤ c.keys.val.length ∧
    (∀ k ∈ c.keys.val[r.val]?, k.seed = seed ∧ k.number = n) ∧ (HasKey c seed n → r.val < c.keys.val.length) ⦄ := by
  unfold crs.Crs.find crs.Crs.find_loop
  refine index_loop _ (fun i (r : Usize) => r.val ≤ c.keys.val.length ∧ (∀ k ∈ c.keys.val[r.val]?, k.seed = seed ∧ k.number = n) ∧
    ∀ j < i, ∀ k ∈ c.keys.val[j]?, k.seed = seed → k.number = n → r.val < c.keys.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    replace hi : i.val < c.keys.val.length := by simpa using hi
    have keep (no : ¬ (c.keys.val[i.val].seed = seed ∧ c.keys.val[i.val].number = n)) : ∀ j < i.val + 1, ∀ k ∈ c.keys.val[j]?,
        k.seed = seed → k.number = n → r.val < c.keys.val.length := fun j hj k hk a b => by
      by_cases z : j = i.val
      · rw [z, List.getElem?_eq_getElem hi, Option.mem_some_iff] at hk; exact absurd (hk ▸ ⟨a, b⟩) no
      · exact h3 j (by omega) k hk a b
    simp only [crs.Crs.find_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    by_cases z : k.number = n
    swap
    · rw [if_neg z]; exact spec.ret ⟨r, rfl, h1, h2, keep fun x => z (ek ▸ x.2)⟩
    rw [if_pos z]
    step as ⟨k', ek'⟩
    refine spec_bind (show _ ⦃ (b : Bool) => b = true ↔ k'.seed = seed ⦄ from ?_) fun b hb => ?_
    · rcases k'.seed with _ | x <;> rcases seed with _ | y <;>
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq]
    cases b
    · exact spec.ret ⟨r, rfl, h1, h2, keep fun x => Bool.false_ne_true (hb.2 (ek' ▸ x.1))⟩
    · refine spec.ret ⟨i, rfl, hi.le, fun x hx => ?_, fun _ _ _ _ _ _ => hi⟩
      rw [List.getElem?_eq_getElem hi, Option.mem_some_iff] at hx
      exact hx ▸ ⟨ek' ▸ hb.1 rfl, ek ▸ z⟩
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [crs.Crs.find_loop.body, e, bind_tc_ok]
    refine spec.ret ⟨r, rfl, h1, h2, fun ⟨k, hk, a, b⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    exact h3 j (by simpa using hj) _ (List.getElem?_eq_getElem hj) a (UScalar.eq_of_val_eq b)
theorem found {n : U16} {r : Usize} (h : ∀ k ∈ c.keys.val[r.val]?, k.seed = seed ∧ k.number = n) (lt : r.val < c.keys.val.length) :
    HasKey c seed n := let ⟨a, b⟩ := h _ (List.getElem?_eq_getElem lt); ⟨_, List.getElem_mem lt, a, congrArg _ b⟩
theorem holds_iff (c : crs.Crs) (seed) (l : Slice U8) {L} {n : Usize} (hn : layout.Layout.impl.ciphertexts L = ok n) :
    c.holds seed l L ⦃ b => b = true ↔ n.val ≤ c.a.val.length ∧ ∀ x ∈ l.val, HasKey c seed x.val ⦄ := by
  unfold crs.Crs.holds crs.Crs.holds_loop
  rw [hn, bind_tc_ok]
  refine index_loop _ (fun i (b : Bool) => b = true ↔ n.val ≤ c.a.val.length ∧ ∀ x ∈ l.val.take i, HasKey c seed x.val) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' b hi e h
    replace hi : i.val < l.val.length := by simpa using hi
    simp only [crs.Crs.holds_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨x, ex⟩
    have cast : (UScalar.cast .U16 x).val = x.val := by scalar_tac
    refine spec_bind (find_spec c seed _) fun r ⟨_, h2, h3⟩ => spec.ret ⟨_, rfl, ?_⟩
    have : (r < alloc.vec.Vec.len c.keys) ↔ HasKey c seed x.val :=
      ⟨fun z => cast ▸ found h2 (by scalar_tac), fun z => by have := h3 (cast ▸ z); scalar_tac⟩
    rw [Bool.and_eq_true, h, decide_eq_true_eq, this, List.take_succ_eq_append_getElem hi, ← ex]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
  · intro it it' b e h
    simp only [crs.Crs.holds_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨b, rfl, by simpa using h⟩
theorem expand_keys_spec (hH : Serves H) (h : Expanded H c) (n : U16) (hn : 1 ≤ n.val ∧ n.val ≤ 128) (room : c.keys.val.length < Usize.max) :
    c.expand_keys seed n ⦃ d => Expanded H d ∧ d.a = c.a ∧ c.keys.val <+: d.keys.val ∧ d.keys.val.length ≤ c.keys.val.length + 1 ∧
      HasKey d seed n ⦄ := by
  unfold crs.Crs.expand_keys
  refine spec_bind (find_spec c seed n) fun r ⟨h1, h2, _⟩ => ?_
  by_cases z : r = alloc.vec.Vec.len c.keys
  swap
  · simp only [if_neg z]; exact spec.ret ⟨h, rfl, List.prefix_rfl, by omega, found h2 (by scalar_tac)⟩
  simp only [if_pos z, Std.lift, bind_tc_ok, counts.1]
  have cast : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  refine spec_bind (Usize.sub_spec (by scalar_tac)) fun i hi => spec_bind (Usize.mul_spec (by scalar_tac)) fun a ha => ?_
  replace ha : a.val = 32 * (n.val - 1) := by have := hi.1; scalar_tac
  refine spec_bind (expand_rows hH (crs_names "w" (by simp)) seed a 32#usize (by simp; omega)) fun r hr => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ room) fun v ev => spec.ret ⟨{ h with keys := fun k hk => ?_ }, rfl,
    ev ▸ List.prefix_append _ _, by simp [ev], _, ev ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
  rcases List.mem_append.1 (ev ▸ hk) with x | x
  · exact h.keys k x
  · rw [List.mem_singleton.1 x, ← ha]; exact hr
theorem expand_cts_spec (hH : Serves H) (h : Expanded H c) {L} {n : Usize} (hn : layout.Layout.impl.ciphertexts L = ok n) (few : n.val ≤ 656) :
    c.expand_ciphertexts L ⦃ d => Expanded H d ∧ d.keys = c.keys ∧ n.val ≤ d.a.val.length ⦄ := by
  unfold crs.Crs.expand_ciphertexts crs.Crs.expand_ciphertexts_loop
  rw [hn, bind_tc_ok]
  let I (k : ℕ) (v : alloc.vec.Vec ring.residues.Residues) : Prop := v.val.length = k ∧
    ∀ j, ∀ r ∈ v.val[j]?, Residues r .Q1 16384 (co (crsElem H .Q1 1 "ct" none j 0))
  refine spec_bind (span_loop stepsSize _ I (fun v => ∃ k, n.val ≤ k ∧ I k v) _ _ _ ⟨by simp, h.a⟩ ?_ ?_)
    fun v ⟨k, le, len, hv⟩ => spec.ret ⟨{ h with a := hv }, rfl, len ▸ le⟩
  · rintro k it it' v - hk e ⟨len, hv⟩
    simp only [crs.Crs.expand_ciphertexts_loop.body, e, bind_tc_ok]
    refine spec_bind (expand_one hH .Q1 (crs_names "ct" (by simp)) k (by omega)) fun r hr => spec_bind (push_val _ _ (by omega))
      fun v' ev => spec.ret (.inl ⟨v', rfl, by simp [ev, len], fun j x hx => ?_⟩)
    rw [ev] at hx
    by_cases z : j < v.val.length
    · exact hv j x (by rwa [List.getElem?_append_left z] at hx)
    · have : j = k.val := by have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
      subst this
      rw [← len, List.getElem?_concat_length, Option.mem_some_iff] at hx
      exact hx ▸ hr
  · intro it it' v e hv
    simp only [crs.Crs.expand_ciphertexts_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨v, rfl, _, le_max_right _ _, hv⟩

theorem strings : Strings := by
  intro H hH
  have s16 : Stride 16 := .inr (.inl rfl)
  refine ⟨?_, fun c h => ⟨fun G P D hP hs => ?_, spec.ret { h with keys := by simp }, fun seed l L n hl hn few room => ?_⟩⟩
  · unfold crs.Crs.new
    have six : engine.params.RANK.val = 6 := by unfold engine.params.RANK; rfl
    refine spec_bind (expand_one hH _ (crs_names "ka" (by simp)) _ (by decide)) fun _ ka =>
      spec_bind (expand_one hH _ (crs_names "ca" (by simp)) _ (by decide)) fun _ ca =>
      spec_bind (expand_one hH _ (crs_names "cb" (by simp)) _ (by decide)) fun _ cb =>
      spec_bind (expand_one hH _ (crs_names "cm" (by simp)) _ (by decide)) fun _ cm =>
      spec_bind (expand_rows hH (crs_names "ae" (by simp)) none _ _ (by rw [six]; decide)) fun _ ae =>
      spec.ret ⟨by simp, ka, ca, cb, cm, ?_, by simp⟩
    simpa only [six, show (0#usize : Usize).val = 0 from rfl, Nat.zero_add, Option.map_none] using ae
  · obtain ⟨n, hn, en⟩ := spec_imp_exists hP.laid.sizes.1
    refine spec_mono (holds_iff c _ _ hn) fun b hb yes => ?_
    obtain ⟨many, keys⟩ := hb.1 yes
    refine ⟨fun k hk => ?_, by simp only [hs, strOf]; exact h.ka, by simp only [hs, strOf]; exact h.ca, by simp only [hs, strOf]; exact h.cb, by simp only [hs, strOf]; exact h.cm,
      Residues.eq h.ae fun i hi => coefs_eq s16 (n := 36) (fun k hk => ?_) hi,
      by simp only [hs, strOf, crsElem]; exact ⟨fun _ _ => in_elem s16 _ _, fun _ _ _ => in_elem s16 _ _⟩, fun i hi x ex => ?_⟩
    · have lt : k.val < c.a.val.length := by have : k.val < D.L.cts := by simpa [Scene.cts] using hk
                                             omega
      exact ⟨_, List.getElem?_eq_getElem lt, by simp only [hs, strOf]; exact h.a k _ (List.getElem?_eq_getElem lt)⟩
    · rw [hs, nth, nth, dif_pos (show k / 6 < 6 by omega), dif_pos (show k % 6 < 6 by omega)]; simp only [strOf]
    · have : x.val ∈ nats P.s.parties.val := by
        rw [hP.parties.1, ex]; exact List.mem_map_of_mem (((signers_facts D).2.2 i).2 hi)
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 this
      have has : HasKey c P.s.seed x.val := ey ▸ keys y (by simpa using hy)
      have cast : (UScalar.cast .U16 x).val = x.val := by scalar_tac
      unfold crs.Crs.escrow
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (find_spec c _ _) fun r ⟨_, h2, h3⟩ => ?_
      have lt := h3 (cast ▸ has)
      obtain ⟨e1, e2⟩ := h2 _ (List.getElem?_eq_getElem lt)
      step as ⟨k, ek⟩
      have := h.keys k (ek ▸ List.getElem_mem lt)
      rw [ek, e1, e2, cast, ex, ← ek] at this
      refine Residues.eq this fun j hj => coefs_eq s16 (n := 192) (fun k hk => ?_) hj
      rw [hs, nth, nth, dif_pos (show k / 6 < 32 by omega), dif_pos (show k % 6 < 6 by omega)]; simp only [strOf]
  · unfold crs.Crs.expand_for crs.Crs.expand_for_loop
    refine spec_bind (expand_cts_spec hH h hn few) fun d ⟨hd, ek, many⟩ => ?_
    refine index_loop _ (fun i (e : crs.Crs) => Expanded H e ∧ n.val ≤ e.a.val.length ∧ e.keys.val.length ≤ c.keys.val.length + i ∧
      ∀ x ∈ l.val.take i, HasKey e seed x.val) _ _ _ _ (by simp) ⟨hd, many, by simp [ek], by simp⟩ ?_ ?_
    · rintro i it it' e hi e' ⟨h1, h2, h3, h4⟩
      replace hi : i.val < l.val.length := by simpa using hi
      simp only [crs.Crs.expand_for_loop.body, e', bind_tc_ok, Std.lift]
      step as ⟨x, ex⟩
      have cast : (UScalar.cast .U16 x).val = x.val := by scalar_tac
      refine spec_bind (expand_keys_spec hH h1 _ (cast ▸ hl x (ex ▸ List.getElem_mem hi)) (by omega)) fun f ⟨f1, f2, f3, f4, f5⟩ =>
        spec.ret ⟨f, rfl, f1, f2 ▸ h2, by omega, fun y hy => ?_⟩
      rw [List.take_succ_eq_append_getElem hi, ← ex] at hy
      rcases List.mem_append.1 hy with z | z
      · obtain ⟨k, hk, a⟩ := h4 y z
        exact ⟨k, f3.subset hk, a⟩
      · rw [List.mem_singleton.1 z, ← cast]; exact f5
    · rintro it it' e e' ⟨h1, h2, -, h4⟩
      simp only [crs.Crs.expand_for_loop.body, e', bind_tc_ok]
      obtain ⟨b, eb, hb⟩ := spec_imp_exists (holds_iff e seed l hn)
      exact spec.ret ⟨e, rfl, h1, by rw [eb, hb.2 ⟨h2, by simpa using h4⟩]⟩
end Refine.MoulinUnaided.Engine
