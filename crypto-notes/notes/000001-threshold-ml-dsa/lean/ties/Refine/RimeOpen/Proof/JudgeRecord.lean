import Refine.RimeOpen.Proof.Outcome
import Refine.RimeOpen.Proof.JudgeModel
import Refine.RimeOpen.Proof.JudgeLinks
/-! # judge.rs: the tests on one signer's values -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Sess
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}

/-- What a record holds after Commit: cm, the padded commitments and the list of digests. -/
def Kept (c : judge.Record) (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) : Prop :=
  bytes c.cm.val = v.1.bytes ∧ bytes c.list.val = listBytes v.2.2.1 ∧ Highs c.highs.val v.2.1
/-- A call leaves these fields of the record as they were. -/
def Same (c c' : judge.Record) : Prop := c'.l = c.l ∧ c'.hd = c.hd ∧ c'.tk = c.tk

variable (hX : Computes φ O) (h : Keyed O y g)
include h

omit h X in
theorem listBytes_any (b : Bytes) (hb : b.length = 128 * (ℓ.K + 4)) : ∃ l : Digests ℓ, listBytes l = b := by
  let c (k : Fin (ℓ.K + 4)) : B 128 := fix 128 (b.drop (128 * k.val))
  let f (x : B 128) : Dig × Dig := (fix 64 (B.bytes x), fix 64 ((B.bytes x).drop 64))
  refine ⟨fun k => f (c k), ?_⟩
  have e (x : B 128) : B.bytes (f x).1 ++ B.bytes (f x).2 = B.bytes x := by
    simp only [f]
    rw [bytes_fix _ (by simp), bytes_fix_self ((B.bytes x).drop 64) (by simp), List.take_append_drop]
  have e2 : List.ofFn c = chunks 128 b := by
    apply List.ext_getElem (by simp [chunks_length, hb]) fun k h1 h2 => ?_
    simp only [List.getElem_ofFn]
    have := chunks_get (m := 128) b k (by simpa [chunks_length] using h2)
    rw [List.getElem?_eq_getElem h2] at this
    exact (Option.some.inj this).symm
  have e3 : (List.ofFn fun k => f (c k)) = (List.ofFn c).map f := by simp [List.map_ofFn, Function.comp_def]
  rw [listBytes, e3, List.flatMap_map, ← flatMap_chunks (m := 128) (n := ℓ.K + 4) b hb, ← e2]
  exact congrArg (List.flatMap · _) (funext e)
omit h X in
theorem commit_len (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) :
    (commitBytes v).length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) + 128 * (ℓ.K + 4) + 64 := by
  simp only [commitBytes, List.length_append, length_B, wraps_len, digests_length]
omit h X in
theorem commit_any (hb' : 0 < bits ℓ.t ∧ bits ℓ.t ≤ 25) (b : Bytes) (hb : b.length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) + 128 * (ℓ.K + 4) + 64) :
    ∃ v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig, commitBytes v = b := by
  obtain ⟨x, hx⟩ := wraps_any (K := ℓ.K + 4) hb' ((b.drop 64).take (192 * bits ℓ.t * (ℓ.K + 4))) (by simp [hb]; omega)
  obtain ⟨l, hl⟩ := listBytes_any (ℓ := ℓ) ((b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4))).take (128 * (ℓ.K + 4))) (by simp [hb]; omega)
  refine ⟨(fix 64 (b.take 64), x, l, fix 64 (b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4) + 128 * (ℓ.K + 4)))), ?_⟩
  simp only [commitBytes, hx, hl, bytes_fix _ (by omega : 64 ≤ b.length)]
  have d1 : b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4)) = (b.drop 64).drop (192 * bits ℓ.t * (ℓ.K + 4)) := by rw [List.drop_drop]
  have d2 : b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4) + 128 * (ℓ.K + 4)) =
      (b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4))).drop (128 * (ℓ.K + 4)) := by rw [List.drop_drop]
  rw [d2, bytes_fix_self ((b.drop (64 + 192 * bits ℓ.t * (ℓ.K + 4))).drop (128 * (ℓ.K + 4))) (by simp only [List.length_drop, hb]; omega),
    List.append_assoc, List.append_assoc, List.take_append_drop, d1,
    List.take_append_drop, bytes_fix_self (b.take 64) (by simp only [List.length_take, hb]; omega), List.take_append_drop]

omit h X in
theorem field_wraps_at {t K : ℕ} (hb : bits t ≤ 25) (x : Fin K → Wrap t) (k : Fin K) (i : Fin (6 * 256)) :
    (streamOf (wraps x)).field 0 (bits t) (1536 * k.val + i.val) = (x k i).val := by
  rw [← field_wraps_t hb x k i, show 1536 * k.val + i.val = 8 * (192 * k.val) + i.val by ring, field_shift]
  congr 1; simp only [zero_add]; ring
omit h X in
theorem highs_iff {t : ℕ} {v : List Poly} {w : Index ℓ → Wrap t} : Highs v w ↔ v.length = 6 * (ℓ.K + 4) ∧
    ∀ (m : Index ℓ) (i : Fin (6 * 256)), coef v (1536 * m.val + i.val) = (w m i).val := by
  refine and_congr_right fun hl => ⟨fun a m i => ?_, fun a m p i => ?_⟩
  · obtain ⟨u, e1, e2⟩ := a m ⟨i / 256, by omega⟩ ⟨i % 256, by omega⟩
    have k : finProdFinEquiv ((⟨i / 256, by omega⟩ : Fin 6), (⟨i % 256, by omega⟩ : Fin 256)) = i := by
      ext; simp only [finProdFinEquiv_apply_val]; omega
    rw [k] at e2
    rw [← e2, coef, show (1536 * m.val + i.val) / 256 = 6 * m.val + i.val / 256 by omega,
      show (1536 * m.val + i.val) % 256 = i.val % 256 by omega, List.getElem!_eq_getElem?_getD, show v[6 * m.val + i.val / 256]? = some u from e1]
    rfl
  · have hm : 6 * m.val + p.val < v.length := by rw [hl]; omega
    refine ⟨_, List.getElem?_eq_getElem hm, ?_⟩
    have v1 : (finProdFinEquiv (p, i)).val = i.val + 256 * p.val := rfl
    rw [← a m, coef, v1, show (1536 * m.val + (i.val + 256 * p.val)) / 256 = 6 * m.val + p.val by omega,
      show (1536 * m.val + (i.val + 256 * p.val)) % 256 = i.val by omega, getElem!_pos v _ hm]
    rfl

/-! ## The reader, with any refusal -/
section
omit h X
/-- The reader with the refusal e has read the bytes pre of b. -/
def AtE (e : Abort) (r : pack.Reader) (b : Slice U8) (pre : Bytes) : Prop := r.refusal = e ∧ r.at.val = pre.length ∧ pre <+: bytes b.val
variable {e : Abort} {r : pack.Reader} {b : Slice U8} {pre : Bytes}
theorem AtE.le (a : AtE e r b pre) : r.at.val ≤ b.length := by have := a.2.2.length_le; rw [Rust.bytes_length] at this; exact a.2.1 ▸ this
theorem AtE.next (a : AtE e r b pre) {r' : pack.Reader} {n : ℕ} (h1 : r'.refusal = r.refusal) (h2 : r'.at.val = r.at.val + n)
    (hn : n ≤ b.length - r.at.val) {y : Bytes} (hy : y = ((bytes b.val).drop r.at.val).take n) : AtE e r' b (pre ++ y) ∧ y.length = n := by
  have := a.le
  have l : y.length = n := by rw [hy]; simp only [Slice.length] at hn; simp; omega
  obtain ⟨z, hz⟩ := a.2.2
  refine ⟨⟨h1.trans a.1, by rw [h2, a.2.1, List.length_append, l], ?_⟩, l⟩
  rw [hy, ← hz, a.2.1, List.drop_left]
  exact (List.prefix_append_right_inj _).2 (List.take_prefix ..)
theorem start_e (e : Abort) (b : Slice U8) : pack.Reader.new e ⦃ r => AtE e r b [] ⦄ :=
  spec_mono (reader_new_spec _) fun _ a => ⟨a.2, a.1, List.nil_prefix⟩
theorem take_e (a : AtE e r b pre) (n : Usize) : pack.Reader.take r b n ⦃ z =>
    (∃ v, z.1 = .Ok v ∧ AtE e z.2 b (pre ++ bytes v.val) ∧ v.val.length = n.val) ∨ (z.1 = .Err e ∧ b.val.length < pre.length + n.val) ⦄ := by
  refine spec_mono (reader_take_spec r b n a.le) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  split_ifs at h2 with c
  · obtain ⟨⟨v, e, hv⟩, h3⟩ := h2
    have := a.next h1 h3 c (y := bytes v.val) (by rw [hv, bytes_take, bytes_drop])
    exact .inl ⟨v, e, this.1, by simpa using this.2⟩
  · exact .inr ⟨a.1 ▸ h2.1, by have := a.le; have := a.2.1; simp only [Slice.length] at *; omega⟩
theorem done_e (a : AtE e r b pre) : pack.Reader.done r b ⦃ x =>
    (x = .Ok () ∧ bytes b.val = pre) ∨ (x = .Err e ∧ b.val.length ≠ pre.length) ⦄ := by
  refine spec_mono (reader_done_spec r b) fun x hx => ?_
  split at hx
  · rename_i c
    exact .inl ⟨hx, (a.2.2.eq_of_length (by rw [Rust.bytes_length, ← a.2.1]; exact c)).symm⟩
  · rename_i c
    exact .inr ⟨a.1 ▸ hx, fun e => c (a.2.1.trans e.symm)⟩
theorem blames {α : Type} {c : U16} {n : ℕ} {j : Fin n} (hl : IsParty c j) : Refuses (.Err (.Party c) : Res α) (.party (j.val + 1)) :=
  ⟨_, rfl, congrArg Why.party hl⟩
end

/-- A call leaves these fields of the record as they were. -/
def Still (c c' : judge.Record) : Prop := Same c c' ∧ c'.codes = c.codes ∧ c'.responses = c.responses
include hX in
/-- Commit: the value has the exact lengths, and its list hashes to the handle. -/
theorem record_commit_spec (c : judge.Record) (b : Slice U8) {j : Fin ℓ.n} (hl : IsParty c.l j) :
    judge.Record.commit c y b ⦃ r c' => Still c c' ∧
      ((¬ ∃ v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig, commitBytes v = bytes b.val ∧ hs O (.handle v.2.2.1) = dig c.hd) →
        Refuses r (.party (j.val + 1))) ∧
      ∀ v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig, commitBytes v = bytes b.val → hs O (.handle v.2.2.1) = dig c.hd →
        Gives r (fun n => bytes n.val = v.2.2.2.bytes) ∧ Kept c' v ⦄ := by
  obtain ⟨-, -, -, -, hK, -, -, b1, b2⟩ := line_sizes ℓ h.row.mem
  have big := usize_big
  have wl (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) (e : commitBytes v = bytes b.val) :
      b.val.length = 64 + 192 * bits ℓ.t * (ℓ.K + 4) + 128 * (ℓ.K + 4) + 64 := by
    have := congrArg List.length e; rw [commit_len, Rust.bytes_length] at this; exact this.symm
  have m1 : 192 * bits ℓ.t * (ℓ.K + 4) ≤ 192 * 13 * 129 := Nat.mul_le_mul (by omega) (by omega)
  unfold judge.Record.commit
  refine spec_bind (start_e _ b) fun r0 a0 => spec_bind (nonces_spec h) fun cnt hc => spec_bind (take_e a0 _) ?_
  rintro ⟨_, r1⟩ (⟨v1, rfl, a1, l1⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e => absurd (wl v e) (by simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (part_len_open h.row) fun pl hpl => ?_)
  step as ⟨n2, hn2⟩
  · rw [hpl, hc]; omega
  rw [hpl, hc] at hn2
  refine spec_bind (take_e a1 _) ?_
  rintro ⟨_, r2⟩ (⟨v2, rfl, a2, l2⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e => absurd (wl v e) (by simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (bits_open h.row) fun bt hbt => ?_)
  have k6 := h.row.level.k
  step as ⟨n6, hn6⟩
  rw [k6, hc] at hn6
  refine spec_bind (pack_take_spec v2.deref bt n6 (by omega) (by
    rw [hbt, hn6, Slice.length, deref_val, l2, hn2]; exact le_of_eq (by ring))) fun hi ⟨g1, g2, _⟩ => ?_
  step as ⟨n3, hn3⟩
  refine spec_bind (take_e a2 _) ?_
  rintro ⟨_, r3⟩ (⟨v3, rfl, a3, l3⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e => absurd (wl v e) (by simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (take_e a3 _) ?_)
  rintro ⟨_, r4⟩ (⟨v4, rfl, a4, l4⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e => absurd (wl v e) (by simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  refine try_ok _ _ (spec_bind (done_e a4) ?_)
  rintro _ (⟨rfl, all⟩ | ⟨rfl, no⟩)
  swap
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e => absurd (wl v e) (by simp only [List.length_append, Rust.bytes_length, List.length_nil] at no; scalar_tac)⟩
  have parts (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) (e : commitBytes v = bytes b.val) : bytes v1.val = v.1.bytes ∧
      bytes v2.val = wraps v.2.1 ∧ bytes v3.val = listBytes v.2.2.1 ∧ bytes v4.val = v.2.2.2.bytes := by
    rw [all, commitBytes, List.nil_append] at e
    obtain ⟨e, e4⟩ := List.append_inj' e (by simp [l4])
    obtain ⟨e, e3⟩ := List.append_inj' e (by simp [l3, hn3, hc, digests_length])
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [l1])
    exact ⟨e1.symm, e2.symm, e3.symm, e4.symm⟩
  obtain ⟨v0, e0⟩ := commit_any (ℓ := ℓ) ⟨by omega, by omega⟩ (bytes b.val) (by
    rw [all]; simp only [List.length_append, Rust.bytes_length, List.length_nil, l1, l2, l3, l4, hn2, hn3, hc]; rfl)
  refine try_ok _ _ (spec_bind (handle_spec hX h v3.deref (l := v0.2.2.1) (by rw [deref_val]; exact (parts v0 e0).2.2.1)) fun a ha => ?_)
  have one (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) (e : commitBytes v = bytes b.val) : hs O (.handle v.2.2.1) = dig a := by
    obtain ⟨a', e', ha'⟩ := spec_imp_exists (handle_spec hX h v3.deref (l := v.2.2.1) (by rw [deref_val]; exact (parts v e).2.2.1))
    obtain ⟨a'', e'', ha''⟩ := spec_imp_exists (handle_spec hX h v3.deref (l := v0.2.2.1) (by rw [deref_val]; exact (parts v0 e0).2.2.1))
    rw [ha, ← ha'', ← ha', Result.ok_injective (e'.symm.trans e'')]
  rw [array_eq, bind_tc_ok]
  by_cases c1 : a = c.hd
  · rw [if_pos (decide_eq_true c1)]
    refine (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun no => absurd ⟨v0, e0, c1 ▸ one v0 e0⟩ no, fun v e _ => ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := parts v e
    refine ⟨⟨_, rfl, p4⟩, p1, p3, highs_iff.2 ⟨g1.trans hn6, fun m i => ?_⟩⟩
    rw [g2 _ (by rw [hn6]; omega), deref_val, p2, hbt, field_wraps_at (by omega)]
  · rw [if_neg (by simpa using c1)]
    exact (spec_ok _).2 ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, fun _ => blames hl, fun v e e' =>
      absurd ((Array.eq_iff _ _).2 (dig_inj.2 ((one v e).symm.trans e'))) c1⟩
end Rime.Tie.OpenTie
