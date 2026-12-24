import Gyre.Erasure.Statement
import Gyre.Party.Proof.Formats
/-! # Erasure: what equal digests give -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Gyre.Party
variable {O : Oracles} {Q : List (ℕ × Bytes)} {c d : Committee} {x y : Task}

structure Binding (O : Oracles) (Q : List (ℕ × Bytes)) : Prop where
  long : ∀ k a, (O.digest k a).length = 64
  inj : ∀ {k a a'}, (k, a) ∈ Q → (k, a') ∈ Q → O.digest k a = O.digest k a' → a = a'
  pos : ∀ {a}, (2, a) ∈ Q → O.digest 2 a ≠ zeros 64
theorem mem_all {j : ℕ} : j ∈ c.all ↔ 1 ≤ j ∧ j ≤ c.keys.length := by
  simp only [Committee.all, upTo, List.mem_range'_1]; omega
theorem byte_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : byte a = byte b) : a = b := by
  have := congrArg Fin.val e
  simpa [byte, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
theorem flatten_eq {l m : List Bytes} {n : ℕ} (len : l.length = m.length) (hl : ∀ a ∈ l, a.length = n) (hm : ∀ a ∈ m, a.length = n)
    (e : l.flatten = m.flatten) : l = m := by
  refine List.eq_iff_flatten_eq.2 ⟨e, List.ext_getElem (by simpa using len) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [hl _ (List.getElem_mem _), hm _ (List.getElem_mem _)]
theorem key_mem {j : ℕ} (h : j ∈ c.all) : key c j ∈ c.keys := by
  obtain ⟨a, b⟩ := mem_all.1 h
  rw [key, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
theorem exists_party {k : Bytes} (h : k ∈ c.keys) : ∃ j ∈ c.all, key c j = k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i + 1, mem_all.2 ⟨by omega, by omega⟩, by rw [key, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]⟩
theorem key_inj (v : c.Valid O) {i j : ℕ} (hi : i ∈ c.all) (hj : j ∈ c.all) (e : key c i = key c j) : i = j := by
  obtain ⟨a, b⟩ := mem_all.1 hi; obtain ⟨a', b'⟩ := mem_all.1 hj
  rw [key, key, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  have := (List.Nodup.getElem_inj_iff v.2.2.2.2.2.1).1 e; omega
theorem link_len (v : c.Valid O) {j : ℕ} (h : j ∈ c.all) : (c.linkKey j).length = kemBytes := by
  have := (v.2.2.2.2.2.2.2 j h).2.1
  simp only [Committee.linkKey, List.length_take, this]; simp [kemBytes, sigBytes]

/-- A record of the history. -/
structure Known (O : Oracles) (Q : List (ℕ × Bytes)) (c : Committee) : Prop where
  (valid : c.Valid O) (sized : Sized c) (asked : recordCalls O c ⊆ Q)
/-- Two records that differ in the signatures on link keys at most. -/
structure Alike (c d : Committee) : Prop where
  (f : c.f = d.f) (label : c.label = d.label) (origin : c.origin = d.origin) (parent : c.parent = d.parent) (keys : c.keys = d.keys)
  (link : ∀ j ∈ c.all, c.linkKey j = d.linkKey j)
theorem Alike.all (a : Alike c d) : c.all = d.all := by simp [Committee.all, a.keys]
theorem Alike.key (a : Alike c d) (j : ℕ) : key c j = key d j := by simp [Erasure.key, a.keys]
theorem Alike.fit {honest} (a : Alike c d) (h : Fit honest c) : Fit honest d := by simpa [Fit, ← a.keys, ← a.f] using h
theorem name_len (B : Binding O Q) : (c.name O).length = 64 := B.long ..
theorem Known.pos (B : Binding O Q) (k : Known O Q c) : c.name O ≠ zeros 64 := B.pos (k.asked (by simp [recordCalls]))
theorem Known.alike (B : Binding O Q) (k : Known O Q c) (l : Known O Q d) (e : c.name O = d.name O) : Alike c d := by
  have e2 := B.inj (k.asked (by simp [recordCalls])) (l.asked (by simp [recordCalls])) e
  obtain ⟨p, links⟩ := List.append_inj e2 (by simp [Committee.purpose, B.long])
  have e1 := B.inj (k.asked (by simp [recordCalls])) (l.asked (by simp [recordCalls])) p
  obtain ⟨s1, s2, s3⟩ := k.sized; obtain ⟨t1, t2, t3⟩ := l.sized
  obtain ⟨e1, keys⟩ := List.append_inj e1 (by simp [*])
  obtain ⟨e1, nums⟩ := List.append_inj e1 (by simp [*])
  obtain ⟨e1, parent⟩ := List.append_inj e1 (by simp [*])
  obtain ⟨label, origin⟩ := List.append_inj e1 (by simp [*])
  obtain ⟨a1, a2, a3, a4, -⟩ := k.valid; obtain ⟨b1, b2, b3, b4, -⟩ := l.valid
  simp only [List.cons.injEq, and_true] at nums
  have n := byte_eq (by omega) (by omega) nums.2.2
  have len {c : Committee} (v : c.Valid O) : ∀ a ∈ c.keys, a.length = 2592 := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := exists_party ha; exact (v.2.2.2.2.2.2.2 j hj).1
  have keys := flatten_eq n (len k.valid) (len l.valid) keys
  have all : c.all = d.all := by simp [Committee.all, keys]
  have lk {c : Committee} (v : c.Valid O) : ∀ a ∈ c.all.map c.linkKey, a.length = kemBytes := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha; exact link_len v hj
  have links := flatten_eq (l := c.all.map c.linkKey) (m := d.all.map d.linkKey) (by simp [all]) (lk k.valid) (lk l.valid) links
  rw [← all] at links
  exact ⟨byte_eq (by omega) (by omega) nums.1, label, origin, parent, keys, List.map_inj_left.1 links⟩

/-- A valid move of the history, from the sharing `o` to the record `c`. -/
structure Move (O : Oracles) (Q : List (ℕ × Bytes)) (x : Task) (o : Sharing) (c : Committee) : Prop where
  (valid : x.Valid O) (sized : TaskSized x) (asked : taskCalls O x ⊆ Q) (old : x.sharing = some o) (next : x.target = some c)
theorem Move.who {o} (m : Move O Q x o c) : Known O Q x.who :=
  ⟨m.valid.1, m.sized.1, fun _ h => m.asked (by simp only [taskCalls, List.mem_append, h, true_or])⟩
theorem Move.to {o} (m : Move O Q x o c) : Known O Q c :=
  ⟨(m.valid.2.2.1 c m.next).1, m.sized.2 c m.next, fun _ h => m.asked (by simp only [taskCalls, List.mem_append, m.next, Option.elim_some, h, true_or, or_true])⟩
theorem Move.parent {o} (m : Move O Q x o c) : c.parent = x.who.name O := (m.valid.2.2.1 c m.next).2
theorem Move.origin {o} (m : Move O Q x o c) : c.origin = o.name := m.valid.2.2.2.2.1 c m.next o m.old
theorem keyName_inj (B : Binding O Q) {o p} (m : Move O Q x o c) (n : Move O Q y p d) (e : keyName O o.rho o.t = keyName O p.rho p.t) :
    o.rho = p.rho ∧ o.t = p.t := by
  have ask {x o c} (m : Move O Q x o c) : (4, List.ofFn o.rho ++ pack (List.ofFn o.t)) ∈ Q :=
    m.asked (by simp only [taskCalls, List.mem_append, m.old, Option.elim_some, List.mem_singleton, true_or, or_true])
  obtain ⟨a, b⟩ := List.append_inj (B.inj (ask m) (ask n) e) (by simp only [List.length_ofFn])
  exact ⟨List.ofFn_injective a, List.ofFn_injective (pack_injective (by simp only [List.length_ofFn]) b)⟩
/-- Two moves with one digest have one source, key, form and target. -/
theorem Move.same (B : Binding O Q) {o p} (m : Move O Q x o c) (n : Move O Q y p d) (e : x.name O = y.name O) :
    x.who.name O = y.who.name O ∧ o = p ∧ x.wide = y.wide ∧ c.name O = d.name O := by
  have := B.inj (m.asked (List.mem_append_right _ (List.mem_singleton_self _))) (n.asked (List.mem_append_right _ (List.mem_singleton_self _))) e
  simp only [m.old, n.old, m.next, n.next, Option.elim_some] at this
  have lo : o.name.length = 64 := m.origin ▸ m.to.sized.2.1
  have lp : p.name.length = 64 := n.origin ▸ n.to.sized.2.1
  obtain ⟨e1, next⟩ := List.append_inj this (by simp only [List.length_append, List.length_cons, List.length_nil, name_len B, keyName, B.long, lo, lp])
  obtain ⟨e1, old⟩ := List.append_inj e1 (by simp only [List.length_append, List.length_cons, List.length_nil, name_len B])
  obtain ⟨nums, who⟩ := List.append_inj e1 rfl
  obtain ⟨name, k⟩ := List.append_inj old (by rw [lo, lp])
  obtain ⟨r, t⟩ := keyName_inj B m n k
  simp only [List.cons.injEq, and_true] at nums
  have w := byte_eq (Bool.toNat_le _ |>.trans_lt (by omega)) (Bool.toNat_le _ |>.trans_lt (by omega)) nums.2.2.2
  refine ⟨who, ?_, by revert w; cases x.wide <;> cases y.wide <;> simp, next⟩
  cases o; cases p; cases r; cases t; cases name; rfl
/-- Two moves to one record leave one name under one record. -/
theorem Move.source (B : Binding O Q) {o p} (m : Move O Q x o c) (n : Move O Q y p d) (e : c.name O = d.name O) :
    o.name = p.name ∧ x.who.name O = y.who.name O :=
  have a := m.to.alike B n.to e
  ⟨by rw [← m.origin, a.origin, n.origin], by rw [← m.parent, a.parent, n.parent]⟩
end Gyre.Erasure
