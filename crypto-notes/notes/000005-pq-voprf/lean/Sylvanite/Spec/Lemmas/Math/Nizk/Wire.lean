import Sylvanite.Spec.Math.Nizk.WireOracle
import Sylvanite.Spec.Lemmas.Math.Pack
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Wire
/-!
Parsers of the NIZK proof wire format invert their encoders (`Parses`); under side conditions a word string decodes to
a proof iff it encodes a well-formed one, making the encoding injective.
-/
namespace Sylvanite.Nizk
open Hash

/-- `p` parses exactly the strings `enc a ++ rest`. -/
def Parses {α : Type} (p : Parser α) (enc : α → Option (List Word)) : Prop :=
  ∀ ws a r, p ws = some (a, r) ↔ ∃ s, enc a = some s ∧ ws = s ++ r

theorem Parses.inj {α : Type} {p : Parser α} {enc} (h : Parses p enc) {a a' b}
    (h1 : enc a = some b) (h2 : enc a' = some b) : a = a' := by
  have e1 := (h b a []).2 ⟨b, h1, by simp⟩
  rw [(h b a' []).2 ⟨b, h2, by simp⟩] at e1
  exact (congrArg Prod.fst (Option.some.inj e1)).symm

/-- Transport along a map that is a bijection on encodable values. -/
theorem Parses.map {α β : Type} {p : Parser α} {enc} (h : Parses p enc) (f : α → β)
    {enc' : β → Option (List Word)} (h1 : ∀ a s, enc a = some s → enc' (f a) = some s)
    (h2 : ∀ b s, enc' b = some s → ∃ a, f a = b ∧ enc a = some s) :
    Parses (fun ws => (p ws).map fun o => (f o.1, o.2)) enc' := by
  intro ws b r
  simp only [Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, r'⟩, e, rfl, rfl⟩
    obtain ⟨s, e1, e2⟩ := (h _ _ _).1 e
    exact ⟨s, h1 a s e1, e2⟩
  · rintro ⟨s, e1, e2⟩
    obtain ⟨a, rfl, e3⟩ := h2 b s e1
    exact ⟨(a, r), (h _ _ _).2 ⟨s, e3, e2⟩, rfl, rfl⟩

theorem toNat_words {v : List ℕ} (h : ∀ y ∈ v, y < 2 ^ 64) : (words v).map BitVec.toNat = v := by
  rw [words, List.map_map]
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun y hy => Nat.mod_eq_of_lt (h y hy)

theorem words_toNat (ws : List Word) : words (ws.map BitVec.toNat) = ws := by
  simp [words, Function.comp_def]

open Classical in
theorem parses_section (bits n bound : ℕ) : Parses (section_ bits n bound) fun v =>
    if v.length = n ∧ ∀ y ∈ v, y < bound ∧ y < 2 ^ bits then some (words (pack bits v))
    else none := by
  intro ws v r
  simp only [section_, Option.map_eq_some_iff, Prod.mk.injEq, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨_, e, rfl, rfl⟩
    obtain ⟨e1, e2⟩ := pack_of_unpack (fun y hy => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy; exact w.isLt) e
    exact ⟨_, ⟨e2, rfl⟩, by rw [e1, words_toNat, List.take_append_drop]⟩
  · rintro ⟨_, ⟨⟨rfl, h⟩, rfl⟩, rfl⟩
    have hl : (words (pack bits v)).length = packedWords bits v.length := by simp [words]
    refine ⟨v, ?_, rfl, List.drop_left' hl⟩
    rw [List.take_left' hl, toNat_words fun _ => pack_lt]
    exact unpack_pack (fun y hy => (h y hy).2) fun y hy => (h y hy).1

variable {q bits : ℕ}

theorem parses_secF [NeZero q] (hq : q ≤ 2 ^ bits) (n : ℕ) :
    Parses (secF q bits n) fun x => some (packF bits (List.ofFn x)) := by
  refine (parses_section bits n q).map _ (fun v s h => ?_) fun x s h => ?_
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    simp only [packF]
    congr 3
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [Sampler.toVec, h2, ZMod.val_natCast, Nat.mod_eq_of_lt (h _ (List.getElem_mem h2)).1]
  · refine ⟨(List.ofFn x).map ZMod.val, ?_, ?_⟩
    · funext i; simp [Sampler.toVec]
    · refine (if_pos ⟨by simp, fun y hy => ?_⟩).trans h
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨ZMod.val_lt a, (ZMod.val_lt a).trans_le hq⟩

theorem parses_secM [NeZero q] (hq : q ≤ 2 ^ bits) (a b : ℕ) :
    Parses (secM q bits a b) fun M => some (packF bits (rowMajor M)) := by
  refine (parses_secF hq (a * b)).map (fun v i j => v (finProdFinEquiv (i, j)))
    (fun v s h => ?_) fun M s h => ⟨_, ?_, h⟩
  · simpa only [rowMajor, Prod.mk.eta, Equiv.apply_symm_apply] using h
  · funext i j; simp

theorem parses_secZ [NeZero q] {zb J : ℕ} (hz : J = 0 ∨ 1 ≤ zb ∧ 2 ^ zb < q) :
    Parses (secZ q zb J) fun z => if Fits zb z then some (packZ zb z) else none := by
  have two : ∀ _ : Fin J, (2 : ℤ) ^ zb = 2 * 2 ^ (zb - 1) ∧ (2 : ℤ) ^ zb < q := fun i => by
    obtain rfl | ⟨h1, h2⟩ := hz
    · exact i.elim0
    · exact ⟨by rw [← pow_succ', Nat.sub_add_cancel h1], by exact_mod_cast h2⟩
  refine (parses_section zb J (2 ^ zb)).map
    (fun (v : List ℕ) (i : Fin J) => ((((v.getD i 0 : ℕ) : ℤ) - 2 ^ (zb - 1) : ℤ) : ZMod q))
    (fun v s h => ?_) fun z s h => ?_
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    have lt : ∀ i : Fin v.length, ((v.getD i 0 : ℕ) : ℤ) < 2 ^ zb := fun i => by
      rw [List.getD_eq_getElem _ _ i.2]; exact_mod_cast (h _ (List.getElem_mem i.2)).1
    have val : ∀ i : Fin v.length,
        ((((v.getD i 0 : ℕ) : ℤ) - 2 ^ (zb - 1) : ℤ) : ZMod q).valMinAbs =
          ((v.getD i 0 : ℕ) : ℤ) - 2 ^ (zb - 1) := fun i => by
      rw [ZMod.valMinAbs_spec]
      have := two i; have := lt i
      exact ⟨rfl, by omega, by omega⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [val]; have := two i; have := lt i; omega
    · simp only [packZ, val]
      congr 2
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
    obtain ⟨hf, rfl⟩ := h
    refine ⟨List.ofFn fun i => ((z i).valMinAbs + 2 ^ (zb - 1)).toNat, ?_, ⟨by simp, ?_⟩, rfl⟩
    · funext i
      have := (hf i).1
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Int.toNat_of_nonneg (by simpa using by omega)]
      simp
    · intro y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      have := two i; have := hf i
      have : (((z i).valMinAbs + 2 ^ (zb - 1)).toNat : ℤ) < 2 ^ zb := by omega
      exact ⟨by exact_mod_cast this, by exact_mod_cast this⟩

theorem parses_decZ [NeZero q] {zb₀ zb₁ J₀ J₁ : ℕ} (h₀ : J₀ = 0 ∨ 1 ≤ zb₀ ∧ 2 ^ zb₀ < q)
    (h₁ : J₁ = 0 ∨ 1 ≤ zb₁ ∧ 2 ^ zb₁ < q) :
    Parses (decZ q (J₀ := J₀) (J₁ := J₁) zb₀ zb₁) (encZ zb₀ zb₁) := by
  intro ws z r
  simp only [decZ, encZ, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
    parses_secZ h₀ _ _ _, parses_secZ h₁ _ _ _, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, ⟨_, ⟨fa, rfl⟩, rfl⟩, b, _, ⟨_, ⟨fb, rfl⟩, rfl⟩, rfl, rfl⟩
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨_, ⟨⟨fa, fb⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨⟨fa, fb⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨_, ⟨fa, rfl⟩, List.append_assoc ..⟩, _, _, ⟨_, ⟨fb, rfl⟩, rfl⟩,
      Fin.append_castAdd_natAdd, rfl⟩

theorem flatMap_ofFn {α : Type} {a b : ℕ} (M : Fin a → Fin b → α) :
    ((List.ofFn M).flatMap List.ofFn) = rowMajor M := by
  rw [rowMajor, List.ofFn_mul, List.flatMap_def, List.map_ofFn]
  congr 2; funext i; simp only [Function.comp]
  congr 1; funext j
  have : (⟨i * b + j, by nlinarith [i.2, j.2]⟩ : Fin (a * b)) = finProdFinEquiv (i, j) :=
    Fin.ext (by simp [mul_comm, add_comm])
  rw [this, Equiv.symm_apply_apply]

theorem parses_parts [NeZero q] (hq : q ≤ 2 ^ bits) (l : ℕ) {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) :
    Parses (decParts (q := q) bits l ix) fun ps =>
      if ps.length = l then some (encParts bits ix ps) else none := by
  have key : ∀ M : Fin l → Fin n → ZMod q,
      encParts bits ix (List.ofFn fun i r => M i (ix r)) = packF bits (rowMajor M) := fun M => by
    rw [encParts, ← flatMap_ofFn]
    simp [List.flatMap_def, List.map_ofFn, Function.comp_def]
  refine (parses_secM hq l n).map (fun M => List.ofFn fun i r => M i (ix r))
    (fun M s h => by simpa [key] using h) fun ps s h => ?_
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  have e : (List.ofFn fun (i : Fin ps.length) r => ps[i] (ix.symm (ix r))) = ps := by simp
  exact ⟨fun i j => ps[i] (ix.symm j), e, by rw [← key, e]⟩

theorem encLeaf_inj [NeZero q] (hq : q ≤ 2 ^ bits) {ι : Type} {n η : ℕ} (ix : ι ≃ Fin n) :
    Function.Injective (encLeaf (q := q) (η := η) bits ix) := by
  intro a b h
  simp only [encLeaf, ← List.ofFn_fin_append] at h
  have := (parses_secF hq _).inj rfl (congrArg some h.symm)
  refine Prod.ext (funext fun r => ?_) (funext fun j => ?_)
  · simpa using congrFun this (Fin.castAdd _ (ix r))
  · simpa using congrFun this (Fin.natAdd _ j)

variable [Fact q.Prime] {zb₀ zb₁ J₀ J₁ : ℕ}

theorem TailA.parses_msg {K : Type} [Field K] [Algebra (ZMod q) K] {e d η : ℕ}
    (basis : Module.Basis (Fin e) (ZMod q) K) (μ : ℕ) (hq : q ≤ 2 ^ bits)
    (h₀ : J₀ = 0 ∨ 1 ≤ zb₀ ∧ 2 ^ zb₀ < q) (h₁ : J₁ = 0 ∨ 1 ≤ zb₁ ∧ 2 ^ zb₁ < q) (i : ℕ) :
    Parses (TailA.decMsg (d := d) (η := η) (J₀ := J₀) (J₁ := J₁) basis bits μ zb₀ zb₁ i)
      (TailA.encMsg basis bits μ zb₀ zb₁ i) := by
  unfold TailA.decMsg
  split_ifs with c0 c1 c2 c3
  · refine (parses_secM hq _ _).map Msg.c (fun a s h => by simpa [encMsg, c0] using h) ?_
    rintro (a | a | a | a) s h <;> simp [encMsg, c0] at h ⊢ <;> first | exact h | omega
  · refine (parses_decZ h₀ h₁).map Msg.z (fun a s h => by simpa [encMsg, c1] using h) ?_
    rintro (a | a | a | a) s h <;> simp [encMsg, c1] at h ⊢ <;> first | exact h | omega
  · have c : 2 ≤ i ∧ i < 2 + μ := ⟨by omega, c2⟩
    refine (parses_secF hq (e + e)).map (fun v => Msg.s
      (basis.equivFun.symm fun t => v (Fin.castAdd _ t),
        basis.equivFun.symm fun t => v (Fin.natAdd _ t))) (fun v s h => ?_) ?_
    · simp only [encMsg, if_pos c, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
        ← List.ofFn_fin_append, Fin.append_castAdd_natAdd]
      exact h
    · rintro (a | a | a | a) s h <;> simp only [encMsg, if_neg c0, if_neg c1, if_pos c,
        if_neg c2.ne, reduceCtorEq] at h
      refine ⟨Fin.append (basis.equivFun a.1) (basis.equivFun a.2), ?_, ?_⟩
      · simp only [Fin.append_left, Fin.append_right, LinearEquiv.symm_apply_apply]
      · rw [List.ofFn_fin_append]; exact h
  · refine (parses_secM hq _ _).map (fun M => Msg.v fun j => basis.equivFun.symm (M · j))
      (fun M s h => ?_) ?_
    · simp only [encMsg, if_pos c3, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      exact h
    · rintro (a | a | a | a) s h <;> simp only [encMsg, if_neg c0, if_neg c1, if_pos c3,
        c2, and_false, if_false, reduceCtorEq] at h
      refine ⟨fun t j => basis.equivFun (a j) t, ?_, h⟩
      simp only [LinearEquiv.symm_apply_apply]
  · rintro ws (a | a | a | a) r <;> simp [encMsg, c0, c1, c2, c3]

theorem TailB.parses_msg {d η ρ dq : ℕ} (hq : q ≤ 2 ^ bits)
    (h₀ : J₀ = 0 ∨ 1 ≤ zb₀ ∧ 2 ^ zb₀ < q) (h₁ : J₁ = 0 ∨ 1 ≤ zb₁ ∧ 2 ^ zb₁ < q) (i : ℕ) :
    Parses (TailB.decMsg (q := q) (d := d) (η := η) (J₀ := J₀) (J₁ := J₁) (ρ := ρ) (dq := dq)
      bits zb₀ zb₁ i) (TailB.encMsg bits zb₀ zb₁ i) := by
  unfold TailB.decMsg
  split_ifs with c0 c1 c2
  · refine (parses_secM hq _ _).map Msg.c (fun a s h => by simpa [encMsg, c0] using h) ?_
    rintro (a | a | a) s h <;> simp [encMsg, c0] at h ⊢ <;> exact h
  · refine (parses_decZ h₀ h₁).map Msg.z (fun a s h => by simpa [encMsg, c1] using h) ?_
    rintro (a | a | a) s h <;> simp [encMsg, c1] at h ⊢ <;> exact h
  · refine (parses_secM hq _ _).map Msg.q (fun a s h => by simpa [encMsg, c2] using h) ?_
    rintro (a | a | a) s h <;> simp [encMsg, c2] at h ⊢ <;> exact h
  · rintro ws (a | a | a) r <;> simp [encMsg, c0, c1, c2]

namespace Codec
variable {St Msg Leaf Part : Type}

/-- The parsers of a layout match its encoders; `l` columns are opened. -/
structure Ok (c : Codec St Msg Leaf Part) (l : ℕ) : Prop where
  inj : c.toWire.Inj
  msg : ∀ i, Parses (c.decMsg i) (c.msg i)
  parts : Parses c.decParts fun ps => if ps.length = l then some (c.encParts ps) else none

/-- The proofs that have an encoding. -/
structure Wf (c : Codec St Msg Leaf Part) (l : ℕ) (π : Proof Msg Part Digest) : Prop where
  len : π.msgs.length = c.n
  msg : ∀ i m, π.msgs[i]? = some m → (c.msg i m).isSome
  nonce : π.nonce < 2 ^ 32
  parts : π.parts.length = l

variable {c : Codec St Msg Leaf Part} {l : ℕ}

theorem Ok.decMsgs (h : c.Ok l) (i r ws ms rest) : c.decMsgs i r ws = some (ms, rest) ↔
    ms.length = r ∧ (∀ j m, ms[j]? = some m → (c.msg (i + j) m).isSome) ∧
      ws = c.encMsgs i ms ++ rest := by
  induction r generalizing i ws ms with
  | zero =>
    simp only [Codec.decMsgs, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    exact ⟨fun ⟨a, b⟩ => by subst a b; simp [encMsgs], fun ⟨a, _, b⟩ => by
      subst a b; simp⟩
  | succ r ih =>
    simp only [Codec.decMsgs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq, h.msg i _ _ _]
    constructor
    · rintro ⟨m, _, ⟨s, hs, rfl⟩, ms, _, e, rfl, rfl⟩
      obtain ⟨e1, e2, rfl⟩ := (ih _ _ _).1 e
      refine ⟨by simp [e1], fun j m' hj => ?_, by simp [encMsgs, hs]⟩
      rcases j with _ | j
      · simp at hj; simp [← hj, hs]
      · simpa [Nat.add_assoc, Nat.add_comm 1] using e2 j m' (by simpa using hj)
    · rintro ⟨e1, e2, rfl⟩
      rcases ms with _ | ⟨m, ms⟩
      · simp at e1
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (e2 0 m rfl)
      refine ⟨m, _, ⟨s, hs, by rw [encMsgs, show c.msg i m = some s from hs]; simp⟩, ms, rest,
        (ih _ _ _).2 ⟨by simpa using e1, fun j m' hj => ?_, rfl⟩, rfl, rfl⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using e2 (j + 1) m' (by simpa using hj)

theorem flatMap_digests {ws : List Word} (h : ws.length % num(digestWords) = 0) :
    (digests ws).flatMap List.ofFn = ws := by
  induction hn : ws.length / num(digestWords) generalizing ws with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : ws.length = 0)]; rfl
  | succ n ih =>
    have e : ws = List.ofFn (fun i : Fin num(digestWords) => ws.getD i 0) ++ ws.drop num(digestWords) := by
      conv_lhs => rw [← List.take_append_drop num(digestWords) ws]
      congr 1
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      have : i < ws.length := by simp at h1; omega
      simp only [List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem _ _ this]
    rw [e, digests_cons, List.flatMap_cons, ih (by simp; omega) (by simp; omega)]

/-- A word string parses to `π` exactly if `π` is well formed and the string is its encoding. -/
theorem Ok.decProof (h : c.Ok l) (ws π) :
    c.decProof ws = some π ↔ c.Wf l π ∧ ws = c.encProof π := by
  unfold Codec.decProof
  constructor
  · intro e
    split_ifs at e with h6
    obtain ⟨⟨ms, r⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rcases r with _ | ⟨nw, r⟩
    · cases e
    dsimp only at e
    split_ifs at e with hn
    obtain ⟨⟨ps, r'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split_ifs at e with h0
    obtain rfl := Option.some.inj e
    obtain ⟨a1, a2, a3⟩ := (h.decMsgs ..).1 e1
    obtain ⟨s, b1, rfl⟩ := (h.parts ..).1 e2
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at b1
    obtain ⟨b1, rfl⟩ := b1
    refine ⟨⟨a1, by simpa using a2, by simpa using hn, b1⟩, ?_⟩
    simp only [encProof, flatMap_digests h0, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← a3]
    conv_lhs => rw [← List.take_append_drop num(digestWords) ws]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    have : i < ws.length := by simp at h1; omega
    simp only [List.getElem_take, List.getElem_ofFn, List.getD_eq_getElem _ _ this]
  · rintro ⟨w, rfl⟩
    obtain ⟨rt, ms, nonce, ps, sibs⟩ := π
    have hn : (BitVec.ofNat 64 nonce).toNat = nonce :=
      Nat.mod_eq_of_lt (w.nonce.trans (by norm_num))
    have hl : (sibs.flatMap List.ofFn).length % num(digestWords) = 0 := by
      rw [Fips202.length_flatMap_const _ num(digestWords) (fun _ => List.length_ofFn)]; omega
    rw [if_neg (by simp [encProof]), encProof, List.drop_left' List.length_ofFn,
      (h.decMsgs ..).2 ⟨w.len, by simpa using w.msg, rfl⟩]
    simp only [Option.bind_some, hn, if_neg (not_le.2 w.nonce),
      (h.parts _ _ _).2 ⟨_, if_pos w.parts, rfl⟩, if_pos hl, digests_flatMap]
    congr 2; funext i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem Ok.words_eq (h : c.Ok l) {π} (w : c.Wf l π) : c.words π = c.encProof π :=
  if_pos ((h.decProof _ _).2 ⟨w, rfl⟩)

theorem Ok.words_inj [Countable Msg] [Countable Part] (h : c.Ok l) :
    Function.Injective c.words := by
  have ne : ∀ π n, c.decProof (c.encProof π) = some π →
      c.encProof π ≠ List.replicate n (BitVec.allOnes 64) := fun π n e e' => by
    have hn := ((h.decProof _ _).1 e).1.nonce
    have : BitVec.ofNat 64 π.nonce ∈ c.encProof π := by simp [encProof]
    rw [e'] at this
    have := congrArg BitVec.toNat (List.eq_of_mem_replicate this)
    simp at this; omega
  intro a b e
  unfold words at e
  split_ifs at e with ha hb hb
  · rw [e, hb] at ha; exact (Option.some.inj ha).symm
  · exact absurd e (ne _ _ ha)
  · exact absurd e.symm (ne _ _ hb)
  · exact number_inj (Nat.add_left_cancel (List.replicate_left_injective _ e))

end Codec

variable {St : Type} {dom : ℕ} {st : St → Option (List Byte)}

theorem TailA.codec_ok {K : Type} [Field K] [Algebra (ZMod q) K] {m e d η : ℕ}
    (basis : Module.Basis (Fin e) (ZMod q) K) (μ l : ℕ) (hd : dom + 63 < 2 ^ 32)
    (hst : ∀ a a' b, st a = some b → st a' = some b → a = a') (hq : q ≤ 2 ^ bits)
    (h₀ : J₀ = 0 ∨ 1 ≤ zb₀ ∧ 2 ^ zb₀ < q) (h₁ : J₁ = 0 ∨ 1 ≤ zb₁ ∧ 2 ^ zb₁ < q) :
    (TailA.codec (m := m) (d := d) (η := η) (J₀ := J₀) (J₁ := J₁) dom st basis bits μ l
      zb₀ zb₁).Ok l :=
  ⟨⟨hd, hst, fun i _ _ _ => (TailA.parses_msg basis μ hq h₀ h₁ i).inj, encLeaf_inj hq _⟩,
    TailA.parses_msg basis μ hq h₀ h₁, parses_parts hq l _⟩

theorem TailB.codec_ok {m d η ρ nb dq : ℕ} (l : ℕ) (hd : dom + 63 < 2 ^ 32)
    (hst : ∀ a a' b, st a = some b → st a' = some b → a = a') (hq : q ≤ 2 ^ bits)
    (h₀ : J₀ = 0 ∨ 1 ≤ zb₀ ∧ 2 ^ zb₀ < q) (h₁ : J₁ = 0 ∨ 1 ≤ zb₁ ∧ 2 ^ zb₁ < q) :
    (TailB.codec (q := q) (m := m) (d := d) (η := η) (J₀ := J₀) (J₁ := J₁) (ρ := ρ) (nb := nb)
      (dq := dq) dom st bits l zb₀ zb₁).Ok l :=
  ⟨⟨hd, hst, fun i _ _ _ => (TailB.parses_msg hq h₀ h₁ i).inj, encLeaf_inj hq _⟩,
    TailB.parses_msg hq h₀ h₁, parses_parts hq l _⟩

end Sylvanite.Nizk
