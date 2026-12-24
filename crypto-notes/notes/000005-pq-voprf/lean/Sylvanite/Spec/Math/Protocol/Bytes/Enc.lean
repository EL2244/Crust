import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
import Sylvanite.Spec.Bridge
/-! The protocol's typed hash queries as groups of strings. -/
namespace Sylvanite
open Params Hash

/-- A block is its first `a` words and the rest. -/
def blockSplit (a b : ℕ) (h : a + b = 17) : (Unit → Block) ≃ (Fin a → Word) × (Fin b → Word) :=
  (Equiv.funUnique _ _).trans ((Equiv.arrowCongr (finCongr h.symm) (Equiv.refl _)).trans
    (Fin.appendEquiv a b).symm)

def strmSplit (J : Type) (B : ℕ) : (J × Fin B → Block) ≃ (J → Strm B) × Unit :=
  (Equiv.curry _ _ _).trans (Equiv.prodUnique _ _).symm

/-- One spare block, and for each index a block cut after 12 words. -/
def tagSplit (e : ℕ) : (Option (Fin e × Fin 64) → Block) ≃
    (Fin e → Fin 64 → Fin 12 → Word) × (Block × (Fin e × Fin 64 → Fin 5 → Word)) where
  toFun w := (fun b c => (blockSplit 12 5 rfl fun _ => w (some (b, c))).1,
    w none, fun x => (blockSplit 12 5 rfl fun _ => w (some x)).2)
  invFun r
    | none => r.2.1
    | some x => (blockSplit 12 5 rfl).symm (r.1 x.1 x.2, r.2.2 x) ()
  left_inv w := by
    funext o; cases o
    · rfl
    · exact congrFun ((blockSplit 12 5 rfl).symm_apply_apply _) ()
  right_inv r := by
    have e := fun b c => (blockSplit 12 5 rfl).apply_symm_apply (r.1 b c, r.2.2 (b, c))
    ext1
    · funext b c; exact congrArg Prod.fst (e b c)
    · ext1
      · rfl
      · funext x; exact congrArg Prod.snd (e x.1 x.2)

def keySplit (J : Type) (B : ℕ) : (Unit ⊕ J × Fin B → Block) ≃
    (Digest × (J → Strm B)) × (Fin num(17 - digestWords) → Word) where
  toFun w := (((blockSplit num(digestWords) num(17 - digestWords) rfl fun _ => w (.inl ())).1, fun j i => w (.inr (j, i))),
    (blockSplit num(digestWords) num(17 - digestWords) rfl fun _ => w (.inl ())).2)
  invFun r
    | .inl _ => (blockSplit num(digestWords) num(17 - digestWords) rfl).symm (r.1.1, r.2) ()
    | .inr x => r.1.2 x.1 x.2
  left_inv w := by
    funext o; cases o
    · exact congrFun ((blockSplit num(digestWords) num(17 - digestWords) rfl).symm_apply_apply _) ()
    · rfl
  right_inv r := by
    have e := (blockSplit num(digestWords) num(17 - digestWords) rfl).apply_symm_apply (r.1.1, r.2)
    exact Prod.ext (Prod.ext (congrArg Prod.fst e :) rfl) (congrArg Prod.snd e :)

namespace Consts
variable {P : Params} (C : Consts P)

/-- Sizes that the encodings need. -/
structure Fits : Prop where
  id : C.id < 256
  B0 : 0 < C.B
  B : C.B ≤ 2 ^ 64
  n0 : 0 < P.n
  n : P.n * P.n ≤ 2 ^ 64
  G : P.G * 2 ≤ 2 ^ 64
  e : P.e ≤ 1
  kt : P.keyTries ≤ 2 ^ 32
  bt : P.blindTries ≤ 2 ^ 32
  q : P.q ≤ 2 ^ C.qb
  p : P.p ≤ 256 ^ num(fpBytes)
  ct : 8 * P.ctWords < 2 ^ 64
  yz : (P.nMain + P.nGrp) * num(fpBytes) < 2 ^ 64

def keyKind : KeyId P → ℕ × ℕ
  | .inl i => (0x11, i)
  | .inr (.inl b) => (0x12, b)
  | .inr (.inr (.inl _)) => (0x13, 0)
  | .inr (.inr (.inr _)) => (0x87, 0)

def blindKind : BlindId P → ℕ × ℕ
  | .inl _ => (0x18, 0)
  | .inr (.inl γ) => (0x19, γ)
  | .inr (.inr (.inl γb)) => (0x1a, γb.1 * (P.e + 1) + γb.2)
  | .inr (.inr (.inr (.inl γ))) => (0x1b, γ)
  | .inr (.inr (.inr (.inr (.inl γ)))) => (0x1c, γ)
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => (0x1d, i)
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => (0x47, 0)

theorem keyKind_injective : Function.Injective (keyKind (P := P)) := by
  rintro (i | b | _ | _) (i' | b' | _ | _) h <;> simp_all [keyKind, Fin.val_inj]

theorem pair_inj {a b : ℕ} {x y : Fin a × Fin b} (h : x.1 * b + x.2 = y.1 * b + y.2) : x = y :=
  finProdFinEquiv.injective (Fin.ext (by simp only [finProdFinEquiv_apply_val]; linarith))

theorem pair_lt {a b : ℕ} (x : Fin a × Fin b) : x.1 * b + x.2 < a * b := by
  have := (finProdFinEquiv x).2
  simp only [finProdFinEquiv_apply_val] at this; linarith

theorem blindKind_injective : Function.Injective (blindKind (P := P)) := by
  rintro (_ | a | a | a | a | a | _) (_ | b | b | b | b | b | _) h <;>
    simp only [blindKind, Prod.mk.injEq, Fin.val_inj] at h <;>
    first | omega | rfl | exact h.2 ▸ rfl | exact pair_inj h.2 ▸ rfl

theorem keyKind_mem (j : KeyId P) : (keyKind j).1 ∈ [0x11, 0x12, 0x13, 0x87] := by
  rcases j with _ | _ | _ | _ <;> simp [keyKind]
theorem blindKind_mem (j : BlindId P) :
    (blindKind j).1 ∈ [0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x47] := by
  rcases j with _ | _ | _ | _ | _ | _ | _ <;> simp [blindKind]

variable {C}
theorem keyKind_lt (h : C.Fits) (j : KeyId P) : (keyKind j).2 < 2 ^ 64 := by
  have := h.e
  rcases j with i | i | _ | _ <;> simp only [keyKind] <;> omega
theorem blindKind_lt (h : C.Fits) (j : BlindId P) : (blindKind j).2 < 2 ^ 64 := by
  have := h.e; have := h.G
  rcases j with _ | i | i | i | i | i | _ <;> simp only [blindKind] <;> try omega
  exact (pair_lt i).trans_le (le_trans (by gcongr; omega) h.G)

variable (C) (N : Proofs P C.hashes) (w : N.pk.Proof → List Word)

/-- Block `j` of a stream. -/
def blockIn (kind : ℕ) (seed : Digest) (sid : ℕ) (j : Fin C.B) : List Byte :=
  streamIn (tg C.id kind 0) seed (BitVec.ofNat 64 sid) (BitVec.ofNat 64 j)

abbrev HI : (C.suite N).HQ → Type
  | .expA _ => (Fin P.n × Fin P.n) × Fin C.B
  | .ht .. => Option (Fin P.e × Fin 64)
  | .kid .. => Unit | .h1 .. => Unit | .hc .. => Unit | .h2 .. => Unit

abbrev HRest : (C.suite N).HQ → Type
  | .expA _ => Unit
  | .ht .. => Block × (Fin P.e × Fin 64 → Fin 5 → Word)
  | .h1 .. => Fin 5 → Word
  | .kid .. => Fin num(17 - digestWords) → Word | .hc .. => Fin num(17 - digestWords) → Word | .h2 .. => Fin num(17 - digestWords) → Word

/-- Kinds 0x3d and 0x3e are not used by the protocol. -/
noncomputable def hEnc : (Σ q, C.HI N q) → List Byte
  | ⟨.expA ρ, x⟩ => C.blockIn 0x10 ρ (x.1.1 * P.n + x.1.2) x.2
  | ⟨.kid pk π, _⟩ => hashIn (tg C.id 0x3e 0) (C.bodyWords pk ++ w π)
  | ⟨.h1 kid tag x, _⟩ => frame (tg C.id 1 0) [encD kid, tag.1.1, x.1]
  | ⟨.ht kid tag, none⟩ => frame (tg C.id 0x3d 0) [encD kid, tag.1.1]
  | ⟨.ht kid tag, some x⟩ => frame (tg C.id 3 x.2) [encD kid, tag.1.1]
  | ⟨.hc kid tag ct y z, _⟩ => frame (tg C.id 4 0) [encD kid, tag.1.1, ct.enc, encFs y ++ encFs z]
  | ⟨.h2 kid tag x F, _⟩ => frame (tg C.id 2 0) [encD kid, tag.1.1, x.1, encF F]

def hTag : (Σ q, C.HI N q) → ℕ × ℕ
  | ⟨.expA _, _⟩ => (0x10, 0)
  | ⟨.kid .., _⟩ => (0x3e, 0)
  | ⟨.h1 .., _⟩ => (1, 0)
  | ⟨.ht .., none⟩ => (0x3d, 0)
  | ⟨.ht .., some x⟩ => (3, x.2)
  | ⟨.hc .., _⟩ => (4, 0)
  | ⟨.h2 .., _⟩ => (2, 0)

abbrev XI : (C.seeding N).XQ → Type
  | .ktape _ => Unit ⊕ KeyId P × Fin C.B
  | .btape _ => BlindId P × Fin C.B
  | .kid0 .. => Unit | .kid1 _ => Unit | .kid2 _ => Unit
  | .kseed .. => Unit | .hedge .. => Unit | .bseed .. => Unit

abbrev XRest : (C.seeding N).XQ → Type
  | .btape _ => Unit
  | .ktape _ => Fin num(17 - digestWords) → Word
  | .kid0 .. => Fin num(17 - digestWords) → Word | .kid1 _ => Fin num(17 - digestWords) → Word | .kid2 _ => Fin num(17 - digestWords) → Word
  | .kseed .. => Fin num(17 - digestWords) → Word | .hedge .. => Fin num(17 - digestWords) → Word | .bseed .. => Fin num(17 - digestWords) → Word

noncomputable def xEnc : (Σ q, C.XI N q) → List Byte
  | ⟨.kid0 d d', _⟩ => hashIn (tg C.id 0 0)
      (List.ofFn (show Digest from d) ++ List.ofFn (show Digest from d'))
  | ⟨.kid1 pk, _⟩ => hashIn (tg C.id 0 1) (C.bodyWords pk)
  | ⟨.kid2 π, _⟩ => hashIn (tg C.id 0 2) (w π)
  | ⟨.kseed a s, _⟩ => hashIn (tg C.id 5 a) (List.ofFn (show Digest from s) ++ List.ofFn C.pd)
  | ⟨.ktape σ, .inl _⟩ => hashIn (tg C.id 6 0) (List.ofFn (show Digest from σ))
  | ⟨.ktape σ, .inr x⟩ => C.blockIn (keyKind x.1).1 σ (keyKind x.1).2 x.2
  | ⟨.hedge rnd kid tag xs, _⟩ =>
      frame (tg C.id 7 0) ([encD rnd, encD kid, tag.1.1] ++ List.ofFn fun i => (xs i).1)
  | ⟨.bseed a s, _⟩ => hashIn (tg C.id 8 a) (List.ofFn (show Digest from s))
  | ⟨.btape σ, x⟩ => C.blockIn (blindKind x.1).1 σ (blindKind x.1).2 x.2

def xTag : (Σ q, C.XI N q) → ℕ × ℕ
  | ⟨.kid0 .., _⟩ => (0, 0)
  | ⟨.kid1 _, _⟩ => (0, 1)
  | ⟨.kid2 _, _⟩ => (0, 2)
  | ⟨.kseed a _, _⟩ => (5, a)
  | ⟨.ktape _, .inl _⟩ => (6, 0)
  | ⟨.ktape _, .inr x⟩ => ((keyKind x.1).1, 0)
  | ⟨.hedge .., _⟩ => (7, 0)
  | ⟨.bseed a _, _⟩ => (8, a)
  | ⟨.btape _, x⟩ => ((blindKind x.1).1, 0)

theorem wordAt_hEnc (x) : wordAt (C.hEnc N w x) 0 = tg C.id (C.hTag N x).1 (C.hTag N x).2 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _, x⟩ <;> try cases x
  all_goals exact wordAt_zero ..

theorem wordAt_xEnc (x) : wordAt (C.xEnc N w x) 0 = tg C.id (C.xTag N x).1 (C.xTag N x).2 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | _ | _, x⟩ <;> try cases x
  all_goals exact wordAt_zero ..

theorem hTag_mem (x) : (C.hTag N x).1 ∈ [1, 2, 3, 4, 0x10, 0x3d, 0x3e] ∧ (C.hTag N x).2 < 2 ^ 32 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _, x⟩ <;> try cases x
  all_goals simp only [hTag]; refine ⟨by decide, by omega⟩

variable {C}
theorem xTag_mem (h : C.Fits) (x) :
    (C.xTag N x).1 ∈ [0, 5, 6, 7, 8, 0x11, 0x12, 0x13, 0x87, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x47]
      ∧ (C.xTag N x).2 < 2 ^ 32 := by
  rcases x with ⟨_ | _ | _ | ⟨a, _⟩ | _ | _ | ⟨a, _⟩ | _, x⟩
  · simp [xTag]
  · simp [xTag]
  · simp [xTag]
  · exact ⟨by simp [xTag], a.2.trans_le h.kt⟩
  · rcases x with _ | x
    · simp [xTag]
    · have := keyKind_mem x.1; simp only [xTag]; simp at this ⊢; omega
  · simp [xTag]
  · exact ⟨by simp [xTag], a.2.trans_le h.bt⟩
  · have := blindKind_mem x.1; simp only [xTag]; simp at this ⊢; omega

theorem blockIn_inj (h : C.Fits) {k k' s s' i i' j j'} (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64)
    (e : C.blockIn k s i j = C.blockIn k' s' i' j') : s = s' ∧ i = i' ∧ j = j' := by
  obtain ⟨-, h1, h2, h3⟩ := streamIn_inj e
  exact ⟨h1, ofNat_inj hi hi' h2, Fin.ext (ofNat_inj (j.2.trans_le h.B) (j'.2.trans_le h.B) h3)⟩

theorem short_lt (x : Short) : x.1.length < 2 ^ 64 := x.2.trans (by norm_num)

variable {w}

theorem hEnc_injective (h : C.Fits) (hw : Function.Injective w) :
    Function.Injective (C.hEnc N w) := by
  intro x y e
  have hx := C.hTag_mem N x; have hy := C.hTag_mem N y
  have ht := tg_inj h.id (by have := hx.1; simp at this; omega) hx.2
    (by have := hy.1; simp at this; omega) hy.2
    ((C.wordAt_hEnc N w x).symm.trans (e ▸ C.wordAt_hEnc N w y))
  have lD : ∀ d, (encD d).length < 2 ^ 64 := by simp
  have lF : ∀ x : P.F, (encF x).length < 2 ^ 64 := by simp
  have lC : ∀ c : P.Ct, c.enc.length < 2 ^ 64 := fun c => c.length_enc ▸ h.ct
  have lY : ∀ (a : Fin P.nMain → P.F) (b : Fin P.nGrp → P.F),
      (encFs a ++ encFs b).length < 2 ^ 64 := fun a b => by
    rw [List.length_append, length_encFs, length_encFs, ← add_mul]; exact h.yz
  have fr := fun {t t' f f'} a b => (frame_inj (t := t) (t' := t') (f := f) (f' := f') a b ·|>.2)
  clear hx hy
  rcases x with ⟨ρ | ⟨pk, π⟩ | ⟨k, t, i⟩ | ⟨k, t⟩ | ⟨k, t, ct, a, b⟩ | ⟨k, t, i, F⟩, x⟩ <;>
    rcases y with ⟨ρ' | ⟨pk', π'⟩ | ⟨k', t', i'⟩ | ⟨k', t'⟩ | ⟨k', t', ct', a', b'⟩ |
      ⟨k', t', i', F'⟩, y⟩ <;> (try cases x) <;> (try cases y) <;>
    simp only [hTag] at ht <;> (try omega) <;> simp only [hEnc] at e
  · obtain ⟨h1, h2, h3⟩ := blockIn_inj h ((pair_lt _).trans_le h.n) ((pair_lt _).trans_le h.n) e
    cases h1; cases pair_inj h2; cases h3; rfl
  · obtain ⟨h1, h2⟩ := List.append_inj (hashIn_inj e).2 (C.length_bodyWords _ _)
    cases C.bodyWords_injective h.q h1; cases hw h2; rfl
  · have := fr (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, short_lt _, nofun⟩)
      (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, short_lt _, nofun⟩) e
    simp only [List.cons.injEq, and_true] at this
    cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2.1)
    cases Subtype.ext this.2.2; rfl
  · have := fr (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, nofun⟩)
      (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, nofun⟩) e
    simp only [List.cons.injEq, and_true] at this
    cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2); rfl
  · rename_i x y
    have := fr (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, nofun⟩)
      (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, nofun⟩) e
    simp only [List.cons.injEq, and_true] at this
    cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2)
    have he := h.e
    have : x = y := Prod.ext (Fin.ext (by omega)) (Fin.ext ht.2)
    cases this; rfl
  · have := fr (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, lC _, lY _ _, nofun⟩)
      (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, lC _, lY _ _, nofun⟩) e
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨h1, h2⟩ := List.append_inj this.2.2.2 ((length_encFs _).trans (length_encFs _).symm)
    cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2.1)
    cases Ct.enc_injective this.2.2.1
    cases encFs_injective h.p h1; cases encFs_injective h.p h2; rfl
  · have := fr (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, short_lt _, lF _, nofun⟩)
      (by simp only [List.forall_mem_cons]; exact ⟨lD _, short_lt _, short_lt _, lF _, nofun⟩) e
    simp only [List.cons.injEq, and_true] at this
    cases encD_injective this.1; cases Subtype.ext (Subtype.ext this.2.1)
    cases Subtype.ext this.2.2.1; cases encF_injective h.p this.2.2.2; rfl

theorem xEnc_injective (h : C.Fits) (hw : Function.Injective w) :
    Function.Injective (C.xEnc N w) := by
  intro x y e
  have hx := xTag_mem N h x; have hy := xTag_mem N h y
  have ht := tg_inj h.id (by have := hx.1; simp at this; omega) hx.2
    (by have := hy.1; simp at this; omega) hy.2
    ((C.wordAt_xEnc N w x).symm.trans (e ▸ C.wordAt_xEnc N w y))
  have hk : ∀ j : KeyId P, (keyKind j).1 = 0x11 ∨ (keyKind j).1 = 0x12 ∨ (keyKind j).1 = 0x13 ∨
    (keyKind j).1 = 0x87 := fun j => by simpa using keyKind_mem j
  have hb : ∀ j : BlindId P, 0x18 ≤ (blindKind j).1 ∧ (blindKind j).1 ≤ 0x47 := fun j => by
    have := blindKind_mem j; simp at this; omega
  clear hx hy
  rcases x with ⟨⟨d, d2⟩ | pk | π | ⟨a, s⟩ | σ | ⟨r, k, t, xs⟩ | ⟨a, s⟩ | σ, x⟩ <;>
    rcases y with ⟨⟨d', d2'⟩ | pk' | π' | ⟨a', s'⟩ | σ' | ⟨r', k', t', xs'⟩ | ⟨a', s'⟩ | σ', y⟩ <;>
    (try obtain _ | x : Unit ⊕ _ := x) <;> (try obtain _ | y : Unit ⊕ _ := y) <;>
    simp only [xTag] at ht <;> (try have := hk x.1) <;> (try have := hk y.1) <;>
    (try have := hb x.1) <;> (try have := hb y.1) <;> (try omega) <;> simp only [xEnc] at e
  · obtain ⟨-, h1, h2⟩ := nodeIn_inj e; cases h1; cases h2; rfl
  · cases C.bodyWords_injective h.q (hashIn_inj e).2; rfl
  · cases hw (hashIn_inj e).2; rfl
  · cases Fin.ext ht.2; cases (fsIn_inj e).2.1; rfl
  · cases List.ofFn_injective (hashIn_inj e).2; rfl
  · obtain ⟨h1, h2, h3⟩ := blockIn_inj h (keyKind_lt h _) (keyKind_lt h _) e
    cases h1; cases (Prod.ext (keyKind_injective (Prod.ext ht.1 h2)) h3 : x = y); rfl
  · have hl : ∀ (r k : Digest) (t : Tag P) (xs : Fin P.nMain → Short),
        ∀ x ∈ [encD r, encD k, t.1.1] ++ List.ofFn fun i => (xs i).1, x.length < 2 ^ 64 := by
      intro r k t xs x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at hx
      rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩
      exacts [by simp, by simp, short_lt _, short_lt _]
    have := (frame_inj (hl _ _ _ _) (hl _ _ _ _) e).2
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at this
    cases encD_injective this.1; cases encD_injective this.2.1
    cases Subtype.ext (Subtype.ext this.2.2.1)
    have : xs = xs' := funext fun i => Subtype.ext (congrFun (List.ofFn_injective this.2.2.2) i)
    cases this; rfl
  · cases Fin.ext ht.2; cases List.ofFn_injective (hashIn_inj e).2; rfl
  · obtain ⟨h1, h2, h3⟩ := blockIn_inj h (blindKind_lt h _) (blindKind_lt h _) e
    cases h1; cases (Prod.ext (blindKind_injective (Prod.ext ht.1 h2)) h3 : x = y); rfl

/-- The protocol's own hashes. -/
noncomputable def hBridge (h : C.Fits) (hw : Function.Injective w) :
    Bridge (List Byte) Block (C.suite N).HQ (C.suite N).HR where
  I := C.HI N
  Rest := C.HRest N
  finI q := by cases q <;> infer_instance
  neI q := by
    have : NeZero P.n := ⟨h.n0.ne'⟩; have : NeZero C.B := ⟨h.B0.ne'⟩
    cases q <;> infer_instance
  decI q := Classical.decEq _
  finRest q := by cases q <;> infer_instance
  neRest q := by cases q <;> infer_instance
  enc := C.hEnc N w
  enc_inj := hEnc_injective N h hw
  split
    | .expA _ => strmSplit _ _
    | .ht .. => tagSplit _
    | .h1 .. => blockSplit 12 5 rfl
    | .kid .. => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .hc .. => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .h2 .. => blockSplit num(digestWords) num(17 - digestWords) rfl

/-- The key id and the seeds. -/
noncomputable def xBridge (h : C.Fits) (hw : Function.Injective w) :
    Bridge (List Byte) Block (C.seeding N).XQ (C.seeding N).XR where
  I := C.XI N
  Rest := C.XRest N
  finI q := by cases q <;> infer_instance
  neI q := by
    have : NeZero C.B := ⟨h.B0.ne'⟩
    cases q <;> infer_instance
  decI q := Classical.decEq _
  finRest q := by cases q <;> infer_instance
  neRest q := by cases q <;> infer_instance
  enc := C.xEnc N w
  enc_inj := xEnc_injective N h hw
  split
    | .ktape _ => keySplit _ _
    | .btape _ => strmSplit _ _
    | .kid0 .. => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .kid1 _ => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .kid2 _ => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .kseed .. => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .hedge .. => blockSplit num(digestWords) num(17 - digestWords) rfl
    | .bseed .. => blockSplit num(digestWords) num(17 - digestWords) rfl

theorem kindOf_hEnc (h : C.Fits) (x) : kindOf (C.hEnc N w x) ∈ [1, 2, 3, 4, 0x10, 0x3d, 0x3e] := by
  have hx := C.hTag_mem N x
  rw [kindOf_eq h.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc N w x)]
  exact hx.1

theorem kindOf_xEnc (h : C.Fits) (x) : kindOf (C.xEnc N w x) ∈
    [0, 5, 6, 7, 8, 0x11, 0x12, 0x13, 0x87, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x47] := by
  have hx := xTag_mem N h x
  rw [kindOf_eq h.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_xEnc N w x)]
  exact hx.1

end Consts
end Sylvanite
