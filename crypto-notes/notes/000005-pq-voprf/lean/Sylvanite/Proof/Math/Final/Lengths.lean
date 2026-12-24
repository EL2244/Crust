import Sylvanite.Spec.Lemmas.Math.Final.LengthsMore
import Sylvanite.Spec.Final.Lazy
import Sylvanite.Proof.Math.Protocol.WireTheorems
import Sylvanite.Proof.Math.Nizk.WireLink
import Sylvanite.Proof.Math.Protocol.Dummy
import Sylvanite.Proof.Math.Protocol.Bytes.Popriv1
/-!
A request from Blind is short, strings that a party accepts hold short well-formed proofs, and the strings that
parties hash are short and in use.
-/
namespace Sylvanite
open Params Hash

namespace Nizk
variable {St Wit Coins Msg Part Leaf X : Type}

namespace Codec
variable {c : Codec St Msg Leaf Part} {l m p lf s : ℕ}

theorem Sizes.str {B : ℕ} (h : c.Sizes l m p lf s) {x b} (e : c.toWire.str (B := B) x = some b) :
    b.length ≤ num(8 + 2 * digestBytes) + s + 8 * (m + lf) := by
  rcases x with ⟨(_ | _ | _ | _ | _) | (_ | _), i⟩ <;>
    simp only [Wire.str, Wire.hashStr, Wire.xofStr, Option.map_eq_some_iff, Option.some.injEq,
      Option.ite_none_right_eq_some] at e
  · obtain ⟨a, e, rfl⟩ := e
    have := h.st _ _ e
    simp [Fips202.length_bytesOfLane]; omega
  · subst e; simp [hashIn]; omega
  · obtain ⟨-, a, e, rfl⟩ := e
    have := h.msg _ _ _ e
    simp [hashIn]; omega
  · obtain ⟨-, rfl⟩ := e
    rename_i _ v
    have := h.leaf v
    simp [hashIn]; omega
  · obtain ⟨-, rfl⟩ := e; simp [hashIn]; omega
  · obtain ⟨-, rfl⟩ := e; simp [hashIn, streamIn]; omega
  · obtain ⟨-, rfl⟩ := e; simp [hashIn, streamIn]; omega

end Codec

end Nizk

namespace Consts
open Nizk Final Suite Seeding
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

variable {C c k}

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
include h f s

/-- A request from Blind is short. -/
theorem cut_req {H ck tag xs rnd n req st}
    (e : ((C.seeded c k).blindN ck tag xs rnd).val H = some (n, some (req, st))) :
    ((C.wire c k).req req).length < 2 ^ 20 ∧ (C.clCodec c).Wf c.l req.π := by
  obtain ⟨_, _, _, _, -, -, -, -, -, hπ, -⟩ := Seeding.blindFacts (full_supported C c k) (H := H)
    (by rw [Seeding.blind, Comp.val_map, e]; rfl)
  obtain ⟨wf, h1⟩ := cl_prove_short h f s hπ
  have := s.ct
  exact ⟨by rw [len_wire_req]; omega, wf⟩

/-! ### Strings that a party accepts -/

omit s in
theorem wf_of_cut_pk {b a} (e : Final.cut b = (C.wire c k).pk a) :
    (C.pkCodec k).Wf k.l a.2 ∧ ((C.pkCodec k).words a.2).length < 2 ^ 17 := by
  have hl := len_wire_pk (C := C) (c := c) a
  have : (Final.cut b).length < 2 ^ 20 := by unfold Final.cut; split <;> simp_all
  rw [e] at this
  exact ⟨(pkCodec_ok h f).wf_of_short (by omega), by omega⟩

omit s in
theorem wf_of_cut_req {b r} (e : Final.cut b = (C.wire c k).req r) :
    (C.clCodec c).Wf c.l r.π ∧ ((C.clCodec c).words r.π).length < 2 ^ 17 := by
  have hl := len_wire_req (C := C) (k := k) r
  have : (Final.cut b).length < 2 ^ 20 := by unfold Final.cut; split <;> simp_all
  rw [e] at this
  exact ⟨(clCodec_ok h f).wf_of_short (by omega), by omega⟩

/-! ### Strings that a party hashes -/

omit h f s in
theorem short_hash (t) {ws : List Word} (e : ws.length < 2 ^ 17) : (hashIn t ws).length < 2 ^ 22 := by
  simp [hashIn]; omega

omit h f s in
theorem short_stream (t σ a b) : (streamIn t σ a b).length < 2 ^ 22 := short_hash _ (by simp)

omit h f s in
theorem short_frame {M} (t) {fs : List (List Byte)} (e : ∀ f ∈ fs, f.length ≤ M)
    (n : 8 + fs.length * (8 + M) < 2 ^ 22) : (frame t fs).length < 2 ^ 22 := by
  have : (fs.map fun f => 8 + f.length).sum ≤ fs.length * (8 + M) := by
    refine (List.sum_le_card_nsmul _ (8 + M) ?_).trans (by simp)
    simp only [List.mem_map]
    rintro _ ⟨f, hf, rfl⟩
    have := e f hf; omega
  rw [len_frame]; omega

omit f s in
theorem not_spare_tg {b kind i} (hk : kind < 256) (hi : i < 2 ^ 32) (e : wordAt b 0 = tg C.id kind i)
    (hs : kind ∉ [0x3d, 0x3e, 0x7f, 0xbf]) : ¬ Spare b := by
  rwa [Spare, kindOf_eq h.id hk hi e]

omit f [Fintype K] in
theorem used_cl {B x b} (e : (C.clCodec c).toWire.str (B := B) x = some b) : Used b := by
  obtain ⟨h1, h2, h3⟩ := Wire.str_tag _ e
  have := (cl_sizes h s).str e
  have := s.cl; have := s.leaf.1
  have : clMsg c ≤ (c.μ + 3) * clMsg c := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨not_spare_tg h (by omega) h3 (h1.trans (C.tag_dom 0x40 _ _)) (by simp; omega), by omega⟩

omit f [Fintype K] in
theorem used_pk {B x b} (e : (C.pkCodec k).toWire.str (B := B) x = some b) : Used b := by
  obtain ⟨h1, h2, h3⟩ := Wire.str_tag _ e
  have := (pk_sizes s).str e
  have := s.pk; have := s.leaf.2
  exact ⟨not_spare_tg h (by omega) h3 (h1.trans (C.tag_dom 0x80 _ _)) (by simp; omega), by omega⟩

omit f [Fintype K] in
theorem used_hEnc {N : Proofs P C.hashes} {w} (x : Σ q, C.HI N q) (h1 : ∀ pk π i, x ≠ ⟨.kid pk π, i⟩)
    (h2 : ∀ kid t, x ≠ ⟨.ht kid t, none⟩) : Used (C.hEnc N w x) := by
  have hx := C.hTag_mem N x
  have := s.ct; have := s.main; have := s.grp
  have lD : ∀ d, (encD d).length ≤ 2 ^ 19 := by simp
  have lS : ∀ x : Short, x.1.length ≤ 2 ^ 19 := fun x => by have := x.2; omega
  have lF : ∀ x : P.F, (encF x).length ≤ 2 ^ 19 := by simp
  have lC : ∀ c : P.Ct, c.enc.length ≤ 2 ^ 19 := fun c => by rw [c.length_enc]; omega
  have lY : ∀ (a : Fin P.nMain → P.F) (b : Fin P.nGrp → P.F),
      (encFs a ++ encFs b).length ≤ 2 ^ 19 := fun a b => by simp; omega
  refine ⟨not_spare_tg h (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc N w x) ?_, ?_⟩ <;>
    rcases x with ⟨ρ | ⟨pk, π⟩ | ⟨a, t, i⟩ | ⟨a, t⟩ | ⟨a, t, ct, y, z⟩ | ⟨a, t, i, F⟩, x⟩
  any_goals exact absurd rfl (h1 _ _ _)
  any_goals (rcases x with _ | x; exact absurd rfl (h2 _ _))
  any_goals (simp [hTag]; done)
  · exact short_stream ..
  all_goals
    refine short_frame (M := 2 ^ 19) _ ?_ (by simp)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨lD _, lS _, lS _⟩
  · exact ⟨lD _, lS _⟩
  · exact ⟨lD _, lS _, lC _, lY _ _⟩
  · exact ⟨lD _, lS _, lS _, lF _⟩

omit f [Fintype K] in
theorem used_xEnc {N : Proofs P C.hashes} {w} (x : Σ q, C.XI N q)
    (h1 : ∀ π i, x = ⟨.kid2 π, i⟩ → (w π).length < 2 ^ 17) : Used (C.xEnc N w x) := by
  have hx := xTag_mem N h x
  refine ⟨not_spare_tg h (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_xEnc N w x)
    (by have := hx.1; simp at this ⊢; omega), ?_⟩
  have := s.body; have := s.main
  have one : ∀ d : Digest, (List.ofFn d).length < 2 ^ 17 := by simp
  have two : ∀ d d' : Digest, (List.ofFn d ++ List.ofFn d').length < 2 ^ 17 := by simp
  rcases x with ⟨⟨d, d'⟩ | pk | π | ⟨a, σ⟩ | σ | ⟨r, a, t, xs⟩ | ⟨a, σ⟩ | σ, x⟩
  · exact short_hash _ (two _ _)
  · exact short_hash _ ((C.len_body pk).trans_lt (by omega))
  · exact short_hash _ (h1 _ _ rfl)
  · exact short_hash _ (two _ _)
  · rcases x with _ | x
    exacts [short_hash _ (one _), short_stream ..]
  · refine short_frame (M := 65535) _ (fun f hf => ?_)
      (by have : (C.suite N).P.nMain ≤ 40 := s.main; simp; omega)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_ofFn] at hf
    rcases hf with rfl | rfl | rfl | ⟨i, rfl⟩
    exacts [(length_encD _).trans_le (by omega), (length_encD _).trans_le (by omega), t.1.2.le,
      (xs i).2.le]
  · exact short_hash _ (one _)
  · exact short_stream ..

end Consts

end Sylvanite
