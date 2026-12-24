import Faest.Proof.CSOwf
import Faest.Proof.CSPlain
import Faest.Proof.BitsLin
import Faest.Proof.GFIrred
import Faest.Proof.GFIrredBig
/-! The constraint programs of the twelve parameter sets satisfy `CSOK`. -/
namespace Faest

open ZK

theorem part7_plain {n : Nat} (hn : n = 128 ∨ n = 192 ∨ n = 256) {p : OWF} (h : p.Std)
    {w x y : List B8} (hl : p.Len w x y) :
    part7 p (pz n) (w.map (pz n).cbyte) x y = (p.encB w x y).map fun c => (emb n c, 7) := by
  have H := OWF.encArgs_len h hl
  unfold part7 OWF.encB
  unfold OWF.encArgs at H ⊢
  cases he : p.em with
  | true =>
    simp only [he, ite_true, List.mem_singleton, forall_eq] at H
    simp only [ite_true, ← List.map_take, ← List.map_drop, addBits_plain, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    exact encCstrnts_plain hn H
  | false =>
    simp only [he, Bool.false_eq_true, ite_false] at H
    simp only [Bool.false_eq_true, ite_false, ← List.map_take, ← List.map_drop, keyExpCstrnts_plain hn,
      ← map_roundKey, map_tab, map_flatten_tab]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [← encCstrnts_plain hn (H _ (List.mem_map.2 ⟨c, hc, rfl⟩))]
    congr 1
    unfold OWF.block
    split
    · cases x with
      | nil => rfl
      | cons a l => simp only [List.map_cons, List.modify_zero_cons, flip_plain]
    · rfl

theorem part2_plain {n : Nat} (hn : n = 128 ∨ n = 192 ∨ n = 256) (p : OWF) {m : Nat} (hm : 8 ≤ m)
    (b : BitVec m) :
    part2 p (pz n) (bitVecP n b) = List.replicate m ((0 : GF n), 2) ++
      (GF.ofBool (b.getLsbD 0 && b.getLsbD 1), 2) ::
        (p.keyB (bytesOf b)).map fun c => (emb n c, 2) := by
  unfold part2 OWF.keyB
  simp only [groupBytes_bits]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [bitVecP, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn,
      List.getElem_replicate]
    cases b.getLsbD i
    · exact Prod.ext (GF.zero_mul _) rfl
    · exact Prod.ext (by show (1 : GF n) * (1 + 1) = 0; rw [GF.add_self, GF.mul_zero]) rfl
  · congr 1
    · rw [z8, ← map_getD (pz n).cbyte, GF.ofBool_and,
        ← bit_bytesOf b 0 (by omega), ← bit_bytesOf b 1 (by omega)]
      rfl
    · split
      · rfl
      · rw [← List.map_take, keyExpCstrnts_plain hn]

def vars (K : Type) (m : Nat) : Vector (Expr K) m := Vector.ofFn fun i => .var i

theorem vars_map {K Z : Type} (A : Alg K Z) (c : K) {m : Nat} (w : Vector Z m) :
    (vars K m).map (Expr.eval A (envOf A c w)) = w := by
  ext i hi
  simp only [vars, Vector.getElem_map, Vector.getElem_ofFn, Expr.eval, envOf, toList_getD_lt _ _ _ hi]

section
variable (s : ParamSet)

def csL2 (_pk : PK s.params) : List (Expr (GF s.params.lam)) :=
  part2 s.owf (mkZK (freeAlg _)) (vars _ s.params.ell)
def csL7 (pk : PK s.params) : List (Expr (GF s.params.lam)) :=
  part7 s.owf (mkZK (freeAlg _)) ((mkZK (freeAlg _)).groupBytes (vars _ s.params.ell))
    (bytesOf pk.x) (bytesOf pk.y)

theorem csL2_eval {Z : Type} (A : Alg (GF s.params.lam) Z) (pk) (w : Vector Z s.params.ell) :
    (csL2 s pk).map (Expr.eval A (envOf A 0 w)) = part2 s.owf (mkZK A) w := by
  rw [csL2, h_part2 (Expr.eval_hom A _), vars_map]

theorem csL7_eval {Z : Type} (A : Alg (GF s.params.lam) Z) (pk) (w : Vector Z s.params.ell) :
    (csL7 s pk).map (Expr.eval A (envOf A 0 w)) =
      part7 s.owf (mkZK A) ((mkZK A).groupBytes w) (bytesOf pk.x) (bytesOf pk.y) := by
  rw [csL7, h_part7 (Expr.eval_hom A _), h_groupBytes (Expr.eval_hom A _), vars_map]

theorem env_plain {n m : Nat} (w : Vector (GF n) m) :
    envOf (plainAlg n) 0 (w.map (·, 1)) = fun i => (w.toList.getD i 0, 1) := by
  funext i
  unfold envOf
  rw [Vector.toList_map]
  exact (map_getD (fun a : GF n => (a, 1)) w.toList i 0).symm

theorem map_plain {n m : Nat} (w : Vector (GF n) m) (l : List (Expr (GF n))) :
    l.map (Expr.eval (plainAlg n) (envOf (plainAlg n) 0 (w.map (·, 1)))) =
      l.map fun e => (e.plain fun i => w.toList.getD i 0, e.deg) := by
  rw [env_plain]; exact List.map_congr_left fun e _ => Expr.eval_plain _ e

theorem cs_len (pk : PK s.params) (b : BitVec s.params.ell) :
    s.owf.Len (bytesOf b) (bytesOf pk.x) (bytesOf pk.y) :=
  ⟨by rw [length_bytesOf, s.ell_eq], length_bytesOf _, length_bytesOf _⟩

def btf (b : BitVec s.params.ell) : Vector (GF s.params.lam) s.params.ell :=
  Vector.ofFn fun i => .ofBool (b.getLsbD i)

def csTop (pk : PK s.params) (w : Vector (GF s.params.lam) s.params.ell) : List (GF s.params.lam) :=
  (csL2 s pk ++ csL7 s pk).map (Expr.plain fun i => w.toList.getD i 0)

theorem lam_std : s.params.lam = 128 ∨ s.params.lam = 192 ∨ s.params.lam = 256 := s.owf_std

theorem bits_map (b : BitVec s.params.ell) : (btf s b).map (·, 1) = bitVecP s.params.lam b := by
  ext i hi : 1; simp only [btf, bitVecP, Vector.getElem_map, Vector.getElem_ofFn]

/-- Values and degrees of all constraints on a bit witness. -/
theorem cs_bits (pk : PK s.params) (b : BitVec s.params.ell) :
    let f := fun e : Expr (GF s.params.lam) =>
      (e.plain fun i => (btf s b).toList.getD i 0, e.deg)
    (csL2 s pk).map f = List.replicate s.params.ell (0, 2) ++
      (GF.ofBool (b.getLsbD 0 && b.getLsbD 1), 2) ::
        (s.owf.keyB (bytesOf b)).map (fun c => (emb _ c, 2)) ∧
    (csL7 s pk).map f =
      (s.owf.encB (bytesOf b) (bytesOf pk.x) (bytesOf pk.y)).map fun c => (emb _ c, 7) := by
  have h8 : 8 ≤ s.params.ell := by cases s <;> decide
  intro f
  constructor
  · rw [← part2_plain (lam_std s) s.owf h8, ← bits_map s, ← csL2_eval s _ pk]
    exact (map_plain _ _).symm
  · rw [← part7_plain (lam_std s) s.owf_std (cs_len s pk b), ← groupBytes_bits, ← bits_map s,
      ← csL7_eval s _ pk]
    exact (map_plain _ _).symm

theorem cs_deg (pk : PK s.params) : (∀ e ∈ csL2 s pk, e.deg = 2) ∧ ∀ e ∈ csL7 s pk, e.deg = 7 := by
  obtain ⟨h2, h7⟩ := cs_bits s pk 0
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · have := List.mem_map_of_mem (f := fun e : Expr (GF s.params.lam) =>
      (e.plain fun i => (btf s 0).toList.getD i 0, e.deg)) he
    rw [h2] at this
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_map, Prod.mk.injEq] at this
    rcases this with h | h | ⟨_, _, h⟩
    · exact h.2.2
    · exact h.2
    · exact h.2.symm
  · have := List.mem_map_of_mem (f := fun e : Expr (GF s.params.lam) =>
      (e.plain fun i => (btf s 0).toList.getD i 0, e.deg)) he
    rw [h7] at this
    simp only [List.mem_map, Prod.mk.injEq] at this
    obtain ⟨_, _, h⟩ := this
    exact h.2.symm

theorem cs_shape (pk : PK s.params) {Z : Type} (A : Alg (GF s.params.lam) Z) (w : Vector Z s.params.ell) :
    (mkZK A).allConstraints s.owf w (bytesOf pk.x) (bytesOf pk.y) =
      (csL2 s pk).map (fun e => A.lift (e.eval A (envOf A 0 w)) 5) ++
        (csL7 s pk).map (Expr.eval A (envOf A 0 w)) := by
  rw [allConstraints_eq, ← csL2_eval s A pk, ← csL7_eval s A pk, List.map_map]; rfl

theorem cs_top_bits (pk : PK s.params) (b : BitVec s.params.ell) :
    csTop s pk (btf s b) =
      List.replicate s.params.ell 0 ++ GF.ofBool (b.getLsbD 0 && b.getLsbD 1) ::
        (s.owf.keyB (bytesOf b) ++ s.owf.encB (bytesOf b) (bytesOf pk.x) (bytesOf pk.y)).map (emb _) := by
  obtain ⟨h2, h7⟩ := cs_bits s pk b
  have e2 := congrArg (List.map Prod.fst) h2
  have e7 := congrArg (List.map Prod.fst) h7
  simp only [List.map_map, List.map_append, List.map_cons, List.map_replicate, Function.comp_def] at e2 e7
  unfold csTop
  rw [List.map_append, List.map_append]
  exact (congr (congrArg _ e2) e7).trans (by simp)

theorem cs_top_zero_iff (pk : PK s.params) (b : BitVec s.params.ell) :
    (∀ t ∈ csTop s pk (btf s b), t = 0) ↔
      (b.getLsbD 0 && b.getLsbD 1) = false ∧ (∀ c ∈ s.owf.keyB (bytesOf b), c = 0) ∧
        ∀ c ∈ s.owf.encB (bytesOf b) (bytesOf pk.x) (bytesOf pk.y), c = 0 := by
  rw [cs_top_bits]
  have h01 : (1 : GF s.params.lam) ≠ 0 := (GF.zero_ne_one_of_pos (by cases s <;> decide)).symm
  have he := emb_eq_zero (n := s.params.lam) s.owf_std
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_map]
  constructor
  · intro H
    refine ⟨?_, fun c hc => (he c).1 (H _ (.inr (.inr ⟨c, .inl hc, rfl⟩))),
      fun c hc => (he c).1 (H _ (.inr (.inr ⟨c, .inr hc, rfl⟩)))⟩
    have := H _ (.inr (.inl rfl))
    revert this; cases (b.getLsbD 0 && b.getLsbD 1)
    · intro; rfl
    · intro h; exact absurd h h01
  · rintro ⟨h0, hk, hE⟩ t (h | h | ⟨c, hc | hc, rfl⟩)
    · exact h.2
    · rw [h, h0]; rfl
    · exact (he c).2 (hk c hc)
    · exact (he c).2 (hE c hc)

theorem ParamSet.isField : GF.IsField s.params.lam := by
  cases s <;> first | exact isField128 | exact isField192 | exact isField256

theorem ParamSet.isField3 : GF.IsField (3 * s.params.lam) := by
  cases s <;> first | exact isField384 | exact isField576 | exact isField768

def csExt (x : BitVec s.params.nx) (k : BitVec s.params.lam) : BitVec s.params.ell :=
  ofBytes _ (s.owf.extend (bytesOf x) (bytesOf k))
def csOwf (x : BitVec s.params.nx) (k : BitVec s.params.lam) : BitVec s.params.ny :=
  ofBytes _ (s.owf.eval (bytesOf x) (bytesOf k))

theorem cs_ext_bytes (x : BitVec s.params.nx) (k : BitVec s.params.lam) :
    bytesOf (csExt s x k) = s.owf.extend (bytesOf x) (bytesOf k) ∧
    bytesOf (csOwf s x k) = s.owf.eval (bytesOf x) (bytesOf k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n14, n15, n16, -⟩ := OWF.nums6 s.owf_std
  obtain ⟨⟨l1, -, l3⟩, -⟩ := OWF.owf_complete s.owf_std (length_bytesOf k) (length_bytesOf x)
  have := s.ell_eq
  exact ⟨bytesOf_ofBytes (n := s.params.ell) (by omega), bytesOf_ofBytes (n := s.owf.ny) (by omega)⟩

theorem cs_mod : s.params.lam % 8 = 0 ∧ s.params.ny % 8 = 0 := by cases s <;> decide

theorem cs_prefix (x k) : (csExt s x k).setWidth s.params.lam = k := by
  apply bytesOf_inj (cs_mod s).1
  rw [bytesOf_setWidth (cs_mod s).1 s.paramsOK.ell_ge, (cs_ext_bytes s x k).1]
  exact (OWF.owf_complete s.owf_std (length_bytesOf k) (length_bytesOf x)).2.1

theorem cs_bit (b : BitVec s.params.ell) (i : Nat) (hi : i < 2) :
    (b.setWidth s.params.lam).getLsbD i = b.getLsbD i := by
  have := s.paramsOK.lam_ge
  rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega)]; rfl

theorem cs_len_le (pk w) : (csTop s pk w).length ≤ 2 ^ 13 := by
  have e : (csTop s pk w).length = (csTop s pk (btf s 0)).length := by simp [csTop]
  rw [e, cs_top_bits]
  have := OWF.lengths s.owf_std (cs_len s pk 0)
  have := s.ell_eq
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map]
  omega

theorem cs_complete (pk : PK s.params) (k : BitVec s.params.lam)
    (h0 : (k.getLsbD 0 && k.getLsbD 1) = false) (hy : csOwf s pk.x k = pk.y) :
    ∀ t ∈ csTop s pk (btf s (csExt s pk.x k)), t = 0 := by
  rw [cs_top_zero_iff, ← cs_bit s _ 0 (by omega), ← cs_bit s _ 1 (by omega), cs_prefix, ← hy,
    (cs_ext_bytes s pk.x k).1, (cs_ext_bytes s pk.x k).2]
  exact ⟨h0, (OWF.owf_complete s.owf_std (length_bytesOf k) (length_bytesOf pk.x)).2.2⟩

theorem cs_sound (pk : PK s.params) (w) (H : ∀ t ∈ csTop s pk w, t = 0) :
    ∃ b, w = btf s b ∧ ((b.setWidth s.params.lam).getLsbD 0 && (b.setWidth s.params.lam).getLsbD 1) = false ∧
      csOwf s pk.x (b.setWidth s.params.lam) = pk.y := by
  haveI := s.isField
  have hb : ∀ i (hi : i < s.params.ell), ∃ c, w[i] = GF.ofBool c := by
    intro i hi
    apply GF.bit_of_mul
    have e := (csL2_eval s (plainAlg _) pk (w.map (·, 1))).symm.trans (map_plain w _)
    have : (w[i] * (1 + w[i]), 2) ∈ part2 s.owf (pz _) (w.map (·, 1)) :=
      List.mem_append_left _ (List.mem_map.2 ⟨(w[i], 1), by
        rw [Vector.toList_map]; exact List.mem_map.2 ⟨w[i], by simp, rfl⟩, rfl⟩)
    rw [e] at this
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 this
    rw [← (Prod.mk.inj hx').1]
    exact H _ (List.mem_map.2 ⟨x, List.mem_append_left _ hx, rfl⟩)
  have hw : w = btf s (bvOfFn _ fun i => w.getD i 0 = 1) := by
    ext i hi : 1
    obtain ⟨c, hc⟩ := hb i hi
    have h01 := GF.zero_ne_one_of_pos (n := s.params.lam) GF.IsField.pos
    simp only [btf, Vector.getElem_ofFn, getLsbD_bvOfFn, hi, decide_true, Bool.true_and,
      vec_getD_eq w i hi]
    rw [hc]; cases c
    · exact congrArg GF.ofBool (decide_eq_false h01).symm
    · exact congrArg GF.ofBool (decide_eq_true rfl).symm
  refine ⟨_, hw, ?_⟩
  generalize bvOfFn _ _ = b at hw
  subst hw
  obtain ⟨h0, hk, hE⟩ := (cs_top_zero_iff s pk b).1 H
  have := OWF.owf_sound s.owf_std (cs_len s pk b) hk hE
  refine ⟨by rw [cs_bit s b 0 (by omega), cs_bit s b 1 (by omega), h0], ?_⟩
  apply bytesOf_inj (cs_mod s).2
  rw [← this, (cs_ext_bytes s _ _).2, bytesOf_setWidth (cs_mod s).1 s.paramsOK.ell_ge]
  rfl

variable (T : Tables s.params) (sk : Bool)

theorem cs_shaped : (faest s T sk).CSShaped (csL2 s) (csL7 s) :=
  fun pk => ⟨(cs_deg s pk).1, (cs_deg s pk).2, fun _ A w => cs_shape s pk A w⟩

theorem faest_CSOK : (faest s T sk).CSOK ((faest s T sk).topOf (csL2 s) (csL7 s)) := by
  refine ⟨(cs_shaped s T sk).len, fun pk _ w => cs_len_le s pk w, (cs_shaped s T sk).eval,
    fun pk V k hk => ?_, cs_prefix s, fun pk V w H => ?_⟩
  · simp only [Ctx.validKey, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hk
    exact cs_complete s pk k hk.1 hk.2
  · obtain ⟨b, h1, h2, h3⟩ := cs_sound s pk w H
    refine ⟨b, h1, ?_⟩
    simp only [Ctx.validKey, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    exact ⟨h2, h3⟩

theorem faest_OK (h : (faest s T sk).TablesOK) : (faest s T sk).OK :=
  ⟨s.paramsOK, s.isField, fun _ => s.isField3, h, _, faest_CSOK s T sk⟩

end
end Faest
