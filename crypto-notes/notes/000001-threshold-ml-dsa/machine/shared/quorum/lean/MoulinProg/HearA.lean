import MoulinProg.SReadC
import MoulinProg.STag
/-! Claims as bytes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {o : Ops} {s key : Vec} {st : Claim}

open Rd
/-- The array s holds the claim st. -/
def Reads (s : Vec) (st : Claim) : Prop := ClaimOk st ∧ Small st.ty ∧ encClaim st = s.toList
/-- The value that st names under the key k. -/
noncomputable def valueOf (o : Ops) (k : Bytes) (st : Claim) : Bytes := match st.ty with
  | .view y w => (o.ro (.key (derive o k (.vtag st.j st.i y w)) (.thash y st.j st.i))).take 64
  | .echo th nm x => (o.ro (.key k (.echo nm st.j st.i th x))).take 32
  | .run rid => (Spec.runHash o k rid st.i st.j).take 192
  | .term rid p h x => encP (termIn (o.ro (.key k (.late rid (lo st.i st.j) (hi st.i st.j) false))) st.i st.j p h x)
theorem reads_some (h : claimRead s.toList = some st) : Reads s st := by
  unfold claimRead at h
  split at h
  · next c => exact Option.some.inj h ▸ choose_spec c
  · cases h
theorem reads_none (h : claimRead s.toList = none) (st : Claim) : ¬ Reads s st := fun c => by
  unfold claimRead at h
  rw [dif_pos ⟨st, c⟩] at h
  cases h
/-- The parts of a type, and the places of all parts of a claim. -/
def tyNo : Ty → Nat | .view .. => 0 | .echo .. => 1 | .run _ => 2 | .term .. => 3
def tyY : Ty → Y | .view y _ => y | .echo y .. => y | .run y => y | .term y .. => y
def tyRest : Ty → Bytes | .view _ w => [wtByte w] | .echo _ nm x => encTn nm ++ encV x | .run _ => [] | .term _ p h x => p :: h :: encP [x]
structure Laid (s : Vec) (st : Claim) : Prop where
  zero : rd s 0 = 5
  name : Has s 1 (bytesOf st.name)
  i : rd s 65 = st.i.val
  j : rd s 66 = st.j.val
  fp : Has s 67 st.fp
  ty : rd s 131 = tyNo st.ty
  y : Has s 132 (bytesOf (tyY st.ty))
  rest : Has s 196 (tyRest st.ty)
  tau : Has s (196 + (tyRest st.ty).length) st.tau
  len : s.size = 196 + (tyRest st.ty).length + st.tau.length
theorem hear_y (y : Y) : (bytesOf y).length = 64 := by simp [bytesOf]
theorem laid_iff (hf : st.fp.length = 64) : encClaim st = s.toList ↔ Laid s st := by
  have t : encTy st.ty = tyNo st.ty :: (bytesOf (tyY st.ty) ++ tyRest st.ty) := by
    cases st.ty <;> simp only [encTy, tyNo, tyY, tyRest, List.cons_append, List.nil_append, List.append_assoc, List.append_nil]
  have e : encClaim st = 5 :: (bytesOf st.name ++ st.i.val :: st.j.val :: (st.fp ++ tyNo st.ty :: (bytesOf (tyY st.ty) ++ (tyRest st.ty ++ st.tau)))) := by
    rw [encClaim, t]; simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [eq_comm, whole, e]
  simp only [has_cons, Has.append, List.length_cons, List.length_append, hear_y, hf, Nat.zero_add, Nat.reduceAdd]
  refine ⟨fun ⟨⟨a, b, c, d, f, g, h, k, m⟩, l⟩ => ⟨a.2, b, c.2, d.2, f, g.2, h, k, m, by omega⟩, fun h => ?_⟩
  have := h.len
  exact ⟨⟨⟨by omega, h.zero⟩, h.name, ⟨by omega, h.i⟩, ⟨by omega, h.j⟩, h.fp, ⟨by omega, h.ty⟩, h.y, h.rest, h.tau⟩, by omega⟩
theorem Reads.laid (h : Reads s st) : Laid s st := (laid_iff h.1.1.1).1 h.2.2
theorem hear_chal (c : Sig.NP Int) : (encChal c).length = 256 := by simp [encChal, tab]
theorem hear_chals (cs : List (Sig.NP Int)) : (cs.flatMap encChal).length = 256 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, hear_chal, List.length_cons]; omega
theorem tn_len {nm : Tn} (h : ∀ cs, nm = .gv cs → cs.length ≤ 6) : 1 ≤ (encTn nm).length ∧ (encTn nm).length ≤ 1538 := by
  cases nm
  case gv cs => have := h cs rfl; simp only [encTn, List.length_cons, hear_chals]; omega
  all_goals exact ⟨by decide, by decide⟩
theorem claim_lens (h : ClaimOk st) (m : Small st.ty) : 41 ≤ (tyRest st.ty).length + st.tau.length ∧ (tyRest st.ty).length ≤ 300000 ∧
    32 ≤ st.tau.length ∧ st.tau.length ≤ 192 := by
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  cases ty
  case view => have t : Octs 64 tau := h.2; have := t.1; simp only [tyRest, List.length_cons, List.length_nil]; omega
  case run => have t : Octs 192 tau := h.2; have := t.1; simp only [tyRest, List.length_nil]; omega
  case term => have t : Octs 45 tau := h.2.1; have := t.1; simp only [tyRest, List.length_cons, length_encP, List.length_nil, lenP]; omega
  case echo y n x =>
    have t : Octs 32 tau := h.2.1
    have := t.1; have := tn_len m.1; have := m.2.1; have := m.2.2; have := lenP_le x.p.length
    have := length_encV (v := x) (n := (x.p.length, x.q.length)) ⟨rfl, rfl⟩
    simp only [tyRest, List.length_append] at *; omega
theorem Reads.facts (h : Reads s st) : rd s 65 = st.i.val ∧ rd s 66 = st.j.val ∧ (229 ≤ s.size ∧ s.size < 2 ^ 20) ∧
    (32 ≤ st.tau.length ∧ st.tau.length ≤ 192) ∧ (slice s (s.size - st.tau.length) st.tau.length).toList = st.tau := by
  have l := h.laid
  have z := l.len
  have c := claim_lens h.1 h.2.1
  refine ⟨l.i, l.j, by omega, c.2.2, ?_⟩
  rw [show s.size - st.tau.length = 196 + (tyRest st.ty).length by omega]
  exact l.tau.slice
theorem claim_short {b : Bytes} (h : b.length < 229) : claimRead b = none := by
  cases e : claimRead b with
  | none => rfl
  | some st =>
    have := (reads_some (s := b.toArray) e).facts.2.2.1.1
    rw [List.size_toArray] at this; omega
theorem pack_enc : ∀ l : List FP, packP l = encP l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [packP, encP, pack_enc l]; rfl
theorem ten_spec {b : Bytes} : (readTen b ≠ [] → (readTen b).length = 10 ∧ encP (readTen b) = b) ∧
    ∀ y : List FP, y.length = 10 → encP y = b → readTen b ≠ [] := by
  unfold readTen
  split
  · next h =>
    have g := choose_spec h
    exact ⟨fun _ => ⟨g.1, (pack_enc _).symm.trans g.2⟩, fun _ _ _ c => by have := g.1; rw [c] at this; cases this⟩
  · next h => exact ⟨fun c => absurd rfl c, fun y a c => absurd ⟨y, a, (pack_enc y).trans c⟩ h⟩
theorem term_len (b : Big) (i k : Place) (p h : Nat) (x : FP) : (termIn b i k p h x).length = 10 := by simp [termIn, tab]
theorem Reads.value (h : Reads s st) (f : st.Form) (k : Bytes) :
    (valueOf o k st).length = st.tau.length ∧ (Agrees o k st ↔ valueOf o k st = st.tau) := by
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  cases ty
  case view => have t : Octs 64 tau := h.1.2; exact ⟨(length_take' _ _).trans t.1.symm, eq_comm⟩
  case echo => have t : Octs 32 tau := h.1.2.1; exact ⟨(length_take' _ _).trans t.1.symm, eq_comm⟩
  case run => have t : Octs 192 tau := h.1.2; exact ⟨(length_take' _ _).trans t.1.symm, eq_comm⟩
  case term y p n x =>
    have t : Octs 45 tau := h.1.2.1
    have g := ten_spec.1 (show readTen tau ≠ [] from f.2.2)
    dsimp only [valueOf, Agrees]
    refine ⟨by rw [length_encP, term_len, t.1]; rfl, fun c => c ▸ g.2, fun c => encP_inj (g.1.trans (term_len ..).symm) (g.2.trans c.symm)⟩
end Threshold.JPf
