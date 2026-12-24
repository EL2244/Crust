import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.LocalFlow
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.Prep
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def landedSums (k : ℕ) (r : Broadcast G) : List Moulin.Fp := (List.range k).map fun j => (r.sum j).1

def BesideFields (k : ℕ) (fs fs' : alloc.vec.Vec wire.Field) : Prop :=
  ∃ n : Usize, n.val = k ∧ ∃ f, wire.Field.revealed n = ok f ∧ fs'.val = f :: fs.val

def SumsAt (ld : Received) (k : ℕ) (r : Broadcast G) : Prop :=
  Received.values field.Fp.Insts.Moulin_majority_fullFieldScalar ld 0#usize ⦃ v =>
    (∀ a ∈ v.val, FpOk a) ∧ v.val.map fpOf = landedSums k r ⦄

def sizesDealt (sz : dealt.Sizes) (b : Bool) : ℕ := if b then sz.kept.val else sz.signs.val + sz.masks.val

def SizesFit (sz : dealt.Sizes) (x : dealt.Points) : Prop :=
  (x.plain : alloc.vec.Vec field.Fp).val ≠ [] →
    sizesDealt sz false ≤ (x.plain : alloc.vec.Vec field.Fp).val.length ∧
    sz.kept.val ≤ (x.kept : alloc.vec.Vec field.Fp).val.length ∧
    (∀ a ∈ (x.plain : alloc.vec.Vec field.Fp).val, FpOk a) ∧ ∀ a ∈ (x.kept : alloc.vec.Vec field.Fp).val, FpOk a

def SizesMade (sz : dealt.Sizes) (x : dealt.Points) (c : program.Program) (y : dealt.Points) : Prop :=
  ((x.plain : alloc.vec.Vec field.Fp).val = [] →
    (∀ pt, Prog.Is c (Prog.start true pt sz.signs.val (sizesDealt sz))) ∧ y = x) ∧
  ((x.plain : alloc.vec.Vec field.Fp).val ≠ [] →
    Prog.Is c (Prog.start false (Prog.ptsOf ((x.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt sz false) ++
      (x.kept : alloc.vec.Vec field.Fp).val.take sz.kept.val) (sizesDealt sz)) sz.signs.val (sizesDealt sz)) ∧
    (y.plain : alloc.vec.Vec field.Fp).val = (x.plain : alloc.vec.Vec field.Fp).val.drop (sizesDealt sz false) ∧
    y.plain_q = x.plain_q ∧ y.kept = x.kept ∧ y.kept_q = x.kept_q)

abbrev DealOwn := ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
  ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)))

structure DealOk (I : prep.Running Self) (x : Self) (s : S) (sz : dealt.Sizes) (more : alloc.vec.Vec wire.Field)
    (data : alloc.vec.Vec (alloc.vec.Vec U8))
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop) (Rel : Self → S → Prop) (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop)
    (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    (deals : dealt.Deals) (own : Option DealOwn) (dl : alloc.vec.Vec (alloc.vec.Vec U8)) (f : alloc.vec.Vec wire.Field)
    (n : Usize) : Prop where
  (sizes : sz.deals = ok deals)
  (room : sz.room = ok n)
  (fields : ∃ a, I.quorum x = ok a ∧ dealt.Deals.fields deals a.val = ok f)
  (dealing : prep.dealing I x deals = ok (own, dl))
  (fits : f.val.length + more.val.length ≤ Usize.max ∧ dl.val.length + data.val.length ≤ Usize.max)
  (round : ∀ fs' dt', fs'.val = f.val ++ more.val → dt'.val = dl.val ++ data.val → Flight fs' dt' s b echo lists spread step)
  (taking : ∀ fs' x' s' ld y, fs'.val = f.val ++ more.val → Rel x' s' → Out fs' ld s' y →
    prep.taking I x' deals own ld n ⦃ pts => SizesFit sz pts ⦄)

omit X in
theorem prep_vec_clone {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone c v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := v.slice) fun _ _ => hc _)
  simp [alloc.vec.CloneVec.clone, e, ← h]
omit X in
theorem prep_field_clone (fl : wire.Field) : wire.Field.Insts.CoreCloneClone.clone fl = ok fl := by
  simp [wire.Field.Insts.CoreCloneClone.clone, prep_vec_clone wire.Vector.Insts.CoreCloneClone (fun _ => rfl),
    wire.Name.Insts.CoreCloneClone.clone, quorum.Side.Insts.CoreCloneClone.clone, Std.lift,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, prep_vec_clone core.clone.CloneU8 (fun _ => rfl)]
omit X in
theorem prep_branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T End) = ok (.Continue x) := rfl
omit X in
theorem prep_branch_err {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T End) = ok (.Break (.Err e)) := rfl
omit X in
theorem prep_residual_err (T : Type) (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame End) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

omit X in
theorem meets_post {T₁ T L₁ L β : Type} {Y : Tables} {line₁ : L₁ → Line} {line : L → Line}
    {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L₁ → β → Prop} {R : T → L → β → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L₁)} {k : T₁ × L₁ → Aeneas.Std.Result (T × L)} {p : Prg β} {l : Line}
    (h₁ : Meets Y line₁ kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → ∃ t' L', k (t, L₁) = .ok (t', L') ∧ line L' = line₁ L₁ ∧ R t' L' a)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t' L', k (t, L₁) = .ok (t', L') ∧ line L' = line₁ L₁ ∧ kind t' h) :
    Meets Y line kind (c₁ >>= k) p l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have h₁ := h₁ hg
  rcases he : exec Y p.run l with ⟨(h | b) | _ | _, l'⟩ <;> rw [he] at h₁
  · obtain ⟨t, L₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], by rw [hl', hl], hkind⟩
  · obtain ⟨t, L₁, hc, hl, hR⟩ := h₁
    obtain ⟨t', L', hk', hl', hR'⟩ := hok t L₁ b hR
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], by rw [hl', hl], hR'⟩
  · intro ho
    obtain ⟨t, L₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], by rw [hl', hl], h, hkind⟩
  · trivial
end Refine.MoulinMajorityFull
