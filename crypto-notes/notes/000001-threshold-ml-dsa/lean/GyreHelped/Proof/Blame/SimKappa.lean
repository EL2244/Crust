import GyreHelped.Proof.Blame.SimDefs
import GyreHelped.Proof.Layer.Lists
/-! # Public blame, simulation: the true hidden values behind the reduction's state

`kappa1` takes a state of `hEngine`'s run to the law of a state of `oEngine`'s run. It keeps every field that the two runs
share: the public values, the sent messages, the keys and pads that the parties draw alike, the coordinators' seeds, the
rows and the opened rows. It sets only what the true run computes and never shows: an honest signer's key mask
`ρⱼ = Sⱼ - δⱼ`, its key tags, and its dealt values. Dealt values of a sent message are read off the message; those of the
messages not yet sent are uniform among the values that the public corrections fix. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (weight)
open Common.Subgaussian (pi)
open scoped BigOperators

variable {N r : ℕ}

section Kappa
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

/-- The honest signers of a batch that have not sent a row. -/
def unsent (B : Batch N r) (t : Attempt N r) (row : Row) : Finset (Fin N) :=
  (B.S \ Γ.C).filter fun j => t.sent j row = none

/-- The dealt values that a message of signer `j` shows, under its challenge. -/
def dealtOf (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r) : Msg N r :=
  let c := rowChal row (t.chalOf Γ j)
  (m.1 - toRow (8 • scale c (weight B.S j • (B.pub.delta j + (B.sg j).rho))),
    fun i => m.2.1 i - 8 • combine c fun k => ((B.sg j).keyTags k).1 i,
    m.2.2 - 8 • combine c fun k => ((B.sg j).keyTags k).2)

/-- The dealt values of signer `j` on a row that are known: a corrupt signer's coins, or what its sent message shows. -/
def knownDealt (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) : Msg N r :=
  if j ∈ Γ.C then (t.sg j).dealt row else match t.sent j row with
    | some m => dealtOf Γ B t j row m
    | none => 0

/-- The honest dealt values of one row: read off the sent messages, and uniform among those that the corrections fix for
the signers that have not sent it. -/
def rowDraw (B : Batch N r) (t : Attempt N r) (X : Vec 6 Fq) (row : Row) : PMF (Fin N → Msg N r) :=
  let U := unsent Γ B t row
  let sR : Vec 6 Fq := X - t.pub.handed row - ∑ j ∈ B.S \ U, (knownDealt Γ B t j row).1
  let sT : Fin N → Tag r := fun i =>
    mac (B.sg i).key X + (t.sg i).pads row - t.pub.corr i row - ∑ j ∈ B.S \ U, (knownDealt Γ B t j row).2.1 i
  (affU U sR).bind fun R => (affU U sT).map fun τ => fun j => if j ∈ U then
      (R j, τ j, mac B.co.key (R j) + macTags B.co.tagKey B.S (τ j) + t.co j row - t.pub.corr0 j row)
    else knownDealt Γ B t j row

/-- The attempt whose honest dealt values are `D`. A tag share for a signer outside the batch is read by nothing, and stays
as the parties drew it. -/
def withDealt (C : Finset (Fin N)) (B : Batch N r) (t : Attempt N r) (D : Row → Fin N → Msg N r) : Attempt N r :=
  { t with sg := fun j => if j ∈ B.S \ C then
      ⟨fun row => ((D row j).1, fun i => if i ∈ B.S then (D row j).2.1 i else ((t.sg j).dealt row).2.1 i, (D row j).2.2),
        (t.sg j).pads⟩ else t.sg j }

/-- The true coins of an attempt behind the reduction's: the honest dealt values of each row. -/
def kAtt (B : Batch N r) (t : Attempt N r) (X : Row → Vec 6 Fq) : PMF (Attempt N r) :=
  (pi fun row => rowDraw Γ B t (X row) row).map (withDealt Γ.C B t)

/-- The honest key masks: `ρⱼ = Sⱼ - δⱼ`. -/
def rhoOf (B : Batch N r) (j : Fin N) : Vec 5 Fq := if j ∈ B.S \ Γ.C then sh j - B.pub.delta j else (B.sg j).rho

/-- The honest key tags: uniform among those that the key corrections fix, the coordinator's part solved. -/
def ktDraw (B : Batch N r) : PMF (Fin N → Fin 256 → (Fin N → Tag r) × Tag r) :=
  let ρ := ∑ j ∈ B.S, weight B.S j • rhoOf Γ sh B j
  let s : Fin 256 → Fin N → Tag r := fun k i => mac (B.sg i).key (toRow (scale (Pi.single k 1) ρ)) + (B.sg i).keyPads k -
    B.pub.keyCorr i k - ∑ j ∈ B.S ∩ Γ.C, ((B.sg j).keyTags k).1 i
  (affU (B.S \ Γ.C) s).map fun kt j => if j ∈ B.S \ Γ.C then fun k =>
      (kt j k, mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • rhoOf Γ sh B j))) +
        macTags B.co.tagKey B.S (kt j k) + B.co.keyPads j k - B.pub.keyCorr0 j k)
    else (B.sg j).keyTags

/-- The batch whose honest key masks are `ρⱼ = Sⱼ - δⱼ` and whose honest key tags are `kt`. A key tag for a signer outside
the batch is read by nothing, and stays as the parties drew it. -/
def withKt (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) : Batch N r :=
  { B with sg := fun j => if j ∈ B.S \ Γ.C then ⟨rhoOf Γ sh B j,
      fun k => (fun i => if i ∈ B.S then (kt j k).1 i else ((B.sg j).keyTags k).1 i, (kt j k).2),
      (B.sg j).key, (B.sg j).keyPads⟩ else B.sg j }

/-- The true coins of a batch behind the reduction's: honest key masks and key tags, and each attempt's dealt values. -/
def kBat (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) : PMF (Batch N r) :=
  (ktDraw Γ sh B).bind fun kt => ((withKt Γ sh B kt).attempts.zipIdx.mapM fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)).map
    fun atts => { withKt Γ sh B kt with attempts := atts }

/-- **The true run's state behind `hEngine`'s.** -/
def kappa1 (z : State N r × (Hidden × Opened)) : PMF (State N r × (Hidden × Opened)) :=
  (z.1.zipIdx.mapM fun p => kBat Γ sh p.1 fun a => z.2.1 (p.2, a)).map (·, z.2)
end Kappa


section Same
/-- Two attempts agree on all that the parties show and read, apart from honest dealt values. -/
def SameA (C : Finset (Fin N)) (t t' : Attempt N r) : Prop :=
  t'.d = t.d ∧ t'.co = t.co ∧ t'.pub = t.pub ∧ t'.started = t.started ∧ t'.under = t.under ∧ t'.sent = t.sent ∧
    t'.took = t.took ∧ t'.got = t.got ∧ (∀ j, (t'.sg j).pads = (t.sg j).pads) ∧ ∀ j ∈ C, t'.sg j = t.sg j

/-- Two batches agree on all that the parties show and read, apart from honest key masks, key tags and dealt values. -/
def SameB (C : Finset (Fin N)) (B B' : Batch N r) : Prop :=
  B'.S = B.S ∧ B'.honest = B.honest ∧ B'.co = B.co ∧ B'.pub = B.pub ∧ B'.requests = B.requests ∧
    B'.bindings = B.bindings ∧ B'.top = B.top ∧ B'.cert = B.cert ∧
    (∀ j, (B'.sg j).key = (B.sg j).key ∧ (B'.sg j).keyPads = (B.sg j).keyPads) ∧ (∀ j ∈ C, B'.sg j = B.sg j) ∧
    List.Forall₂ (SameA C) B.attempts B'.attempts

theorem sameA_refl (C : Finset (Fin N)) (t : Attempt N r) : SameA C t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem kAtt_same {B : Batch N r} {t : Attempt N r} {X : Row → Vec 6 Fq} :
    ∀ t' ∈ (kAtt Γ B t X).support, SameA Γ.C t t' := by
  intro t' ht'
  simp only [kAtt, PMF.support_map] at ht'
  obtain ⟨D, -, rfl⟩ := ht'
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ?_, fun j hj => ?_⟩
  · simp only [withDealt]; split <;> rfl
  · simp only [withDealt]; rw [if_neg fun h => (mem_sdiff.1 h).2 hj]

theorem mapM_forall₂ {α β : Type} {f : α → PMF β} {R : α → β → Prop} (hf : ∀ a, ∀ b ∈ (f a).support, R a b)
    (l : List α) : ∀ l' ∈ (l.mapM f).support, List.Forall₂ R l l' := by
  induction l with
  | nil => intro l' h; rw [Layer.mapM_nil', PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact .nil
  | cons a l ih =>
    intro l' h
    rw [Layer.mapM_cons', PMF.mem_support_bind_iff] at h
    obtain ⟨b, hb, h⟩ := h
    rw [PMF.support_map] at h
    obtain ⟨ys, hys, rfl⟩ := h
    exact .cons (hf a b hb) (ih ys hys)

theorem forall₂_zipIdx_aux {α β : Type} {R : α → β → Prop} (l : List α) (n : ℕ) (l' : List β)
    (h : List.Forall₂ (fun (p : α × ℕ) b => R p.1 b) (l.zipIdx n) l') : List.Forall₂ R l l' := by
  induction l generalizing n l' with
  | nil => cases h; exact .nil
  | cons a l ih =>
    cases h with
    | cons h1 h2 => exact .cons h1 (ih (n + 1) _ h2)

theorem forall₂_zipIdx {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun (p : α × ℕ) b => R p.1 b) l.zipIdx l') : List.Forall₂ R l l' := forall₂_zipIdx_aux l 0 l' h

theorem kBat_same {B : Batch N r} {Xb : ℕ → Row → Vec 6 Fq} : ∀ B' ∈ (kBat Γ sh B Xb).support, SameB Γ.C B B' := by
  intro B' hB'
  simp only [kBat, PMF.mem_support_bind_iff, PMF.support_map] at hB'
  obtain ⟨kt, -, atts, hatts, rfl⟩ := hB'
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ?_, fun j hj => ?_, ?_⟩
  · simp only [withKt]; split <;> exact ⟨rfl, rfl⟩
  · simp only [withKt]; rw [if_neg fun h => (mem_sdiff.1 h).2 hj]
  · have h := mapM_forall₂ (R := fun (p : Attempt N r × ℕ) t' => SameA Γ.C p.1 t')
      (fun p t' ht' => kAtt_same Γ t' ht') _ atts hatts
    clear hatts
    show List.Forall₂ (SameA Γ.C) B.attempts atts
    exact forall₂_zipIdx h

end Same
end GyreHelped.Blame
