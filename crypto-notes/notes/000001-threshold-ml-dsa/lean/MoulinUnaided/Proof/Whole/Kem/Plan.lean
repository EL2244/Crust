import MoulinUnaided.Whole.Pairwise.Kem
open Common Common.ExpandA Common.Hop Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset
open scoped ENNReal
open Common (Two laws lazy aside avg Tab)
open Common (Layer Game odds)
open Common.Hop (val)
variable {Z Y Q' β : Type} {V : Z → Type} {W : Y → Type} {R' : Q' → Type}

abbrev Table := (Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600 → Out) × (Spot → ExpandA.Stream)
def Table.at (t : Table) : (s : Site) → Val s | .inl x => t.1 x | .inr p => t.2 p
def Table.part (t : Table) : Tab Ans
  | .inl y => if h : ∃ x : Shared.Gauss.B 33 ⊕ Shared.Gauss.B 1600, x.elim List.ofFn List.ofFn = y then some (t.1 h.choose) else none
  | .inr p => some (t.2 p)
def Kem.at (K : Kem) (t : Table) : Pairwise.Kem :=
  ⟨fun w => eval t.at (K.gen w), fun y m => eval t.at (K.enc y m), fun y c => eval t.at (K.dec y c),
    K.key, K.ct⟩
abbrev Low (V : Z → Type) := Prog (Hash ⊕ Z) (Two Ans V)
abbrev Mid (R' : Q' → Type) (V : Z → Type) (W : Y → Type) := Prog (Q' ⊕ (Hash ⊕ Z) ⊕ Y) (Two R' (Two (Two Ans V) W))
def fixLow (τ : Tab Ans) : (z : Hash ⊕ Z) → Low V (Two Ans V z)
  | .inl z => (τ z).elim (call (Sum.inl z)) pure | .inr z => call (Sum.inr z)
def fixMid (τ : Tab Ans) : (y : Q' ⊕ (Hash ⊕ Z) ⊕ Y) → Mid R' V W (Two R' (Two (Two Ans V) W) y)
  | .inr (.inl (.inl z)) => (τ z).elim (call (Sum.inr (Sum.inl (Sum.inl z)))) pure
  | .inr (.inl (.inr z)) => call (Sum.inr (Sum.inl (Sum.inr z)))
  | .inr (.inr y) => call (Sum.inr (Sum.inr y)) | .inl y => call (Sum.inl y)
def Frozen : Prop := ∀ (Z Y Q' β ω : Type) (V : Z → Type) (W : Y → Type) (R' : Q' → Type) ν μ
  (h : (x : Q') → ω → PMF (R' x × ω)) (fin : β → ω → ℝ≥0∞) (p : Mid R' V W β) s,
  Hop.val h fin (aside (laws (laws law ν) μ) p) s =
    avg (unif Table) fun t => Hop.val h fin (aside (laws (laws law ν) μ) (p.via (fixMid t.part))) s
def FrozenGame : Prop := ∀ (Z : Type) (V : Z → Type) ν (p : Low V Bool), lazy (laws law ν) p (fun _ => none) true =
  avg (unif Table) fun t => lazy (laws law ν) (p.via (fixLow t.part)) (fun _ => none) true
def Moved : Prop := ∀ (Z Y D β γ : Type) (V : Z → Type) (W : Y → Type) (U : D → Type) ν μ (q : Prog Hash Ans γ)
  (d : γ → (x : D) → Prog Hash Ans (U x)) (p : γ → Mid (Two U Ans) V W β),
  let out (p : Mid (Two U Ans) V W β) : Mid (Two U Ans) V W β := p.via fun
    | .inr (.inl (.inl z)) => call (Sum.inl (Sum.inr z)) | .inr (.inl (.inr z)) => call (Sum.inr (Sum.inl (Sum.inr z)))
    | .inr (.inr y) => call (Sum.inr (Sum.inr y)) | .inl y => call (Sum.inl y)
  let side {δ : Type} (q : Prog Hash Ans δ) : Mid Nothing V W δ := q.via fun z => call (Sum.inr (Sum.inl (Sum.inl z)))
  lazy law (q >>= fun c => (aside (laws (laws law ν) μ) (out (p c))).via fun | .inl x => d c x | .inr z => call z) (fun _ => none) =
    fixed (fun _ => ()) (aside (laws (laws law ν) μ) (side q >>= fun c => (p c).via fun
      | .inl (.inl x) => side (d c x) | .inl (.inr z) => call (Sum.inr (Sum.inl (Sum.inl z)))
      | .inr y => call (Sum.inr y)))
def side (K : Pairwise.Kem) (real : Bool) (D : Bytes × Bytes × Block → Prog Bytes (fun _ => Option Block) Bool) : ℝ := odds do
  let w ← sample (unif (Wide × Block × Block)); let k := K.gen w.1; let c := K.enc k.1 w.2.1
  (D (k.1, c.1, if real then c.2 else w.2.2)).via fun y => pure (if y = c.1 then none else some (K.dec k.2 y))
end MoulinUnaided.Whole.Pairwise.KemCode
