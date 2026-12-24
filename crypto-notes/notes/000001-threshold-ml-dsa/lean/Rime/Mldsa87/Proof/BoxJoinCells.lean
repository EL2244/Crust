import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxJoinBase
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Functions
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {α : Type}
abbrev At (W : World ρ.n) := Fin W.qC × Dig
abbrev Sp (W : World ρ.n) := At W ⊕ Ideal.Cell ρ W.qC
abbrev SV (W : World ρ.n) (Cn : Type) : Sp W → Type := Two (fun _ => Dig) (Ideal.Cell.Ans Cn)
abbrev spLaw (W : World ρ.n) (Cn : Type) [Fintype Cn] [Nonempty Cn] : (z : Sp W) → PMF (SV W Cn z) :=
  laws (fun _ => unif Dig) Ideal.Cell.law
abbrev SP (W : World ρ.n) (Cn : Type) := Prog (Sp W) (SV W Cn)
def inner (z : Ideal.Cell ρ W.qC) : SP W Cn (z.Ans Cn) := call (Sum.inr z)
def outer (c : At W) : SP W Cn Dig := call (Sum.inl c)
def route : (z : Deep ρ W) → SP W Cn z.Ans
  | .f y => inner (.f y)
  | .gm h => inner (.gm h)
  | .entry tk mu => inner (.seed (none, tk, mu)) >>= fun s => (fun k => (s k).1, ·) <$> outer (tk, mu)
  | .offsets tk mu => (fun s k => (s k).2) <$> inner (.seed (none, tk, mu))
instance : (z : Sp W) → Countable (SV W Cn z)
  | .inl _ | .inr (.f _) | .inr (.gm _) | .inr (.seed _) | .inr (.coins _) | .inr (.own _) | .inr (.dice _) => inferInstance
def down (g : (z : Sp W) → SV W Cn z) : (z : Deep ρ W) → z.Ans
  | .f y => g (.inr (.f y))
  | .gm h => g (.inr (.gm h))
  | .entry tk mu => (fun k => (g (.inr (.seed (none, tk, mu))) k).1, g (.inl (tk, mu)))
  | .offsets tk mu => fun k => (g (.inr (.seed (none, tk, mu))) k).2
omit [Fintype Cn] [Nonempty Cn] in
theorem fixed_route (g : (z : Sp W) → SV W Cn z) (p : D ρ W α) : fixed g (p.via route) = fixed (down g) p :=
  fixed_via (fun z => by cases z <;> first | rfl | exact PMF.pure_bind ..) p

abbrev UL (W : World ρ.n) : At W ⊕ At W → Type := Two (fun _ => Mixes ρ × Dig) fun _ => Fin ρ.K → Offsets
abbrev UR (W : World ρ.n) : At W ⊕ At W → Type := Two (fun _ => Fin ρ.K → Digits ρ × Offsets) fun _ => Dig
instance : (x : At W ⊕ At W) → Fintype (UL W x) | .inl _ | .inr _ => inferInstance
instance : (x : At W ⊕ At W) → Nonempty (UL W x) | .inl _ | .inr _ => inferInstance
instance : (x : At W ⊕ At W) → Fintype (UR W x) | .inl _ | .inr _ => inferInstance
instance : (x : At W ⊕ At W) → Nonempty (UR W x) | .inl _ | .inr _ => inferInstance
def regroup : ((x : At W ⊕ At W) → UR W x) ≃ ((x : At W ⊕ At W) → UL W x) where
  toFun g | .inl x => (fun k => (g (.inl x) k).1, g (.inr x)) | .inr x => fun k => (g (.inl x) k).2
  invFun g | .inl x => fun k => ((g (.inl x)).1 k, g (.inr x) k) | .inr x => (g (.inl x)).2
  left_inv g := funext fun | .inl _ | .inr _ => rfl
  right_inv g := funext fun | .inl _ | .inr _ => rfl
def placeL : Deep ρ W → Ideal.Cell ρ W.qC ⊕ (At W ⊕ At W)
  | .f y => .inl (.f y) | .gm h => .inl (.gm h) | .entry tk mu => .inr (.inl (tk, mu)) | .offsets tk mu => .inr (.inr (tk, mu))
def readL : (z : Deep ρ W) → Two (Ideal.Cell.Ans Cn) (UL W) (placeL z) → z.Ans | .f _ | .gm _ | .entry .. | .offsets .. => id
def placeR : Sp W → Ideal.Cell ρ W.qC ⊕ (At W ⊕ At W)
  | .inl x => .inr (.inr x) | .inr (.seed (none, x)) => .inr (.inl x) | .inr z => .inl z
def readR : (z : Sp W) → Two (Ideal.Cell.Ans Cn) (UR W) (placeR z) → SV W Cn z
  | .inl _ | .inr (.seed (none, _)) | .inr (.seed (some _, _)) | .inr (.f _) | .inr (.gm _) | .inr (.coins _) | .inr (.own _)
  | .inr (.dice _) => id
theorem placeL_inj : Injective (placeL (W := W)) := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all [placeL]
theorem placeR_inj : Injective (placeR (W := W)) := by
  rintro (_ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _) (_ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _) h <;> simp_all [placeR]
theorem keep (G : Given) (p : D ρ W α) :
    lazy (spLaw W Cn) (p.via route) (fun _ => none) = lazy Deep.law p fun _ => none := by
  have a := G.tools.tables.1 _ _ α _ _ Deep.law (laws Ideal.Cell.law fun x => unif (UL W x)) placeL (readL (Cn := Cn)) p placeL_inj
    (by rintro (_ | _ | _ | _) <;> exact PMF.map_id _)
  have b := G.tools.tables.1 _ _ α _ _ (spLaw W Cn) (laws Ideal.Cell.law fun x => unif (UR W x)) placeR readR (p.via route) placeR_inj
    (by rintro (_ | _ | _ | ⟨_ | _, _⟩ | _ | _ | _) <;> exact PMF.map_id _)
  rw [← a, ← b, G.kit.wholes, G.kit.wholes, ← @unif_map_equiv _ _ (_) inferInstance (_) (_) regroup, PMF.bind_map]
  refine congrArg₂ PMF.bind rfl (funext fun g => congrArg (lazy _ · _) ?_)
  simp only [via_via]
  exact congrArg p.via (funext fun | .f _ | .gm _ | .entry .. | .offsets .. => rfl)
end Rime.Mldsa87.Box.Join
