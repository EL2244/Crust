import Rime.Proof.ExpandA.Plan
import Rime.Proof.HashBytes.Table
import Rime.Proof.Shake.Down
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Shake.Grounding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
variable {G : Setting} {T : Signer G} (C : Whole.Coding T) {X β : Type} (VX : X → Type) (νX : (x : X) → PMF (VX x))
theorem spot_inj : Injective spot := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ e
  obtain ⟨u, v⟩ := List.append_inj e (by simp [B.bytes])
  simp only [List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true] at v
  obtain rfl : a = a' := List.ofFn_injective u
  obtain rfl : r = r' := Fin.ext (by omega)
  obtain rfl : s = s' := Fin.ext (by omega)
  rfl
def placeBy {ι : Type} (e : ι → β) (y : β) : ι ⊕ β := if h : ∃ p, e p = y then .inl h.choose else .inr y
theorem placeBy_pos {ι : Type} {e : ι → β} {y : β} (h : ∃ p, e p = y) : placeBy e y = .inl h.choose := dif_pos h
theorem placeBy_neg {ι : Type} {e : ι → β} {y : β} (h : ¬ ∃ p, e p = y) : placeBy e y = .inr y := dif_neg h
theorem placeBy_inj {ι : Type} (e : ι → β) : Injective (placeBy e) := fun y y' u => by
  unfold placeBy at u
  split_ifs at u with h h'
  · rw [← h.choose_spec, ← h'.choose_spec, Sum.inl.inj u]
  · exact Sum.inr.inj u
abbrev place : Bytes → Wide.Spot ⊕ Bytes := placeBy spot
theorem place_spot (p : Wide.Spot) : place (spot p) = .inl p :=
  (placeBy_pos ⟨p, rfl⟩).trans (congrArg _ (spot_inj (Exists.choose_spec (p := fun q => spot q = spot p) ⟨p, rfl⟩)))
theorem place_inj : Injective place := placeBy_inj _
theorem lawU_pos {L y} (h : ∃ p, spot p = y) : lawU L (.inl y) = (unif Wide.Full).map (·.1) := (lawU.eq_1 L y).trans (if_pos h)
theorem lawU_neg {L y} (h : ¬ ∃ p, spot p = y) : lawU L (.inl y) = unif Wide.Stream := (lawU.eq_1 L y).trans (if_neg h)
def Read (z : Ora T) : Prop := (∃ rho, z = .a rho) ∨ C.sort (C.code z) = z
abbrev Open : Hash ⊕ Ora T ⊕ X → Type := Two (Ans C.L) (Two Ora.Ans VX)
def direct : (z : Hash ⊕ Ora T ⊕ X) → Prog (Hash ⊕ Ora T ⊕ X) (Open C VX) (Open C VX z)
  | .inl z => .ask (.inl z) .ret
  | .inr (.inl z) => if Read C z then (text C z).via fun h => .ask (.inl h) .ret else .ask (.inr (.inl z)) .ret
  | .inr (.inr c) => .ask (.inr (.inr c)) .ret
abbrev Rest : Bytes ⊕ Bytes ⊕ Ora T ⊕ X → Type := Two (fun _ => Wide.Stream) (Two (fun _ => B C.L) (Two Ora.Ans VX))
def restLaw : (z : Bytes ⊕ Bytes ⊕ Ora T ⊕ X) → PMF (Rest C VX z) :=
  laws (fun _ => unif Wide.Stream) (laws (fun _ => unif (B C.L)) (laws Ora.law νX))
abbrev Parts (T : Signer G) (X : Type) := Wide.Spot ⊕ Key ⊕ Bytes ⊕ Bytes ⊕ Ora T ⊕ X
def parted : (z : Hash ⊕ Ora T ⊕ X) → Prog (Parts T X) (Wide.Seen' (Rest C VX)) (Open C VX z)
  | .inl (.inl y) => match place y with | .inl p => .ask (.inl p) .ret | .inr y => .ask (.inr (.inr (.inl y))) .ret
  | .inl (.inr y) => .ask (.inr (.inr (.inr (.inr (.inl (C.sort y)))))) fun a => .ask (.inr (.inr (.inr (.inl y)))) fun r =>
      .ret (C.fill _ a r)
  | .inr (.inl (.a rho)) => .ask (.inr (.inl rho)) .ret
  | .inr z => .ask (.inr (.inr (.inr (.inr z)))) .ret
def partsLaw : (z : Parts T X) → PMF (Wide.Three (Rest C VX) z) :=
  laws (fun _ => unif Wide.Full) (laws (fun _ => unif Mat) (restLaw C VX νX))

abbrev Off := {z : Ora T // ¬ Read C z}
abbrev Small : Hash ⊕ Off C ⊕ X → Type := Two (Ans C.L) (Two (fun z => z.1.Ans) VX)
def small : (z : Hash ⊕ Ora T ⊕ X) → Prog (Hash ⊕ Off C ⊕ X) (Small C VX) (Open C VX z)
  | .inl z => .ask (.inl z) .ret
  | .inr (.inl z) => if h : Read C z then (text C z).via fun h => .ask (.inl h) .ret else .ask (.inr (.inl ⟨z, h⟩)) .ret
  | .inr (.inr c) => .ask (.inr (.inr c)) .ret
def smallLaw : (z : Hash ⊕ Off C ⊕ X) → PMF (Small C VX z) := laws (lawU C.L) (laws (fun z => z.1.law) νX)
def widen : Hash ⊕ Off C ⊕ X → Hash ⊕ Ora T ⊕ X | .inl z => .inl z | .inr (.inl z) => .inr (.inl z.1) | .inr (.inr c) => .inr (.inr c)
def widened : (z : Hash ⊕ Off C ⊕ X) → Open C VX (widen C z) → Small C VX z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem direct_law (p : Prog (Hash ⊕ Ora T ⊕ X) (Open C VX) β) :
    lazy (laws (lawU C.L) (laws Ora.law νX)) (p.via (direct C VX)) (fun _ => none) =
      lazy (smallLaw C VX νX) (p.via (small C VX)) fun _ => none := by
  rw [← tools.tables.1 _ _ β (Small C VX) (Open C VX) (smallLaw C VX νX) (laws (lawU C.L) (laws Ora.law νX)) (widen C) (widened C VX) _
    (by rintro (a | a | a) (b | b | b) e <;> simp_all [widen, Subtype.ext_iff]) (by rintro (a | a | a) <;> exact PMF.map_id _),
    Whole.via_twice]
  congr 2
  funext z
  rcases z with z | z | z
  · rfl
  · simp only [direct, small]
    split_ifs
    · rw [Whole.via_twice]; rfl
    · rfl
  · rfl

abbrev Left (C : Whole.Coding T) (X : Type) := (Wide.Spot ⊕ Bytes) ⊕ Off C ⊕ X
abbrev LeftAns : Left C X → Type := Two (fun _ => Wide.Stream) (Two (fun z => z.1.Ans) VX)
def leftLaw : (z : Left C X) → PMF (LeftAns C VX z) :=
  laws (fun | .inl _ => (unif Wide.Full).map (·.1) | .inr _ => unif Wide.Stream) (laws (fun z => z.1.law) νX)
abbrev Paired : Left C X ⊕ Bytes → Type := Two (LeftAns C VX) fun y => (C.sort y).Ans × B C.L
abbrev Halves : Left C X ⊕ Bytes ⊕ Bytes → Type := Two (LeftAns C VX) (Two (fun y => (C.sort y).Ans) fun _ => B C.L)
def toPaired : Hash ⊕ Off C ⊕ X → Left C X ⊕ Bytes
  | .inl (.inl y) => .inl (.inl (place y)) | .inl (.inr y) => .inr y | .inr z => .inl (.inr z)
def ofPaired : (z : Hash ⊕ Off C ⊕ X) → Paired C VX (toPaired C z) → Small C VX z
  | .inl (.inl _), v => v | .inl (.inr y), v => C.fill (C.sort y) v.1 v.2 | .inr _, v => v
def toParts : Left C X ⊕ Bytes ⊕ Bytes → Parts T X
  | .inl (.inl (.inl p)) => .inl p | .inl (.inl (.inr y)) => .inr (.inr (.inl y))
  | .inl (.inr (.inl z)) => .inr (.inr (.inr (.inr (.inl z.1)))) | .inl (.inr (.inr c)) => .inr (.inr (.inr (.inr (.inr c))))
  | .inr (.inl y) => .inr (.inr (.inr (.inr (.inl (C.sort y))))) | .inr (.inr y) => .inr (.inr (.inr (.inl y)))
def ofParts : (z : Left C X ⊕ Bytes ⊕ Bytes) → Wide.Three (Rest C VX) (toParts C z) → Halves C VX z
  | .inl (.inl (.inl _)), v => v.1 | .inl (.inl (.inr _)), v => v | .inl (.inr (.inl _)), v => v | .inl (.inr (.inr _)), v => v
  | .inr (.inl _), v => v | .inr (.inr _), v => v
def joined (z : Hash ⊕ Off C ⊕ X) : Prog (Parts T X) (Wide.Three (Rest C VX)) (Small C VX z) :=
  ((ofPaired C VX z <$> call (toPaired C z)).via halved).via fun z => ofParts C VX z <$> call (toParts C z)
theorem read_sort (y : Bytes) : Read C (C.sort y) := .inr (by rw [Whole.code_sort])
theorem joined_law (S : C.Sound) (p : Prog (Hash ⊕ Off C ⊕ X) (Small C VX) β) :
    lazy (partsLaw C VX νX) (p.via (joined C VX)) (fun _ => none) = lazy (smallLaw C VX νX) p fun _ => none := by
  have a := tools.tables.1 _ _ β (Small C VX) (Paired C VX) (smallLaw C VX νX) (laws (leftLaw C VX νX)
    fun y => (C.sort y).law.bind fun v => (unif (B C.L)).map (v, ·)) (toPaired C) (ofPaired C VX) p
    (by rintro ((y | y) | y) ((y' | y') | y') e <;> simp_all [toPaired, place_inj.eq_iff]) (by
      rintro ((y | y) | z)
      · refine (PMF.map_id _).trans ?_
        show leftLaw C VX νX (.inl (place y)) = lawU C.L (.inl y)
        by_cases h : ∃ p, spot p = y
        · rw [place, placeBy_pos h, lawU_pos h]; rfl
        · rw [place, placeBy_neg h, lawU_neg h]; rfl
      · refine Eq.trans ?_ (S.law _ (Whole.sort_ne C y))
        exact (PMF.map_bind ..).trans (congrArg _ (funext fun v => PMF.map_comp ..))
      · exact PMF.map_id _)
  have b := tools.tables.2.2.1 (Left C X) Bytes β (LeftAns C VX) (leftLaw C VX νX) (fun y => (C.sort y).Ans) (fun _ => B C.L)
    (fun y => (C.sort y).law) (fun _ => unif _) (p.via fun z => ofPaired C VX z <$> call (toPaired C z))
  have c := tools.tables.1 _ _ β (Halves C VX) (Wide.Three (Rest C VX))
    (laws (leftLaw C VX νX) (laws (fun y => (C.sort y).law) fun _ => unif _)) (partsLaw C VX νX) (toParts C) (ofParts C VX)
    ((p.via fun z => ofPaired C VX z <$> call (toPaired C z)).via halved) (by
      rintro (((x | x) | x | x) | x | x) (((y | y) | y | y) | y | y) e <;>
        simp only [toParts, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at e <;> try (subst e; rfl)
      · rw [Subtype.ext e]
      · exact absurd (e ▸ read_sort C y) x.2
      · exact absurd (e ▸ read_sort C x) y.2
      · rw [Whole.sort_inj C e]) (by rintro (((x | x) | x | x) | x | x) <;> first | exact PMF.map_id _ | rfl)
  rw [← a, ← b, ← c, Whole.via_twice, Whole.via_twice]
  congr 2
  funext z
  rw [joined, Whole.via_twice]
end Rime.Shake.Grounding
