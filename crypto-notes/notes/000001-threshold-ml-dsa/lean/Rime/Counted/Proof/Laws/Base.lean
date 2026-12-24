import Common.HintMlwe.Proof.Sample
import Rime.Counted.Proof.Laws.Near
import Rime.Counted.Proof.Laws.On
import Rime.Counted.Proof.Laws.Plan
open Common.HintMlwe Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each lazy_each lazy_call mean_side split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call each)
open Rime.Shake (spot)
open Rime.Wide (Spot Full Poly fill ntt intt rej)
variable (x : Caps) {Z β : Type} {V : Z → Type}

theorem spot_inj : Injective spot := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ e
  obtain ⟨u, v⟩ := List.append_inj e (by simp [B.bytes])
  have h : a = a' := List.ofFn_injective u
  simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at v
  have := r.2; have := r'.2; have := s.2; have := s'.2
  subst h
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
theorem choose_spot (p : Spot) (h : ∃ q, spot q = spot p) : h.choose = p := spot_inj h.choose_spec
theorem lazy_two {ν : (z : Z) → PMF (V z)} {z z' : Z} (c : z' ≠ z) (f : V z → V z' → β) :
    lazy ν (.ask z fun a => .ask z' fun b => .ret (f a b)) (fun _ => none) = (ν z).bind fun a => (ν z').map (f a) :=
  (lazy_ask_none _ rfl).trans (congrArg _ (funext fun _ => lazy_ask_none _ (update_of_ne c ..)))

abbrev Fine := Piece ⊕ Ora x.T ⊕ Spot ⊕ Bool × Spot
abbrev FineV : Fine x → Type := Two (Piece.Ans x.L) (Two Ora.Ans (Two (fun _ => Wide.Poly) fun _ => Full))
def fineLaw : (w : Fine x) → PMF (FineV x w) := laws (Piece.law x.L) (laws Ora.law (laws (fun _ => unif _) fun _ => unif _))
abbrev Deep := Prog (Fine x) (FineV x)
variable {x} in
abbrev typed (z : Ora x.T) : Fine x := .inr (.inl z)
abbrev entry (p : Spot) : Fine x := .inr (.inr (.inl p))
abbrev full (b : Bool) (p : Spot) : Fine x := .inr (.inr (.inr (b, p)))
def fullLaw : (p : Piece) → PMF (p.Ans x.L)
  | .xof y => @ite _ (∃ p, spot p = y) (propDecidable _) ((unif Full).map (·.1)) (unif _) | p => p.law x.L
variable (ρ₀ : Option Key)
def filled (p : Spot) : Deep x Wide.Stream :=
  .ask (entry x p) fun a => .ask (full x (ρ₀ ≠ some p.1) p) fun u => .ret (Wide.fill (ntt a) u.1)
def back : (p : Piece) → Deep x (p.Ans x.L)
  | .str y => .ask (typed (x.C.sort y)) fun a => .ask (.inl (.str y)) fun u => .ret (x.C.fill _ a u)
  | .xof y => @dite _ (∃ p, spot p = y) (propDecidable _) (fun h => filled x ρ₀ h.choose) fun _ => call (R := FineV x) (.inl (.xof y))
  | .long k => call (R := FineV x) (.inl (.long k)) | .bits k n => call (R := FineV x) (.inl (.bits k n))
theorem back_spot (p : Spot) : back x ρ₀ (.xof (spot p)) = filled x ρ₀ p := by rw [back, dif_pos ⟨p, rfl⟩, choose_spot]
def backOwner : Fine x → Piece | .inl p => p | .inr (.inl z) => .str (x.C.code z) | .inr (.inr (.inl p)) | .inr (.inr (.inr (_, p))) => .xof (spot p)
def backUses (p : Piece) (w : Fine x) : Prop := backOwner x w = p ∧ ∀ q, w = full x true q → ρ₀ ≠ some q.1
theorem back_parts (row : x.ρ ∈ Rime.rows) : Parts All (fullLaw x) (fineLaw x) (back x ρ₀) (backUses x ρ₀) where
  apart _ _ _ _ _ a b := a.1.symm.trans b.1
  only p _ := by
    rcases p with y | y | k | ⟨k, n⟩
    · exact ⟨⟨congrArg _ (code_sort x y), nofun⟩, fun _ => ⟨⟨rfl, nofun⟩, fun _ => trivial⟩⟩
    · rcases Classical.em (∃ p, spot p = y) with ⟨p, rfl⟩ | h
      · rw [back_spot]
        refine ⟨⟨rfl, nofun⟩, fun _ => ⟨⟨rfl, fun q e => ?_⟩, fun _ => trivial⟩⟩
        simp only [full, Sum.inr.injEq, Prod.mk.injEq, decide_eq_true_eq] at e
        exact e.2 ▸ e.1
      · rw [back, dif_neg h]; exact Only.call ⟨rfl, nofun⟩
    all_goals exact Only.call ⟨rfl, nofun⟩
  law p _ := by
    rcases p with y | y | k | ⟨k, n⟩
    · exact (lazy_two (ν := fineLaw x) (z := typed (x.C.sort y)) (z' := .inl (.str y)) nofun (x.C.fill _)).trans ((sound x row).law _ (sort_ne x y))
    · rcases Classical.em (∃ p, spot p = y) with ⟨p, rfl⟩ | h
      · rw [back_spot, fullLaw, if_pos ⟨p, rfl⟩]; exact (lazy_two (ν := fineLaw x) (z := entry x p) (z' := full x _ p) nofun fun a u => Wide.fill (ntt a) u.1).trans fill_law
      · rw [back, dif_neg h, fullLaw, if_neg h]; exact lazy_call _
    all_goals exact lazy_call _
theorem back_worth (F) (p : Piece) : ∃ v, worth F (back x ρ₀ p) = some v := by
  rcases p with y | y | k | ⟨k, n⟩
  · exact ⟨_, rfl⟩
  · rcases Classical.em (∃ p, spot p = y) with ⟨p, rfl⟩ | h
    · rw [back_spot]; exact ⟨_, rfl⟩
    · rw [back, dif_neg h]; exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩
def backOf (F : (w : Fine x) → FineV x w) (p : Piece) : p.Ans x.L := (back_worth x ρ₀ F p).choose
theorem worth_back (F p) : worth F (back x ρ₀ p) = some (backOf x ρ₀ F p) := (back_worth x ρ₀ F p).choose_spec
theorem backOf_spot (F p) : backOf x ρ₀ F (.xof (spot p)) = Wide.fill (ntt (F (entry x p))) (F (full x (ρ₀ ≠ some p.1) p)).1 :=
  Option.some.inj ((worth_back ..).symm.trans (by rw [back_spot]; rfl))
theorem entry_back (F p) : intt (rej (backOf x ρ₀ F (.xof (spot p)))) = F (entry x p) := by
  rw [backOf_spot, Wide.rej_fill, Wide.leftInverse]
theorem near_pieces (p : Piece) : Nigh (fullLaw x p) (p.law x.L) (1 / 2 ^ 1400) := by
  rcases p with y | y | k | ⟨k, n⟩
  · exact .refl _
  · rw [fullLaw]; split_ifs; exacts [nigh_full, .refl _]
  all_goals exact .refl _

def streamsAt (rho : Key) : Deep x Wide.Patch := each 6 fun r => each 5 fun s => (·.1) <$> call (R := FineV x) (full x true (rho, r, s))
def keptAt (A : Mat) : Option Key → Deep x Wide.Patch
  | none => pure 0 | some rho => (fun u r s => Wide.fill (ntt (A r s)) (u r s)) <$> streamsAt x rho
def layAt (A : Mat) : Option Key → PMF Wide.Patch | none => pure 0 | some _ => patch A
theorem kept_only (A) : Only (fun w => ∃ q, w = full x true q ∧ ρ₀ = some q.1) (keptAt x A ρ₀) := by
  cases ρ₀
  · trivial
  · exact Only.map _ (Only.each fun _ => Only.each fun _ => Only.map _ (Only.call ⟨_, rfl, rfl⟩))
theorem kept_near (A) : Nigh (lazy (fineLaw x) (keptAt x A ρ₀) fun _ => none) (layAt A ρ₀) ((6 : ℕ) * ((5 : ℕ) * (1 / 2 ^ 1400))) := by
  rcases ρ₀ with _ | rho
  · exact .refl _
  rw [keptAt, lazy_map, layAt, patch, streamsAt, lazy_each (fun r w => ∃ s, w = full x true (rho, r, s))
    (fun r => Only.each fun s => Only.map _ (Only.call ⟨s, rfl⟩)) (by rintro _ _ _ ⟨_, rfl⟩ ⟨_, e⟩; cases e; rfl),
    show unif Wide.Patch = _ from unif_any.trans each_unif.symm]
  refine Nigh.map (Nigh.each fun r => ?_) _
  rw [lazy_each (fun s w => w = full x true (rho, r, s)) (fun s => Only.map _ (Only.call rfl)) (by rintro _ _ _ rfl e; cases e; rfl),
    show unif (Fin 5 → Wide.Stream) = _ from unif_any.trans each_unif.symm]
  refine Nigh.each fun s => ?_
  rw [lazy_map, lazy_call]; exact nigh_full
theorem kept_worth (A F) : worth F (keptAt x A ρ₀) = some (ρ₀.elim 0 fun rho r s => Wide.fill (ntt (A r s)) (F (full x true (rho, r, s))).1) := by
  cases ρ₀
  · rfl
  · exact worth_map (worth_each fun _ => worth_each fun _ => rfl) _
end Rime.Counted.Laws
