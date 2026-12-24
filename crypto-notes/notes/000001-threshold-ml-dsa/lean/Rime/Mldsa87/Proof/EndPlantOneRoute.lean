import Common.Hops.Proof.Eval
import Common.Tools.Encoding
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.EndPlantDefs
import Rime.Mldsa87.Proof.EndPlantWorld
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Deep ρ T) → z.Ans Cn)
def tabsP (ω : Whole) (new : Bool) : Tabs ρ T where
  γ h := ω.1 h
  base y := if y.length = 64 then ω.2 (toB64 y) else g (.old (.f y))
  u d tk mu k := (g (.seed (ω, d, tk, mu)) k).1
  offs d tk mu k := (g (.seed (ω, d, tk, mu)) k).2
  coins d tk mu := g (.coins (ω, d, tk, mu))
  own d tk mu k := g (.own (ω, d, tk, mu) k)
  may d := Lemmas.OneRound.Lat.Good ρ.V d.A
  plants := new
  stops := True
  halt _ _ _ := haltLaw O fun _ => none
  sums d tk mu := lateSums O d fun k => (g (.seed (ω, d, tk, mu)) k).1
namespace One

theorem bytes_length (mu : Dig) : mu.bytes.length = 64 := List.length_ofFn
theorem ptB_inj {x x' : Pt ρ} (h : ptB (ρ := ρ) x = ptB (ρ := ρ) x') : x = x' := by
  obtain ⟨a, b⟩ := List.append_inj h ((bytes_length _).trans (bytes_length _).symm)
  refine Prod.ext (List.ofFn_injective a) (funext fun i => ZMod.val_injective 16 ?_)
  exact congrFun (bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (x.2 i)) (fun i => ZMod.val_lt (x'.2 i)) ((w1Encode_form _).symm.trans (b.trans (w1Encode_form _)))) i
theorem ptB_length (x : Pt ρ) : (ptB (ρ := ρ) x).length = 1088 := by
  rw [ptB, List.length_append, bytes_length, w1Encode_form, bitPack_length]
theorem toDig_ptB (x : Pt ρ) : toDig (ptB (ρ := ρ) x) = x.1 := by
  funext i
  have l : i.val < x.1.bytes.length := by rw [bytes_length]; exact i.2
  rw [toDig, ptB, List.getD_append _ _ _ _ l, List.getD_eq_getElem _ _ l]
  exact List.getElem_ofFn ..
theorem pointOf_some {y : Bytes} {x : Pt ρ} (h : pointOf (ρ := ρ) y = some x) : ptB (ρ := ρ) x = y := by
  unfold pointOf at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem pointOf_none {y : Bytes} (h : pointOf (ρ := ρ) y = none) (x : Pt ρ) : ptB (ρ := ρ) x ≠ y := by
  unfold pointOf at h; split_ifs at h with e; exact fun k => e ⟨x, k⟩

def NoPt (ρ : Row) (y : Bytes) : Prop := pointOf (ρ := ρ) y = none

abbrev PZ (ρ : Row) (T : ℕ) := (Pt ρ ⊕ Tag ρ T × Dig × Fin ρ.K) ⊕ Tag ρ T × Dig
abbrev PV (ρ : Row) (T : ℕ) : PZ ρ T → Type := Plant.Cells (Tag ρ T) (Pt ρ) Dig (Ent ρ) (Fin ρ.K) Out
abbrev CV (ρ : Row) (T : ℕ) : Bytes ⊕ PZ ρ T → Type := Two (fun _ : Bytes => Out) (PV ρ T)
def placeOf (t : Tag ρ T) (mu : Dig) : Place ρ T := (t.1, t.2.2, t.2.1, mu)
def route : (c : Bytes ⊕ PZ ρ T) → Y ρ T Cn (CV ρ T c)
  | .inl y => if NoPt ρ y then deep (.old (.f y)) else deep (.spare y)
  | .inr (.inl (.inl x)) => deep (.old (.f (ptB (ρ := ρ) x)))
  | .inr (.inl (.inr c)) => deep (.own (placeOf c.1 c.2.1) c.2.2)
  | .inr (.inr c) => deep (.seed (placeOf c.1 c.2)) >>= fun s => deep (.coins (placeOf c.1 c.2)) >>= fun b => pure (s, b)
def pull : (c : Bytes ⊕ PZ ρ T) → CV ρ T c
  | .inl y => if NoPt ρ y then g (.old (.f y)) else g (.spare y)
  | .inr (.inl (.inl x)) => g (.old (.f (ptB (ρ := ρ) x)))
  | .inr (.inl (.inr c)) => g (.own (placeOf c.1 c.2.1) c.2.2)
  | .inr (.inr c) => (g (.seed (placeOf c.1 c.2)), g (.coins (placeOf c.1 c.2)))
theorem fixed_route (c : Bytes ⊕ PZ ρ T) : fixed g (route c) = .pure (pull g c) := by
  rcases c with y | (x | c) | c
  · simp only [route, pull]; split_ifs <;> rfl
  all_goals rfl
def home (z : Deep ρ T) : Bytes ⊕ PZ ρ T → Prop
  | .inl y => z = .old (.f y) ∧ NoPt ρ y ∨ z = .spare y
  | .inr (.inl (.inl x)) => z = .old (.f (ptB (ρ := ρ) x))
  | .inr (.inl (.inr c)) => z = .own (placeOf c.1 c.2.1) c.2.2
  | .inr (.inr c) => z = .seed (placeOf c.1 c.2) ∨ z = .coins (placeOf c.1 c.2)
theorem placeOf_inj {t t' : Tag ρ T} {mu mu' : Dig} (h : placeOf t mu = placeOf t' mu') : t = t' ∧ mu = mu' := by
  simp only [placeOf, Prod.mk.injEq] at h
  exact ⟨Prod.ext h.1 (Prod.ext h.2.2.1 h.2.1), h.2.2.2⟩
theorem home_unique (z : Deep ρ T) (c c' : Bytes ⊕ PZ ρ T) (h : home z c) (h' : home z c') : c = c' := by
  have f {y y' : Bytes} (e : (Deep.old (.f y) : Deep ρ T) = .old (.f y')) : y = y' := Cell.f.inj (Deep.old.inj e)
  rcases c with y | (x | c) | c <;> rcases c' with y' | (x' | c') | c'
  · rcases h with ⟨rfl, -⟩ | rfl <;> rcases h' with ⟨e, -⟩ | e
    exacts [congrArg _ (f e), (nomatch e), (nomatch e), congrArg _ (Deep.spare.inj e)]
  · rcases h with ⟨rfl, n⟩ | rfl
    exacts [(pointOf_none n x' (f h').symm).elim, nomatch h']
  · rcases h with ⟨rfl, -⟩ | rfl <;> exact nomatch h'
  · rcases h with ⟨rfl, -⟩ | rfl <;> rcases h' with e | e <;> exact nomatch e
  · rcases h' with ⟨rfl, n⟩ | rfl
    exacts [(pointOf_none n x (f h).symm).elim, nomatch h]
  · cases h; rw [ptB_inj (f h')]
  · cases h; exact nomatch h'
  · cases h; rcases h' with e | e <;> exact nomatch e
  · rcases h' with ⟨rfl, -⟩ | rfl <;> exact nomatch h
  · cases h; exact nomatch h'
  · cases h; obtain ⟨e, k⟩ := Deep.own.inj h'
    rw [show c = c' from Prod.ext (placeOf_inj e).1 (Prod.ext (placeOf_inj e).2 k)]
  · cases h; rcases h' with e | e <;> exact nomatch e
  · rcases h' with ⟨rfl, -⟩ | rfl <;> rcases h with e | e <;> exact nomatch e
  · cases h'; rcases h with e | e <;> exact nomatch e
  · cases h'; rcases h with e | e <;> exact nomatch e
  · have k {a a' : Tag ρ T × Dig} (e : placeOf a.1 a.2 = placeOf a'.1 a'.2) : a = a' := Prod.ext (placeOf_inj e).1 (placeOf_inj e).2
    rcases h with rfl | rfl <;> rcases h' with e | e
    exacts [by rw [k (Deep.seed.inj e)], (nomatch e), (nomatch e), by rw [k (Deep.coins.inj e)]]
def law : (c : Bytes ⊕ PZ ρ T) → PMF (CV ρ T c) := laws (fun _ => unif Out) (laws (fun _ => unif Out) fun _ => unif (Ent ρ))
theorem lazy_routed (p : Prog (Bytes ⊕ PZ ρ T) (CV ρ T) α) :
    lazy (Deep.law O) (p.via route) (fun _ => none) = lazy law p fun _ => none := by
  refine lazy_route route home (fun c => ?_) (fun c => ?_) home_unique (fun c => ?_) p
  · rcases c with y | (x | c) | c
    · by_cases e : NoPt ρ y
      · rw [route, if_pos e]; exact fun _ => trivial
      · rw [route, if_neg e]; exact fun _ => trivial
    exacts [fun _ => trivial, fun _ => trivial, fun _ _ => trivial]
  · rcases c with y | (x | c) | c
    · by_cases e : NoPt ρ y
      · rw [route, if_pos e]; exact within_call (Or.inl ⟨rfl, e⟩)
      · rw [route, if_neg e]; exact within_call (Or.inr rfl)
    exacts [within_call rfl, within_call rfl, ⟨.inl rfl, fun _ => ⟨.inr rfl, fun _ => trivial⟩⟩]
  · rcases c with y | (x | c) | c
    · simp only [route]; split_ifs <;> exact lazy_call_fresh _ _
    · exact lazy_call_fresh _ _
    · exact lazy_call_fresh _ _
    · refine Eq.trans ?_ (unif_prod (A := Fin ρ.K → Digits ρ × Offsets) (B := Coins ρ)).symm
      refine (lazy_ask_none _ rfl).trans (congrArg (PMF.bind _) (funext fun s => ?_))
      exact lazy_ask_none (z := Deep.coins (placeOf c.1 c.2)) _ (update_of_ne (a := Deep.coins (placeOf c.1 c.2)) (a' := Deep.seed (placeOf c.1 c.2)) nofun ..)
end One
end Rime.Mldsa87.Ideal
