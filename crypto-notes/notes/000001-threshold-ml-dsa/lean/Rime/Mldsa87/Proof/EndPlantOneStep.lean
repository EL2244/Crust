import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.EndPlantOneGame
import Rime.Mldsa87.Proof.EndPlantOneRoute
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal.One
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (new : Bool)
abbrev TagL (ρ : Row) (T : ℕ) := Tags (Tag ρ T) (Pt ρ) (Ent ρ) (Fin ρ.K)
def below : (y : PCall ρ T ⊕ Bytes) → TagL ρ T →
    Prog (Bytes ⊕ PZ ρ T) (CV ρ T) (Two (PReply ρ T) (fun _ => Out) y × TagL ρ T) :=
  Hop.under (fun _ : Bytes => Out) (host (Prod.fst : Pt ρ → Dig) (ρ.K / 2 ^ 535) new)
section
variable (G : (c : Bytes ⊕ PZ ρ T) → CV ρ T c)
def part : (z : PZ ρ T) → PV ρ T z := fun z => G (.inr z)
theorem fixed_second (p : Prog (PZ ρ T) (PV ρ T) α) : fixed G (second (V₀ := fun _ : Bytes => Out) p) = fixed (part G) p :=
  fixed_via _ (fun _ => rfl) p
def answers (l : TagL ρ T) : (y : PQ ρ T) → y.Rep
  | .ask x => G (.inr (.inl (if new then found Prod.fst (part G) x l else .inl x)))
  | .read t c => if t ∈ l.map (·.1) then some (G (.inr (.inr (t, c)))) else none
  | .side y => G (.inl y)
theorem fixed_below (l : TagL ρ T) (y : PQ ρ T) : fixed G ((pVia y).serve (below new) l) = .pure (answers new G l y, l) := by
  cases y with
  | ask x =>
    refine (congrArg (fixed G) (serve_call (below new) (Sum.inl (Plant.Call.ask x)) l)).trans ?_
    exact (fixed_second G _).trans (fixed_ask _ _ _ new x l)
  | read t c =>
    refine (congrArg (fixed G) (serve_call (below new) (Sum.inl (Plant.Call.read t c)) l)).trans ?_
    refine (fixed_second G _).trans ?_
    by_cases e : t ∈ l.map (·.1)
    · rw [answers, if_pos e]; exact fixed_read _ _ _ new c e
    · rw [answers, if_neg e]; exact fixed_shut _ _ _ new c e
  | side y => rfl
theorem fixed_served (l : TagL ρ T) (q : PProg ρ T α) :
    fixed G ((q.via pVia).serve (below new) l) = (fixed (answers new G l) q).map (·, l) := by
  induction q with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine (congrArg (fixed G) (serve_seq (below new) (pVia y) (fun r => (k r).via pVia) l)).trans ?_
    rw [fixed_bind, fixed_below, PMF.pure_bind]; exact ih _
end

def Opened (ω : Whole) (sl : Slots ρ T) (l : TagL ρ T) : Prop :=
  ∀ r, r ∈ l ↔ ∃ tk d, sl tk = some d ∧ r = ((ω, tk, d), claimOf ω tk d)
theorem named_some {γ : B 55 → B 9} {sl : Slots ρ T} {mu : Dig} {a} (h : named γ sl mu = some a) :
    Named a.1 mu (γ (head mu)) ∧ sl a.1 = some a.2 := by
  unfold named at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem named_none {γ : B 55 → B 9} {sl : Slots ρ T} {mu : Dig} (h : named γ sl mu = none) (tk : Fin T) (d : Data ρ) :
    ¬ (Named tk mu (γ (head mu)) ∧ sl tk = some d) := by
  unfold named at h; split_ifs at h with e; exact fun k => e ⟨(tk, d), k⟩
theorem spot_some {d : Data ρ} {c : Coins ρ} {x : Fin ρ.K → Bytes} {y : Bytes} {k} (h : spot d c x y = some k) : x k = y := by
  unfold spot at h; split_ifs at h with e; cases h; exact e.choose_spec.2.2
theorem claim_named {ω : Whole} {tk : Fin T} {d : Data ρ} {x : Pt ρ} {e} (h : claimOf ω tk d x e ≠ none) :
    Named tk x.1 (ω.1 (head x.1)) := by
  unfold claimOf at h; split_ifs at h with a
  exacts [a.2, (h rfl).elim]
variable (g : (z : Deep ρ T) → z.Ans Cn) {ω : Whole} {sl : Slots ρ T} {l : TagL ρ T}
def entry (a : Place ρ T) : Ent ρ := (g (.seed a), g (.coins a))
theorem place_eq (y : Bytes) : (tabsP O g ω new).place sl y = if y.length = 1088 then (named ω.1 sl (toDig y)).bind fun a =>
    if Lat.Good ρ.V a.2.A then (spotAt a.2 (toDig y) (entry g (ω, a.2, a.1, toDig y)) y).map
      fun k => g (.own (ω, a.2, a.1, toDig y) k) else none else none := rfl
theorem place_no_point {y : Bytes} (h : pointOf (ρ := ρ) y = none) : (tabsP O g ω new).place sl y = none := by
  rw [place_eq]; split_ifs
  · refine Option.bind_eq_none_iff.2 fun a _ => ?_
    split_ifs
    · cases c : spotAt a.2 (toDig y) (entry g (ω, a.2, a.1, toDig y)) y with
      | none => rfl
      | some k => exact (pointOf_none h (toDig y, (cells a.2.A ρ.hidden (aim a.2.A a.2.a.total k (g (.seed (ω, a.2, a.1, toDig y)) k).2
          (g (.seed (ω, a.2, a.1, toDig y)) k).1)).w1) (by have := spot_some c; exact this)).elim
    · rfl
  · rfl
theorem pull_found (hT : T ≤ 2 ^ 72) (ho : Opened ω sl l) (x : Pt ρ) :
    (pull g (.inr (.inl (found Prod.fst (part (pull g)) x l))) : Out) =
      ((tabsP O g ω new).place sl (ptB (ρ := ρ) x)).getD (g (.old (.f (ptB (ρ := ρ) x)))) := by
  rw [place_eq, if_pos (ptB_length x), toDig_ptB]
  cases hn : named ω.1 sl x.1 with
  | none =>
    rw [found_none]; · rfl
    intro r hr
    obtain ⟨tk, d, hs, rfl⟩ := (ho r).1 hr
    exact not_not.1 fun k => named_none hn tk d ⟨claim_named k, hs⟩
  | some a =>
    obtain ⟨hN, hs⟩ := named_some hn
    have one : ∀ r ∈ l, r.2 x (part (pull g) (.inr (r.1, x.1))) ≠ none → r = ((ω, a.1, a.2), claimOf ω a.1 a.2) := by
      intro r hr k
      obtain ⟨tk, d, hd, rfl⟩ := (ho r).1 hr
      obtain rfl : tk = a.1 := named_unique hT (claim_named k) hN
      obtain rfl : d = a.2 := Option.some.inj (hd.symm.trans hs)
      rfl
    have e : (if Lat.Good ρ.V a.2.A then (spotAt a.2 x.1 (entry g (ω, a.2, a.1, x.1)) (ptB (ρ := ρ) x)).map
        fun k => (g (.own (ω, a.2, a.1, x.1) k) : Out) else none) =
        (claimOf ω a.1 a.2 x (entry g (ω, a.2, a.1, x.1))).map fun k => g (.own (ω, a.2, a.1, x.1) k) := by
      unfold claimOf
      by_cases b : Lat.Good ρ.V a.2.A
      · rw [if_pos b, if_pos ⟨b, hN⟩]
      · rw [if_neg b, if_neg fun k => b k.1]; rfl
    rw [Option.bind_some]
    refine Eq.trans ?_ (congrArg (Option.getD · _) e).symm
    cases c : claimOf ω a.1 a.2 x (entry g (ω, a.2, a.1, x.1)) with
    | none =>
      rw [found_none]; · rfl
      intro r hr
      refine not_not.1 fun k => k ?_
      rw [one r hr k]; exact c
    | some k => rw [found_some (r := ((ω, a.1, a.2), claimOf ω a.1 a.2)) _ _ c ((ho _).2 ⟨a.1, a.2, hs, rfl⟩) one]; rfl
theorem gives (hT : T ≤ 2 ^ 72) (ho : Opened ω sl l) :
    Gives (plantSrc O ω) (answers new (pull g) l) (tabsP O g ω new) sl := by
  have ent {tk d} (h : sl tk = some d) (mu) : fixed (answers new (pull g) l) (pEntry ω tk d mu) = .pure (entry g (ω, d, tk, mu)) := by
    have m : (ω, tk, d) ∈ l.map (·.1) := List.mem_map.2 ⟨_, (ho _).2 ⟨tk, d, h, rfl⟩, rfl⟩
    rw [pEntry, fixed_map]
    refine (congrArg (PMF.map _) (fixed_call (PQ.read (ω, tk, d) mu))).trans ((PMF.pure_map _ _).trans ?_)
    rw [answers, if_pos m]; rfl
  refine ⟨fun h => rfl, fun y => ?_, fun y => ?_, fun tk d h mu => ?_, fun tk d h mu => ?_, fun tk d h mu => ?_,
    fun tk d h mu b => ?_, fun tk d h mu p => ?_, fun _ _ => rfl, Iff.rfl⟩
  · have rd : (tabsP O g ω new).read sl y = if new = true then ((tabsP O g ω new).place sl y).getD ((tabsP O g ω new).base y)
        else (tabsP O g ω new).base y := if_congr Iff.rfl rfl rfl
    have base : (tabsP O g ω new).base y = if y.length = 64 then ω.2 (toB64 y) else g (.old (.f y)) := rfl
    rw [rd, base]
    show fixed _ (if y.length = 64 then _ else _) = _
    by_cases e : y.length = 64
    · rw [if_pos e, if_pos e, place_eq, if_neg (show ¬ y.length = 1088 by omega), Option.getD_none, ite_self]; rfl
    rw [if_neg e, if_neg e]
    cases hp : pointOf (ρ := ρ) y with
    | none =>
      rw [place_no_point O new g hp, Option.getD_none, ite_self]
      exact congrArg PMF.pure (if_pos (show NoPt ρ y from hp))
    | some x =>
      obtain rfl := pointOf_some hp
      refine congrArg PMF.pure ?_
      cases new
      · rfl
      · exact (pull_found O true g hT ho x).trans (if_pos rfl).symm
  · rw [place_eq]
    show fixed _ (if y.length = 1088 then _ else _) = _
    by_cases e : y.length = 1088
    swap; · simp only [if_neg e]; rfl
    simp only [if_pos e]
    cases hn : named ω.1 sl (toDig y) with
    | none => rfl
    | some a =>
      rw [Option.elim_some]
      by_cases b : Lat.Good ρ.V a.2.A
      · rw [if_pos b, fixed_map, ent (named_some hn).2, PMF.pure_map]
        exact congrArg PMF.pure (decide_eq_decide.2 (by rw [Option.bind_some, if_pos b, ne_eq, ne_eq, Option.map_eq_none_iff]))
      · rw [if_neg b]
        exact congrArg PMF.pure (decide_eq_false (by rw [Option.bind_some, if_neg b]; exact fun k => k rfl)).symm
  · show fixed _ ((fun (e : Ent ρ) k => (e.1 k).1) <$> pEntry ω tk d mu) = _
    rw [fixed_map, ent h, PMF.pure_map]; rfl
  · show fixed _ ((fun (e : Ent ρ) k => (e.1 k).2) <$> pEntry ω tk d mu) = _
    rw [fixed_map, ent h, PMF.pure_map]; rfl
  · show fixed _ ((fun e : Ent ρ => e.2) <$> pEntry ω tk d mu) = _
    rw [fixed_map, ent h, PMF.pure_map]; rfl
  · show fixed _ (_ <$> sample _) = _
    rw [fixed_map, fixed_sample]
    exact congrArg (PMF.map · _) (funext fun f => decide_eq_decide.2 Iff.rfl)
  · show fixed _ (pEntry ω tk d mu >>= _) = _
    rw [fixed_bind, ent h, PMF.pure_bind, fixed_sample]; rfl
end Rime.Mldsa87.Ideal.One
