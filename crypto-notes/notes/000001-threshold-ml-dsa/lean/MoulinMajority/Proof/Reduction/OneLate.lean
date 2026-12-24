import Moulin.Proof.Chain.OneLate
import MoulinMajority.Proof.Reduction.OneBase
import MoulinMajority.Proof.Reduction.Plan
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes
open Moulin.Proof Moulin.Proof.OneKey MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Common
open Moulin.Proof.Chain hiding below toOne Ask Ask.Reply Ask.isOra Ask.f Ask.opens Ask.use Inner moves toCore simulate reply toKey toSis coreBound bound Bound reading Profiles ideal single late code core Cells Splits Tests Moves Plants Guards Dithers Tilts Sets Swaps Ends
open MoulinMajority.Reduction
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable {Z : Type} {V : Z → Type} (C : Caps)

def midStep (ω₀ : Option Omega) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .publish, k => ideal C .moved .publish k
  | .use u, k => step C (.use u) k
  | x, k => keygenFree C ω₀ x k
def mid (s₀ : Option Pair) (ω₀ : Option Omega) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .key cls, l => if l.length < 1 then
      (fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩])) <$> s₀.elim (sample keyLaw) pure
    else pure (none, l)
  | x, l => answer (one C) (midStep C ω₀) x l
theorem mid_none : mid C none none = answer (one C) (ideal C .moved) := by
  have e : midStep C none = ideal C .moved := by
    funext x k
    cases x with
    | publish => rfl
    | use u => rfl
    | _ => exact (if_pos rfl).symm
  funext x l
  cases x with
  | key cls => rfl
  | _ => simp only [mid, e]

def Kept (ω₀ : Option Omega) (x : Step) (k k' : KeyState) : Prop := (x ≠ .seed 0 → omega0 k' = omega0 k) ∧
  (x = .seed 0 → omega0 k = none ∧ ∃ ω, omega0 k' = some ω ∧ ∀ ω' ∈ ω₀, ω' = ω)
theorem moves_kept (g : (z : Z) → V z) (ω₀ : Option Omega) (x : Step) (k : KeyState) :
    ∀ r ∈ (fixed g (keygenFree C ω₀ x k)).support, ∀ y ∈ r, Kept ω₀ x k y.2 := by
  have none' (r : Option (x.Value × KeyState)) (hr : r ∈ (PMF.pure none).support) : ∀ y ∈ r, Kept ω₀ x k y.2 := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
  intro r hr
  cases x with
  | publish => exact none' r hr
  | use u => exact none' r hr
  | mask j rid =>
    simp only [keygenFree] at hr
    split_ifs at hr with h
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨D, -, rfl⟩ := hr
      rintro _ ⟨⟩
      refine ⟨fun _ => ?_, nofun⟩
      simp only [omega0, List.lookup_append]
      rcases List.lookup 0 k.runs with _ | x
      · rcases j with _ | j <;> rfl
      · rfl
    · exact none' r hr
  | seed j =>
    simp only [keygenFree] at hr
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rw [e] at hr
    · exact none' r hr
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨ω, hω, rfl⟩ := hr
      rintro _ ⟨⟩
      refine ⟨fun n => ?_, fun n => ?_⟩
      · simp only [omega0, KeyState.put, lookup_put, if_neg fun h : 0 = j => n (h ▸ rfl)]
      · obtain rfl : j = 0 := by simpa using n
        refine ⟨by simp [omega0, e], ω, by simp [omega0, KeyState.put, lookup_put, e], ?_⟩
        rintro ω' ⟨⟩
        exact ((PMF.mem_support_pure_iff ..).1 hω).symm
    · exact none' r hr
  | sums j =>
    simp only [keygenFree] at hr
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rw [e] at hr <;> try exact none' r hr
    rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨Xi, -, rfl⟩ := hr
    rintro _ ⟨⟩
    refine ⟨fun _ => ?_, nofun⟩
    simp only [omega0, KeyState.put, lookup_put]
    split_ifs with h
    · subst h; simp [e]
    · rfl
variable (g : (z : Ora) → z.Ans)
theorem midStep_kept (ω₀ : Option Omega) (x : Step) (k : KeyState) :
    ∀ r ∈ (fixed g (midStep C ω₀ x k)).support, ∀ y ∈ r, Kept ω₀ x k y.2 := by
  cases x with
  | publish =>
    intro r hr
    simp only [midStep, ideal] at hr
    split at hr
    · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨A, -, U, -, rfl⟩ := hr
      rintro _ ⟨⟩; exact ⟨fun _ => rfl, nofun⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
  | use u =>
    intro r hr
    simp only [midStep, step] at hr
    split at hr
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_ | a, -, rfl⟩ := hr
      · simp
      · rintro _ ⟨⟩; exact ⟨fun _ => rfl, nofun⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
  | _ => exact moves_kept C g ω₀ _ k
theorem midStep_same (ω₀ : Option Omega) (x : Step) (k : KeyState) (h : x = .seed 0 → omega0 k ≠ none ∨ k.runs.lookup 0 = none) :
    midStep C ω₀ x k = midStep C none x k := by
  cases x with
  | seed j =>
    simp only [midStep, keygenFree]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · rcases j with _ | j
      · simpa [omega0, e] using h rfl
      · rfl
    · rfl
  | _ => rfl

theorem mid_cases (s₀ : Option Pair) (ω₀ : Option Omega) (x : Call) (l : List KeyState) :
    ∀ r ∈ (fixed g (mid C s₀ ω₀ x l)).support, r.2 = l ∨ (l = [] ∧ ∃ k, r.2 = [k]) ∨
      ∃ j y k a, l[j]? = some k ∧ some a ∈ (fixed g (midStep C ω₀ y k)).support ∧ r.2 = l.set j a.2 := by
  intro r hr
  cases x with
  | ora z => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
  | key cls =>
    simp only [mid] at hr
    split_ifs at hr with h
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨s, -, rfl⟩ := hr
      obtain rfl : l = [] := by simpa using h
      exact .inr (.inl ⟨rfl, _, rfl⟩)
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
  | under j y =>
    simp only [mid, answer] at hr
    split at hr
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_ | a, ha, rfl⟩ := hr
      exacts [.inl rfl, .inr (.inr ⟨j, y, _, a, ‹_›, ha, rfl⟩)]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
variable {α : Type} (fin : α → List KeyState → ℝ≥0∞) (p : Prog Call Call.Reply α)
theorem late_key : val (fun x l => fixed g (mid C none none x l)) fin p [] =
    avg keyLaw fun s => val (fun x l => fixed g (mid C (some s) none x l)) fin p [] := by
  refine val_late keyLaw (fun _ => True) (· ≠ []) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩)
    (fun x l _ h => ⟨fun s => ?_, fun r hr => ?_⟩) (fun x l _ h => ?_) p [] trivial
  · cases x with
    | key cls => simp only [mid, if_neg (show ¬ l.length < 1 by simpa using h)]
    | _ => rfl
  · rcases mid_cases C g _ _ x l r hr with e | ⟨e, -⟩ | ⟨j, y, k, a, -, -, e⟩
    exacts [e ▸ h, (h e).elim, by simpa [e] using h]
  · obtain rfl : l = [] := not_not.1 h
    cases x with
    | key cls =>
      refine .inr ⟨rfl, fun s r hr => ?_⟩
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp
    | _ => exact .inl fun _ => rfl
theorem late_omega (s : Pair) : val (fun x l => fixed g (mid C (some s) none x l)) fin p [] =
    avg (unif Omega) fun ω => val (fun x l => fixed g (mid C (some s) (some ω) x l)) fin p [] := by
  have keep (ω₀ x) (l : List KeyState) (h : l.length ≤ 1) : ∀ r ∈ (fixed g (mid C (some s) ω₀ x l)).support, r.2.length ≤ 1 := by
    intro r hr
    rcases mid_cases C g _ _ x l r hr with e | ⟨-, k, e⟩ | ⟨j, y, k, a, -, -, e⟩ <;> simp [e, h]
  have same (ω₀ x) (k : KeyState) (h : x = .under 0 (.seed 0) → omega0 k ≠ none ∨ k.runs.lookup 0 = none) :
      fixed g (mid C (some s) ω₀ x [k]) = fixed g (mid C (some s) none x [k]) := by
    rcases x with z | cls | ⟨_ | j, y⟩
    case under.zero => simp only [mid, answer, List.getElem?_cons_zero, midStep_same C ω₀ y k fun e => h (e ▸ rfl)]
    all_goals rfl
  refine val_late (unif Omega) (·.length ≤ 1) (fun l => ∃ k, l = [k] ∧ omega0 k ≠ none)
    (fun x l h => ⟨keep none x l h, fun ω => keep ω x l h⟩) ?_ (fun x l hl h => ?_) p [] (Nat.zero_le _)
  · rintro x _ - ⟨k, rfl, h⟩
    refine ⟨fun ω => same ω x k fun _ => .inl h, fun r hr => ?_⟩
    rcases mid_cases C g _ _ x _ r hr with e | ⟨e, -⟩ | ⟨_ | j, y, k', a, e', ha, e⟩
    · exact ⟨k, e, h⟩
    · simp at e
    · obtain rfl : k = k' := by simpa using e'
      have := midStep_kept C g none y k _ ha a rfl
      exact ⟨a.2, e, fun n => h ((this.1 fun c => h (this.2 c).1).symm.trans n)⟩
    · simp at e'
  · rcases l with _ | ⟨k, _ | ⟨k', l⟩⟩
    · exact .inl fun ω => by cases x <;> rfl
    swap; · simp at hl
    by_cases c : x = .under 0 (.seed 0) → omega0 k ≠ none ∨ k.runs.lookup 0 = none
    · exact .inl fun ω => same ω x k c
    obtain ⟨rfl, c'⟩ := Classical.not_imp.1 c
    rcases e : List.lookup 0 k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · exact (c' (.inr e)).elim
    · refine .inr ⟨by simp only [mid, answer, List.getElem?_cons_zero, midStep, keygenFree, e]; rfl, fun ω r hr => ?_⟩
      simp only [mid, answer, List.getElem?_cons_zero, midStep, keygenFree, e] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨_, rfl, by simp [omega0, KeyState.put, lookup_put, e]⟩
    · exact (c' (.inl (by simp [omega0, e]))).elim
end MoulinMajority.OnBytes
