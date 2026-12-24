import Moulin.Proof.Lines.Chain.OnePlant
import Moulin.Proof.Lines.Chain.OneTest
import Moulin.Proof.Lines.Rows.Games
open Common Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey.Mix
export Moulin.Proof.Lines.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal

variable (C : Caps)
theorem step_like {x : Step} (hx : x ≠ .publish) (k : KeyState) (sh : Option (Quotient × Vec 6 Fp)) :
    step C x { k with shown := sh } =
      Option.map (fun r => (r.1, { k with shown := sh, runs := r.2.runs, tries := r.2.tries })) <$> step C x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases x with
  | publish => exact (hx rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | use u =>
    rcases live with _ | ⟨pk, T⟩
    · rfl
    · simp only [step, Functor.map_map]
      congr 1; funext r; cases r <;> rfl
end Moulin.Proof.Lines.OneKey.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.OneKey.Mix
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable (C : Caps) (g : (z : Ora) → z.Ans)

theorem ideal_tested {x : Step} (hx : x ≠ .publish) (k : KeyState) : ideal C .tested x k = step C x k := by
  cases x with
  | publish => exact (hx rfl).elim
  | use u => rfl
  | _ => exact if_neg Form.noConfusion
theorem lost_stays (x : Call) (l : List KeyState) (h : Lost l) :
    ∀ r ∈ (fixed g (answer (one C) (step C) x l)).support, Lost r.2 := by
  obtain ⟨k, rfl, hs, hl⟩ := h
  intro r hr
  have same {v : x.Reply} (hr : r ∈ (PMF.pure (v, [k])).support) : Lost r.2 := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨k, rfl, hs, hl⟩
  cases x with
  | ora z => exact same hr
  | key cls => exact same hr
  | under j y =>
    rcases j with _ | j
    swap; · exact same hr
    simp only [answer, List.getElem?_cons_zero] at hr
    by_cases hy : y = .publish
    · subst hy
      obtain ⟨cls, s, runs, _ | sh, live, tries⟩ := k
      · exact (hs rfl).elim
      have : step C .publish ⟨cls, s, runs, some sh, live, tries⟩ = pure none := by
        simp only [step]; rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
      rw [this] at hr; exact same hr
    · rw [show step C y k = _ from step_like C hy k k.shown, fixed_map, fixed_map, PMF.map_comp,
        PMF.mem_support_map_iff] at hr
      obtain ⟨_ | a, -, rfl⟩ := hr
      exacts [⟨k, rfl, hs, hl⟩, ⟨_, rfl, hs, hl⟩]
theorem test_step (x : Call) (l l' : List KeyState) (F F' : x.Reply × List KeyState → ℝ≥0∞) (h : Alike l l')
    (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s t, Alike s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed g (answer (one C) (step C) x l)) F ≤ avg (fixed g (answer (one C) (ideal C .tested) x l')) F' := by
  have same (v : x.Reply) : avg (PMF.pure (v, l)) F ≤ avg (PMF.pure (v, l')) F' := by
    rw [avg_pure, avg_pure]; exact hF _ _ _ h
  rcases h with ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl, sh, rfl, hs, hr, hp⟩
  · cases x with
    | ora z => exact same _
    | under j y => exact same _
    | key cls =>
      simp only [answer, one, List.length_nil, Nat.lt_one_iff, if_true, fixed_map, fixed_sample']
      exact avg_le_maps _ _ hF fun s h => ⟨rfl, .inr ⟨_, _, rfl, rfl, none, rfl, Iff.rfl, key_range s h, fun n => (n rfl).elim⟩⟩
  cases x with
  | ora z => exact same _
  | key cls => exact same _
  | under j y =>
    rcases j with _ | j
    swap; · exact same _
    simp only [answer, List.getElem?_cons_zero]
    by_cases hy : y = .publish
    · subst hy
      obtain ⟨cls, s, runs, shown, live, tries⟩ := k
      simp only [step, ideal]
      rcases hω : List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩
      · exact same none
      · exact same none
      rcases shown with _ | shown
      · obtain rfl := hs.1 rfl
        simp only [fixed_map, fixed_bind, fixed_sample', fixed_pure, avg_map, avg_bind', avg_pure]
        exact avg_mono' _ fun A => opens_le (k := ⟨cls, s, runs, none, live, tries⟩) hr A _ F F' zero hF
      · rcases sh with _ | sh
        · exact (Option.some_ne_none _ (hs.2 rfl)).elim
        exact same none
    · rw [ideal_tested C hy, step_like C hy k sh, show step C y k = _ from step_like C hy k k.shown]
      simp only [fixed_map, PMF.map_comp]
      refine avg_le_maps _ _ hF ?_
      rintro (_ | a) -
      exacts [⟨rfl, .inr ⟨_, _, rfl, rfl, sh, rfl, hs, hr, hp⟩⟩, ⟨rfl, .inr ⟨_, _, rfl, rfl, sh, rfl, hs, hr, hp⟩⟩]
theorem tests : Tests := by
  intro C B
  rw [signs, single, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover Ora.law fun g => ?_)
  simp only [fixed_play, fixed_pure, avg_pure]
  refine val_le_lost Alike Lost (lost_stays C _) ?_ (test_last _) (test_step C _) _ _ _ (.inl ⟨rfl, rfl⟩)
  rintro o _ ⟨k, rfl, -, hl⟩
  exact verdict_dead _ o hl
end Moulin.Proof.Lines.OneKey.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.OneKey.Mix
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable (C : Caps)

def midStep (ω₀ : Option Omega) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .publish, k => ideal C .moved .publish k
  | .use u, k => step C (.use u) k
  | x, k => moves C ω₀ x k
def mid (s₀ : Option Pair) (ω₀ : Option Omega) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .key cls, l => if l.length < 1 then
      (fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], [], []⟩⟩])) <$> s₀.elim (sample keyLaw) pure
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
    simp only [midStep, moves]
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
    · refine .inr ⟨by simp only [mid, answer, List.getElem?_cons_zero, midStep, moves, e]; rfl, fun ω r hr => ?_⟩
      simp only [mid, answer, List.getElem?_cons_zero, midStep, moves, e] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨_, rfl, by simp [omega0, KeyState.put, lookup_put, e]⟩
    · exact (c' (.inl (by simp [omega0, e]))).elim
end Moulin.Proof.Lines.OneKey.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.OneKey.Mix
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable (C : Caps)

def realHost (x : Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C .real σ.1) x σ.2
def realLast (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (false → ∀ k, Good k σ.2.A))) <$> ending o σ.2
def joined : (x : Call) → Upper × Pair × State → Prog (Ora ⊕ Bytes) Cells (x.Reply × Upper × Pair × State) :=
  Law.nest (coreHost C) (under Ora.Ans (realHost C))
variable (G : (z : Ora ⊕ Bytes) → Cells z) (s : Pair) (ω : Omega) (A : Mat)
theorem joined_a (rho : Key) (k : Option KeyState) (t : Pair × State) :
    fixed G (joined C (.ora (.a rho)) ((A, ω, k), t)) = .pure (laid G ω A (.a rho), (A, ω, k), t) := by
  have e : coreHost C (.ora (.a rho)) (A, ω, k) = if rho = rhoOf ω then .ret (A, A, ω, k) else
    .ask (.inr (.a rho)) fun o => .ret (o, A, ω, k) := rfl
  rw [joined, Law.nest, e, laid]
  split_ifs <;> rfl
theorem joined_move {x : Step} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (k : KeyState) (t : Pair × State) :
    fixed G (joined C (.under 0 x) ((A, ω, some k), t)) = (fixed (laid G ω A) (moves C (some ω) x k)).map
      fun | some r => (some r.1, (A, ω, some r.2), t) | none => (none, (A, ω, some k), t) := by
  have e : coreHost C (.under 0 x) (A, ω, some k) =
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> moves C (some ω) x k := by
    cases x with
    | publish => exact (h rfl).elim
    | use u => exact (h' u rfl).elim
    | _ => rfl
  rw [joined, Law.nest, e, serve_map, moves_serve, fixed_map, fixed_map, fixed_map, fixed_moves C G (laid G ω A),
    PMF.map_comp, PMF.map_comp]
  congr 1; funext r; cases r <;> rfl
theorem mid_step (x : Call) (l : List KeyState) (t : Upper × Pair × State) (F : x.Reply × List KeyState → ℝ≥0∞)
    (F' : x.Reply × Upper × Pair × State → ℝ≥0∞) (h : Fits s ω A l t) (hF : ∀ r l t, Fits s ω A l t → F (r, l) ≤ F' (r, t)) :
    avg (fixed (laid G ω A) (mid C (some s) (some ω) x l)) F ≤ avg (fixed G (joined C x t)) F' := by
  have same (v : x.Reply) : avg (PMF.pure (v, l)) F ≤ avg (PMF.pure (v, t)) F' := by
    rw [avg_pure, avg_pure]; exact hF _ _ _ h
  rcases h with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, hω, hl, rfl⟩
  · rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | j, y⟩
    · exact same _
    · rw [joined_a]; exact same _
    · exact same _
    · exact le_of_eq_of_le (avg_pure ..) (le_of_le_of_eq (hF _ _ _ (.inr ⟨_, rfl, rfl, nofun, rfl, rfl⟩)) (avg_pure ..).symm)
    all_goals cases y <;> exact same none
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | j, y⟩
  · exact same _
  · rw [joined_a]; exact same _
  · exact same _
  · exact same _
  swap; · cases y <;> exact same none
  by_cases h0 : y ≠ .publish ∧ ∀ u, y ≠ .use u
  · have e : midStep C (some ω) y k = moves C (some ω) y k := by
      cases y with
      | publish => exact (h0.1 rfl).elim
      | use u => exact (h0.2 u rfl).elim
      | _ => rfl
    rw [joined_move C G ω A h0.1 h0.2, moves_like C (some ω) y k { k with s := 0, tries := ⟨[], [], []⟩ } rfl rfl]
    simp only [mid, answer, List.getElem?_cons_zero, e]
    nth_rw 1 [moves_like C (some ω) y k k rfl rfl]
    simp only [fixed_map, PMF.map_comp]
    refine avg_le_maps _ _ hF ?_
    rintro (_ | a) ha
    · exact ⟨rfl, .inr ⟨_, rfl, rfl, hω, hl, rfl⟩⟩
    refine ⟨rfl, .inr ⟨_, rfl, rfl, fun ω' h' => ?_, hl, rfl⟩⟩
    have := moves_kept C _ _ y k _ ha a rfl
    by_cases c : y = .seed 0
    · obtain ⟨-, w, e1, e2⟩ := this.2 c
      exact (Option.some.inj (h'.symm.trans e1)).trans (e2 ω rfl).symm
    · exact hω ω' ((this.1 c).symm.trans h')
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  dsimp only at hl
  subst hl
  by_cases h1 : y = .publish
  · subst h1
    have e (k : KeyState) : coreHost C (.under 0 .publish) (A, ω, some k) = match k.runs.lookup 0, k.shown with
      | some { ω := some _, .. }, none => .ask (.inl (.opens k.cls (rhoOf ω))) fun
        | some T => .draw (unif Quotient) fun U => .ret (some ((true, true), raised T U), A, ω,
            some { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) })
        | none => .ret (none, A, ω, some k)
      | _, _ => pure (none, A, ω, some k) := rfl
    simp only [mid, answer, List.getElem?_cons_zero, midStep, ideal, joined, Law.nest, e]
    rcases e' : List.lookup 0 runs with _ | ⟨rid, D, _ | ω', Xi⟩
    · exact same none
    · exact same none
    obtain rfl : ω' = ω := hω ω' (by simp [omega0, e'])
    rcases shown with _ | shown
    swap; · exact same none
    have a : laid G ω' A (.a (rhoOf ω')) = A := if_pos rfl
    simp only [Prog.serve, under, realHost, reply, Option.map_none, if_true]
    refine le_of_eq_of_le (avg_bind' ..) (le_of_le_of_eq (avg_mono' _ fun U => ?_) (avg_bind' ..).symm)
    refine le_of_eq_of_le (avg_pure ..) (le_of_le_of_eq ?_ (avg_pure ..).symm)
    rw [a]
    exact hF _ _ _ (.inr ⟨_, rfl, rfl, hω, rfl, rfl⟩)
  · obtain ⟨u, rfl⟩ : ∃ u, y = .use u := by simpa [h1] using h0
    rcases shown with _ | shown
    · exact same none
    have e (t) : coreHost C (.under 0 (.use u)) t = .ask (.inl (.use u)) fun v => .ret (v, t) := rfl
    rw [joined, Law.nest, e, fixed_map, fixed_below_ask]
    simp only [mid, answer, List.getElem?_cons_zero, midStep, step, realHost, reply, code, Option.map_some, fixed_map,
      PMF.map_comp]
    rw [← use_via C hashX, fixed_hash]
    refine avg_le_maps _ _ hF ?_
    rintro (_ | a) -
    exacts [⟨rfl, .inr ⟨_, rfl, rfl, hω, rfl, rfl⟩⟩, ⟨rfl, .inr ⟨_, rfl, rfl, hω, rfl, rfl⟩⟩]
theorem mid_last (o : Output) (l : List KeyState) (t : Upper × Pair × State) (h : Fits s ω A l t) :
    fixed (laid G ω A) (verdict o (passing l)) true ≤ fixed G (second (realLast (claim o) t.2)) true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨cls, s, runs, shown, live, tries⟩, rfl, rfl, -, hl, rfl⟩
  · rw [passing, List.map_nil, verdict_nil]; exact zero_le
  dsimp only at hl
  subst hl
  simp only [passing, List.map_cons, List.map_nil]
  split_ifs with hp
  swap; · rw [verdict_dead _ _ rfl]; exact zero_le
  rcases shown with _ | shown
  · rw [verdict_dead _ _ rfl]; exact zero_le
  rw [fixed_second', realLast, fixed_map, decide_eq_true (by simpa using hp), show (· && true) = id from funext Bool.and_true,
    PMF.map_id, fixed_verdict]
  simp only [ending, Option.map_some, Option.elim_some]
  rw [fixed_or]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨⟨_ | j, g⟩, hg, k, hk, x, hx, hf⟩ := h1
    · obtain ⟨⟩ := hk
      obtain ⟨⟩ := hx
      exact (h2 ⟨g, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hg, rfl⟩, rfl⟩, hf⟩).elim
    · simp at hk
  · exact PMF.coe_le_one ..
  · obtain ⟨_ | ⟨_ | j, m, σ⟩, gs⟩ := o
    · exact le_rfl
    · refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
      exact (congrArg (fixed (laid G ω A)) (forges_via hashX ..).symm).trans (fixed_hash ..)
    · exact le_rfl
end Moulin.Proof.Lines.OneKey.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.OneKey.Mix
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal

variable (C : Caps) (B : Box.Caller)
def midRun (s₀ : Option Pair) (ω₀ : Option Omega) : X Bool :=
  play (pure ((), [])) (mid C s₀ ω₀) (fun o l => verdict o (passing l)) B
def coreRun (A : Mat) (s : Pair) (ω : Omega) : Prog (Ora ⊕ Bytes) Cells Bool :=
  play (pure ((), (A, ω, none), s, State.start A (image A s))) (joined C) (fun o t => second (realLast (claim o) t.2)) B
theorem early_le : lazy Ora.law (midRun C B none none) (fun _ => none) true ≤
    avg keyLaw fun s => avg (unif Omega) fun ω => lazy Ora.law (midRun C B (some s) (some ω)) (fun _ => none) true := by
  refine (lazy_le_cover Ora.law (p' := .draw keyLaw fun s => .draw (unif Omega) fun ω => midRun C B (some s) (some ω))
    (T' := fun _ => none) fun g => le_of_eq ?_).trans (le_of_eq ?_)
  · simp only [fixed, bind_true, midRun, fixed_play, fixed_pure, avg_pure]
    rw [late_key]
    exact congrArg _ (funext fun s => late_omega ..)
  · simp only [lazy_draw, bind_true]
theorem plant_le (T : Tools) (s : Pair) (ω : Omega) : lazy Ora.law (midRun C B (some s) (some ω)) (fun _ => none) true ≤
    avg (unif Mat) fun A => lazy cellLaw (coreRun C B A s ω) (fun _ => none) true := by
  rw [← lazy_spot T, ← fill (z := .inl (.a (rhoOf ω))) _ rfl, bind_true]
  refine avg_mono' _ fun A => lazy_le_cover cellLaw fun G => ?_
  rw [fixed_via' _ (laid G ω A)]
  · simp only [midRun, coreRun, fixed_play, fixed_pure, avg_pure]
    exact val_le_rel (Fits s ω A) (mid_last G s ω A) (mid_step C G s ω A) _ _ _ (.inl ⟨rfl, rfl⟩)
  · intro z
    refine congrArg PMF.pure (?_ : spotted z (cover _ G (spot z)) = _)
    rcases z with y | rho | ⟨rid, w⟩
    · simp [spot, spotted, laid, cover]
    · by_cases e : rho = rhoOf ω
      · subst e; simp [spot, spotted, laid, cover]
      · simp [spot, spotted, laid, cover, e]
    · simp [spot, spotted, laid, cover]
theorem plants (T : Tools) : Plants := by
  intro C B
  have right : (core C .real false).chance ((toCore C).run B) = (lazy cellLaw (.draw (unif Mat) fun A => .draw keyLaw fun s =>
      .draw (unif Omega) fun ω => coreRun C B A s ω) (fun _ => none) true).toReal := (comp_on ..).trans (chance_on ..)
  rw [right, single, chance_on, ← mid_none]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((early_le C B).trans ?_)
  simp only [lazy_draw, bind_true]
  rw [avg_swap (unif Mat)]
  refine avg_mono' _ fun s => ?_
  rw [avg_swap (unif Mat)]
  exact avg_mono' _ fun ω => plant_le C B T s ω
end Moulin.Proof.Lines.OneKey.Mix
end
