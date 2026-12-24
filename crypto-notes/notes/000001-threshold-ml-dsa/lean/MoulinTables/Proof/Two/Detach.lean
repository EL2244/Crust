import MoulinTables.Proof.Detach
import MoulinTables.Proof.Two.Plan

/-! # Two rounds: the attempts fit, the steps are short, and the signer on fresh values is the vault with no oracle -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical Fresh
variable {p : Profile} {N : Counts}

theorem ruled_complete (key : Key) (l : Listing p) (s : Seen₂ p × Vault p) : ruledStep N key (.complete l) (some s) =
    if GoodKey key ∧ Admits s.1 N (.complete l) then
      if s.1.Guessed (s.2.coins l.coin) l then pure (s.2.coins l.coin, none) else
        (fun o => (s.2.coins l.coin, o.map fun o => (s.1.note (.complete l) (s.2.coins l.coin) o, s.2))) <$> openSteps key.1.2 l l.positions
    else pure (Ask.refuse (.complete l), none) := rfl
theorem ruled_other (key : Key) {x : Ask p} (hx : ∀ l, x ≠ .complete l) (s : Seen₂ p × Vault p) : ruledStep N key x (some s) =
    if GoodKey key ∧ Admits s.1 N x then (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s) else pure (x.refuse, none) := by
  cases x with
  | complete l => exact absurd rfl (hx l)
  | _ => rfl
theorem complete_or (x : Ask p) : (∃ l, x = .complete l) ∨ ∀ l, x ≠ .complete l := by
  cases x with
  | complete l => exact .inl ⟨l, rfl⟩
  | _ => exact .inr nofun
/-- A call counts once or twice. -/
theorem calls_noteBoth (s : Seen₂ p) (x : Ask p) (r o) : s.calls + 1 ≤ (noteBoth s x r o).calls ∧ (noteBoth s x r o).calls ≤ s.calls + 2 := by
  cases x <;> exact ⟨by simp [noteBoth, Seen.note], by simp [noteBoth, Seen.note]⟩

theorem stepFresh : StepFresh := by
  intro p N ok
  refine ⟨fun key x s _ => ?_, fun key x s => ?_, fun k x s => ?_⟩
  · show Only _ (ruledStep N key x s)
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · exact only_map (only_open ok.ranks hx.1.2.1 _ _)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ _ => trivial
      · trivial
  · show (ruledStep N key x s).Calls _ 272
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · have : l.positions.length ≤ 16 := hx.2.1.2.2.1
        exact (calls_open _ _ _).map.mono (by omega)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ => trivial
      · trivial
  · show (simulate k x s).Calls _ 272 ∧ Leaves (·.1.2.length ≤ 272) (simulate k x s)
    cases x with
    | key | coin => exact ⟨trivial, Nat.zero_le _⟩
    | commit a C v =>
      rw [simulate]
      refine ⟨Prog.Calls.sample_bind fun o => ?_, ?_⟩
      swap
      · intro o
        simp only [bind_eq, Prog.bind]
        generalize each (M := Prog Seed fun _ => Out) 16 _ = u
        refine leaves_bind u fun c e z Ω => ?_
        exact Nat.zero_le _
      exact Prog.Calls.bind_le (a := 16 * 1) (b := 0) (Prog.Calls.each fun j => (Prog.Calls.call_one _).map) (fun _ =>
        Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _) (by norm_num)
    | complete l =>
      rw [simulate]
      exact ⟨Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _,
        leaves_bind _ fun _ => leaves_bind _ fun w => leaves_pure ((List.length_take_le 16 w.1).trans (by norm_num))⟩
    | _ => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩

/-- The count of attempts is at most 16 for each call. -/
def Room (s : Option (Seen₂ p × Vault p) × ℕ) : Prop := ∀ t ∈ s.1, s.2 ≤ 16 * t.1.calls
theorem detach_step (ok : p.Ok) (ball : Seed → Out) {key : Key} (good : GoodKey key) (x : Ask p) (s : Option (Seen₂ p × Vault p) × ℕ) (hs : Room s) :
    (detached (ruled p N) N.caps ball key x s).map (fun r => (r.1, r.2.1)) = vaultWith N ball key.1.2 (plainAnswer key) x s.1 ∧
      ∀ r ∈ (detached (ruled p N) N.caps ball key x s).support, Room r.2 := by
  obtain ⟨_ | s, n⟩ := s
  · have e : detached (ruled p N) N.caps ball key x (none, n) = .pure ((x.refuse, []), none, n) := by
      cases x <;> exact PMF.pure_map ..
    rw [e]
    exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun⟩
  have hn : n ≤ 16 * s.1.calls := hs s rfl
  have lost (y : x.Reply) : ∀ r ∈ (PMF.pure ((y, []), none, n) : PMF (x.Shown × Option (Seen₂ p × Vault p) × ℕ)).support, Room r.2 :=
    fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
  simp only [detached, vaultWith, guarded]
  rcases complete_or x with ⟨l, rfl⟩ | hx
  · rw [ruled_complete]
    by_cases al : Admits s.1 N (.complete l)
    · rw [if_pos ⟨good, al⟩, if_pos al, vaultAnswer]
      split_ifs with gs
      · simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
      · have len : l.positions.length ≤ 16 := al.1.2.2.1
        have lt := al.2
        rw [lawWith_map, Detach.law_open ok.ranks good.2.1 ball l _ n [] (by omega)]
        simp only [PMF.map_comp]
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rintro t ⟨⟩
        show n + l.positions.length ≤ 16 * (s.1.calls + 1)
        omega
    · rw [if_neg fun h => al h.2, if_neg al]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
  · rw [ruled_other _ hx]
    by_cases al : Admits s.1 N x
    · have va : vaultAnswer ball key.1.2 (plainAnswer key) x s = (fun r => ((r.1, []), some r.2)) <$> plainAnswer key x s := by
        cases x with
        | complete l => exact absurd rfl (hx l)
        | _ => rfl
      rw [if_pos ⟨good, al⟩, if_pos al, va, lawWith_map, lawWith_sample]
      simp only [PMF.map_comp]
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      rintro t ⟨⟩
      have := (calls_noteBoth s.1 x v.1 []).1
      show n ≤ 16 * (noteBoth s.1 x v.1 []).calls
      omega
    · rw [if_neg fun h => al h.2, if_neg al]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩

theorem stepDetach : StepDetach := by
  intro p N ball key ok real
  refine ⟨fun good D => ?_, fun bad D => ?_⟩
  · have e := Detach.abs_inv Prod.fst Room (detach_step (N := N) ok ball good) D (s := (some ({}, {}), 0)) fun _ _ => Nat.zero_le _
    simp only [Run.odds, real]
    rw [← e, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) (MeasureTheory.measure_mono ?_)
    rintro r ⟨h, t, ht, -⟩
    exact ⟨h, fun e => by cases (show some t = none from (show r.2.1 = some t from ht).symm.trans e)⟩
  · have keep := lawWith_inv (h := detached (ruled p N) N.caps ball key) (Inv := fun s => ¬ (ruled p N).valid s.1) (fun x s _ r hr => by
      have e : ruledStep N key x s.1 = pure (x.refuse, none) := by
        rcases s with ⟨_ | t, n⟩
        · cases x <;> rfl
        · rcases complete_or x with ⟨l, rfl⟩ | hx
          · exact (ruled_complete ..).trans (if_neg fun h => bad h.1)
          · exact (ruled_other _ hx _).trans (if_neg fun h => bad h.1)
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [show (ruled p N).step key x s.1 = ruledStep N key x s.1 from rfl, e, lawWith_pure, PMF.mem_support_pure_iff] at hw
      subst hw
      rintro ⟨t, ht, -⟩; cases ht) D (s := (some ({}, {}), 0)) (by rintro ⟨t, ⟨⟩, h⟩; exact h)
    simp only [Run.odds, real]
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun r hr h => keep r hr h.2), ENNReal.toReal_zero]

end MoulinTables.Two
