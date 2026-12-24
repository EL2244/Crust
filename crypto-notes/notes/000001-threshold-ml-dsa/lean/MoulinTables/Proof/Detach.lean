import MoulinTables.Proof.Fresh
import Common.Tools.Law

/-! # The signer on fresh values is the vault with no oracle -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {N : Counts}

namespace Detach
/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
theorem abs_inv {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s) ∧ ∀ r ∈ (h x s).support, Inv r.2) (u : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h u s).map (fun r => (r.1, abs r.2)) = lawWith h' u (abs s) := by
  induction u generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← (e x s hs).1, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih _ ((e x s hs).2 r hr)
theorem law_balls {S β : Type} (C : Caps) (ball : Seed → Out) (f : Out → β) {n : ℕ} (z : Fin n → Seed) (s : ℕ × Writes) :
    lawWith (detach (S := S) C ball) (each n fun j => f <$> call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := S) (z j))) s =
      .pure (fun j => f (ball (z j)), s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => j.elim0)
  | succ n ih =>
    simp only [each, lawWith_seq, lawWith_map, lawWith_call, detach, pure, PMF.pure_map, PMF.pure_bind, ih]
    exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => by cases j using Fin.cases <;> rfl)
/-- Uniform values along a list of 16 entries. -/
theorem unif_cast {β γ : Type} (v : Fin 16 → β) (f : List (β × Out) → PMF γ) :
    (unif (Fin (List.ofFn v).length → Out)).bind (fun y => f (List.ofFn fun i => ((List.ofFn v)[i], y i))) =
      (unif (Fin 16 → Out)).bind fun o => f (List.ofFn fun j => (v j, o j)) := by
  have gen (l : List β) (n : ℕ) (h : l.length = n) : (unif (Fin l.length → Out)).bind (fun y => f (List.ofFn fun i => (l[i], y i))) =
      (unif (Fin n → Out)).bind fun o => f (List.ofFn fun j : Fin n => (l[j.val]'(h ▸ j.2), o j)) := by subst h; rfl
  rw [gen _ 16 (List.length_ofFn ..)]
  simp only [List.getElem_ofFn]
theorem law_open (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (ball : Seed → Out) (l : Listing p) (xs : List Position) (n : ℕ) (W : Writes)
    (hn : n + xs.length ≤ 16 * N.calls) : lawWith (detach N.caps ball) (openSteps A l xs) (n, W) =
      (openAll ball A l xs).map fun w => (some w.2, n + xs.length, W ++ w.1) := by
  induction xs generalizing n W with
  | nil => simp only [openSteps, openAll, pure, PMF.pure_map, List.append_nil]; rfl
  | cons x xs ih =>
    have al := Fresh.allow (N := N) ok hA x.commit (n := n) (by simp only [List.length_cons] at hn; omega)
    rw [openSteps, lawWith_call_seq, detach, if_pos al, openAll]
    simp only [Fresh.seq_eq, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
    refine congrArg _ (funext fun y => ?_)
    refine (unif_cast (p.candidate A x.commit y) fun o => lawWith (detach N.caps ball) ((each 16 fun j => sampleInBall <$> call (R := KeyOnly.Ask.Ans)
        (KeyOnly.Ask.ball (S := Plus) fun i => ((o[j.val]?.map Prod.snd).getD 0 : Out) (i.castLE (by norm_num)))) >>= fun c =>
        Option.map ((y, firstAdmitted c) :: ·) <$> openSteps A l xs) (n + 1, W ++ [(l.msg, o)])).trans (congrArg _ (funext fun o => ?_))
    rw [lawWith_seq, law_balls, PMF.pure_bind, lawWith_map, ih _ _ (by simp only [List.length_cons] at hn; omega), PMF.map_comp]
    simp only [PMF.map]
    refine bind_congr_support _ fun w _ => ?_
    simp only [comp, Option.map_some, List.length_cons, List.append_assoc, List.singleton_append, opened, pickOf, List.getElem?_ofFn, Fin.is_lt,
      dite_true, Option.getD_some, Fin.eta, Nat.add_assoc, Nat.add_comm 1]
/-- The count of attempts is at most 16 for each call. -/
def Inv (s : Option (Seen₃ p × Vault p) × ℕ) : Prop := ∀ t ∈ s.1, s.2 ≤ 16 * t.1.calls
theorem step (ok : p.Ok) (ball : Seed → Out) {key : Key} (good : GoodKey key) (x : Ask p) (s : Option (Seen₃ p × Vault p) × ℕ) (hs : Inv s) :
    (detached (ruled p N) N.caps ball key x s).map (fun r => (r.1, r.2.1)) = vaultWith N ball key.1.2 (plainAnswer key) x s.1 ∧
      ∀ r ∈ (detached (ruled p N) N.caps ball key x s).support, Inv r.2 := by
  obtain ⟨_ | s, n⟩ := s
  · have e : detached (ruled p N) N.caps ball key x (none, n) = .pure ((x.refuse, []), none, n) := by
      cases x <;> exact PMF.pure_map ..
    rw [e]
    exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun⟩
  have hn : n ≤ 16 * s.1.calls := hs s rfl
  have lost (y : x.Reply) : ∀ r ∈ (PMF.pure ((y, []), none, n) : PMF (x.Shown × Option (Seen₃ p × Vault p) × ℕ)).support, Inv r.2 :=
    fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
  simp only [detached, vaultWith, guarded]
  rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
  · rw [Fresh.ruled_complete]
    by_cases al : s.1.Allows N (.complete l)
    · rw [if_pos ⟨good, al⟩, if_pos (show s.1.Allows N (Ask.complete l).use from al), vaultAnswer]
      split_ifs with gs
      · simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
      · have len : l.positions.length ≤ 16 := al.1.2.2.1
        have lt : s.1.calls < N.calls := al.2
        rw [lawWith_map, law_open ok.ranks good.2.1 ball l _ n [] (by omega)]
        simp only [PMF.map_comp]
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rintro t ⟨⟩
        show n + l.positions.length ≤ 16 * (s.1.calls + 1)
        omega
    · rw [if_neg fun h => al h.2, if_neg (show ¬ s.1.Allows N (Ask.complete l).use from al)]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
  · rw [Fresh.ruled_other _ hx]
    by_cases al : s.1.Allows N x.use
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
      show n ≤ 16 * (s.1.calls + 1)
      omega
    · rw [if_neg fun h => al h.2, if_neg al]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
end Detach

theorem stepDetach : StepDetach := by
  intro p N ball key ok real
  refine ⟨fun good D => ?_, fun bad D => ?_⟩
  · have e := Detach.abs_inv Prod.fst Detach.Inv (Detach.step (N := N) ok ball good) D (s := (some ({}, {}), 0)) fun _ _ => Nat.zero_le _
    simp only [Run.odds, real]
    rw [← e, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) (MeasureTheory.measure_mono ?_)
    rintro r ⟨h, t, ht, -⟩
    exact ⟨h, fun e => by cases (show some t = none from (show r.2.1 = some t from ht).symm.trans e)⟩
  · have keep := lawWith_inv (h := detached (ruled p N) N.caps ball key) (Inv := fun s => ¬ (ruled p N).valid s.1) (fun x s _ r hr => by
      have e : ruledStep N key x s.1 = pure (x.refuse, none) := by
        rcases s with ⟨_ | t, n⟩
        · cases x <;> rfl
        · rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
          · exact (Fresh.ruled_complete ..).trans (if_neg fun h => bad h.1)
          · exact (Fresh.ruled_other _ hx _).trans (if_neg fun h => bad h.1)
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [show (ruled p N).step key x s.1 = ruledStep N key x s.1 from rfl, e, lawWith_pure, PMF.mem_support_pure_iff] at hw
      subst hw
      rintro ⟨t, ht, -⟩; cases ht) D (s := (some ({}, {}), 0)) (by rintro ⟨t, ⟨⟩, h⟩; exact h)
    simp only [Run.odds, real]
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun r hr h => keep r hr h.2), ENNReal.toReal_zero]

end MoulinTables
