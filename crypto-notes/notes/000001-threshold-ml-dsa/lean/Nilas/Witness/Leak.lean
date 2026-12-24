import Nilas.Proof.LeakTop
import Nilas.Witness.Vouches
import Nilas.Witness.Host
/-! # Witnesses for the game with Leak

`leakIsLocal` is a fact on the test of a win at a given end of the game, and `leakSetsKey` one on the steps of a run. -/
noncomputable section
namespace Nilas.Leak.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function FitsProof
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

/-- A leak of runs that did not finish on `v` leaves the test on `v` as it is with no leak. A party with a run on `v` that never leaked
stays in the test, and a party all of whose runs on `v` leaked leaves it. -/
def LeakIsLocal : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (a : Rho × Mat) (g : Seen P I) (v : Vouch),
  ((∀ ℓ ∈ g.2, ∀ r, g.1.runs ℓ = some r → r.vouch a ≠ some v) → exposed a g v = g.1) ∧
  ∀ ℓ r, g.1.runs ℓ = some r → r.vouch a = some v → (ℓ ∉ g.2 → r.p ∉ g.1.corrupt → r.p ∉ (exposed a g v).corrupt) ∧
    ((∀ k r', g.1.runs k = some r' → r'.p = r.p → r'.vouch a = some v → k ∈ g.2) → r.p ∈ (exposed a g v).corrupt)
theorem leakIsLocal : LeakIsLocal := fun P I a g v => by
  refine ⟨fun h => ?_, fun ℓ r e hv => ⟨fun nl nc m => (List.mem_append.1 m).elim (fun m => ?_) nc, fun all =>
    List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, all ℓ r e rfl hv, ?_⟩)⟩⟩
  · unfold exposed
    rw [List.filterMap_eq_nil_iff.2 fun ℓ hℓ => ?_, List.nil_append]
    cases e : g.1.runs ℓ with
    | none => rfl
    | some r => rw [Option.filter_some, if_neg fun c => h ℓ hℓ r e (of_decide_eq_true c).1]; rfl
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 m
    obtain ⟨y, hy, ep⟩ := Option.map_eq_some_iff.1 hk
    exact nl ((of_decide_eq_true (Option.filter_eq_some_iff.1 hy).2).2 ℓ r e ep.symm hv)
  · rw [e, Option.filter_some, if_pos (decide_eq_true ⟨hv, all⟩), Option.map_some]
/-- A Leak after an Offer that passed returns the record of the run that the Offer made, notes the run, and corrupts nobody. -/
def LeakShowsRun : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (a : Rho × Mat) (g : Seen P I) p L i,
  Leaves (fun y => ∀ cm body, y.1.1 = .ok (cm, body) → ∃ r, y.1.2 = some r ∧ r.cm = cm ∧ r.p = p ∧
      y.2.1.corrupt = g.1.corrupt ∧ y.2.2 = g.1.next :: g.2)
    ((do let x ← call (R := Reply P I) (.inl (.offer p L i)); let r ← call (R := Reply P I) (.inr g.1.next); pure (x, r) :
      Prog (Call P I) (Reply P I) (Except Abort (Dig × Vec 6 Fq) × Option (Run I.PK P.b))).serve (host P I a) g)
theorem leakShowsRun : LeakShowsRun := fun P I a g p L i => by
  show Leaves _ (Prog.bind (_ <$> Nilas.host P I a (.offer p L i) g.1) _)
  simp only [Nilas.host]
  split
  · split_ifs
    · intro s op h x cm body e
      cases e
      exact ⟨_, update_self .., rfl, rfl, rfl, by simp⟩
    · exact fun _ _ e => nomatch e
  · exact fun _ _ e => nomatch e
/-- The game can be won: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) : chance P lax 1 (quiet P lax (forger P)) = 1 := by
  rw [(covers_all P lax 1).2]
  exact le_antisymm (ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using PMF.coe_le_one _ _))
    ((vouchesAreNeeded P h2 h).2.ge.trans (Steps.chance_le P lax 1 _))
/-- An Offer to party 0, a Leak of the run that it makes, and then the forgery of `vouchesAreNeeded` under another key. -/
def leakingForger (P : Params) : Adversary P lax := fun i => do
  let _ ← call (R := Reply P lax) (.inl (.offer 0 ⟨P.T, P.T, 0, List.replicate P.T ()⟩ 1))
  let _ ← call (R := Reply P lax) (.inr 0)
  quiet P lax (forger P) i
theorem zero_wins (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) (g : (x : Point Unit P.b) → x.Ans) (a : Rho × Mat) :
    fixed g (Verified.wins P lax a (claim P.T a (zeroAt (fun x => g (.h x)) a (formatted [] [])))
      ⟨[((), ())], [], fun _ => none, 0, []⟩) = .pure True := by
  have e : ∀ x, fixed g (hashH x : Code Unit P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have pk : ∀ σ, (claim P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim, Certificate.pk, PK.of]
  have key : ∀ σ j, 1 ≤ j → j ≤ P.T → (claim P.T a σ).L.key j = some () := fun _ j _ _ => by
    simp only [claim, Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]
  simp only [Verified.wins, verifier, pk]
  rw [if_neg (by simp [claim])]
  simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
  rw [fixed_all g (fun x hx => by
    have := List.mem_range'_1.1 (List.of_mem_zip hx).1
    rw [key _ x.1 this.1 (by omega)]; rfl), PMF.pure_bind,
    fixed_all g (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, PMF.pure_bind]
  congr 1
  refine eq_true ⟨⟨⟨⟨h2, le_rfl, h128, by simp [claim], by simp [claim]⟩, rfl, by simp [claim], List.pairwise_lt_range' .., fun j hj => ?_,
    by simp [claim], by simp⟩, by simp [claim], by simp [claim], by simp⟩, by simp [claim], 1, ?_, 0, ((), ()), rfl, by simp,
    key _ 1 le_rfl (by omega), by simp [State.approvals, claim]⟩
  · have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim]; omega⟩
  · exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩
/-- A win still counts against a party after a Leak of one of its runs: with an identity scheme that binds nothing,
`leakingForger` wins for sure, with the whole verifier. The leaked run neither opens nor finishes. -/
theorem winsAfterLeak (P : Params) (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) : verified P lax 1 (leakingForger P) = 1 := by
  refine sure _ fun g => (congrArg (PMF.bind (unif (Rho × Mat))) (funext fun a => ?_)).trans (PMF.bind_const ..)
  have ok : (0 : ℕ) ∉ ([] : List ℕ) ∧ (⟨P.T, P.T, 0, List.replicate P.T ()⟩ : Committee Unit).Ok ∧ P.T = P.T ∧
      (⟨P.T, P.T, 0, List.replicate P.T ()⟩ : Committee Unit).key 1 = some () :=
    ⟨nofun, ⟨h2, le_rfl, h128, by simp, by simp⟩, rfl, by
      simp only [Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]⟩
  have host₀ : Nilas.host P lax a (.offer 0 ⟨P.T, P.T, 0, List.replicate P.T ()⟩ 1) ⟨[((), ())], [], fun _ => none, 0, []⟩ = _ :=
    if_pos ok
  refine (congrArg (fun p => fixed g (Prog.via (signing P lax [((), ())]) (Prog.bind (_ <$> p) _) >>= _)) host₀).trans ?_
  exact (congrArg (PMF.bind P.share) (funext fun s => (congrArg (PMF.bind (unif Seed)) (funext fun op =>
    zero_wins h2 h128 g a)).trans (PMF.bind_const ..))).trans (PMF.bind_const ..)
/-- **Control:** the win must leave out a leaked run. From the opening that a Leak shows before Open, requests pass the real Open and
Finish of a run at place 1 of a committee of two, under any fixed hash functions, and set its key vector to any `t`, such as 0,
under which anyone signs. The party's identity key then vouches for that key, with no corruption and no approval. -/
theorem leakSetsKey (P : Params) {IK : Type} (O : Oracles IK P.b) (a : Rho × Mat) (t : Vec 6 Fq) (hT : P.T = 2) (r : Run IK P.b)
    (hc : (O (.share r.h 1 r.op)).1 = r.cm) (hn : r.L.n = 2) (hi : r.i = 1) (ho : r.opened = none) (hk : r.key = none) :
    let got : List (Dig × Vec 6 Fq) := [O (.share r.h 1 r.op), O (.share r.h 2 0)]
    let ds := got.map (·.1)
    let g : Fin 128 → ZMod 512 := O (.turn (O (.key r.h [1, 2] ds 0 ⟨0, 0, []⟩)))
    ∃ r₁ m, Gives O («open» P [1, 2] ds 0 (t + turned g (got.map (·.2))) ⟨0, 0, []⟩ r) (.ok r.op, r₁) ∧
      Gives O (finish P a [r.op, 0] r₁) (.ok m, { r₁ with key := some t }) := by
  intro got ds g
  let kid : Dig := O (.key r.h [1, 2] ds 0 ⟨0, 0, []⟩)
  let o : Opened := ⟨[1, 2], ds, 0, t + turned g (got.map (·.2)), ⟨0, 0, []⟩, kid, g⟩
  have hss : SignerSet P.T r.L [1, 2] r.i := by
    refine ⟨by simp [hT], by simp, fun j hj => ?_, by simp [hi]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  refine ⟨{ r with opened := some o }, _, ?_, finish_passes P O a (r := { r with opened := some o }) (o := o) (ops := [r.op, 0])
    (got := got) (t := t) rfl (by simp [hk]) (by simp [hT]) rfl rfl (by simp only [o]; abel)⟩
  rw [Gives, «open», if_neg (by simp [ho]), if_neg (not_not.2 ⟨hss, by simp [ds, got, hT]⟩),
    if_neg (by simp [Run.place, hi, ds, got, hc]), if_neg (not_not.2 ⟨le_rfl, Nat.zero_le _, by simp⟩)]
  rfl
end Nilas.Leak.Witness
