import AllLive.Proof.Box.FreshStep
import AllLive.Proof.Box.FreshFits
/-! # A bind of the two worlds, at fixed answers -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge Fits run world isSet)
variable {r : Row} (C : Finset r.Party) (qs : ℕ) {new : Bool} (G : Bytes → Out)

theorem full_joined (c : Held.Content r) (i : r.Party) (y : Fin r.K → Pair) :
    (∀ j ∉ C, ((update c.y i (some y)) j).isSome) ↔ Full C (joined c i 0) := by
  refine forall₂_congr fun j _ => ?_
  by_cases e : j = i
  · subst e; simp [joined]
  · simp [joined, update_of_ne e]
theorem room_full {l : List (Held.Content r)} {i : r.Party} (hi : i ∉ C) (h : Held.Room qs l i) : full C l < qs :=
  (full_le_count C l hi).trans_lt h
theorem merge_blank_blank : merge blank blank = (fun _ => none : Inner.Cover) := by
  funext y; simp only [merge, blank, Option.none_or]; split_ifs <;> rfl

section
variable {g : Table} {st : St r} {m : ℕ} {i : r.Party} {off : r.Wraps} {a : Held.Content r}
/-- The cells of the completing party's attempt `k`. -/
abbrev cellsFor (st : St r) (off : r.Wraps) (y : Fin r.K → Pair) (k : Fin r.K) : Cells :=
  Inner.cellsAt (r := r) st.k.a.2 (off k) (image st.k.a.2 (y k))
theorem each_base (mu : Dig) (X : Fin r.K → Cells) :
    fixed G (each r.K fun k => each 8 fun j => base (some g) (Inner.points mu (X k) j)) =
      .pure fun k j => G (Inner.points mu (X k) j) := by
  simp only [base_points]
  exact Rime.Core.Anew.fixed_each G fun k => Rime.Core.Anew.fixed_each G fun j => rfl
theorem each_picks (t : Vec 6 Fq) (X : Fin r.K → Cells) (o : Fin r.K → Fin 8 → Out) :
    (each r.K fun k => (fun cs => (r.choose t (X k) cs).map fun j => (⟨take 48 (o k j), cs j⟩ : Pick)) <$>
      Inner.challenges (base (some g)) (o k) : P _) = pure fun k => pickOn (r := r) g t (X k) (o k) := by
  simp only [challenges_some, map_pure]; exact Rime.Core.each_pure _
/-- The state after a completion with the nonces `y` and the values `o`. -/
def doneState (g : Table) (st : St r) (U : Inner.Cover) (m : ℕ) (i : r.Party) (off : r.Wraps) (a : Held.Content r)
    (y : Fin r.K → Pair) (o : Fin r.K → Fin 8 → Out) (b : Bool) : St r :=
  ⟨st.k, some g, st.contents.set m { joined a i y with picks := some fun k => pickOn (r := r) g st.k.t (cellsFor st off y k) (o k) },
    if b then Inner.Cover.puts U (fun k => Inner.points a.mu (cellsFor st off y k)) o else U⟩
theorem answer_done (hm : st.contents[m]? = some a) (h : ¬ st.k.lost ∧ i ∉ C ∧ a.y i = none ∧ Held.Room qs st.contents i)
    (l : ¬ a.spoilt ∧ Full C (joined a i 0)) (U : Inner.Cover) (b : Bool) :
    fixed G (Held.answer C qs b (.bind m i off) { st with g := some g, set := U }) =
    (each r.K fun _ => nonceLaw r).bind fun y =>
      (if b then unif (Fin r.K → Fin 8 → Out) else .pure fun k j => G (Inner.points a.mu (cellsFor st off y k) j)).map fun o =>
      (some fun k => r.cell (image st.k.a.2 (y k)), doneState g st U m i off a y o b) := by
  simp only [Held.answer]
  rw [hm]; dsimp only
  simp only [eq_true h, if_true]
  rw [fixed_bind, Rime.Core.Anew.fixed_sample]
  refine congrArg _ (funext fun y => ?_)
  simp only [eq_true (show ¬ a.spoilt ∧ ∀ j ∉ C, (update a.y i (some y) j).isSome from ⟨l.1, (full_joined C a i y).2 l.2⟩), if_true]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [fixed_bind, each_base, PMF.pure_bind, each_picks, PMF.pure_map]; rfl
  · simp only [if_true]
    rw [fixed_bind, Rime.Core.Anew.fixed_sample]
    refine congrArg _ (funext fun o => ?_)
    rw [each_picks]; rfl
/-- The code's state after a completion. -/
def codeState (g : Table) (st : St r) (m : ℕ) (i : r.Party) (off : r.Wraps) (a : Held.Content r)
    (y : Fin r.K → Pair) (o : Fin r.K → Fin 8 → Out) : St r :=
  { st with contents := st.contents.set m { joined a i y with picks := some fun k => pickOn (r := r) g st.k.t (cellsFor st off y k) (o k) } }
theorem code_done (hm : st.contents[m]? = some a) (h : ¬ st.k.lost ∧ i ∉ C ∧ a.y i = none ∧ Held.Room qs st.contents i)
    (l : ¬ a.spoilt ∧ Full C (joined a i 0)) (b : Bool) (c : ℕ) (T : Inner.Cover) (room : c + r.K ≤ qs * r.K)
    (fit : ∀ k, Fits inputMass (nonceLaw r) (spots st a.mu off k) fun _ => True) :
    run (qs * r.K) inputMass G b (code C qs g (.bind m i off) st) (c, T) =
    (each r.K fun _ => nonceLaw r).bind fun y =>
      (if b then unif (Fin r.K → Fin 8 → Out) else .pure fun k j => Rime.Core.Anew.look G T (spots st a.mu off k (y k) j)).map fun o =>
      ((some fun k => r.cell (image st.k.a.2 (y k)), codeState g st m i off a y o), c + r.K,
        if b then Rime.Core.Cover.puts T (fun k => spots st a.mu off k (y k)) o else T) := by
  simp only [code]
  rw [hm]; dsimp only
  simp only [eq_true h, eq_true l, if_true]
  rw [Rime.Core.Anew.run_map]
  cases b
  · rw [Rime.Core.Anew.sets_old (G := G) fit room, PMF.map_comp, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun y => ?_)
    simp only [Bool.false_eq_true, if_false, PMF.pure_map, Function.comp, Option.getD_some]; rfl
  · rw [Rime.Core.Anew.sets_new (G := G) fit room, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    simp only [if_true, PMF.map_comp, Function.comp, Option.getD_some]; rfl
end

theorem step_bind (hF : Flat) (hI : InputMass) (ok : r.Ok) (m : ℕ) (i : r.Party) (off : r.Wraps) (s : Wst r) (c : ℕ)
    (T : Inner.Cover) (hJ : J s) (hc : c ≤ cap C s) (hT : new = false → T = blank) :
    fixed G (Held.answer C qs new (.bind m i off) (proj s T)) =
      (run (qs * r.K) inputMass G new (host C qs (.bind m i off) s) (c, T)).map fun r => (r.1.1, proj r.1.2 r.2.2) := by
  rw [run_host]
  obtain ⟨g, st⟩ := s
  have pj : proj (g, st) T = { st with g := some g, set := merge blank T } := rfl
  rw [pj]
  rcases hm : st.contents[m]? with _ | a
  · simp only [Held.answer, code, hm]; simp only [Rime.Core.Anew.run_pure, PMF.pure_map]; rfl
  by_cases h : ¬ st.k.lost ∧ i ∉ C ∧ a.y i = none ∧ Held.Room qs st.contents i
  swap
  · simp only [Held.answer, code, hm]
    simp only [eq_false h, if_false, Rime.Core.Anew.run_pure, PMF.pure_map]; rfl
  by_cases l : ¬ a.spoilt ∧ Full C (joined a i 0)
  swap
  · simp only [Held.answer, code, hm]
    have e (y : Fin r.K → Pair) : (¬a.spoilt ∧ ∀ j ∉ C, (update a.y i (some y) j).isSome) = False :=
      eq_false fun u => l ⟨u.1, (full_joined C a i y).1 u.2⟩
    simp only [eq_true h, if_true, eq_false l, if_false, e]
    rw [fixed_bind, Rime.Core.Anew.fixed_sample, Rime.Core.Anew.run_map, Rime.Core.Anew.run_sample, PMF.map_comp, PMF.map_comp,
      PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  have room : c + r.K ≤ qs * r.K := by
    have := room_full C qs h.2.1 h.2.2.2; have : c ≤ full C st.contents * r.K := hc; nlinarith
  have fit (k : Fin r.K) : Fits inputMass (nonceLaw r) (spots st a.mu off k) fun _ => True :=
    fits_of hI ok _ _ _ ((hF r _ ok.width.1 (hJ.2 h.1)).1) _
  rw [answer_done C qs G hm h l,
    code_done C qs G hm h l new c T room fit, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  cases new
  · obtain rfl := hT rfl
    simp only [Bool.false_eq_true, if_false, PMF.pure_map]; rfl
  · simp only [if_true, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun o => ?_)
    simp only [Function.comp, proj, doneState, codeState, if_true]
    rw [Rime.Core.Anew.merge_blank_puts _ (fun k j => by rw [spots, points_eq, Rime.Core.length_points]),
      puts_eq _ (fun k => points_injective' _ _ _ _)]
    rfl
end AllLive.Proof.Fresh
