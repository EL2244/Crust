import LargeTables.Proof.Signer.Early.Late

/-! # The walk along a complete list reads each value once -/
noncomputable section
namespace LargeTables.Signer.Chain
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {F : Form} {p : Profile}

abbrev Plans (F : Form) := Name → Option (Name × Chal × F.M × Option Pair)
abbrev Values := Name → Fin 16 → Out
/-- The values of this attempt are uniform, apart from all others. -/
def Loose (ν : PMF Values) (a : Name) : Prop := redraw a (unif (Fin 16 → Out)) ν = ν
theorem Loose.put {ν : PMF Values} {a b : Name} (h : Loose ν b) (n : b ≠ a) (o) : Loose (ν.map (update · a o)) b := by
  have e : ν.map (update · a o) = redraw a (.pure o) ν := by
    refine ext_mean fun f => ?_
    simp only [redraw, mean_map, mean_bind, mean_pure]; congr!
  rw [Loose, e, redraw_comm n, h]
/-- A pass ends the cells. -/
def Last (m : List (Cell F)) : Prop := ∀ (j : ℕ) y, m[j]? = some y → y.2 ≠ none → m.length = j + 1
/-- The plans after a walk. -/
structure Laid (xs : List Position) (live : Bool) (cs : List (Option Chal)) (m : List (Cell F)) (pl pl' : Plans F) : Prop where
  last : Last m
  dead : live = false → m = []
  off : ∀ κ, (∀ x ∈ xs, x.kit ≠ κ) → pl' κ = pl κ
  at' : ∀ (i : ℕ) x, xs[i]? = some x → pl' x.kit = ((cs[i]?.join).bind fun c => m[i]?.map fun y => (x.attempt, c, y)).or (pl x.kit)
/-- The walk has read the values of this attempt. -/
def Read (xs : List Position) (live : Bool) (m : List (Cell F)) (a : Name) : Prop :=
  live = true ∧ ∃ (i : ℕ) (x : Position), xs[i]? = some x ∧ x.attempt = a ∧ ∀ j < i, ∃ D, m[j]? = some (D, none)

theorem Laid.idle {x xs live c cs} {m : List (Cell F)} {pl pl'} (nk : ∀ y ∈ xs, y.kit ≠ x.kit) (h : Laid xs false cs m pl pl') :
    Laid (x :: xs) live (c :: cs) m pl pl' := by
  obtain rfl := h.dead rfl
  refine ⟨h.last, fun _ => rfl, fun κ n => h.off κ fun y m => n y (List.mem_cons_of_mem _ m), fun i y m => ?_⟩
  rcases i with _ | i
  · obtain rfl : x = y := by simpa using m
    simpa using h.off _ nk
  · simpa using h.at' i y m
theorem Laid.cons {x xs c cs D z} {m : List (Cell F)} {pl pl'} (nk : ∀ y ∈ xs, y.kit ≠ x.kit)
    (h : Laid xs z.isNone cs m (update pl x.kit (some (x.attempt, c, D, z))) pl') : Laid (x :: xs) true (some c :: cs) ((D, z) :: m) pl pl' := by
  refine ⟨fun j y' m' t => ?_, nofun, fun κ n => ?_, fun i y' m' => ?_⟩
  · rcases j with _ | j
    · obtain rfl : (D, z) = y' := by simpa using m'
      rw [h.dead (by cases z; exacts [absurd rfl t, rfl])]; rfl
    · simp [h.last j y' m' t]
  · rw [h.off κ fun y m => n y (List.mem_cons_of_mem _ m), update_of_ne (n x (by simp)).symm]
  · rcases i with _ | i
    · obtain rfl : x = y' := by simpa using m'
      simp [h.off _ nk]
    · simpa [update_of_ne (nk y' (List.mem_of_getElem? m'))] using h.at' i y' m'
theorem Read.cons {x xs D z a} {m : List (Cell F)} (h : Read xs z.isNone m a) : Read (x :: xs) true ((D, z) :: m) a := by
  obtain ⟨t, i, x', a₁, a₂, a₃⟩ := h
  refine ⟨rfl, i + 1, x', a₁, a₂, fun j hj => ?_⟩
  rcases j with _ | j
  · exact ⟨D, by cases z; exacts [rfl, nomatch t]⟩
  · exact a₃ j (by omega)
theorem elim_map {α β : Type} (f : α → β) (g : β → ℝ≥0∞) (r : Option α) : (r.map f).elim 0 g = r.elim 0 fun a => g (f a) := by cases r <;> rfl
theorem mean_cons {b : Bool} {q : PMF (List (Cell F))} {y} {f : List (Cell F) → ℝ≥0∞} :
    mean (if b then q.map (y :: ·) else .pure [y]) f = mean (if b then q else .pure []) fun m => f (y :: m) := by cases b <;> simp

variable {test : Test F} {ball : Seed → Out} {k : Public}
theorem walk_le (s : Seen F p) (l : Listing p) (pl₀ : Plans F) (xs : List Position) (nk : (xs.map (·.kit)).Nodup) (na : (xs.map (·.attempt)).Nodup)
    (live : Bool) (pl : Plans F) (ν : PMF Values) (P : Name → Prop) (hν : ∀ a, P a → Loose ν a) (hP : ∀ x ∈ xs, P x.attempt)
    (g : Writes × Drawn → List (Cell F) → ℝ≥0∞) (G : Writes × Drawn × Plans F → Values → ℝ≥0∞)
    (le : ∀ w m pl' ν', w.2.length = xs.length → Laid xs live (w.2.map (·.2)) m pl pl' → (∀ a, P a → ¬ Read xs live m a → Loose ν' a) →
      g w m ≤ mean ν' (G (w.1, w.2, pl'))) :
    mean (openAll ball k.1.2 l xs) (fun w => mean (if live then chain (fun _ _ => unif F.M) (testAt s test) (xs.zip (w.2.map (·.2))) else .pure [])
      (g w)) ≤ mean ν fun v => mean (earlyWalk ball k test False ⟨s, v, pl₀⟩ l xs live pl) fun r => r.elim 0 (G · v) := by
  induction xs generalizing live pl ν P g G with
  | nil =>
    have := le ([], []) [] pl ν rfl ⟨nofun, fun _ => rfl, fun _ _ => rfl, nofun⟩ fun a h _ => hν a h
    simpa [openAll, earlyWalk, chain] using this
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nk na
    have tail (y o) (live' : Bool) (pl₁ : Plans F) (ν' : PMF Values) (P' : Name → Prop) (hν : ∀ a, P' a → Loose ν' a) (hP : ∀ x ∈ xs, P' x.attempt)
        (f : List (Cell F) → List (Cell F)) (laid : ∀ cs m pl', Laid xs live' cs m pl₁ pl' → Laid (x :: xs) live (pickOf ball o :: cs) (f m) pl pl')
        (read : ∀ m a, P a → ¬ Read (x :: xs) live (f m) a → P' a ∧ ¬ Read xs live' m a) :=
      ih nk.2 na.2 live' pl₁ ν' P' hν hP (fun w m => g (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2) (f m))
        (fun w v => G (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2) v) fun w m pl' ν'' a b c =>
          le (_, _) _ pl' ν'' (by simp [a]) (laid _ _ _ b) fun a h n => c a (read m a h n).1 (read m a h n).2
    have rest (a) (h : P a ∧ a ≠ x.attempt) (o) : Loose (ν.map (update · x.attempt o)) a := (hν a h.1).put h.2 o
    have rest' (y) (m : y ∈ xs) : P y.attempt ∧ y.attempt ≠ x.attempt := ⟨hP y (List.mem_cons_of_mem _ m), na.1 y m⟩
    cases live with
    | false =>
      simp only [openAll, earlyWalk, mean_bind', mean_pure', Bool.false_eq_true, if_false, Option.elim_none, mean_map', elim_map]
      rw [mean_comm ν]
      refine mean_mono _ fun y _ => ?_
      rw [mean_comm ν]
      refine mean_mono _ fun o _ => ?_
      simpa only [Bool.false_eq_true, if_false, id] using tail y o false pl ν P hν (fun y m => (rest' y m).1) id
        (fun cs m pl' => Laid.idle nk.1) fun m a h _ => ⟨h, fun r => nomatch r.1⟩
    | true =>
      rw [mean_redraw (hν _ (hP x (by simp)))]
      simp only [openAll, earlyWalk, mean_bind', mean_pure', if_true, update_self, false_and, if_false]
      rw [mean_comm ν, mean_comm (unif Plus)]
      refine mean_mono _ fun o _ => ?_
      rw [mean_comm ν]
      refine mean_mono _ fun y _ => ?_
      have self (m : List (Cell F)) (a) (h : ¬ Read (x :: xs) true m a) : a ≠ x.attempt := fun e => h ⟨rfl, 0, x, rfl, e.symm, nofun⟩
      cases c : pickOf ball o with
      | none =>
        have := tail y o false pl _ _ (rest · · o) rest' id (fun cs m pl' => Laid.idle nk.1) fun m a h n => ⟨⟨h, self _ _ n⟩, fun r => nomatch r.1⟩
        simp only [c, mean_map, Bool.false_eq_true, if_false, id] at this
        simpa only [List.map_cons, List.zip_cons_cons, chain, Option.elim_none, mean_map', elim_map] using this
      | some c' =>
        simp only [List.map_cons, List.zip_cons_cons, chain, Option.elim_some, mean_bind', mean_bind, mean_map', elim_map, mean_cons]
        rw [mean_comm ν, mean_comm (openAll ..)]
        refine mean_mono _ fun D _ => ?_
        rw [mean_comm ν, mean_comm (openAll ..)]
        refine mean_mono _ fun z _ => ?_
        have := tail y o z.isNone (update pl x.kit (some (x.attempt, c', D, z))) _ _ (rest · · o) rest' ((D, z) :: ·)
          (fun cs m pl' h => c ▸ h.cons nk.1) fun m a h n => ⟨⟨h, self _ _ n⟩, fun r => n r.cons⟩
        simpa only [c, mean_map] using this

end LargeTables.Signer.Chain
