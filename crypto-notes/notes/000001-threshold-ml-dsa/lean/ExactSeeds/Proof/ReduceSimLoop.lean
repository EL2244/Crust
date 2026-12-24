import ExactSeeds.Proof.ReduceSimRel
import ExactSeeds.Proof.ReduceRecord
/-! # A batch goes on, in the simulator and in the online game -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (plainWorld)
variable {X : Ctx}

section Loop
variable {ρ : Rule} (b : ℕ)
/-- The simulator's state after one new attempt. -/
def simOne (x : Sim ρ) (p : Name × Name) (i : ℕ) : Sim ρ :=
  { x with index := update x.index (b, i) x.next, owner := update x.owner p.1 (some x.next), next := x.next + 1 }
/-- The simulator's state after the attempts `as`, which are numbered from `j`. -/
def simAfter (as : List (Name × Name)) (j : ℕ) (x : Sim ρ) : Sim ρ :=
  { x with
    index := fun a => if a.1 = b ∧ j ≤ a.2 ∧ a.2 < j + as.length then x.next + (a.2 - j) else x.index a
    owner := fun k => if k ∈ as.map Prod.fst then some (x.next + (as.map Prod.fst).idxOf k) else x.owner k
    next := x.next + as.length }
theorem simAfter_nil (j : ℕ) (x : Sim ρ) : simAfter b [] j x = x := by
  cases x
  simp only [simAfter, Sim.mk.injEq, List.length_nil, add_zero, List.map_nil, List.not_mem_nil, if_false, and_true]
  funext a
  rw [if_neg (by omega)]
theorem simAfter_cons {p : Name × Name} {as : List (Name × Name)} (h : p.1 ∉ as.map Prod.fst) (j : ℕ) (x : Sim ρ) :
    simAfter b as (j + 1) (simOne b x p j) = simAfter b (p :: as) j x := by
  simp only [simAfter, simOne, Sim.mk.injEq, List.length_cons, List.map_cons, List.mem_cons, and_true]
  refine ⟨funext fun a => ?_, funext fun k => ?_, by omega⟩
  · by_cases e : a = (b, j)
    · subst e; simp
    · rw [update_of_ne e]
      have : ¬ (a.1 = b ∧ a.2 = j) := fun q => e (Prod.ext q.1 q.2)
      split_ifs <;> first | rfl | omega
  · by_cases e : k = p.1
    · subst e; simp [h]
    · rw [update_of_ne e, List.idxOf_cons_ne _ (Ne.symm e)]
      simp only [e, false_or]
      split_ifs
      · congr 1; omega
      · rfl
/-- The records, with those closed whose kept parts the attempts `as` carry. -/
def shutAll (as : List (Name × Name)) (x : Sim ρ) (l : List (Online.Rec Online.Truth)) : List (Online.Rec Online.Truth) :=
  l.mapIdx fun i r => if ∃ p ∈ as, x.owner p.1 = some i then { r with stage := .closed } else r
/-- The record of a new attempt. -/
def newRec (y : Vec 5 ℤ) : Online.Rec Online.Truth := ⟨⟨y, [], 0⟩, .ready, []⟩
/-- The online game after the attempts `as`, with the nonces `ys`. -/
def gameAfter (as : List (Name × Name)) (x : Sim ρ) (o : Online.State Online.Truth) {n : ℕ} (ys : Fin n → Vec 5 ℤ) :
    Online.State Online.Truth := ⟨shutAll as x o.attempts ++ List.ofFn fun i => newRec (ys i), o.log⟩
/-- The online game after one new attempt. -/
def gameOne (x : Sim ρ) (p : Name × Name) (o : Online.State Online.Truth) (y : Vec 5 ℤ) : Online.State Online.Truth :=
  ⟨shutAll [p] x o.attempts ++ [newRec y], o.log⟩
theorem length_shutAll (as : List (Name × Name)) (x : Sim ρ) (l : List (Online.Rec Online.Truth)) :
    (shutAll as x l).length = l.length := List.length_mapIdx
theorem shutAll_get (as : List (Name × Name)) (x : Sim ρ) (l : List (Online.Rec Online.Truth)) (i : ℕ) :
    (shutAll as x l)[i]? = l[i]?.map fun r => if ∃ p ∈ as, x.owner p.1 = some i then { r with stage := .closed } else r :=
  List.getElem?_mapIdx
theorem gameAfter_nil (x : Sim ρ) (o : Online.State Online.Truth) (ys : Fin 0 → Vec 5 ℤ) : gameAfter [] x o ys = o := by
  cases o
  simp only [gameAfter, List.ofFn_zero, List.append_nil, Online.State.mk.injEq, and_true]
  exact List.ext_getElem? fun i => by simp [shutAll_get]
theorem gameAfter_cons {p : Name × Name} {as : List (Name × Name)} (h : p.1 ∉ as.map Prod.fst) (j : ℕ) (x : Sim ρ)
    (o : Online.State Online.Truth) (hl : ∀ p' ∈ as, x.owner p'.1 ≠ some o.attempts.length) (y : Vec 5 ℤ) {n : ℕ}
    (ys : Fin n → Vec 5 ℤ) :
    gameAfter as (simOne b x p j) (gameOne x p o y) ys = gameAfter (p :: as) x o (Fin.cons y ys : Fin (n + 1) → _) := by
  have own : ∀ p' ∈ as, (simOne b x p j).owner p'.1 = x.owner p'.1 := fun p' hp =>
    update_of_ne (fun q : p'.1 = p.1 => h (q ▸ List.mem_map_of_mem hp)) ..
  have iff (i : ℕ) : (∃ p' ∈ as, (simOne b x p j).owner p'.1 = some i) ↔ ∃ p' ∈ as, x.owner p'.1 = some i :=
    exists_congr fun p' => and_congr_right fun hp => by rw [own p' hp]
  have key : shutAll as (simOne b x p j) (shutAll [p] x o.attempts ++ [newRec y]) =
      shutAll (p :: as) x o.attempts ++ [newRec y] := by
    refine List.ext_getElem? fun i => ?_
    rw [shutAll_get]
    simp only [iff]
    rcases lt_trichotomy i o.attempts.length with l | l | l
    · rw [List.getElem?_append_left (by rwa [length_shutAll]), List.getElem?_append_left (by rwa [length_shutAll]),
        shutAll_get, shutAll_get, Option.map_map]
      congr 1
      funext r
      simp only [comp, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, exists_eq_or_imp]
      by_cases h1 : x.owner p.1 = some i <;> by_cases h2 : ∃ p' ∈ as, x.owner p'.1 = some i <;> simp [h1, h2]
    · subst l
      rw [List.getElem?_append_right (by rw [length_shutAll]), List.getElem?_append_right (by rw [length_shutAll]),
        length_shutAll, length_shutAll, Nat.sub_self, List.getElem?_cons_zero, Option.map_some,
        if_neg fun ⟨p', hp, q⟩ => hl p' hp q]
    · rw [List.getElem?_eq_none (by simp [length_shutAll]; omega), List.getElem?_eq_none (by simp [length_shutAll]; omega)]
      rfl
  simp only [gameAfter, gameOne, key, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.append_assoc, List.singleton_append]
end Loop

/-- The online game takes a new attempt on the parts `p` and draws its nonce from `D`. -/
def Steps (X : Ctx) (x : Sim X.ρ) (o : Online.State Online.Truth) (p : Name × Name) (D : PMF (Vec 5 ℤ)) : Prop :=
  (x.owner p.1 = none ∧ D = (nonce 3).bind fun k => (nonce 2).map (join k)) ∨
    ∃ i h s msg, x.owner p.1 = some i ∧ o.attempts[i]? = some ⟨h, s, msg⟩ ∧ s.Free ∧ X.Γ.carry = true ∧
      D = (nonce 2).map (join (keptOf h.y))
theorem Steps.online {x : Sim X.ρ} {o : Online.State Online.Truth} {p : Name × Name} {D : PMF (Vec 5 ℤ)}
    (h : Steps X x o p D) : X.online (.inr (.attempt (x.owner p.1))) o = D.map fun y => (some (), gameOne x p o y) := by
  rcases h with ⟨e, rfl⟩ | ⟨i, h, s, msg, e, q, f, c, rfl⟩
  · have : shutAll [p] x o.attempts = o.attempts := List.ext_getElem? fun i => by simp [shutAll_get, e]
    rw [e, online_new, PMF.map_bind]
    simp only [PMF.map_comp, gameOne, this]
    rfl
  · have : shutAll [p] x o.attempts = o.attempts.set i ⟨h, .closed, msg⟩ := List.ext_getElem? fun i' => by
      by_cases l : i = i'
      · subst l; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 q).1]; simp [shutAll_get, e, q]
      · rw [List.getElem?_set_ne l]; simp [shutAll_get, e, l]
    rw [e, online_carry q c f, PMF.map_comp]
    simp only [gameOne, this]
    rfl
/-- The loop over the attempts of a batch. -/
theorem lawWith_loop (e : Rho → Mat) (b : ℕ) (D : Name × Name → PMF (Vec 5 ℤ)) (as : List (Name × Name)) (j : ℕ)
    (x : Sim X.ρ) (o : Online.State Online.Truth) (hn : (as.map Prod.fst).Nodup) (ht : ∀ p ∈ as, Steps X x o p (D p))
    (hi : ∀ p ∈ as, ∀ p' ∈ as, ∀ i, x.owner p.1 = some i → x.owner p'.1 = some i → p.1 = p'.1) :
    lawWith X.online ((as.zipIdx j).foldlM (fun (x : Sim X.ρ) (q : (Name × Name) × ℕ) =>
      ask (plainWorld X.H e) (.attempt (x.owner q.1.1)) >>= fun _ => pure (simOne b x q.1 q.2)) x) o =
      (each as.length fun i => D as[i]).map fun ys => (simAfter b as j x, gameAfter as x o ys) := by
  induction as generalizing j x o with
  | nil =>
    rw [simAfter_nil]
    simp only [gameAfter_nil]
    exact (PMF.map_const ..).symm
  | cons p as ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have own : ∀ p' ∈ as, (simOne b x p j).owner p'.1 = x.owner p'.1 := fun p' hp =>
      update_of_ne (fun q : p'.1 = p.1 => h1 (q ▸ List.mem_map_of_mem hp)) ..
    have hl : ∀ p' ∈ as, x.owner p'.1 ≠ some o.attempts.length := fun p' hp q => by
      rcases ht p' (.tail _ hp) with ⟨e, -⟩ | ⟨i, h, s, msg, e, q', -⟩
      · rw [e] at q; cases q
      · rw [e] at q; cases q; simp at q'
    have step (y : Vec 5 ℤ) := ih (j + 1) (simOne b x p j) (gameOne x p o y) h2 (fun p' hp => by
      rcases ht p' (.tail _ hp) with ⟨e, d⟩ | ⟨i, h, s, msg, e, q, f⟩
      · exact .inl ⟨(own p' hp).trans e, d⟩
      · refine .inr ⟨i, h, s, msg, (own p' hp).trans e, ?_, f⟩
        have ne : x.owner p.1 ≠ some i := fun q' =>
          h1 (hi p (.head _) p' (.tail _ hp) i q' e ▸ List.mem_map_of_mem hp)
        simp only [gameOne]
        rw [List.getElem?_append_left (by rw [length_shutAll]; exact (List.getElem?_eq_some_iff.1 q).1), shutAll_get, q]
        simp [ne])
      fun p' hp p'' hp' i e e' => hi p' (.tail _ hp) p'' (.tail _ hp') i ((own p' hp).symm.trans e) ((own p'' hp').symm.trans e')
    rw [List.zipIdx_cons, List.foldlM_cons, bind_assoc]
    refine (show _ = (X.online (.inr (.attempt (x.owner p.1))) o).bind fun r => lawWith X.online (pure _ >>= _) r.2 from
      rfl).trans ?_
    rw [(ht p (.head _)).online, PMF.bind_map]
    simp only [pure_bind, comp_def, step, simAfter_cons b h1]
    rw [show each (p :: as).length (fun i => D (p :: as)[i]) = (D p).bind fun y =>
      (each as.length fun i => D as[i]).bind fun ys => .pure (Fin.cons y ys) from rfl, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.map_bind]
    simp only [PMF.pure_map, gameAfter_cons b h1 j x o hl]
    rfl
end ExactSeeds.Proof.Reduce
