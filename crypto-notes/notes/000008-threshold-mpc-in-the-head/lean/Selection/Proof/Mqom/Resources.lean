import Selection.Proof.Mqom.Log
/-! The calls of the reduction, and blind guessing. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params} {α β : Type}

theorem length_flatMap_le (l : List α) (g : α → List β) {n : Nat} (h : ∀ a ∈ l, (g a).length ≤ n) :
    (l.flatMap g).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (.head _)
    have := ih fun a ha => h a (.tail _ ha)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem length_guesses (ν) (ss : List (Session P)) (q) : (guesses ν ss q).length ≤ ν * 2 := by
  refine Nat.le_trans (length_flatMap_le _ _ (n := 2) fun s _ => ?_) (Nat.mul_le_mul_right _ (List.length_take_le ..))
  refine Nat.le_trans (length_flatMap_le _ _ (n := 2) fun (e, r) _ => ?_) ?_
  · cases h : r.solve s e ⟨q.out⟩ <;> simp [h]
  · cases List.find? _ _ <;> simp

theorem counted_append (a b : Log) : counted (a ++ b) = counted a + counted b := by simp [counted]
theorem counted_flatMap (l : List α) (g : α → Log) {n : Nat} (h : ∀ a ∈ l, counted (g a) ≤ n) :
    counted (l.flatMap g) ≤ l.length * n := by
  rw [counted, List.filter_flatMap]; exact length_flatMap_le _ _ h

theorem all_tabulate {S : Sig} {Q : α → Prop} {n : Nat} {g : Fin n → Prog S α} (h : ∀ i, All Q (g i)) :
    All (fun v => ∀ a ∈ v.toList, Q a) (tabulate n g) := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih =>
    exact (ih fun _ => h _).bind fun v hv => (h _).bind fun a ha => by
      simp only [pure_eq, all_pure, Vector.toList_push, List.mem_append, List.mem_singleton]; grind
theorem all_vec {S : Sig} {Q : α → Prop} {p : Prog S α} (h : All Q p) (n) :
    All (fun v => ∀ a ∈ v.toList, Q a) (vec p n) := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    exact ih.bind fun v hv => h.bind fun a ha => by
      simp only [all_pure, Vector.toList_push, List.mem_append, List.mem_singleton]; grind
theorem all_skip {S : Sig} {Q : β → Prop} {p : Prog S α} {k : α → Prog S β} (h : ∀ a, All Q (k a)) : All Q (p >>= k) :=
  all_bind.2 (all_of_forall h p)

theorem all_simSession (pk : PK P) : All (fun r => counted r.2.2 ≤ nodeCalls P) (simSession pk) := by
  refine all_skip fun _ => all_skip fun ch => all_skip fun _ => all_skip fun _ => all_skip fun _ => all_skip fun _ =>
    all_skip fun _ => all_skip fun _ => all_skip fun _ => ?_
  dsimp only
  split <;> exact all_skip fun _ => (all_tabulate fun _ => all_logged (calls_leavesWith ..)).bind fun v hv => by
    simpa [nodeCalls] using counted_flatMap _ _ hv

theorem all_candidates {D : (scheme P).Distinguisher} {qp q} (hD : Budget D qp q) (ν pk) :
    All (fun gs => gs.length ≤ 2 * ν * (q + genCalls P + qp * nodeCalls P)) (candidates ν qp D pk) := by
  refine (all_logged (calls_equations _)).bind fun r h1 => (all_vec (all_simSession pk) qp).bind fun v h2 =>
    (all_logged (hD _ _ (by simp))).bind fun r' h3 => ?_
  refine Nat.le_trans (length_flatMap_le _ _ fun _ _ => length_guesses ..) ?_
  have := counted_flatMap _ _ h2
  rw [Vector.length_toList] at this
  rw [Nat.mul_comm, Nat.mul_comm ν]
  refine Nat.mul_le_mul_left _ ?_
  show counted _ ≤ _
  simp only [counted_append]; omega

theorem calls_block : Calls (block : Prog (O P) K) 0 := fun _ => trivial
theorem calls_vec {p : Prog (O P) α} (h : Calls p 0) (n) : Calls (vec p n) 0 := atMost_vec h n

theorem calls_simSession (pk : PK P) : Calls (simSession pk) (genCalls P + 3 * nodeCalls P) := by
  refine (calls_vec (atMost_bits _ _) _).skip fun _ => (calls_search ..).skip fun ch => Calls.skip ?_ fun _ =>
    calls_block.skip fun _ => (calls_vec (calls_vec calls_block _) _).skip fun _ =>
    (calls_vec (calls_block.skip fun _ => calls_block.last) _).skip fun _ => (calls_vec calls_block _).skip fun _ =>
    (calls_vec calls_block _).skip fun _ =>
    AtMost.mono (n := genCalls P + nodeCalls P + 2 * nodeCalls P)
      (Calls.seq (calls_recompute _ _ _ _ _ _ _) fun _ => ?_) ?_
  rotate_right
  · omega
  · cases ch
    · exact calls_vec (atMost_bits _ _) _
    · trivial
  · have h {i : Indices P} {salt z c} : Calls (tabulate P.tau fun e =>
        logged (leavesWith salt e i[e].toNat (z : Paths P)[e] ⟨0, (c : Vector _ P.tau)[e], 0, 0⟩)) (nodeCalls P) :=
      calls_tabulate fun _ => atMost_logged (calls_leavesWith ..)
    dsimp only
    split
    · exact ((calls_released ..).seq fun _ => h.last).mono (by omega)
    · exact (Calls.skip (atMost_pure _ _) fun _ => h.last).mono (by omega)

theorem reductionCalls : ReductionCalls := by
  intro P ν qp q D pk hD
  constructor
  · rw [← Nat.zero_add (2 * ν * _)]
    refine AtMost.bind_on (P := fun gs => gs.length ≤ 2 * ν * (q + genCalls P + qp * nodeCalls P))
      (atMost_lift_zero (fun q => atMost_ask (S := GuessSig P) (p := GuessQ.isGuess) (.fn q)) _) ?_ fun gs hg => ?_
    · have := all_candidates hD ν pk
      generalize candidates ν qp D pk = p at this
      induction p with
      | pure a => exact this
      | unif n k ih => exact fun i => ih i (this i)
      | query q k ih => exact fun r => ih r (this r)
    · exact (AtMost.map (atMost_mapList (n := 1) fun g _ =>
        atMost_ask (S := GuessSig P) (p := GuessQ.isGuess) (.guess g)) _).mono (by omega)
  · refine AtMost.bind (m := 0) (AtMost.lift (p := Call.counts)
      (fun q => atMost_ask (S := GuessSig P) (p := GuessQ.counts) (.fn q)) ?_) fun gs =>
      AtMost.map (atMost_mapList (n := 0) fun g _ => atMost_ask (S := GuessSig P) (p := GuessQ.counts) (.guess g)) _
    refine (Calls.seq (atMost_logged (calls_equations _)) fun _ => Calls.seq (atMost_vec (calls_simSession pk) qp)
      fun _ => Calls.last (atMost_logged (hD _ _ (by simp)))).mono ?_
    grind

theorem simulate_guesses (δ : K) (gs : List K) (won : Bool) :
    ∃ l, (mapList (β := Bool) (fun g => ask (S := GuessSig P) (.guess g)) gs).simulate (pgowOracles δ) won =
      .pure (l, won || gs.contains δ) := by
  induction gs generalizing won with
  | nil => exact ⟨[], by simp [mapList]⟩
  | cons g gs ih =>
    obtain ⟨l, h⟩ := ih (won || g == δ)
    refine ⟨(g == δ) :: l, ?_⟩
    rw [mapList, simulate_bind]
    show (Prog.simulate _ (Prog.bind _ _) (won || g == δ)) = _
    rw [simulate_bind, h, List.contains_cons, BEq.comm (a := δ), Bool.or_assoc]; rfl

theorem pgow_of_list (f : Fns P) (p : PK P → Prog (O P) (List K)) :
    (scheme P).probOthers f (pgowGame fun pk => do
      let gs ← (p pk).lift fun q => ask (S := GuessSig P) (.fn q)
      let _ ← mapList (β := Bool) (fun g => ask (S := GuessSig P) (.guess g)) gs) =
    ex f gen fun kp => ex f (p kp.1) fun gs => ind (kp.2[0] ∈ gs) := by
  show ex f _ _ = _
  rw [pgowGame, ex_bind]
  congr 1; funext (pk, w)
  have : ((p pk).lift fun q => ask (S := GuessSig P) (.fn q)).simulate (pgowOracles w[0]) false =
      (p pk).bind fun a => .pure (a, false) := by
    generalize p pk = p
    induction p with
    | pure a => rfl
    | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
    | query q k ih => exact congrArg (Prog.query q) (funext ih)
  simp only [bind_eq, simulate_bind, this, bind_assoc', pure_bind']
  refine (ex_bind _ _ _).trans (congrArg _ (funext fun gs => ?_))
  obtain ⟨l, h⟩ := simulate_guesses (P := P) w[0] gs false
  rw [h]
  show (if (false || gs.contains w[0]) = true then (1 : Rat) else 0) = _
  simp [ind_ite]

theorem blindGuessing : BlindGuessing := by
  intro P H gs hn
  constructor
  · refine (congrArg icm (funext fun E => ?_)).trans (expect_const _ _)
    refine (pgow_of_list _ fun _ => pure gs).trans ?_
    simp only [ex_gen, ex_pure, avg_const]
    refine (avg_vec_entry (0 : Fin 2) fun a : K => ind (a ∈ gs)).trans ?_
    simp only [← lsum_ind_eq_of_nodup hn, avg_lsum]
    rw [lsum_congr fun c _ => (avg_congr fun a => ind_congr eq_comm).trans (avg_ind_eq c), lsum_const, card_gf]
    grind
  · intro pk n
    induction gs generalizing n with
    | nil => simp [guessAll, mapList]
    | cons g gs ih =>
      have := ih (List.nodup_cons.1 hn).2 (n - 1)
      simp only [guessAll, bind_eq, mapList, ask, query_bind, pure_bind', bind_assoc', atMost_query, GuessQ.isGuess,
        pure_eq, List.length_cons, ite_true, forall_const] at this ⊢
      rw [this]; omega

end Selection.Mqom
