import Selection.Proof.Mqom.Resources
/-! A distinguisher that guesses the key. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params} {α β : Type} (f : Fns P)

theorem det_mapList {S : Sig} {g : α → Prog S β} (h : ∀ a, Deterministic (g a)) (l : List α) :
    Deterministic (mapList g l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact det_bind (h a) fun _ => det_bind ih fun _ => trivial
theorem ev_mapList (g : α → Prog (O P) β) (l : List α) : ev f (mapList g l) = l.map fun a => ev f (g a) := by
  induction l <;> simp [mapList, *]

theorem det_keyGuesser (e : Fin P.tau) (gs pk l) : Deterministic (keyGuesser e gs pk l) := by
  match l with
  | [] => trivial
  | (R, pub, _, y) :: _ =>
    refine det_bind (det_search _ _) fun r => ?_
    match r with
    | none => trivial
    | some (_, i) => exact det_bind (det_openedNodes ..) fun _ => det_bind (det_mapList (fun _ => det_leaf _ _ _) _) fun _ => trivial

theorem budget_keyGuesser (e : Fin P.tau) (gs) : Budget (keyGuesser e gs) 1 (P.tau * 2 ^ P.ell + 5 * gs.length) := by
  intro pk l _
  match l with
  | [] => trivial
  | (R, pub, _, y) :: _ =>
    refine (calls_search _ _).skip fun r => ?_
    match r with
    | none => trivial
    | some (_, i) =>
      exact Calls.seq (calls_openedNodes ..) fun _ =>
        Calls.last ((atMost_mapList fun _ _ => calls_leaf ..).mono (by omega))

attribute [local irreducible] sampleChallenge

def accepts (e : Fin P.tau) (gs : List K) (salt : K) (z : Paths P) (c : K × K) : Prop :=
  ∃ g ∈ gs, (ev f (leaf salt e (g + z[e].toList.sum))).com = c

theorem ev_keyGuesser (e : Fin P.tau) (gs pk) {R : Vector (BitVec 256) 1} {n i}
    (h : ev f (sampleChallenge R[0]) = some (n, i)) (pk' salt z c aux α₁) :
    let r := ev f (recompute pk' salt i z c aux α₁)
    ev f (keyGuesser e gs pk [(R, r.1, r.2, ev f (released salt i z))]) = true ↔ accepts f e gs salt z c[e] := by
  intro r
  obtain ⟨-, h2, -, -, h5⟩ := copies_recompute f pk' salt i z c aux α₁
  have h5 : r.1.coms[e].get i[e].toNat = c[e] := by simpa using congrArg (·[e]) h5
  simp only [keyGuesser, ev_bind, h, ev_pure, r, h2, ev_mapList, List.any_map, List.any_eq_true,
    Function.comp, beq_iff_eq, accepts] at h5 ⊢
  rw [h5, openedNodes_released]

theorem hidden_com (δ salt roots) (i : Indices P) (e : Fin P.tau) : let leaves := ev f (allLeaves δ salt roots)
    leaves[e].get i[e].toNat =
      ev f (leaf salt e (δ + (Forest.paths (leaves.map (·.map (·.seed))) i)[e].toList.sum)) := by
  intro leaves
  obtain ⟨h1, h2⟩ := correlated_spec f (nodeKey P salt e) ell_pos δ roots[e]
  generalize ht : ev f (correlated (nodeKey P salt e) P.ell δ roots[e]) = t at h1 h2
  have hl : leaves[e] = t.map fun u => ev f (leaf salt e u) := by simp [leaves, allLeaves, ← ht]
  have hs : (leaves.map (·.map (·.seed)))[e] = t := by
    simp only [Fin.getElem_fin, Vector.getElem_map] at hl ⊢; simp [hl, Tree.map_map, seed_leaf, Tree.map_id']
  have ho := opened_paths f (leaves.map (·.map (·.seed))) i (nodeKey P salt e) e
  have hsum := sum_seeds f salt e i[e].toNat (Forest.paths (leaves.map (·.map (·.seed))) i)[e] δ (0, 0) 0 0
  rw [seeds_leavesWith, ho, hs, sum_fill] at hsum
  rw [← fill_sibling f (nodeKey P salt e) i[e].toNat h1, sum_fill] at h2
  rw [hl, Tree.get_map]; congr 2; grind

theorem avg_mem {gs : List K} (hn : gs.Nodup) : avg (fun w : Vector K 2 => ind (w[0] ∈ gs)) = gs.length / 2 ^ 128 := by
  refine (avg_vec_entry (0 : Fin 2) fun a : K => ind (a ∈ gs)).trans ?_
  simp only [← lsum_ind_eq_of_nodup hn, avg_lsum]
  rw [lsum_congr fun c _ => (avg_congr fun a => ind_congr eq_comm).trans (avg_ind_eq c), lsum_const, card_gf]
  grind

theorem avg_image (gs : List K) (X : K → K × K) :
    avg (fun c => ind (∃ g ∈ gs, X g = c)) ≤ gs.length / 2 ^ 256 := by
  have := avg_ind_exists_le_mul (ε := 1 / 2 ^ 256) gs (fun g c => X g = c) fun g _ => by
    have := avg_pair True (X g)
    rw [ind_true trivial, Rat.mul_one] at this
    rw [← this]
    exact avg_mono fun c => ind_mono fun h => ⟨trivial, h.symm⟩
  grind

theorem pgow_guessFirst (Q) (gs : PK P → Prog (O P) (List K)) : (scheme P).probOthers f (pgowGame (guessFirst Q gs)) =
    avg fun w => avg fun seed => ex f (gs (ev f (publicKey w seed))) fun l => ind (w[0] ∈ l.take Q) := by
  have := pgow_of_list f fun pk => do pure ((← gs pk).take Q)
  simp only [ex_bind, ex_pure, ex_gen] at this
  rw [← this]
  congr 2; funext pk
  simp only [guessFirst, guessAll, bind_eq, pure_eq, lift_bind, lift_pure, bind_assoc', pure_bind']

theorem keyGuessing : KeyGuessing := by
  intro P (f : Fns P) e gs Q q hq
  refine ⟨?_, fun pk l hl => Calls.seq (hq pk) fun g =>
    (budget_keyGuesser e (g.take Q) pk l hl).mono (by have := List.length_take_le Q g; omega), fun pk => ?_⟩
  rotate_left
  · rw [← Nat.zero_add Q]
    refine AtMost.bind (atMost_lift_zero (fun q => atMost_ask (S := GuessSig P) (p := GuessQ.isGuess) (.fn q)) _) fun g => ?_
    refine AtMost.mono (AtMost.map (atMost_mapList (n := 1) fun g _ =>
      atMost_ask (S := GuessSig P) (p := GuessQ.isGuess) (.guess g)) _) ?_
    have := List.length_take_le (0 + Q) g; omega
  have hw := pgow_guessFirst f Q gs
  generalize (scheme P).probOthers f (pgowGame _) = x at hw
  let ok (R : Vector (BitVec 256) 1) := ind ((ev f (sampleChallenge R[0])).isSome = true)
  have hs : selProb f = avg ok := by
    show ex f _ _ = _
    simp only [ex_bind, ex_vec (ex_bits _), ex_det ((scheme P).sel_det _), ex_pure, ind_bool]; rfl
  have game (T : PK P → Vector K 2 → Option (scheme P).Ch → Prog (O P) (scheme P).Triple) :
      (scheme P).probOthers f ((scheme P).zkGame T 1 (testFirst e Q gs)) = avg fun w => avg fun seed => avg fun R =>
        ex f (gs (ev f (publicKey w seed))) fun l =>
          ex f (T (ev f (publicKey w seed)) w (ev f (sampleChallenge R[0]))) fun t =>
            ind (ev f (keyGuesser e (l.take Q) (ev f (publicKey w seed)) [(R, t)]) = true) := by
    show ex f _ _ = _
    have one {α : Type} (p : Prog (O P) α) (g) : ex f (vec p 1) g = ex f p fun a => g #v[a] := ex_bind p _ g
    rw [Scheme.zkGame, ex_bind, ex_gen]
    refine avg_congr fun w => avg_congr fun seed => ?_
    rw [ex_bind, one, ex_bind, ex_vec (ex_bits _)]
    refine avg_congr fun R => ?_
    rw [ex_bind, ex_det ((scheme P).sel_det _), ex_bind]
    refine Eq.trans ?_ (expect_comm ..)
    refine congrArg _ (funext fun t => (ex_bind ..).trans (congrArg _ (funext fun l => ?_)))
    exact (ex_det (det_keyGuesser ..) _).trans (ind_bool _)
  have refuse {R : Vector (BitVec 256) 1} (h : ev f (sampleChallenge R[0]) = none) (l pk t) :
      ind (ev f (keyGuesser e l pk [(R, t)]) = true) = 0 := ind_false (by simp [keyGuesser, h])
  have real : avg ok * x ≤ (scheme P).probOthers f ((scheme P).zkGame (scheme P).realTriple 1 (testFirst e Q gs)) := by
    rw [game, hw, ← avg_mul_left]
    refine avg_mono fun w => ?_
    rw [← avg_mul_left]
    refine avg_mono fun seed => ?_
    rw [← avg_mul_right]
    refine avg_mono fun R => ?_
    have hk := keyPair_gen f w seed
    generalize ev f (publicKey w seed) = pk at hk
    rw [ex, ← expect_mul_left]
    refine ex_mono _ fun l => ?_
    simp only [Scheme.realTriple, pre, ex_bind, ex_block, ex_vec ex_block, ex_det (det_preFrom ..), ex_pure]
    refine le_avg fun salt => le_avg fun roots => ?_
    rw [← ind_and]
    refine ind_mono fun ⟨h1, h2⟩ => ?_
    obtain ⟨⟨n, i⟩, h⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨z, c, θw, θv, hp, ha⟩ : ∃ z c θw θv, ev f (preFrom pk w salt roots) =
        ev f (preWith pk w salt i z c θw θv) ∧ accepts f e (l.take Q) salt z c[e] :=
      ⟨_, _, _, _, preFrom_eq f pk w salt i roots, w[0], h2, by
        rw [← hidden_com f w[0] salt roots i e]; simp only [Fin.getElem_fin, Vector.getElem_ofFn]⟩
    rw [h, hp, ev_preWith]
    have := (ev_keyGuesser f e (l.take Q) pk h pk salt z c ((linesWith f pk w salt i z c θw θv).map (·.aux))
      ((linesWith f pk w salt i z c θw θv).map (·.α₁))).2 ha
    rwa [ev_recompute, evalLines_linesWith salt i _ _ hk, ← release_forestWith _ w salt i _ n] at this
  have ideal : (scheme P).probOthers f ((scheme P).zkGame (fun pk _ => sim pk) 1 (testFirst e Q gs)) ≤
      avg ok * (Q / 2 ^ 256) := by
    rw [game]
    refine avg_le fun w => avg_le fun seed => ?_
    rw [← avg_mul_right]
    refine avg_mono fun R => expect_le _ fun l => ?_
    cases h : ev f (sampleChallenge R[0]) with
    | none => simp only [refuse h, ex_const, ok, h]; rw [ind_false (by simp), Rat.zero_mul]; exact Rat.le_refl
    | some ch =>
      obtain ⟨n, i⟩ := ch
      simp only [ex_sim, indices, ex_pure, simOut, Option.isSome, ite_true, ev_keyGuesser f e _ _ h, avg_const, ok, h]
      rw [ind_true trivial, Rat.one_mul]
      refine avg_le fun salt => avg_le fun z => ?_
      rw [avg_vec_entry e fun c => ind (accepts f e (l.take Q) salt z c)]
      exact Rat.le_trans (avg_image _ _) (div_le_div_right' (by decide +kernel) (by exact_mod_cast List.length_take_le Q l))
  rw [hs, Scheme.advZk]
  grind

theorem budgetCounts : BudgetCounts := by
  intro P q n
  have : Nonempty (PK P) := ⟨⟨0, .replicate _ 0⟩⟩
  cases q <;> simp [Budget, ask, atMost_query, Call.counts, GuessQ.counts, BitVec.msb_eq_getLsbD_last] <;> grind

end Selection.Mqom
