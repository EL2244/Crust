import Selection.Proof.MqomOne.Rec
/-! The law of the simulator's output. -/
namespace Selection.MqomOne
open Faest Faest.Enum Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params} (f : Fns P)

/-- The simulator's output for given coins. -/
def simOut (pk : PK P) (ch : Option (scheme P).Ch) (i : Indices P) (salt : K) (z : Vector K (mask i).cover)
    (c aux : Vector (K × K) P.tau) (α₁ : Vector K P.tau) : (scheme P).Triple :=
  ((ev f (recompute pk salt i z.toList c (aux.map fun a => (a.1, cut P a.2)) α₁)).1,
    (ev f (recompute pk salt i z.toList c (aux.map fun a => (a.1, cut P a.2)) α₁)).2,
    if ch.isSome then z.toList else [])

theorem ex_sim (pk ch g) : ex f (sim pk ch) g = ex f (indices ch) fun i => avg fun salt => avg fun z => avg fun c =>
    avg fun aux => avg fun α₁ => g (simOut f pk ch i salt z c aux α₁) := by
  simp only [sim, ex_bind, ex_block, ex_vec (ex_blockPair f), ex_vec ex_block, ex_det (det_recompute ..), simOut,
    ex_pure]

theorem triple_preWith {pk w} (hk : KeyPair f pk w) (ch : Option (scheme P).Ch) (i) (hi : ∀ c, ch = some c → c.2 = i)
    (salt) (z : Vector K (mask i).cover) (β c θw θv) : let p := ev f (preWith pk w salt i z.toList β c θw θv)
    (p.1, p.2.1, (scheme P).phi ch p.2.2) = simOut f pk ch i salt z c (answers f pk w salt i z.toList c (θw, θv)).1
      (answers f pk w salt i z.toList c (θw, θv)).2 := by
  simp only [simOut, cut_answers, snd_answers, ev_recompute, evalLines_linesWith salt i _ c hk, ev_preWith]
  congr 2
  cases ch with
  | none => rfl
  | some ch => obtain ⟨n, j⟩ := ch; cases hi _ rfl; exact (phi_table ..).trans (opened_fill _ _ _ _ (by simp) _)

theorem uniformIsSimulated : UniformIsSimulated := by
  intro P (f : Fns P) pk w ch hk g
  show ex f _ g = ex f _ g
  rw [ex_sim]
  simp only [uniformTriple, ex_bind, ex_block, ex_vec (ex_blockPair f), ex_vec ex_block,
    ex_det (det_preWith ..), ex_pure]
  refine ex_indices_congr f ch fun i hi => avg_congr fun salt => avg_congr fun z => avg_congr fun c => ?_
  rw [← avg_prod fun y : Vector (K × K) P.tau × Vector K P.tau => g (simOut f pk ch i salt z c y.1 y.2),
    ← avg_inj _ (answers_inj f pk w salt i z.toList c), avg_prod]
  refine avg_congr fun θw => avg_congr fun θv => ?_
  exact (avg_congr fun β => congrArg g (triple_preWith f hk ch i hi salt z β c θw θv)).trans (avg_const _)

variable (pk : PK P) (ch i salt) (z : Vector K (mask i).cover) (c aux)

theorem pub_setLast (v s) : (simOut f pk ch i salt z c aux (setLast v s)).1 = (simOut f pk ch i salt z c aux v).1 :=
  pub_recompute f pk salt i _ c fun e he => by simp [setLast, he]

theorem getLast_slopes (pub : Pub P) (a) : getLast (slopes pub a) = (a[1], a[3]) := getLast_setLast (P := P)
  (.ofFn fun e => (pub.alphas.getD e (0, 0)).2) (a[1], a[3]) ▸ congrArg getLast (by
    ext e he : 1; simp only [slopes, setLast, Vector.getElem_ofFn, Fin.getElem_fin])

theorem hidden_simOut (v) : let a := (simOut f pk ch i salt z c aux v).2.1; (a[1], a[3]) = getLast v := by
  intro a; rw [← (copies_recompute f pk salt i z.toList c (aux.map fun a => (a.1, cut P a.2)) v).2.2.2.1, getLast_slopes]; rfl

theorem prob_sim (E : (scheme P).Triple → Prop) {_ : ∀ t, Decidable (E t)} :
    (scheme P).probOthers f (do let t ← sim pk ch; pure (decide (E t))) = ex f (sim pk ch) fun t => ind (E t) := by
  show ex f _ _ = _
  simp only [ex_bind, ex_pure, decide_eq_true_eq, ind_ite]

theorem minEntropy : MinEntropy := by
  intro P (f : Fns P) pk ch pub a
  rw [prob_sim, prob_sim, ex_sim, ex_sim]
  simp only [ex_mul_left, ← avg_mul_left]
  refine ex_mono _ fun i => avg_mono fun salt => avg_mono fun z => avg_mono fun c => avg_mono fun aux => ?_
  rw [avg_setLast]
  refine avg_mono fun v => ?_
  rw [← avg_pair _ (a[1], a[3])]
  refine avg_mono fun s => ind_mono fun ⟨h1, h2⟩ => ⟨pub_setLast .. ▸ h1, ?_⟩
  rw [← h2, hidden_simOut, getLast_setLast]

/-! The bound is met when all commitments, streams and hashes are 0. -/

def psiFns (P : Mqom.Params) : Fns P
  | .enc _ p => psi p
  | .dec .. => (0 : K)
  | .hash .. => (0 : BitVec _)

theorem α₀_zero (eqs y) (e : Nat) (u : Nat → K) (c aux a) : (ev (psiFns P) (evalLine eqs y salt e 0
    (rep P 0 (fun j => ev (psiFns P) (leaf salt e (u j))) ⟨c, (0, 0), 0⟩) aux a)).α₀ =
    ⟨pack (P := P) (.ofFn fun _ : Fin P.eta => 0) 128⟩ := by
  have he {n} (t) : (elem (0 : BitVec n) t : L P) = 0 := L.ext (by simp [elem])
  have ho : (omega 0 : L P) = 0 := L.ext (by simp [omega])
  have hv : (rep P 0 (fun j => ev (psiFns P) (leaf salt e (u j))) ⟨c, (0, 0), 0⟩).map
      (fun s => maskShare P s.w.2 s.v) =
      (rep P 0 (fun j => ev (psiFns P) (leaf salt e (u j))) ⟨c, (0, 0), 0⟩).map fun _ => 0 := by
    simp only [rep, map_treeOfFn]
    refine treeOfFn_congr fun j _ => ?_
    split
    · exact maskShare_zero
    · exact (maskShare_add (psi _) (psi _) (psi _) (psi _)).trans (GF.add_self _)
  simp only [evalLine, ev_bind, ev_pure, gamma]
  congr 2
  ext k hk : 1
  have hh (t x) : ev (psiFns P) (hash t x) = 0 := rfl
  have := congrArg (fun t : Tree K _ => t.total fun j v => (omega j * elem v.val k : L P)) hv
  simp only [Tree.total_map, GF.val_zero, he, L.mul_zero, total_zero] at this
  simp only [hh, he, ho, Vector.getElem_add, Vector.getElem_ofFn, mulVec, Vector.getElem_map, dot_zero, scale,
    L.zero_mul, L.add_zero, L.zero_add, this]

theorem minEntropyTight : MinEntropyTight := by
  intro P
  refine ⟨psiFns P, fun p hp H => ?_⟩
  let o : K := ⟨pack (P := P) (.ofFn fun _ : Fin P.eta => 0) 128⟩
  let pk : PK P := ⟨0, .replicate _ 0⟩
  let i : Indices P := .replicate _ 0
  let out := simOut (psiFns P) pk (some (0, i)) i
  let pub := (out 0 (.replicate _ 0) (.replicate _ (0, 0)) (.replicate _ (0, 0)) (.replicate _ 0)).1
  have H := H pk (some (0, i)) pub #v[o, 0, o, 0]
  rw [prob_sim, prob_sim] at H
  have hpos : 0 < ex (psiFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub) := by
    rw [ex_sim]
    refine avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ =>
      ind_nonneg _) 0 ?_
    refine avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _)
      (.replicate _ 0) <|
      avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ (0, 0)) <|
      avg_pos (fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ (0, 0)) <|
      avg_pos (fun _ => ind_nonneg _) (.replicate _ 0) ?_
    rw [ind_true rfl]; decide
  have heq : (ex (psiFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub ∧ t.2.1 = #v[o, 0, o, 0])) =
      1 / 2 ^ 256 * ex (psiFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub) := by
    rw [ex_sim, ex_sim]
    simp only [indices, ex_pure, ← avg_mul_left]
    refine avg_congr fun salt => avg_congr fun z => avg_congr fun c => avg_congr fun aux => ?_
    rw [avg_setLast]
    refine avg_congr fun v => ?_
    rw [← avg_pair _ (0, 0)]
    refine avg_congr fun s => ind_congr (and_congr (by rw [pub_setLast]) ?_)
    have h1 := hidden_simOut (psiFns P) pk (some (0, i)) i salt z c aux (setLast v s)
    have h2 : let a := (out salt z c aux (setLast v s)).2.1; a[0] = o ∧ a[2] = o := by
      have := two_le_tau (P := P)
      simp [out, simOut, ev_recompute, assemble, answer_of_lt _ (show P.tau - 2 < P.tau by omega),
        answer_of_lt _ (show P.tau - 1 < P.tau by omega), evalLines, repWith, i, α₀_zero, o]
    rw [getLast_setLast] at h1
    constructor
    · intro h; rw [← h1]; simp only [h]; rfl
    · rintro rfl
      ext k hk : 1
      match k, hk with
      | 0, _ => exact h2.1
      | 1, _ => exact congrArg Prod.fst h1
      | 2, _ => exact h2.2
      | 3, _ => exact congrArg Prod.snd h1
  rw [heq] at H
  exact absurd (Rat.mul_lt_mul_of_pos_right hp hpos) (Rat.not_lt.2 H)

end Selection.MqomOne
