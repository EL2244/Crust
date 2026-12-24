import Faest.Proof.AvgReg
import Selection.Proof.Mqom.Rec
/-! The law of the simulator's output. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {S : Sig} {α β : Type} {P : Params}

variable {F : (q : S.Q) → S.R q}

theorem ex_block (g) : ex F block g = avg g := by
  rw [block, ex_bind, ex_bits]; exact Reg.gf_mk g

variable (f : Fns P)

theorem ex_blockPair (f : (q : S.Q) → S.R q) (g) : ex f blockPair g = avg g := by
  simp only [blockPair, ex_bind, ex_block, ex_pure, avg_prod g]

/-- The simulator's output for given coins. -/
def simOut (pk : PK P) (ch : Option (scheme P).Ch) (i : Indices P) (salt : K) (z : Paths P)
    (c : Vector (K × K) P.tau) (aux α₁ : Vector K P.tau) : (scheme P).Triple :=
  ((ev f (recompute pk salt i z c (aux.map (cut P)) α₁)).1, (ev f (recompute pk salt i z c (aux.map (cut P)) α₁)).2,
    if ch.isSome then ev f (released salt i z) else [])

theorem ex_sim (pk ch g) : ex f (sim pk ch) g = ex f (indices ch) fun i => avg fun salt => avg fun z => avg fun c =>
    avg fun aux => avg fun α₁ => g (simOut f pk ch i salt z c aux α₁) := by
  simp only [sim, ex_bind, ex_block, ex_vec (ex_vec ex_block _), ex_vec (ex_blockPair f), ex_vec ex_block,
    ex_det (det_recompute ..), simOut]
  cases ch <;> simp only [Option.isSome, Bool.false_eq_true, ite_true, ite_false, ex_bind, ex_pure,
    ex_det (det_released ..)]

theorem ex_indices_congr (ch : Option (scheme P).Ch) {g g'} (h : ∀ i, (∀ c, ch = some c → c.2 = i) → g i = g' i) :
    ex f (indices ch) g = ex f (indices ch) g' := by
  cases ch with
  | none => rw [funext fun i => h i nofun]
  | some c => exact h _ fun _ e => by cases e; rfl

theorem uniformIsSimulated : UniformIsSimulated := by
  intro P (f : Fns P) pk w ch hk g
  show ex f _ g = ex f _ g
  rw [ex_sim]
  simp only [uniformTriple, ex_bind, ex_block, ex_vec (ex_vec ex_block _), ex_vec (ex_blockPair f), ex_vec ex_block,
    ex_det (det_preWith ..), ex_pure]
  refine ex_indices_congr f ch fun i hi => avg_congr fun salt => avg_congr fun z => avg_congr fun c => ?_
  rw [← avg_prod fun y : Vector K P.tau × Vector K P.tau => g (simOut f pk ch i salt z c y.1 y.2),
    ← avg_inj _ (answers_inj f pk w salt i z c), avg_prod]
  refine avg_congr fun θw => avg_congr fun θv => congrArg g ?_
  simp only [simOut, cut_answers, snd_answers, ev_recompute, evalLines_linesWith salt i z c hk, ev_preWith]
  congr 2
  cases ch with
  | none => rfl
  | some ch => obtain ⟨n, j⟩ := ch; cases hi _ rfl; exact release_forestWith ..

theorem ex_gen (g) : ex f gen g = avg fun w => avg fun seed => g (ev f (publicKey w seed), w) := by
  simp only [gen, ex_bind, ex_vec ex_block, ex_bits, ex_det (det_publicKey ..), ex_pure]

theorem keyPair_gen (w seed) : KeyPair f (ev f (publicKey w seed)) w :=
  (yields_iff (det_publicKey ..)).2 (by simp [publicKey])

/-! Min-entropy -/

def setLast (v : Vector K P.tau) (s : K × K) : Vector K P.tau := .ofFn fun e =>
  if e + 2 < P.tau then v[e] else if e + 2 = P.tau then s.1 else s.2

def getLast (v : Vector K P.tau) : K × K := have := two_le_tau (P := P); (v[P.tau - 2], v[P.tau - 1])

theorem getLast_setLast (v : Vector K P.tau) (s) : getLast (setLast v s) = s := by
  have := two_le_tau (P := P)
  simp only [getLast, setLast, Vector.getElem_ofFn]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem setLast_setLast (v : Vector K P.tau) (s) : setLast (setLast v s) (getLast v) = v := by
  ext e he : 1
  simp only [getLast, setLast, Vector.getElem_ofFn, Fin.getElem_fin]
  split
  · rfl
  · split <;> congr 1 <;> omega

theorem avg_setLast (g : Vector K P.tau → Rat) : avg g = avg fun v => avg fun s => g (setLast v s) := by
  rw [← avg_prod fun p : Vector K P.tau × (K × K) => g (setLast p.1 p.2), ← Reg.fst (β := K × K) g]
  refine (avg_inj (fun p : Vector K P.tau × (K × K) => (setLast p.1 p.2, getLast p.1)) (fun p q h => ?_) _).symm
  have := congrArg (fun p : Vector K P.tau × (K × K) => (setLast p.1 p.2, getLast p.1)) h
  simpa only [setLast_setLast, getLast_setLast] using this

variable (pk : PK P) (ch i salt z c aux)

theorem pub_setLast (v s) : (simOut f pk ch i salt z c aux (setLast v s)).1 = (simOut f pk ch i salt z c aux v).1 :=
  pub_recompute f pk salt i z c fun e he => by simp [setLast, he]

theorem getLast_slopes (pub : Pub P) (a) : getLast (slopes pub a) = (a[1], a[3]) := getLast_setLast (P := P)
  (.ofFn fun e => (pub.alphas.getD e (0, 0)).2) (a[1], a[3]) ▸ congrArg getLast (by
    ext e he : 1; simp only [slopes, setLast, Vector.getElem_ofFn, Fin.getElem_fin])

theorem hidden_simOut (v) : let a := (simOut f pk ch i salt z c aux v).2.1; (a[1], a[3]) = getLast v := by
  intro a; rw [← (copies_recompute f pk salt i z c (aux.map (cut P)) v).2.2.2.1, getLast_slopes]; rfl

theorem avg_pair (p : Prop) (s₀ : K × K) : avg (fun s => ind (p ∧ s = s₀)) = 1 / 2 ^ 256 * ind p := by
  simp only [ind_and, avg_mul_left, avg_ind_eq, card_prod, card_gf]
  rw [Rat.mul_comm]; congr 2

theorem prob_sim (E : (scheme P).Triple → Prop) {_ : ∀ t, Decidable (E t)} :
    (scheme P).probOthers f (do let t ← sim pk ch; pure (decide (E t))) = ex f (sim pk ch) fun t => ind (E t) := by
  show ex f _ _ = _
  simp only [ex_bind, ex_pure, decide_eq_true_eq, ind_ite]

theorem ex_mul_left (p : Prog S α) (r : Rat) (g) : r * ex F p g = ex F p fun a => r * g a := (expect_mul_left ..).symm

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

/-! The bound is met when all functions are 0. -/

def zeroFns (P : Params) : Fns P
  | .enc .. => (0 : K)
  | .dec .. => (0 : K)
  | .hash .. => (0 : BitVec _)

theorem dot_zero {n : Nat} (v : Vector (L P) n) : dot (.ofFn fun _ => 0) v = 0 := by
  have := scale_dot 0 v v
  rw [L.zero_mul] at this; refine Eq.trans ?_ this; congr 1; ext k hk : 1; simp [scale, L.zero_mul]

theorem total_zero {d : Nat} (t : Tree α d) : (t.total fun _ _ => (0 : L P)) = 0 := by
  simpa only [L.zero_mul] using t.total_mul 0 fun _ _ => (0 : L P)

theorem α₀_zero (eqs y e z c aux a) : (ev (zeroFns P) (evalLine eqs y salt e 0
    (ev (zeroFns P) (leavesWith salt e 0 z ⟨0, c, 0, 0⟩)) aux a)).α₀ = ⟨pack (P := P) (.ofFn fun _ : Fin P.eta => 0) 128⟩ := by
  have he {n} (t) : (elem (0 : BitVec n) t : L P) = 0 := L.ext (by simp [elem])
  have ho : (omega 0 : L P) = 0 := L.ext (by simp [omega])
  simp only [evalLine, ev_bind, ev_pure, gamma]
  congr 2
  ext k hk : 1
  have hv (u : Option K) : maskShare P (u.elim ⟨0, c, 0, 0⟩ fun u => ev (zeroFns P) (leaf salt e u)).w
      (u.elim ⟨0, c, 0, 0⟩ fun u => ev (zeroFns P) (leaf salt e u)).v = 0 := by
    cases u
    · exact maskShare_zero
    · simp only [leaf, ev_bind, ev_pure, Option.elim_some]
      exact (maskShare_add 0 0 0 0).trans (GF.add_self _)
  have hh (t x) : ev (zeroFns P) (hash t x) = 0 := rfl
  simp only [hh, he, ho, ev_leavesWith, Tree.total_map, hv, GF.val_zero, L.mul_zero, total_zero,
    Vector.getElem_add, Vector.getElem_ofFn, mulVec, Vector.getElem_map, dot_zero, scale, L.zero_mul, L.add_zero]

theorem minEntropyTight : MinEntropyTight := by
  intro P
  refine ⟨zeroFns P, fun p hp H => ?_⟩
  let o : K := ⟨pack (P := P) (.ofFn fun _ : Fin P.eta => 0) 128⟩
  let pk : PK P := ⟨0, .replicate _ 0⟩
  let i : Indices P := .replicate _ 0
  let out := simOut (zeroFns P) pk (some (0, i)) i
  let pub := (out 0 (.replicate _ (.replicate _ 0)) (.replicate _ (0, 0)) (.replicate _ 0) (.replicate _ 0)).1
  have H := H pk (some (0, i)) pub #v[o, 0, o, 0]
  rw [prob_sim, prob_sim] at H
  have hpos : 0 < ex (zeroFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub) := by
    rw [ex_sim]
    refine avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ =>
      ind_nonneg _) 0 ?_
    refine avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _)
      (.replicate _ (.replicate _ 0)) <|
      avg_pos (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ (0, 0)) <|
      avg_pos (fun _ => avg_nonneg fun _ => ind_nonneg _) (.replicate _ 0) <|
      avg_pos (fun _ => ind_nonneg _) (.replicate _ 0) ?_
    rw [ind_true rfl]; decide
  have heq : (ex (zeroFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub ∧ t.2.1 = #v[o, 0, o, 0])) =
      1 / 2 ^ 256 * ex (zeroFns P) (sim pk (some (0, i))) fun t => ind (t.1 = pub) := by
    rw [ex_sim, ex_sim]
    simp only [indices, ex_pure, ← avg_mul_left]
    refine avg_congr fun salt => avg_congr fun z => avg_congr fun c => avg_congr fun aux => ?_
    rw [avg_setLast]
    refine avg_congr fun v => ?_
    rw [← avg_pair _ (0, 0)]
    refine avg_congr fun s => ind_congr (and_congr (by rw [pub_setLast]) ?_)
    have h1 := hidden_simOut (zeroFns P) pk (some (0, i)) i salt z c aux (setLast v s)
    have h2 : let a := (out salt z c aux (setLast v s)).2.1; a[0] = o ∧ a[2] = o := by
      have := two_le_tau (P := P)
      simp [out, simOut, ev_recompute, assemble, answer_of_lt _ (show P.tau - 2 < P.tau by omega),
        answer_of_lt _ (show P.tau - 1 < P.tau by omega), evalLines, i, α₀_zero, o]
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

end Selection.Mqom
