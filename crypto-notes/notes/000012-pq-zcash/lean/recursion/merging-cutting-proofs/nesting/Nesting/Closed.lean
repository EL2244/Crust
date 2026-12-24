import Nesting.Honest
/-! The hypotheses hold together on fixed fields of 2^16, 2^64 and 2^128 elements, with links of 256 bits. -/
open Finset Classical Module
namespace TapeTheorems.Nesting.Closed
open NodeRounds CompiledLine CompiledLine.MainStatementsModel
abbrev B := GaloisField 2 16
abbrev K' := FiniteField.Extension B 2 4
instance : CharP K' 2 := charP_of_injective_algebraMap (algebraMap B K').injective 2
abbrev K := FiniteField.Extension K' 2 2
noncomputable instance : Algebra B K := ((algebraMap K' K).comp (algebraMap B K')).toAlgebra
instance : IsScalarTower B K' K := .of_algebraMap_eq fun _ => rfl
instance : IsScalarTower F2 B K := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
noncomputable instance : Fintype B := .ofFinite _
noncomputable instance : Fintype K' := .ofFinite _
noncomputable instance : Fintype K := .ofFinite _
abbrev Lk := Fin 256 → Bool
theorem cL : Fintype.card Lk = 2 ^ 256 := by simp
noncomputable def tow : Tow B K' K :=
  have r : finrank B K' = 4 := FiniteField.finrank_extension B 2 4
  ⟨finBasisOfFinrankEq F2 B (GaloisField.finrank 2 (by norm_num)), finBasisOfFinrankEq B K' r, finBasisOfFinrankEq B K (by
    rw [← finrank_mul_finrank B K' K, r, FiniteField.finrank_extension K' 2 2])⟩
noncomputable abbrev sys := tow.sys Lk (2 ^ 255) (2 ^ 248 / √2)

/-- The toy at |K| = 2^128, |Link| = 2^256 and W = 2^255: all hypotheses of main_theorem_form, with both maxima for time. An object
is shown with probability 1, on good runs its node and a fresh leaf are needed, and failure is at most 2^(-119). -/
theorem toy_closed (x : K) (l0 : Lk) (m : Option (K × K)) : let M := Toy.M (2 ^ 255) x l0 m
    (Toy.sys K Lk (2 ^ 255)).OK ∧ (Toy.sys K Lk (2 ^ 255)).Weights 0 ∧ Hyp M 5 5 0 5 ∧ M.Work (5 : ℕ) 5 ∧
      (Toy.sys K Lk (2 ^ 255)).Max (Toy.sys K Lk _).ΛN 18 ∧ (Toy.sys K Lk (2 ^ 255)).Max (Toy.sys K Lk _).ΛL 18 ∧
      M.law.P (fun H => M.tops H ≠ []) = 1 ∧
      (∀ H, M.tops H ≠ [] → M.Open H → ∀ id, (id = true → m = none) → ∃ a ∈ M.Need H, a.rc.id = id) ∧ M.fail ≤ 1 / 2 ^ 119 := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  obtain ⟨a, b, c, d, n, e⟩ := toy (K := K) (Lk := Lk) CharTwo.two_eq_zero (W := 2 ^ 255) (by positivity) x l0 m
  refine ⟨a, b, c, c.work, ⟨by norm_num, fun id hd _ i hi => ?_⟩, ⟨by norm_num, fun id hd _ i hi => ?_⟩, d,
    fun H t o => (n H t o).2, e.trans (by rw [tow.cK]; norm_num)⟩
  all_goals rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> cases id <;>
    norm_num [Sys.ΛN, Sys.ΛL, Sys.vs, RP.n, ind]
/-- Every event of probability at most δ meets the hypotheses of using_witnesses on it, for the work factor Ws and the maximum m,
and the joint bound is at most b. -/
def Uses {S : CompiledLine.Sys} (M : Main S) (Ψ : S.Ty → S.Hd → S.Sl → ℝ) (T : ℕ) (Ws m δ b : ℝ) : Prop :=
  S.Max (fun id hd c i => S.Λ T (1 + Ψ) (S.F + Ψ) id hd c i + T / Ws * (S.ΛN id hd c i + S.ΛL id hd c i)) m ∧
  ∀ Win, M.space.PP.real Win ≤ δ → (M.space.PP Win ≤ .ofReal (T / Ws) * M.space.MeanU fun ω tp =>
    2 + ∑ a ∈ M.Need ω.1, M.rc ω.1 a + ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ∧ M.space.PP.real ((Space.Ev M.Wins)ᶜ ∪ Win) ≤ b
theorem uses {S : CompiledLine.Sys} {M : Main S} {Ψ Q T κ N Ws m δ b} (ok : S.OK) (wt : S.Weights Ψ) (h : Hyp M Q T κ N) (W0 : 0 < Ws)
    (hm : S.Max (fun id hd c i => S.Λ T (1 + Ψ) (S.F + Ψ) id hd c i + T / Ws * (S.ΛN id hd c i + S.ΛL id hd c i)) m)
    (hδ : δ ≤ T / Ws * 2) (hb : κ + 1.5 * Q * T / Fintype.card S.Link + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) +
      2 * (T / Ws) + Q * m ≤ b) : Uses M Ψ T Ws m δ b := by
  refine ⟨hm, fun Win hW => (fun g => ⟨g, (using_witnesses M ok wt h Win W0 g hm).trans hb⟩ : _ → _) ?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (?_ : ENNReal.ofReal 2 ≤ _))
  · rw [← ENNReal.ofReal_mul (by positivity), ← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hW.trans hδ)
  · refine le_trans (by simp) (MeasureTheory.lintegral_mono (f := fun _ => ENNReal.ofReal 2) fun ω =>
      Filter.le_liminf_of_le (h := .of_forall fun _ => ENNReal.ofReal_le_ofReal ?_))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sum_nonneg fun _ _ => Main.rc_nonneg _ _))
      (sum_nonneg fun _ _ => Main.fillTime_nonneg _ _ _)
/-- The toy of toy_closed, with work factor 2^120 and events of probability at most 2^(-119). -/
theorem witness_hyps (x : K) (l0 : Lk) :
    Uses (Toy.M (2 ^ 255) x l0 none) 0 5 (2 ^ 120) (1 / 2 ^ 112) (1 / 2 ^ 119) (1 / 2 ^ 109) := by
  obtain ⟨a, b, c, -, n, l, -⟩ := toy_closed x l0 none
  refine uses a b c (by positivity) ⟨by positivity, fun id hd o i hi => ?_⟩ (by norm_num) (by rw [cL]; norm_num)
  have p := (Toy.max (K := K) (Lk := Lk) (2 ^ 255) (by positivity)).2 id hd o i hi
  have q := n.2 id hd o i hi
  have r := l.2 id hd o i hi
  rw [tow.cK] at p
  simp only [sum_singleton, pow_zero, one_mul] at p q r ⊢
  generalize CompiledLine.Sys.Λ _ _ _ _ id hd () i = u at p ⊢
  norm_num at p ⊢
  linarith

/-- The gates hold Keccak-p[1600, 12], and a slot of 1,525 calls fits the grid. -/
noncomputable def holds : Holds (tow.S tow.lo) tow.P.p (hw tow.κ Tow.two) (Fin 4) ((Fin 4 × Fin 4) ⊕ Fin 3 × (Fin 68 ⊕ Fin 4)) :=
  tow.holds tow.lo
noncomputable def fits (c : Fin 2) :
    Fits (tow.F tow.lo).Ca Unit (Fin 2) (tow.F tow.lo).Cn holds c (Fin 16 × Fin 8) (Fin 2) := tow.L tow.lo c
/-- The hypotheses of check_closure. -/
theorem closure_hyps (c : Fin 2) : (tow.S tow.lo).co c = (fits c).co ∧ (tow.S tow.lo).OK ∧
    (tow.S tow.lo).tr = Algebra.trace F2 B ∧ (tow.S tow.lo).U c = (fits c).U (tow.F tow.lo).sh :=
  ⟨tow.kit.co c, tow.kit.ok, tow.kit.tr, tow.kit.U c⟩

/-- The hypotheses of six_has_node, and of six_cov and six_has_leaf. -/
theorem six_node : Six.OK (S := sys) (tow.kit.six Lk false) false ∧
    Six.Node (S := sys) (tow.kit.six Lk false) false id fun _ _ w z => w z.1 z.2 :=
  ⟨tow.kit.six_ok _ false, tow.kit.six_node _⟩
theorem six_leaf : Six.OK (S := sys) (tow.kit.six Lk true) true ∧ ∃ wit, Six.Leaf (S := sys) (tow.kit.six Lk true) true wit :=
  ⟨tow.kit.six_ok _ true, _, tow.kit.six_leaf (tow.num_ok (by positivity) (by positivity))⟩

section
variable {S : CompiledLine.Sys}
open Car CompiledLine.Sys CompiledLine.Main
/-- A prover of one leaf that grinds. l lists the nonces and answers of the rounds passed, and q l k is the next query with nonce k. -/
structure Grinder (S : CompiledLine.Sys) where
  q : List (ℕ × S.Ans) → ℕ → S.Qry
  R : List (ℕ × S.Ans) → S.Rec
  b : List (ℕ × S.Ans) → S.Body
  c : S.Sl
  leaf : ∀ l, S.leaf (R l).id ∧ S.last (R l).id = 5 ∧ S.allowed (R l).id (R l).hd ∧ S.slots (R l).id = {c}
  tail : ∀ l i, 5 < i → (R l).st i = (R l).st 0
  ask : ∀ l x l', l ++ [x] <+: l' → l.length ≤ 5 →
    (R l').q l.length = q l x.1 ∧ (((R l').st l.length).lk, ((R l').st l.length).ρ) = x.2
  nonce : ∀ l, l.length ≤ 5 → Function.Injective (q l)
  step : ∀ l k, ∃ (r : S.Rec) (i : ℕ), q l k = r.q i
  early : ∀ l l', l <+: l' → (b l').τ l.length = (b l).τ l.length
  fixed : ∀ l l', (b l).col = (b l').col ∧ (b l).salt = (b l').salt ∧ (b l).path = (b l').path
  check : ∀ l, S.Check (R l) (b l)
namespace Grinder
variable (P : Grinder S)
/-- n queries and j rounds are left; the nonce is the number of queries left. -/
def tr : ℕ → ℕ → List (ℕ × S.Ans) → Tree S.Ask S.Ans
  | 0, _, _ => .leaf
  | _ + 1, 0, _ => .leaf
  | n + 1, j + 1, l => .sample (P.q l n, none) (tr n (j + 1) l) fun a => tr n j (l ++ [(n, a)])
def fin : ∀ n j l, (P.tr n j l).Run → List (ℕ × S.Ans)
  | 0, _, l, _ => l
  | _ + 1, 0, l, _ => l
  | n + 1, j + 1, l, .inl H => fin n (j + 1) l H
  | n + 1, j + 1, l, .inr ⟨a, H⟩ => fin n j (l ++ [(n, a)]) H
def st : ∀ n j l, (P.tr n j l).Fork → List (ℕ × S.Ans) × ℕ
  | 0, _, _, s => s.elim
  | _ + 1, 0, _, s => s.elim
  | n + 1, _ + 1, l, none => (l, n)
  | n + 1, j + 1, l, some (.inl s) => st n (j + 1) l s
  | n + 1, j + 1, l, some (.inr ⟨a, s⟩) => st n j (l ++ [(n, a)]) s
theorem forks (n) : ∀ j l s, (P.tr n j l).qry s = (P.q (P.st n j l s).1 (P.st n j l s).2, none) ∧ l <+: (P.st n j l s).1 ∧
    (P.st n j l s).1.length < l.length + j ∧ ∀ e ∈ (P.tr n j l).past s, (P.st n j l e.1).1 <+: (P.st n j l s).1 := by
  induction n with
  | zero => exact fun _ _ s => s.elim
  | succ n ih =>
    rintro (_ | j) l s
    · exact s.elim
    rcases s with _ | s | ⟨a, s⟩
    · exact ⟨rfl, List.prefix_rfl, Nat.lt_add_of_pos_right j.succ_pos, fun _ h => by cases h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) l s
      exact ⟨h1, h2, h3, List.forall_mem_map.mpr h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih j _ s
      have h5 := (List.prefix_append l [(n, a)]).trans h2
      exact ⟨h1, h5, h3.trans_eq (by simp; omega), List.forall_mem_cons.mpr ⟨h5, List.forall_mem_map.mpr h4⟩⟩
theorem runs (n) : ∀ j l H, (P.tr n j l).nq H ≤ n ∧ l <+: P.fin n j l H ∧
    (∀ e ∈ (P.tr n j l).log H, (P.st n j l e.1).1 ++ [((P.st n j l e.1).2, e.2)] <+: P.fin n j l H) ∧
    (∀ i, l.length ≤ i → i < (P.fin n j l H).length → ∃ e ∈ (P.tr n j l).log H, (P.st n j l e.1).1.length = i) ∧
    ((P.tr n j l).log H).Pairwise fun e e' => (P.st n j l e.1).1.length < (P.st n j l e'.1).1.length := by
  induction n with
  | zero => exact fun _ _ _ => ⟨le_rfl, List.prefix_rfl, fun _ h => (by cases h), fun _ a b => absurd a b.not_ge, .nil⟩
  | succ n ih =>
    rintro (_ | j) l H
    · exact ⟨Nat.zero_le _, List.prefix_rfl, fun _ h => (by cases h), fun _ a b => absurd a b.not_ge, .nil⟩
    rcases H with H | ⟨a, H⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih (j + 1) l H
      exact ⟨Nat.succ_le_succ h1, h2, List.forall_mem_map.mpr h3,
        fun i x y => (h4 i x y).elim fun e h => ⟨_, List.mem_map_of_mem h.1, h.2⟩, List.pairwise_map.mpr h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih j (l ++ [(n, a)]) H
      refine ⟨Nat.succ_le_succ h1, (List.prefix_append _ _).trans h2, List.forall_mem_cons.mpr ⟨h2, List.forall_mem_map.mpr h3⟩,
        fun i x y => x.eq_or_lt.elim (fun e => ⟨_, .head _, e⟩) fun x => (h4 i (by simpa using x) y).elim fun e h =>
          ⟨_, .tail _ (List.mem_map_of_mem h.1), h.2⟩,
        .cons (List.forall_mem_map.mpr fun e _ => ?_) (List.pairwise_map.mpr h5)⟩
      exact lt_of_lt_of_le (by simp [st]) (P.forks n j _ e.1).2.1.length_le
/-- If every query passes with probability at least 2x, the prover runs out of queries with probability at most 2^j (1 - x)^n. -/
theorem short {x : ℝ} (x1 : x ≤ 1) (hx : ∀ l k, 2 * x ≤ S.oracle.γ (P.q l k, none)) (n) : ∀ j l,
    ((P.tr n j l).law S.oracle).P (fun H => (P.fin n j l H).length ≠ l.length + j) ≤ 2 ^ j * (1 - x) ^ n := by
  have z : ∀ n l, ((P.tr n 0 l).law S.oracle).P (fun H => (P.fin n 0 l H).length ≠ l.length + 0) ≤ 2 ^ 0 * (1 - x) ^ n := fun n l =>
    (Law.P_mono _ fun _ h => h (by cases n <;> rfl)).trans ((Law.P_false _).trans_le (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)))
  induction n with
  | zero => exact fun j l => (Law.P_le_one _ _).trans (by simpa using one_le_pow₀ one_le_two)
  | succ n ih =>
    rintro (_ | j) l
    · exact z _ _
    have g := hx l n
    have g1 := S.oracle.γ1 (P.q l n, none)
    have u : 0 ≤ 2 ^ j * (1 - x) ^ n := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    refine (Tree.E_sample _ _).trans_le ((add_le_add (mul_le_mul_of_nonneg_left (ih (j + 1) l) (by linarith))
      (mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (ih j (l ++ [(n, a)])))
        (Law.nonneg _ _)).trans_eq (Law.E_const _ _)) (S.oracle.γ0 _))).trans ?_)
    · exact Law.E_congr _ fun _ => by simp [fin, add_assoc, add_comm, add_left_comm]
    · rw [pow_succ, pow_succ]; nlinarith [mul_le_mul_of_nonneg_left g u]
theorem qry {l : List (ℕ × S.Ans)} (h : l.length ≤ 5) (k) : ∃ l', l <+: l' ∧ P.q l k = (P.R l').q l.length :=
  ⟨_, List.prefix_append _ _, (P.ask l (k, Classical.arbitrary _, default) _ List.prefix_rfl h).1.symm⟩
theorem round {l : List (ℕ × S.Ans)} (h : l.length ≤ 5) (k) : (P.q l k).round = l.length := by
  obtain ⟨l', -, e⟩ := P.qry h k
  rw [e]; cases l.length <;> rfl
variable (n : ℕ)
theorem len (s) : (P.st n 6 [] s).1.length ≤ 5 := Nat.le_of_lt_succ (P.forks n 6 [] s).2.2.1
theorem rnd (s) : ((P.tr n 6 []).qry s).1.round = (P.st n 6 [] s).1.length := by
  rw [(P.forks n 6 [] s).1]; exact P.round (P.len n s) _
theorem none_below (c) (j : Fin ((if c = P.c then some 0 else none).getD 0)) : False := by split_ifs at j <;> exact j.elim0
noncomputable def occ (r : S.Rec) : S.Occ := .mk r (fun c => if c = P.c then some 0 else none) fun c j => (P.none_below c j).elim
/-- The leaf is shown once all six rounds have passed. -/
noncomputable def tops (H : (P.tr n 6 []).Run) : List (S.Occ × S.Body) :=
  if (P.fin n 6 [] H).length = 6 then [(P.occ (P.R (P.fin n 6 [] H)), P.b (P.fin n 6 [] H))] else []
theorem placed {H o p} (h : Placed (P.tops n H) o p) : o = P.occ (P.R (P.fin n 6 [] H)) ∧ p = .inl (P.b (P.fin n 6 [] H)) ∧
    ∀ i ≤ 5, let r := P.R (P.fin n 6 [] H); ((r.q i, none), (r.st i).lk, (r.st i).ρ) ∈ (P.tr n 6 []).qlog H := by
  induction h with
  | kid c j _ ih => cases ih.1; exact (P.none_below c j).elim
  | top m =>
    unfold tops at m
    split_ifs at m with e
    · obtain ⟨⟩ := List.mem_singleton.mp m
      refine ⟨rfl, rfl, fun i hi => ?_⟩
      obtain ⟨-, -, a, b, -⟩ := P.runs n 6 [] H
      obtain ⟨z, hz, rfl⟩ := b i (Nat.zero_le _) (by omega)
      obtain ⟨x, y⟩ := P.ask _ _ _ (a z hz) hi
      exact List.mem_map.mpr ⟨z, hz, Prod.ext ((P.forks n 6 [] z.1).1.trans (Prod.ext x.symm rfl)) y.symm⟩
    · cases m
noncomputable def flds (s : (P.tr n 6 []).Fork) : Finset S.Link := ((P.st n 6 [] s).1.map (·.2.1)).toFinset
def Needed (H : (P.tr n 6 []).Run) (a : S.Item) : Prop := (¬ Clash _ (P.flds n) H ∧ True) ∧ Placed (P.tops n H) a.o a.par ∧
  S.Fresh ((P.tr n 6 []).qlog H) a.rc ∧ a.o.content a.c ≠ none
theorem rule (H) : type_of% (need_exists _ H (P.Needed n H) fun _ h => h.2.2.1) := need_exists _ H _ fun _ h => h.2.2.1
noncomputable def M : Main S where
  t := P.tr n 6 []
  fresh H := by
    rw [Tree.qlog, List.map_map]
    exact List.pairwise_map.mpr ((P.runs n 6 [] H).2.2.2.2.imp fun h e =>
      h.ne ((P.rnd n _).symm.trans ((congrArg Qry.round e).trans (P.rnd n _))))
  prog H q ρ a h := by
    obtain ⟨z, -, e⟩ := List.mem_map.mp h
    cases (P.forks n 6 [] z.1).1.symm.trans (congrArg Prod.fst e)
  flds := P.flds n
  flds_own s k h := by
    have g := P.len n s
    obtain ⟨l', p, e⟩ := P.qry g (P.st n 6 [] s).2
    rw [(P.forks n 6 [] s).1, e] at h
    unfold flds
    generalize (P.st n 6 [] s).1 = l at *
    rcases l.eq_nil_or_concat' with rfl | ⟨l, x, rfl⟩
    · exact absurd (P.leaf _).1 h.1
    · rw [List.length_append] at h g
      have y : ((P.R l').st l.length).lk = k := h
      rw [← y, show ((P.R l').st l.length).lk = x.2.1 from congrArg Prod.fst (P.ask l x l' p (le_of_add_le_left g)).2]; simp
  flds_mono s e he _ hk := List.mem_toFinset.mpr (List.map_subset _ ((P.forks n 6 [] s).2.2.2 e he).subset (List.mem_toFinset.mp hk))
  tops := P.tops n
  sims _ := []
  Read _ := True
  accepted H o p h := by
    obtain ⟨rfl, -, ch⟩ := P.placed n h
    obtain ⟨a, e, b, d⟩ := P.leaf (P.fin n 6 [] H)
    refine ⟨⟨fun i hi => P.tail _ i (e ▸ hi), fun i hi => ⟨none, ch i (e ▸ hi)⟩⟩, b, fun _ c hc => ?_,
      fun c R hc => ⟨?_, fun n => absurd a n⟩⟩
    · obtain rfl := mem_singleton.mp (d ▸ hc); simp [occ, Occ.content]
    · show c ∈ S.slots (P.R _).id
      rw [d, mem_singleton]; by_contra n; simp [occ, Occ.content, n] at hc
  top_ok H _ z hz := by obtain ⟨a, b, -⟩ := P.placed n (.top (b := z.2) hz); cases z; cases a; cases b; exact P.check _
  sim_ok _ _ h := by cases h
  Need H := (P.rule n H).choose
  need_ok H := (P.rule n H).choose_spec.1
  need_one H := (P.rule n H).choose_spec.2.1
  need_all H nc _ o p c pl fr lv := (P.rule n H).choose_spec.2.2 ⟨o, c, p⟩ ⟨⟨nc, trivial⟩, pl, fr, lv⟩
theorem prf {x : (P.M n).Site} {ω a b} (h : (P.M n).prf x ω = some (a, b)) :
    ∃ l, b = P.b l ∧ b.τ ((P.M n).rnd x.1) = (P.b (P.st n 6 [] x.1).1).τ ((P.M n).rnd x.1) := by
  obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', h2, ⟨⟩⟩ := Option.map_eq_some_iff.mp h2
  simp only [Main.occ] at h1
  split_ifs at h1 with e
  obtain ⟨⟨z, on⟩, nd, -⟩ := Option.some.inj h1 ▸ e.choose_spec
  obtain ⟨-, p, -⟩ := P.placed n ((P.M n).need_ok _ _ nd).2.1
  rw [Main.opn, p] at h2
  cases h2
  exact ⟨_, rfl, by
    rw [show (P.M n).rnd x.1 = _ from P.rnd n x.1]
    exact P.early _ _ ((List.prefix_append _ _).trans ((P.runs n 6 [] _).2.2.1 _ on))⟩
/-- The finders never win: reruns from one fork point show one transcript, one tree and one port. -/
theorem work {T N : ℝ} (TW : 0 ≤ T / S.W') : (P.M n).Work T N := by
  have v : ∀ x ω u, (P.M n).val x ω = some u → u = (P.b (P.st n 6 [] x.1).1).τ ((P.M n).rnd x.1) := fun x ω u h => by
    obtain ⟨⟨a, b⟩, g, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (P.prf n g).choose_spec.2
  have n1 : ∀ ω tp a, ¬ (P.M n).DevWin ω tp a := fun ω tp a ⟨x, _, u, U, h1, h2, u', m, _, c⟩ => by
    obtain ⟨ω', -, h⟩ := (fail_spec _ _ _ _ _ h2).2 u' m
    exact c.1 ((v _ _ _ h1).trans (v _ _ _ h).symm)
  have n2 : ∀ ω tp a, ¬ (P.M n).ColWin ω tp a := fun ω tp a ⟨x, _, _, b, b', p, h1, _, _, h2, c⟩ => by
    obtain ⟨_, _, h3, -⟩ := table_src _ h2
    obtain ⟨l, rfl, -⟩ := P.prf n h1
    obtain ⟨l', rfl, -⟩ := P.prf n h3
    obtain ⟨e1, e2, e3⟩ := P.fixed l' l
    rw [e1, e2, e3] at c
    generalize (P.b l).path p = y at c
    cases y <;> simp [clash, Coll] at c
  have hb : ∀ ω r b, (P.M n).Held ω r b → b.τ 0 = (P.b []).τ 0 := by
    rintro ω r b (⟨o, m, -⟩ | m | ⟨a, nd, j, e, -⟩)
    · obtain ⟨-, ⟨⟩, -⟩ := P.placed n (.top m); exact P.early [] _ List.nil_prefix
    · cases m
    · obtain ⟨o, -⟩ := P.placed n ((P.M n).need_ok _ _ nd).2.1
      by_cases c : a.c = P.c <;> simp [Item.R, o, occ, Occ.content, c] at e
  exact ⟨by simp only [ind_neg (n1 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    by simp only [ind_neg (n2 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    (Law.P_mono _ fun _ ⟨_, _, _, _, h, h', c⟩ => c.1 ((hb _ _ _ h).trans (hb _ _ _ h').symm)).trans ((Law.P_false _).trans_le
      (mul_nonneg TW (add_nonneg zero_le_one (Law.E_nonneg _ fun _ => sum_nonneg fun _ _ => rc_nonneg _ _))))⟩
theorem hyp {cb T : ℕ} (hc : ∀ id, #(S.slots id) ≤ cb) (h5 : 5 ≤ T) (hn : n ≤ T) (Z : 0 < (cb * n : ℝ) * S.wb) (W : 0 < S.W') :
    Hyp (P.M n) n T 0 (cb * n) :=
  have q := fun H => (P.runs n 6 [] H).1
  ⟨q, hn, fun s => (List.toFinset_card_le _).trans ((List.length_map _).trans_le ((P.len n s).trans h5)),
    (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le, fun H => by exact_mod_cast need_card (P.M n) q hc H, Z,
    P.work n (by positivity)⟩
/-- On a good run that shows the leaf, the leaf is needed. -/
theorem needed (H) (h : (P.M n).tops H ≠ []) (op : (P.M n).Open H) : ∃ a ∈ (P.M n).Need H, S.leaf a.rc.id := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨e, -, ch⟩ := P.placed n (.top (b := z.2) hz)
  obtain ⟨a, ha, q, -⟩ := (P.M n).need_all _ op.1 trivial _ _ P.c (.top (b := z.2) hz) (e ▸ ⟨_, ch 0 (by omega)⟩)
    (by simp [e, occ, Occ.content])
  exact ⟨a, ha, (Rec.of_q q).1 ▸ e ▸ (P.leaf _).1⟩
/-- With 2^40 queries and at most 18 bits of grinding, the leaf is shown except with probability 2^(-15). -/
theorem shown (hb : ∀ id i, S.b id i ≤ 18) :
    (P.M (2 ^ 40)).law.P (fun H => (P.M (2 ^ 40)).tops H = []) ≤ 1 / 2 ^ 15 := by
  generalize e : 2 ^ 40 = n
  refine (Law.P_mono _ fun H h g => ?_).trans ((P.short (x := 1 / 2 ^ 19) (by norm_num) (fun l k => ?_) n 6 []).trans ?_)
  · exact List.cons_ne_nil _ _ ((if_pos g).symm.trans h)
  · obtain ⟨r, i, e⟩ := P.step l k
    rw [e]; cases i <;> exact le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb _ _))
  · have a := one_add_mul_le_pow (a := (1 / 2 ^ 19 : ℝ)) (by norm_num) n
    have b : (1 - 1 / 2 ^ 19 : ℝ) ^ n * (1 + 1 / 2 ^ 19) ^ n ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have c : 0 ≤ (1 - 1 / 2 ^ 19 : ℝ) ^ n := by positivity
    rw [show (n : ℝ) = 2 ^ 40 by rw [← e]; norm_num] at a
    nlinarith [mul_le_mul_of_nonneg_left a c]
end Grinder
end
/-- On Keccak such a prover exists. -/
theorem grinder (W W' : ℝ) : Nonempty (Grinder (tow.sys Lk W W')) := by
  obtain ⟨x, y, w, h, -⟩ := (tow.F tow.lo).spend_exists
  obtain ⟨V, eq⟩ := tow.kit.joint (tow.kit.leaf_solv h)
  obtain ⟨b0, m, ω, -, ck⟩ := tow.kit.plan (Lk := Lk) (tow.num W W') true y eq
  let a : List (ℕ × (tow.sys Lk W W').Ans) → ℕ → ℕ × (tow.sys Lk W W').Ans := fun l i => l.getD i (0, default, default)
  let b := fun l => { b0 with m := fun i => m i ((List.range i).map fun j => (a l j).2.2) }
  let s := fun l i => (⟨(tow.F tow.lo).cut ((tow.F tow.lo).h ((tow.F tow.lo).enc ((b l).τ i))),
    (if i = 2 then ω [(a l 0).2.2, (a l 1).2.2] else 0, (a l i).1), (a l i).2.1, (a l i).2.2⟩ : ((tow.F tow.lo).car Lk).Step)
  let R := fun l => (⟨true, ⟨x, default, default, 0, 0⟩, fun i => s l (if i ≤ 5 then i else 0), 0⟩ : ((tow.F tow.lo).car Lk).Rec)
  have e : ∀ {l l'}, l <+: l' → ∀ j < l.length, a l' j = a l j := by
    rintro l _ ⟨t, rfl⟩ j h; simp [a, List.getD, List.getElem?_append_left h]
  have el : ∀ l z, a (l ++ [z]) l.length = z := fun l z => by simp [a]
  have eb : ∀ l l' i, (∀ j < i, a l' j = a l j) → (b l').τ i = (b l).τ i := fun l l' i h => by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg₂ Tau.next (ih fun j hj => h j (by omega)) (congrArg (m _) (List.map_congr_left fun k hk =>
        congrArg (·.2.2) (h k (List.mem_range.mp hk))))
  have eq' : ∀ l l', ∀ i ≤ 5, (∀ j < i, a l' j = a l j) → (a l' i).1 = (a l i).1 → (R l').q i = (R l).q i := fun l l' i hi h g => by
    have := eb l l' i h
    interval_cases i <;> simp [R, Car.Rec.q, s, this, g, h]
  refine ⟨⟨fun l k => (R (l ++ [(k, default, default)])).q l.length, R, b, (0 : Fin 2),
    fun _ => ⟨rfl, rfl, fun h => (by cases h), rfl⟩, fun l i h => by simp [R, h.not_ge], fun l z l' p h => ?_,
    fun l h k k' g => ?_, fun _ _ => ⟨_, _, rfl⟩, fun l l' p => eb _ _ _ (e p), fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun l => ck (fun j => (a l j).2.2) _ rfl (fun i h => by simp only [R, s, h, if_true]) rfl (fun _ => rfl)
      fun i h => by simp only [R, s, h, if_true, b]⟩⟩
  · have g : a l' l.length = z := (e p _ (by simp)).trans (el l z)
    exact ⟨eq' _ _ _ h (fun j hj => (e ((List.prefix_append _ _).trans p) j hj).trans (e (List.prefix_append _ _) j hj).symm)
      (by rw [g, el]), by simp only [R, s, h, if_true, g]⟩
  · have c : ∀ (r r' : ((tow.F tow.lo).car Lk).Rec) i, r.q i = r'.q i → (r.st i).cl = (r'.st i).cl := fun r r' i g => by
      cases i <;> exact (Car.Qry.step.inj g).2.2.2.2
    simpa only [R, s, h, if_true, el] using congrArg Prod.snd (c _ _ _ g)
theorem grinding (W W' : ℝ) (i : ℕ) : (tow.num W W').b i ≤ 18 := by simp only [Tow.num]; split <;> norm_num

/-- All hypotheses of setting_one and of main_theorem_form hold on Keccak at t = 2^116, for an honest prover of one leaf
with 2^40 queries, and also with Q = N = t for every t ≥ 2^41. The leaf is shown except with probability 2^(-15), on good runs
it is needed, and the bound applies. -/
theorem setting_one_hyps : ∃ M : Main sys, Fintype.card Lk = 2 ^ 256 ∧ sys.OK ∧
    sys.Weights (fun _ => Kit.Ψ (tow.num (2 ^ 255) (2 ^ 248 / √2))) ∧ Hyp M (2 ^ 40) (2 ^ 116) 0 (2 ^ 41) ∧
    (2 ^ 41 : ℝ) ≤ (2 ^ 116 : ℕ) ∧ ((2 ^ 116 : ℕ) : ℝ) ≤ 1.15 * 2 ^ 116 ∧ (∀ t : ℕ, 2 ^ 41 ≤ t → Hyp M t t 0 t) ∧
    M.law.P (fun H => M.tops H = []) ≤ 1 / 2 ^ 15 ∧ (∀ H, M.tops H ≠ [] → M.Open H → ∃ a ∈ M.Need H, a.rc.id = true) ∧
    M.fail ≤ 0 + 0.44 := by
  obtain ⟨P⟩ := grinder (2 ^ 255) (2 ^ 248 / √2)
  obtain ⟨a, b⟩ := tow.types_meet (Lk := Lk) (W := 2 ^ 255) (W' := 2 ^ 248 / √2) (by positivity) (by positivity)
  have h : Hyp (P.M (2 ^ 40)) (2 ^ 40) (2 ^ 116) 0 (2 ^ 41) := by
    rw [show (2 ^ 41 : ℝ) = (2 : ℕ) * (2 ^ 40 : ℕ) by norm_num]
    exact P.hyp _ (fun id => by cases id <;> simp) (by norm_num) (by norm_num) (by norm_num [Tow.num]) a.W0'
  exact ⟨P.M _, cL, a, b, h, by norm_num, by norm_num, fun t ht =>
    have g := P.hyp (2 ^ 40) (cb := 2) (T := t) (fun id => by cases id <;> simp) (by omega) (by omega) (by norm_num [Tow.num]) a.W0'
    have u : (2 ^ 41 : ℝ) ≤ t := by exact_mod_cast ht
    ⟨fun H => (g.hQ H).trans g.QT, le_rfl, g.hT, g.hκ, fun H => (h.hN H).trans u,
      mul_pos (lt_of_lt_of_le (by positivity) u) (by norm_num [Tow.num]), P.work _ (div_nonneg t.cast_nonneg a.W0'.le)⟩,
    P.shown fun _ => grinding 0 0, P.needed _,
    tow.setting_one cL le_rfl le_rfl _ h (by norm_num) (by norm_num)⟩

/-- All hypotheses of simplest and simplest_time_closed, for the same prover, and the bound they give. -/
theorem simplest_hyps : let S := tow.simple Lk (2 ^ 255); ∃ M : Main S, S.OK ∧
    Simplest S (fun id hd c => cond id 0 (hd.sz c)) 8190 2 20480 64 312 6 32 2 (1 / 2 ^ 106) ∧
    Hyp M (2 ^ 40) (2 ^ 100) 0 ((2 : ℕ) * (2 ^ 40 : ℕ)) ∧ (∀ id, S.leaf id → S.v id ≤ 20480) ∧
    M.law.P (fun H => M.tops H = []) ≤ 1 / 2 ^ 15 ∧ (∀ H, M.tops H ≠ [] → M.Open H → ∃ a ∈ M.Need H, a.rc.id = true) ∧
    M.fail ≤ 1 / 2 ^ 52 := by
  obtain ⟨P⟩ := grinder (2 ^ 255) (2 ^ 255)
  obtain ⟨a, b⟩ := tow.simple_ok (Lk := Lk) (W := 2 ^ 255) (by positivity)
  let P' : Grinder (tow.simple Lk (2 ^ 255)) :=
    ⟨P.q, P.R, P.b, P.c, P.leaf, P.tail, P.ask, P.nonce, P.step, P.early, P.fixed, P.check⟩
  have h := P'.hyp (2 ^ 40) (T := 2 ^ 100) (fun id => (b.types id).1) (by norm_num) (by norm_num) (by norm_num [Tow.num]) a.W0'
  exact ⟨P'.M _, a, b, h, fun _ _ => show 2025 + 1 ≤ _ by norm_num, P'.shown fun _ => grinding 0 0, P'.needed _,
    (simplest _ a b h).trans (by
      rw [show Fintype.card (tow.simple Lk (2 ^ 255)).Link = _ from cL, show Fintype.card (tow.simple Lk (2 ^ 255)).K = _ from tow.cK]
      simp only [Tow.num]; norm_num)⟩

/-- An experiment stays one when only lines and weights change. -/
theorem reweigh_main {S : CompiledLine.Sys} (M : Main S) {l1 l2 l3 : ℕ} (ν) (z1 : Fin l1 → S.K) (z2 : Fin l2 → S.K) (z3 : Fin l3 → S.K)
    (α wn) : ∃ M' : Main (reweigh S ν z1 z2 z3 S.rule α wn), ∃ e : M'.t = M.t, (∀ s, M'.flds s = M.flds (e ▸ s)) ∧
      (∀ H, #(M'.Need H) = #(M.Need (e ▸ H)) ∧ (M'.Read H ↔ M.Read (e ▸ H))) ∧
      (M'.law.P (fun H => M'.tops H ≠ []) = M.law.P fun H => M.tops H ≠ []) ∧
      ∀ id, (∀ H, M.tops H ≠ [] → M.Open H → ∃ a ∈ M.Need H, a.rc.id = id) →
        ∀ H, M'.tops H ≠ [] → M'.Open H → ∃ a ∈ M'.Need H, a.rc.id = id := by
  let f : S.Item ↪ (reweigh S ν z1 z2 z3 S.rule α wn).Item :=
    ⟨fun a => ⟨a.o, a.c, a.par⟩, fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl⟩
  have o : (reweigh S ν z1 z2 z3 S.rule α wn).oracle = S.oracle := by
    unfold Sys.oracle; congr 1 <;> funext ⟨q, m⟩ <;> cases q <;> cases m <;> rfl
  exact ⟨⟨M.t, M.fresh, M.prog, M.flds, fun s k h => M.flds_own s k (by
      revert h; rcases (M.t.qry s).1 with ⟨_, _, _ | _, _, _⟩ | _ <;> exact id), M.flds_mono, M.tops, M.sims, M.Read, M.accepted,
    M.top_ok, M.sim_ok, fun H => (M.Need H).map f, fun H => forall_mem_map.mpr (M.need_ok H),
    fun H => forall_mem_map.mpr fun a h => forall_mem_map.mpr fun a' h' e e' => congrArg f (M.need_one H a h a' h' e e'),
    fun H n r o p c u v w => (M.need_all H n r o p c u v w).elim fun _ h => ⟨_, mem_map_of_mem f h.1, h.2⟩⟩,
    rfl, fun _ => rfl, fun _ => ⟨card_map f, .rfl⟩, congrArg (fun O => (M.t.law O).P fun H => M.tops H ≠ []) o,
    fun _ h H t p => (h H t p).elim fun _ g => ⟨_, mem_map_of_mem f g.1, g.2⟩⟩
/-- All hypotheses of no_integers for the toy with longer reads, α = 1/10 and Δ = 5, at the same sizes, and the bound they give.
On good runs the node and the leaf are needed. -/
theorem no_integers_hyps (x : K) (l0 : Lk) :
    let S := reweigh (Toy.sys K Lk (2 ^ 255)) (l1 := 1) (l2 := 1) (l3 := 1)
      29 0 0 0 (Toy.sys K Lk (2 ^ 255)).rule (fun _ _ _ => 1 / 10) fun _ _ _ => 1 / (1 - 1 / 10 * 5)
    ∃ M : Main S, S.OK ∧ Hyp M 5 5 0 5 ∧ (∀ H, ∀ a' ∈ M.Need H, ∑ a ∈ M.Need H, ind (¬ S.leaf a.rc.id ∧ M.Below H a a') ≤ 5) ∧
      S.Max (S.Λ (5 : ℕ) S.wn (S.F * S.wn)) (1 / 2 ^ 116) ∧ M.law.P (fun H => M.tops H ≠ []) = 1 ∧
      (∀ id H, M.tops H ≠ [] → M.Open H → ∃ a ∈ M.Need H, a.rc.id = id) ∧ M.fail ≤ 1 / 2 ^ 113 := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  obtain ⟨a, -, c, d, g, -⟩ := toy (K := K) (Lk := Lk) CharTwo.two_eq_zero (W := 2 ^ 255) (by positivity) x l0 none
  intro S
  obtain ⟨M, t, h1, h2, h3, h4⟩ := reweigh_main (Toy.M (2 ^ 255) x l0 none) (l1 := 1) (l2 := 1) (l3 := 1) 29 0 0 0
    (fun _ _ _ => 1 / 10) fun _ _ _ => 1 / (1 - 1 / 10 * 5)
  have n : ∀ H, (#(M.Need H) : ℝ) ≤ 5 := fun H => (h2 H).1 ▸ c.hN _
  refine ⟨M, (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h3.trans d, fun id => h4 id fun H u v => (g H u v).2 id fun _ => rfl,
    (no_integers M h.1 h.2.1 (α := 1 / 10) (fun _ _ _ => le_rfl)
    (by norm_num) (by norm_num) (fun _ _ _ => rfl) h.2.2.1 h.2.2.2).trans (by rw [show Fintype.card S.Link = _ from cL]; simp only [S]; norm_num)⟩ : _ ∧ _ ∧ _ ∧ _ → _) ⟨reweigh_ok a (fun id hd c => ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, le_rfl, le_rfl, le_rfl, show 6 ≤ 29 by omega, show 6 ≤ 29 by omega, show 6 ≤ 29 by omega,
      .inr ⟨CharTwo.two_eq_zero, le_rfl⟩⟩, by norm_num [RP.α, RP.β]⟩) (fun _ _ _ => by norm_num)
      fun _ _ _ _ => by simp only [Sys.wh, CompiledLine.Sys.w]; split_ifs <;> norm_num,
    ⟨t ▸ c.hQ, le_rfl, fun s => h1 s ▸ c.hT _, (Law.P_mono _ fun H h => h.2 ((h2 H).2.mpr trivial)).trans (Law.P_false _).le, n,
      by norm_num, Main.work_of_inj _ (fun _ _ _ _ h => h) (fun _ _ h => h) (by positivity)⟩,
    fun H _ _ => ((sum_le_card_nsmul _ _ 1 fun _ _ => ind_le_one _).trans_eq (by simp)).trans (n H),
    ⟨by positivity, fun id hd _ i hi => ?_⟩⟩⟩
  have e : S.Ξ id hd () = 9 / 2 ^ 255 := by simp only [Sys.Ξ, S, List.map, List.foldr]; norm_num
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> cases id <;>
    simp only [Sys.Λ, e, sum_singleton, S] <;> norm_num [CompiledLine.Sys.w, Sys.wh, Sys.F, RP.ζ, RP.n, RP.β, ind, tow.cK]
#print axioms toy_closed
#print axioms witness_hyps
#print axioms closure_hyps
#print axioms six_node
#print axioms six_leaf
#print axioms setting_one_hyps
#print axioms simplest_hyps
#print axioms no_integers_hyps
end TapeTheorems.Nesting.Closed
