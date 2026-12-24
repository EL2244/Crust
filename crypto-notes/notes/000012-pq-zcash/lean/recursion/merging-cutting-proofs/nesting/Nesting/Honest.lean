import Nesting.Bound
/-! An experiment that meets the hypotheses of Theorem 1 on the real hash: an honest prover shows one leaf. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open CompiledLine CompiledLine.Car CompiledLine.Sys CompiledLine.Main CompiledLine.MainStatementsModel
/-- A prover of six rounds for one leaf, as functions of the answers so far. -/
structure Prover (S : CompiledLine.Sys) where
  R : List S.Ans → S.Rec
  b : List S.Ans → S.Body
  c : S.Sl
  leaf : ∀ l, S.leaf (R l).id ∧ S.last (R l).id = 5 ∧ S.allowed (R l).id (R l).hd ∧ S.slots (R l).id = {c}
  ans : ∀ l : List S.Ans, ∀ i (h : i < l.length), i ≤ 5 → (((R l).st i).lk, ((R l).st i).ρ) = l[i]
  tail : ∀ l i, 5 < i → (R l).st i = (R l).st 0
  early : ∀ l, ∀ i ≤ 5, (R (l.take i)).q i = (R l).q i ∧ (b (l.take i)).τ i = (b l).τ i
  fixed : ∀ l l', (b l).col = (b l').col ∧ (b l).salt = (b l').salt ∧ (b l).path = (b l').path
  check : ∀ l, S.Check (R l) (b l)
namespace Prover
variable {S : CompiledLine.Sys} (P : Prover S)
def tree : Tree S.Ask S.Ans :=
  .sample ((P.R []).q 0, none) .leaf fun a0 => .sample ((P.R [a0]).q 1, none) .leaf fun a1 =>
  .sample ((P.R [a0, a1]).q 2, none) .leaf fun a2 => .sample ((P.R [a0, a1, a2]).q 3, none) .leaf fun a3 =>
  .sample ((P.R [a0, a1, a2, a3]).q 4, none) .leaf fun a4 => .sample ((P.R [a0, a1, a2, a3, a4]).q 5, none) .leaf fun _ => .leaf
theorem none_below (c) (j : Fin ((if c = P.c then some 0 else none).getD 0)) : False := by split_ifs at j <;> exact j.elim0
noncomputable def occ (r : S.Rec) : S.Occ := .mk r (fun c => if c = P.c then some 0 else none) fun c j => (P.none_below c j).elim
noncomputable def tops : P.tree.Run → List (S.Occ × S.Body)
  | .inr ⟨a0, .inr ⟨a1, .inr ⟨a2, .inr ⟨a3, .inr ⟨a4, .inr ⟨a5, _⟩⟩⟩⟩⟩⟩ =>
    [(P.occ (P.R [a0, a1, a2, a3, a4, a5]), P.b [a0, a1, a2, a3, a4, a5])]
  | _ => []
/-- What is placed is the top, and every fork point on the run fixes its transcript. -/
theorem placed {H o p} (h : Placed (P.tops H) o p) : ∃ l, o = P.occ (P.R l) ∧ p = .inl (P.b l) ∧ S.Chain (P.tree.qlog H) (P.R l) ∧
    ∀ e ∈ P.tree.log H, ∃ i ≤ 5, (P.tree.qry e.1).1.round = i ∧ (P.tree.past e.1).map (·.2) = l.take i := by
  induction h with
  | kid c j _ ih =>
    obtain ⟨l, e, -⟩ := ih
    cases e
    exact (P.none_below c j).elim
  | top m =>
    rcases H with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _⟩⟩⟩⟩⟩⟩
    iterate 6 cases m
    obtain ⟨⟩ := List.mem_singleton.mp m
    refine ⟨_, rfl, rfl, ⟨fun i hi => P.tail _ i ((P.leaf _).2.1 ▸ hi), fun i hi => ⟨none, ?_⟩⟩, ?_⟩
    · have hi : i ≤ 5 := (P.leaf _).2.1 ▸ hi
      rw [P.ans _ i (by simp; omega) hi, ← (P.early _ i hi).1]
      interval_cases i <;> simp [tree, Tree.qlog, Tree.log, Tree.qry]
    · rintro e (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩⟩)
      exacts [⟨0, by omega, rfl, rfl⟩, ⟨1, by omega, rfl, rfl⟩, ⟨2, by omega, rfl, rfl⟩, ⟨3, by omega, rfl, rfl⟩,
        ⟨4, by omega, rfl, rfl⟩, ⟨5, by omega, rfl, rfl⟩]
noncomputable def flds (s : P.tree.Fork) : Finset S.Link := ((P.tree.past s).map (·.2.1)).toFinset
def Needed (H : P.tree.Run) (a : S.Item) : Prop :=
  (¬ Clash P.tree P.flds H ∧ True) ∧ Placed (P.tops H) a.o a.par ∧ S.Fresh (P.tree.qlog H) a.rc ∧ a.o.content a.c ≠ none
theorem rule (H) : type_of% (need_exists P.tree H (P.Needed H) fun _ h => h.2.2.1) := need_exists _ H _ fun _ h => h.2.2.1
theorem lk (l : List S.Ans) (i) (h : i < l.length) (h' : i ≤ 5) : ((P.R l).st i).lk = l[i].1 := congrArg Prod.fst (P.ans l i h h')
noncomputable def M : Main S where
  t := P.tree
  fresh := by
    rintro (_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _⟩⟩⟩⟩⟩⟩) <;> simp [tree, Tree.qlog, Tree.log, Tree.qry, Rec.q]
  prog := by
    rintro (_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _⟩⟩⟩⟩⟩⟩) q ρ a h <;> simp [tree, Tree.qlog, Tree.log, Tree.qry] at h
  flds := P.flds
  flds_own := by
    rintro (_ | ⟨⟨⟩⟩ | ⟨a0, _ | ⟨⟨⟩⟩ | ⟨a1, _ | ⟨⟨⟩⟩ | ⟨a2, _ | ⟨⟨⟩⟩ | ⟨a3, _ | ⟨⟨⟩⟩ | ⟨a4, _ | ⟨⟨⟩⟩ | ⟨a5, ⟨⟩⟩⟩⟩⟩⟩⟩) k h
    · exact absurd (P.leaf _).1 h.1
    all_goals simp_all [flds, tree, Tree.past, Tree.qry, Sys.Field, Rec.q, P.lk]
  flds_mono s e he _ hk := List.mem_toFinset.mpr (List.map_subset _ (Toy.past_trans _ s e he) (List.mem_toFinset.mp hk))
  tops := P.tops
  sims _ := []
  Read _ := True
  accepted H o p h := by
    obtain ⟨l, rfl, -, ch, -⟩ := P.placed h
    obtain ⟨a, -, b, d⟩ := P.leaf l
    refine ⟨ch, b, fun _ c hc => ?_, fun c R hc => ⟨?_, fun n => absurd a n⟩⟩
    · obtain rfl := mem_singleton.mp (d ▸ hc); simp [occ, Occ.content]
    · show c ∈ S.slots (P.R l).id
      rw [d, mem_singleton]; by_contra n; simp [occ, Occ.content, n] at hc
  top_ok H _ z hz := by obtain ⟨l, a, b, -⟩ := P.placed (.top (b := z.2) hz); cases z; cases a; cases b; exact P.check l
  sim_ok _ _ h := by cases h
  Need H := (P.rule H).choose
  need_ok H := (P.rule H).choose_spec.1
  need_one H := (P.rule H).choose_spec.2.1
  need_all H nc _ o p c pl fr lv := (P.rule H).choose_spec.2.2 ⟨o, c, p⟩ ⟨⟨nc, trivial⟩, pl, fr, lv⟩
theorem prf {x : P.M.Site} {ω a b} (h : P.M.prf x ω = some (a, b)) :
    ∃ l, b = P.b l ∧ b.τ (P.M.rnd x.1) = (P.b ((P.tree.past x.1).map (·.2))).τ (P.M.rnd x.1) := by
  obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', h2, ⟨⟩⟩ := Option.map_eq_some_iff.mp h2
  simp only [Main.occ] at h1
  split_ifs at h1 with e
  obtain ⟨⟨z, on⟩, nd, -⟩ := Option.some.inj h1 ▸ e.choose_spec
  obtain ⟨l, -, p, -, t⟩ := P.placed (P.M.need_ok _ _ nd).2.1
  obtain ⟨i, hi, r, t⟩ := t _ on
  rw [Main.opn, p] at h2
  cases h2
  exact ⟨l, rfl, by rw [t, show P.M.rnd x.1 = i from r, (P.early l i hi).2]⟩
/-- The finders never win: reruns from one fork point show one transcript, one tree and one port. -/
theorem work {T N : ℝ} (TW : 0 ≤ T / S.W') : P.M.Work T N := by
  have v : ∀ x ω u, P.M.val x ω = some u → u = (P.b ((P.tree.past x.1).map (·.2))).τ (P.M.rnd x.1) := fun x ω u h => by
    obtain ⟨⟨a, b⟩, g, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (P.prf g).choose_spec.2
  have n1 : ∀ ω tp a, ¬ P.M.DevWin ω tp a := fun ω tp a ⟨x, _, u, U, h1, h2, u', m, _, c⟩ => by
    obtain ⟨ω', -, h⟩ := (fail_spec _ _ _ _ _ h2).2 u' m
    exact c.1 ((v _ _ _ h1).trans (v _ _ _ h).symm)
  have n2 : ∀ ω tp a, ¬ P.M.ColWin ω tp a := fun ω tp a ⟨x, _, _, b, b', p, h1, _, _, h2, c⟩ => by
    obtain ⟨_, _, h3, -⟩ := table_src _ h2
    obtain ⟨l, rfl, -⟩ := P.prf h1
    obtain ⟨l', rfl, -⟩ := P.prf h3
    obtain ⟨e1, e2, e3⟩ := P.fixed l' l
    rw [e1, e2, e3] at c
    generalize (P.b l).path p = y at c
    cases y <;> simp [clash, Coll] at c
  have hb : ∀ ω r b, P.M.Held ω r b → b.τ 0 = (P.b []).τ 0 := by
    rintro ω r b (⟨o, m, -⟩ | m | ⟨a, nd, j, e, -⟩)
    · obtain ⟨l, -, ⟨⟩, -⟩ := P.placed (.top m); exact (P.early l 0 (by omega)).2.symm
    · cases m
    · obtain ⟨l, o, -⟩ := P.placed (P.M.need_ok _ _ nd).2.1
      by_cases c : a.c = P.c <;> simp [Item.R, o, occ, Occ.content, c] at e
  exact ⟨by simp only [ind_neg (n1 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    by simp only [ind_neg (n2 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    (Law.P_mono _ fun _ ⟨_, _, _, _, h, h', c⟩ => c.1 ((hb _ _ _ h).trans (hb _ _ _ h').symm)).trans ((Law.P_false _).trans_le
      (mul_nonneg TW (add_nonneg zero_le_one (Law.E_nonneg _ fun _ => sum_nonneg fun _ _ => rc_nonneg _ _))))⟩
theorem hyp {cb T : ℕ} (hc : ∀ id, #(S.slots id) ≤ cb) (h6 : 6 ≤ T) (Z : 0 < (cb * 6 : ℕ) * S.wb) (W : 0 < S.W') :
    Hyp P.M 6 T 0 (cb * 6 : ℕ) := by
  have q : ∀ H, P.M.t.nq H ≤ 6 := by
    rintro (_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _⟩⟩⟩⟩⟩⟩) <;> simp [M, tree, Tree.nq]
  refine ⟨q, h6, fun s => le_trans ?_ h6, (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le,
    fun H => by exact_mod_cast need_card _ q hc H, Z, P.work (by positivity)⟩
  rcases s with (_ | ⟨⟨⟩⟩ | ⟨a0, _ | ⟨⟨⟩⟩ | ⟨a1, _ | ⟨⟨⟩⟩ | ⟨a2, _ | ⟨⟨⟩⟩ | ⟨a3, _ | ⟨⟨⟩⟩ | ⟨a4, _ | ⟨⟨⟩⟩ | ⟨a5, ⟨⟩⟩⟩⟩⟩⟩⟩)
  all_goals exact (List.toFinset_card_le _).trans (by simp [tree, Tree.past])
end Prover
open NodeRounds
variable {B K' K Lk : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K'] [Algebra K' K]
  [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype Lk] [Nonempty Lk]
/-- On Keccak, for any witness of the leaf, such a prover exists and meets the hypotheses of setting_one. -/
theorem Tow.honest (T : Tow B K' K) {W W' : ℝ} (W0 : 0 < W') (hd : (T.F T.lo).Hd Lk) {y w} (h : (T.F T.lo).Spend hd.x y w)
    {t : ℕ} (h6 : 6 ≤ t) : ∃ P : Prover (T.sys Lk W W'), (∀ l, (P.R l).hd = hd ∧ (P.b l).y = y) ∧ Hyp P.M 6 t 0 (2 * 6 : ℕ) := by
  obtain ⟨V, eq⟩ := T.kit.joint (T.kit.leaf_solv h)
  obtain ⟨b0, m, ω, rfl, ck⟩ := T.kit.plan (Lk := Lk) (T.num W W') true y eq
  let a : List (T.sys Lk W W').Ans → ℕ → (T.sys Lk W W').Ans := fun l i => l.getD i (Classical.arbitrary _, default)
  let b := fun l => { b0 with m := fun i => m i ((List.range i).map fun j => (a l j).2) }
  let s := fun l i => (⟨(T.F T.lo).cut ((T.F T.lo).h ((T.F T.lo).enc ((b l).τ i))),
    (if i = 2 then ω [(a l 0).2, (a l 1).2] else 0, 0), (a l i).1, (a l i).2⟩ : ((T.F T.lo).car Lk).Step)
  have e : ∀ l i j, j < i → a (l.take i) j = a l j := fun l i j h => by simp [a, List.getD, h]
  have eb : ∀ l i j, j ≤ i → (b (l.take i)).τ j = (b l).τ j := fun l i j h => by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg₂ Tau.next (ih (by omega)) (congrArg (m _) (List.map_congr_left fun k hk =>
        congrArg Prod.snd (e l i k (by have := List.mem_range.mp hk; omega))))
  let P : Prover (T.sys Lk W W') := ⟨fun l => ⟨true, hd, fun i => s l (if i ≤ 5 then i else 0), 0⟩, b, (0 : Fin 2),
    fun _ => ⟨rfl, rfl, fun h => (by cases h), rfl⟩, fun l i h h' => by simp [s, a, h, h'], fun l i h => by simp [h.not_ge],
    fun l i hi => ⟨?_, eb l i i le_rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun l => ck (fun j => (a l j).2) _ rfl
      (fun i h => by simp only [s, h, if_true]) rfl (fun _ => rfl) fun i h => by simp only [s, h, if_true, b]⟩
  · exact ⟨P, fun _ => ⟨rfl, rfl⟩, P.hyp (fun id => by cases id <;> simp) h6 (by norm_num [Tow.num]) W0⟩
  · have := eb l i i le_rfl
    interval_cases i
    · rfl
    all_goals simp [Rec.q, s, this, e]
/-- The same types with other lines, rules and weights. -/
abbrev reweigh (S : CompiledLine.Sys) {l1 l2 l3 : ℕ} (ν : ℕ) (z1 : Fin l1 → S.K) (z2 : Fin l2 → S.K) (z3 : Fin l3 → S.K)
    (rule : S.Ty → S.Hd → S.Sl → List S.Rec → Prop) (α wn : S.Ty → S.Hd → S.Sl → ℝ) : CompiledLine.Sys :=
  { S with rp := fun id hd c => ⟨(S.rp id hd c).k1, (S.rp id hd c).k2, l1, l2, l3, ν, ν, ν, z1, z2, z3⟩, rule, α, wn }
theorem reweigh_ok {S : CompiledLine.Sys} (o : S.OK) {l1 l2 l3 ν z1 z2 z3 rule α wn}
    (rp : ∀ id hd c, let r := (reweigh S (l1 := l1) (l2 := l2) (l3 := l3) ν z1 z2 z3 rule α wn).rp id hd c; r.par.OK ∧ r.α ≤ α id hd c)
    (wn1 : ∀ id hd c, 1 ≤ wn id hd c) (wb : ∀ id hd c, S.allowed id hd → (reweigh S ν z1 z2 z3 rule α wn).wh id hd c ≤ S.wb) :
    (reweigh S ν z1 z2 z3 rule α wn).OK := { o with rp, wn1, wb }
/-- The setting of the simplest case, with one work factor. -/
noncomputable abbrev Tow.simple (T : Tow B K' K) (Lk : Type) [Fintype Lk] [Nonempty Lk] (W : ℝ) : CompiledLine.Sys :=
  reweigh (T.sys Lk W W) 49140 (T.pts 128) (T.pts 624) (T.pts 39936) (fun id hd c R => id = false ∧ (T.sys Lk W W).rule id hd c R)
    (fun _ _ _ => 1 / (8190 : ℕ)) fun id hd c => (1 + 1 / (8190 : ℕ)) ^ (cond id 0 (hd.sz c) + 1)
theorem Tow.simple_ok (T : Tow B K' K) {W : ℝ} (hW : 0 < W) : (T.simple Lk W).OK ∧
    Simplest (T.simple Lk W) (fun id hd c => cond id 0 (hd.sz c)) 8190 2 20480 64 312 6 32 2 (1 / 2 ^ 106) := by
  have o := (T.types_meet (Lk := Lk) hW hW).1
  have z : ∀ id hd c, (T.simple Lk W).allowed id hd → cond id 0 (hd.sz c) ≤ 8190 := fun id hd c al => by
    cases id
    · exact (single_le_sum (f := hd.sz) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (le_trans (Nat.le_add_left _ _) (al rfl).2.1)
    · exact Nat.zero_le _
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := T.errors
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  refine ⟨reweigh_ok o (fun _ _ _ => ⟨⟨(T.pts _).injective, (T.pts _).injective, (T.pts _).injective, show 64 ≤ 128 by omega,
      show 312 ≤ 624 by omega, show 64 * 312 ≤ 39936 by omega, show 6 ≤ 49140 by omega, show 6 ≤ 49140 by omega,
      show 6 ≤ 49140 by omega, .inr ⟨CharTwo.two_eq_zero, le_rfl⟩⟩, by norm_num [RP.α, RP.β]⟩)
      (fun _ _ _ => one_le_pow₀ (by norm_num)) fun id hd c al => ?_,
    by norm_num, z, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨by norm_num [RP.Simple], le_rfl, le_rfl⟩, rfl,
    fun id => ⟨by cases id <;> simp, show (39 + 1) * 2 ^ 9 ≤ 20480 by norm_num, le_rfl, by simp, fun i => ?_⟩, by norm_num, fun id hd c => ?_, by positivity,
    by norm_num [Tow.num], fun id l => by norm_num [Tow.num]⟩
  · cases id
    · exact (if_neg Bool.false_ne_true).trans_le ((if_neg Bool.false_ne_true).trans_le ((pow_le_pow_right₀ (by norm_num)
        (Nat.succ_le_succ (z false hd c al))).trans ((CompiledLine.pow_three (N := 8190) (by norm_num)).trans (by norm_num [Tow.num]))))
    · exact (if_pos rfl).trans_le (by norm_num [Tow.num])
  · rintro id hd c _ ⟨rfl, r, rfl, h⟩
    cases e : r.id
    · simpa [e] using (h e).2
    · simp [e]
  · show Kit.ε (K' := K') (S := T.S T.lo) i ≤ _
    rcases i with _ | _ | _ | _ | _ | i
    exacts [e0.trans (by norm_num), e1.trans_le (by norm_num), e2.trans_le (by norm_num), e3.trans_le (by norm_num),
      e4.trans_le (by norm_num), e5.trans_le (by norm_num)]
  · cases id
    · cases e : hd.kind c <;> simp [Sys.F, e]
    · simp [Sys.F]
/-- The setting with no declared integers, for Δ = 2^13 and α = 2^(-14): no rule on live slots, and one weight. -/
theorem Tow.free_ok (T : Tow B K' K) {W W' : ℝ} (hW : 0 < W) (hW' : 0 < W') :
    (reweigh (T.sys Lk W W') 98304 (T.pts 128) (T.pts 624) (T.pts 39936) (fun _ _ _ _ => True) (fun _ _ _ => 1 / 2 ^ 14)
      fun _ _ _ => 1 / (1 - 1 / 2 ^ 14 * 2 ^ 13)).OK := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  refine reweigh_ok (T.types_meet hW hW').1 (fun _ _ _ => ⟨⟨(T.pts _).injective, (T.pts _).injective, (T.pts _).injective,
    show 64 ≤ 128 by omega, show 312 ≤ 624 by omega, show 64 * 312 ≤ 39936 by omega, show 6 ≤ 98304 by omega,
    show 6 ≤ 98304 by omega, show 6 ≤ 98304 by omega, .inr ⟨CharTwo.two_eq_zero, le_rfl⟩⟩, by norm_num [RP.α, RP.β]⟩)
    (fun _ _ _ => by norm_num) fun id _ _ _ => ?_
  cases id
  · exact (if_neg Bool.false_ne_true).trans_le ((if_neg Bool.false_ne_true).trans_le (by norm_num [Tow.num]))
  · exact (if_pos rfl).trans_le (by norm_num [Tow.num])
end TapeTheorems.Nesting
