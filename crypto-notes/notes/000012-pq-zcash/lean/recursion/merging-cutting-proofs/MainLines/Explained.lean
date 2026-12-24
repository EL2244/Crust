import MainLines.Statements
/-! What the events and times of Theorem 1 mean: the extractor's success, its outputs, and what the finders find and pay. -/
open Finset Classical
namespace TapeTheorems.CompiledLine.MainStatementsModel
open Car Sys Space Main
variable {S : Sys} (M : Main S)
/-- Definition 5, for given ports, words and witnesses: a witness for every fresh leaf and a valid word for every live slot of a
fresh node, in every object; tops, simulated bodies and slices show the ports. -/
def Explains (H : M.Run) (y : S.Qry → S.Port) (Ω : S.Qry → S.Sl → S.Word) (w : S.Qry → S.Sl → Option S.Wit) : Prop :=
  (∀ z ∈ M.tops H, z.2.y = y (z.1.rc.q 0)) ∧ (∀ z ∈ M.sims H, z.2.y = y (z.1.q 0)) ∧
  ∀ o p c R, Placed (M.tops H) o p → S.Fresh (M.L H) o.rc → o.content c = some R →
    if S.leaf o.rc.id then ∃ x, w (o.rc.q 0) c = some x ∧ S.Rel o.rc.id o.rc.hd (y (o.rc.q 0)) x
    else S.Valid o.rc.id o.rc.hd c R (y (o.rc.q 0)) (Ω (o.rc.q 0) c) ∧
      ∀ j r, R[j]? = some r → (S.slice o.rc.id o.rc.hd c R j (Ω (o.rc.q 0) c)).y = y (r.q 0)
/-- When the extractor succeeds, the run is good, and the words and witnesses that it outputs are an explanation. -/
theorem wins_explained {ω tp} (h : M.Wins ω tp) : M.Open ω.1 ∧ ∃ y Ω w, Explains M ω.1 y Ω w ∧
    ∀ a ∈ M.Need ω.1, Ω (a.rc.q 0) a.c = M.word ω a ∧ w (a.rc.q 0) a.c = M.fill ω tp a := by
  obtain ⟨op, y, a, b⟩ := h
  let it := fun q c => if h : ∃ u ∈ M.Need ω.1, u.rc.q 0 = q ∧ u.c = c then some h.choose else none
  have e : ∀ u ∈ M.Need ω.1, it (u.rc.q 0) u.c = some u := fun u hu => by
    have ex : ∃ u' ∈ M.Need ω.1, u'.rc.q 0 = u.rc.q 0 ∧ u'.c = u.c := ⟨u, hu, rfl, rfl⟩
    simp only [it, dif_pos ex]
    exact congrArg some (M.need_one _ _ ex.choose_spec.1 _ hu ex.choose_spec.2.1 ex.choose_spec.2.2)
  refine ⟨op, y, fun q c => (it q c).elim default (M.word ω), fun q c => (it q c).bind (M.fill ω tp),
    ⟨fun z hz => b _ _ (.inl ⟨z.1, hz, rfl⟩), fun z hz => b _ _ (.inr (.inl hz)), fun o p c R pl fr hc => ?_⟩,
    fun u hu => by simp [e u hu]⟩
  obtain ⟨u, hu, q, i, h, rfl, rfl⟩ := every_slot M op pl fr hc
  have := a u hu
  rw [← q, ← i, ← h]
  simp only [e u hu, Option.elim_some, Option.bind_some]
  split_ifs at this ⊢
  exacts [this, ⟨this, fun j r e => b _ _ (.inr (.inr ⟨u, hu, j, e, rfl⟩))⟩]
/-- M.fail covers every set of runs on which the extractor cannot succeed. -/
theorem lost_le {A : M.Run → Prop} (h : ∀ ω tp, A ω.1 → ¬ M.Wins ω tp) : M.law.P A ≤ M.fail := by
  have := (M.space.real_cut 0 fun ω _ => A ω.1).trans (M.space.Mean_run 0 fun ω => ind (A ω.1))
  refine le_trans (le_of_eq ?_) (this.ge.trans (MeasureTheory.measureReal_mono fun ω a e => ?_))
  · simp only [space, Law.E_ext, Law.E_const]; rfl
  · exact h _ _ a e.exists.choose_spec
/-- A word is the output of Read on draws from the fork point of its round i°. Read sees only whether a draw occupies the site, its
point and its evaluation, and M.rc is its mean number of draws. -/
theorem word_read {H a} (ha : a ∈ M.Need H) (nl : ¬ S.leaf a.rc.id) (ok : S.OK) : ∃ x, M.At x H a ∧ M.rnd x.1 = S.io a.rc.id ∧
    let r := S.rp a.rc.id a.rc.hd x.2
    let Lv := fun H => ∃ a, M.At x H a
    let pt := fun H => S.pt a.rc.id a.rc.hd x.2 (M.chal x.1 H)
    let ev := fun H => (M.occ x H).elim 0 fun a => S.ev (a.rc.st (S.io a.rc.id + 1)).cl a.c
    (∀ g : S.Word → ℝ, (M.ker H).E (fun W => g (M.word (H, W) a)) =
      (r.read (M.draw x.1) Lv pt ev H).E fun m => g (S.emb a.rc.id a.rc.hd x.2 m)) ∧ M.rc H a = r.draws (M.draw x.1) Lv pt ev H := by
  obtain ⟨x, h1, h2, -⟩ := ex_site ha (ok.io _).le
  have s := site_eq.mpr ⟨h1, h2⟩
  have e : (fun H => M.occ x H ≠ none) = fun H => ∃ a, M.At x H a := funext fun H => by
    simp only [Option.ne_none_iff_exists', occ_eq]
  have k : M.read x H = M.readK a.rc.id a.rc.hd x H := by rw [Main.read, occ_eq.mpr h1, Option.elim_some]
  rw [Main.readK, if_pos ⟨nl, h2⟩, e] at k
  refine ⟨x, h1, h2, fun g => ?_, by simp only [Main.rc, s, Option.elim_some, k]; rfl⟩
  simp only [Main.word, s, Option.elim_some, Main.ker]
  rw [Law.E_pi, k, Law.E_map]; rfl
theorem words_time : M.TN = M.law.E fun H => ∑ a ∈ M.Need H, M.rc H a := rfl
/-- An opened body is the body of a top, at no cost, or a slice of the parent's word, at the cost of that Read. -/
theorem opened_from {ω a b} (ha : a ∈ M.Need ω.1) (h : M.opn ω a = some b) : S.Check a.rc b ∧ ((a.o, b) ∈ M.tops ω.1 ∨
    ∃ a' ∈ M.Need ω.1, ∃ j, b = S.slice a'.rc.id a'.rc.hd a'.c a'.R j (M.word ω a') ∧ M.oc ω.1 a = M.rc ω.1 a') := by
  refine ⟨(opn_spec ha h).1, ?_⟩
  rcases up_spec ha with ⟨b', h1, h2⟩ | ⟨z, a', j, h1, h2, h3, -⟩
  · simp only [opn, h1, Sum.elim_inl, Option.some.injEq] at h; exact .inl (h ▸ h2)
  · simp only [opn, h1, h2, Sum.elim_inr, Option.map_some, Option.filter_eq_some_iff, Option.some.injEq] at h
    exact .inr ⟨a', h3, j, h.1.symm, by simp [oc, h2]⟩
/-- The cost of a list of probes at x: one draw each, and Open for those that occupy the site. -/
noncomputable def probes (x : M.Site) (l : List M.X) : ℝ := (l.map fun ω => 1 + (M.occ x ω.1).elim 0 (M.oc ω.1)).sum
/-- A witness is Dec on columns of bodies that were opened in probes, and those probes are paid. -/
theorem fill_paid {ω tp a w} (l : S.leaf a.rc.id) (h : M.fill ω tp a = some w) : ∃ b x n ps, M.opn ω a = some b ∧ M.At x ω.1 a ∧
    w = S.Dec a.rc.id a.rc.hd (b.τ (S.last a.rc.id)) (a.rc.past (S.last a.rc.id)) (a.rc.st (S.last a.rc.id)).cl ps ∧
    (∀ e ∈ ps, ∃ ω' ∈ (tp x).take n, ∃ a' b', M.At x ω'.1 a' ∧ M.opn ω' a' = some b' ∧ e.2 = b'.col e.1) ∧
    M.fillTime ω tp a = probes M x ((tp x).take n) := by
  obtain ⟨b, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := site_eq.mp h2
  refine ⟨b, x, gReads (M.val x) 1 (M.posAt x) (b.τ (S.last a.rc.id)) (S.v a.rc.id) (S.rpos a.rc) (tp x), _, h1, h3, rfl,
    List.forall_mem_map.mpr fun e he => ?_, ?_⟩
  · have he := List.mem_of_mem_take he
    obtain ⟨a', b', p, -⟩ := val_eq.mp ((grow_spec _ _ _ _ _).1 e he).1
    exact ⟨e.1, (grow_sublist _ _ _ _ _).subset (List.mem_map_of_mem he), a', b', (prf_eq.mp p).1, (prf_eq.mp p).2, by simp [pair, p]⟩
  · simp only [fillTime, ind_pos l, one_mul, h2, Option.elim_some, fillPay, prf_eq.mpr ⟨h3, h1⟩, h4, pay_range]; rfl
/-- The first finder wins only with two transcripts under one digest, from the main run and from a probe that it paid. -/
theorem dev_paid {ω tp a} (h : M.DevWin ω tp a) : ∃ x n, ∃ ω' ∈ (tp x).take n, ∃ b a' b' id, M.At x ω.1 a ∧ M.opn ω a = some b ∧
    M.At x ω'.1 a' ∧ M.opn ω' a' = some b' ∧ Coll (S.D id (M.rnd x.1)) (b.τ (M.rnd x.1), b'.τ (M.rnd x.1)) ∧
    M.oc ω.1 a + probes M x ((tp x).take n) ≤ M.devTime ω tp a := by
  obtain ⟨x, h, u, U, h1, h2, u', m, id, c⟩ := h
  obtain ⟨ω', m', h3⟩ := (fail_spec _ _ _ _ _ h2).2 u' m
  obtain ⟨a1, b, p, rfl⟩ := val_eq.mp h1
  obtain ⟨a', b', p', rfl⟩ := val_eq.mp h3
  obtain rfl : a = a1 := Option.some.inj ((occ_eq.mpr h).symm.trans (occ_eq.mpr (prf_eq.mp p).1))
  refine ⟨x, _, ω', m', b, a', b', id, h, (prf_eq.mp p).2, (prf_eq.mp p').1, (prf_eq.mp p').2, c, add_le_add le_rfl
    (le_trans (le_of_eq ?_) (single_le_sum (f := fun x => ind (M.At x ω.1 a) * M.devAt x ω (tp x))
      (fun _ _ => mul_nonneg (ind_nonneg _) (devAt_nonneg _ _ _)) (mem_univ x)))⟩
  simp only [ind_pos h, one_mul, devAt, h1, Option.elim_some, pay_range]; rfl
/-- The second finder wins only with a collision of h on two paths, from the main run and from probe j, whose draw and Open it paid. -/
theorem col_paid {ω tp a} (h : M.ColWin ω tp a) : ∃ x, ∃ j : ℕ, ∃ ω' b a' b' p, (tp x)[j]? = some ω' ∧ M.At x ω.1 a ∧ M.opn ω a = some b ∧
    M.At x ω'.1 a' ∧ M.opn ω' a' = some b' ∧
    Coll S.h (clash S.h S.encNode (S.encLeaf (b'.salt p, b'.col p)) (S.encLeaf (b.salt p, b.col p)) p (b'.path p) (b.path p)) ∧
    M.oc ω.1 a + (j + 1) + M.oc ω'.1 a' ≤ M.colTime ω tp a := by
  obtain ⟨x, s, a1, b, b', p, h1, -, m, h2, c⟩ := h
  have h := (site_eq.mp s).1
  obtain rfl : a = a1 := Option.some.inj ((occ_eq.mpr h).symm.trans (occ_eq.mpr (prf_eq.mp h1).1))
  have first : ∀ (u) (l : List M.X), M.table x u p l = some b' → ∃ j : ℕ, ∃ ω' a', l[j]? = some ω' ∧ M.prf x ω' = some (a', b') ∧
      p ∈ M.posAt x ω' ∧ p ∉ opened (M.val x) (M.posAt x) u (l.take j) := fun u l => by
    induction l with
    | nil => simp [table]
    | cons z l ih =>
      intro t; simp only [table] at t; split_ifs at t with k
      · obtain ⟨⟨a', _⟩, e, rfl⟩ := Option.map_eq_some_iff.mp t
        exact ⟨0, z, a', rfl, e, k.2, by simp [opened]⟩
      · obtain ⟨j, ω', a', e1, e2, e3, e4⟩ := ih t
        refine ⟨j + 1, ω', a', e1, e2, e3, fun q => ?_⟩
        rw [List.take_succ_cons, opened, mem_union] at q
        exact q.elim (fun q => by split_ifs at q with v; exacts [k ⟨v, q⟩, notMem_empty _ q]) e4
  obtain ⟨j, ω', a', e1, e2, e3, e4⟩ := first _ _ h2
  have r0 := (site_eq.mp s).2
  have v : M.val x ω = some (b.τ 0) := val_eq.mpr ⟨a, b, h1, by rw [r0]⟩
  rw [← h.pos] at e1 e4 m
  set e := eReads (M.val x) 1 (M.posAt x) (b.τ 0) (M.posAt x ω) (tp x) with he
  have lt : j < e := (List.getElem?_eq_some_iff.mp e1).1.trans_le (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt lt] at e1
  rw [List.take_take, min_eq_left lt.le] at e4
  have pc : M.pc x ω' = M.oc ω'.1 a' := by simp [Main.pc, occ_eq.mpr (prf_eq.mp e2).1]
  have one : ∀ J : Finset ℕ, 0 ≤ pay (M.pc x) (tp x) J ∧ (j ∈ J → M.oc ω'.1 a' ≤ pay (M.pc x) (tp x) J) := fun J =>
    ⟨pay_nonneg (pc_nonneg x) _ _, fun hj => le_trans (by simp [e1, pc]) (single_le_sum
      (f := fun j => (tp x)[j]?.elim 0 (M.pc x)) (fun _ _ => elim_nonneg _ (pc_nonneg x)) hj)⟩
  refine ⟨x, j, ω', b, a', b', p, e1, h, (prf_eq.mp h1).2, (prf_eq.mp e2).1, (prf_eq.mp e2).2, c, ?_⟩
  simp only [colTime, s, Option.elim_some, colAt, v, ← he, add_assoc]
  refine add_le_add le_rfl ((add_assoc _ _ _).ge.trans (add_le_add (by exact_mod_cast lt) ?_))
  by_cases f : j < fReads (M.val x) 1 (b.τ 0) ∅ (tp x)
  · exact le_add_of_le_of_nonneg ((one _).2 (mem_range.mpr f)) (one _).1
  · exact le_add_of_nonneg_of_le (one _).1 ((one _).2 (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp f, lt⟩, ω', e1, p, e3, m, e4⟩))
/-- An attacker that shows one first query with two ports defeats the extractor, and the third finder then wins. -/
theorem two_ports {ω : M.X} {o o' b b'} (rd : M.Read ω.1) (h : (o, b) ∈ M.tops ω.1) (h' : (o', b') ∈ M.tops ω.1)
    (q : o.rc.q 0 = o'.rc.q 0) (n : b.y ≠ b'.y) : M.PortWin ω ∧ ∀ tp, ¬ M.Wins ω tp := by
  refine ⟨⟨_, b, _, b', .inl ⟨o, h, rfl⟩, .inl ⟨o', h', rfl⟩, fun e => n (Tau.first.inj e).1, ?_⟩, fun tp w => ?_⟩
  · obtain ⟨i, -, -, d, -⟩ := Qry.step.inj q
    exact ((M.top_ok _ rd _ h).1 0 (Nat.zero_le _)).symm.trans (d.trans (i ▸ (M.top_ok _ rd _ h').1 0 (Nat.zero_le _)))
  · obtain ⟨-, y, _, _, e, -⟩ := wins_explained M w
    exact n ((e.1 _ h).trans (q ▸ (e.1 _ h').symm))
/-- At a fork point the query passed its grinding with probability 2^(-b), and the link is uniform and independent of the challenge. -/
alias fork_law := At.oracle
#print axioms wins_explained
#print axioms lost_le
#print axioms word_read
#print axioms opened_from
#print axioms fill_paid
#print axioms dev_paid
#print axioms col_paid
#print axioms two_ports
end TapeTheorems.CompiledLine.MainStatementsModel
