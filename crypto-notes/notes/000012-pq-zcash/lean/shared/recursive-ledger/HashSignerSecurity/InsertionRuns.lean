import HashSignerSecurity.GameAgreement
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem ins_pre {α : Type} (l : List α) (x : α) : l <+: ins l x := by
  unfold ins; split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append _ _
theorem mem_ins {α : Type} (l : List α) (x y : α) : y ∈ ins l x ↔ y ∈ l ∨ y = x := by
  unfold ins; split_ifs with h
  · exact ⟨Or.inl, fun k => k.elim id (fun e => e ▸ h)⟩
  · simp
theorem ins_nodup {α : Type} {l : List α} (x : α) (h : l.Nodup) : (ins l x).Nodup := by
  unfold ins; split_ifs with k
  · exact h
  · exact List.Nodup.append h (List.nodup_singleton _) (by simpa using k)
theorem pre_get {α : Type} {l l' : List α} (h : l <+: l') {i : ℕ} {x : α} (k : l[i]? = some x) :
    l'[i]? = some x := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1, k]
theorem get_inj {α : Type} {l : List α} (h : l.Nodup) {i j : ℕ} {x : α} (a : l[i]? = some x)
    (b : l[j]? = some x) : i = j :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 h).1 (a.trans b.symm)

variable (ω : Om t Q)
theorem lst_step (θ : Hist t) (q u) :
    (lst ((q, ideal A mk ω θ q) :: θ) u = lst θ u ∧ (cor θ u ∨ ∀ m r, q = .sign u m → pk A ω u m ≠ some r)) ∨
    ∃ r m, (q = .sign u m ∧ pk A ω u m = some r) ∧ ¬ cor θ u ∧
      lst ((q, ideal A mk ω θ q) :: θ) u = ins (lst θ u) (r, m) := by
  cases q with
  | sign u' m =>
    cases e : pk A ω u' m with
    | none => left; exact ⟨by simp [ideal, lst, e], .inr fun m' r a => by cases a; simp [e]⟩
    | some r =>
    by_cases k : u' = u ∧ ¬ cor θ u
    · right; obtain ⟨rfl, k⟩ := k; exact ⟨r, m, ⟨rfl, e⟩, k, by simp [ideal, lst, k, e]⟩
    · left; refine ⟨by simp only [ideal, lst, e, if_neg k], ?_⟩
      by_cases c : cor θ u
      · exact Or.inl c
      · right; intro o' m' e; injection e with e; exact (k ⟨e, c⟩).elim
  | _ => left; exact ⟨by simp [lst], Or.inr (by simp)⟩
variable (adv : Hist t → Qry t)
local notation "θ" => run adv (ideal A mk ω)
theorem lst_run_nodup (j u) : (lst (θ j) u).Nodup := by
  induction j with
  | zero => simp [run, lst]
  | succ j ih =>
    rw [run]
    rcases lst_step A mk ω (θ j) (adv (θ j)) u with ⟨h, -⟩ | ⟨o, m, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ins_nodup _ ih
theorem lst_prefix {j n} (h : j ≤ n) (u) : lst (θ j) u <+: lst (θ n) u := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    rw [run]
    rcases lst_step A mk ω (θ n) (adv (θ n)) u with ⟨h, -⟩ | ⟨o, m, -, -, h⟩ <;> rw [h]
    · exact ih
    · exact ih.trans (ins_pre _ _)
theorem lst_fixed_corrupt {j n} (h : j ≤ n) {u} (c : cor (θ j) u) : lst (θ n) u = lst (θ j) u := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [run]
    rcases lst_step A mk ω (θ n) (adv (θ n)) u with ⟨h, -⟩ | ⟨o, m, -, h, -⟩
    · rw [h, ih]
    · exact absurd (asked_mono hn c) h
theorem lst_mem_signed (j u y) (h : y ∈ lst (θ j) u) : pk A ω u y.2 = some y.1 ∧ asked (θ j) (.sign u y.2) := by
  induction j with
  | zero => simp [run, lst] at h
  | succ j ih =>
    have ih' : y ∈ lst (θ j) u → pk A ω u y.2 = some y.1 ∧ asked (θ (j+1)) (.sign u y.2) :=
      fun h => ⟨(ih h).1, asked_mono (Nat.le_succ j) (ih h).2⟩
    rw [run] at h
    rcases lst_step A mk ω (θ j) (adv (θ j)) u with ⟨k, -⟩ | ⟨o, m, a, -, k⟩ <;> rw [k] at h
    · exact ih' h
    · rcases (mem_ins _ _ _).1 h with h | rfl
      · exact ih' h
      · exact ⟨a.2, by rw [run, asked_cons]; exact Or.inl a.1⟩
theorem lst_sign_mem' (j) {u r m} (c : ¬ cor (θ j) u) (h : adv (θ j) = .sign u m) (e : pk A ω u m = some r) :
    lst (θ (j+1)) u = ins (lst (θ j) u) (r, m) := by
  rw [run]
  rcases lst_step A mk ω (θ j) (adv (θ j)) u with ⟨-, k | k⟩ | ⟨o', m', a, -, k⟩
  · exact absurd k c
  · exact absurd e (k _ _ h)
  · rw [k]; have := h.symm.trans a.1; injection this with _ b; subst b; rw [Option.some.inj (e.symm.trans a.2)]
theorem lst_sign_mem (j) {u r m} (c : ¬ cor (θ j) u) (h : asked (θ j) (.sign u m)) (e : pk A ω u m = some r) :
    (r, m) ∈ lst (θ j) u := by
  obtain ⟨i, hi, a, -⟩ := asked_first h
  apply (lst_prefix A mk ω adv (show i + 1 ≤ j from hi) u).subset
  rw [lst_sign_mem' A mk ω adv i (fun k => c (asked_mono hi.le k)) a e, mem_ins]; exact Or.inr rfl
theorem lst_length_le [Finite t.O] [Finite t.M] {n c} (hB : Budget adv n c Q) (u) : (lst (θ n) u).length ≤ Q u := by
  refine le_trans ?_ ((hB (ideal A mk ω)).2 u)
  rw [← List.toFinset_card_of_nodup (lst_run_nodup A mk ω adv n u), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (·.2) (fun y hy => (lst_mem_signed A mk ω adv n u y (by simpa using hy)).2) fun y hy z hz e => ?_
  have a := (lst_mem_signed A mk ω adv n u y (by simpa using hy)).1; have b := (lst_mem_signed A mk ω adv n u z (by simpa using hz)).1
  exact Prod.ext (Option.some.inj (a.symm.trans ((congrArg _ e).trans b))) e
theorem h8_eq {j n} (h : j ≤ n) (x : PtKeys t)
    (k : ∀ u, ω.p u = x.1 → x.2 ∈ lst (θ n) u → x.2 ∈ lst (θ j) u) :
    h8 ω (θ n) x = h8 ω (θ j) x := by
  refine ovr_congr (fun i => ⟨fun a => ⟨?_, a.2⟩, fun a => ⟨pre_get (lst_prefix A mk ω adv h _) a.1, a.2⟩⟩)
    (fun _ _ => rfl) rfl
  obtain ⟨i', b⟩ := List.getElem?_of_mem (k _ a.2 (List.mem_of_getElem? a.1))
  rwa [get_inj (lst_run_nodup A mk ω adv n _) a.1 (pre_get (lst_prefix A mk ω adv h _) b)]
theorem h8_at (g : Injective ω.p) {η : Hist t} (hn : ∀ u, (lst η u).Nodup) {i x} (h : listedAt ω η i x) :
    h8 ω η x = ω.L i.1 i.2 :=
  ovr_at h fun i' h' => by
    have e : i'.1 = i.1 := g (h'.2.trans h.2.symm)
    obtain ⟨u, j⟩ := i; obtain ⟨u', j'⟩ := i'; cases e
    exact congrArg _ (Fin.ext (get_inj (hn _) h'.1 h.1))

variable {ω} (g : Good A ω) (η : Hist t)
include g
theorem w11 (u) : (psi A mk η ω).B11 (ω.seed u) = (ω.k1 u, ω.k2 u, ω.p u) :=
  ovr_at (Rel := fun u s => ω.seed u = s) (val := fun u => (ω.k1 u, ω.k2 u, ω.p u)) (bg := ω.B11) (i := u) rfl fun _ h => g.1 h
theorem wP (u) : (psi A mk η ω).world.P u = ω.p u := congrArg (·.2.2) (w11 A mk g η u)
theorem wS (u) : (psi A mk η ω).world.S u = ω.S u := by
  show (psi A mk η ω).B9 ((psi A mk η ω).B11 (ω.seed u)).1 = _
  rw [w11 A mk g]
  exact ovr_at (Rel := fun u s => ω.k1 u = s) rfl fun _ h => g.2.1 h
theorem wR (u) : (psi A mk η ω).world.R u = ω.R u := by
  show (psi A mk η ω).B12 ((psi A mk η ω).B11 (ω.seed u)).2.1 = _
  rw [w11 A mk g]
  exact ovr_at (Rel := fun u s => ω.k2 u = s) rfl fun _ h => g.2.2.1 h
theorem wH (i) : (psi A mk η ω).world.H (ptH A mk ω i) = ω.V i.1 i.2 :=
  ovr_at (Rel := fun i x => ptH A mk ω i = x) (val := fun i => ω.V i.1 i.2) (bg := ω.H) (i := i) rfl fun i' h => by
    simp only [ptH, Prod.mk.injEq] at h
    exact Prod.ext (g.2.2.2.1 h.1) h.2.1
theorem wV (u) : tabW A mk (psi A mk η ω).world u = ω.V u := by
  unfold tabW
  rw [wS A mk g, wP A mk g]
  exact A.tab_unique fun T => (wH A mk g η (u, T)).symm

theorem edge_bad {ζ : Hist t} {u T c} (hc : ¬ cor ζ u) (h1 : c ∈ A.kids T) (h2 : hidc A ω u c) :
    badAt A mk ω ζ (.evH (ptH A mk ω (u, T))) := by
  have k := A.hid_single _ _ _ h1 h2.1
  rcases c with c | c
  · exact .inr (.inr (.inr (.inr (.inl ⟨(u, c), ⟨hc, h2⟩, g.2.2.2.1, T, k, by
      simp [ptH, Graph.msg, k, Graph.cell]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨(u, c), ⟨hc, h2⟩, g.2.2.2.1, T, k, by
      simp [ptH, Graph.msg, k, Graph.cell]⟩)))))

theorem same_ans [Finite t.O] [Finite t.M] {n c} (hB : Budget adv n c Q) {j} (hj : j < n)
    (nb : ¬ badAt A mk ω (θ j) (adv (θ j))) :
    real A mk (psi A mk (θ n) ω).world (adv (θ j)) = ideal A mk ω (θ j) (adv (θ j)) := by
  cases hq : adv (θ j) with
  | pub u => simp only [real, ideal, wP A mk g, wS A mk g, wV A mk g]
  | sign u m =>
    simp only [real, ideal, wP A mk g, wS A mk g, wV A mk g, wR A mk g]
    rw [show A.pick (fun o => ω.R u (o, m)) (fun r => (psi A mk (θ n) ω).world.Z8 (ω.p u, r, m)) = pk A ω u m from rfl]
    cases ep : pk A ω u m with
    | none => rfl
    | some r =>
    have key : h8 ω (θ n) (ω.p u, r, m) = sigD ω (θ j) u r m ∧
        ∀ s ∈ A.sel (sigD ω (θ j) u r m), cor (θ j) u ∨ covd A ω u s := by
      unfold sigD
      by_cases k : cor (θ j) u
      · refine ⟨?_, fun _ _ => Or.inl k⟩
        rw [if_pos k]
        refine h8_eq A mk ω adv hj.le _ fun u' e => ?_
        rw [g.2.2.2.1 e, lst_fixed_corrupt A mk ω adv hj.le k]; exact id
      · have pre := lst_prefix A mk ω adv (show j + 1 ≤ n from hj) u
        rw [lst_sign_mem' A mk ω adv j k hq ep] at pre
        have ex : ∃ i : Fin (Q u), (ins (lst (θ j) u) (r, m))[i.1]? = some (r, m) := by
          obtain ⟨i, b⟩ := List.getElem?_of_mem ((mem_ins (lst (θ j) u) (r, m) _).2 (Or.inr rfl))
          exact ⟨⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.1 (pre_get pre b)).1 (lst_length_le A mk ω adv hB u)⟩, b⟩
        rw [if_neg k, dif_pos ex]
        exact ⟨h8_at ω g.2.2.2.1 (lst_run_nodup A mk ω adv n) (i := ⟨u, ex.choose⟩)
          ⟨pre_get pre ex.choose_spec, rfl⟩, fun s hs => Or.inr ⟨_, hs⟩⟩
    have e : (psi A mk (θ n) ω).world.H8 = h8 ω (θ n) := rfl
    simp only [e, key.1]
    congr 2
    ext s; exact ⟨fun h => ⟨h, key.2 s h⟩, fun h => h.1⟩
  | corrupt u => rfl
  | evH x =>
    simp only [real, ideal, World.H, Om.world, psi]; congr 1
    refine ovr_congr (fun i => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩) (fun _ _ => rfl) rfl
    by_contra z
    push Not at z
    obtain ⟨z, c, h1, h2⟩ := z
    apply nb; rw [hq, ← h]
    exact edge_bad A mk g z h1 h2
  | ev8 x =>
    simp only [real, ideal]; congr 1
    refine h8_eq A mk ω adv hj.le _ fun u e hm => ?_
    by_cases k : cor (θ j) u
    · rwa [lst_fixed_corrupt A mk ω adv hj.le k] at hm
    · obtain ⟨a, -⟩ := lst_mem_signed A mk ω adv n u _ hm
      by_cases s : asked (θ j) (.sign u x.2.2)
      · exact lst_sign_mem A mk ω adv j k s a
      · obtain ⟨o, a⟩ := A.pick_own _ _ _ a
        refine absurd (.inr (.inr (.inr (.inl ⟨(u, o, x.2.2), ⟨k, s⟩, g.2.2.2.1, x.2.1.2, ?_⟩)))) nb
        rw [hq, e, ← a]
  | b11 s =>
    simp only [real, ideal, World.B11, Om.world, psi]; congr 1
    refine ovr_congr (fun i => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩) (fun _ _ => rfl) rfl
    by_contra z
    exact nb (.inl ⟨i, z, by rw [hq, h]⟩)
  | b9 s =>
    simp only [real, ideal]; congr 1
    refine ovr_congr (fun i => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩) (fun _ _ => rfl) rfl
    by_contra z
    exact nb (.inr (.inl ⟨i, z, by rw [hq, h]⟩))
  | b12 s =>
    simp only [real, ideal]; congr 1
    refine ovr_congr (fun i => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩) (fun _ _ => rfl) rfl
    by_contra z
    exact nb (.inr (.inr (.inl ⟨i, z, by rw [hq, h]⟩)))
theorem same_run [Finite t.O] [Finite t.M] {n c} (hB : Budget adv n c Q) (nb : ¬ Bad A mk adv n ω) :
    run adv (fun _ => real A mk (psi A mk (θ n) ω).world) n = θ n :=
  run_congr _ _ _ _ fun j hj => same_ans A mk adv g hB hj fun k => nb ⟨j, hj, k⟩
end HashSigs.OracleWorlds
