import Twins.UnfoldingGraph
import Twins.InductiveUnfolding
/-! The game on the log with the last step as anchor: one candidate, no list, no record. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} (S : Sys T)
noncomputable section
/-- id and table read at the entry p, a proof step with its value, on the older log D -/
def endTab (D : L T) (p : T.C × T.V) : Option (T.Id × T.W) := match S.parse p.1 with
  | some (.step (.inl d) n g m) => (chn (S.find D) (.inl d) (S.sideP (S.find D) d) n g).map fun t =>
      ((S.st ((t.map (·.1)).getLastD m)).1.id, S.Ext ((m, S.sideP (S.find D) d n g m, p.2) :: t))
  | _ => none
/-- for each entry, the first pair of that table whose cell was uncalled just after the entry -/
def regL : L T → List (T.C × T.Tst)
  | [] => []
  | p :: D => ((S.endTab D p).bind fun x => (S.pairs x.1 (S.Lam x.1 x.2)).find? fun q => get (p :: D) q.1 = none).toList ++ regL D
end
def LastPair (D : L T) (c : T.C) (v : T.V) : Prop := ∃ q ∈ S.regL D, q.1 = c ∧ S.ok q.2 v
def EvLast (D : L T) (c : T.C) (v : T.V) : Prop := S.Ev D c v ∨ S.LastPair D c v
/-- the base premises and plain soundness -/
structure SoundL : Prop extends S.Base where
  HProof : ∀ s lam t v0 h, S.Pass s lam t v0 h → S.valid s (S.Ext t)
/-- Check accepts u, and u lies in a set X, loops allowed, whose satisfying tables have true, logged pairs and
children in X. -/
def AccL (D : L T) (u : Node T) : Prop := (∃ o, S.Semi D u o) ∧ ∃ X : Node T → Prop, X u ∧ ∀ a, X a → ∀ W ∈ S.tab D a,
  (∃ x, S.valid ⟨a.id, a.rk, x⟩ W) → S.Opened (get D) a.id (S.Lam a.id W) ∧ ∀ c ∈ (S.frame a.id W).kids, X c
variable {S} {D G D0 : L T}
theorem freeLast (h : Free S.EvLast D) : Free S.Ev D := h.mono fun _ _ _ => .inl
theorem regL_suf (s : G <:+ D) : S.regL G ⊆ S.regL D := by
  obtain ⟨F, rfl⟩ := s
  induction F with
  | nil => exact List.Subset.refl _
  | cons _ _ ih => exact List.subset_append_of_subset_right _ ih
/-- true pairs of an extracted table are logged at or before the last step -/
theorem gates_upto (k : S.Keys D) (h : Free S.EvLast D) {u o W z v} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (az : S.At D u (S.len u.id) z) (m : (z, v) ∈ D) (t : S.Opened (get D) u.id (S.Lam u.id W)) :
    S.Opened (get ((z, v) :: older D z)) u.id (S.Lam u.id W) := by
  have h1 := freeClash (freeLast h)
  have s := older_cons (h.get m)
  obtain ⟨r, x, c, -, e2, tb', -, P⟩ := read_tr k (freeLast h) a
  cases tb.symm.trans tb'
  have en : S.endTab (older D z) (z, v) = some (u.id, S.Ext r) := by
    obtain ⟨l, g, -⟩ := P
    generalize o.1 = y at c
    cases c with
    | nil => cases l
    | @cons r p μ w c hz =>
      obtain ⟨z', z1, z2⟩ := hz
      have := At.of h c (e2 ▸ List.suffix_rfl) z1 z2
      rw [Nat.succ.inj l] at this
      cases az.uniq this
      cases (h.get m).symm.trans (h.get z1)
      have A := agree_at h1 m z2
      simp only [endTab, z2, ← A.sideP _ _ _ _ fun _ => .inr, ← A.chn (A.sideP _) fun j e => .inr (.inl ⟨j, e, rfl⟩), c.chn h1,
        Option.map_some]
      obtain ⟨ρ, g1, g2⟩ := Option.map_eq_some_iff.1 g
      have : (List.map (·.1) r).getLastD μ = ρ.1 := by
        have := congrArg (Option.map (·.1)) g1
        rw [← List.getLast?_map, List.map_cons, List.getLast?_cons] at this
        simpa using this
      rw [this, g2]
  cases l : (S.pairs u.id (S.Lam u.id (S.Ext r))).find? fun q => get ((z, v) :: older D z) q.1 = none with
  | none =>
    intro q hq
    obtain ⟨w, a, b⟩ := t q hq
    obtain ⟨w', e⟩ := Option.ne_none_iff_exists'.1 (by simpa using List.find?_eq_none.1 l q hq)
    cases (h.get_mono s _ _ e).symm.trans a
    exact ⟨_, e, b⟩
  | some q =>
    obtain ⟨w, a, b⟩ := t q (List.mem_of_find?_eq_some l)
    have n := get_none (by simpa using List.find?_some l) w
    rcases h.tri (get_mem a) m with e | e | e
    · exact (n (e ▸ List.mem_cons_self)).elim
    · exact (n (List.mem_cons_of_mem _ e)).elim
    · refine (h.at (get_mem a) (.inr ⟨q, regL_suf (G := (z, v) :: older D z) ?_ (by simp [regL, en, l]), rfl, b⟩)).elim
      rw [h.older_eq (older_suffix D q.1) e]
      exact older_cons ((h.suffix (older_suffix D q.1)).get e)
theorem Ch.names (h : Free S.Clash G) {d t g x} (c : S.Ch G (.inr d) (fun _ _ _ => ()) t g) (m : x ∈ S.named d (t.map (·.1))) :
    ∃ n p y v, S.Has G (.step (.inr d) n p y) v ∧
      S.Arm (S.find G) (.step (.inr d) n p y) (.step (.inl (S.dom x.1 x.2.1)) (S.len x.1), x.2.2) := by
  induction c with
  | nil => cases m
  | cons c a ih =>
    rcases List.mem_append.1 m with m | m
    · exact ih m
    · exact ⟨_, _, _, _, a, .inr (.inl ⟨x, by simpa [c.pm h] using m, rfl⟩)⟩
theorem stepL (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u o W x} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (hx : run (get D) (S.stm S.reg u.id u.rk u.root u.acc) = some x) (va : S.valid ⟨u.id, u.rk, x⟩ W)
    (t : S.Opened (get D) u.id (S.Lam u.id W)) :
    (∀ l, (∀ c ∈ (S.frame u.id W).kids, ∃ r ∈ l, r.Is c) → S.Lk (get D) l → S.Lk (get D) (⟨S.nm u o, u.id, u.rk, u.root, W⟩ :: l)) ∧
    ∀ c ∈ (S.frame u.id W).kids, (∃ r, S.Semi D c r) ∧
      ∀ y z, S.At D c (S.len c.id) y → S.At D u (S.len u.id) z → S.size (older D y) < S.size (older D z) := by
  have h1 := freeClash (freeLast h)
  obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl a.1 le_rfl
  obtain ⟨_, _, _, v, -, -, -, m, pz⟩ := az.ch k
  have s := older_cons (h.get m)
  have up := h.get_mono s
  obtain ⟨-, c2, c3, out, ho, c5⟩ := core H k (freeLast h) s a hx va (gates_upto k h a tb az m t)
  refine ⟨fun l p q => ⟨⟨⟨x, va⟩, t, ho.allow, fun c m => (ho.kid c m).1, run_mono up c3⟩, p, q⟩,
    fun c mc => ⟨⟨_, (c5 c mc).1⟩, fun y z' ay az' => ?_⟩⟩
  cases az.uniq az'
  obtain ⟨y', ay'⟩ := ver_at k h s (c5 c mc).2 le_rfl
  cases ay.uniq (ay'.mono up)
  obtain ⟨_, _, _, w, -, -, -, my, py⟩ := ay'.ch k
  refine size_older h1 ((List.mem_cons.1 my).resolve_left fun e => ?_) py
  cases e
  have nl : S.leaf u.id = false := by
    cases l : S.leaf u.id with
    | false => rfl
    | true => rw [ho.leaf l] at mc; cases mc
  obtain ⟨p1, p2⟩ := az.last k a.1
  obtain ⟨q1, q2⟩ := ay.last k (c5 c mc).1.1
  have e := (same k h1 (c5 c mc).1.1 a.1 (Prod.ext (q1.symm.trans p1) (Option.some.inj (q2.symm.trans p2)))).1
  have mk : c ∈ (S.frame u.id W).kids.filter fun c => !S.leaf c.id := by simp [mc, e, nl]
  have f := ho.fold (List.ne_nil_of_mem mk)
  simp only [fold, (c2.2 nl).1, run_bind_some, run_test] at f
  obtain ⟨κ, f0, r, f1, -, -, f3, -⟩ := f
  cases (run_mono up f0).symm.trans (k.key _)
  obtain ⟨τ, ch, -, e2⟩ := chain_ch k (fun _ _ _ => ()) f1
  have g := h1.suffix s
  obtain ⟨n, p, μ, w, ⟨φ, f4, f5⟩, ar⟩ := ch.names g (x := (c.id, c.rk, (out c).1)) (by rw [e2, f3]; exact List.mem_map_of_mem mk)
  rw [h.get m] at q2
  have := named_older g f4 f5 List.mem_cons_self py (by rw [Option.some.inj q2]; exact ar)
  have ne : z ≠ φ := fun e => by rw [e, f5] at pz; cases pz
  simp only [older, ne, ite_false] at this
  exact get_none g.1 v ((older_suffix _ _).subset this)
theorem AccL.step (H : S.SoundL) (k : S.Keys D) (h : Free S.EvLast D) {u} (a : S.AccL D u) : ∃ o W,
    run (get D) (S.ver S.reg u) = some o ∧ S.tab D u = some W ∧
    (∀ l, (∀ c ∈ (S.frame u.id W).kids, ∃ r ∈ l, r.Is c) → S.Lk (get D) l → S.Lk (get D) (⟨S.nm u o, u.id, u.rk, u.root, W⟩ :: l)) ∧
    (∀ c ∈ (S.frame u.id W).kids, S.AccL D c ∧
      ∀ y z, S.At D c (S.len c.id) y → S.At D u (S.len u.id) z → S.size (older D y) < S.size (older D z)) ∧
    S.Opened (get D) u.id (S.Lam u.id W) := by
  obtain ⟨⟨o, a⟩, X, xu, cl⟩ := a
  obtain ⟨t, x, -, -, -, tb, hx, P⟩ := read_tr k (freeLast h) a
  have va := H.HProof _ _ _ _ _ P
  obtain ⟨op, ks⟩ := cl u xu _ tb ⟨x, va⟩
  obtain ⟨s1, s2⟩ := stepL H.toBase k h a tb hx va op
  exact ⟨o, _, a.1, tb, s1, fun c m => ⟨⟨(s2 c m).1, X, ks c m, cl⟩, (s2 c m).2⟩, op⟩
theorem graphL (H : S.SoundL) (k : S.Keys D) (h : Free S.EvLast D) {us n} (a : ∀ u ∈ us, S.AccL D u) (le : S.size D ≤ n) :
    S.Graph (get D) us (S.gr D n us) ∧ (S.gr D n us).length ≤ S.size D :=
  Desc.graph k (freeClash (freeLast h)) (fun _ a => let ⟨o, W, a, b, c, d, _⟩ := a.step H k h; ⟨o, W, a, b, c, d⟩) a le
theorem junfL (H : S.SoundL) (k : S.Keys D) (h : Free S.EvLast D) (O : T.C → T.V) (o : ∀ p ∈ D, O p.1 = p.2) (w₀ : T.W) {u}
    (a : S.AccL D u) : JUnf (fun i w e => e.2 = O e.1 ∧ ∃ q ∈ S.pairs i (S.Lam i w), q.1 = e.1)
      (fun i w => ∀ q ∈ S.pairs i (S.Lam i w), S.ok q.2 (O q.1)) (fun i w => (S.frame i w).kids) (·.id) (· ∈ D)
      (fun n => (S.tab D n).getD w₀) u.id ((S.tab D u).getD w₀) := by
  obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl a.1.choose_spec.1 le_rfl
  induction e : S.size (older D z) using Nat.strong_induction_on generalizing u z with
  | _ n ih =>
    obtain ⟨_, W, -, tb, -, ks, op⟩ := a.step H k h
    rw [tb]
    have g : ∀ q ∈ S.pairs u.id (S.Lam u.id W), (q.1, O q.1) ∈ D ∧ S.ok q.2 (O q.1) := fun q m => by
      obtain ⟨v, a, c⟩ := op q m
      rw [o _ (get_mem a)]; exact ⟨get_mem a, c⟩
    refine .mk ⟨?_, fun q m => (g q m).2⟩ fun c m => ?_
    · rintro ⟨c, v⟩ ⟨e, q, m, rfl⟩
      exact (show v = _ from e) ▸ (g q m).1
    · obtain ⟨y, ay⟩ := ver_at k h List.suffix_rfl (ks c m).1.1.choose_spec.1 le_rfl
      exact ih _ (e ▸ (ks c m).2 y z ay az) (ks c m).1 y ay rfl
theorem regL_le : (S.regL D).length ≤ S.size D := by
  induction D with
  | nil => exact le_rfl
  | cons p D ih =>
    simp only [regL, List.length_append, size, List.countP_cons] at ih ⊢
    cases e : S.parse p.1 with
    | none => simp only [endTab, e, Option.bind_none, Option.toList_none, List.length_nil]; omega
    | some x =>
      rw [if_pos (by simpa [cls_parse e] using cls_free x), add_comm]
      exact add_le_add ih (Option.length_toList_le)
variable [Fintype T.V] [Nonempty T.V] {α : Type} {P : P T α} {p : ℝ} {Q : ℕ}
theorem rowLast (p0 : 0 ≤ p) (ok : ∀ x, dens (S.ok x) ≤ p) (f : Free S.LastPair D0) : pr P D0 (S.Hits S.LastPair Q) ≤ Q * p := by
  have z : ∀ (D : L T) (l : List (T.C × T.Tst)), ∀ x ∈ l.map fun y => if get D y.1 = none then 0 else p, 0 ≤ x ∧ x ≤ p := by
    intro D l x m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> simp [p0]
  refine row (fun D => ((S.regL D).map fun y => if get D y.1 = none then 0 else p).sum) (fun D c v g => ?_)
    (fun D h => ⟨List.sum_nonneg fun x m => (z D _ x m).1, ?_⟩) f
  · have h := dens_list (S.regL D) (fun y w => y.1 = c ∧ S.ok y.2 w) (fun y => if y.1 = c then p else 0) fun y _ => by
        split_ifs with e
        exacts [(dens_mono fun _ a => a.2).trans (ok _), (dens_false fun _ a => e a.1).le]
    refine (add_le_add le_rfl h).trans ?_
    simp only [regL, List.map_append, List.sum_append]
    rw [← List.sum_map_add]
    refine le_add_of_nonneg_of_le (List.sum_nonneg fun x m => (z _ _ x m).1) (List.sum_le_sum fun y _ => ?_)
    by_cases e : c = y.1
    · simp [get, ← e, g]
    · simp [get, e, Ne.symm e]
  · refine (List.sum_le_card_nsmul _ p fun x m => (z D _ x m).2).trans ?_
    rw [List.length_map, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast regL_le.trans h) p0
variable {J : Type} [Fintype J] {fam : T.PD → J} {εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
theorem eventLast_le (R : S.RareRows fam p ε t εf a) (f : Free S.EvLast D0) (s : S.Upto S.EvLast P D0 Q) :
    pr P D0 (fun E => ¬ Free S.EvLast E) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun r E e n => (first_event n).imp fun D a => ⟨a.1, s r E e D a.1 a.2.1, a.2.2⟩).trans
    (shows_or (fun _ _ _ => Iff.rfl) f (fun f => budget_bound R P f Q) (rowLast ((dens_nonneg _).trans (R.dg S.zero)) R.ok))
end LazyTwins.Sys
