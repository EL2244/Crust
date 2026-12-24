import LedgerRules.KeptRowsDelegOrder
import LedgerRules.EitherOrderSync
/-! The recursive design with kept rows: games sync and syncList. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.SlotDutyGames
open Safe List
open Safe.X (Ext coreX extBE cl_ek cl_cw cl_t1 cl_pool cl_at mem_own un_at ite')
open ProfileNodeGames (sQ poolQ cwQ chainsQ extraQ dutyE packP_le runSteps_kn)
variable [SvOrd] {W : Type} [DecidableEq W] {E : Env W}
variable {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {nr : Nat} {full : Bool} {N : Slot o P Hs} {D : List (Safe.Call W)} {G Q : W → Prop} {mde : Mode}
  {w v : World (cB o P em Hs low nr full)} {Gh : Ghost (cB o P em Hs low nr full)} {n : Node (cB o P em Hs low nr full)} {t : Nat}
variable (o) in
def hitsE (y : Nat × W) : FactK W × WitE W → Bool | (.k f, _) => hits o y (f, .d) | _ => false
abbrev Item' (n : Node (cB o P em Hs low nr full)) (i : Nat) (l : List W) : Prop := Step.own (.d i l) .d ∈ (ar n).store o P Hs
/-- for each word asked, if the store holds an item, one is known -/
def Read (Q : W → Prop) (n : Node (cB o P em Hs low nr full)) (q : List (Nat × W)) : Prop :=
  ∀ y ∈ q, ∀ s, s = oy o y.1 → (∃ l, Item' n y.1 l ∧ Hit s l y.2) → ∃ l, Item' n y.1 l ∧ Hit s l y.2 ∧ AllQ Q l
abbrev askOf (E : Env W) (n : Node (cB o P em Hs low nr full)) (a : Acct) (m : Note W) (mode lo hi : Nat) (birth : Bool) : List (Nat × W) :=
  wants o P Hs (kOfA o E a) m ((ar n).born P (m.cm o)) { lo, hi, mode, birth } fun _ => zero o
theorem mem_ask {a m mode lo hi birth y} : y ∈ askOf E n a m mode lo hi birth ↔ (birth = true ∧ y = (3 * (ar n).born P (m.cm o), m.cm o)) ∨
    (∃ j, lo ≤ j ∧ j < hi ∧ y = (3 * j + 2, zero o)) ∨ ∃ j ∈ Hs.asks (if birth then lo else lo + 2 - Hs.kept) hi,
      y = (3 * j + 1, Hs.Nf (val o) ((kOfA o E a).mkk o P m) (.ofNat j)) := by
  simp only [askOf, wants, ite_true, range_zero, map_nil, append_nil, flatMap_singleton, mem_append, mem_map, mem_range'_1,
    mem_ite_nil_right, mem_singleton, or_assoc, eq_comm (a := y)]
  exact or_congr_right (or_congr_left (exists_congr fun j => by rw [← and_assoc]; exact and_congr_left fun _ => by omega))
theorem Read.parts (ho : Gap.Ord o.lt) {a m mode lo hi birth} (r : Read Q n (askOf E n a m mode lo hi birth))
    (nz : zero o ∉ (ar n).leaves.flatten) (le : hi ≤ P.x (ar n).views.length) :
    (birth = true → m.cm o ∈ (ar n).leaves.flatten → ∀ p, (ar n).find o P (ar n).views.length (m.cm o) = some p → PathQ Q p) ∧
    (∀ j, lo ≤ j → j < hi → Q (epRoot o P (ar n).views j) ∧ AllQ Q (Hs.pub o (ar n).views j)) ∧
    ∀ j ∈ Hs.asks (if birth then lo else lo + 2 - Hs.kept) hi, GotS o Hs Q (ar n).views ((kOfA o E a).mkk o P m) j := by
  refine ⟨fun b mx p f => ?_, fun j x y => ?_, fun j mj ⟨l, ml, h⟩ => ?_⟩
  · obtain ⟨l, ml, ⟨x, _, _, e, h⟩, k⟩ := r _ (mem_ask.2 (.inl ⟨b, rfl⟩)) o oy0
      ⟨_, mem_store.2 ⟨_, _, rfl, .inl ⟨_, mx, p, f, rfl, rfl⟩⟩, _, _, _, rfl, .inl ⟨rfl, fun e => nz (e ▸ mx)⟩⟩
    obtain ⟨_, _, q, ⟨_, mx', p', f', _, rfl⟩ | ⟨_, _, u⟩ | ⟨_, _, u, _⟩⟩ := mem_store.1 ml <;> cases q
    · cases e
      have z : x ≠ zero o := fun e => nz (e ▸ mx')
      obtain rfl : x = m.cm o := h.elim (·.1) fun h => by
        simp only [inGap, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, z, false_or] at h
        exact absurd h.2 (by rw [ho.asy h.1]; nofun)
      cases f.symm.trans f'
      exact forall_mem_map.1 fun y q => k y (.tail _ (.tail _ q))
    · omega
    · omega
  · obtain ⟨l, ml, _, k⟩ := r _ (mem_ask.2 (.inr (.inl ⟨j, x, y, rfl⟩))) o oy2
      ⟨_, mem_store.2 ⟨_, _, rfl, .inr (.inr ⟨j, by omega, rfl, rfl⟩)⟩, _, _, _, rfl, .inr (by simp [inGap])⟩
    obtain ⟨_, _, q, ⟨_, _, _, _, u, _⟩ | ⟨_, _, u⟩ | ⟨j', _, u, rfl⟩⟩ := mem_store.1 ml <;> cases q
    · omega
    · omega
    · obtain rfl : j = j' := by omega
      exact forall_mem_cons.1 fun y q => k y (.tail _ (.tail _ q))
  · obtain ⟨l, ml, h, k⟩ := r _ (mem_ask.2 (.inr (.inr ⟨j, mj, rfl⟩))) _ oy1 ⟨l, mem_store.2 ⟨_, _, rfl, .inr (.inl ⟨j, ml, rfl⟩)⟩, h⟩
    obtain ⟨_, _, q, ⟨_, _, _, _, u, _⟩ | ⟨j', s, u⟩ | ⟨_, _, u, _⟩⟩ := mem_store.1 ml <;> cases q
    · omega
    · obtain rfl : j = j' := by omega
      exact ⟨l, s, h, k⟩
    · omega
variable (k : Knows o E G) (pl : PubLaw o P Hs) (hP : P.Ok) (law : Sound o P Hs) (ek : EnvOk o E)
section
variable (g : ∀ b ∈ n.chain, DQ G ((cB o P em Hs low nr full).docBlk b))
include k pl hP law ek g
theorem served_ok (u : Lst W) (τ) {q} (hq : q = u.reads ++ u.items o) (hr : ∀ y ∈ u.reads, o = oy o y.1) : (served E v n u τ).length ≤ q.length ∧
    (∀ x ∈ served E v n u τ, ∃ y ∈ q, ∃ l, x = (.k (.d y.1 l), .k .d) ∧ Item' n y.1 l ∧ AllQ G l) ∧
    ∀ y ∈ q, ∀ s, s = oy o y.1 → (∃ l, Item' n y.1 l ∧ Hit s l y.2) → ∃ l, Item' n y.1 l ∧ Hit s l y.2 ∧ (.k (.d y.1 l), .k .d) ∈ served E v n u τ := by
  subst hq
  have A := archOk hP law (ch n)
  obtain ⟨db, e, mem⟩ := runSteps_free (E := E) (w := v) (st := ((ar n).store o P Hs).map liftK) [] (forall_mem_map.2 fun y m =>
    let ⟨_, _, e, _⟩ := mem_store.1 m; ⟨_, _, congrArg liftK e, rfl⟩)
  obtain ⟨(sb : List (FactK W × WitE W)), e2, mem2⟩ := runSteps_free (E := E) (w := v) (st := ((cB o P em Hs low nr full).serve n.chain u (E.coin τ)).1) [] (forall_mem_map.2 fun y m =>
    let ⟨_, _, e, _⟩ := mem_store.1 (Safe.X.serve_sub (em := em) (low := low) (co := fun _ => zero o) m); ⟨_, _, congrArg liftK e, rfl⟩)
  have s : served E v n u τ = (sb ++ u.reads.filterMap fun y => db.find? (hitsE o y) : List (FactK W × WitE W)) := by
    have l : u.reads.length ≤ ((cB o P em Hs low nr full).docAsk u).size := by
      refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_add_right _ _))
      show _ ≤ (Doc.list _).size
      rw [size_list]; exact Nat.le_trans (by simp) (len_le_sum _ _ fun _ => Nat.le_max_left ..)
    unfold served
    dsimp only
    suffices kn : ∀ y ∈ (cB o P em Hs low nr full).store n.chain, _ by
      rw [runSteps_known (st := (cB o P em Hs low nr full).store n.chain) (Subset.refl _) e kn,
        runSteps_known (Subset.refl _) e2 fun y m => kn y (Safe.X.serve_subB (low := low) (co := fun _ => zero o) m), ek.lt]
      exact congrArg (List.append sb) ((congrArg (filterMap _) (take_of_length_le l)).trans (congrArg (filterMap · u.reads) (funext fun y => congrArg (find? · db)
        (funext fun x => by rcases x with ⟨_ | _ | _ | _, _⟩ <;> rfl))))
    refine forall_mem_map.2 fun y m => ?_
    · obtain ⟨_, _, rfl, _⟩ := mem_store.1 m
      refine ⟨_, _, rfl, rfl, can_gen fun K hK => cl_ek.2 ?_⟩
      have a := archQ (o := o) (P := P) (Hs := Hs) (chK fun b m => k.dq (K := K) (g b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨b, m, q⟩)))
      obtain ⟨i, l, e, h⟩ := A.storeQ (k.cl K) pl a.1 a.2 _ m
      cases e
      exact dq_tup.2 (forall_mem_cons.2 ⟨dq_n, forall_mem_singleton.2 (dq_ws.2 h)⟩)
  have f : ∀ (y : Nat × W) x, db.find? (hitsE o y) = some x →
      ∃ l, x = (.k (.d y.1 l), .k .d) ∧ Item' n y.1 l ∧ Hit o l y.2 ∧ AllQ G l := fun y ⟨x1, x2⟩ e => by
    obtain ⟨_, m, q0⟩ := mem_map.1 (((mem _).1 (mem_of_find?_eq_some e)).resolve_right nofun)
    obtain ⟨i, l, q, h⟩ := A.storeQ k.good pl (archQ (chK g)).1 (archQ (chK g)).2 _ m
    cases q; cases q0
    obtain ⟨rfl, u⟩ := hit_iff.1 (show hits o y (.d i l, .d) = true from find?_some (p := hitsE o y) e)
    exact ⟨l, rfl, m, u, h⟩
  have f2 : ∀ (y : Nat × W) x, ((ar n).store o P Hs).find? (answers (oy o y.1) y) = some x →
      ∃ l, x = .own (.d y.1 l) .d ∧ Item' n y.1 l ∧ Hit (oy o y.1) l y.2 ∧ AllQ G l := fun y x e => by
    have m := mem_of_find?_eq_some e
    obtain ⟨i, l, rfl, h⟩ := A.storeQ k.good pl (archQ (chK g)).1 (archQ (chK g)).2 _ m
    obtain ⟨rfl, u⟩ := (hit_iff (u := .d)).1 (find?_some e :)
    exact ⟨l, rfl, m, u, h⟩
  rw [s]
  refine ⟨?_, forall_mem_append.2 ⟨fun x m => ?_, fun x m => ?_⟩, forall_mem_append.2 ⟨fun y m s es ⟨l, ml, h⟩ => ?_, fun y m s es ⟨l, ml, h⟩ => ?_⟩⟩
  · erw [length_append, length_append, runSteps_len e2, Nat.add_comm]
    exact Nat.add_le_add (length_filterMap_le ..) (Nat.le_trans (Nat.le_of_eq (length_map _)) (length_filterMap_le ..))
  · obtain ⟨_, m1, q0⟩ := mem_map.1 (((mem2 _).1 m).resolve_right nofun)
    obtain ⟨y, my, e⟩ := mem_filterMap.1 m1
    obtain ⟨l, a, b, _, d⟩ := f2 y _ e
    obtain ⟨x1, x2⟩ := x
    cases a; cases q0
    exact ⟨y, mem_append_right _ my, l, rfl, b, d⟩
  · obtain ⟨y, my, e⟩ := mem_filterMap.1 m
    obtain ⟨l, a, b, _, d⟩ := f y x e
    exact ⟨y, mem_append_left _ my, l, a, b, d⟩
  · rw [es, ← hr y m] at h ⊢
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := hitsE o y)).2 ⟨(.k (.d y.1 l), .k .d), (mem _).2 (.inl (mem_map_of_mem ml)), hit_iff.2 ⟨rfl, h⟩⟩)
    obtain ⟨l, rfl, b, c, _⟩ := f y x e
    exact ⟨l, b, c, mem_append_right _ (mem_filterMap.2 ⟨y, m, e⟩)⟩
  · subst es
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((find?_isSome (p := answers (oy o y.1) y)).2 ⟨_, ml, (hit_iff (u := .d)).2 ⟨rfl, h⟩⟩)
    obtain ⟨l, rfl, b, c, _⟩ := f2 y x e
    exact ⟨l, b, c, mem_append_left _ ((mem2 (_, _)).2 (.inl (mem_map.2 ⟨.own (.d y.1 l) .d, mem_filterMap.2 ⟨y, m, e⟩, rfl⟩)))⟩
/-- a session is short, asked from the note and the keys, and answers what it asks -/
theorem session_ok (sl : SyncLawS o P Hs) (hd : P.dI ≤ 3 * P.dH + 10 ∧ 2 ≤ P.lgE) (i : Inv E v Gh) (hn : v.nodes[t]? = some n)
    (ln : (ar n).views.length = n.chain.length) {a} {m : Note W} (cr : credited v n a m = true) {d} (dd : d ≤ disksOf v a.1) (gm : DQ G (dNote m))
    {lo hi} (lh : lo < hi) (le : hi ≤ P.x n.chain.length) (b : (ar n).born P (m.cm o) < hi) (mode birth) (md : mode = 0 := by rfl) :
    ∃ v' tb, session E v a m mode lo hi birth t d = some (v', disksOf v a.1 + 2) ∧ Inv E v' Gh ∧
      Sess v v' a.1 ((), tb ++ (diskOf v a.1 d).2) ∧ (∀ x ∈ tb, DQ G (dFK x.1)) ∧
      ∀ Q, (∀ x ∈ tb, DQ Q (dFK x.1)) → Read Q n (askOf E n a m mode lo hi birth) := by
  have A := archOk hP law (ch n)
  subst md; let mode := 0
  let J := Hs.asks (if birth then lo else lo + 2 - Hs.kept) hi
  let u : Lst W := ⟨if birth then [(3 * (ar n).born P (m.cm o), m.cm o)] else [], lo, hi, [J.map fun j => (3 * j + 1, Hs.Nf (val o) ((kOfA o E a).mkk o P m) (.ofNat j))]⟩
  have hq : askOf E n a m mode lo hi birth = u.reads ++ u.items o := by simp [askOf, wants, Lst.items, Lst.sent, Doc.sortOn, u, J]
  obtain ⟨s1, s2, s3⟩ := served_ok (v := v) k pl hP law ek g u (v.t + 1) hq fun y my => by
    cases mem_singleton.1 (mem_ite_nil_right.1 my).2; exact oy0
  have sm := (A.small hP (Nat.le_of_eq ln.symm)).2
  have ix : ∀ y ∈ askOf E n a m mode lo hi birth, y.1 < 3 * hi := fun y my => by
    rcases mem_ask.1 my with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨j, mj, rfl⟩
    · omega
    · omega
    · have := (sl.asks _ _).2 j mj; omega
  have ql : (askOf E n a m mode lo hi birth).length ≤ 2 * (1 + hi - lo) := by
    have := (sl.asks (if birth then lo else lo + 2 - Hs.kept) hi).1; have := sl.kept
    cases birth <;> simp [askOf, wants] at * <;> omega
  refine (session_of (mode := mode) (lo := lo) (hi := hi) (birth := birth) (q := u)
    (dk := ()) i hn cr dd rfl (can_gen fun K hK => dq_lst hq fun y my => ?_) (by omega) (by cases birth <;> rfl) ?_ ?_).elim
    fun v' ⟨e1, e2, e3⟩ => ⟨v', _, e1, e2, e3, fun x m => let ⟨_, _, _, e, _, h⟩ := s2 x m
      e ▸ cl_ek.2 (dq_tup.2 (forall_mem_cons.2 ⟨dq_n, forall_mem_singleton.2 (dq_ws.2 h)⟩)), fun Q h y my s e x => let ⟨l, a, b, c⟩ := s3 y my s e x
      ⟨l, a, b, dq_ws.1 (dq_tup.1 (cl_ek.1 (h _ c)) _ (.tail _ (.head _)))⟩⟩
  · have c := k.cl K
    have nt := k.dq (K := K) gm fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    have ks := fun x (q : x ∈ ((cB o P em Hs low nr full).docPK (kOfA o E a)).words) =>
      k.mem K x (hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    obtain ⟨k1, k2, k3, _⟩ := k.keys a.1 a.2
    rcases mem_ask.1 my with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ | ⟨j, mj, rfl⟩
    · exact c.cm nt
    · exact c.zero
    · exact pl.nf c _ (c.mkOf (ks _ (.tail _ (.tail _ (.head _))) k3) (c.h2 (ks _ (.head _) k1) (ks _ (.tail _ (.head _)) k2))
        (dq_note.1 nt).2.2 (dq_note.1 nt).2.1)
  · refine Nat.le_trans (size_lst (o := o) (show lo < _ by omega) (show hi < _ by omega) rfl fun y my => ?_) ?_
    · have := ix y (hq ▸ my); omega
    · rw [← hq]; show _ ≤ 4 * P.dH + 16 + 8 * (hi - lo); omega
  · refine Nat.le_trans (sum_le _ _ (4 * P.dH + 17) fun x m => ?_) ?_
    · obtain ⟨y, my, l, rfl, h, _⟩ := s2 x m
      have := ix y my
      have : l.length ≤ 4 * P.dH + 14 := by
        obtain ⟨_, _, q, ⟨_, _, _, f, _, rfl⟩ | ⟨_, u, _⟩ | ⟨j, _, _, rfl⟩⟩ := mem_store.1 h <;> cases q
        · obtain ⟨_, _, _, _, rfl⟩ := A.find_eq f; simp; omega
        · exact (sl.len A.spec.run).1 _ u
        · have := (sl.len (vs := (ar n).views) A.spec.run).2 j; simp; omega
      show 1 + (max 1 (max 1 (Doc.n _ : Doc W).size + (max 1 (Doc.n _ : Doc W).size + (max 1 (Doc.ws l).size + 0))) + 0) ≤ _
      rw [size_nat (by omega), size_nat (by omega), size_ws]; omega
    · have := P.x_lo n.chain.length; have := Nat.le_mul_of_pos_left P.E (show 0 < P.x n.chain.length by omega)
      have : 2 ^ 2 ≤ P.E := Nat.pow_le_pow_right (by omega) hd.2
      have S := Nat.le_trans (show 2 ^ 2 ≤ _ by omega)
        (len_le_sum n.chain (fun b => 1 + ((cB o P em Hs low nr full).docBlk b).size) fun _ => Nat.le_add_right ..)
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans s1 ql)) (Nat.mul_assoc .. ▸ Nat.mul_le_mul_right _ (Nat.le_trans ?_
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) S))).2 S) 1))))
      show _ ≤ (4 * P.dH + 16) * 3; omega
end
variable (o P Hs) in
/-- the path of leaf x and the rows of key mk can be written from ws and the recent blocks -/
def Feeds (n : Node (cB o P em Hs low nr full)) (ws : List W) (x mk : W) : Prop := ∀ {Q}, Closed o Q → AllQ Q ws → Q mk →
  AllQ Q (dSt Hs.doc (ar n).st).words → (∀ l ∈ (ar n).leaves.drop (P.x (ar n).views.length * P.E), AllQ Q l) →
  ∀ p, (ar n).find o P (ar n).views.length x = some p → PathQ Q p ∧
    ∀ ps rows, (∀ y ∈ ps, y.1 = true → y.2 = (mk, birth o P p)) → Hs.build o (ar n).views ps = some rows → RowsQ Q rows
omit hP law in
include k pl ek in
theorem sweptK (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (law : Law o P Hs) (d : Decl law (nfIn N D)) (vp : VirtPub o P) (kp : 2 ≤ Hs.kept) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63)
    (c : Cx o P D) (A : NodeAt N D n) (g : ∀ b ∈ n.chain, DQ G ((cB o P em Hs low nr full).docBlk b)) (room : n.chain.length + 2 < 2 ^ P.dH)
    (cap : P.x n.chain.length ≤ Hs.cap) (i : Inv E v Gh) (hn : v.nodes[t]? = some n) {a} {m : Note W} (ac : a ∈ E.accts)
    (cr : credited v n a m = true) {dk} (dd : dk ≤ disksOf v a.1) (gm : DQ G (dNote m)) (pk : m.pk = (kOfA o E a).pk o P)
    (fl : ∃ l ∈ (ar n).leaves.take n.chain.length, m.cm o ∈ l) (ns : ¬ spentAt n m) (k2 : sweepC E v N.sc n a m ⊆ D)
    {ws} (gw : AllQ G ws) (F : Feeds o P Hs n ws (m.cm o) ((kOfA o E a).mkk o P m)) : sweep E v a m t dk (some ws) = true := by
  have hP := c.ok
  have R := archOk hP N.toSound (ch n)
  obtain ⟨k2, k3⟩ := append_subset.1 k2
  obtain ⟨l, ml, gl⟩ := fl
  have ok := (R.accept_iff hP A.guard (A.len.symm ▸ k2)).2 ⟨pk, ⟨l, mem_of_mem_take ml, gl⟩, ns⟩
  have sm := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2
  have dv := Nat.div_le_self (n.chain.length - 1) P.E
  have ln : (ch n).length = n.chain.length := L.len _
  have hx : ((ch n).length - 1) / P.E + P.win.toNat + 1 < 2 ^ 64 := by rw [ln]; omega
  obtain ⟨p0, p, all, f, p1, p2, B⟩ := sweep_built (low := low) (E := E) (p := a.1) (ch := ch n) (dk := ())
    (co := fun i => E.coin v.t (2 * i)) (q := sweepReq (c := cB o P em Hs low nr full) E a m) hP rfl rfl rfl rfl rfl rfl ok
    (A.guard.rng (append_subset.1 k2).1 (mem_of_mem_take ml) gl) hN hx
  obtain ⟨ss, dv, sg⟩ := pressed L hP ek B ⟨_, ac, rfl⟩
  obtain ⟨all', f', B'⟩ := part_built hP p1 (fun z m => by cases mem_singleton.1 m; exact pk) (.inr ⟨_, _, p2⟩)
  rw [ln] at B'
  obtain ⟨kk, z, cl, tb, st, pr, et, ft, hd, mv⟩ := goes L (w := v.signed a.1 _ ss) (dp := 0) (fee := 0) law d c A (by omega) cap B'
    (fun _ m => k3 (mem_flatMap.2 ⟨_, Option.mem_toList.2 p1, mem_flatMap.2 ⟨_, Option.mem_toList.2 p2, m⟩⟩))
    (fun z m => by cases mem_singleton.1 m; exact ⟨pk, ⟨l, ml, gl⟩, ns⟩) (.inl rfl) (.inl rfl) (law.tip _)
    (.inr (Nat.le_trans (Nat.div_le_div_right (Nat.sub_le _ _)) (Nat.le_add_right _ _))) (Nat.le_refl _)
    (Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (sg nofun)))) (by
      have : all.length ≤ 1 := B.size.1
      have := B.ok.n.2.1; have := hP.C.1
      rw [(L.few p).1 (by rw [B.ok.len, show all.length = 1 by omega]; simp [Par.cells, *])]; nofun) (diskOf v a.1 dk) (E.coin (v.t + 3))
  refine (sweep_iff i hn ac cr dd).2 ⟨ok, p0, (), (), p, _, ss, kk, cl, tb, st, p1, p2, dv, pr,
    ft _ _ ?_ ?_, fun _ e => ?_, z, et.symm ▸ .head _, perm_singleton.1 mv, congrArg Head.pub hd⟩
  · rw [hd]; simp [extOk, sweepReq]
  · exact all_eq_true.2 fun _ m => by cases mem_singleton.1 m; rw [hd]; simp [sweepReq]
  cases e
  intro K
  have q := k.cl K
  obtain ⟨s1, s6⟩ := append_subset.1 (Subset.refl K)
  obtain ⟨s1, s4⟩ := append_subset.1 (append_subset.1 s1).1
  obtain ⟨s1, s3⟩ := append_subset.1 s1
  obtain ⟨s1, s2⟩ := append_subset.1 s1
  obtain ⟨s2, s5⟩ := append_subset.1 s2
  have nt := k.dq gm s3
  obtain ⟨k1, k2, k3, k4⟩ := k.keys a.1 a.2
  have k1 := k.mem K _ (s4 (.head _)) k1; have k2 := k.mem K _ (s4 (.tail _ (.head _))) k2
  have k3 := k.mem K _ (s4 (.tail _ (.tail _ (.head _)))) k3; have k4 := k.mem K _ (s4 (.tail _ (.tail _ (.tail _ (.head _))))) k4
  have dp := joinQ q vp (partQ q vp p1 (k.mem K _ (s6 (mem_flatMap.2 ⟨_, .head _, mem_map_of_mem (mem_range.2 (by decide))⟩)) (k.atom.2.1 _ _))
    ⟨k1, k4⟩ (forall_mem_singleton.2 ⟨nt, k2⟩) nofun (q.h2 (q.u (q.h2 k1 k2)) (q.h1 k3)) nofun) p2
  have ky : ∀ j, Plan.Key p j → E.knows K (nkOf o E a.1 j) = true := fun j h => by
    obtain ⟨y, my, rfl⟩ := part_key p1 (.inr ⟨_, _, p2⟩) h; cases mem_singleton.1 my; exact k3
  have sq : AllQ (E.knows K · = true) (dSt Hs.doc (ar n).st).words :=
    k.dq (R.stQ k.good pl (archQ (chK g)).1 (archQ (chK g)).2) (by rw [A.st]; exact s2)
  have rc := A.chain.recentQ (m := P.x (ar n).views.length * P.E) (k := ((n.chain.length - 1) / P.E + 1 - Hs.kept) * P.E) (Q := (E.knows K · = true)) (fun b mb => by
    rw [ln, show ∀ k, (ch n).take k = (n.chain.take k).map (·.1) from fun _ => map_take.symm] at mb
    obtain ⟨b, m1, rfl⟩ := mem_map.1 mb
    exact blkS_K (Hs := Hs) (low := low) (dq_cons.1 (k.dq (g b (mem_of_mem_take m1)) fun x h => s5 (mem_flatMap.2 ⟨b, m1, h⟩))).1) (Nat.mul_le_mul_right _ (by
      have := Par.x_born hP (show n.chain.length - 1 < n.chain.length by cases h : n.chain.length; simp [h] at ml; omega)
      show (n.chain.length - 1) / P.E + 1 - Hs.kept ≤ _
      rw [A.len]; omega))
  have F := F q (fun x m => k.mem K x (s1 m) (gw x m)) (q.mkOf k3 (q.h2 k1 k2) (dq_note.1 nt).2.2 (dq_note.1 nt).2.1) sq rc
  obtain ⟨s0, _, t0, e0, r0, _⟩ := pr
  refine ⟨can_dq.2 dp, _, e0, Option.isSome_iff_exists.2 ⟨t0, runSteps_kn (subset_append_left ..) r0 fun s ms => ?_⟩⟩
  obtain ⟨_, e1, ey⟩ := Option.map_eq_some_iff.1 e0
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
  rcases mem_append.1 ((Perm.of_eq (congrArg (·.2.1) ey)).symm.subset ms) with ms | ms; rotate_left
  · obtain ⟨x, m2, ⟨_, _⟩, u', rfl⟩ := mem_own ms
    have g := (chainsQ q vp dp x m2).1
    · exact .inl ⟨_, _, rfl, can_dq.2 (g.2 _ u'), can_dq.2 (cl_at (cl_cw.1 g.1).1 (poolQ q g.1 _ (of_mem_zip u').1))⟩
  obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
  have e : prove o P Hs (ar n) (nkOf o E a.1) p [] 0 (ar n).views.length = some (y.1, y.2) := by rw [A.len, ← ln]; exact e
  obtain ⟨an, ws', ea, hw, _, st⟩ := prove_mem e
  have aq := (R.ancP q pl hP N.toSound sq rc ea (Nat.le_trans (P.x_lo _) (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..))) (N.tip _)).1
  have bq := bodyQ q pl vp hw dp ky (P.x an.n) 0
  obtain ⟨u, mu, j, _, _, rfl | rfl⟩ := st s (mem_filter.1 m1).1
  · refine .inl ⟨_, _, rfl, can_dq.2 (dq_tup.2 (forall_mem_singleton.2 ?_)), can_dq.2 (cl_ek.2 (q.vfact bq (q.word aq) j))⟩
    obtain ⟨pa, fa⟩ := Option.isSome_iff_exists.1 ((R.find hP ea (m.cm o)).2 ⟨l, A.len.symm ▸ ml, gl⟩)
    obtain ⟨j', ej⟩ := getElem?_of_mem mu
    obtain ⟨_, _, ex, rows, _, _, _, _, _, hh, eu⟩ := (B.ok.wits_inv hw).2 j' u ej
    have sp : ∀ t ∈ chunk P all j', t.1.sp = true → t.1.nt = m ∧ t.key o P p.au = (kOfA o E a).mkk o P m := fun t mt s => by
      obtain ⟨y, my, h⟩ := B.spend (chunk_sub P all j' mt) s; cases mem_singleton.1 my; exact h
    have np : PathQ (E.knows K · = true) (noPath o P) := fun _ m => eq_of_mem_replicate m ▸ q.zero
    refine vwQ q pl vp hw mu (((wits_mem hw u mu).2.2.2 q vp dp).2 ky) aq (fun y my _ _ => ?_) fun _ _ => ?_
    · rw [eu] at my
      rcases mem_append.1 my with my | my <;> obtain ⟨t, mt, rfl⟩ := mem_map.1 my
      · show PathQ _ (paOf o P _ t)
        unfold paOf fnd; split
        · rw [(sp t mt ‹_›).1, fa]; exact (F pa fa).1
        · exact np
      · exact np
    · rw [eu]
      refine (F pa fa).2 _ rows (fun y my s => ?_) (take_length ▸ hh)
      obtain ⟨t, mt, s, e⟩ := psOf_mem o P my s
      rw [e, (sp t mt s).1, (sp t mt s).2, fa]; rfl
  · cases (mem_filter.1 m1).2
omit k pl hP law ek
theorem node_leaf (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (c : Cx o P D) (i : Inv E w Gh) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) :
    zero o ∉ (ar n).leaves.flatten ∧ (∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o) ∧ ∀ {kk} {m : Note W}, openC o kk m ⊆ D →
      (∃ l ∈ (ar n).leaves, m.cm o ∈ l) → ∃ x ∈ n.exec, sv (c := cB o P em Hs low nr full) m ∈ x.made ∧ x.epoch = (ar n).born P (m.cm o) := by
  obtain ⟨_, h⟩ := i.node t n hn
  obtain ⟨Z, pl, H, e, cn⟩ := Safe.X.wch_ok (N := N) c L.like h (fun _ m => k1 (mem_append_left _ (mem_flatMap.2 ⟨n, h.mem, m⟩)))
    (Safe.X.wch_wd (Hon := fun _ => False) (Pr := fun _ _ => False) L.like c ⟨nofun, nofun⟩ (fun _ _ => nofun)
      (fun _ m => k1 (mem_append_right _ m)) h)
  obtain ⟨_, a2, a3⟩ := cn.arch
  simp only [Arch.born]
  rw [a2, a3]
  refine ⟨fun m => ?_, fun d m => let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz c ma e, fun {_ m} oc f => ?_⟩
  · obtain ⟨l, ml, m⟩ := mem_flatten.1 m
    obtain ⟨j, ej⟩ := getElem?_of_mem ml
    obtain ⟨z, mz, _, m⟩ := (H.leaf j l ej _).1 m
    have b := (H.body z mz).1
    rcases mem_append.1 m with m | m
    · obtain ⟨g, mg, e⟩ := mem_map.1 m
      obtain ⟨a, ma, rfl⟩ := b.pair c mg
      exact b.word_nz c ma (.inl rfl) e
    · exact c.nc.ne (b.chg c).2.1 ((b.chg c).1.symm.trans (mem_singleton.1 m).symm)
  · have l := (findIdx_lt_length (p := (·.contains (m.cm o)))).2 (f.imp fun _ u => ⟨u.1, contains_iff_mem.2 u.2⟩)
    obtain ⟨z, mz, zt, q⟩ := (H.leaf _ _ (getElem?_eq_getElem l) (m.cm o)).1 (contains_iff_mem.1 (findIdx_getElem (w := l)))
    have b := (H.body z mz).1
    obtain ⟨y, my, u⟩ := b.leaf c q ⟨_, oc (.head _), rfl⟩
    refine ⟨_, e ▸ mem_map_of_mem mz, ?_, congrArg (· / P.E) zt⟩
    rw [(Safe.X.ex_reads c b).2]
    exact mem_map.2 ⟨y, my, Prod.ext u (congrArg UInt64.toNat (c.cm (b.made c my).1 (oc (.head _)) u).2.2)⟩
theorem feeds_young (pl : SyncLawS o P Hs) (hP : P.Ok) (R : ArchOk o P Hs (ar n)) (nz : ∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o)
    {x mk} (b : P.x (ar n).views.length ≤ (ar n).born P x) : Feeds o P Hs n [] x mk := fun c _ q st rc _ f =>
  ⟨R.findP c hP st rc f b, fun _ _ h e => pl.rows (n := 0) c R.spec.run nz e h q fun l => by rw [R.birth hP f] at l; omega⟩
theorem feeds_old (sl : SyncLawS o P Hs) (hP : P.Ok) (ho : Gap.Ord o.lt) {n' : Node (cB o P em Hs low nr full)}
    (R : ArchOk o P Hs (ar n)) (R' : ArchOk o P Hs (ar n'))
    (e1 : (ar n').leaves = (ar n).leaves.take (ar n').views.length) (e2 : (ar n').views = (ar n).views.take (ar n').views.length)
    (z : zero o ∉ (ar n).leaves.flatten) (nz : ∀ d ∈ shown (acts (ar n).views), d.2 ≠ zero o) {a} {m : Note W}
    (fl : ∃ l ∈ (ar n').leaves, m.cm o ∈ l) (b : (ar n').born P (m.cm o) < P.x (ar n').views.length) {mode ws}
    (r : ∀ Q, AllQ Q ws → Read Q n' (askOf E n' a m mode ((ar n').born P (m.cm o)) (P.x (ar n').views.length) true) ∧
      (P.x (ar n').views.length ≠ P.x (ar n).views.length →
        Read Q n (askOf E n a m mode (P.x (ar n').views.length) (P.x (ar n).views.length) false))) :
    Feeds o P Hs n ws (m.cm o) ((kOfA o E a).mkk o P m) := fun {Q} c w q _ rc p f => by
  obtain ⟨r1, r2⟩ := r Q w
  obtain ⟨u1, u2, u3⟩ := r1.parts ho (fun m => z (let ⟨l, a, b⟩ := mem_flatten.1 m; mem_flatten.2 ⟨l, mem_of_mem_take (e1 ▸ a), b⟩)) (Nat.le_refl _)
  have v := fun h => ((r2 h).parts ho z (Nat.le_refl _)).2
  have ln : (ar n').views.length = (ar n').leaves.length := by simpa using congrArg length R'.root
  obtain ⟨an, ea, _⟩ := R'.spec.tip
  obtain ⟨p', f'⟩ := Option.isSome_iff_exists.1 ((R'.find hP (R'.spec.n ▸ ea) (m.cm o)).2 (by rwa [ln, take_length]))
  have bb : (birth o P p).toNat = (ar n').born P (m.cm o) := by rw [R.birth hP f, Arch.born, born_pre e1 fl]; rfl
  refine ⟨R.follow c hP R' e1 f' (u1 rfl (mem_flatten.2 fl) p' f') b (fun j x y => ?_) rc f, fun ps rows h e =>
    sl.rows (n := (ar n').views.length) c R.spec.run nz e h q fun _ => ⟨by rw [e2]; simp [Nat.min_le_right], by rw [bb, ← e2]; exact u3,
      fun h => (v h).2, fun j x y => ?_⟩⟩
  · by_cases s : j < P.x (ar n').views.length
    · rw [← epRoot_take s, ← e2]; exact (u2 j (by omega) s).1
    · exact ((v (by omega)).1 j (by omega) y).1
  · split
    · next s => rw [← e2]; exact (u2 j (by omega) s).2
    · exact ((v (by omega)).1 j (by omega) y).2
variable (E w) in
/-- the calls of the sweeps after no, one and two sessions -/
def syncC (S : SC o P Hs) : List (Safe.Call W) := baseC S w ++ w.nodes.flatMap fun n => w.credits.flatMap fun y =>
  [w.t, w.t + 2, w.t + 2 + 2].flatMap fun τ => sweepC E { w with t := τ } S n y.1 y.2.1
theorem synced_ok [Flo P Hs] (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (k : Knows o E G) (pl : PubLaw o P Hs) (sl : SyncLawS o P Hs) (ek : EnvOk o E) (law : Law o P Hs) (d : Decl law (nfIn N D))
    (vp : VirtPub o P) (hd : P.dI ≤ 3 * P.dH + 10 ∧ 2 ≤ P.lgE) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (c : Cx o P D) (i : Inv E w Gh)
    (cl : Clean G w) (fr : fair mde w = true) (k0 : syncC E w N.sc ⊆ D) (hn : w.nodes[t]? = some n) {y} (h : y ∈ held w n)
    {modes} (hm : 0 ∈ modes) : synced E w modes y.1 y.2.1 y.2.2 t n = true := by
  have hP := c.ok
  obtain ⟨k1, k2⟩ := append_subset.1 k0
  obtain ⟨cr, _, _, pa, _⟩ := held_read.1 h
  have k2 : ∀ v : World (cB o P em Hs low nr full), v.t ∈ [w.t, w.t + 2, w.t + 2 + 2] → sweepC E v N.sc n y.1 y.2.1 ⊆ D := fun v m _ q =>
    k2 (mem_flatMap.2 ⟨n, mem_of_getElem? hn, mem_flatMap.2 ⟨y, cr, mem_flatMap.2 ⟨_, m, q⟩⟩⟩)
  have k3 := (append_subset.1 (k2 w (.head _))).1
  obtain ⟨ac, pk, ns, fl⟩ := held_ok L c i k1 hn h k3
  obtain ⟨_, u, _, _, hu, _, _, ⟨j0, _, ib⟩, _⟩ := i.credit y cr
  have gm : DQ G (dNote y.2.1) := cl.inbox (y.1, y.2.1, j0) ib
  have A := fun {j a} (e : w.nodes[j]? = some a) => at_node L (N := N) c i k1 e
  have R := fun a : Node (cB o P em Hs low nr full) => archOk hP N.toSound (ch a)
  obtain ⟨z, nz, _⟩ := node_leaf L c i k1 hn
  obtain ⟨room, cap⟩ := fair_room hP fr hn
  have pre := fun {j j' a a'} (e : w.nodes[j]? = some a) (e' : w.nodes[j']? = some a') m => (A e).chain.take (A e').chain (L.suf (i.up e m e').1)
  have fl' : ∀ {j a}, j ∈ n.path → y.2.2 ≤ j → w.nodes[j]? = some a → ∃ l ∈ (ar a).leaves, y.2.1.cm o ∈ l := fun m l e => by
    rw [(pre hn e m).1, (A e).len]; exact fl _ _ m l e
  obtain ⟨x, mx, mk, ep⟩ := (node_leaf L c i k1 hu).2.2 (append_subset.1 k3).1 (fl' pa (Nat.le_refl _) hu)
  have bn : ∀ {j a}, j ∈ n.path → y.2.2 ≤ j → w.nodes[j]? = some a → x.epoch = (ar a).born P (y.2.1.cm o) := fun m l e => by
    rw [ep, Arch.born, Arch.born, born_pre (pre e hu (i.below hn pa m e l)).1 (fl' pa (Nat.le_refl _) hu)]
  have ut := (i.up hn pa hu).2.2.2
  have go := fun {v} (iv : Inv E v Gh) (e : v.nodes = w.nodes) (e' : v.credits = w.credits) mt {dk ws} dd =>
    sweptK (dk := dk) (ws := ws) k pl ek L law d vp sl.kept.1 hN hw c (A hn) (cl.node hn) room (cap _ (by omega)) iv (e ▸ hn) ac
      (by rw [credited, e']; exact held_credited h) dd gm pk (fl t n (i.self hn) ut hn) ns (k2 v mt)
  refine synced_of hm ((i.up hn pa hu).2.1 ▸ mem_append_left _ mx) (let ⟨_, q⟩ := i.node _ u hu; q.le.1 x mx) mk
    (fun l => go i rfl rfl (.head _) (Nat.zero_le _) nofun (feeds_young sl hP (R n) nz (by
      rwa [(A hn).len, ← bn (i.self hn) ut hn, ← tag_eq]))) fun _ j mj lj n' hj l => ?_
  rw [tag_eq, tag_eq, bn mj lj hj] at *
  obtain ⟨w1, t1, s1, i1, S1, g1, r1⟩ := session_ok (a := y.1) k pl hP N.toSound ek (cl.node hj) sl hd i hj (A hj).len
    (any_eq_true.2 ⟨y, cr, by simpa using i.below hn pa mj hj lj⟩) (Nat.zero_le _) gm l (Nat.le_refl _) l 0 true
  have F := fun {ws} => feeds_old (E := E) (a := y.1) (mode := 0) (ws := ws) sl hP (ordOf ek.ord) (R n) (R n') (pre hn hj mj).1 (pre hn hj mj).2
    z nz (fl' mj lj hj) ((A hj).len.symm ▸ l)
  rw [(A hj).len, (A hn).len] at F
  have le := P.x_mono (i.up hn mj hj).1.length_le
  by_cases q : P.x n'.chain.length = P.x n.chain.length
  · refine ⟨w1, _, w1, _, s1, if_pos (beq_iff_eq.2 q), go i1 S1.nodes S1.credits (S1.t ▸ .tail _ (.head _)) (Nat.le_of_eq S1.count.symm) ?_ (F fun Q a => ?_)⟩ <;>
      rw [S1.disk] at *
    · exact forall_mem_flatMap.2 (forall_mem_append.2 ⟨g1, nofun⟩)
    · exact ⟨r1 Q (forall_mem_append.1 (forall_mem_flatMap.1 a)).1, fun h => (h q).elim⟩
  · obtain ⟨w2, t2, s2, i2, S2, g2, r2⟩ := session_ok (a := y.1) (lo := P.x n'.chain.length) k pl hP N.toSound ek (cl.node hn) sl hd i1 (S1.nodes ▸ hn) (A hn).len
      (by rw [credited, S1.credits]; exact held_credited h) (Nat.le_of_eq S1.count.symm) gm (by omega) (Nat.le_refl _)
      (by rw [← bn (i.self hn) ut hn]; omega) 0 false
    refine ⟨w1, _, w2, _, s1, by rw [if_neg (by simpa using q)]; exact s2, go i2 (S2.nodes.trans S1.nodes) (S2.credits.trans S1.credits)
      (by rw [S2.t, S1.t]; exact .tail _ (.tail _ (.head _))) (Nat.le_of_eq S2.count.symm) ?_ (F fun Q a => ?_)⟩ <;> rw [S2.disk, S1.disk] at *
    · exact forall_mem_flatMap.2 (forall_mem_append.2 ⟨g2, forall_mem_append.2 ⟨g1, nofun⟩⟩)
    · have a := forall_mem_append.1 (forall_mem_flatMap.1 a)
      exact ⟨r1 Q (forall_mem_append.1 a.2).1, fun _ => r2 Q a.1⟩
theorem no_sync [Flo P Hs] (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (k : Knows o E G) (pl : PubLaw o P Hs) (sl : SyncLawS o P Hs) (ek : EnvOk o E) (law : Law o P Hs) (d : Decl law (nfIn N D))
    (vp : VirtPub o P) (hd : P.dI ≤ 3 * P.dH + 10 ∧ 2 ≤ P.lgE) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (c : Cx o P D) (i : Inv E w Gh)
    (cl : Clean G w) (k0 : syncC E w N.sc ⊆ D) {g} (hg : g = .sync ∨ g = .syncList) : win mde E w g = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨fr, t, n, hn, h⟩ := win_at h
  rcases hg with rfl | rfl <;> obtain ⟨y, m, h⟩ := any_eq_true.1 h <;>
    rw [synced_ok L k pl sl ek law d vp hd hN hw c i cl fr k0 hn m (.head _)] at h <;> simp at h
end LedgerRules.ChainCircuits.Variants.SlotDutyGames
