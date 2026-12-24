import LedgerRules.CachedHistory
import LedgerRules.QuadSlotGames
import LedgerRules.TermOrder
/-! An instance of the cached history at the standard sizes, on free terms: a chain of 103 epochs with one spent note,
service runs at two anchors, the caches that they give, bound to a key and merged, and val on that key. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.CachedHistory.Met
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {cv : Bool} {d m K : Nat}

/-- A chain goes on with any block that fits and shows new words. -/
theorem chain_snoc (hP : P.Ok) {vs as s v} (r : Run o P (hQuad P false cv d m K) vs s) (an : Ancs o P (hQuad P false cv d m K) vs as)
    (f : Fits P (hQuad P false cv d m K) vs.length v) (n : (shown v.pairs).Nodup) (h : ∀ x ∈ shown v.pairs, x ∉ shown (acts vs)) :
    ∃ s as, Run o P (hQuad P false cv d m K) (vs ++ [v]) s ∧ Ancs o P (hQuad P false cv d m K) (vs ++ [v]) as := by
  obtain ⟨w, r', a, _⟩ := runQuad_hist o (two := false) hP nofun r
  obtain ⟨s1, c⟩ := s; cases a
  obtain ⟨w', e⟩ := win_live o false hP r' f n h
  obtain ⟨s', e⟩ := (stepQd (cv := cv) (d := d) (m := m) (K := K) o hP f.2.2 w c).2 w' e
  have r2 := Run.snoc r f e
  have sp : ∀ (y : Anc W) k, y.n = vs.length + 1 → k ≤ vs.length + 1 → spW o P (as ++ [y]) k = spW o P as k := fun y k u l => by
    have := P.x_mono l
    simp only [spW, oldOf, spOf, List.filter_append, List.take_append_of_le_length (an.len ▸ l), List.filter_cons, List.filter_nil, u]
    rw [if_neg (c := decide (P.x (vs.length + 1) + 1 = P.x k) = true) (by simp; omega), List.append_nil]
  refine ⟨s', as ++ [⟨vs.length + 1, root o DomainTagNumber.nd P.dH ((vs ++ [v]).map (·.root)), (hQuad P false cv d m K).root o s', spW o P as (vs.length + 1)⟩], r2,
    by simp [an.len], fun k y q => ?_⟩
  rcases Nat.lt_or_ge k as.length with l | l
  · rw [List.getElem?_append_left l] at q
    have l' : k ≤ vs.length := an.le q
    rw [List.take_append_of_le_length l', sp _ k rfl (by omega)]; exact an.opn k y q
  · have u := (List.getElem?_eq_some_iff.1 q).1
    have : k = vs.length + 1 := by have := an.len; simp at u; omega
    subst this
    rw [List.getElem?_append_right l, an.len, Nat.sub_self] at q; cases q
    rw [List.take_of_length_le (by simp), sp _ _ rfl (Nat.le_refl _)]; exact ⟨rfl, rfl, ⟨_, r2, rfl⟩, rfl⟩

/-- Block 0 shows the pair (g, g') and has the note root z, and n empty blocks follow. -/
def oneSpend (o : Ops W) (g g' z : W) (n : Nat) : List (View W) := ⟨[(0, g, g')], z⟩ :: .replicate n ⟨[], zero o⟩
theorem oneSpend_ex (hP : P.Ok) (hI : 0 < P.dI) (g g' z : W) : ∀ n, n + 1 < 2 ^ P.dH → ∃ s as,
    Run o P (hQuad P false cv d m K) (oneSpend o g g' z n) s ∧ Ancs o P (hQuad P false cv d m K) (oneSpend o g g' z n) as
  | 0, l => chain_snoc (vs := []) (as := (Arch.init o P (hQuad P false cv d m K)).ancs) hP .nil
      Spec.init.anc ⟨l, Nat.one_lt_two_pow (by omega), by simp⟩ (by simp [shown, dated]) nofun
  | n+1, l => by
    obtain ⟨s, as, r, an⟩ := oneSpend_ex hP hI g g' z n (by omega)
    have := chain_snoc (v := ⟨[], zero o⟩) hP r an ⟨by simpa [oneSpend] using l, Nat.two_pow_pos _, nofun⟩ .nil nofun
    rwa [oneSpend, List.cons_append, ← List.replicate_succ'] at this
theorem oneSpend_set (g g' z : W) (n w) : setOf P false (oneSpend o g g' z n) w = if w = 0 then [g] else [] := by
  have : ∀ k, ((List.replicate n (⟨[], zero o⟩ : View W)).zipIdx k).flatMap (fun (v, t) => v.pairs.filterMap fun g => if !false ∧ t / P.E ≠ w then none else
    if g.1 = w then some g.2.1 else if g.1 + 1 = w then some g.2.2 else none) = [] := fun k =>
    List.flatMap_eq_nil_iff.2 fun ⟨v, t⟩ q => by cases List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx q); rfl
  simp only [setOf, oneSpend, List.zipIdx_cons, List.flatMap_cons, this]
  by_cases e : w = 0 <;> simp [e, eq_comm]

/-- p holds on every call list that contains a fixed finite one -/
def Evt (p : List (Safe.Call W) → Prop) : Prop := ∃ D0, ∀ D, D0 ⊆ D → p D
theorem Evt.and {p q : List (Safe.Call W) → Prop} : Evt p → Evt q → Evt fun D => p D ∧ q D := fun ⟨a, x⟩ ⟨b, y⟩ =>
  ⟨a ++ b, fun D s => ⟨x D (List.append_subset.1 s).1, y D (List.append_subset.1 s).2⟩⟩
theorem Evt.mp {p q : List (Safe.Call W) → Prop} (h : Evt p) (f : ∀ D, p D → q D) : Evt q := let ⟨a, x⟩ := h; ⟨a, fun D s => f D (x D s)⟩
theorem Evt.sub (l : List (Safe.Call W)) : Evt (l ⊆ ·) := ⟨l, fun _ s => s⟩
theorem Evt.mem (c : Safe.Call W) : Evt (c ∈ ·) := ⟨[c], fun _ s => s (.head _)⟩
theorem Evt.all {p : Nat → List (Safe.Call W) → Prop} : ∀ n, (∀ j < n, Evt (p j)) → Evt fun D => ∀ j < n, p j D
  | 0, _ => ⟨[], fun _ _ _ l => nomatch l⟩
  | n+1, h => ((Evt.all n fun j l => h j (by omega)).and (h n (by omega))).mp fun D a j l => if e : j = n then e ▸ a.2 else a.1 j (by omega)
theorem Evt.full (f : Nat → W) : ∀ k i, Evt (Full o · f k i)
  | 0, _ => ⟨[], fun _ _ => trivial⟩
  | k+1, _ => (Evt.mem _).and ((Evt.full f k _).and (Evt.full f k _))
theorem Evt.page (f : Nat → W) : Evt (Page o 5 · f) := (Evt.full f 3 0).and (Evt.all 5 fun _ _ => Evt.mem _)

/-- a page with the fact y in slot 0 and the other slots empty -/
def one (o : Ops W) (y : Un W) (j : Nat) : W := if j = 0 then hc o (y.c o) else zero o
def treeOf (o : Ops W) (y : Un W) : W := pad o (full o (one o y) 3 0) 5
theorem under {D y} (p : Page o 5 D (one o y)) (c : y.c o ∈ D) : Under o 5 D y (treeOf o y) :=
  ⟨c, [(false, full o (one o y) 0 1), (false, full o (one o y) 1 1), (false, full o (one o y) 2 1),
      (false, emp o 3), (false, emp o 4), (false, emp o 5), (false, emp o 6), (false, emp o 7)], rfl,
    p.1.2.1.2.1.1, p.1.2.1.1, p.1.1, p.2 0 (by decide), p.2 1 (by decide), p.2 2 (by decide), p.2 3 (by decide), p.2 4 (by decide), rfl⟩

theorem sub : ∀ N < 104, ∀ i < N, (.ofNat N : U) - .ofNat (i+1) = .ofNat (N - (i+1)) := by decide +kernel
/-- The service reads the files lo + j, …, lo for the values of ka, and ends at the chain value that bd rebuilds. -/
theorem srv {files k ka N lo} (ho : Gap.Ord o.lt) (fit : ∀ y, (files y).length / 3 < 4^(d+1)) (sp : Span o P cv files ka 0 103) (hN : N < 104) : ∀ j i, lo + j + 1 + i = N →
    Evt (Srv o d · (.ofNat lo) (bch o P cv k ka (.ofNat N) (N - lo)) (chQuad o false files (lo + j + 1)) (bch o P cv k ka (.ofNat N) i)) := by
  have row : ∀ w < 103, ∃ r : Row W U Bool, r.OkLink o d (finOf (val o) P cv ka (.ofNat w)) (chQuad o false files (w+1)) ∧ r.Pass o d ∧
      r.w (val o) 0 = chQuad o false files w ∧ r.n (val o) 0 = .ofNat w ∧ r.n (val o) 1 = .ofNat w := fun w l =>
    have ⟨b1, b2, b3⟩ := sp w (Nat.zero_le _) l
    have q := seqQuad_find o ho b3 _ _ (fun m => b1 ((sortW_perm o _).mem_iff.1 m)) b2
    have ⟨_, r2, r3, r4⟩ := mkRowQuad_ok o d 8 (c := chQuad o false files w) (ka := ka) (w := .ofNat w) (lo := .ofNat w) (go := true) (ex := none)
      (List.takeWhile_sublist _).length_le (by rw [length_sortW]; exact fit w) q.1 q.2
    ⟨_, by rw [chQuad]; exact r3, r4, r2, rfl, rfl⟩
  intro j
  induction j with
  | zero =>
    intro i e
    obtain ⟨r, a, b, -, x, y⟩ := row lo (by omega)
    exact ((Evt.sub _).and (Evt.mem _)).mp fun _ z => .one a b z.1 z.2 x.symm
      (by rw [y, show N - lo = i + 1 by omega, bch, sub N hN i (by omega), show N - (i + 1) = lo by omega])
  | succ j ih =>
    intro i e
    obtain ⟨r, a, b, c, -, y⟩ := row (lo + j + 1) (by omega)
    refine ((Evt.sub _).and ((Evt.mem _).and (ih (i+1) (by omega)))).mp fun _ z => .more a b z.1 z.2.1 ?_
    have := z.2.2
    rw [show bch o P cv k ka (.ofNat N) (i+1) = _ by rw [bch, sub N hN i (by omega), show N - (i + 1) = lo + j + 1 by omega]] at this
    rw [c, y]; exact this
/-- a port in use for the key ka, from epoch lo, and a port not in use -/
def portOf (ka : W) (lo : U := 0) : Row W U Bool := ⟨[ka], [lo], [true], []⟩
def idle (o : Ops W) : Row W U Bool := ⟨[zero o], [0], [false], []⟩
/-- At an anchor of index N that lifts to a0, a service run from lo, hs and bd give a cache with the one fact that ka is absent from lo to N. -/
theorem bound {files ka N lo rt s a0 ls} (ho : Gap.Ord o.lt) (fit : ∀ y, (files y).length / 3 < 4^(d+1)) (sp : Span o P cv files ka 0 103) (hN : N < 104) (l : lo < N)
    (u : unlift o P (ancOf (val o) P (.ofNat N) rt (chQuad o false files N) s) ls = some a0) :
    let a := ancOf (val o) P (.ofNat N) rt (chQuad o false files N) s; let y : Un W := ⟨.ofNat lo, .ofNat N, ka, false⟩
    Evt fun D => (∃ out k, Srv o d D (.ofNat lo) out (chQuad o false files N) k) ∧ Lifts o P D a0 a ∧ cr a0 a (treeOf o y) ∈ D ∧
      Der o P cv d 5 D (hc o (cr a0 a (treeOf o y))) ∧ Page o 5 D (one o y) ∧ y.c o ∈ D := by
  intro a y
  obtain ⟨n, rfl⟩ : ∃ n, N = lo + n + 1 := ⟨N - lo - 1, by omega⟩
  let te : U := .ofNat (lo + n + 1)
  let out := bch o P cv (zero o) ka te (n + 1)
  let y1 : Un W := ⟨.ofNat lo, te, out, true⟩
  have e : te - .ofNat (n + 1) = .ofNat lo := by rw [sub _ hN n (by omega), show lo + n + 1 - (n + 1) = lo by omega]
  have sv := srv (k := zero o) (lo := lo) ho fit sp hN n 0 rfl
  rw [show lo + n + 1 - lo = n + 1 by omega] at sv
  refine ((Evt.mem (ChainCircuits.ancC o te rt (chQuad o false files (lo + n + 1)) s)).and <| sv.and <| (Evt.sub (liftC o ls)).and <| (Evt.mem (y1.c o)).and <|
    (Evt.mem ((port o te true (idle o)).c o)).and <| (Evt.page (o := o) (one o y1)).and <| (Evt.mem (cr a0 a (treeOf o y1))).and <| (Evt.mem (y.c o)).and <|
    (Evt.page (o := o) (one o y)).and <| (Evt.mem (cr a0 a (treeOf o y))).and <|
    Evt.all (n + 1) fun i _ => Evt.mem (dg o (bch o P cv (zero o) ka te i) (finOf (val o) P cv ka (te - .ofNat (i+1))) (te - .ofNat (i+1)))).mp
    fun D ⟨c, sv, lc, m1, m0, p1, c1, m2, p2, c2, ch⟩ => ?_
  have lf : Lifts o P D a0 a := ⟨ls, lc, u⟩
  have d1 : Der o P cv d 5 D (hc o (cr a0 a (treeOf o y1))) :=
    .hs (sv := true) (ports := [portOf out (.ofNat lo), idle o]) (f := one o y1) (fun r q b => by
        obtain rfl | q := List.mem_cons.1 q; exact ⟨_, sv⟩
        cases List.mem_singleton.1 q; cases b) c lf
      (fun j _ => if e : j = 0 then ⟨portOf out (.ofNat lo), .head _, m1, if_pos e⟩ else ⟨idle o, .tail _ (.head _), m0, if_neg e⟩) p1 c1
  exact ⟨⟨_, _, sv⟩, lf, c2, .bd (f := one o y) d1 c1 (fun j _ => if z : j = 0 then
    .inr ⟨zero o, ka, te, n + 1, by omega, by rw [e]; exact ⟨ch, under p1 m1, m2, if_pos z⟩⟩ else .inl (if_neg z)) p2 c2, p2, m2⟩
/-- the climb from page 0 through empty pages -/
theorem up_page {D f} (p : Page o 5 D f) : Up o D (full o f 3 0) [(false, emp o 3), (false, emp o 4), (false, emp o 5), (false, emp o 6), (false, emp o 7)] (pad o (full o f 3 0) 5) :=
  ⟨p.2 0 (by decide), p.2 1 (by decide), p.2 2 (by decide), p.2 3 (by decide), p.2 4 (by decide), rfl⟩

theorem termOrder : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  have := Term.slt_total a b; unfold Term.lt; cases h : a.slt b <;> cases g : b.slt a <;> simp_all⟩
/-- Free terms, ordered with 0 least and all ones greatest: a hash without collisions. -/
def free : Ops Term := symOps (ended Term.lt (zero (symOps Term.lt)) (oneQuad (val (symOps Term.lt))))
theorem first_path (t : Nat) (x : W) : ∀ d xs, ∃ p : Path W Bool, p.map (·.1) = .replicate d false ∧ (val o).climb t x p = root o t d (x :: xs)
  | 0, _ => ⟨[], rfl, rfl⟩
  | d+1, xs => by
    obtain ⟨k, e⟩ : ∃ k, 2 ^ d = k + 1 := ⟨2 ^ d - 1, by have := Nat.two_pow_pos d; omega⟩
    obtain ⟨p, a, b⟩ := first_path t x d (xs.take k)
    refine ⟨p ++ [(false, root o t d ((x :: xs).drop (2 ^ d)))], by rw [List.map_append, a, List.replicate_succ']; rfl, ?_⟩
    rw [root, e, List.take_succ_cons, ← b, Alg.climb, List.foldl_append]; rfl
    nofun

local notation "P4" => Par.stdFour
/-- the spend of a note of value 5 with path p; a position that spends nothing, with value v -/
def spend (p : Path Term Bool) : Pos Term U Bool := ⟨true, true, false, 5, .seed 2, .seed 3, .seed 4, .seed 5, .seed 6, p, ⟨[], [], [], []⟩⟩
def other (v : U) : Pos Term U Bool := ⟨false, false, false, v, .seed 7, .seed 8, .seed 9, .seed 10, zero free, .replicate 57 (false, zero free), ⟨[], [], [], []⟩⟩
def noteCm : Term := (spend []).cm (val free) P4 (zero free)
def noteKa : Term := kaOf (val free) true ((spend []).mkk (val free) P4)
/-- One cell at index 103: it spends the note, makes an output of 4 and pays a fee of 1. The cell before it is itself. -/
def cell (rt hr sp : Term) (p : Path Term Bool) : VPub Term U Bool × VWit Term U Bool :=
  let A := val free; let z := zero free; let rho := A.H DomainTagNumber.r [.seed 11, noteCm]
  let g (q : Pos Term U Bool) := (true, q.g0 A P4 (outQuad P4 true 13 8) rho 103, q.g1 A P4 (outQuad P4 true 13 8) rho 103)
  let x : VPub Term U Bool := ⟨ancOf A P4 103 rt hr sp, true, true, false, z, z, z, [g (spend []), g (other 4), (false, z, z), (false, z, z)], 0, 1, z, 103⟩
  let w : VWit Term U Bool := ⟨103, rt, hr, sp, .seed 12, rho, .seed 11, noteCm, true, false, 103, [spend [], other 4, other 0, other 0], ⟨z, z, z, 0, 0, false⟩, .seed 13, 1, 1,
    portOf noteKa :: .replicate 7 (idle free) ++ ⟨[], [], true :: .replicate 7 false, []⟩ :: .replicate 3 ⟨[], [], .replicate 8 false, []⟩⟩
  let l := w.link A P4 x
  ({ x with Ap := l.cell A P4, A := l.cell A P4, cmF := cmOf A (.seed 13) (l.cell A P4) 0 }, { w with prev := l, pos := [spend p, other 4, other 0, other 0] })
theorem cell_ok {rt hr sp p} (b : p.map (·.1) = .replicate 57 false) (e : (val free).climb DomainTagNumber.nd noteCm p = rt) : let y := cell rt hr sp p
    y.2.shape P4 (outQuad P4 true 13 8) = true ∧ Par.ok P4 (V (val free) P4 (outQuad P4 true 13 8) y.1 y.2) = true := by
  have l : p.length = 57 := by simpa using congrArg List.length b
  have h : (spend p).b (val free) P4 = 0 := by rw [Pos.b, List.map_drop, show (spend p).path = p from rfl, b]; decide
  have q : ∀ (g : Bool) (x y : Term), x = y → (Chk.eqW (N := U) g x y).ok = true := fun _ _ _ e => by simp [Chk.ok, e]
  refine ⟨by simp only [VWit.shape, cell, List.all_cons, List.length_cons, List.length_nil, spend, l]; decide, ?_⟩
  rw [V, ok_appQ, ok_appQ, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Par.ok, List.all_cons, Bool.and_eq_true]
    exact ⟨Bool.or_eq_true_iff.2 (.inr (q _ _ _ rfl)), (by decide +kernel : Par.ok P4 ((V (val free) P4 (outQuad P4 true 13 8) (cell (.seed 0) (.seed 0) (.seed 0) []).1 (cell (.seed 0) (.seed 0) (.seed 0) []).2).tail.take 14) = true)⟩
  · simp only [cell, List.zip_cons_cons, List.flatMap_cons, Pos.cks, Par.ok, List.all_append, List.all_cons, Bool.and_eq_true]
    and_intros
    all_goals first | decide +kernel | rfl | exact Bool.or_eq_true_iff.2 (.inr (q _ _ _ e))
  · simp only [cell, VPub.on, List.map_cons, List.zip_cons_cons, Pos.key, h]
    exact (by decide +kernel : Par.ok P4 ((V (val free) P4 (outQuad P4 true 13 8) (cell (.seed 0) (.seed 0) (.seed 0) []).1 (cell (.seed 0) (.seed 0) (.seed 0) []).2).drop 43) = true)
/-- All the hypotheses of Der.tr, val_rows and val_R hold together. The first block makes the note and shows the nullifier of another key kb.
For the note's key, the service runs over files 0 to 101 at an anchor of index 102 and over file 102 at an anchor of index 103 that lifts to it.
hs caches each run, bd binds it to the key, up merges the two caches, and V and val pass on the spend of the note.
No derivation lets val pass on kb. -/
theorem cached_free : let o := free; let kb := kaOf (val o) true (.seed 1)
    let vs := oneSpend o (finOf (val o) P4 true kb 0) (finOf (val o) P4 true kb 1) (root o DomainTagNumber.nd 25 [noteCm]) (103 * 4096 + 511)
    Par.Ok P4 ∧ Par.C P4 ≤ 8 ∧ Par.dH P4 - Par.lgE P4 ≤ 24 ∧ Gap.Ord o.lt ∧ Safe.NumInj o ∧ Ends o ∧ ∃ s as D rt hr sp p, let x := (cell rt hr sp p).1; let w := (cell rt hr sp p).2
      NC o.H (zero o) D ∧ Run o P4 (hQuad P4 false true 13 8 16384) vs s ∧ Ancs o P4 (hQuad P4 false true 13 8 16384) vs as ∧
      ancsC o P4 as ⊆ D ∧ filesCQuad o false (setOf P4 false vs) (Par.x P4 vs.length) ⊆ D ∧ (∀ k < 3 + 5, ca (emp o k) (emp o k) ∈ D) ∧
      (∀ y, (setOf P4 false vs y).length / 3 < 4^(13+1)) ∧ Can o P4 as x.anc ∧ ChainCircuits.ancC o w.e w.rt w.hr w.sp ∈ D ∧
      (∃ rt0 hr0 sp0 t0 t1 t, let a0 := ancOf (val o) P4 102 rt0 hr0 sp0
        Can o P4 as a0 ∧ Lifts o P4 D a0 x.anc ∧ (∃ out k, Srv o 13 D 0 out hr0 k) ∧ (∃ out k, Srv o 13 D 102 out w.hr k) ∧
        (cr a0 a0 t0 ∈ D ∧ Der o P4 true 13 5 D (hc o (cr a0 a0 t0)) ∧ Under o 5 D ⟨0, 102, noteKa, false⟩ t0) ∧
        (cr a0 x.anc t1 ∈ D ∧ Der o P4 true 13 5 D (hc o (cr a0 x.anc t1)) ∧ Under o 5 D ⟨102, 103, noteKa, false⟩ t1) ∧
        cr a0 x.anc t ∈ D ∧ Der o P4 true 13 5 D (hc o (cr a0 x.anc t)) ∧ Under o 5 D ⟨0, 103, noteKa, false⟩ t) ∧
      x.g.length = Par.C P4 ∧ w.shape P4 (outQuad P4 true 13 8) = true ∧ Par.ok P4 (V (val o) P4 (outQuad P4 true 13 8) x w) = true ∧
      Val o P4 true 13 5 D x.anc w.e (w.hist.take 8) ∧ ¬ Val o P4 true 13 5 D x.anc w.e [portOf kb] := by
  intro o kb vs
  let ka := noteKa
  have ⟨t, en⟩ := ended_ok termOrder
  have ho : Gap.Ord o.lt := ord_of t
  have hn : Safe.NumInj o := numInj_sym _
  obtain ⟨s, as, rn, an⟩ := oneSpend_ex (o := o) (cv := true) (d := 13) (m := 8) (K := 16384) stdFour_ok (by decide)
    (finOf (val o) P4 true kb 0) (finOf (val o) P4 true kb 1) (root o DomainTagNumber.nd 25 [noteCm]) (103 * 4096 + 511) (by decide)
  have fit : ∀ y, (setOf P4 false vs y).length / 3 < 4 ^ (13 + 1) := fun y => by rw [oneSpend_set]; split <;> simp
  obtain ⟨y, hy⟩ : ∃ y, as[103 * 4096 + 512]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [an.len, oneSpend, List.length_cons, List.length_replicate]; omega)⟩
  have cn : Can o P4 as (ancOf (val o) P4 103 y.rt y.hr y.sp) := ⟨_, y, hy, by rw [Anc.word, (an.opn _ y hy).1]; rfl⟩
  have opn : ∀ N < 104, ∀ {rt hr s}, Can o P4 as (ancOf (val o) P4 (.ofNat N) rt hr s) → hr = chQuad o false (setOf P4 false vs) N := fun N u _ _ _ cn => by
    obtain ⟨x, -, l, e, h⟩ := cn.opn stdFour_ok hn (nc_sym _ (_ :: _)) rn an (List.subset_cons_self ..) (.head _)
    have l : x < 2 ^ 20 := l
    have := congrArg UInt64.toNat e
    simp only [UInt64.toNat_ofNat'] at this
    rwa [show x = N by omega] at h
  have hr := opn 103 (by decide) cn
  obtain ⟨y0, r0, m0, x0, old⟩ : ∃ y0 r0, y0 ∈ as ∧ Par.x P4 y0.n = 102 ∧ oldOf o P4 as (103 * 4096 + 512) = y0.word o P4 :: r0 := by
    obtain ⟨z, hz⟩ : ∃ z, as[102 * 4096 + 512]? = some z := ⟨_, List.getElem?_eq_getElem (by rw [an.len, oneSpend, List.length_cons, List.length_replicate]; omega)⟩
    have m : z ∈ as.filter fun y => Par.x P4 y.n + 1 = Par.x P4 (103 * 4096 + 512) := List.mem_filter.2 ⟨List.mem_of_getElem? hz, by rw [(an.opn _ z hz).1]; rfl⟩
    obtain ⟨u, r, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
    have ⟨a, b⟩ := List.mem_filter.1 (e ▸ List.mem_cons_self : u ∈ _)
    exact ⟨u, _, a, Nat.succ.inj (of_decide_eq_true b), by rw [oldOf, e, List.map_cons]⟩
  have w0 : y0.word o P4 = ancOf (val o) P4 102 y0.rt y0.hr y0.sp := by rw [Anc.word, x0]; rfl
  have cn0 : Can o P4 as (ancOf (val o) P4 102 y0.rt y0.hr y0.sp) := ⟨_, y0, an.idx m0, w0.symm⟩
  have hr0 := opn 102 (by decide) cn0
  obtain ⟨ls, ul⟩ : ∃ ls, unlift o P4 (ancOf (val o) P4 103 y.rt y.hr y.sp) ls = some (ancOf (val o) P4 102 y0.rt y0.hr y0.sp) := by
    obtain ⟨q, a, b⟩ := first_path (o := o) DomainTagNumber.sp (y0.word o P4) (Par.lgE P4 + 1) r0
    refine ⟨[⟨y0.word o P4, 103, y.rt, y.hr, y.sp, q ++ [(false, root o DomainTagNumber.sp (Par.lgE P4 + 1) (spOf o P4 as (103 * 4096 + 512)))]⟩],
      unlift_cons.2 ⟨by simpa using congrArg List.length a, (lift_ok stdFour_ok).2 ⟨rfl, ?_⟩, congrArg some w0⟩⟩
    rw [(an.opn _ y hy).2.2.2, spW, if_neg (by decide), old, ← b, Alg.climb, List.foldl_append]; rfl
  have sp : Span o P4 true (setOf P4 false vs) ka 0 103 := fun w _ _ => ⟨by
    rw [oneSpend_set]; split
    · intro q; have q := List.mem_singleton.1 q
      injection q with _ q; injection q with q; injection q with _ q; injection q with q; cases q
    · nofun, (en _).1 nofun, (en _).2 nofun⟩
  obtain ⟨p, b1, b2⟩ : ∃ p : Path Term Bool, p.map (·.1) = .replicate 57 false ∧ (val o).climb DomainTagNumber.nd noteCm p = y.rt := by
    obtain ⟨p, a, b⟩ := first_path (o := o) DomainTagNumber.nd noteCm 25 []
    obtain ⟨q, c, e⟩ := first_path (o := o) DomainTagNumber.nd (root o DomainTagNumber.nd 25 [noteCm]) 32 ((List.replicate (103 * 4096 + 511) (⟨[], zero o⟩ : View Term)).map (·.root))
    refine ⟨p ++ q, by rw [List.map_append, a, c, List.replicate_append_replicate], ?_⟩
    rw [(an.opn _ y hy).2.1, List.take_of_length_le (by rw [oneSpend, List.length_cons, List.length_replicate]; omega), oneSpend, List.map_cons, Alg.climb, List.foldl_append]
    exact (congrArg ((val o).climb _ · q) b).trans e
  have ⟨sh, ok⟩ := cell_ok (hr := y.hr) (sp := y.sp) b1 b2
  let a := ancOf (val o) P4 103 y.rt y.hr y.sp
  let a0 := ancOf (val o) P4 102 y0.rt y0.hr y0.sp
  let f0 : Un Term := ⟨0, 102, ka, false⟩
  let f1 : Un Term := ⟨102, 103, ka, false⟩
  let y2 : Un Term := ⟨0, 103, ka, false⟩
  have k0 := bound (N := 102) (lo := 0) (rt := y0.rt) (s := y0.sp) (ls := []) ho fit sp (by decide) (by decide) rfl
  have k1 := bound (N := 103) (lo := 102) (a0 := a0) ho fit sp (by decide) (by decide) (hr ▸ ul)
  rw [← hr0] at k0; rw [← hr] at k1
  obtain ⟨D, h⟩ := (Evt.sub (ancsC o P4 as)).and <| (Evt.sub (filesCQuad o false (setOf P4 false vs) (Par.x P4 vs.length))).and <|
    (Evt.all (3 + 5) fun k _ => Evt.mem (ca (emp o k) (emp o k))).and <| (Evt.mem (ChainCircuits.ancC o 103 y.rt y.hr y.sp)).and <| k0.and <| k1.and <|
    (Evt.mem (y2.c o)).and <| (Evt.page (o := o) (one o y2)).and <| Evt.mem (cr a0 a (treeOf o y2))
  obtain ⟨aD, fD, eD, c, ⟨s0, -, c0, d0, p0, n0⟩, ⟨s1, l1, c1, d1, p1, n1⟩, m2, p2, c2⟩ := h D (List.Subset.refl _)
  have lf : Lifts o P4 D a a := ⟨[], nofun, rfl⟩
  have d2 : Der o P4 true 13 5 D (hc o (cr a0 a (treeOf o y2))) :=
    .up (same := false) (start := false) (u := one o f0) (v := one o y2) d1 d0 c1 c0 rfl (fun j _ => if e : j = 0 then
      ⟨true, true, f0, 102, 103, n0, m2, fun _ => (if_pos e).symm, fun _ => under p1 n1, fun _ _ => ⟨UInt64.le_refl _, rfl⟩, nofun, if_pos e⟩ else
      ⟨false, false, f0, 0, 0, n0, n0, nofun, nofun, nofun, nofun, if_neg e⟩) p0.1 p2.1 rfl (up_page p0) (up_page p2) c2
  refine ⟨stdFour_ok, by decide, by decide, ho, hn, en, s, as, D, y.rt, y.hr, y.sp, p, nc_sym _ D, rn, an, aD, fD, eD, fit, cn, c,
    ⟨y0.rt, y0.hr, y0.sp, _, _, _, cn0, l1, s0, s1, ⟨c0, d0, under p0 n0⟩, ⟨c1, d1, under p1 n1⟩, c2, d2, under p2 m2⟩, rfl, sh, ok,
    ⟨a0, a, _, d2, c2, lf, fun r q b => by
      obtain rfl | q := List.mem_cons.1 q; exact ⟨0, UInt64.le_refl _, under p2 m2⟩
      cases List.eq_of_mem_replicate (n := 7) q; cases b⟩, fun ⟨o0, o1, t, dr, mc, l, un⟩ => ?_⟩
  obtain ⟨z, tr⟩ := dr.tr stdFour_ok ho hn en (nc_sym _ D) rn an aD fD eD mc rfl
  obtain ⟨lo, le, u⟩ := un _ (.head _) rfl
  have := (u.tr hn (nc_sym _ D) (tr (cn.low stdFour_ok (nc_sym _ D) an aD l z)).2 0 (UInt64.le_iff_toNat_le.1 le) (show 0 < 103 by decide)).1
  rw [oneSpend_set] at this; exact this (.head _)
end LedgerRules.ChainCircuits.CachedHistory.Met
#print axioms LedgerRules.ChainCircuits.CachedHistory.Met.cached_free
