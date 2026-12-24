import NistP.Small.Check.Pairs
import NistP.Small.Prep.Sound
/-! # Curve::new and fastp_init over the assembly (statements and soundness of the check) -/
namespace NistP.Small.Init
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Inv NistP.Small.Prep
open NistP.SmallBase.Words.Modulus (Gives)
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The status is 0, the results begin as head does, and both combs of G follow, in the form in which prepare_key and prepare_peer give combs. -/
def Made (C : Curve) (X : Format C.p) (D : Dump) (head : List ℕ) (known : ℕ) (o : List W) : Prop :=
  o.getD (head.length + up (Seam.words D 0) + Seam.words D 1) 1 = 0 ∧ o.take known = (head.take known).map (BitVec.ofNat 64) ∧
    (∃ ι, HasPublic C D.consts ι 400 C.G ∧ ∀ g ∈ tablesGiven D 0, g.Holds (Seam.flat X D.form.limbs) ι (o.drop head.length)) ∧
    ∃ ι, HasComb D.consts 1 ι C.G ∧ ∀ g ∈ tablesGiven D 1, g.Holds (Seam.flat X D.form.limbs) ι (o.drop (head.length + up (Seam.words D 0)))

/-- With the functions Y outside the text, the call ends for all that the storage and the work area held. -/
def MakesWith (Y : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (head : List ℕ) (known : ℕ) : Prop :=
  ∀ m args w, P.Loaded m → Sym.Ins m (entry D head.length).objs (entry D head.length).params args w → ((entry D head.length).params.zip args).Pairwise (PairOk (entry D head.length)) →
    ∃ o, Edge.Call P Y (entry D head.length).name args m ((entry D head.length).Gives m args o) ∧ Made C X D head known o

/-- The same, where the functions outside do what the runs of the two writers do. -/
def Makes (C : Curve) (X : Format C.p) (D : Dump) (P : Program) (head : List ℕ) (known : ℕ) : Prop :=
  ∀ Y h control, Serving Y (both D) 0 h control → Builds C X D 0 h → Builds C X D 1 (fun k => h ((D.pieces 0).length + k)) → MakesWith Y C X D P head known

variable {F : Calls} {σ : ℕ → W}

theorem constant_eval : ∀ {l : List Atom} {n}, constant l = some n → number (l.map (·.eval σ)) = n
  | [], _, h => by cases h; rfl
  | .c v :: r, _, h => by
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.map_cons, number, constant_eval e, evC]
  | .n _ :: _, _, h => by cases h

theorem one_comb {R : ℕ} (ok : D.Ok C R) {i split} (hi : i < 2) (dk : dumpOk D i) (hv : Seam.Halves X D split) {t canon load below zero}
    (B : Text.Part F t (canon :: Seam.refs D.form.limbs (t + 1) 0 ++ extra D load below zero 0)) (lc : canon.outs.length = D.form.limbs)
    (hc : ∀ F e v, e.length = D.form.limbs → X.rep D.form.entryClass e v → X.rep 0 (canon.eval F e) v)
    (zr : ∀ v : List W, v.length = 9 → (F.fn (t + 18) v).getD 0 0 = if number v = 0 then 1 else 0) {g : Fn} {ev : List W} {r h a flip} {s : Sites}
    (St : ∀ f, (s.lookup f).isSome → ∀ j < 1 + memoryWords, σ ((site s f).1 + j) = (F.fn f ((site s f).2.map (·.eval σ))).getD j 0)
    (hk : ∀ k, F.fn (r + k) = h k) (Bd : Builds C X D i h) (ob : ∀ j, (g.outs.getD j (.c 0)).eval σ = ev.getD j 0) (c : chained r (D.pieces i).length C.gx C.gy D.consts.b s)
    (same : ∀ q ∈ pairs (entries D split t i) D.form.limbs flip t r i a (g.outs.getD · (.c 0)) s, Ask.value F σ q.1 = Ask.value F σ q.2) : (ev.getD i 0 ≠ 0 ↔ (!flip) = true) ∧
      ∃ ι, (if i = 0 then HasPublic C D.consts ι 400 C.G else HasComb D.consts 1 ι C.G) ∧ ∀ g ∈ tablesGiven D i, g.Holds (Seam.flat X D.form.limbs) ι (ev.drop a) := by
  simp only [chained, Prep.chain, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, List.forall_mem_cons] at c
  obtain ⟨⟨c5, c6⟩, e0, e1, e3, -⟩ := c
  replace c6 := fun k hk => linked_get (c6 k hk)
  have K := ok.of false
  have BR : Text.Part F (t + 1) (Seam.refs D.form.limbs (t + 1) 0) := Text.Part.right (l := [canon]) B.left
  let z (k : ℕ) := (site s (r + k)).2.map (·.eval σ)
  have node (k) (hk' : (s.lookup (r + k)).isSome) (c) (hc : c < memoryWords) : σ ((site s (r + k)).1 + 1 + c) = (h k (z k)).tail.getD c 0 := by
    rw [Nat.add_assoc, St _ hk' _ (by omega), hk, tail_getD]
  have given (k) : ((number9 (1 + slot k)).map ((site s r).2.getD · (.c 0))).map (·.eval σ) = words (z 0).tail (number9 (slot k)) := by
    simp only [number9, words, List.range'_eq_map_range, List.map_map]
    exact List.map_congr_left fun j _ => by simp only [Function.comp, atom_at, tail_getD, Nat.add_assoc]; rfl
  have built := Bd C.gx C.gy z C.gx_lt C.gy_lt (given 17 ▸ constant_eval e0) (given 18 ▸ constant_eval e1) (by rw [← K.b]; exact given 20 ▸ constant_eval e3)
  have pos : 0 < (D.pieces i).length := by simp only [dumpOk, Bool.and_eq_true, decide_eq_true_eq] at dk; exact dk.1.1.1.1.1
  refine ⟨?_, ?_⟩
  · have e := same _ (.head _)
    have t3 : (nodes ((site s r).1 + 1 + slot 20) 9).map (·.eval σ) = words (h 0 (z 0)).tail (number9 (slot 20)) := by
      simp only [nodes_eval, seg, number9, words, List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun j hj => by
        have := List.mem_range.1 hj
        rw [Nat.add_assoc _ _ j]; exact node 0 (c5 0 pos) _ (by simp only [slot, memoryWords]; omega)
    have q := zr (words (h 0 (z 0)).tail (number9 (slot 20))) (by simp [words, number9])
    rw [built.1, if_pos (by rw [ZMod.val_eq_zero, offBy_zero]; exact C.G_isAff.eqn)] at q
    dsimp only at e
    rw [show Ask.value F σ ⟨_, nodes _ 9, 1⟩ = [_] from by rw [Ask.value, t3]; exact congrArg ([·]) q] at e
    cases flip
    · rw [if_neg (by decide), Ask.value, B 16 _ rfl, Seam.id_eval (n := 1) rfl] at e
      have : ev.getD i 0 = 1 := (ob i).symm.trans (List.head_eq_of_cons_eq e)
      rw [this]; decide
    · rw [if_pos rfl, Ask.value, B 26 _ rfl] at e
      simp only [List.map, ob, eqz_eval, List.range_one, List.getD_cons_zero, List.cons.injEq, and_true] at e
      split at e
      · rename_i k; rw [k]; decide
      · cases e
  obtain ⟨rs, wr, sh⟩ := built.2 (fun k lt c hc => by
    have cm : c < memoryWords := by simp only [cells, List.mem_append, List.mem_range'_1, slot, fieldAt, memoryWords] at hc ⊢; omega
    rw [← atom_at, c6 k (by omega) c hc, evN, ← Nat.add_assoc, node k (c5 k (by omega)) c cm, tail_getD]) _ C.G_isAff fun t => absurd t (by omega)
  rw [if_neg (by omega)] at wr
  have od (j) : (g.outs.getD (a + j) (.c 0)).eval σ = (ev.drop a).getD j 0 := by rw [ob]; simp
  refine (tables_hold ok (by omega) dk hv C.p_prime.pos (by rwa [if_neg (by omega)]) fun q hq => ?_).imp fun _ => .imp_left fun t => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [t, t.1]
  simp only [dumpOk, Bool.and_eq_true, List.all_eq_true] at dk
  have k := dk.1.2 q hq
  split at k
  case h_2 => cases k
  rename_i cl l n e
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at k
  have e' : (wants D i)[rank D i q]? = some (.elem cl l, n) := by simpa using e
  have nl : n < (D.pieces i).length := by
    obtain ⟨a, ha, b⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e')
    obtain ⟨_, -, b⟩ := List.mem_map.1 b
    cases b; simpa using (List.mem_zipIdx' ha).1
  obtain ⟨v, hv, ev'⟩ := Shows.at (sh _ _ e') (j := 0) rfl
  have u := same (⟨(Seam.view D split (t + 1) i 0 q).base, (Seam.view D split (t + 1) i 0 q).args.map fun j => g.outs.getD (a + j) (.c 0), D.form.limbs⟩,
    ⟨t, l.map fun c => .n ((site s (r + n)).1 + 1 + c), D.form.limbs⟩) (.tail _ (List.mem_map.2 ⟨_, List.mem_map_of_mem hq, by simp [e', Arg.cells]⟩))
  have vv := Seam.view_value (split := split) (i := i) (base := 0) (q := q) BR (ev.drop a)
  rw [List.drop_zero] at vv
  have l1 : Ask.value F σ ⟨(Seam.view D split (t + 1) i 0 q).base, (Seam.view D split (t + 1) i 0 q).args.map fun j => g.outs.getD (a + j) (.c 0), D.form.limbs⟩ =
      Seam.entry D split i (ev.drop a) q := by rw [← vv, Ask.value, Seam.Part.value, List.map_map, words, Function.comp_def, List.map_congr_left fun j _ => od j]; rfl
  have l2 : (l.map fun c => Atom.n ((site s (r + n)).1 + 1 + c)).map (·.eval σ) = words (h n (z n)).tail l := by
    rw [List.map_map]; exact List.map_congr_left fun c hc => node n (c5 n nl) c (k.2 c hc)
  dsimp only at u
  rw [l1, Ask.value, l2, show F.fn t _ = _ from B 0 _ rfl _, Cert.Inv.range_map_getD (by simpa [Fn.eval] using lc)] at u
  rw [u, show rs.getD (rank D i q) [] = [v.1.val] from ev'.trans hv.2]
  simpa using hc F _ _ (by simp [words, k.1.2]) (k.1.1 ▸ hv.1)

/-- STATUS: what the check accepts makes the curve, over units that mean their lanes. -/
theorem make_sound {R : ℕ} (ok : D.Ok C R) {P split T canon jobs lanes le load below zero head known U inl laws z z' tab tab' t r x y b} (d0 : dumpOk D 0 = true) (d1 : dumpOk D 1 = true) (c : fieldOk D T canon lanes le load below zero = true) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (hc : ∀ F e v, e.length = D.form.limbs → X.rep D.form.entryClass e v → X.rep 0 (canon.eval F e) v) (hv : Seam.Halves X D split)
    (hU : table D T canon load below zero 0 = U) (L : Lawful U inl laws) (hz : sizes D 0 = z) (hz' : sizes D 1 = z') (ht : T.length = t) (htab : entries D split t 0 = tab) (htab' : entries D split t 1 = tab') (hr : U.length = r)
    (hx : C.gx = x) (hy : C.gy = y) (hb' : D.consts.b = b)
    (un : Text.Units P T jobs) (out : (outsides (both D) r 0).all (fun u => (P.funcs.lookup u.name).isNone) = true)
    (cw : Walks P Text.rules (jobs.map (·.sum) ++ outsides (both D) r 0) (entry D head.length) (waysOk z z' tab tab' inl laws t (r + 1) x y b head known)) : Makes C X D P head known := by
  subst hl hU hz hz' ht htab htab' hr hx hy hb'
  simp only [fieldOk, Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨lc, wf⟩, n2⟩ := c
  obtain ⟨ws, ⟨⟨flip, hints⟩, more⟩, walked, c⟩ := cw
  obtain ⟨mo, c⟩ := Bool.and_eq_true_iff.1 c
  obtain ⟨⟨way, hint⟩, hm, c⟩ := List.any_eq_true.1 c
  simp only [Prep.sizes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨eπ, c2⟩, k0⟩, k1⟩, c4⟩, c7⟩, c7'⟩, c8⟩, c10⟩ := c
  replace c7' := of_decide_eq_true c7'
  rw [funext (Rope.over_eq c2)] at c7 c10
  beta_reduce at c7
  intro Y h control S B0 B1 m args w ld I pw
  obtain ⟨F, pre, G, GT, hs, hk⟩ := world (U := table D T canon load below zero 0) rfl un wf (List.all_eq_true.1 out) S
  have B : Text.Part F T.length (canon :: Seam.refs D.form.limbs (T.length + 1) 0 ++ extra D load below zero 0) := fun j g e => G _ g (by
    rw [table, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, e]; rfl)
  have M := hb F GT
  have zr (v : List W) (l : v.length = 9) : (F.fn (T.length + 18) v).getD 0 0 = if number v = 0 then 1 else 0 := by
    have e : words v (number9 0) = v := by rw [number9, ← List.range_eq_range']; exact Cert.Inv.range_map_getD l
    obtain ⟨u, a, b⟩ := Shows.at (fits_shows (E := zeroTree) (ι := fun _ => [number v]) (x := v) (fun H => by simp [zeroTree, Expect.isZero, SmallBase.Trace.RTree.map, Expect.f_map H, H.inp])
      n2 M (by simp [Given.Holds, Format.has, e]) (r := [[if number v = 0 then 1 else 0]]) fun ι' s => ⟨by simp, by
        show [Expect.isZero _ (ι' 0)] = _; rw [s 0 (by decide)]; rfl⟩) (j := 0) rfl
    rw [B 18 _ rfl]
    simp only [Arg.Holds, Format.has, if_true, ← b, words, List.map, number, List.getD_cons_zero, List.cons.injEq, and_true, mul_zero, add_zero] at a
    apply BitVec.eq_of_toNat_eq; rw [← a]; split <;> rfl
  have good := (walked way (List.of_mem_zip hm).1).good (Y := Y) pre Text.rules_ok hs
  have St := every_sats (k := 255) (c := 0) (j := 0) (t := .nil) (good.sats w) (by simp)
  have same := uses_sound (L.holds G mo) St c10
  have call := eπ ▸ good.follows m args w ld I pw
  replace St := fun f => site_sat (l := hint.sites) (f := f) St
  generalize sitesAt _ hint.sites = s at *
  obtain ⟨g, eg⟩ : ∃ g, g = way.fn := ⟨_, rfl⟩
  rw [show way.outs = g.outs from eg ▸ rfl] at *
  rw [Way.at, ← eg] at St same
  rw [← eg] at call
  clear good eg c2 c10
  have ee : g.eval F w = g.outs.map (·.eval (g.nodes F.fn w)) := rfl
  have ob (j) : (g.outs.getD j (.c 0)).eval (g.nodes F.fn w) = (g.eval F w).getD j 0 := atom_at ..
  obtain ⟨t0, a0⟩ := one_comb ok (by decide) d0 hv B lc hc zr St hk B0 ob k0 fun q hq => same q (List.mem_append_left _ hq)
  obtain ⟨t1, a1⟩ := one_comb ok (by decide) d1 hv B lc hc zr St (fun k => by rw [Nat.add_assoc _ _ k]; exact hk _) B1 ob k1 fun q hq => same q (List.mem_append_right _ hq)
  have le : 2 ≤ (g.eval F w).length := by simpa [Fn.eval] using c4
  refine ⟨_, call ?_, ?_, ?_, by simpa using a0, by simpa [Nat.add_assoc] using a1⟩
  · generalize g.eval F w = ev at *
    match ev, le with
    | _ :: _ :: _, _ => simpa using ⟨by simpa using t0, by simpa using t1⟩
  · rw [List.getD_eq_getElem?_getD] at c7 ⊢
    rw [List.getElem?_drop, ee, List.getElem?_map, show [!flip, !flip].length + (head.length + up (Seam.words D 0) + Seam.words D 1) = 2 + head.length + up (Seam.words D 0) + Seam.words D 1 by simp [Nat.add_assoc]]
    rw [List.getElem?_eq_getElem c7'] at c7 ⊢
    rw [Option.map_some, Option.getD_some, show g.outs[_] = _ from c7]; rfl
  · rw [ee, ← List.map_drop, ← List.map_take, show [!flip, !flip].length = 2 from rfl, c8, List.map_map]; rfl

theorem make_run {R : ℕ} (ok : D.Ok C R) {P split T canon jobs lanes le load below zero head known} (c : makeOk D P split T canon jobs lanes le load below zero C.gx C.gy head known = true) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (hc : ∀ F e v, e.length = D.form.limbs → X.rep D.form.entryClass e v → X.rep 0 (canon.eval F e) v) (hv : Seam.Halves X D split) : Makes C X D P head known := by
  simp only [makeOk, Bool.and_eq_true] at c
  exact make_sound ok c.1.1.1.1.1 c.1.1.1.1.2 c.1.1.1.2 hl hb hc hv rfl ⟨rfl, [], rfl, nofun⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl (.of c.1.1.2) c.1.2 (.of c.2)

/-- The call ends with status 1 whatever is outside the text, and the results that keep lists are these inputs or constants. -/
def Fails (P : Program) (u : Sum) (keep : List (ℕ × Atom)) : Prop := ∀ Y m args x, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
  ∃ o, Edge.Call P Y u.name args m (u.Gives m args o) ∧ o.getLast? = some 1 ∧ ∀ e ∈ keep, o.getD e.1 0 = e.2.eval (x.getD · 0)

theorem fails_walks {P u keep} (c : Walks P Text.rules [] u (keeps keep)) : Fails P u keep := by
  obtain ⟨ws, h, walked, c⟩ := c
  simp only [keeps, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at c
  obtain ⟨w, hw, ⟨⟨e, r⟩, l⟩, k⟩ := c
  intro Y m args x ld I pw
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (walked w hw).good (F := F) (Y := Y) (fun _ _ => trivial) Text.rules_ok (by simp)
  refine ⟨_, g.follows m args x ld I pw (by simp [e]), Text.last_word l ?_, fun q hq => ?_⟩
  · unfold lastWord at l
    cases z : w.outs <;> simp_all
  · rw [e, List.length_nil, List.drop_zero, show w.fn.eval F x = w.outs.map (·.eval (w.at F x)) from rfl, ← atom_at, ← Rope.over_eq r, same_eq (k q hq).1]
    exact Atom.eval_congr (fun i hi => Fn.nodes_in F w.fn x i hi) (show q.2.lt w.base = true by simpa using below_all (k q hq).2)

theorem fails {P u keep} (c : failsOk P u keep = true) : Fails P u keep := fails_walks (.of c)

end NistP.Small.Init
