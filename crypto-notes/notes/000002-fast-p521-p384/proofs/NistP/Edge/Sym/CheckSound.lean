import NistP.Edge.Sym.Sound
/-!
# A function that passes the check meets its summary
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {s t : S} {E : Env} {P : Program} {X : Outside} {m : Mem}

theorem Has.unique {b o ew n n'} (h : Has m b o ew n) (k : Has m b o ew n') : n = n' := by
  have := (Has.decode (q := ⟨b, 0, 0, o⟩) h).symm.trans (Has.decode (q := ⟨b, 0, 0, o⟩) k)
  cases this; rfl

theorem Ins.unique {objs} : ∀ {ps xs x y}, Ins m objs ps xs x → Ins m objs ps xs y → x = y
  | [], [], _, _, h, k => h.trans k.symm
  | [], _ :: _, _, _, h, _ => h.elim
  | .word :: _, [], _, _, h, _ | .arr .. :: _, [], _, _, h, _ | .num _ :: _, [], _, _, h, _ => h.elim
  | .word :: _, _ :: _, _, _, ⟨_, _, e, a, h⟩, ⟨_, _, e', a', k⟩ => by
    rw [e, e', h.unique k, BitVec.eq_of_toNat_eq (Val.int.inj (a.symm.trans a'))]
  | .num _ :: _, _ :: _, _, _, ⟨_, h⟩, ⟨_, k⟩ => h.unique k
  | .arr .. :: _, _ :: _, _, _, ⟨_, _, l, _, a, b, _, _, _, c, d, e, h⟩, ⟨_, _, l', _, a', b', _, _, _, c', d', e', k⟩ => by
    cases a.symm.trans a'; cases b.symm.trans b'
    rw [e, e', h.unique k, List.ext_getElem (c.trans c'.symm) fun i h1 h2 =>
      BitVec.eq_of_toNat_eq ((d i _ (List.getElem?_eq_getElem h1)).unique (d' i _ (List.getElem?_eq_getElem h2)))]

theorem Ins.mem {objs} : ∀ {ps xs x}, Ins m objs ps xs x → ∀ {i r w}, Param.arr i r w ∈ ps → ∃ p, (Param.arr i r w, Val.ptr p) ∈ ps.zip xs
  | [], [], _, _, _, _, _, c => nomatch c
  | [], _ :: _, _, h, _, _, _, _ => h.elim
  | .word :: _, [], _, h, _, _, _, _ | .arr .. :: _, [], _, h, _, _, _, _ | .num _ :: _, [], _, h, _, _, _, _ => h.elim
  | .word :: _, _ :: _, _, ⟨_, _, _, _, h⟩, _, _, _, c => by
    obtain ⟨p, k⟩ := h.mem ((List.mem_cons.1 c).resolve_left nofun)
    exact ⟨p, List.mem_cons_of_mem _ k⟩
  | .num _ :: _, _ :: _, _, ⟨_, h⟩, _, _, _, c => by
    obtain ⟨p, k⟩ := h.mem ((List.mem_cons.1 c).resolve_left nofun)
    exact ⟨p, List.mem_cons_of_mem _ k⟩
  | .arr .. :: _, _ :: _, _, ⟨_, p, _, _, _, b, _, _, _, _, _, _, h⟩, _, _, _, c => by
    rcases List.mem_cons.1 c with c | c
    · exact ⟨p, by rw [c, b]; exact List.mem_cons_self ..⟩
    · obtain ⟨p, k⟩ := h.mem c
      exact ⟨p, List.mem_cons_of_mem _ k⟩

theorem Ins.facts {objs} : ∀ {ps xs x}, Ins m objs ps xs x → ∀ {i r w p}, (Param.arr i r w, Val.ptr p) ∈ ps.zip xs →
    ∃ h l, objs[i]? = some h ∧ m.ok p h.len h.ew = true ∧ (h.out = true → m.opened p.blk = true) ∧ (w = true → h.out = true) ∧
      l.length = (if r then width h else 0) ∧ Words m p h.ew l
  | [], _, _, _, _, _, _, _, c => nomatch c
  | .word :: _, [], _, h, _, _, _, _, _ | .arr .. :: _, [], _, h, _, _, _, _, _ | .num _ :: _, [], _, h, _, _, _, _, _ => h.elim
  | .word :: _, _ :: _, _, ⟨_, _, _, _, h⟩, _, _, _, _, c => h.facts ((List.mem_cons.1 c).resolve_left nofun)
  | .num _ :: _, _ :: _, _, ⟨_, h⟩, _, _, _, _, c => h.facts ((List.mem_cons.1 c).resolve_left nofun)
  | .arr .. :: _, _ :: _, _, ⟨h', _, l, _, a, b, d, e, f, g, j, _, h⟩, _, _, _, _, c => by
    rcases List.mem_cons.1 c with c | c
    · cases c; cases b; exact ⟨h', l, a, d, e, f, g, j⟩
    · exact h.facts c

theorem pair_cases {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | _ :: _, .cons h k, a, b, ha, hb => by
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact .inl (ea.trans eb.symm)
    · exact .inr (.inl (ea ▸ h _ hb'))
    · exact .inr (.inr (eb ▸ h _ ha'))
    · exact pair_cases k ha' hb'

theorem Args.written : ∀ {ps args xs}, Args Γ σ s args xs →
    (written ps args).1 = (writtenVals ps xs).1 ∧ Args Γ σ s (written ps args).2 (writtenVals ps xs).2
  | [], _, _, _ => by simp [Sym.written, writtenVals, Args]
  | p :: ps, [], _, h => by rw [h.nil]; rcases p with _ | ⟨_, _, _ | _⟩ | _ <;> simp [Sym.written, writtenVals, Args]
  | p :: ps, a :: args, _, h => by
    obtain ⟨x, r, rfl, k1, k2⟩ := h.cons
    have ih := Args.written (ps := ps) k2
    rcases p with _ | ⟨_, _, _ | _⟩ | _
    · exact ih
    · exact ih
    · refine ⟨congrArg (_ :: ·) ih.1, congrArg (· + 1) ih.2.1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact k1
      · exact ih.2.2 y hy
    · exact ih

/-! ## The state at the start -/

theorem inputs_get {ew : Nat} : ∀ {n z i a}, (inputs ew z n)[i]? = some a → i < n ∧ a = ⟨.n (z + i), 256 ^ ew - 1, top⟩
  | 0, _, _, _, h => nomatch h
  | _ + 1, _, 0, _, h => by cases h; exact ⟨Nat.succ_pos _, rfl⟩
  | _ + 1, z, i + 1, _, h => by
    obtain ⟨h1, h2⟩ := inputs_get (z := z + 1) (i := i) h
    exact ⟨by omega, by rw [h2, Nat.add_right_comm]; rfl⟩

def valObjs (ps : List Param) (val : Nat → Shape → Nat → W) : List Shape → Nat → Nat → Nat → W
  | [], _, _, _ => 0
  | h :: r, j, z, y =>
    let n := bif isRead j ps then width h else 0
    if y < z + n then val j h (y - z) else valObjs ps val r (j + 1) (z + n) y

theorem startObjs_le {ps} : ∀ (objs j z), z ≤ (startObjs ps objs j z).2
  | [], _, _ => Nat.le_refl _
  | _ :: r, _, _ => Nat.le_trans (Nat.le_add_right ..) (startObjs_le r ..)

theorem startObjs_get {ps val} : ∀ (objs j z), (∀ y, z ≤ y → y < (startObjs ps objs j z).2 → σ y = valObjs ps val objs j z y) →
    ∀ k h, objs[k]? = some h → ∃ c, (startObjs ps objs j z).1.get (j + k) = some ⟨0, h.ew, h.len, h.out, c⟩ ∧
      ∀ i a, c.get i = some a → isRead (j + k) ps = true ∧ i < width h ∧ a.most = 256 ^ h.ew - 1 ∧ den σ a.v = val (j + k) h i
  | h :: r, j, z, hs, 0, _, e => by
    cases e
    refine ⟨_, by simp only [startObjs, Trie.get_set, Nat.add_zero, if_true]; rfl, fun i a hi => ?_⟩
    rw [Cells.get_lay] at hi
    split at hi
    case isFalse => cases hi
    rename_i h1
    replace h1 := h1.2
    cases hi
    revert h1; generalize i = k; intro h1
    have le := startObjs_le (ps := ps) r (j + 1) (z + bif isRead j ps then width h else 0)
    have := hs (z + k) (by omega) (by simp only [startObjs]; omega)
    simp only [valObjs, if_pos (Nat.add_lt_add_left h1 z), Nat.add_sub_cancel_left] at this
    simp only [Nat.add_zero, Nat.add_eq, Nat.sub_eq, Nat.sub_zero, Nat.add_comm k z]
    cases c : isRead j ps <;> rw [c] at h1
    · cases h1
    · exact ⟨rfl, h1, trivial, this⟩
  | h :: r, j, z, hs, k + 1, h', e => by
    obtain ⟨c, h1, h2⟩ := startObjs_get r (j + 1) (z + bif isRead j ps then width h else 0) (fun y a b => by
      rw [hs y (by omega) b, valObjs, if_neg (by omega)]) k h' (by simpa using e)
    rw [show j + 1 + k = j + (k + 1) by omega] at h1 h2
    exact ⟨c, by simp only [startObjs, Trie.get_set]; rw [if_neg (by omega)]; exact h1, h2⟩

def valArgs : List Param → List Val → Nat → Nat → W
  | .word :: ps, x :: xs, z, y => if y = z then BitVec.ofNat 64 (x.nat.getD 0) else valArgs ps xs (z + 1) y
  | _ :: ps, _ :: xs, z, y => valArgs ps xs z y
  | _, _, _, _ => 0

theorem startArgs_le {objs} : ∀ (ps z), z ≤ (startArgs objs ps z).2
  | [], _ => Nat.le_refl _
  | .word :: ps, _ => Nat.le_trans (Nat.le_succ _) (startArgs_le ps _)
  | .arr .. :: ps, _ | .num _ :: ps, _ => startArgs_le ps _

theorem startArgs_is (fr : 0 < s.fresh) {ps : List Param} : ∀ {xs x z}, Ins Γ.m0 Γ.objs ps xs x →
    (∀ i r w p, (Param.arr i r w, Val.ptr p) ∈ ps.zip xs → p.blk = Γ.blk i ∧ p.off = Γ.off i) →
    (∀ y, z ≤ y → y < (startArgs Γ.objs ps z).2 → σ y = valArgs ps xs z y) → Args Γ σ s (startArgs Γ.objs ps z).1 xs := by
  induction ps with
  | nil =>
    intro xs x z h _ _
    cases xs with
    | nil => exact ⟨rfl, fun _ h => nomatch h⟩
    | cons => exact h.elim
  | cons p ps ih =>
    intro xs x z h hp hs
    cases xs with
    | nil => cases p <;> exact h.elim
    | cons x0 xs =>
      have tl := fun i r w q c => hp i r w q (List.mem_cons_of_mem _ c)
      cases p with
      | word =>
        obtain ⟨w, _, _, a, h⟩ := h
        have ih := ih (z := z + 1) h tl fun y a b => by rw [hs y (by omega) b, valArgs, if_neg (by omega)]
        refine ⟨congrArg (· + 1) ih.1, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · have := hs z (Nat.le_refl _) (startArgs_le ps (z + 1))
          rw [valArgs, if_pos rfl, a, Val.nat, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
          exact ⟨w.toNat, a, congrArg BitVec.toNat this.symm, le_top w⟩
        · exact ih.2 y hy
      | num n =>
        have ih := ih (z := z) h.2 tl hs
        refine ⟨congrArg (· + 1) ih.1, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h.1
        · exact ih.2 y hy
      | arr i r w =>
        obtain ⟨h', p, _, _, a, b, ok, _, _, _, _, _, h⟩ := h
        have ih := ih (z := z) h tl hs
        refine ⟨congrArg (· + 1) ih.1, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · obtain ⟨e1, e2⟩ := hp i r w p (b ▸ List.mem_cons_self ..)
          obtain ⟨o1, o2, o3, o4, -⟩ := (Mem.ok_iff ..).1 ok
          have lt : i < Γ.nArg := (List.getElem?_eq_some_iff.1 a).1
          refine ⟨fr, fun _ => ⟨p, b, ?_⟩⟩
          simp only [Ctx.At, Ctx.blkOf, Ctx.offOf, if_pos lt, List.getD_eq_getElem?_getD, a, Option.getD_some, ← e1, ← e2]
          exact ⟨trivial, rfl, o2, o3, .inr ⟨trivial, o1, o4⟩, nofun⟩
        · exact ih.2 y hy

theorem holds_total {b : Bld} (h : b.Holds (total F) σ) (k : ∀ i x, F.pre i x) : b.Holds F σ := fun e he => by
  obtain ⟨h1, h2⟩ := h e he
  revert h1 h2
  cases e.2 <;> intro h1 h2 <;> first | exact ⟨h1, h2⟩ | exact ⟨h1, k _ _⟩

theorem shaped_spec {u : Sum} (h : shaped u = true) {j o} (e : u.objs[j]? = some o) :
    0 < o.ew ∧ o.len % o.ew = 0 ∧ ∃ r w, Param.arr j r w ∈ u.params ∧ (o.out = true → w = true) := by
  have := List.all_eq_true.1 h (o, j) (List.mem_zipIdx_iff_getElem?.2 e)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.any_eq_true] at this
  obtain ⟨⟨⟨h1, -⟩, h2⟩, p, h3, h4⟩ := this
  cases p with
  | word | num _ => cases h4
  | arr i r w =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h4
    exact ⟨h1, h2, r, w, h4.1 ▸ h3, fun c => h4.2.resolve_right (by simp [c])⟩

theorem guard_some {p : Prop} [Decidable p] {u} (h : (guard p : Option Unit) = some u) : p := by
  by_cases c : p
  · exact c
  · simp [guard, c] at h

theorem whole_sound (O : E.Ok P X F) (hw : E.wins = []) (ht : E.tabs = []) {u : Sum} {fuel ins outs} (e : whole E u fuel = some (ins, outs, t)) {b : Bld} (lb : t.b.le b)
    (fin : finish b = true) {xs x} (ld : P.Loaded m) (I : Ins m u.objs u.params xs x) (pw : (u.params.zip xs).Pairwise (PairOk u)) :
    ∃ σ, b.Holds F σ ∧ ins.map (den σ) = x ∧ (den σ t.fault = 0 →
      Call P X u.name xs m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u xs) ∧
        ∃ y, outs.map (den σ) = y ++ (if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
          Ins m' u.objs (writtenVals u.params xs).1 (writtenVals u.params xs).2 y ∧
          (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset)) := by
  simp only [whole, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, c, ⟨⟨ins', outs'⟩, t'⟩, e, rfl, rfl, rfl⟩ := e
  replace c := guard_some c
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at c
  obtain ⟨⟨⟨sh, -⟩, na⟩, ov⟩ := c
  -- the places of the objects
  have place : ∀ i, ∃ p : Ptr, (∃ r w q, (Param.arr i r w, Val.ptr q) ∈ u.params.zip xs) →
      ∃ r w, (Param.arr i r w, Val.ptr p) ∈ u.params.zip xs := fun i => by
    by_cases h : ∃ r w q, (Param.arr i r w, Val.ptr q) ∈ u.params.zip xs
    · obtain ⟨r, w, q, h⟩ := h; exact ⟨q, fun _ => ⟨r, w, h⟩⟩
    · exact ⟨default, fun c => (h c).elim⟩
  obtain ⟨pt, hpt⟩ := Classical.axiomOfChoice place
  let Γ : Ctx := { m0 := m, objs := u.objs, blk := fun i => (pt i).blk, off := fun i => (pt i).off }
  have same : ∀ i r w p, (Param.arr i r w, Val.ptr p) ∈ u.params.zip xs → p.blk = Γ.blk i ∧ p.off = Γ.off i := fun i r w p h => by
    obtain ⟨r', w', h'⟩ := hpt i ⟨r, w, p, h⟩
    obtain ⟨o, _, eo, -⟩ := I.facts h
    rcases pair_cases pw h h' with c | c | c
    · cases c; exact ⟨rfl, rfl⟩
    · exact (c _ _ _ _ _ _ _ _ _ _ rfl rfl eo eo).1 rfl
    · exact ((c _ _ _ _ _ _ _ _ _ _ rfl rfl eo eo).1 rfl).imp Eq.symm Eq.symm
  have own : ∀ j o, u.objs[j]? = some o → ∃ r w, (Param.arr j r w, Val.ptr (pt j)) ∈ u.params.zip xs ∧ m.ok (pt j) o.len o.ew = true ∧
      (o.out = true → m.opened (pt j).blk = true) := fun j o eo => by
    obtain ⟨-, -, r, w, h, -⟩ := shaped_spec sh eo
    obtain ⟨q, h⟩ := I.mem h
    obtain ⟨r', w', h'⟩ := hpt j ⟨r, w, q, h⟩
    obtain ⟨o', _, eo', h1, h2, -⟩ := I.facts h'
    cases eo.symm.trans eo'
    exact ⟨r', w', h', h1, h2⟩
  have G : Γ.Ok E P := ⟨ld, na, fun j o eo => by
      obtain ⟨_, _, -, h, -⟩ := own j o eo; exact ((Mem.ok_iff ..).1 h).1, fun i j h h' a a' n o1 o2 => by
    obtain ⟨_, _, k, -⟩ := own i h a
    obtain ⟨_, _, k', -⟩ := own j h' a'
    rcases pair_cases pw k k' with c | c | c
    · cases c; exact (n rfl).elim
    · have := (c _ _ _ _ _ _ _ _ _ _ rfl rfl a a').2 n o1 (ov ▸ o2)
      simpa only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, or_assoc] using this
    · have := (c _ _ _ _ _ _ _ _ _ _ rfl rfl a' a).2 (Ne.symm n) o1.symm ((ov ▸ o2).imp id And.symm)
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, or_assoc] at this
      exact this.imp Ne.symm Or.symm, by simp [hw], by simp [ht]⟩
  -- the values of the inputs
  have vals : ∀ j : Nat × Shape × Nat, ∃ w : W, (∃ w : W, Has m (Γ.blk j.1) (Γ.off j.1 + j.2.1.ew * j.2.2) j.2.1.ew w.toNat) →
      Has m (Γ.blk j.1) (Γ.off j.1 + j.2.1.ew * j.2.2) j.2.1.ew w.toNat := fun j => by
    by_cases h : ∃ w : W, Has m (Γ.blk j.1) (Γ.off j.1 + j.2.1.ew * j.2.2) j.2.1.ew w.toNat
    · obtain ⟨w, h⟩ := h; exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun c => (h c).elim⟩
  obtain ⟨val, hval⟩ := Classical.axiomOfChoice vals
  generalize ho : startObjs u.params u.objs 0 0 = so at e
  generalize ha : startArgs u.objs u.params so.2 = sa at e
  let f : Nat → W := fun y => if y < so.2 then valObjs u.params (fun j h i => val (j, h, i)) u.objs 0 0 y else valArgs u.params xs so.2 y
  let σ := Fn.nodes F.fn ⟨b.base, b.body, []⟩ ((List.range sa.2).map f)
  have hb : b.Holds F σ := holds_total (finish_holds fin [] _) O.total
  replace e := bind_some e
  obtain ⟨ins, _, e1, e⟩ := e
  obtain ⟨b1, rfl, l1, k1⟩ := lift_good e1 (fitArgs_good (σ := σ) O G _ _ _)
  replace e := bind_some e
  obtain ⟨rv, s2, e2, e⟩ := e
  obtain ⟨l2, k2⟩ := call_sound O e2
  replace e := bind_some e
  obtain ⟨_, s3, e3, e⟩ := e
  obtain ⟨c3, q3⟩ := need_some e3
  rw [q3] at e
  replace e := bind_some e
  obtain ⟨outs, _, e4, e⟩ := e
  obtain ⟨b4, rfl, l4, k4⟩ := lift_good e4 (fitArgs_good (σ := σ) O G _ _ _)
  have last : ∃ b5, t' = { s2 with b := b5 } ∧ b4.le b5 ∧ ins' = ins ∧ (b5.Holds F σ → ∀ x, rv.Is Γ σ s2 x →
      outs'.map (den σ) = outs.map (den σ) ++ (if u.ret then [BitVec.ofNat 64 (x.nat.getD 0)] else []) ∧
      (if u.ret then ∃ w : W, x = .int w.toNat else x = .unset)) := by
    cases hr : u.ret <;> simp only [hr, cond_true, cond_false] at e
    · replace e := bind_some e
      obtain ⟨_, _, e5, e⟩ := e
      obtain ⟨c5, rfl⟩ := check_some e5
      obtain ⟨e6, rfl⟩ := pure_some e
      cases e6; cases eq_of_beq c5
      exact ⟨b4, rfl, Bld.le_refl _, rfl, fun _ x h => ⟨by simp, h⟩⟩
    · replace e := bind_some e
      obtain ⟨a, _, e5, e⟩ := e
      obtain ⟨b5, rfl, l5, k5⟩ := lift_good e5 (num_good (F := F) (σ := σ) _)
      obtain ⟨e6, rfl⟩ := pure_some e
      cases e6
      refine ⟨b5, rfl, l5, rfl, fun c x h => ?_⟩
      obtain ⟨n, rfl, hn⟩ := k5 c Γ s2 x h
      exact ⟨by simp [Val.nat, hn.1], _, congrArg _ hn.1⟩
  obtain ⟨b5, rfl, l5, rfl, k5⟩ := last
  have h5 := hb.mono lb
  have h4 := h5.mono l5
  have h2 := h4.mono l4
  have base : b.base = sa.2 := lb.1.trans (l5.1.trans (l4.1.trans (l2.b.1.trans l1.1)))
  have hσ : ∀ y, y < sa.2 → σ y = f y := fun y hy => by
    rw [show σ y = _ from Fn.nodes_in F ⟨b.base, b.body, []⟩ _ y (base ▸ hy)]
    simp [hy]
  have le : so.2 ≤ sa.2 := ha ▸ startArgs_le ..
  have A : Args Γ σ ⟨Bld.init sa.2, cst 0, [], .nil, 0, so.1, u.objs.length, 1, []⟩ sa.1 xs :=
    ha ▸ startArgs_is (Γ := Γ) Nat.one_pos I same fun y a c => by rw [hσ y (ha ▸ c)]; exact if_neg (by omega)
  have R : Rel Γ σ ⟨Bld.init sa.2, cst 0, [], .nil, 0, so.1, u.objs.length, 1, []⟩ #[] m := by
    refine ⟨⟨rfl, fun _ _ h => nomatch h⟩, ⟨Nat.le_refl _, by simp [Γ, Ctx.nArg]⟩, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun j hj => ?_, nofun⟩
    have eo := List.getElem?_eq_getElem (l := u.objs) hj
    generalize u.objs[j] = o at eo
    obtain ⟨c, h1, h2⟩ := startObjs_get (σ := σ) (ps := u.params) (val := fun j h i => val (j, h, i)) u.objs 0 0
      (fun y _ c => by rw [ho] at c; rw [hσ y (by omega)]; exact if_pos c) j o eo
    rw [ho, Nat.zero_add] at h1
    rw [Nat.zero_add] at h2
    obtain ⟨s1, s2, -⟩ := shaped_spec sh eo
    obtain ⟨_, _, -, ok, op⟩ := own j o eo
    obtain ⟨o1, o2, o3, o4, o5⟩ := (Mem.ok_iff ..).1 ok
    have lt : j < Γ.nArg := hj
    refine ⟨_, h1, Nat.one_pos, ?_, fun i a hi => ?_⟩
    · simp only [Ctx.Placed, Ctx.blkOf, Ctx.offOf, if_pos lt]
      refine ⟨s1, o1, Nat.le_trans o3 o4, o5, ?_, eo⟩
      cases c : o.out
      · rfl
      · exact op c
    · obtain ⟨a1, a2, a3, a4⟩ := h2 i a hi
      simp only [isRead, List.any_eq_true] at a1
      obtain ⟨p, hp, a1⟩ := a1
      cases p with
      | word | num _ => cases a1
      | arr i' r w =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at a1
      obtain ⟨rfl, rfl⟩ := a1
      obtain ⟨q, hq⟩ := I.mem hp
      obtain ⟨o', l, eo', -, -, -, hl, hw⟩ := I.facts hq
      cases eo.symm.trans eo'
      have lt' : i < l.length := by rw [hl]; exact a2
      have has := hw i _ (List.getElem?_eq_getElem lt')
      rw [(same _ _ _ _ hq).1, (same _ _ _ _ hq).2] at has
      have has := hval (i', o, i) ⟨_, has⟩
      simp only [Ctx.blkOf, Ctx.offOf, if_pos lt]
      refine ⟨?_, _, ⟨by rw [a4], by have := has.1; rw [a3]; dsimp only at this; omega⟩, has⟩
      have : o.ew * (i + 1) ≤ o.ew * width o := Nat.mul_le_mul_left _ a2
      rw [width, mul_div_of s2] at this
      rwa [Nat.mul_comm]
  refine ⟨σ, hb, (k1 (h2.mono l2.b) _ _ _ R A).unique I, fun z => ?_⟩
  refine (k2 Γ σ #[] m xs G ⟨h2, z⟩ (R.withB b1 _) (A.mono (Le.withB (F := F) l1))).mono ?_
  rintro x' m' ⟨R', hx⟩
  obtain ⟨w1, w2⟩ := Args.written (ps := u.params) ((A.mono (Le.withB (F := F) l1)).mono l2)
  obtain ⟨r1, r2⟩ := k5 h5 x' hx
  refine ⟨by rw [R'.size.2, Nat.eq_of_beq_eq_true c3]; simp [Γ, Ctx.nArg], fun b hb => ⟨(R'.frame b hb).1, fun o c => (R'.frame b hb).2 o ?_⟩,
    _, r1, w1 ▸ k4 h4 _ _ _ R' w2, r2⟩
  rintro ⟨j, h, a1, a2, a3, a4, a5⟩
  obtain ⟨-, -, r, w, h1, h2⟩ := shaped_spec sh a1
  cases h2 a2
  obtain ⟨q, hq⟩ := I.mem h1
  obtain ⟨e1, e2⟩ := same _ _ _ _ hq
  exact c ⟨j, r, q, h, hq, a1, a3.trans e1.symm, e2 ▸ a4, e2 ▸ a5⟩

theorem agrees_good (g : Fn) (gf : Option Fn) (ins outs : List SV) (fault : SV) {b u b'} (e : agrees g gf ins outs fault b = some (u, b')) :
    b.le b' ∧ finish b' = true ∧ ∀ σ, b'.Holds F σ → outs.map (den σ) = g.eval F (ins.map (den σ)) ∧
      match gf with
      | some g => [den σ fault] = g.eval F (ins.map (den σ))
      | none => den σ fault = 0 := by
  replace e := bind_some e
  obtain ⟨y, b1, e1, e⟩ := e
  replace e := bind_some e
  obtain ⟨z, b2, e2, e⟩ := e
  replace e := bind_some e
  obtain ⟨_, _, e3, e⟩ := e
  obtain ⟨rfl, rfl⟩ := check_some e3
  have g1 := fun σ => inline_good (F := F) (σ := σ) _ _ _ _ _ e1
  have g2 := fun σ => sameAll_good (F := F) (σ := σ) _ _ _ _ _ e2
  have l2 := Bld.le_trans (g1 fun _ => 0).1 (g2 fun _ => 0).1
  have k := fun σ (h : Bld.Holds F σ _) => ((g2 σ).2 h rfl).trans ((g1 σ).2 (h.mono (g2 σ).1))
  cases gf with
  | none =>
    replace e := bind_some e
    obtain ⟨_, _, e4, e⟩ := e
    obtain ⟨c, rfl⟩ := check_some e4
    replace e := bind_some e
    obtain ⟨_, _, e5, e⟩ := e
    obtain ⟨rfl, rfl⟩ := peek_some e5
    obtain ⟨d, rfl⟩ := check_some e
    exact ⟨l2, d, fun σ h => ⟨k σ h, by cases eq_of_beq c; rfl⟩⟩
  | some g' =>
    replace e := bind_some e
    obtain ⟨y, b3, e4, e⟩ := e
    replace e := bind_some e
    obtain ⟨z, b4, e5, e⟩ := e
    replace e := bind_some e
    obtain ⟨_, _, e6, e⟩ := e
    obtain ⟨rfl, rfl⟩ := check_some e6
    replace e := bind_some e
    obtain ⟨_, _, e7, e⟩ := e
    obtain ⟨rfl, rfl⟩ := peek_some e7
    obtain ⟨d, rfl⟩ := check_some e
    have g4 := fun σ => inline_good (F := F) (σ := σ) _ _ _ _ _ e4
    have g5 := fun σ => sameAll_good (F := F) (σ := σ) _ _ _ _ _ e5
    have l5 := Bld.le_trans (g4 fun _ => 0).1 (g5 fun _ => 0).1
    exact ⟨Bld.le_trans l2 l5, d, fun σ h => ⟨k σ (h.mono l5), ((g5 σ).2 h rfl).trans ((g4 σ).2 (h.mono (g5 σ).1))⟩⟩

/-- The numbers of the table mean its functions. -/
def Means (F : Calls) (T : Table) : Prop := (∀ i x, F.pre i x) ∧ ∀ i g, fnAt T i = some g → ∀ x, F.fn i x = g.eval F x

theorem Means.of {T : Table} (h : Implements F T) : Means (total F) T :=
  ⟨fun _ _ => trivial, fun i g e x => (h i g (by simpa [fnAt, Option.join_eq_some_iff] using e) x).1⟩

theorem faultAt_some {T : Table} {f r} (e : faultAt T f = some r) : r.map Prod.fst = f ∧ ∀ g, r = some g → fnAt T g.1 = some g.2 := by
  cases f with
  | none => cases e; exact ⟨rfl, nofun⟩
  | some i =>
    obtain ⟨g, h, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨rfl, fun _ c => by cases c; exact h⟩

theorem turnsOf_ok {T : Table} (M : Means F T) : ∀ {l k r}, turnsOf T l k = some r → ∀ u ∈ r, u.Ok F
  | [], _, _, e => by cases e; exact nofun
  | x :: l, k, r, e => by
    simp only [turnsOf, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨g, e1, f, e2, r', e3, rfl⟩ := e
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨M.2 _ _ e1, fun g c => M.2 _ _ ((faultAt_some e2).2 g c)⟩
    · exact turnsOf_ok M e3 u hu

structure Base.Of (B : Base) (P : Program) (F : Calls) : Prop where
  funcs : B.funcs = P.funcs
  globs : B.globs = globsOf P.data 0
  rules : ∀ u ∈ B.rules, u.Ok F

theorem checkJob_sound {B : Base} {T : Table} {sums j} (hB : B.Of P F) (M : Means F T) (hs : ∀ u ∈ sums, u.Holds P X F)
    (e : checkJob B T sums j = true) : j.sum.Holds P X F := by
  intro m xs x ld I pw hf
  simp only [checkJob, bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at e
  obtain ⟨⟨_, b⟩, g, e1, gf, e2, tu, e3, ⟨ins, outs, t⟩, e4, e5⟩ := e
  have O : (B.env sums j.sum tu).Ok P X F := ⟨M.1, hB.funcs, fun g o e => globsOf_ok (hB.globs ▸ e),
    fun u h => hs u (List.mem_filter.1 h).1, hB.rules, turnsOf_ok M e3, nofun⟩
  obtain ⟨l, fin, k⟩ := agrees_good (F := F) _ _ _ _ _ e5
  obtain ⟨σ, hb, rfl, c⟩ := whole_sound O rfl rfl e4 l fin ld I pw
  obtain ⟨k1, k2⟩ := k σ hb
  rw [M.2 _ _ e1, ← k1]
  refine c ?_
  obtain ⟨f1, f2⟩ := faultAt_some e2
  cases gf with
  | none => exact k2
  | some gf =>
    have := hf gf.1 f1.symm
    rw [M.2 _ _ (f2 _ rfl), ← show _ = gf.2.eval F _ from k2] at this
    exact this

theorem checkJobs_sound {B : Base} {T : Table} (hB : B.Of P F) (M : Means F T) : ∀ {jobs sums}, (∀ u ∈ sums, u.Holds P X F) →
    checkJobs B T sums jobs = true → ∀ j ∈ jobs, j.sum.Holds P X F
  | [], _, _, _ => nofun
  | j :: r, sums, hs, e => by
    simp only [checkJobs, Bool.and_eq_true] at e
    have h := checkJob_sound hB M hs e.1
    intro j' hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h
    · exact checkJobs_sound hB M (fun u hu => (List.mem_append.1 hu).elim (hs u) fun c => by cases List.mem_singleton.1 c; exact h) e.2 j' hj

end NistP.Edge.Sym
