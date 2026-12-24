import NistP.Small.Step.Ops
/-! # The operations on operands that have been computed -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint

section
variable (P : Program) (X : Outside)
/-- The operations of the language; the last operand comes first. -/
noncomputable def applyC : Head → List Val → M Val
  | .set x, [v] => do Edge.assign x v; pure v
  | .bin o t, [b, a] => do let a ← must a.nat; let b ← must b.nat; let r ← must (o.eval t a b); see (o.shows a b r); pure (.int r)
  | .cast s t, [a] => do let a ← must a.nat; pure (.int (t.pat (s.val a)))
  | .step size t, [i, p] => do
    let p ← must p.place
    let i ← must i.nat
    if p.lo ≤ p.off + size * t.val i ∧ p.off + size * t.val i ≤ p.hi then pure (.ptr { p with off := (p.off + size * t.val i).toNat }) else stuck
  | .narrow, [n, p] => do
    let p ← must p.place
    let n ← must n.nat
    if p.lo ≤ p.off ∧ p.off + n ≤ p.hi then pure (.ptr { p with lo := p.off, hi := p.off + n }) else stuck
  | .span, [p] => do let p ← must p.place; pure (.int (p.hi - p.off))
  | .load n, [p] => do let p ← must p.place; must (decode (← fetch p n n))
  | .store n, [v, p] => do let p ← must p.place; Edge.put p (← must (encode n v)) n; pure v
  | .probe n, [p] => do let p ← must p.place; let _ ← fetch p n n; pure .unset
  | .copy over, [n, s, d] => do
    let d ← must d.place
    let s ← must s.place
    let n ← must n.nat
    if over || d.apart n s n then do Edge.put d (← fetch s n 1) 1; pure (.ptr d) else stuck
  | .fill, [n, v, d] => do
    let d ← must d.place
    let v ← must v.nat
    let n ← must n.nat
    Edge.put d (.replicate n (.byte (UInt8.ofNat v))) 1; pure (.ptr d)
  | .apart, [k, q, n, p] => do
    let p ← must p.place
    let n ← must n.nat
    let q ← must q.place
    let k ← must k.nat
    if p.apart n q k then pure .unset else stuck
  | .alloca, [n] => do let n ← must n.nat; see [.word n]; Edge.birth n 16
  | .ret, [v] => throw (.ret v)
  | .call f, l => means.call P X f l.reverse
  | _, _ => stuck
end

variable {P : Program} {X : Outside} {E : Env}

theorem pub_level {v : V} {x y : Val} (h : v.R x y) (o : v.open = true) : x = y := A.R.eq h (open_toA v ▸ o)
theorem level_V {c : Bool} {x y : Val} (h : c = true → x = y) : (V.level c).R x y := by unfold V.R; rw [level_toA]; exact level_R h
theorem lax {α : Type} {a g : α} (e : (bif E.strict then none else some a) = some g) : E.strict = false := by cases h : E.strict <;> simp_all
theorem not_strict {p : Prop} (h : E.strict = false) : E.strict = true → p := fun k => by simp [h] at k

theorem set_does {i v u w} (r : V.R v u w) : Does E.strict E.nD (setA i v) (applyC P X (.set i) [u]) (applyC P X (.set i) [w]) := fun s go g x y R e => by
  unfold setA at e; plainly at e
  split at e <;> [rename_i c; cases e]
  rw [setter_eq] at e
  simp only [applyC, bind_run, Edge.assign, act_run, R.vars.1, R.vars.2.1, c, if_true, Option.map_some]
  refine .ok ⟨_, _, e, r, ⟨by simpa using R.vars.1, by simpa using R.vars.2.1, R.vars.2.2.1, fun j => ?_⟩, R.mem, R.seen⟩
  have := R.vars.2.2.2 j; have := R.vars.1; have := R.vars.2.1
  show ((s.vars.set i v).get j).R _ _
  rw [Many.get_set _ _ _ (Nat.lt_of_lt_of_le c R.vars.2.2.1)]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at *
  by_cases e : i = j
  · subst e; simp [*]
  · simpa [e, Ne.symm e]

theorem bin_does {o t a b u u' w w'} (ra : V.R a u u') (rb : V.R b w w') : Does E.strict E.nD (binA E o t a b) (applyC P X (.bin o t) [w, u]) (applyC P X (.bin o t) [w', u']) := fun s go g x y R e => by
  have un (e : unknown E o a b s go = some g) (k : (∀ i, a ≠ .int i) ∨ ∀ i, b ≠ .int i) : Ends E.strict (After E.strict E.nD go g) (applyC P X (.bin o t) [w, u] x) (applyC P X (.bin o t) [w', u'] y) := by
    unfold unknown at e; plainly at e
    split at e <;> [rename_i c; cases e]
    have l : E.strict = false := by simpa using c.1
    refine .must (not_strict l) fun i i' e1 e3 => .must (not_strict l) fun j j' e2 e4 => .must (not_strict l) fun r r' f f' => ?_
    obtain ⟨h1, h2⟩ := binary_sound (u := level (a.toA.open && b.toA.open)) ra rb e1 e2 e3 e4 (by
      unfold binary
      split
      · rename_i p q; rcases k with k | k <;> [cases a; cases b] <;> simp_all [nat, V.toA, A.get, Val.nat]
      · rw [if_pos c.2]) f f'
    rw [h1]
    exact .see (.ok ⟨_, _, e, by unfold V.R; rwa [level_toA, ← open_toA, ← open_toA], R.see _⟩)
  unfold binA at e
  split at e <;> [split at e; exact un e (.inl ‹_›)] <;> [skip; exact un e (.inr ‹_›)]
  obtain ⟨rfl, rfl⟩ := ra.int; obtain ⟨rfl, rfl⟩ := rb.int
  rw [opOf_eq] at e
  obtain ⟨r, f, e⟩ := Option.bind_eq_some_iff.1 e
  refine .some' (.some' ?_)
  rw [f]
  rw [force_eq] at e
  exact .some' (.see (.ok ⟨_, _, e, ⟨rfl, rfl⟩, R.see _⟩))

theorem cast_does {f t a u u'} (ra : V.R a u u') : Does E.strict E.nD (castA E f t a) (applyC P X (.cast f t) [u]) (applyC P X (.cast f t) [u']) := fun s go g x y R e => by
  unfold castA at e
  split at e
  · obtain ⟨rfl, rfl⟩ := ra.int
    rw [force_eq, castOf_eq] at e
    exact .some' (.ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩)
  · cases l : E.strict <;> rw [l] at e <;> [skip; cases e]
    exact .must nofun fun i j e1 e2 => .ok ⟨_, _, e, level_V fun o => by have := pub_level ra o; simp_all, l ▸ R⟩

theorem step_does {k t p i u u' w w'} (rp : V.R p u u') (ri : V.R i w w') : Does E.strict E.nD (stepA k t p i) (applyC P X (.step k t) [w, u]) (applyC P X (.step k t) [w', u']) := fun s go g x y R e => by
  unfold stepA at e
  split at e <;> [split at e; cases e] <;> [skip; cases e]
  obtain ⟨rfl, rfl⟩ := rp.ptr; obtain ⟨rfl, rfl⟩ := ri.int
  obtain ⟨o, h, e⟩ := stepOf_some e
  plainly at e
  split at e <;> [split at e; cases e] <;> [skip; cases e]
  refine .some' (.some' ?_)
  rw [h, if_pos ⟨by omega, by omega⟩]
  exact .ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩

theorem narrow_does {p n u u' w w'} (rp : V.R p u u') (rn : V.R n w w') : Does E.strict E.nD (narrowA p n) (applyC P X .narrow [w, u]) (applyC P X .narrow [w', u']) := fun s go g x y R e => by
  unfold narrowA at e
  split at e <;> [split at e; cases e] <;> [skip; cases e]
  obtain ⟨rfl, rfl⟩ := rp.ptr; obtain ⟨rfl, rfl⟩ := rn.int
  rw [force_eq] at e; plainly at e
  split at e <;> [split at e; cases e] <;> [skip; cases e]
  refine .some' (.some' ?_)
  rw [if_pos ⟨‹_›, ‹_›⟩]
  exact .ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩

theorem span_does {p u u'} (rp : V.R p u u') : Does E.strict E.nD (spanA p) (applyC P X .span [u]) (applyC P X .span [u']) := fun s go g x y R e => by
  unfold spanA at e
  split at e <;> [skip; cases e]
  obtain ⟨rfl, rfl⟩ := rp.ptr
  rw [force_eq] at e
  exact .some' (.ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩)

theorem sure_some {o s go g} (e : sure E o s go = some g) : ∃ r, o = some r ∧ (E.strict = true → ∃ v, r.toA = .known v) ∧ go r s = some g := by
  unfold sure at e
  split at e
  · exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, by rwa [force_eq] at e⟩
  · cases l : E.strict <;> rw [l] at e <;> [exact ⟨_, rfl, nofun, e⟩; cases e]
  · cases l : E.strict <;> rw [l] at e <;> [exact ⟨_, rfl, nofun, e⟩; cases e]
  · rename_i v _ _ _; exact ⟨_, rfl, fun _ => by cases v <;> simp_all [V.toA], e⟩
  · cases e

theorem load_does {n p u u'} (rp : V.R p u u') : Does E.strict E.nD (loadA E n p) (applyC P X (.load n) [u]) (applyC P X (.load n) [u']) := fun s go g x y R e => by
  unfold loadA at e
  split at e <;> [rename_i p; cases e]
  obtain ⟨rfl, rfl⟩ := rp.ptr
  plainly at e
  split at e <;> [rename_i hb; cases e]
  obtain ⟨r, e1, e2, e⟩ := sure_some e
  replace e1 : (reading n).run (s.heap.t.get p.blk) p = some r := e1
  obtain ⟨o, L⟩ : (s.heap.t.get p.blk).ok p n n = true ∧ Loads n (fun i => (s.heap.t.get p.blk).cell (p.off + i)) r := by
    unfold reading at e1; plainly at e1
    split at e1 <;> dsimp only at e1 <;> split at e1 <;> [skip; cases e1; skip; cases e1] <;> rename_i c
    · subst n; have := ok_iff (ok_of_ok8 c); exact ⟨ok_of_ok8 c, load8_spec e1 (by omega) (by omega)⟩
    · have := ok_iff c; exact ⟨c, load_spec e1 (by omega)⟩
  refine .some' (fetch_ends R hb o fun x' y' R' _ _ => ?_)
  obtain ⟨l1, l2⟩ := L (x.mem.read p n) (y.mem.read p n) (by simp) (by simp) fun i hi => by simpa [Mem.read, hi] using R.mem.cells _ hb (p.off + i)
  rw [← bind_pure (must (decode _)), ← bind_pure (must (decode (y.mem.read p n)))]
  exact .must (fun c => by obtain ⟨v, k⟩ := e2 c; simp [l1 v k]) fun a b ea eb => .ok ⟨_, _, e, l2 _ _ ea eb, R'⟩

theorem store_does {n p v u u' w w'} (rp : V.R p u u') (rv : V.R v w w') : Does E.strict E.nD (storeA E n p v) (applyC P X (.store n) [w, u]) (applyC P X (.store n) [w', u']) := fun s go g x y R e => by
  rcases p with _ | p | _ | _ | _ | _ <;> try cases e
  obtain ⟨rfl, rfl⟩ := rp.ptr
  change (bif Nat.blt p.blk s.heap.top then bif (s.heap.t.get p.blk).writable && keeps E p.blk v then match (writing n).run (s.heap.t.get p.blk) p v with
    | some B => (setter p.blk).run B s.heap.t fun t => go v { s with heap := ⟨s.heap.top, t⟩ } | none => none else none else none) = _ at e
  rw [bif_eq] at e
  split at e <;> [rename_i hb; cases e]
  rw [Nat.blt_eq] at hb
  plainly at e
  split at e <;> [rename_i c; cases e]
  split at e <;> [rename_i C e1; cases e]
  rw [setter_eq] at e
  obtain ⟨o, f, wr, S⟩ : (s.heap.t.get p.blk).ok p n n = true ∧ ∃ f, (s.heap.t.get p.blk).Wrote C p.off (p.off + n) f ∧ Stores n p.off f v := by
    unfold writing at e1; plainly at e1
    split at e1 <;> dsimp only at e1 <;> split at e1 <;> [skip; cases e1; skip; cases e1] <;> rename_i c
    · subst n; have := ok_iff (ok_of_ok8 c); exact ⟨ok_of_ok8 c, store8_spec e1 (by omega) (by omega)⟩
    · exact ⟨c, store_spec e1⟩
  have kn (h : E.strict = true) : ∃ k, v.toA = .known k ∧ k.before (p.blk + 1) = true := by
    have := c.2
    cases v <;> simp_all [keeps, V.toA, Val.before]; omega
  obtain ⟨s1, s2⟩ := S _ _ rv
  refine .some' (.must (fun h => ?_) fun lx ly ea eb => put_ends R hb o c.1 wr (length_encode ea) (length_encode eb) (s2 _ _ ea eb) (fun h => ?_) fun x' y' R' => .ok ⟨_, _, e, rv, R'⟩)
  all_goals
    obtain ⟨k, k1, k2⟩ := kn h
    unfold V.R at rv; rw [k1] at rv; obtain ⟨rfl, rfl⟩ := rv
  · exact ⟨s1 _ k1, s1 _ k1⟩
  · exact ⟨encode_before ea k2, encode_before eb k2⟩

theorem probe_does {n p u u'} (rp : V.R p u u') : Does E.strict E.nD (probeA n p) (applyC P X (.probe n) [u]) (applyC P X (.probe n) [u']) := fun s go g x y R e => by
  unfold probeA at e
  split at e <;> [rename_i p; cases e]
  obtain ⟨rfl, rfl⟩ := rp.ptr
  split at e <;> [rename_i B eB; cases e]
  obtain ⟨hb, rfl⟩ := get_some eB
  plainly at e
  split at e <;> [rename_i c; cases e]
  exact .some' (fetch_ends R hb c fun x' y' R' _ _ => .ok ⟨_, _, e, ⟨rfl, rfl⟩, R'⟩)

theorem copy_does {o d p n a a' u u' w w'} (rd : V.R d a a') (rp : V.R p u u') (rn : V.R n w w') :
    Does E.strict E.nD (copyA E o d p n) (applyC P X (.copy o) [w, u, a]) (applyC P X (.copy o) [w', u', a']) := fun s go g x y R e => by
  unfold copyA at e
  split at e <;> [rename_i d p n; cases e]
  obtain ⟨rfl, rfl⟩ := rd.ptr; obtain ⟨rfl, rfl⟩ := rp.ptr; obtain ⟨rfl, rfl⟩ := rn.int
  split at e <;> [rename_i B C eB eC; cases e]
  obtain ⟨hb, rfl⟩ := get_some eB; obtain ⟨hc, rfl⟩ := get_some eC
  rw [bif_eq] at e
  split at e <;> [rename_i c; cases e]
  simp only [Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  refine .some' (.some' (.some' ?_))
  rw [if_pos c1]
  have := ok_iff c4
  have cell (i) := R.mem.cells _ hc (p.off + i)
  refine fetch_ends R hc c4 fun x' y' R' _ _ => put_ends R' hb c2 c3 (Blk.copy_wrote _ _ _ _ _ (by omega)) (by simp) (by simp) (fun i hi => by simpa [Mem.read, hi] using cell i) (fun h => ?_)
    fun x' y' R' => .ok ⟨_, _, e, ⟨rfl, rfl⟩, R'⟩
  have old (i) (hi : i < n) := Blk.of_all (older_cell _) (by simpa [h] using c5) (p.off + i) (by omega) (by omega)
  simp only [Mem.read, List.all_map, List.all_eq_true, List.mem_range, Function.comp, ← forall₂_and]
  intro i hi
  have a := old i hi; have b := cell i
  revert a b; cases (s.heap.t.get p.blk).cell (p.off + i) <;> simp only [older, A.R] <;> intro a b <;> simp_all

theorem eight_int (z) {i} (hi : i < 8) : (eight (.int z)).cell i = .known (.byte (UInt8.ofNat z)) := by
  show A.known (Cell.byte _) = A.known (Cell.byte _)
  congr 2; apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mul_eq, show Nat.mod z 256 = z % 256 from rfl]
  exact (by decide +kernel : ∀ b < 256, ∀ i < 8, b * 72340172838076673 / 2 ^ (8 * i) % 2 ^ 8 = b) _ (by omega) i hi

theorem fill_does {d v n a a' u u' w w'} (rd : V.R d a a') (rv : V.R v u u') (rn : V.R n w w') :
    Does E.strict E.nD (fillA E d v n) (applyC P X .fill [w, u, a]) (applyC P X .fill [w', u', a']) := fun s go g x y R e => by
  unfold fillA at e
  split at e <;> [rename_i d n; cases e]
  obtain ⟨rfl, rfl⟩ := rd.ptr; obtain ⟨rfl, rfl⟩ := rn.int
  split at e <;> [rename_i B eB; cases e]
  obtain ⟨hb, rfl⟩ := get_some eB
  plainly at e
  split at e <;> [rename_i c; cases e]
  have hw : ∀ i < 8, (eight v).cell i = byte v.toA := fun i hi => by
    have := c.2
    cases v <;> simp only [passes] at this <;> first | rfl | exact eight_int _ hi | cases this
  refine .some' (.must (fun h => ?_) fun i j ea eb => .some' (put_ends R hb c.1.1 c.1.2 (Blk.fill_wrote _ _ _ _ hw) (by simp) (by simp) (fun k hk => ?_) (fun _ => by simp [Cell.before])
    fun x' y' R' => .ok ⟨_, _, e, ⟨rfl, rfl⟩, R'⟩))
  · have := c.2
    cases v <;> simp_all [passes]
    obtain ⟨rfl, rfl⟩ := rv.int; exact ⟨rfl, rfl⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk, if_true, Option.getD_some]
    unfold byte
    split
    · rename_i e; have := nat_R rv e; simp_all [A.R]
    · exact level_R fun o => by have := A.R.eq rv o; simp_all

theorem apart_does {p n q k a a' b b' c c' d d'} (rp : V.R p a a') (rn : V.R n b b') (rq : V.R q c c') (rk : V.R k d d') :
    Does E.strict E.nD (apartA E p n q k) (applyC P X .apart [d, c, b, a]) (applyC P X .apart [d', c', b', a']) := fun s go g x y R e => by
  unfold apartA at e
  split at e
  · obtain ⟨rfl, rfl⟩ := rp.ptr; obtain ⟨rfl, rfl⟩ := rn.int; obtain ⟨rfl, rfl⟩ := rq.ptr; obtain ⟨rfl, rfl⟩ := rk.int
    plainly at e
    split at e <;> [rename_i c; cases e]
    refine .some' (.some' (.some' (.some' ?_)))
    rw [if_pos c]
    exact .ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩
  · cases l : E.strict <;> rw [l] at e <;> [skip; cases e]
    refine .must nofun fun _ _ _ _ => .must nofun fun _ _ _ _ => .must nofun fun _ _ _ _ => .must nofun fun _ _ _ _ => ?_
    split <;> [split; exact .inl ⟨rfl, .inl rfl⟩] <;> [exact .ok ⟨_, _, e, ⟨rfl, rfl⟩, l ▸ R⟩; exact .inl ⟨rfl, .inr rfl⟩]

theorem born_does {n al} : Does E.strict E.nD (born E n al) (Edge.birth n al) (Edge.birth n al) := fun s go g x y R e => by
  unfold born at e; rw [force_eq] at e; plainly at e
  split at e <;> [rename_i c; cases e]
  have ⟨a, b⟩ := R.mem.size
  have at' {k} (h : k < s.heap.top + 1) := set_get (h := s.heap) (b := s.heap.top) (c := k) (B := ⟨n, true, al, if n ≤ 65536 then .leaf .unset else .split 32 (.split 1 (.leaf .unset) (.leaf .unset)) (.split 2048 (.split 160 (.leaf .unset) (.leaf .unset)) (.leaf .unset))⟩) c.1 (by omega)
  simp only [Heap.set] at at'
  refine .ok ⟨_, _, e, ⟨by rw [a], by rw [b]⟩, R.vars, ⟨by simp [← a, ← b], c.1, by have := R.mem.low; dsimp only; omega, fun k hk o => ?_, fun k hk => ?_, fun h k hk => ?_⟩, R.seen⟩
  · show A.R _ (Mem.cell (x.mem.push _) k o) (Mem.cell (y.mem.push _) k o)
    rw [Mem.cell_push, Mem.cell_push, ← a, ← b, at' hk]
    split
    · have e (k) : (if n ≤ 65536 then Seg.leaf Word.unset else .split 32 (.split 1 (.leaf .unset) (.leaf .unset)) (.split 2048 (.split 160 (.leaf .unset) (.leaf .unset)) (.leaf .unset))).get k = .unset := by
        split <;> simp only [Seg.get_split, Seg.get_leaf, ite_self]
      rw [Blk.cell_eq]; by_cases h : o < n <;> simp [h, A.R, Word.cell, e]
    · exact R.mem.cells k (by have : k < s.heap.top + 1 := hk; omega) o
  · have e : k ≠ s.heap.top := by omega
    show Mem.opened (x.mem.push _) k = _ ∧ Mem.opened (y.mem.push _) k = _ ∧ Mem.extent (x.mem.push _) k = _ ∧ Mem.extent (y.mem.push _) k = _
    rw [at' (by omega)]
    simpa [Mem.opened_push, Mem.extent_push, ← a, ← b, e] using R.mem.fixed k hk
  · show Fit (x.mem.push _) k _ ∧ Fit (y.mem.push _) k _
    rw [at' hk]
    simp only [Fit, Mem.opened_push, Mem.extent_push, Mem.aligned_push, ← a, ← b]
    split
    · simp +contextual [Block.aligned]
    · exact R.mem.shape h k (by have : k < s.heap.top + 1 := hk; omega)

theorem alloca_does {n u u'} (rn : V.R n u u') : Does E.strict E.nD (allocaA E n) (applyC P X .alloca [u]) (applyC P X .alloca [u']) := fun s go g x y R e => by
  unfold allocaA at e
  split at e <;> [skip; cases e]
  obtain ⟨rfl, rfl⟩ := rn.int
  exact .some' (.see (born_does _ _ _ _ _ (R.see _) e))

inductive Vals : List V → List Val → List Val → Prop
  | nil : Vals [] [] []
  | cons {v u w l x y} : V.R v u w → Vals l x y → Vals (v :: l) (u :: x) (w :: y)

theorem apply_does {h l x y} (L : Vals l x y) : Does E.strict E.nD (apply E h l) (applyC P X h x) (applyC P X h y) := by
  have no {m m'} : Does E.strict E.nD (fun _ _ => none) m m' := fun _ _ _ _ _ _ e => nomatch e
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> cases h <;>
    first | exact no | exact set_does a | exact bin_does b a | exact cast_does a | exact step_does b a | exact narrow_does b a | exact span_does a | exact load_does a | exact store_does b a
          | exact probe_does a | exact copy_does c b a | exact fill_does c b a | exact apart_does d c b a | exact alloca_does a

end NistP.Small.Step
