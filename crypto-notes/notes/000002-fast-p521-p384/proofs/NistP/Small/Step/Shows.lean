import NistP.Small.Step.Sound
/-! # showWords in one step -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint
variable {P : Program} {X : Outside} {st : Bool}

def turn : Code := .seq (.ite (.bin .lt t64 (.get 2) (.get 1)) .unset .brk) (.bin .div t64 (.load 8 (.step 8 t64 (.get 0) (.get 2))) (.num 3))

theorem turn_last {p n m s} : means P X turn ⟨#[.ptr p, .int n, .int n], m, s⟩ = some (.error .brk, ⟨#[.ptr p, .int n, .int n], m, .turn false :: .word 0 :: s⟩) := by
  simp [turn, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, throw_run, must, see, Option.filter, Val.nat, Val.truth, Op.eval, Op.shows, t64, Ty.val]
theorem more_eq {p n i m s} (h : i + 1 < 2 ^ 64) : means P X more ⟨#[.ptr p, .int n, .int i], m, s⟩ = some (.ok (.int (i + 1)), ⟨#[.ptr p, .int n, .int (i + 1)], m, s⟩) := by
  have : t64.fit (t64.val i + t64.val 1) = some (i + 1) := by
    rw [val_plain (.inl rfl), val_plain (.inl rfl), Ty.fit, if_pos (.inl rfl), show (i : Int) + (1 : ℕ) = (i + 1 : ℕ) from rfl, pat_nat, Nat.mod_eq_of_lt (b := 2 ^ t64.bits) h]
  simp [more, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, must, see, Option.filter, Val.nat, Op.eval, Op.shows, Edge.assign, this]
theorem turn_eq {p : Ptr} {n i m s} (h : i < n) (b : p.lo ≤ p.off + 8 * i ∧ p.off + 8 * i ≤ p.hi) : means P X turn ⟨#[.ptr p, .int n, .int i], m, s⟩ =
    (do let l ← fetch { p with off := p.off + 8 * i } 8 8; let v ← must (decode l); let a ← must v.nat; see [.word a, .word 3]; pure (.int (t64.pat ((a : Int).tdiv 3))) : M Val)
      ⟨#[.ptr p, .int n, .int i], m, .turn true :: .word 1 :: s⟩ := by
  have e : ((p.off : Int) + 8 * i).toNat = p.off + 8 * i := by omega
  simp [turn, means.eq_def, -bind_pure_comp, bind_run, act_run, pure_run, must, see, Option.filter, Val.nat, Val.place, Val.truth, Op.eval, Op.shows, t64, Ty.val, Ty.fit, h, e,
    show (p.lo : Int) ≤ p.off + 8 * i ∧ (p.off : Int) + 8 * i ≤ p.hi by omega]

theorem shows_ends {f nD s x y} {p : Ptr} {n} (l : P.funcs.lookup f = some showWords) (R : Rel st nD s x y) (hb : p.blk < s.heap.top)
    (c : (Nat.blt n 0x1000000000000 && (s.heap.t.get p.blk).ok p (Nat.mul 8 n) 8 && (s.heap.t.get p.blk).t.all (bif st then Word.number else Word.open) (Nat.shiftRight p.off 3) (Nat.add (Nat.shiftRight p.off 3) n)) = true) :
    Ends st (fun u x v y => u = .unset ∧ v = .unset ∧ Rel st nD s x y) (means.call P X f [.ptr p, .int n] x) (means.call P X f [.ptr p, .int n] y) := by
  plainly at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have o := ok_iff c2
  have cell (i) (hi : i < n) (j) (hj : j < 8) : (s.heap.t.get p.blk).cell (p.off + 8 * i + j) = ((s.heap.t.get p.blk).t.get (p.off / 8 + i)).cell j := by
    rw [Blk.cell_eq, if_pos (by omega), show (p.off + 8 * i + j) / 8 = p.off / 8 + i by omega, show (p.off + 8 * i + j) % 8 = j by omega]
  have loop : ∀ k i sn, i + k = n → Ends st (fun u a v b => a.mem = x.mem ∧ b.mem = y.mem ∧ a.seen = b.seen) (means P X (.loop turn more) ⟨#[.ptr p, .int n, .int i], x.mem, sn⟩)
      (means P X (.loop turn more) ⟨#[.ptr p, .int n, .int i], y.mem, sn⟩) := by
    intro k
    induction k <;> intro i sn e <;> rw [means] <;> simp only [catching, bind_run, tryCatch_run]
    · obtain rfl : i = n := e
      simp only [turn_last]; exact .ok ⟨rfl, rfl, rfl⟩
    rename_i k ih
    have hi : i < n := by omega
    have w := Seg.of_all c3 (p.off / 8 + i) (by omega) (by omega)
    have same : x.mem.read { p with off := p.off + 8 * i } 8 = y.mem.read { p with off := p.off + 8 * i } 8 := List.map_congr_left fun j hj =>
      (R.mem.cells _ hb _).eq (by
        rw [cell i hi j (List.mem_range.1 hj)]
        refine open_cell _ ?_ _ (List.mem_range.1 hj)
        revert w; cases (s.heap.t.get p.blk).t.get (p.off / 8 + i) <;> cases st <;> simp [Word.open, Word.number])
    have T : Ends st (fun u a v b => ∃ t, a = ⟨#[.ptr p, .int n, .int i], x.mem, t⟩ ∧ b = ⟨#[.ptr p, .int n, .int i], y.mem, t⟩) (means P X turn ⟨#[.ptr p, .int n, .int i], x.mem, sn⟩)
        (means P X turn ⟨#[.ptr p, .int n, .int i], y.mem, sn⟩) := by
      rw [turn_eq hi (by omega), turn_eq hi (by omega)]
      simp only [fetch, bind_assoc]
      refine .need (R.mem.ok (p := { p with off := p.off + 8 * i }) hb (by unfold Blk.ok; plainly; exact ⟨⟨⟨⟨by omega, by omega⟩, o.2.2.1⟩, o.2.2.2.1⟩, show (p.off + 8 * i) % 8 = 0 by omega⟩)) fun _ _ => .see ?_
      rw [bind_run, bind_run]
      simp only [look, act_run, Option.map_some, ← same]
      have num (h : st = true) : ∃ z, decode (x.mem.read { p with off := p.off + 8 * i } 8) = some (.int z) := by
        subst h
        generalize e : (s.heap.t.get p.blk).t.get (p.off / 8 + i) = v at w
        cases v <;> simp only [if_true, Word.number, reduceCtorEq] at w
        rename_i z
        exact ⟨_, ((Loads.num (n := 8) (z := z) (c := fun j => (s.heap.t.get p.blk).cell (p.off + 8 * i + j)) (fun j hj => by rw [cell i hi j hj, e]; rfl) _ _ (Mem.length_read ..) (Mem.length_read (m := y.mem) { p with off := p.off + 8 * i } 8) fun j hj => by
          simpa [Mem.read, hj] using R.mem.cells _ hb (p.off + 8 * i + j)).1 _ rfl).1⟩
      refine .must (fun h => by obtain ⟨z, e⟩ := num h; simp [e]) fun a b ea eb => ?_
      cases ea.symm.trans eb
      refine .must (fun h => by obtain ⟨z, e⟩ := num h; cases ea.symm.trans e; simp [Val.nat]) fun a b ea eb => ?_
      cases ea.symm.trans eb
      exact .see (.ok ⟨_, rfl, rfl⟩)
    rcases T with ⟨a, d | d⟩ | ⟨_, _, _, _, d1, d2, t, rfl, rfl⟩
    · exact .inl ⟨a, .inl (by rw [d])⟩
    · exact .inl ⟨a, .inr (by rw [d])⟩
    · simp only [d1, d2, more_eq (show i + 1 < 2 ^ 64 by omega), pure_run, if_true]
      exact ih _ _ (by omega)
  have start (a : State) : means.call P X f [.ptr p, .int n] a = (Frame.back a.mem.size a.vars).den P X (means P X (.loop turn more)) ⟨#[.ptr p, .int n, .int 0], a.mem, .call f [] :: a.seen⟩ := by
    rw [call_some l ⟨rfl, by decide⟩]
    refine Frame.den_some ?_
    show means P X (.seq (.set 2 (.num 0)) (.loop turn more)) _ = _
    rw [means, means, means]
    simp [-bind_pure_comp, bind_run, pure_run, act_run, Edge.assign, entered, showWords]
  rw [start, start, ← R.seen]
  simp only [Frame.den, Edge.closing, tryCatch_run, bind_run]
  rcases loop n 0 _ (by omega) with ⟨a, d | d⟩ | ⟨_, _, _, _, d1, d2, e1, e2, e3⟩
  · exact .inl ⟨a, .inl (by rw [d]; rfl)⟩
  · exact .inl ⟨a, .inr (by rw [d]; rfl)⟩
  · rw [d1, d2]
    exact .ok ⟨rfl, rfl, R.vars, by simpa only [e1, e2, Mem.shrink_size] using R.mem, e3⟩

end NistP.Small.Step
