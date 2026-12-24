import NistP.Small.Extra.Turning
import NistP.Small.Across.Replace
/-! # Words laid over themselves change nothing, so that what holds of the caller that lays them holds of the function that it calls -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Edge.Sym Across
variable {P : Program} {Y : Outside} {v : Array Val} {m : Mem}

/-- Given enough fuel, a does what b does. -/
def Comes (P : Program) (Y : Outside) (v : Array Val) (m : Mem) (a : Code) (b : ℕ → M Val) : Prop :=
  ∃ n0 l, ∀ n, n0 ≤ n → ∀ s, eval (run P Y n) n a ⟨v, m, s⟩ = b n ⟨v, m, l ++ s⟩

theorem Comes.seq {a b c} (h : Wp P Y a v m (fun _ v' m' => v' = v ∧ m' = m) fun _ _ _ => False) (k : Comes P Y v m b c) : Comes P Y v m (.seq a b) c := by
  obtain ⟨r, v', m', ⟨n0, l, e⟩, q⟩ := h
  obtain ⟨n1, l1, e1⟩ := k
  cases r with
  | error => exact q.elim
  | ok =>
    obtain ⟨rfl, rfl⟩ := q
    exact ⟨max n0 n1, l1 ++ l, fun n hn s => by dsimp only at e; rw [eval, bind_run, e n (by omega), List.append_assoc]; exact e1 n (by omega) _⟩

theorem Comes.call {f args xs} (h : Wps P Y args v m (fun l u k => l = xs ∧ u = v ∧ k = m) fun _ _ _ => False) :
    Comes P Y v m (.ret (.call (.fn f) args)) fun n => run P Y n f xs >>= fun r => throw (Jump.ret r) := by
  obtain ⟨r, v', m', ⟨n0, l, e⟩, q⟩ := h
  cases r with
  | error => exact q.elim
  | ok =>
    obtain ⟨rfl, rfl, rfl⟩ := q
    refine ⟨n0, l, fun n hn s => ?_⟩
    dsimp only at e
    simp only [eval, bind_run, pure_run, e n hn]

theorem inner {g f F G a xs w m'} (eg : P.funcs.lookup g = some G) (ef : P.funcs.lookup f = some F) (h : Edge.Ran P Y g a m w m')
    (k : Comes P Y (a.toArray ++ Array.replicate (G.vars - G.params) .unset) m G.body fun n => run P Y n f xs >>= fun r => throw (Jump.ret r)) : Edge.Ran P Y f xs m w m' := by
  obtain ⟨n0, l, e⟩ := ran_bounded.1 h
  obtain ⟨n1, l1, e1⟩ := k
  have e := e (max n0 n1 + 2) (by omega) #[] []
  rw [run_some eg] at e
  split at e <;> [skip; cases e]
  rw [body, tryCatch_run, bind_run, e1 _ (by omega)] at e
  dsimp only at e
  rw [bind_run] at e
  cases z : run P Y (max n0 n1 + 1) f xs _ with
  | none => rw [z] at e; cases e
  | some y =>
    obtain ⟨r, v', m1, s'⟩ := y
    obtain ⟨-, u, rfl, ran⟩ := ran_of_run z
    rw [z] at e
    rw [run_some ef] at z
    split at z <;> [skip; cases z]
    obtain ⟨⟨r0, t⟩, -, z⟩ := Option.map_eq_some_iff.1 z
    simp only [Prod.mk.injEq, State.mk.injEq] at z
    obtain ⟨z1, -, rfl, -⟩ := z
    have o : u.outlive m.size = u := by
      rcases r0 with (_ | _ | _) | x <;> cases z1
      unfold Val.outlive; split <;> simp [*, Val.before]
    cases e
    rw [o, show (t.mem.shrink m.size).shrink m.size = t.mem.shrink m.size by simp [Array.shrink_eq_take]]
    exact ran

theorem write_same {p : Ptr} {l : List Cell} (h : ∀ i < l.length, m.cell p.blk (p.off + i) = l.getD i .unset) : m.write p l = m :=
  Array.ext_getElem? fun b => block_eq (Mem.shape_write m p l b) fun o => by
    rw [Mem.cell_write]; split
    · rename_i c; obtain ⟨rfl, c1, c2, -⟩ := c; rw [← h _ c2, Nat.add_sub_cancel' c1]
    · rfl

theorem datum_length : ∀ l : List ℕ, (∀ w ∈ l, w < 2 ^ 64) → ((l.map fun w => Init.val 8 (.int w)).flatMap Init.cells) = (l.flatMap fun w => bytes (le 8 w))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, datum_length l fun w hw => h w (.tail _ hw)]
    simp [Init.cells, encode, bytes, le, h a (.head _)]

theorem words_cell : ∀ (l : List ℕ), (l.flatMap fun w => bytes (le 8 w)).length = 8 * l.length ∧
    ∀ i < 8 * l.length, ((l.flatMap fun w => bytes (le 8 w))[i]?).getD .unset = .byte (UInt8.ofNat (l.getD (i / 8) 0 >>> (8 * (i % 8))))
  | [] => ⟨rfl, nofun⟩
  | a :: l => by
    have n : (bytes (le 8 a)).length = 8 := by simp [bytes, le]
    refine ⟨by rw [List.flatMap_cons, List.length_append, n, (words_cell l).1, List.length_cons]; omega, fun i hi => ?_⟩
    rw [List.flatMap_cons]
    by_cases c : i < 8
    · rw [List.getElem?_append_left (n ▸ c), ← List.getD_eq_getElem?_getD, getD_le c, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [List.getElem?_append_right (by omega), n, (words_cell l).2 _ (by simp at hi; omega), show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; rfl

/-- The variable points to words that begin as l says. -/
def Lay.Holds (l : Lay) (v : Array Val) (m : Mem) : Prop := ∃ p, v[l.x]? = some (.ptr p) ∧ p.lo ≤ p.off ∧ m.room { p with off := p.off + 8 * l.at' } (8 * l.words.length) 1 = true ∧ 8 * l.at' < 2 ^ 63 ∧
  ∀ j < l.words.length, Has m p.blk (p.off + 8 * (l.at' + j)) 8 (l.words.getD j 0)

theorem Comes.laying {c b} (ld : P.Loaded m) (k : Comes P Y v m c b) : ∀ (l : List Lay) g, (∀ i e, l[i]? = some e → P.data[g + i]? = some e.datum) → (∀ e ∈ l, e.Holds v m) → Comes P Y v m (laying l g c) b
  | [], _, _, _ => k
  | e :: r, g, d, h => by
    refine .seq ?_ (Comes.laying ld k r (g + 1) (fun i x hx => by rw [Nat.add_right_comm, Nat.add_assoc]; exact d (i + 1) x hx) fun x hx => h x (.tail _ hx))
    obtain ⟨p, e1, e2, e3, e4, e5⟩ := h e (.head _)
    have G := ld g _ (d 0 e rfl)
    obtain ⟨⟨-, -, o1, -⟩, -⟩ := ((Mem.room_iff ..).1 e3).imp_left (Mem.ok_iff ..).1
    have w := datum_length e.words fun w hw => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw; simpa [List.getD_eq_getElem?_getD, hj] using (e5 j hj).1
    have len : (e.datum.2.flatMap Init.cells).length = 8 * e.words.length := w ▸ (words_cell _).1
    have t : u64.val (8 * e.at') = (8 * e.at' : ℕ) := by simp [Ty.val, u64]
    have c (i) (hi : i < 8 * e.words.length) : m.cell g i = .byte (UInt8.ofNat (e.words.getD (i / 8) 0 >>> (8 * (i % 8)))) := by
      simp only [Mem.cell, G, Option.bind_some, List.getElem?_toArray]; exact w ▸ (words_cell _).2 i hi
    refine Wp.copy (Wp.step (Wp.get ?_))
    simp only [e1, Option.filter, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, if_true, Opt_some, Ptr'_ptr]
    refine Wp.num ⟨by rw [t]; omega, by rw [t]; dsimp only at o1; omega, Wp.glob ?_⟩
    simp only [G, Option.map_some, Opt_some, Ptr'_ptr, List.size_toArray, len, t, show ((p.off : ℤ) + 1 * (8 * e.at' : ℕ)).toNat = p.off + 8 * e.at' by omega]
    refine Wp.num ⟨rfl, ?_, e3, ?_, rfl, write_same fun i hi => ?_⟩
    · simp [Mem.ok, G, len, Block.aligned, Nat.mod_one]
    · simp only [Mem.read_eq, List.all_map, List.all_eq_true, List.mem_range]; intro i hi; simp [c i hi, Cell.before]
    · have hi : i < 8 * e.words.length := by simpa [Mem.read_eq] using hi
      rw [getD_read hi, Nat.zero_add, c i hi, ← (e5 (i / 8) (by omega)).2 (i % 8) (by omega)]
      congr 1; dsimp only; omega

end NistP.Small.Extra
