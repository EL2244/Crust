import Proof.Link.Move
import Proof.Top.SoundEnds
import Proof.Port.Touching
/-! # A contract that a function satisfies in its file holds in the linked program -/
namespace PQ.Port
open NistP.Edge PQ.Top Swap

variable {S : Swap} {m n : Mem}

def Swap.area (S : Swap) (a : PQ.Area) : PQ.Area := { a with at' := S.ptr a.at' }
def Swap.pair (S : Swap) (x : Param × Val) : Param × Val := (x.1, S.val x.2)

theorem zip_val (l : List Param) (a : List Val) : l.zip (a.map S.val) = (l.zip a).map S.pair := by rw [List.zip_map_right]; rfl

theorem Swap.Moved.pointer (h : S.Moved m n) (p j) : pointerAt n (S.ptr p) j = S.ptr (pointerAt m p j) := by
  have r : n.read (plus (S.ptr p) (8 * j)) 8 = _ := h.read (plus p (8 * j)) 8
  unfold pointerAt
  cases e : decode (m.read (plus p (8 * j)) 8) with
  | some v => rw [r, decode_map e]; cases v <;> simp [val, ptr, h.size, S.fix _ h.low]
  | none =>
    cases e' : decode (n.read (plus (S.ptr p) (8 * j)) 8) with
    | none => simp [ptr, h.size, S.fix _ h.low]
    | some v =>
      have := decode_map (S := S) e'
      rw [r, List.map_map, show S.cell ∘ S.cell = id from funext cell_cell, List.map_id, e] at this
      cases this

theorem Swap.Moved.areas (h : S.Moved m n) (x : Param × Val) : (S.pair x).1.areas n (S.pair x).2 = (x.1.areas m x.2).map (·.map S.area) := by
  obtain ⟨a, v⟩ := x
  cases a <;> cases v <;> simp only [pair, val, Param.areas, Option.map_none, Option.map_some] <;> try first | rfl | (split <;> rfl)
  simp only [List.map_cons, List.map_map, Option.some.injEq]
  congr 1
  exact List.map_congr_left fun j _ => by rw [show plus (S.ptr _) _ = S.ptr (plus _ _) from rfl, h.pointer]; rfl

theorem Swap.Moved.all (h : S.Moved m n) : ∀ Z : List (Param × Val), (Z.map S.pair).mapM (fun x : Param × Val => x.1.areas n x.2) =
    (Z.mapM fun x : Param × Val => x.1.areas m x.2).map (·.map (·.map S.area))
  | [] => rfl
  | x :: Z => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, h.areas, h.all Z]
    cases x.1.areas m x.2 <;> cases Z.mapM (fun x : Param × Val => x.1.areas m x.2) <;> rfl

theorem Swap.Moved.fits (h : S.Moved m n) {g : Sig} {a} (f : g.Fits m a) : g.Fits n (a.map S.val) := by
  obtain ⟨len, l, e, ok, ap⟩ := f
  refine ⟨by simpa using len, _, by rw [zip_val, h.all, e]; rfl, ?_, ?_⟩ <;> rw [← List.map_flatten]
  · intro x k
    obtain ⟨y, j, rfl⟩ := List.mem_map.1 k
    exact ⟨h.ok (ok y j).1, fun w => h.room ((ok y j).2 w)⟩
  · exact List.pairwise_map.2 (ap.imp fun k w => (apart ..).trans (k w))

theorem Swap.Moved.touched (h : S.Moved m n) (g : Sig) (a) : g.touched n (a.map S.val) = (g.touched m a).map (S.event id) := by
  rw [Sig.touched, Sig.touched, zip_val, h.all]
  cases (g.params.zip a).mapM (fun x : Param × Val => x.1.areas m x.2) with
  | none => rfl
  | some l => simp only [Option.map_some, Option.getD_some, ← List.map_flatten, List.map_map]; rfl

theorem encoded (v : Val) : (encode 8 (S.val v)).getD [] = ((encode 8 v).getD []).map S.cell := by
  cases e : encode 8 v with
  | some l => rw [encode_map e]; rfl
  | none => cases v <;> first | rfl | cases e

theorem Swap.Moved.span (h : S.Moved m n) (p) : spanCells n (S.ptr p) = fun s => (spanCells m p s).map S.cell := funext fun s => h.read (plus p s.1) _

theorem Swap.Moved.ins (h : S.Moved m n) (g : Sig) (a) : g.inCells n (a.map S.val) = (g.inCells m a).map (·.map S.cell) := by
  rw [inCells_eq, inCells_eq, zip_val, List.flatMap_map, List.map_flatMap]
  congr 1; funext ⟨x, v⟩
  cases x
  case word => exact congrArg (· :: []) (encoded v)
  all_goals cases v <;> simp only [pair, val, inOf, List.map_nil, List.map_append, List.map_map, Function.comp_def, h.span]
  congr 1
  exact List.map_congr_left fun j _ => by rw [show plus (S.ptr _) _ = S.ptr (plus _ _) from rfl, h.pointer, h.span]

theorem Swap.Moved.outs (h : S.Moved m n) (g : Sig) (a v) : g.outCells n (a.map S.val) (S.val v) = (g.outCells m a v).map (·.map S.cell) := by
  show (g.params.zip _).flatMap (outOf n) ++ _ = ((g.params.zip a).flatMap (outOf m) ++ _).map _
  rw [zip_val, List.flatMap_map, List.map_append, List.map_flatMap]
  congr 1
  · congr 1; funext ⟨x, v⟩
    cases x <;> cases v <;> simp only [pair, val, outOf, List.map_nil, List.map_map, Function.comp_def, h.span]
  · split
    · exact congrArg (· :: []) (encoded v)
    · rfl

theorem strings (l : List Bytes) : (l.map cells).map (·.map S.cell) = l.map cells := by simp [cells, cell, Function.comp_def]
theorem plain_cell {c} (h : plainCell c) : plainCell (S.cell c) := by rcases h with rfl | ⟨_, rfl⟩ <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem mem_pair {l : List Param} {a x p} (h : (x, Val.ptr p) ∈ l.zip (a.map S.val)) : (x, Val.ptr (S.ptr p)) ∈ l.zip a := by
  rw [zip_val] at h
  obtain ⟨⟨_, v⟩, k, e⟩ := List.mem_map.1 h
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  rwa [← val_ptr, ← show S.val v = _ from e', val_val]

def Swap.turn (S : Swap) (n : Mem) : Mem := (Array.range n.size).map fun b => { n[S.π b]! with cells := n[S.π b]!.cells.map S.cell }

theorem Swap.turn_get (low : S.D ≤ n.size) (b) : (S.turn n)[b]? = n[S.π b]?.map fun x => { x with cells := x.cells.map S.cell } := by
  by_cases c : b < n.size
  · have := (lt_iff (S := S) low).2 c
    simp [turn, c, this]
  · rw [Array.getElem?_eq_none (by simpa [turn] using c), Array.getElem?_eq_none (Nat.le_of_not_lt fun k => c ((lt_iff low).1 k))]; rfl

theorem Swap.turned (low : S.D ≤ n.size) (shut : ∀ b, b < S.D → n.opened b = false) : S.Moved n (S.turn n) :=
  ⟨by simp [turn], low, shut, fun b => by simp only [form, turn_get low, S.twice]; cases n[b]? <;> simp,
    fun b o => by
      simp only [Mem.cell, turn_get low, S.twice]
      cases n[b]? with
      | none => rfl
      | some x => simp only [Option.map_some, Option.bind_some, Array.getElem?_map]; cases x.cells[o]? <;> rfl⟩

/-- Blocks `0 .. k-1` and `o .. o+k-1` change places. -/
def exchange (k o : Nat) (h : k ≤ o) : Swap where
  π b := if b < k then o + b else if o ≤ b ∧ b < o + k then b - o else b
  D := o + k
  twice b := by grind
  fix b c := by rw [ite_eq_right (by omega), ite_eq_right (by omega)]

def numbers (d : Nat × List Init) : Bool := d.2.all fun | .val _ (.int _) | .pad _ => true | _ => false

/-- The functions and the data of `Q` are in `L`, renamed by `ρ` and from number `o` on. -/
def holds (L Q : Program) (ρ : String → String) (o : Nat) : Bool :=
  Q.funcs.all (fun e => direct Q.data.length e.2.body && L.funcs.lookup (ρ e.1) == some { e.2 with body := move ρ o e.2.body }) &&
  Q.data.all numbers && (L.data.drop o).take Q.data.length == Q.data && Nat.ble Q.data.length o && Nat.ble (o + Q.data.length) L.data.length

theorem mem_lookup {β : Type} {f : String} {F : β} : ∀ {l : List (String × β)}, l.lookup f = some F → (f, F) ∈ l
  | (g, G) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (mem_lookup h)

theorem Touching.moved {L Q : Program} {ρ o f Λ'} {μ : Meaning} (c : holds L Q ρ o = true) (nf : ∀ i, ¬μ.fails i)
    (h : Touching Q nowhere Λ' f μ) : ∃ shown, ∀ X Λ, TouchingWith L X Λ (ρ f) μ shown := by
  simp only [holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.ble_eq] at c
  obtain ⟨⟨⟨⟨fs, nums⟩, same⟩, ko⟩, top⟩ := c
  let S := exchange Q.data.length o ko
  have hπ : ∀ g, g < Q.data.length → S.π g = o + g := fun g k => ite_eq_left k
  obtain ⟨shown, h⟩ := h
  refine ⟨fun z a s t => (shown z (a.map S.val) s (t.map (S.event id))).map (S.event ρ), fun X Λ n args ins ld fit pl hi pre => ?_⟩
  have has := fun b (k : b < S.D) => ld b _ (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le k top))
  have low : S.D ≤ n.size := Nat.le_of_not_lt fun k => by have := has _ k; rw [Array.getElem?_eq_none (Nat.le_refl _)] at this; cases this
  have M := S.turned low fun b k => by rw [Mem.opened, has b k]; rfl
  have ld' : Q.Loaded (S.turn n) := fun g d e => by
    have k := (List.getElem?_eq_some_iff.1 e).1
    have e' : L.data[o + g]? = some d := by rw [← e, ← same, List.getElem?_take_of_lt k, List.getElem?_drop]
    rw [turn_get low, hπ g k, ld _ d e', Option.map_some, List.map_toArray, List.map_flatMap]
    congr 3
    simp only [List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun x hx => ?_)
    have := List.all_eq_true.1 (nums d (List.mem_of_getElem? e)) x hx
    rcases x with ⟨_, _ | _ | _ | _⟩ | _ <;> first | (cases this; done) | simp [Init.cells, encode, cell, Function.comp_def]
  obtain ⟨v, m', ev, res, sz, fm, fr⟩ := h (S.turn n) (args.map S.val) ins ld' (M.fits fit)
    (fun _ _ _ _ _ _ p k j hj => by
      have := M.cell (S.π p.blk) (p.off + j); rw [S.twice] at this
      exact this ▸ plain_cell (pl _ _ _ _ _ _ _ (mem_pair k) j hj))
    (by rw [M.ins, hi, strings]) pre
  obtain ⟨outs, po, oc, st⟩ := res.resolve_right fun r => nf _ r.2.1
  obtain ⟨n', ev', M'⟩ := Ev.moved (X := X) (Λ := Λ) hπ (fun f F e => fs _ (mem_lookup e)) ev trivial n M.symm
  have back : (args.map S.val).map S.val = args := by simp [Function.comp_def]
  have vv : S.val v = v := by split at st; (obtain ⟨_, _, rfl⟩ := st; rfl); (subst st; rfl)
  refine ⟨v, n', by simpa only [task, back, result, List.map_cons, List.map_nil, vv, Array.map_empty, M.size, M.touched] using ev',
    .inl ⟨outs, po, by have := M'.outs μ.sig (args.map S.val) v; rwa [back, vv, oc, strings] at this, st⟩,
    M'.size.trans (sz.trans M.size), fun b => ?_, fun b x => ?_⟩
  · rw [← S.twice b, M'.form, fm, ← M.symm.form]
  · rw [← S.twice b, M'.cell, M.symm.cell]
    refine (fr _ x).imp (congrArg _) fun ⟨⟨_, _, _, _, _, _, p, s, k, hs, e, r⟩, w⟩ => ⟨⟨_, _, _, _, _, _, _, s, mem_pair k, hs, congrArg S.π e, r⟩, plain_cell w⟩

theorem Touching.linked {L Q : Program} {ρ o f Λ' X Λ} {μ : Meaning} (c : holds L Q ρ o = true) (nf : ∀ i, ¬μ.fails i)
    (h : Touching Q nowhere Λ' f μ) : Touching L X Λ (ρ f) μ := (h.moved c nf).imp fun _ k => k X Λ

theorem exported {file P f} (h : "fastpq_".toList.isPrefixOf f.toList = true) : linkName file P f = f := ite_eq_left (by rw [h, Bool.or_true])

end PQ.Port
