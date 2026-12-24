import NistP.GoSmall.Words.ModulusMain
import NistP.GoSmall.Words.Served
/-! # What the inversions by assembly share -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Arith NistP.Cert.Inv
variable {F : Calls}

/-- `reduce`, in a table of its own. -/
theorem reduced {m sub red : Nat} (hs : ∀ x, F.fn sub x = code.sub.eval F x) (hr : ∀ x, F.fn red x = (maskFn m sub).eval F x) (vm : val 64 (constWords 64 9 m) = m) (x) :
    Reduced m x (F.fn red x) := fun l hx => by
  have I := close_implements F table (by decide +kernel)
  have G : Gives (close F 0 table) table := fun i g e x => (I i g (by simpa [Option.join_eq_some_iff] using e) x).1
  obtain ⟨z, c, e, lz, hc, v⟩ := sub_gives G l (constWords_length 64 9 m)
  rw [G _ code.sub rfl, (eval_congr (k := 0) (G := F) (by decide +kernel) nofun _).1, ← hs] at e
  obtain ⟨a, b⟩ := mask_eval (F := F) l lz e
  rw [vm] at hc v
  rw [hr]
  split at hc
  · rw [b hc]; exact ⟨l, (Nat.mod_eq_of_lt ‹_›).symm⟩
  · rw [a hc]; rw [hc] at v
    exact ⟨lz, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp at v; omega⟩

/-- The call of assembly on one object of n words, with these numbers. -/
def outsideCall (name : String) (n : Nat) (numbers : List Nat) (id := 0) : Edge.Sym.Sum := ⟨name, .arr 0 true true :: numbers.map .num, [⟨8, 8 * n, true⟩], false, false, id, none⟩
/-- The call of a wrapper of `inverseByUnits`. -/
def unitsCall (name : String) (id := 0) : Edge.Sym.Sum := ⟨name, [.arr 0 false true, .arr 1 true false], [⟨8, 72, true⟩, ⟨8, 72, false⟩], true, false, id, none⟩

open Edge Edge.Sym in
theorem numbers_in {m objs} : ∀ {l : List Nat} {vs r}, Ins m objs (l.map .num) vs r → vs = l.map .int ∧ r = [] ∧ writtenVals (l.map .num) vs = ([], [])
  | [], [], _, h => ⟨rfl, h, rfl⟩
  | _ :: _, _ :: _, _, ⟨a, h⟩ => let ⟨b, c, d⟩ := numbers_in h; ⟨by rw [a, b]; rfl, c, d⟩

open Edge Edge.Sym Classical in
/-- Calls that differ in name or numbers can be served. -/
theorem outside_met {P : Program} {n : Nat} {us : List ((String × List Nat) × (List W → List W))} (d : ∀ e ∈ us, us.lookup e.1 = some e.2)
    (h : ∀ e ∈ us, P.funcs.lookup e.1.1 = none ∧ ∀ x, (e.2 x).length = n) : ∃ X, ∀ e ∈ us, ActsWith P X (outsideCall e.1.1 n e.1.2) fun x y => y = e.2 x := by
  let cells (y : List W) := (List.range (8 * n)).map fun o => Cell.byte (UInt8.ofNat ((y.getD (o / 8) 0).toNat >>> (8 * (o % 8))))
  refine ⟨fun f args m => match args with
    | .ptr p :: r => (us.lookup (f, r.map (·.nat.getD 0))).map fun φ => (.unset, m.write p (cells (φ (epsilon fun l => l.length = n ∧ Words m p 8 l))))
    | _ => none, fun e he m args x _ I _ => ?_⟩
  obtain _ | ⟨v, vs⟩ := args; · exact I.elim
  obtain ⟨_, p, l, r, ⟨⟩, rfl, ok, op, -, len, w, rfl, I'⟩ := I
  obtain ⟨rfl, rfl, wr⟩ := numbers_in I'
  have len : l.length = n := by simpa [width] using len
  have ⟨l1, w1⟩ := epsilon_spec (p := fun l => l.length = n ∧ Words m p 8 l) ⟨l, len, w⟩
  have same : epsilon (fun l => l.length = n ∧ Words m p 8 l) = l := List.ext_getElem (l1.trans len.symm) fun i a b =>
    BitVec.eq_of_toNat_eq ((w1 i _ (List.getElem?_eq_getElem a)).unique (w i _ (List.getElem?_eq_getElem b)))
  have room : p.off + 8 * n ≤ m.extent p.blk := ((Mem.ok_iff ..).1 ok).2.2.1.trans ((Mem.ok_iff ..).1 ok).2.2.2.1
  refine ⟨.unset, m.write p (cells (e.2 l)), ⟨[.call e.1.1 (.ptr p :: e.1.2.map .int)], ?_⟩, by simp, fun b _ => ⟨Mem.shape_write .., fun o ho => ?_⟩, rfl, e.2 l, by simp, ?_⟩
  · rw [Runs, means.call, show (outsideCall e.1.1 n e.1.2).name = e.1.1 from rfl, (h e he).1]
    show Option.map _ (Option.map _ (Option.map _ (us.lookup (e.1.1, (e.1.2.map Val.int).map (·.nat.getD 0))))) = _
    rw [List.map_map, show ((·.nat.getD 0) ∘ Val.int) = id from rfl, List.map_id, d e he, same, List.append_nil]; rfl
  · rw [Mem.cell_write, if_neg fun c => ho ⟨0, true, p, _, .head _, rfl, c.1, c.2.1, by have := c.2.2.1; simp [cells] at this ⊢; omega⟩]
  · simp only [outsideCall, writtenVals, wr]
    refine ⟨_, p, e.2 l, [], rfl, rfl, by simpa [Mem.ok_iff] using ok, by simpa using op, fun _ => rfl, by simp [width, (h e he).2], fun i a ha => ⟨a.isLt, fun j hj => ?_⟩, by simp, rfl⟩
    dsimp only at hj ⊢
    have := (List.getElem?_eq_some_iff.1 ha).1
    rw [(h e he).2] at this
    rw [Mem.cell_write, if_pos ⟨rfl, by omega, by simp [cells]; omega, by omega⟩, show p.off + 8 * i + j - p.off = 8 * i + j by omega,
      List.getD_eq_getElem _ _ (by simp [cells]; omega)]
    simp [cells, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, ha]

end NistP.GoSmall.Words.Modulus
