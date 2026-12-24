import Sponge.RealA
import Sponge.PermDef
import Sponge.Keccak
/-! The code of keccak_f in the intermediate form. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir Kp
open Sponge (keccakF lanesOf)
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {c : Call} {s0 : State} {ins : List Bytes}

theorem byte_load {m : Array Nat} {a p : Nat} {A : Array Nat} (h : rd A (p / 8) = load m (a + (p / 8) <<< 3) 8) :
    Keccak.byte A p = rd m (a + p) % 256 := by
  rw [byte_eq, h, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, load_byte (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  congr 2; omega
theorem keccak_ir (hS : S.Ok) (h : D.Ok vec S) (hR : c.Ready s0 ins) (hI : c.I = D.image) (O : Oracle) {q : Fn} {i : Info}
    (hp : S.H.lookup kf = some keccak_f) (hq : fnOf (D.cfg fun _ => none) keccak_f = some q) (rk : ranked D.tbl i q = true)
    {io a fp sp ra : Nat} {s : Ir.St} {m : State} (en : Enters c s0.mem i fp sp ra [io, a] s m) (g : inside s.write a 200 = true) :
    q.ps.length = 2 ∧ ∃ u s', run (c.env O (D.hcallee S)) (i.deep + 1) q fp { s with var := Ir.bind q.ps [io, a] } = some (u, false, s') ∧
      q.res.val s' = 0 ∧ noLeak u = [] ∧
      Turns (fnFlow (D.cfg fun _ => none) keccak_f ⟨c.P.code, io, fp, [a], [], fun _ => true⟩ 0 fun _ => .done)
        (keccakLeaks ++ [.leak []]) u .done ∧ s'.done = s.done ∧
      ∀ x, inside (s.read ++ s.write) x 1 = true → rd (splice s.mem a (.ofFn fun i =>
        (keccakF (fun j => .ofNat 256 (rd s.mem (a + j))) i).val)) x % 256 = rd s'.mem x % 256 := by
  have lt : io < 2 ^ 64 := by
    have := en.args
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.cons.injEq] at this
    rw [this.1]; exact load_lt
  have lay := hR.lay
  let A : Bytes := (List.range 25).map fun j => load s.mem (a + j <<< 3) 8
  have lenA : A.length = 25 := by simp [A]
  have rdA : ∀ j < 25, rd A.toArray j = load s.mem (a + j <<< 3) 8 := fun j hj => by
    simp [A, rd_toArray, List.getD_eq_getElem?_getD, hj]
  obtain ⟨m', b1, b2, b4⟩ := keccak_big O A lenA
  let bl : List Blk := [⟨a, .u64, 25, true⟩]
  have room := en.room
  have safe : ∀ r ∈ s.write, (∀ q ∈ c.rights.read, apart r q) ∧ apart r (fp, c.P.work + c.work - fp) ∧ r.1 + r.2 ≤ s0.mem.size := fun r hr => by
    have wk := lay.write (inside_work (c := c) (Nat.le_refl _) (Nat.le_refl _))
    rcases en.write r hr with w | w
    · refine ⟨hR.ranges.2.1 r (List.mem_cons_of_mem _ (mem_drop_write w)), ?_, lay.write (inside_self (mem_drop_write w))⟩
      have := (List.pairwise_cons.1 (List.pairwise_cons.1 hR.ranges.1).2).1 r w
      unfold apart at this ⊢
      simp only at this ⊢
      omega
    · refine ⟨fun q hq => ?_, by unfold apart; simp only; omega, by omega⟩
      have := hR.ranges.2.1 (c.P.work, c.work) (List.mem_cons_of_mem _ List.mem_cons_self) q hq
      unfold apart at this ⊢
      simp only at this ⊢
      omega
  let s1 : Ir.St := St.at { s with var := Ir.bind q.ps [io, a] } 0
  have mem : Mem (hglobe D S c O io s0.mem) bl (heapOf [A]) s1 fp := by
    refine ⟨en.agree.1.trans en.size, en.read, ⟨room.1, by show fp ≤ c.P.work + c.work; omega⟩, safe,
      fun a ha => (en.agree.2.2 a (inside_left (en.read ▸ ha))).trans (en.fixed a ha), rfl, fun j b e => ?_,
      fun i j b b' e e' n w => ?_⟩
    · match j, e with
      | 0, e =>
        cases e
        rw [heap_arr]
        show A.toArray.size = 25 ∧ Holds s1 a .u64 A.toArray ∧ _
        have sz : A.toArray.size = 25 := by simpa using lenA
        exact ⟨sz, ⟨by rw [sz]; exact inside_right g, fun i hi => (rdA i (sz ▸ hi)).symm⟩, fun _ => g⟩
      | _ + 1, e => cases e
    · match i, j, e, e' with
      | 0, 0, _, _ => exact absurd rfl n
      | _ + 1, _, e, _ => cases e
      | 0, _ + 1, _, e => cases e
  have wh : wholes [A] = [⟨0, 0, 25⟩] := by simp [wholes, lenA]
  have args : Args keccak_f.head bl [] (wholes [A]) [a] (heapOf [A]) := by
    refine ⟨⟨rfl, Nat.zero_le _, rfl, rfl⟩, nofun, fun j r e => ?_, by rw [wh]; rfl, entry_apart _ _⟩
    rw [wh] at e
    match j, e with
    | 0, e => cases e; exact ⟨_, rfl, rfl, by simp, Nat.le_refl _, fun _ => rfl⟩
    | _ + 1, e => cases e
  have vse : io :: [] ++ passed ([a].zip ((wholes [A]).map (·.len))) keccak_f.head.params = [io, a] := by rw [wh]; rfl
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at rk
  obtain ⟨l0, m2, k2, r2, k3⟩ := fnOk (hglobe_ok hS h hR hI O lt) (List.mem_map.2 ⟨_, lookup_mem hp, rfl⟩) hq i.deep
    ⟨c.P.code, io, fp, [a], [], fun _ => true⟩ bl [] _ _ s1 _ _
    (fun g hg => have ⟨i', a, b⟩ := rk.2 g hg; ⟨i', a, by show fp + q.frame + i'.room ≤ c.P.work + c.work; omega, b.2⟩)
    (by show fp + q.frame ≤ c.P.work + c.work; omega) ⟨rfl, rfl, rfl⟩ mem args (congrArg (Ir.bind q.ps) vse.symm) b1
  cases r2
  obtain ⟨-, u, s', c1, c2, -, c4, c5, c6, c7⟩ := k3 0 rfl
  have shf := run_shift (E := (hglobe D S c O io s0.mem).E) (io := c.P.io) (dur := c.durable) (n := s.done)
    (fun f k e => by obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; cases e) (i.deep + 1) q fp s1
  rw [c1] at shf
  refine ⟨l0.trans (congrArg List.length vse), u, s'.at s.done, shf, (val_at _).trans c2, c6.trans b2, c7 fun _ => .done, rfl, fun x hx => ?_⟩
  have out := (c4.blk 0 _ rfl).2.1
  rw [b4] at out
  show _ = rd s'.mem x % 256
  have la : A.toArray = lanesOf fun j => .ofNat 256 (rd s.mem (a + j)) := by
    have L : Sponge.Lanes A.toArray := ⟨by simpa using lenA, fun j => by
      by_cases hj : j < 25
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (rdA j hj)) (load_lt (n := 8))
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp [lenA]; omega)]; decide⟩
    rw [← Sponge.lanesOf_toSt L]
    refine congrArg lanesOf (funext fun j => Fin.ext ?_)
    have := j.isLt
    simp only [Sponge.toSt, byte_load (rdA (j / 8) (by omega)), Fin.val_ofNat, Nat.mod_mod]
  by_cases w : a ≤ x ∧ x < a + 200
  · have sz : a + 200 ≤ s.mem.size := by
      rw [en.agree.1, en.size]; exact inside_le g fun r hr => (safe r hr).2.2
    have fs : (Keccak.f A.toArray).size = 25 := by rw [la]; exact ((Sponge.lanes_lanesOf _).f).1
    have := byte_load (p := x - a) (out.2 ((x - a) / 8) (by omega)).symm
    rw [show a + (x - a) = x by omega] at this
    rw [rd_splice_in w.1 (by simpa using w.2) (by omega), rd_of_lt (by simp; omega), Array.getElem_ofFn]
    rw [Sponge.keccakF_eq]
    show (Keccak.byte (Keccak.f (lanesOf _)) (x - a)) % 256 % 256 = _
    rw [← la, this, Nat.mod_mod, Nat.mod_mod]
  · rw [rd_splice_out (by simp; omega), c5 x (fun b hb wr => ?_) fun w' => ?_]
    · rfl
    · obtain rfl := List.mem_singleton.1 hb
      exact w
    · have w' : fp ≤ x ∧ x < c.P.work + c.work := w'
      rw [inside_append, Bool.or_eq_true, en.read] at hx
      rcases hx with ha | ha
      · exact lay.rw ha (inside_work (by omega) (by omega))
      · obtain ⟨r, hr, x1, x2⟩ := inside_iff.1 ha
        have := (safe r hr).2.1
        unfold apart at this
        simp only at this
        omega
end Small
