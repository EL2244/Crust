import NistP.GoSmall.Seam.Units.Unit
import NistP.GoSmall.Trace.Link.Sizes
/-! # Lookups in secret tables -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link
variable {F : Forms} {C : Curve} {h : Pair C F} {T : Target}

def tableGiven (t off n : ℕ) : Given := { content := .table t, off := 8 * off, slice := some (some n) }
def digitsGiven (ds : List Trace.Arg) : Given := { content := .items ds, unit := 2, size := some (ds.length * 2), slice := some (some ds.length) }

/-- The arguments behind the space: the table is parameter j, the digits are parameter j'. -/
structure Handed (k : Call) (ts : List Words.T) (r : List Trace.Arg) (t len : ℕ) (ds : List Trace.Arg) (c : Scan) (gs : List Given) (j j' : ℕ) : Prop where
  give : giveAll k ts r = some gs
  few : gs.length < 2 ^ 8
  table : ∃ off n, off + n ≤ len ∧ gs[j]? = some (tableGiven t off n) ∧ ∀ g ∈ gs, g = tableGiven t off n ∨ g = digitsGiven ds ∨ ∃ x, g = wordGiven x
  digits : gs[j']? = some (digitsGiven ds)
  slots : ∀ env g L, (∃ l z, g = { content := .cells l, size := z }) → ∃ args, stacked env (g :: gs) L = .ofNat 64 (L.object 0).2 :: args ∧
    List.Forall₂ (fun (a : W) => fun | Slot.num n => a = .ofNat 64 n | .table o => a = .ofNat 64 (L.object (j + 1)).2 + .ofNat 64 (8 * o) | .digits => a = .ofNat 64 (L.object (j' + 1)).2 | .unused => True) args c.slots

def Scanned (F : Forms) (ty : Words.T) (P : Package) : Prop :=
  ∃ d ∈ P.funcs, d.name = "scan" ++ F.vec.suffix ∧ d.body = .none ∧ d.receiver = [] ∧ d.results = [] ∧ ∃ ts, d.params.map (·.2) = ty :: ts ∧
    ∀ k σ r t len off ds nums c, ¬ vast k → grouped k → ordered k → F.vec.space k.args = some (σ, r) → F.vec.looked r = some (t, len, off, ds, nums) → F.vec.scan len off ds.length nums = some c → ds.all small →
      (∃ gs j j', Handed k ts r t len ds c gs j j') ∧ c.lanes ≠ [] ∧ len ≤ 2 ^ 16 ∧ ds.length ≤ 96 ∧ c.over ≤ 16 ∧ ∀ x ∈ c.beside, ∀ i, x.1 ≤ i → i < x.1 + x.2 → inSpace F.vec i

theorem crosses_look {ty text abi P} (R : Ready T F C.p ty text abi P) (Sc : Scanned F ty P) {k : Call} {σ r t len off ds nums c} (td : tidy T.arm k) (k0 : k.count = 0) (e1 : F.vec.space k.args = some (σ, r))
    (n : k.name = "scan" ++ F.vec.suffix) (e2 : F.vec.looked r = some (t, len, off, ds, nums)) (e3 : F.vec.scan len off ds.length nums = some c) (sm : ds.all small) (mt : ∃ o n, .tab t o n ∈ k.args)
    (ha : ∀ known a, F.act known k = some a → a = { lanes := c.lanes.map fun x => (x.1.moved σ, .cast (if x.2.2 = 1 then "scan.n" else "scan.x") [.tab t 0 0, ds.getD x.2.1 (.items 0)])
                                                    junk := c.junk.map σ, needs := [("length", [.tab t 0 0, .int len])] }) :
    Crosses h true T k ⟨.look len off ds.length nums, .table t 0 len :: ds.map .word, c.lanes.map (·.1.cells.map σ), 0, c.junk.map σ⟩ := by
  obtain ⟨g, hg, S⟩ := R.space k σ r (tidy_small td) (tidy_grouped td) e1
  obtain ⟨d, hd, dn, nb, dr, dz, ts, pa, sc⟩ := Sc
  obtain ⟨⟨gs, j, j', H⟩, ne, l16, d96, ov, bes⟩ := sc k σ r t len off ds nums c (tidy_small td) (tidy_grouped td) (tidy_ordered td) e1 e2 e3 sm
  obtain ⟨pr, lb⟩ := R.prims "scan" (by simp)
  obtain ⟨o', n', onn, gj, kinds⟩ := H.table
  have b (q) (hq : F.prims.lookup k.name = some q) : bind F.name P d none q k = some (g :: gs, none) := by
    simp only [← n, hq, Option.any_some, decide_eq_true_eq] at pr
    exact bind_unit nb dr dz (dn.trans n.symm) pr.1 pr.2.1 pr.2.2 k0 (by rw [pa, giveAll, hg, Option.bind_some, H.give]; rfl)
  refine ⟨fun _ => { package := P, decl := d, code := text }, R.met S pa nb (dn ▸ lb) (fun x hx => ?_) H.few b, fun _ _ _ _ act ι _ s Φ ea B X _ => ?_⟩
  · rcases kinds x hx with rfl | rfl | ⟨_, rfl⟩ <;> simp [tableGiven, digitsGiven, wordGiven, Given.pointer, Given.data]
  obtain rfl := ha _ _ ea
  have tl : (s.env t).asTable.length = len := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
    have p := B.lanes _ _ _ (.inl (List.mem_map_of_mem hx))
    obtain ⟨u, en⟩ : ∃ n, (ds.getD x.2.1 (.items 0)).ideal ι = [n] := look_known (by split <;> simp) p
    simp only [List.map, ideal_tab, en, ideal] at p
    have p : (ι t).head? = some 1 ∧ 3 + 2 * (u % 2 ^ 15 / 2) < (ι t).length := by split at p <;> exact p
    exact (entry 1 (by decide) (B.data t (.inr mt)) p.1 le_rfl p.2 (B.needs _ List.mem_cons_self)).1
  have tb : (tableGiven t o' n').bytes s.env = 8 * len := by simp [tableGiven, Given.bytes, Given.elements, tl]
  have db : (digitsGiven ds).bytes s.env = 2 * ds.length := Nat.mul_comm ..
  obtain ⟨q, hq, -⟩ := (Option.any_eq_true ..).1 pr
  obtain ⟨runs, rn, eg⟩ := S.cells
  have X := X R.package hd q _ _ (n ▸ hq) (b q (n ▸ hq)) (List.forall_mem_cons.2 ⟨by simp [eg, Given.data], fun x hx => by
    rcases kinds x hx with rfl | rfl | ⟨_, rfl⟩ <;> simp [tableGiven, digitsGiven, wordGiven, Given.pointer, Given.data, Given.bytes, Given.elements, Given.length, tl] <;> omega⟩)
  rw [if_pos nb] at X
  obtain ⟨env, u', a, L, pace, A, E, al, fx, fin⟩ := X R.code.1 (List.forall_mem_cons.2 ⟨by have := R.size; simp [eg, Given.bytes]; omega, fun x hx => by
    rcases kinds x hx with rfl | rfl | ⟨_, rfl⟩
    · rw [tb]; omega
    · rw [db]; omega
    · simp [wordGiven, Given.pointer]⟩)
  obtain ⟨args, st, slots⟩ := H.slots (Function.update s.env 999 (.num pace)) g L ⟨_, _, eg⟩
  rw [st] at E fin
  obtain ⟨entry, at', Tr, look⟩ := (R.served env E.loaded).2
  obtain ⟨a1, a2, -⟩ := R.abi "scan"
  have sp : (abi "scan").sp = if T.arm then A64.spLoc else 4 := by rw [Asm.Abi.sp, a1]
  obtain ⟨r1, r2, -, r4, -⟩ := E.stack
  rw [← sp] at r1 r2 r4
  have kt := r4 _ _ (.inl (.inr ⟨j + 1, _, gj, rfl, rfl, tb.symm⟩))
  have kd := r4 _ _ (.inl (.inr ⟨j' + 1, _, H.digits, rfl, rfl, db.symm⟩))
  have nat {x : ℕ} (b : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b]
  have ins := h.fine.inside.2 _ _ _ _ _ e3
  have near (i) (hi : Task.Near ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩ i) : inSpace F.vec i := by
    rcases hi with x | x | ⟨x, hx, y⟩
    exacts [ins i (by simpa [Task.written] using x), (nomatch x), bes x hx i y.1 y.2]
  have far {i x} (e : (g :: gs)[i]? = some x) (dx : x.data) (z : (L.object i).1 = 0 ∧ (L.object i).2 + x.bytes s.env + 64 ≤ 2 ^ 64 ∧ Apart (L.object i) (x.bytes s.env) (0, (a.reg (abi "scan").sp).toNat - room) (room + 8 * ((BitVec.ofNat 64 (L.object 0).2 :: args).length + 1))) :
      Asm.Apart (.ofNat 64 (L.object i).2) (x.bytes s.env) (a.reg (abi "scan").sp - .ofNat 64 (abi "scan").below) (abi "scan").below ∧
      ∀ y, Task.Near ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩ y → Asm.Apart (.ofNat 64 (L.object i).2) (x.bytes s.env) (.ofNat 64 (L.object 0).2 + .ofNat 64 (8 * y)) 8 := by
    refine ⟨?_, fun y hy => ?_⟩
    · rw [sub_nat _ (by omega), Asm.Apart, nat (by omega), nat (by omega)]; simp only [Apart, z.1] at z; omega
    · obtain ⟨w1, w2, -⟩ := S.word A (near y hy)
      obtain ⟨q, hq, v, hv, x1, -⟩ := S.at' y (near y hy)
      have p := A.read i x e dx g (.head _) q hq v hv
      have ⟨c1, c2, _⟩ := A.spot w1
      rw [← x1] at p
      rw [← BitVec.ofNat_add, Asm.Apart, nat (by omega), nat (by omega)]; simp only [Apart, z.1, c1] at p; omega
  obtain ⟨n1, a', run, back, -, val, M, tc⟩ := look len off ds.length nums c _ (.ofNat 64 (L.object (j + 1)).2) (.ofNat 64 (L.object (j' + 1)).2) args a u' e3 slots (R.entry S pa E al fx (dn ▸ at'))
    (by rw [nat (by omega)]; omega) (by rw [nat (by omega)]; omega) (by rw [nat (by omega)]; exact al (j + 1) _ gj rfl)
    (List.forall_mem_cons.2 ⟨tb ▸ far gj rfl (tb ▸ kt), List.forall_mem_singleton.2 (db ▸ far H.digits rfl (db ▸ kd))⟩)
  obtain ⟨φ, rest⟩ := S.ends A E (fun i hi => .inl ⟨i, hi, rfl, rfl⟩) a1 a2 run (fun x hx => by
    rcases tc x hx with y | ⟨ld, y | y⟩
    · refine E.touch a1 a2 (by simp) (size := F.vec.size) (fun i hi => ?_) (S.stored E) y
      have := R.beside.1
      rcases hi with hi | hi
      · have := near i hi; unfold inSpace at this; omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi; exact R.beside.2.1 _ z hz
    · exact .inr (.inr (.inr ⟨_, _, .inr ⟨ld, j + 1, _, gj, rfl, rfl, rfl⟩, within_mono (i := 0) (by simpa using y) (by rw [tb]; omega)⟩))
    · exact .inr (.inr (.inr ⟨_, _, .inr ⟨ld, j' + 1, _, H.digits, rfl, rfl, rfl⟩, within_mono (i := 0) (by simpa using y) (by rw [db, if_pos (show (digitsGiven ds).unit = 2 from rfl)]; omega)⟩))) back (fun i hi => near i (.inl hi)) M (fin a')
  have both {i} (hi : inSpace F.vec i) := A.both (m' := a'.mem) (S.word A hi).1 (S.word A hi).2.1 []
  have table : (List.range len).map (Asm.word a.mem (.ofNat 64 (L.object (j + 1)).2)) = (s.env t).asTable := List.ext_getElem (by simp [tl]) fun i _ hi => by
    rw [List.getElem_map, List.getElem_range, (A.data (j + 1) _ gj).word (x := (s.env t).asTable[i].toNat) (by simp [tableGiven, Given.elements, hi])]; simp
  have digit (i) (hi : i < ds.length) : Asm.digitAt a.mem (.ofNat 64 (L.object (j' + 1)).2) i % 2 ^ 15 = (value s.env ds[i]).number % 2 ^ 15 := by
    have := ((A.data (j' + 1) _ H.digits).read (i := i) (x := (value s.env ds[i]).number) (by simp [digitsGiven, Given.elements, hi]) Nat.two_pos).2.2
    simp only [digitsGiven] at this
    simp only [Asm.digitAt, Isa.Core.Mem.word, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, show min 8 2 = 2 from rfl, this, BitVec.toNat_ofNat]; omega
  refine ⟨_, [], φ, fun c' t' ds' e' x _ i e he => ?_, fun y c1 c2 => rest y fun x => ?_, k0.symm, nofun, fun i _ => congrFun (after_env (List.forall_mem_cons.2 ⟨by simp [eg], fun x hx => ?_⟩) _) i⟩
  · cases e3.symm.trans e'
    cases x
    have me := List.mem_of_getElem? he
    obtain ⟨-, c2, -⟩ := (h.fine.scans _ _ _ _ _ e3).2 e me
    have dg : ((List.map (fun x : In => x.read s.mem s.env) (ds.map In.word)).flatten.getD e.2.1 0).toNat % 2 ^ 15 = (value s.env ds[e.2.1]).number % 2 ^ 15 := by
      simp only [List.map_map, Function.comp_def, In.read, ← List.flatMap_def, ← List.map_eq_flatMap]
      rw [getD_get _ _ (by simpa using c2), List.getElem_map, BitVec.toNat_ofNat]; omega
    have v := val e me
    simp only [digit _ c2, table] at v
    simp only [dg]
    simp only [In.read, List.drop_zero, List.take_of_length_le tl.le, List.append_nil]
    intro lt w hw
    have := v lt w hw
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 he
    rw [getD_get _ _ (by simpa using hi), List.getElem_map, List.getElem_map, List.map_map]
    rwa [show List.map (_ ∘ σ) c.lanes[i].1.cells = _ from List.map_congr_left fun y hy => (both (ins y (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, me, hy⟩)))).2.symm]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 x
    simp only [Task.written, List.flatMap_nil, List.append_nil] at hi
    rcases List.mem_append.1 hi with j | j
    · exact c1 (List.mem_map_of_mem j)
    · obtain ⟨y, hy, j⟩ := List.mem_flatMap.1 j
      exact c2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hy, List.mem_map_of_mem j⟩)
  · rcases kinds x hx with rfl | rfl | ⟨_, rfl⟩ <;> rfl

/-- The units and lookups of a field. -/
theorem part_vector {ty text abi P} (R : Ready T F C.p ty text abi P) (Sc : Scanned F ty P) : Part h true T (· matches .unit .. | .look ..) := fun k Q e _ td r => by
  have n : k.name ∈ F.vec.names := by
    have := Tie.own_theorems e
    revert this r; cases Q.rel <;> simp [Vector.names] <;> intros <;> simp_all
  rw [plan, if_pos n] at e
  simp only [vector, Bool.not_true, Bool.false_eq_true, if_false] at e
  split at e
  · repeat' split at e
    all_goals cases e <;> cases r
  split at e
  · repeat' split at e
    all_goals cases e <;> cases r
  split at e
  · repeat' split at e
    all_goals cases e <;> cases r
  rename_i u1 u2 u3
  obtain ⟨u4, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
    obtain ⟨σ, r, e1, a, m, x, y, o, e2, -, rfl⟩ := e
    cases ‹_ = true›
  rename_i uw
  obtain ⟨u6, e⟩ := Option.ite_none_left_eq_some.1 e
  rw [not_not] at u6
  split at e <;> rename_i u5 <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
  · obtain ⟨σ, r, e1, t, len, off, ds, nums, e2, c, e3, sm, rfl⟩ := e
    have s := space_cells e1
    refine crosses_look R Sc td u6 e1 u5 e2 e3 sm ((looked_in e2).2.imp fun _ x => x.imp fun _ => s.2 _) fun _ _ q => ?_
    have q := act_vec h n s.1 q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u1, if_neg u2, if_neg u3, if_neg u4, if_neg uw, if_pos u5] at q
    simpa only [e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, eq_comm] using q
  · obtain ⟨σ, r, e1, u, e2, l, e3, t, e4, rfl⟩ := e
    exact crosses_unit R td u6 e1 (List.mem_of_find?_eq_some e2) (beq_iff_eq.1 (List.find?_some (p := fun x => x ++ F.vec.suffix == k.name) e2)).symm e3 e4

end NistP.GoSmall.Seam
