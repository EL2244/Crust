import Refine.GlazeEngine.Proof.Levels
import Refine.GlazeEngine.Proof.Start
/-! # The stages -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p : program.Program} {g : gates.Gates} {s : ℕ}
/-- The masks of the table in round s, from round 1 on. -/
def table : ℕ → List Fresh
  | 1 => (List.range 8).map leafMask | 2 => (List.range 4).map (twin (index 6)) | 3 => [twin (index 4) 4, twin (index 5) 4] | 4 => [twin (index 3) 0]
  | _ => []
omit X in
theorem round_parts (hs : 1 ≤ s) : round r s = (if s + 3 ≤ r.n then line r (twin (bit (r.n - 3 - s)) 0) else []) ++ lines r (table s) ++
    if s = last r then line r (mask 0) else [] := by
  have e : [[twin (index 2) 0], (List.range 4).map (twin (index 5)) ++ (List.range 4).map (twin (index 4)), (List.range 4).map (twin (index 6)),
      [twin (index 4) 4, twin (index 5) 4], [twin (index 3) 0]].getD s [] = table s := by
    rcases s with _ | _ | _ | _ | _ | s
    exacts [absurd hs (by omega), rfl, rfl, rfl, rfl, rfl]
  rw [round_eq, Glaze.Game.OnEngine.opens, e, if_neg (by omega), List.nil_append, List.flatMap_append, List.flatMap_append, last, lines]
  split_ifs <;> simp
/-- What the levels of the table hold before stage s. -/
def Levels (r : Request) (R : Prog.Run) (p : program.Program) (s : ℕ) (v : List program.Wires) : Prop :=
  (s = 2 → Level r R p v 8 fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2)) ∧ (s = 3 → Level r R p v 4 fun i w => w.node (i / 2) (i % 2)) ∧
  (s = 4 → Level r R p v 2 fun i w => w.side i) ∧ (5 ≤ s → Level r R p v 1 fun _ w => w.side 0 + w.times (index 3) 0)
theorem table_step {ls h c} (C : Core r g) (st : St r R p ls h c) (hc : c + 2 ^ 27 < 2 ^ 31) (a : Roots r R p g (r.n + 7)) {i : Usize} (hi : 1 ≤ i.val)
    (T : i.val = 1 → Three r R p g ∧ Rdys p g.triple) (L : Levels r R p i.val g.level.val) (rdy : 2 ≤ i.val → ∀ j < g.level.val.length, Rdys p g.level.val[j]!)
    (next : ls ++ lines r (table i.val) <+: order r) :
    (match i.val with
      | 1 => do let (x, q) ← g.leaves p; ok (x, q, 1#usize)
      | 2 => do let (x, q) ← g.third p; ok (x, q, 2#usize)
      | 3 => do let (x, q) ← g.second p; ok (x, q, 3#usize)
      | 4 => do let (x, q) ← g.root p; ok (x, q, 4#usize)
      | _ => ok (g, p, i) : Result _) ⦃ y => y.2.2.val = i.val ∧ Go r R p y.2.1 ls (lines r (table i.val)) h c (2 ^ 25) ∧
        y.1 = { g with level := y.1.level } ∧ Levels r R y.2.1 (i.val + 1) y.1.level.val ∧ (5 ≤ i.val → y.1 = g ∧ y.2.1 = p) ⦄ := by
  split <;> rename_i e
  · rw [e] at next ⊢
    refine spec_bind (leaves_spec C st (by omega) a (T e).1 (T e).2 hc next) fun ⟨x, q⟩ ⟨b, d, l⟩ => ?_
    exact spec.ret ⟨rfl, b, d, ⟨fun _ => l, nofun, nofun, by omega⟩, by omega⟩
  · rw [e] at next L ⊢
    refine spec_bind (third_spec C st (by omega) a (L.1 rfl) (fun j hj => rdy (by omega) j ((L.1 rfl).1 ▸ hj)) next) fun ⟨x, q⟩ ⟨b, d, l⟩ => ?_
    exact spec.ret ⟨rfl, b, d, ⟨nofun, fun _ => l, nofun, by omega⟩, by omega⟩
  · rw [e] at next L ⊢
    refine spec_bind (second_spec C st (by omega) a (L.2.1 rfl) (fun j hj => rdy (by omega) j ((L.2.1 rfl).1 ▸ hj)) next) fun ⟨x, q⟩ ⟨b, d, l⟩ => ?_
    exact spec.ret ⟨rfl, b, d, ⟨nofun, nofun, fun _ => l, by omega⟩, by omega⟩
  · rw [e] at next L ⊢
    refine spec_bind (root_spec C st (by omega) a (L.2.2.1 rfl) (fun j hj => rdy (by omega) j ((L.2.2.1 rfl).1 ▸ hj)) next) fun ⟨x, q⟩ ⟨b, d, l⟩ => ?_
    exact spec.ret ⟨rfl, b, d, ⟨nofun, nofun, nofun, fun _ => l⟩, by omega⟩
  · rename_i e1 e2 e3
    have five : 5 ≤ i.val := by
      have a1 : i.val ≠ 1 := e1; have a2 : i.val ≠ 2 := e2; have a3 : i.val ≠ 3 := e3; have a4 : i.val ≠ 4 := e; omega
    have t : table i.val = [] := by obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' five; rw [hk]; rfl
    rw [t]
    exact spec.ret ⟨rfl, (Go.refl st).weaken (by omega), rfl, ⟨by omega, by omega, by omega, fun _ => L.2.2.2 five⟩, fun _ => ⟨rfl, rfl⟩⟩
/-- Past its last bit the chain stands still. -/
theorem chain_idle {d} (ch : Chain r R p g d) (hd : r.n < d + 3) (q) : g.chain_step q = ok (g, q) := by
  have := ch.next
  rw [if_neg (by omega), Option.map_eq_none_iff] at this
  unfold gates.Gates.chain_step
  rw [this]

/-- Stage s opens its round. Stage 0 first tests the squares. -/
theorem stage_spec (hs : s ≤ last r) (st : St r R p (before r s) (before r s).length (cost s)) (idle : p.waiting.val = []) (inv : Inv r R p s g) :
    gates.Gates.impl.stage g p ⦃ y => if s = 0 ∧ ¬ Rooted r R.vals then y.1 = .Err .OpenedValue else y.1 = .Ok true ∧
      Go r R p y.2.2 (before r s) (round r s) (before r s).length (cost s) (2 ^ 26) ∧ Inv r R y.2.2 (s + 1) y.2.1 ⦄ := by
  have C := inv.core
  have n3 := C.placed.fits.2.1; have n23 := C.short
  have top : last r ≤ 21 := by unfold last; omega
  have low : 5 ≤ last r ∧ r.n ≤ last r + 2 := by unfold last; omega
  unfold gates.Gates.impl.stage
  refine spec_bind (Pl.add_is (n := s + 1) (by rw [inv.stage]; rfl) (by omega)) fun i hi => ?_
  have C' : Core r { g with stage := i } := ⟨C.placed, C.short, C.far, C.coefficients⟩
  split
  · rename_i e
    obtain rfl : s = 0 := inv.stage ▸ congrArg UScalar.val e
    refine spec_bind (start_spec C' st ⟨inv.roots.lengths, inv.roots.each⟩) ?_
    rintro ⟨x, g1, p1⟩ h
    by_cases sq : Rooted r R.vals
    · rw [if_pos sq] at h
      obtain ⟨rfl, go, c1, e1, a1, ch, li, T⟩ : x = _ ∧ _ := h
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec.ret ?_
      rw [if_neg (by simp [sq])]
      exact ⟨rfl, go, c1, (congrArg UScalar.val e1).trans hi, a1, fun _ => ch, fun _ => li, fun _ => T, nofun, nofun, nofun, by omega, by omega⟩
    · rw [if_neg sq] at h
      obtain rfl : x = _ := h
      simp [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, sq,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rename_i e
  have one : 1 ≤ s := by have : g.stage.val ≠ 0 := fun q => e (UScalar.eq_of_val_eq q); have := inv.stage; omega
  have cs : cost s + 2 ^ 29 < 2 ^ 31 := by unfold cost; omega
  have a : Roots r R p g (r.n + 7) := by have := inv.roots; rwa [if_neg (by omega)] at this
  have ch := inv.chain one
  have ready (w : program.Wires) : Rdys p w := fun _ _ => rdy_of_none idle _
  have whole : before r s ++ round r s <+: order r := before_succ ▸ before_prefix (by omega)
  rw [round_parts one, ← List.append_assoc, ← List.append_assoc] at whole
  refine spec_bind (Pₘ := fun y : gates.Gates × program.Program => (Go r R p y.2 (before r s)
    (if s + 3 ≤ r.n then line r (twin (bit (r.n - 3 - s)) 0) else []) (before r s).length (cost s) (2 ^ 21) ∧ Chain r R y.2 y.1 (s + 1) ∧
    y.1 = { { g with stage := i } with next_bit := y.1.next_bit, chain := y.1.chain }) ∧ (r.n < s + 3 → y = ({ g with stage := i }, p))) ?_ ?_
  · have sp := chain_step_spec C' st (by omega) ⟨a.lengths, a.each⟩ (d := s) ⟨ch.next, ch.value⟩ (fun _ => ready _)
      (.trans ((List.prefix_append _ _).trans (List.prefix_append _ _)) whole)
    by_cases q : r.n < s + 3
    · rw [chain_idle (g := { g with stage := i }) ⟨ch.next, ch.value⟩ q] at sp ⊢
      rw [spec_ok] at sp
      exact spec.ret ⟨sp, fun _ => rfl⟩
    · exact spec_mono sp fun y h => ⟨h, fun c => absurd c q⟩
  rintro ⟨g1, p1⟩ ⟨⟨go1, ch1, e1⟩, still⟩
  dsimp only at go1 ch1 e1
  have L : Levels r R p s g.level.val := ⟨inv.leaves, inv.nodes, inv.sides, inv.table⟩
  have lv : g1.level = g.level := by rw [e1]
  have C1 : Core r g1 := e1 ▸ ⟨C.placed, C.short, C.far, C.coefficients⟩
  have a1 : Roots r R p1 g1 (r.n + 7) := e1 ▸ Roots.mono ⟨a.lengths, a.each⟩ go1.later
  have keep {n F} (l : Level r R p g.level.val n F) : Level r R p1 g1.level.val n F := lv ▸ l.mono go1.later
  have valid (j) (hj : j < g.level.val.length) (h2 : 2 ≤ s) : Valid p g.level.val[j]! := by
    obtain rfl | rfl | rfl | h5 : s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega
    exacts [((L.1 rfl).2 j ((L.1 rfl).1 ▸ hj)).valid, ((L.2.1 rfl).2 j ((L.2.1 rfl).1 ▸ hj)).valid,
      ((L.2.2.1 rfl).2 j ((L.2.2.1 rfl).1 ▸ hj)).valid, ((L.2.2.2 h5).2 j ((L.2.2.2 h5).1 ▸ hj)).valid]
  have es := inv.stage
  refine spec_bind (table_step C1 go1.st (by omega) a1 (i := g.stage) (by omega) (fun q => ?_) (es ▸ ⟨fun q => keep (L.1 q), fun q => keep (L.2.1 q),
    fun q => keep (L.2.2.1 q), fun q => keep (L.2.2.2 q)⟩) (fun q j hj => lv ▸ (ready _).mono (valid j (lv ▸ hj) (by omega)) go1.later)
    (by rw [es]; exact (List.prefix_append _ _).trans whole)) ?_
  · have T := inv.three (es ▸ q)
    exact e1 ▸ ⟨Three.mono ⟨T.pairs, T.triple⟩ go1.later, (ready _).mono T.triple.valid go1.later⟩
  rintro ⟨g2, p2, k⟩ ⟨hk, go2, e2, L2, same⟩
  dsimp only at hk go2 e2 L2 same
  rw [es] at hk go2 L2 same
  have go := go1.trans go2
  have C2 : Core r g2 := e2 ▸ ⟨C1.placed, C1.short, C1.far, C1.coefficients⟩
  have a2 : Roots r R p2 g2 (r.n + 7) := e2 ▸ Roots.mono ⟨a1.lengths, a1.each⟩ go2.later
  have ch2 : Chain r R p2 g2 (s + 1) := e2 ▸ ⟨ch1.next, ch1.value.mono go2.later⟩
  have st2 : g2.stage.val = s + 1 := by rw [e2, e1]; exact hi
  have li2 : g2.links = g.links := by rw [e2, e1]
  refine spec_bind (last_spec C2) fun j hj => ?_
  rw [round_parts one]
  split
  · rename_i q
    obtain rfl : s = last r := hk.symm.trans ((congrArg UScalar.val q).trans hj)
    obtain ⟨rfl, rfl⟩ := same (by omega)
    cases still (by omega)
    have v := ch2.value
    rw [min_eq_right (by omega)] at v
    rw [if_pos rfl, List.append_assoc (before r _)] at whole
    refine spec_bind (open_e_spec C2 go.st (by omega) v (ready _) (L2.2.2.2 (by omega)) (ready _) whole) ?_
    rintro ⟨g3, p3⟩ ⟨go3, e3, h3, t3⟩
    dsimp only at go3 e3 h3 t3
    have C3 : Core r g3 := e3 ▸ ⟨C2.placed, C2.short, C2.far, C2.coefficients⟩
    refine spec_bind (last_spec C3) fun j' hj' => spec.ret ?_
    rw [if_neg (by omega), if_pos rfl]
    refine ⟨congrArg _ (decide_eq_true (show k.val ≤ j'.val by omega)), (go.trans go3).weaken (by norm_num), C3, by rw [e3]; exact hi, ?_, fun _ => ?_,
      fun _ => by rw [e3]; exact inv.links one, by omega, by omega, by omega, by omega, fun _ => ?_, fun _ => ⟨h3, t3⟩⟩
    · rw [if_neg (by omega), e3]; exact Roots.mono ⟨a2.lengths, a2.each⟩ go3.later
    · rw [e3]; exact ⟨ch2.next, ch2.value.mono go3.later⟩
    · rw [e3]; exact (L2.2.2.2 (by omega)).mono go3.later
  · rename_i q
    have ne : s ≠ last r := fun c => q (UScalar.eq_of_val_eq (by omega))
    rw [bind_tc_ok]
    refine spec_bind (last_spec C2) fun j' hj' => spec.ret ?_
    rw [if_neg (by omega), if_neg ne, List.append_nil]
    exact ⟨congrArg _ (decide_eq_true (show k.val ≤ j'.val by omega)), go.weaken (by norm_num), C2, st2, by rwa [if_neg (by omega)], fun _ => ch2,
      fun _ => li2 ▸ inv.links one, by omega, L2.1, L2.2.1, L2.2.2.1, L2.2.2.2, by omega⟩
/-- The call after the last stage changes nothing but the count. -/
theorem stage_last (inv : Inv r R p (last r + 1) g) :
    gates.Gates.impl.stage g p ⦃ y => y.1 = .Ok false ∧ y.2.2 = p ∧ Inv r R p (last r + 2) y.2.1 ⦄ := by
  have C := inv.core
  have n3 := C.placed.fits.2.1; have n23 := C.short
  have top : last r ≤ 21 := by unfold last; omega
  have low : 5 ≤ last r ∧ r.n ≤ last r + 2 := by unfold last; omega
  have ch := inv.chain (by omega)
  have es := inv.stage
  unfold gates.Gates.impl.stage
  refine spec_bind (Pl.add_is (n := last r + 2) (by rw [es]; rfl) (by omega)) fun i hi => ?_
  have C' : Core r { g with stage := i } := ⟨C.placed, C.short, C.far, C.coefficients⟩
  rw [if_neg fun q => by have := congrArg UScalar.val q; simp at this; omega, chain_idle (g := { g with stage := i }) ⟨ch.next, ch.value⟩ (by omega), bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  split <;> try omega
  rw [bind_tc_ok]
  refine spec_bind (last_spec C') fun j hj => ?_
  rw [if_neg fun q => by have := congrArg UScalar.val q; omega, bind_tc_ok]
  refine spec_bind (last_spec C') fun k hk => spec.ret ⟨?_, rfl, C', hi, ?_, fun _ => ⟨?_, ?_⟩, fun _ => inv.links (by omega), by omega, by omega, by omega,
    by omega, fun _ => inv.table (by omega), fun _ => inv.tie (by omega)⟩
  · exact congrArg _ (decide_eq_false (show ¬ g.stage.val ≤ k.val by omega))
  · exact ⟨inv.roots.lengths, inv.roots.each⟩
  · rw [ch.next, if_neg (by omega), if_neg (by omega)]
  · rw [min_eq_right (by omega)]; have := ch.value; rwa [min_eq_right (by omega)] at this
end Refine.GlazeEngine.Prog
