import NistP.GoSmall.Asm.Joint
/-! # The calls of `Joint`, as runs of the program -/
namespace NistP.GoSmall.Asm.Jointly
open Isa Isa.Core Isa.X86 Trace
set_option maxRecDepth 100000

/-- The program is entered at the label with sources in range, not all zero, that meet the equations; it returns, and the space holds the results. -/
def Ran (q : Program) (label : String) (V : Vector) (p : ℕ) (u : String) (args : List ℕ) : Prop :=
  ∃ (A : Abi) (env : Env) (entry : ℕ) (w : W) (s s' : State) (k : ℕ) (seen : List Event) (t : Task) (ν : Trace.Src → ZMod p),
    Loaded env q ∧ q.labels.lookup label = some entry ∧ A.Entry env q entry V.size w (args.map (.ofNat 64)) s ∧ run env k (fun _ _ => 0) s = some (s', seen) ∧ A.Back s s' ∧
    V.task u (fun _ => 16) args = some t ∧ t.lanes ≠ [] ∧ (∀ x ∈ t.lanes.flatMap (·.2.srcs), V.Holds p x.cls (x.cells.map (word s.mem w)) (ν x)) ∧ (∃ x ∈ t.lanes.flatMap (·.2.srcs), ν x ≠ 0) ∧
    (∀ x c l j, (x, Elem.chain c l j) ∈ t.lanes → ∀ e ∈ (c.run (ring p) (l.map ν)).2, e.1 = e.2) ∧
    ∀ x ∈ t.lanes, V.Holds p x.1.cls (x.1.cells.map (word s'.mem w)) (x.2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) ν)

theorem Ran.of {q l A V p u args} (hq : q ∈ [ifma, avx2, neon]) (h : ∀ env, Loaded env q → Performs env q l A V p u) (r : ready A V p u args (ones V) = true) : Ran q l V p u args := by
  simp only [ready, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r
  obtain ⟨t0, e0, t, e, ⟨⟨⟨⟨⟨⟨⟨⟨⟨n, b⟩, z⟩, fx⟩, src⟩, same⟩, ne⟩, rg⟩, nz⟩, eq⟩⟩ := r
  obtain ⟨env, w, sp, τ, δ, hl, -, -, -, -, M⟩ := units_met A b _ z q hq
  obtain ⟨entry, lab, T, h⟩ := h env hl
  obtain ⟨s, -, E, c, -⟩ := M entry (args.map (.ofNat 64)) (fun i => (A.fixed.lookup i).getD (ones V i)) (ones V) id (by simpa using n) fun x hx => ⟨(fx x hx).1, by rw [(fx x hx).2]; rfl⟩
  obtain ⟨k, s', ran, back, d, -⟩ := h args t0 w s (fun _ _ => 0) e0 E
  have held (x) (hx : x ∈ t.lanes.flatMap (·.2.srcs)) : V.Holds p x.cls (x.cells.map (word s.mem w)) (residue V p (ones V) x) := by
    rw [List.map_congr_left (g := ones V) fun i hi => by
      have := src i (same ▸ List.mem_flatMap.2 ⟨x, hx, hi⟩); rw [c i this.1, this.2]; rfl]
    exact rg x hx
  have eqs x c l j (hx : (x, Elem.chain c l j) ∈ t.lanes) : ∀ e ∈ (c.run (ring p) (l.map (residue V p (ones V)))).2, e.1 = e.2 := by simpa using eq _ hx
  exact ⟨A, env, entry, w, s, s', k, _, t, _, hl, lab, E, ran, back, e, ne, held, nz, eqs, d _ t e _ held eqs⟩

/-- STATUS: each IFMA unit on a space runs from a state that meets all premises of its theorem. -/
theorem ifma_runs : ∀ c ∈ calls, Ran ifma ("Lgo_" ++ c.1 ++ "384") (planes false) params384.p c.1 c.2 ∧ Ran ifma ("Lgo_" ++ c.1 ++ "521") (planes true) params521.p c.1 c.2 := by
  simp only [calls, List.forall_mem_cons]
  exact ⟨⟨Ran.of (by simp) (fun _ => mul384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => mul521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => wide384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => wide521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => sum384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => sum521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => move384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => move521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => Planes.double384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => Planes.double521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => Planes.steps384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => Planes.steps521_ok) (by decide +kernel)⟩, nofun⟩

/-- STATUS: the same for AVX2. -/
theorem avx2_runs : ∀ c ∈ pairCalls, Ran avx2 ("Lgo_" ++ c.1 ++ "pairs384") (pairs false) params384.p c.1 c.2 ∧ Ran avx2 ("Lgo_" ++ c.1 ++ "pairs521") (pairs true) params521.p c.1 c.2 := by
  simp only [pairCalls, List.forall_mem_cons]
  exact ⟨⟨Ran.of (by simp) (fun _ => mulPairs384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => mulPairs521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => sumPairs384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => sumPairs521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => movePairs384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => movePairs521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => doublePairs384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => doublePairs521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ => stepPairs384_ok) (by decide +kernel), Ran.of (by simp) (fun _ => stepPairs521_ok) (by decide +kernel)⟩, nofun⟩

/-- STATUS: the same for arm64, with SVE2. -/
theorem neon_runs : ∀ c ∈ trioCalls, Ran neon ("Lgo_" ++ c.1 ++ "384") trios384 params384.p c.1 c.2 ∧ Ran neon ("Lgo_" ++ c.1 ++ "521") trios521 params521.p c.1 c.2 := by
  simp only [trioCalls, List.forall_mem_cons]
  exact ⟨⟨Ran.of (q := neon) (by simp) (fun _ => Arm.products384_ok 1 (by omega)) (by decide +kernel), Ran.of (q := neon) (by simp) (fun _ => Arm.products521_ok 1 (by omega)) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ h => .full h Arm.sum384_ok) (by decide +kernel), Ran.of (by simp) (fun _ h => .full h Arm.sum521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (by simp) (fun _ h => .full h Arm.move384_ok) (by decide +kernel), Ran.of (by simp) (fun _ h => .full h Arm.move521_ok) (by decide +kernel)⟩,
    ⟨Ran.of (q := neon) (by simp) (fun _ => Arm.double384_ok 1 (by omega)) (by decide +kernel), Ran.of (q := neon) (by simp) (fun _ => Arm.double521_ok 1 (by omega)) (by decide +kernel)⟩,
    ⟨Ran.of (q := neon) (by simp) (fun _ => Arm.steps384_ok 1 (by omega)) (by decide +kernel), Ran.of (q := neon) (by simp) (fun _ => Arm.steps521_ok 1 (by omega)) (by decide +kernel)⟩, nofun⟩

/-- The program is entered at the label with a table of k words 2^32 + 1 and digits 3; it returns, and the space holds entry 1, which is not zero, the second coordinate negated. -/
def Scanned (q : Program) (label : String) (V : Vector) (p k off count : ℕ) (nums : List ℕ) : Prop :=
  ∃ (A : Abi) (env : Env) (entry : ℕ) (w τ δ : W) (args : List W) (s s' : State) (n : ℕ) (seen : List Event) (c : Scan),
    Loaded env q ∧ q.labels.lookup label = some entry ∧ V.scan k off count nums = some c ∧ c.lanes ≠ [] ∧
    List.Forall₂ (fun (a : W) => fun | Slot.num n => a = .ofNat 64 n | .table o => a = τ + .ofNat 64 (8 * o) | .digits => a = δ | .unused => True) args c.slots ∧
    A.Entry env q entry V.size w args s ∧ (List.range k).map (word s.mem τ) = .replicate k 0x100000001 ∧ (∀ j < count, digitAt s.mem δ j = 3) ∧
    run env n (fun _ _ => 0) s = some (s', seen) ∧ A.Back s s' ∧
    ∀ x ∈ c.lanes, ∃ v ≠ 0, V.Holds p V.stored (V.entry (.replicate k 0x100000001) 1 1 x.2.2) v ∧ V.Holds p x.1.cls (x.1.cells.map (word s'.mem w)) (if x.2.2 = 1 then -v else v)

theorem Scanned.of {q l A V p k off count nums} (hq : q ∈ [ifma, avx2, neon]) (h : ∀ env, Loaded env q → Looks env q l A V p) (r : seeks A V p k off count nums = true) : Scanned q l V p k off count nums := by
  simp only [seeks, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.isEmpty_iff] at r
  obtain ⟨c, e, ⟨⟨⟨⟨⟨⟨⟨⟨⟨b, z⟩, fx⟩, n⟩, hk⟩, hb⟩, cells⟩, near'⟩, ne⟩, two⟩, each⟩ := r
  have near (i) (hi : Trace.Task.Near ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩ i) : i < V.size := by
    rcases hi with hi | hi | ⟨r, hr, -, hi⟩
    · exact cells i (by simpa [Task.written] using hi)
    · simp [Task.sources] at hi
    · exact hi.trans_le (near' r hr)
  obtain ⟨env, w, sp, τ, δ, hl, n1, n2, al, ap, M⟩ := units_met A b _ z q hq
  obtain ⟨entry, lab, T, h⟩ := h env hl
  obtain ⟨s, rfl, E, -, tb, dg⟩ := M entry (c.slots.map fun | .num n => .ofNat 64 n | .table o => τ + .ofNat 64 (8 * o) | .digits => δ | .unused => 0)
    (fun _ => 0) (fun _ => 0x100000001) (fun _ => 3) (by simpa using n) (by simp [fx])
  have nw := E.nowrap.2.2
  simp only [List.forall_mem_cons, Apart] at ap
  have slots : List.Forall₂ (fun (a : W) => fun | Slot.num n => a = .ofNat 64 n | .table o => a = τ + .ofNat 64 (8 * o) | .digits => a = δ | .unused => True)
      (c.slots.map fun | .num n => .ofNat 64 n | .table o => τ + .ofNat 64 (8 * o) | .digits => δ | .unused => 0) c.slots :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun x _ => by cases x <;> trivial)
  obtain ⟨m, s', ran, back, -, d, -⟩ := h k off count nums c w τ δ _ s (fun _ _ => 0) e slots E (by omega) (by omega) al (by
    simp only [List.forall_mem_cons, Apart]
    refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩, nofun⟩ <;> have := near i hi <;> rw [toNat_plus (by omega)] <;> omega)
  have tab : (List.range k).map (word s.mem τ) = .replicate k 0x100000001 := List.ext_getElem (by simp) fun i a b => by simp at b; simp [tb i (by omega)]
  have dig (j) (hj : j < count) : digitAt s.mem δ j = 3 := dg j (by omega)
  refine ⟨A, env, entry, w, τ, δ, _, s, s', m, _, c, hl, lab, e, ne, slots, E, tab, dig, ran, back, fun x hx => ⟨_, (each x hx).1.2, (each x hx).2, ?_⟩⟩
  have := d x hx
  rw [dig _ (each x hx).1.1, tab] at this
  simpa using this two _ (each x hx).2

/-- STATUS: each table scan runs from a state that meets all premises of its theorem. -/
theorem scans_run : (Scanned ifma "Lgo_scan384" (planes false) params384.p 128 0 2 [8, 20] ∧ Scanned ifma "Lgo_scan521" (planes true) params521.p 176 0 2 [8, 20]) ∧
    (Scanned avx2 "Lgo_scanpairs384" (pairs false) params384.p 512 256 8 [8, 4, 1] ∧ Scanned avx2 "Lgo_scanpairs521" (pairs true) params521.p 640 320 8 [8, 4, 1]) ∧
    Scanned neon "Lgo_scan384" trios384 params384.p 64 32 4 [8, 1] ∧ Scanned neon "Lgo_scan521" trios521 params521.p 72 36 4 [8, 1] :=
  ⟨⟨.of (by simp) (fun _ => scan384_ok) (by decide +kernel), .of (by simp) (fun _ => scan521_ok) (by decide +kernel)⟩,
    ⟨.of (by simp) (fun _ => scanPairs384_ok) (by decide +kernel), .of (by simp) (fun _ => scanPairs521_ok) (by decide +kernel)⟩,
    .of (by simp) (fun _ h => .full h Arm.scan384_ok) (by decide +kernel), .of (by simp) (fun _ h => .full h Arm.scan521_ok) (by decide +kernel)⟩
end NistP.GoSmall.Asm.Jointly
