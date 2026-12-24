import Small.Bridge.Forms
import Small.Bridge.X64
import Small.Bridge.A64
/-! A step of the small machine is a step of the model. -/
namespace Small.Bridge
open Isa Isa.Core

theorem Holds.spell {m μ} (h : Holds m μ) (n : Nat) : ∀ p : Nat, p + n ≤ m.size → spell (Small.load m p n) n = μ.bytes (.ofNat 64 p) n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro p k
    have e := h p (by omega)
    have l := (μ (.ofNat 64 p)).isLt
    rw [Small.Bridge.spell, Small.load, e, show ((μ (.ofNat 64 p)).toNat + 256 * Small.load m (p + 1) n) / 256 = Small.load m (p + 1) n by omega,
      ih _ (by omega), Mem.bytes, Mem.bytes, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.add_zero]; omega
    · exact List.map_congr_left fun j _ => by
        simp only [Function.comp, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (.ofNat 64 j)]
theorem word4 (μ : Mem) (a : W) : BitVec.ofNat 32 (μ.readNat a 4) = μ (a + 3) ++ μ (a + 2) ++ μ (a + 1) ++ μ a := by
  apply BitVec.eq_of_toNat_eq
  have j (x : Nat) (y : BitVec 8) : x <<< 8 ||| y.toNat = x * 256 + y.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have := (μ a).isLt; have := (μ (a + 1)).isLt; have := (μ (a + 2)).isLt; have := (μ (a + 3)).isLt
  simp only [Mem.readNat, BitVec.add_assoc, BitVec.reduceAdd, BitVec.toNat_append, BitVec.toNat_ofNat, j, BitVec.ofNat_eq_ofNat] at *
  omega
/-- From the instruction that the model fetches. -/
theorem fetched {V : View} {R code s σ m n t l i} (hT : ∀ ρ, V.reg ρ V.sp = (ρ V.T.sp).toNat) (hs : V.sp < 64)
    (hf : (V.T.fetch σ.mem).sym = fun _ => 0) (f : (V.T.fetch σ.mem).code σ.rip = some (i, σ.rip + .ofNat 64 n)) (d : Does V i m)
    (li : Machine.listed i = true ∧ Machine.plain i (Machine.load σ.mem σ.rip.toNat 4) = true)
    (hp : Machine.parity ∉ V.marks ∧ ∀ (ρ : Loc → W) x, ∀ r < 64, V.reg (fun l => if l = Machine.parity then x else ρ l) r = V.reg ρ r)
    (r : Rel V s σ) (ip : s.ip = σ.rip.toNat) (w : Within R s.mem.size) (c : code.1 + code.2 ≤ s.mem.size) (k : inside [code] s.ip n = true)
    (e : m.run R { s with ip := s.ip + n } s.flag = some (t, l)) (g : Moves R m (s.reg V.sp) (t.reg V.sp)) (u : Loc → W) :
    ∃ τ, V.T.step R code u σ = some (m.shows s.ip l, τ) ∧ Rel V t τ ∧ t.ip = τ.rip.toNat ∧
      ∃ ev, Machine.words ev = m.shows σ.rip.toNat l ∧ τ.reg Machine.parity = Machine.shadow i ev u σ := by
  have k' := inside_one.1 k
  have z := r.size.2
  have nx : (σ.rip + .ofNat 64 n).toNat = s.ip + n := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨μ, τ, ev, a1, a2, a3, a4, a5, a6, a7⟩ :=
    d R { s with ip := s.ip + n } σ _ t l u ⟨r.1, r.2, r.3, r.4, r.5⟩ w nx.symm e g
  refine ⟨{ τ with reg := fun l => if l = Machine.parity then Machine.shadow i ev u σ else τ.reg l }, ?_,
    ⟨a3.size, fun q h => (a3.reg q h).trans (hp.2 _ _ q h).symm, a3.mem, fun a b z => ⟨(a3.flag a b z).1, (a3.flag a b z).2.1, fun l h =>
      (if_neg fun (c : l = Machine.parity) => hp.1 (c ▸ h)).trans ((a3.flag a b z).2.2 l h)⟩, a3.align⟩, a4, ev, a5, by dsimp only; rw [if_pos rfl]⟩
  have st : stepM V.T.fetch Machine.observer u σ = some (τ, ev) := by
    simp only [stepM, step, Env.seenBy, f, Option.map_some, a1, hf, a2]
  have len : (σ.rip + .ofNat 64 n - σ.rip).toNat = n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have b1 : Machine.val σ V.T.sp = s.reg V.sp := ((r.reg _ hs).trans (hT _)).symm
  have b2 : Machine.val τ V.T.sp = t.reg V.sp := ((a3.reg _ hs).trans (hT _)).symm
  simp only [Machine.Target.step, f, st, Option.bind_eq_bind, Option.bind_some, len, b1, b2, li.1, ip.symm ▸ li.2, ← ip, k, a7, a5]
  rw [show R.allow (s.reg V.sp) (t.reg V.sp) ev = true from a6]
  rfl

theorem unseenX (ρ : Loc → W) (x) : ∀ r < 64, X64.view.reg (fun l => if l = Machine.parity then x else ρ l) r = X64.view.reg ρ r :=
  fun r h => (show ∀ r ∈ List.range 64, X64.view.reg (fun l => if l = Machine.parity then x else ρ l) r = X64.view.reg ρ r by
    simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun) r (List.mem_range.2 h)
theorem unseenA (ρ : Loc → W) (x) : ∀ r < 64, A64.view.reg (fun l => if l = Machine.parity then x else ρ l) r = A64.view.reg ρ r :=
  fun r h => (show ∀ r ∈ List.range 64, A64.view.reg (fun l => if l = Machine.parity then x else ρ l) r = A64.view.reg ρ r by
    simp only [List.range, List.range.loop, List.forall_mem_cons]; and_intros <;> first | rfl | nofun) r (List.mem_range.2 h)
def Pair (T : Target) (V : View) : Prop := T = X64.target ∧ V = X64.full ∨ T = A64.target ∧ V = A64.view
theorem bridge {T V R code s σ m n t l} (h : Pair T V) (r : Rel V s σ) (ip : s.ip = σ.rip.toNat) (w : Within R s.mem.size)
    (c : code.1 + code.2 ≤ s.mem.size) (d : T.decode (load s.mem s.ip T.span) = some (m, n)) (i : inside [code] s.ip T.span = true)
    (a : T.pushes = true ∨ s.ip % 4 = 0) (e : m.run R { s with ip := s.ip + n } s.flag = some (t, l))
    (g : Moves R m (s.reg T.sp) (t.reg T.sp)) (u : Loc → W) :
    ∃ τ, V.T.step R code u σ = some (m.shows s.ip l, τ) ∧ Rel V t τ ∧ t.ip = τ.rip.toNat := by
  have i' := inside_one.1 i
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show X64.target.decode = X64.decode from rfl, show X64.target.span = 15 from rfl, X64.decode] at d
    obtain ⟨⟨j, k⟩, d1, d2⟩ := Option.bind_eq_some_iff.1 d
    obtain ⟨hk, d2⟩ := Option.ite_none_right_eq_some.1 d2
    obtain ⟨_, d4, d3⟩ := Option.map_eq_some_iff.1 d2
    cases d3
    rw [show X64.target.span = 15 from rfl] at i'
    rw [r.holds.spell 15 _ (by omega), ip, ofNat_self] at d1
    have pl : Machine.plain j (Machine.load σ.mem σ.rip.toNat 4) = true := by
      unfold X64.of at d4; unfold Machine.plain; split at d4 <;> simp_all
    obtain ⟨τ, a1, a2, a3, ev, a4, a5⟩ := fetched (V := X64.view) (fun _ => rfl) (by decide) rfl (by show Option.map _ (X86.decode _) = _; rw [d1]; rfl)
      (X64.does d4) ⟨X64.of_listed d4, pl⟩ ⟨by decide, unseenX⟩
      ⟨r.1, r.2, r.3, fun a b z => ⟨(r.flag a b z).1, (r.flag a b z).2.1, fun l h => (r.flag a b z).2.2 l (List.mem_cons_of_mem _ h)⟩, r.5⟩ ip w c
      (inside_one.2 ⟨i'.1, by dsimp only at hk; omega⟩) e g u
    refine ⟨τ, a1, ⟨a2.1, a2.2, a2.3, fun a b z => ⟨(a2.flag a b z).1, (a2.flag a b z).2.1, fun l h => ?_⟩, a2.5⟩, a3⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact a5.trans (shadow_rel (s := { s with ip := s.ip + k }) d4 ⟨r.1, r.2, r.3, r.4, r.5⟩ w e a4 z)
    · exact (a2.flag a b z).2.2 l h
  · rw [show A64.target.decode = fun w => (A64.operation w).map (·, 4) from rfl, show A64.target.span = 4 from rfl] at d
    obtain ⟨_, d1, d3⟩ := Option.map_eq_some_iff.1 d
    cases d3
    unfold A64.operation at d1
    obtain ⟨j, d1, d2⟩ := Option.bind_eq_some_iff.1 d1
    rw [show A64.target.span = 4 from rfl] at i'
    obtain ⟨pl, d2⟩ := Option.ite_none_right_eq_some.1 d2
    rw [r.holds.load 4 _ (by omega), ip] at pl
    rw [r.holds.load 4 _ (by omega), ip, ofNat_self, word4] at d1
    obtain ⟨τ, a1, a2, a3, -⟩ := fetched (fun _ => rfl) (by decide) rfl
      ((if_pos (ip ▸ a.resolve_left nofun)).trans (by rw [d1]; rfl)) (A64.does d2) ⟨A64.of_listed d2, pl⟩
      ⟨by decide, unseenA⟩ r ip w c i e g u
    exact ⟨τ, a1, a2, a3⟩

end Small.Bridge
