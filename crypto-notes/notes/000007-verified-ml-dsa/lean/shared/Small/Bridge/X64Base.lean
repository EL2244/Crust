import Small.Bridge.KitRel
import Small.Bridge.KitMem
import Small.X64
/-! Operands, and instructions that read at most. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86

section
variable (acc : Option Access) (nx : W) (σ : Core.State)
def at_ : W := acc.elim 0 fun x => x.addr.eval (fun _ => 0) nx σ.reg fun _ => 0
def size : Nat := acc.elim 0 (·.size)
def ev : E → W := E.eval (fun _ => 0) nx σ.reg (acc.elim (fun _ => 0) fun x => if x.load then σ.mem.word (at_ acc nx σ) x.size else fun _ => 0)
def goes : Next → W
  | .fall => nx
  | .jump t => ev acc nx σ t
  | .branch c t => if ev acc nx σ c = 0 then nx else ev acc nx σ t
end
theorem step_read {acc : Option Access} (h : ∀ x ∈ acc, x.store = [] ∧ x.align = 1) (sets undef leaks req next nx u σ)
    (q : ∀ e ∈ req, ev acc nx σ e ≠ 0) :
    Micro.step ⟨acc, sets, undef, leaks, req, next⟩ (fun _ => 0) nx u σ =
      some (⟨setAll σ.reg (sets.map (fun p => (p.1, ev acc nx σ p.2)) ++ undef.map fun l => (l, u l)), σ.mem, goes acc nx σ next⟩,
        ⟨σ.rip, at_ acc nx σ, size acc, false, leaks.map (ev acc nx σ)⟩) := by
  have q' : (req.map (ev acc nx σ)).all (· != 0) = true := by simpa using q
  cases acc with
  | none => exact (if_pos (by rw [Bool.true_and]; exact q')).trans (by cases next <;> rfl)
  | some x =>
    obtain ⟨a, n, al, ld, st⟩ := x
    obtain ⟨rfl, rfl⟩ : st = [] ∧ al = 1 := h _ rfl
    exact (if_pos (by rw [Bool.and_eq_true]; exact ⟨by simp [Nat.mod_one], q'⟩)).trans (by cases next <;> rfl)

variable {R : Rights} {s t : State} {σ : Core.State} {nx : W} (h : Rel view s σ)
include h
theorem adr_at {m : MemOp} {a : Adr} (e : adr m = some a) (y ld) : (m.addr.eval y nx σ.reg ld).toNat = a.at s := by
  obtain ⟨b, x, sy, d, n, bc, rel⟩ := m
  unfold adr at e
  split at e <;> try cases e
  · next b' h1 h2 h3 h4 h5 =>
    dsimp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
    split at e <;> cases e
    next k => simp [MemOp.addr, E.add, E.op2, E.eval, E.reg, E.c, Core.Src.eval, Op.eval, Adr.at, h.low k, BitVec.toNat_add]
  · next b' x' k' h1 h2 h3 h4 h5 =>
    dsimp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
    split at e <;> cases e
    next k =>
      obtain ⟨k1, k2, rfl | rfl | rfl | rfl⟩ := k <;>
        simp [MemOp.addr, E.add, E.op2, E.eval, E.reg, E.c, E.nat, Core.Src.eval, Op.eval, Adr.at, h.low k1, h.low k2, BitVec.toNat_add,
          BitVec.toNat_mul, Nat.shiftLeft_eq, show Nat.log2 1 = 0 by decide, show Nat.log2 2 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 8 = 3 by decide] <;> omega
/-- The access acc reads what the operand b of n bytes names; l is what the small machine shows of it. -/
structure Reads (R : Rights) (acc : Option Access) (nx : W) (σ : Core.State) (n : Nat) (b : Src) (l : List Nat) : Prop where
  only : ∀ x ∈ acc, x.store = [] ∧ x.align = 1
  shows : ∀ l', b.shows n (l ++ l') = ([(at_ acc nx σ).toNat, size acc, 0], l')
  may : size acc = 0 ∨ inside (R.read ++ R.write) (at_ acc nx σ).toNat (size acc) = true
omit h in
theorem reads_none {n b} (k : ∀ a, b ≠ .mem a) : Reads R none nx σ n b [] :=
  ⟨nofun, fun _ => by cases b <;> first | rfl | exact absurd rfl (k _), .inl rfl⟩
theorem reads_mem (w : Within R s.mem.size) {m : MemOp} {a} (e : adr m = some a) {n y l} (v : (Src.mem a).val R s n = some (y, l)) (hn : n ≤ 8) :
    let acc := some { addr := m.addr, size := n, load := true }
    Reads R acc nx σ n (.mem a) l ∧ (ev acc nx σ (.m 0)).toNat = y := by
  intro acc
  have p : (at_ acc nx σ).toNat = a.at s := adr_at h e _ _
  simp only [Src.val] at v
  split at v <;> cases v
  next i =>
  refine ⟨⟨fun x k => by obtain rfl := Option.some.inj k; exact ⟨rfl, rfl⟩, fun _ => by rw [p]; rfl, .inr (by rw [p]; exact i)⟩, ?_⟩
  rw [← p] at i ⊢
  exact h.holds.word hn (w.read i)
theorem reads (w : Within R s.mem.size) {k sx o b} (hk : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64) (e : src k sx o = some b) {y l}
    (v : b.val R s (k / 8) = some (y, l)) :
    ∃ x, o.read k = some x ∧ Reads R (loadOf [o]) nx σ (k / 8) b l ∧ (ev (loadOf [o]) nx σ x).toNat = y ∧ y < 2 ^ k := by
  have k8 : 8 * (k / 8) = k := by omega
  have k64 : k ≤ 64 := by omega
  cases o with
  | r n c =>
    simp only [src] at e
    split at e <;> cases e
    next a =>
    obtain ⟨rfl, a⟩ := a
    cases v
    refine ⟨(E.reg n).trunc c, by simp [Operand.read, a], reads_none nofun, ?_, by rw [k8]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    rw [ev, eval_trunc, lo_toNat k64, k8, h.low a]; rfl
  | mem m =>
    simp only [src] at e
    split at e
    · next a =>
      obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have s8 : m.size = k / 8 := by omega
      have := reads_mem (nx := nx) h w e' v (by omega)
      refine ⟨.m 0, by simp [Operand.read, a], ?_, ?_, ?_⟩
      · rw [loadOf, s8]; exact this.1
      · rw [loadOf, s8]; exact this.2
      · simp only [Src.val] at v
        split at v <;> cases v
        have := load_lt s.mem (k / 8) (z.at s)
        rwa [k8] at this
    · cases e
  | imm c =>
    cases e; cases v
    refine ⟨.c (W.ext c 0 k), rfl, reads_none nofun, ?_, by rw [k8]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    show (W.ext c 0 k).toNat = _
    rw [ext_toNat, k8, Nat.shiftRight_zero]
    split
    · next a =>
      rw [a.1]
      have := congrArg BitVec.toNat (show ((c.setWidth 32).signExtend 64).setWidth 32 = c.setWidth 32 by ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega)
      simpa using this.symm
    · rfl
  | _ => cases e

/-- What has to be shown of an instruction with the effect μ. -/
def Goal (R : Rights) (μ : Micro) (nx : W) (u : Loc → W) (s t : State) (σ : Core.State) (w : List Nat) : Prop :=
  ∃ τ e, μ.step (fun _ => 0) nx u σ = some (τ, e) ∧ Rel view t τ ∧ t.ip = τ.rip.toNat ∧
    Machine.words e = w ∧ R.allow (s.reg 4) (t.reg 4) e = true ∧ view.T.keeps σ τ = true
omit h in
theorem Reads.allow {acc n b l} (r : Reads R acc nx σ n b l) {a c ip k} (up : Up R a c) :
    R.allow a c ⟨ip, at_ acc nx σ, size acc, false, k⟩ = true := by
  rcases r.may with z | z
  · rw [z]; exact allow_none up
  · exact allow_load up z
/-- General registers in D are written and flags change; memory is read at most. -/
theorem goal {acc n b l sets undef leaks req next u l'} (r : Reads R acc nx σ n b l) (D : List Nat) (hD : ∀ d ∈ D, d < 16)
    (hs : ∀ x ∈ sets.map (·.1) ++ undef, x ∈ D ++ Machine.flags) (q : ∀ e ∈ req, ev acc nx σ e ≠ 0)
    (size : t.r.size = 64) (mem : t.mem = s.mem) (ip : t.ip = (goes acc nx σ next).toNat) (up : Up R (s.reg 4) (t.reg 4))
    (lk : leaks.map (fun e => (ev acc nx σ e).toNat) = l')
    (rest : ∀ ρ, ρ = setAll σ.reg (sets.map (fun p : Loc × E => (p.1, ev acc nx σ p.2)) ++ undef.map fun l => (l, u l)) →
      (∀ r < 64, t.reg r = if r ∈ D then (ρ r).toNat else s.reg r) ∧
      ∀ a b, t.flag = some (a, b) → a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ ∀ l ∈ Machine.flags, ρ l = compared true a b l) :
    Goal R ⟨acc, sets, undef, leaks, req, next⟩ nx u s t σ (σ.rip.toNat :: (at_ acc nx σ).toNat :: X64.size acc :: 0 :: l') := by
  have c := (setAll_changes (sets.map (fun p : Loc × E => (p.1, ev acc nx σ p.2)) ++ undef.map fun l => (l, u l)) σ.reg).mono
    (S' := D ++ Machine.flags) (by simpa [Function.comp_def] using hs)
  obtain ⟨a, f⟩ := rest _ rfl
  have z := regs_low (τ := ⟨_, σ.mem, goes acc nx σ next⟩) h D hD c a
  refine ⟨_, _, step_read r.only _ _ _ _ _ _ _ _ q, ⟨⟨size, mem ▸ h.size.2⟩, z.1, mem ▸ h.mem, f, Nat.mod_one _⟩, ip, ?_, r.allow up, z.2⟩
  simp [Machine.words, ← lk, Function.comp_def]
/-- The register d is written, and flags change. -/
theorem goal_set {acc n b l fl undef leaks u l' d v y} (r : Reads R acc nx σ n b l) (hd : d < 16) (ip : s.ip = nx.toNat)
    (hs : ∀ x ∈ fl.map (·.1) ++ undef, x ∈ Machine.flags) (hv : (ev acc nx σ v).toNat = y)
    (up : Up R (s.reg 4) ((s.set d y).reg 4)) (lk : leaks.map (fun e => (ev acc nx σ e).toNat) = l') :
    Goal R ⟨acc, (d, v) :: fl, undef, leaks, [], .fall⟩ nx u s { s.set d y with flag := none } σ
      (σ.rip.toNat :: (at_ acc nx σ).toNat :: X64.size acc :: 0 :: l') := by
  refine goal h r [d] (by simpa) ?_ nofun ((size_set ..).trans h.size.1) rfl ip up lk fun ρ e => ⟨fun x _ => ?_, nofun⟩
  · intro x m
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs x m)
  · rw [e, List.map_cons, List.cons_append]
    refine (reg_set h.size.1 (by omega) y x).trans ?_
    simp only [List.mem_singleton]
    split
    · next k =>
      rw [k, setAll_head, hv]
      intro m
      have := flag_iff.1 (hs d (by simpa [Function.comp_def] using m))
      omega
    · rfl
/-- The register d is written, and the flags stand. -/
theorem goal_move {acc n b l leaks u l' d v y} (r : Reads R acc nx σ n b l) (hd : d < 16) (ip : s.ip = nx.toNat)
    (hv : (ev acc nx σ v).toNat = y) (up : Up R (s.reg 4) ((s.set d y).reg 4)) (lk : leaks.map (fun e => (ev acc nx σ e).toNat) = l') :
    Goal R ⟨acc, [(d, v)], [], leaks, [], .fall⟩ nx u s (s.set d y) σ (σ.rip.toNat :: (at_ acc nx σ).toNat :: X64.size acc :: 0 :: l') := by
  refine goal h r [d] (by simpa) (by simp) nofun ((size_set ..).trans h.size.1) rfl ip up lk fun ρ e => ⟨fun x _ => ?_, ?_⟩
  · refine (reg_set h.size.1 (by omega) y x).trans ?_
    simp only [List.mem_singleton]
    split
    · next k => rw [e, k, ← hv]; exact congrArg _ (setAll_head (r := []) nofun _).symm
    · rfl
  · exact flag_kept (s := s) (τ := ⟨ρ, σ.mem, 0⟩) (S := [d]) h (e ▸ setAll_changes [(d, ev acc nx σ v)] σ.reg) (by simp [hd])

end Small.X64
