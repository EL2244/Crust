import Transfer.Arm.Ends
import Transfer.Signs
/-! # Calls with signed return addresses -/
noncomputable section
namespace SailArm.Code
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.Link Compose Compose.Arm

/-! ## Statements (trusted) -/

/-- The core leaves the address r as it is, or signs it at sp as w. -/
def Gives (T : Setup) (σ : St) (r sp w : W) : Prop := Need.noPac.holds T σ ∧ w = r ∨ Signs T σ r sp w
/-- The first instruction accepts a call by bl, blr or br x16/x17. -/
def Accepts (σ : St) : Prop := ∃ σ₁, sailStep σ = .ok () σ₁ ∧ get σ₁ BTypeCompatible = true
/-- As On, for a call (BTYPE is not 11) with the return address r on a core that signs or not.  x30 of s is what the core makes of r, ws what it makes of the addresses to which the routines return,
and Q speaks of these words.  Sail ends at r, with r in x30. -/
def Signed (Z : Plan) (p : Program) (I : Isa.Image) (base : W) (ws : Nat → W) (fs : List Need) : Cpu := fun s may Q => Out p (Z.placed (places I base) ws) (s.reg (xLoc 30)) →
  ∀ T σ r, Away I base r → Rel₀ T { s with reg := put s.reg (xLoc 30) r } σ → (get σ PSTATE).BTYPE ≠ 3#2 → Ready T I base fs s.mem may σ →
    Gives T σ r (s.reg spLoc) (s.reg (xLoc 30)) → (∀ z ∈ Z.sites, Gives T σ (places I base (.code z.back)) (s.reg spLoc - .ofNat 64 Z.depth) (ws z.back)) →
    Accepts σ ∧ ∃ τ t, Walk T I base may σ τ ∧ Rel T ⟨put t.reg (xLoc 30) r, t.mem, r⟩ τ ∧ Q t
/-- As On, for a call on a core that does not sign -/
def Unsigned (I : Isa.Image) (base : W) (fs : List Need) : Cpu := fun s may Q => (∀ t, Q t → Away I base t.rip) →
  ∀ T σ, Rel₀ T s σ → (get σ PSTATE).BTYPE ≠ 3#2 → Ready T I base (.noPac :: fs) s.mem may σ → Accepts σ ∧ ∃ τ t, Walk T I base may σ τ ∧ Rel T t τ ∧ Q t

/-! ## Proofs -/
variable {p : Program} {O : Object} {m n : Nat} {c : Choice} {base : W} {T : Setup} {Z : Plan} {al : Instr → List Need}

def bti : BitVec 32 := 0xd503245f#32
def pac : BitVec 32 := 0xd503233f#32
def aut : BitVec 32 := 0xd50323bf#32
def fixed (Z : Plan) : List (Nat × BitVec 32) := Z.entries.map (·, bti) ++ (Z.enter :: Z.sites.map (·.pac)).map (·, pac) ++ (Z.leave :: Z.sites.map (·.aut)).map (·, aut)
/-- The places of the plan have their words; any other word needs only what al allows its instruction. -/
def planned (Z : Plan) (al : Instr → List Need) : Test := fun i x w k => match (fixed Z).lookup i with
  | some v => w == v && k == 4 && x == { mn := .a .nop }
  | none => (needs w).all (al x).contains
def apart (Z : Plan) (p : Program) : Bool := (fixed Z).all fun e => (fixed Z).lookup e.1 == some e.2 && e.1 + 1 < p.code.length && (p.code[e.1]?.map (·.mn) == some (.a .nop))
theorem ordinary (g : Z.special i = false) (a : ∀ x, p.code[i]? = some x → ∀ f ∈ al x, f ∈ fs) : Within p (planned Z al) fs i := fun x w k hx q f hf => by
  have : (fixed Z).lookup i = none := List.lookup_eq_none_iff.2 fun e he => by
    simp only [Plan.special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true, beq_iff_eq, not_or] at g
    simp only [fixed, List.mem_append, List.mem_map, List.mem_cons] at he
    rcases he with (⟨_, m, rfl⟩ | ⟨_, rfl | ⟨z, m, rfl⟩, rfl⟩) | ⟨_, rfl | ⟨z, m, rfl⟩, rfl⟩ <;> simp only [bne_iff_ne] <;> rintro rfl
    exacts [g.1.2 m, g.1.1.2 rfl, (g.2 z m).1 rfl, g.1.1.1 rfl, (g.2 z m).2 rfl]
  simp only [planned, this] at q
  exact a x hx f (by simpa using List.all_eq_true.1 q f hf)
/-- Without signing, the places of the plan need only that. -/
theorem unsigned_within (a : ∀ x, p.code[i]? = some x → ∀ f ∈ al x, f ∈ fs) : Within p (planned Z al) (.noPac :: fs) i := fun x w k hx q f hf => by
  unfold planned at q
  split at q
  · rename_i v e
    simp only [Bool.and_eq_true, beq_iff_eq] at q
    obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 e
    have : (i, v) ∈ fixed Z := by simp [e]
    simp only [fixed, List.mem_append, List.mem_map, Prod.mk.injEq] at this
    rw [q.1.1] at hf
    rcases this with (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩
    · cases (show needs bti = [] by decide) ▸ hf
    · cases List.mem_singleton.1 ((show needs pac = [Need.noPac] by decide) ▸ hf); exact .head _
    · cases List.mem_singleton.1 ((show needs aut = [Need.noPac] by decide) ▸ hf); exact .head _
  · exact .tail _ (a x hx f (by simpa using List.all_eq_true.1 q f hf))

section
variable (h : Checked p O (planned Z al) m n) (r : Placed p (O.link c) base) (a : apart Z p = true)
include h r a
theorem fixed_at {μ : Mem} (e : (i, v) ∈ fixed Z) (hm : (O.link c).In base μ) (M : MemRel T μ σ) (H : Hosts (O.link c) base T) : p.code[i]? = some { mn := .a .nop } ∧ i + 1 < p.code.length ∧
    CodeAt T (places (O.link c) base (.code i)) v σ ∧ places (O.link c) base (.code i) + 4 = places (O.link c) base (.code (i + 1)) ∧ (places (O.link c) base (.code i) - base).toNat < (O.link c).bytes.length := by
  have := List.all_eq_true.1 a _ e
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.map_eq_some_iff] at this
  obtain ⟨⟨l, hi⟩, x, hx, mn⟩ := this
  have q := h.at r hx
  simp only [paired, mn, planned, l, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨rfl, k⟩, rfl⟩ := q
  have lt := ((h.linked r).mono (Nat.lt_succ_self i) (by omega)).1
  have rm := (h.room r hi).1
  obtain ⟨jn, j1, j2⟩ := h.piece hx
  obtain ⟨_, pc⟩ := Option.isSome_iff_exists.1 (h.passes c _ jn)
  obtain ⟨l', -, rw'⟩ := part_row (((h.passes c).part _ jn).trans pc) (k := i) (by omega) (by omega) hx
  have a4 := (Option.ite_none_right_eq_some.1 rw').1
  simp only [show (O.link c).a64 = true from h.a64, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at a4
  replace a4 : O.labels.getD i 0 % 4 = 0 := a4.1.2
  replace lt : O.labels.getD i 0 < O.labels.getD (i + 1) 0 := lt
  unfold size at k
  have := H.1; have := r.1; have : (O.link c).labels.getD i 0 = O.labels.getD i 0 := rfl
  refine ⟨hx, hi, code_at hm M H (by omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega), ?_, runs_near H (by omega)⟩
  show base + BitVec.ofNat 64 (O.labels.getD i 0) + 4 = base + BitVec.ofNat 64 (O.labels.getD (i + 1) 0)
  rw [show O.labels.getD (i + 1) 0 = O.labels.getD i 0 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
theorem enters {s : State} (e : i ∈ Z.entries) (en : s.rip = places (O.link c) base (.code i)) (R : Rel₀ T s σ) (b : (get σ PSTATE).BTYPE ≠ 3#2) (Y : Ready T (O.link c) base fs s.mem may σ) :
    Accepts σ ∧ ∃ τ, Along T (O.link c) base may σ { s with rip := places (O.link c) base (.code (i + 1)) } τ := by
  obtain ⟨-, -, c0, nx, ins⟩ := fixed_at h r a (v := bti) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem e))) Y.code R.mem Y.hosts
  obtain ⟨τ, a1, R1, F1, S1, K1, bc⟩ := step_bti R b (en ▸ c0)
  exact ⟨⟨τ, a1, bc⟩, τ, by rwa [en, nx] at R1, Y.code, .one R.ok (by rw [R.pc, en]; exact ins) a1 R1.ok F1 S1 K1⟩
theorem turns {s : State} (Y : Ready T (O.link c) base fs μ may σ₀) (e : (i, w) ∈ fixed Z) (nd : needs w = [.noPac]) (A : Along T (O.link c) base may σ₀ s σ) (en : s.rip = places (O.link c) base (.code i))
    (g : Need.noPac.holds T σ₀ ∧ v = s.reg (xLoc 30) ∨ (CodeAt T s.rip w σ → ∃ τ, sailStep σ = .ok () τ ∧ Rel T { s with reg := upd s.reg (xLoc 30) v, rip := s.rip + 4 } τ ∧
      Frame T ⟨s.rip, 0, 0, false, []⟩ σ τ ∧ Same T σ τ ∧ Touched T ⟨s.rip, 0, 0, false, []⟩ σ τ)) :
    ∃ τ, Along T (O.link c) base may σ₀ ⟨put s.reg (xLoc 30) v, s.mem, places (O.link c) base (.code (i + 1))⟩ τ := by
  obtain ⟨hx, hi, c0, nx, ins⟩ := fixed_at h r a e A.2.1 A.1.mem Y.hosts
  rcases g with ⟨no, rfl⟩ | g
  · obtain ⟨u, H⟩ := h.step r (fs := [.noPac]) ⟨Y.code, Y.hosts, List.forall_mem_singleton.2 no, Y.pages⟩ A
    rw [show put s.reg (xLoc 30) (s.reg (xLoc 30)) = s.reg from funext fun l => by unfold put; split <;> simp_all]
    refine H i (_, _) ⟨_, {}, hx, en, rfl, rfl⟩ (fun x w' k _ q f hf => ?_) (List.forall_mem_singleton.2 nofun) (h.low r hi)
    have l := List.all_eq_true.1 a _ e
    simp only [Bool.and_eq_true, beq_iff_eq] at l
    simp only [planned, l.1.1, Bool.and_eq_true, beq_iff_eq] at q
    rwa [q.1.1, nd] at hf
  · obtain ⟨τ, a1, R1, F1, S1, K1⟩ := g (en ▸ c0)
    exact ⟨τ, by rwa [en, nx] at R1, A.2.1, A.2.2.trans (.one A.1.ok (by rw [A.1.pc, en]; exact ins) a1 R1.ok F1 S1 K1)⟩
theorem signed {G : Nat → Prop} (g : ∀ i, G i → Within p (planned Z al) fs i) (S : Signing Z p (places (O.link c) base) ws G s may Q) : Signed Z p (O.link c) base ws fs s may Q := by
  intro o T σ ρ aw R b Y g1 g2
  obtain ⟨e, he, en, S⟩ := S o
  obtain ⟨ac, τ, A⟩ := enters h r a (s := { s with reg := put s.reg (xLoc 30) ρ }) he en R b Y
  obtain ⟨t, υ, q, A⟩ := S St (Along T (O.link c) base may σ) (Gives T σ) (·.toNat < 2 ^ 55) ρ τ
    ⟨fun A => let ⟨u, H⟩ := h.step r Y A; ⟨u, fun i x D k ke lo => H i x D (g i k) ke (lo.elim id fun ⟨_, hj, z⟩ => z ▸ h.low r hj)⟩,
      fun A m en G => turns h r a Y (w := pac) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))) (by decide) A en (G.imp id fun G c => step_pac A.1 c (G.same A.2.2.same)),
      fun A m en G => turns h r a Y (w := aut) (List.mem_append_right _ (List.mem_map_of_mem m)) (by decide) A en (G.imp (fun G => ⟨G.1, G.2.symm⟩) fun G c => step_aut A.1 c (G.same A.2.2.same))⟩ aw.1 g1 g2 A
  exact ⟨ac, υ, t, A.2.2, A.1, q⟩
theorem unsigned (e : i ∈ Z.entries) : Takes p (places (O.link c) base) (Within p (planned Z al) (.noPac :: fs)) fun s may Q => s.rip = places (O.link c) base (.code i) → Unsigned (O.link c) base fs s may Q := by
  intro s may Q G en B T σ R b Y
  obtain ⟨ac, τ, A⟩ := enters h r a e en R b Y
  obtain ⟨u, H⟩ := h.walk r Y A
  obtain ⟨hx, hi, -, -, ins⟩ := fixed_at h r a (v := bti) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem e))) Y.code R.mem Y.hosts
  obtain ⟨_ | k, s', es, x, ⟨q, ke⟩, j⟩ := G fun t => u (t - 1)
  · cases x; have := (B _ q).2; rw [en] at this; omega
  obtain ⟨s1, e1, _, x1, x2, rfl⟩ := run_succ x
  have D : Compose.Does p (places (O.link c) base) i (u 0) s _ := ⟨_, {}, hx, en, rfl, rfl⟩
  cases x1.symm.trans (D.step (env := envOf p _) (envOf_loaded (inj (h.linked r))))
  obtain ⟨υ, A⟩ := H k s' _ x2 (B _ q).1 (fun e m => j e (.tail _ m)) fun e m => ke e (.tail _ m)
  exact ⟨ac, υ, s', A.2.2, A.1, q⟩
end

end SailArm.Code
