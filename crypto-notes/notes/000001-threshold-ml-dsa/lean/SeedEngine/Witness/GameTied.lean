import SeedEngine.Witness.GameSmall
import SeedEngine.Statement.Agree
/-! # The points of an output are tied to the known streams

Holder 0 is corrupt, and holders 1 and 2 are the only honest targets, so any two points lie on a line. For a drawn value on zero
known streams, agreement still asks that the point zero at holder 1 comes with the point zero at holder 2. -/
noncomputable section
namespace SeedEngine.Witness.Tied
open Common Finset Function Classical Setting Witness.Small

/-- The drawn output. -/
@[reducible] def drawn : G.Output res := ⟨wire (fun _ t => t) false 0, none, ∅⟩

/-- The program with this output and no place. -/
@[reducible] def P : G.Program := prog {0, 1, 2} Role.idle.get none fun _ => some drawn

/-- A result with the point `y`. -/
def out (g : Dg) (y : Z) : G.Result := ⟨g, 0, fun _ _ => some ⟨none, y, none⟩⟩

/-- The log with zero known streams, two starts and two results. -/
def log (x : Name) (rid g : Dg) (y₁ y₂ : Z) : G.Log := [⟨.inl (.result 2 1), some (out g y₂)⟩, ⟨.inl (.result 1 1), some (out g y₁)⟩,
  ⟨.inl (.start 2 x 0), some (rid, 1)⟩, ⟨.inl (.start 1 x 0), some (rid, 1)⟩, ⟨.inr (.fix 0), ()⟩]

theorem point (h : G.Hand) (zero : ∀ U, U ≠ G.plus → h.t U = 0) (e) {j : Fin 4} (hj : j ≠ 0) :
    P.wire drawn.wire (some j) h e = h.t G.plus * res.pts.phi (res.slot ()) {0} (res.pts.x j) := by
  simp only [Program.wire, wire, Points.at, Points.point]
  rw [sum_eq_single G.plus (fun U _ ne => by rw [zero U ne, zero_mul]) fun n => absurd (by simpa [plus_eq] using hj) n]
  simp [plus_eq]

variable {x : Name} {rid g : Dg} {y₁ y₂ : Z}

theorem started {i n x' a r} (h : (log x rid g y₁ y₂).Started i n x' a r) : (i = 1 ∨ i = 2) ∧ n = 1 ∧ x' = x ∧ a = 0 ∧ r = rid := by
  simp only [Log.Started, log, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> cases h <;> simp

theorem result {i n o} (h : ⟨.inl (.result i n), some o⟩ ∈ log x rid g 0 0) : (i = 1 ∨ i = 2) ∧ n = 1 ∧ o = out g 0 := by
  simp only [log, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> cases h <;> simp

theorem named {r y} (h : (log x rid g y₁ y₂).Names (profile fun _ => P) r y) : r = rid ∧ y = ⟨P, x.salt, fun _ _ => x.source⟩ := by
  obtain ⟨i, n, x', a, h₁, h₂⟩ := h
  obtain ⟨-, -, rfl, -, rfl⟩ := started h₁
  exact ⟨rfl, (Option.some.inj h₂).symm⟩

/-- The log with both points zero agrees. -/
theorem zero_agrees : (log x rid g 0 0).Agrees (profile fun _ => P) fun _ _ => [0] := by
  have s₁ : (log x rid g 0 0).Started 1 1 x 0 rid := by simp [Log.Started, log]
  have s₂ : (log x rid g 0 0).Started 2 1 x 0 rid := by simp [Log.Started, log]
  have names : (log x rid g 0 0).Names (profile fun _ => P) rid ⟨P, x.salt, fun _ _ => x.source⟩ := ⟨1, 1, x, 0, s₁, rfl⟩
  have ps {r i o} (h : (log x rid g 0 0).Passed r i o) : r = rid ∧ o = out g 0 :=
    let ⟨_, _, _, h₁, h₂⟩ := h
    ⟨(started h₁).2.2.2.2, (result h₂).2.2⟩
  let R : G.Reading := ⟨{rid}, fun _ => g, fun _ => ⟨0, fun _ _ => none, 0, 0⟩, fun _ => 0, 0⟩
  have val (r) : R.value r P drawn.wire = 0 := by
    show P.wire (wire _ _ _) none _ _ = 0
    rw [wire_none]
    simp [R]
  have wrote : P.written (profile fun _ => P) [0] = 0 := funext fun _ => by simp [Program.written, Program.keep]
  refine ⟨fun i n o h => ?_, fun r i n x a j m x' a' h h' => ?_, fun r i o h => ?_, fun r i o r' j o' h h' => ?_,
    fun r y i o j o' _ h h' p _ => ?_, fun r y hy s o u hu => ?_, R, ⟨fun r y i o hy h => ?_, fun r _ y hy s o u hu => ?_,
    fun r _ y hy => ?_, fun r _ y hy s c a k => ?_, fun _ _ _ _ _ n => n.elim, fun _ _ _ => ⟨0, rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ k => by simp [log] at k⟩, fun _ _ _ _ _ n => n.elim, fun r _ y hy => ?_, fun r _ y hy s o u hu j => ?_⟩
  · obtain ⟨rfl | rfl, rfl, -⟩ := result h
    exacts [⟨rid, _, names, 1, x, 0, s₁, h⟩, ⟨rid, _, names, 1, x, 0, s₂, h⟩]
  · obtain ⟨-, rfl, rfl, rfl, -⟩ := started h
    obtain ⟨-, rfl, rfl, rfl, -⟩ := started h'
    simp
  · obtain ⟨rfl, -⟩ := ps h
    refine ⟨_, names, fun j hj hc => ?_⟩
    fin_cases j
    exacts [absurd (mem_singleton_self _) hc, ⟨1, x, 0, s₁⟩, ⟨1, x, 0, s₂⟩,
      absurd hj (show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide)]
  · simp [ps h, ps h']
  · rw [(ps h).2, (ps h').2]
  · obtain ⟨rfl, rfl⟩ := named hy
    cases hu
    exact ⟨0, trivial, 0, Points.Shares.zero .., fun i o h => by rw [(ps h).2]; simp [out, Output.heldBy]⟩
  · obtain ⟨rfl, rfl⟩ := named hy
    rw [(ps h).2]
    exact ⟨rfl, rfl, ⟨fun _ => none, rfl⟩, fun s k => by simp [out, Output.heldBy, R]⟩
  · obtain ⟨rfl, rfl⟩ := named hy
    cases hu
    rw [val]
    exact ⟨trivial, Points.Shares.zero ..⟩
  · obtain ⟨rfl, rfl⟩ := named hy
    refine ⟨fun _ => 0, fun j n x' a h => (started h).2.2.2.1.symm, ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ l => l.elim⟩, ?_,
      fun _ _ _ => ⟨trivial, fun _ _ k => by cases k⟩, fun c => c.elim, fun k => absurd k Finset.not_nonempty_empty, fun _ _ _ => trivial⟩
    rintro p (⟨_, _, k⟩ | ⟨_, _, _, k⟩) <;> cases k
  · obtain ⟨rfl, rfl⟩ := named hy
    cases k
  · obtain ⟨rfl, rfl⟩ := named hy
    exact ⟨⟨1, 1, x, 0, s₁, (last_eq (ρ := .idle) : P.last = 1).symm, wrote.symm⟩, fun _ _ _ _ _ _ _ => wrote.symm⟩
  · obtain ⟨rfl, rfl⟩ := named hy
    cases hu
    simp [R, Program.wire, wire, Points.at, Points.point]

/-- **Two honest points are not free.** The profile meets the rules and the log with both points zero agrees. The log with the
points zero and `y ≠ 0` does not, whatever strings the parties took. -/
theorem tied : (profile fun _ => P).Ok matching ∧
    (∀ x rid g, (log x rid g 0 0).Agrees (profile fun _ => P) fun _ _ => [0]) ∧
    ∀ x rid g y took, y ≠ 0 → ¬ (log x rid g 0 y).Agrees (profile fun _ => P) took := by
  refine ⟨profile_ok fun _ => good_plain (ρ := .idle) nofun (Subset.refl _) _ fun o u k => by
    cases k; exact ⟨⟨by simp [wire], fun _ l => l.elim⟩, by simp⟩, fun _ _ _ => zero_agrees, fun x rid g y took ne h => ?_⟩
  obtain ⟨R, E, ran⟩ := h.values
  have s₁ : (log x rid g 0 y).Started 1 1 x 0 rid := by simp [Log.Started, log]
  have s₂ : (log x rid g 0 y).Started 2 1 x 0 rid := by simp [Log.Started, log]
  have names : (log x rid g 0 y).Names (profile fun _ => P) rid ⟨P, x.salt, fun _ _ => x.source⟩ := ⟨1, 1, x, 0, s₁, rfl⟩
  obtain ⟨d, -, -, h₁⟩ := E.results rid _ 1 (out g 0) names ⟨1, x, 0, s₁, by simp [log]⟩
  obtain ⟨-, -, -, h₂⟩ := E.results rid _ 2 (out g y) names ⟨1, x, 0, s₂, by simp [log]⟩
  obtain ⟨k, fixed, streams⟩ := E.streams rid _ names
  obtain rfl : 0 = k := Option.some.inj fixed
  have pt (j : Fin 4) (hj : j ≠ 0) := (ran.points rid d _ names () true drawn rfl j).trans (point _ streams _ hj)
  have p₁ := (congrArg Held.point (Option.some.inj (h₁ () true))).trans (pt 1 (by decide))
  have p₂ := (congrArg Held.point (Option.some.inj (h₂ () true))).trans (pt 2 (by decide))
  have unit : IsUnit (res.pts.phi (res.slot ()) {0} (res.pts.x 1)) := by
    rw [Points.phi, prod_singleton]
    exact (res.pts.apart 1 0 (by decide)).mul (res.isSlot () 0).ringInverse
  exact ne (p₂.trans (by rw [unit.mul_left_eq_zero.1 p₁.symm, zero_mul]))

end SeedEngine.Witness.Tied
