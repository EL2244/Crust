import ExactSeeds.Joined.Proof.BesideDefs
import ExactSeeds.Joined.Proof.RunMessage
import SeedEngine.Proof.SharingTools
/-! # A message reads the wires that its view names, on any path -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Aside
open Classical Finset Function Common Setup
open Shares (Engine Rg Wire)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {m : G.Mem noRule} {u : G.Sight} {t : Vec 6 Fq}
/-- The view holds the names of its request, and each gate that it notes lies in the request. -/
structure Keeping (m : G.Mem noRule) (r : RunReq Γ.N) (u : G.Sight) : Prop where
  req : u.req = r
  names : ∀ (a : ℕ) (x : Name), r.attempts[a]? = some x → (u.seen a).name = x ∧ (u.seen a).tag = m.tag x ∧
    (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some ((u.seen a).kept, (u.seen a).fresh)
  gate : ∀ a, (u.seen a).gate ∈ r.gates
  zero : default ∈ r.gates
variable {r : RunReq Γ.N}
theorem onName_id (x : Name) : onName id x = x := rfl
theorem onRun_id {N : ℕ} (r : RunReq N) : onRun id r = r := by
  simp only [onRun, show onName id = id from rfl, List.map_id]
theorem Keeping.sights (k : Keeping m r u) : Sights id t m u u := by
  obtain ⟨rfl, names, gate, -⟩ := k
  exact ⟨(onRun_id _).symm, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun a x e =>
    ⟨(names a x e).1, (names a x e).2.1, (names a x e).2.2, (names a x e).1, rfl, rfl⟩, fun a _ => ⟨gate a, rfl⟩⟩
theorem Keeping.next (k : Keeping m r u) (e ch y) : Keeping m r (u.next t e ch y) := by
  refine ⟨k.req, k.names, fun a => ?_, k.zero⟩
  have old := k.gate a
  simp only [Engine.Sight.next]
  split
  · split_ifs
    · rename_i g _ _
      rw [k.req, List.getD_eq_getElem?_getD]
      cases c : r.gates[g]? with
      | none => exact k.zero
      | some z => exact List.mem_of_getElem? c
    · exact old
  · exact old
theorem keeping_first {ρ : Rule} {d : G.Mem ρ} (z : G.Dg) (zero : default ∈ r.gates)
    (k : ∀ x ∈ r.attempts, d.tag x = m.tag x ∧ ∃ q, (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some q ∧
      (d.reqs[x.1]?).bind (·.attempts[x.2]?) = some q) : Keeping m r (d.first r z) := by
  refine ⟨rfl, fun a x e => ?_, fun _ => zero, zero⟩
  obtain ⟨tg, q, b, b'⟩ := k x (List.mem_of_getElem? e)
  simp [Engine.Mem.first, e, b, b', tg]

theorem onWire_same {φ : ℕ → ℕ} : ∀ (c : Rg) (w : Wire c), (∀ b ∈ Wire.batch c w, φ b = b) → onWire φ c w = w
  | .two, w, h | .short, w, h | .long, w, h => by
    cases w <;> first | rfl | (have := h _ rfl; simp only [onWire, onName, this])
theorem gave_zero {B : J.Book} {P x} (h : Gave [B] P x) : x.1 = 0 := by
  obtain ⟨_, hB, -⟩ := h
  exact Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 hB).1
theorem sure_zero {B : J.Book} : ∀ (c : Rg) (w : Wire c), Sure [B] c w → ∀ b ∈ Wire.batch c w, b = 0
  | .two, w, h | .short, w, h | .long, w, h => by
    rintro b hb
    cases w <;> cases hb <;> first
      | exact gave_zero h
      | exact gave_zero h.1
      | exact (let ⟨_, hB, _⟩ := h; Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 hB).1)
/-- Two books on one request whose results read alike make the same wires sure. -/
theorem sure_congr {B B' : J.Book} {o o'} (ho : B.out = some o) (ho' : B'.out = some o') (req : B'.req = B.req)
    (same : J.gives B'.x o'.shown = J.gives B.x o.shown) : ∀ (c : Rg) (w : Wire c), Sure [B] c w → Sure [B'] c w := by
  have gave {P x} (h : Gave [B] P x) : Gave [B'] P x := by
    have z := gave_zero h
    obtain ⟨B₀, hB, o₀, h₀, g⟩ := h
    rw [z] at hB
    obtain rfl : B = B₀ := Option.some.inj hB
    obtain rfl : o = o₀ := Option.some.inj (ho.symm.trans h₀)
    exact ⟨B', by rw [z]; rfl, o', ho', same ▸ g⟩
  have gate {x} (h : HasGate [B] x) : HasGate [B'] x := by
    obtain ⟨B₀, hB, -, l⟩ := h
    have z : x.1 = 0 := Nat.lt_one_iff.1 (List.getElem?_eq_some_iff.1 hB).1
    rw [z] at hB
    obtain rfl : B = B₀ := Option.some.inj hB
    exact ⟨B', by rw [z]; rfl, by simp [ho'], req ▸ l⟩
  intro c w h
  cases c <;> cases w <;> first | exact gave h | exact ⟨gave h.1, h.2⟩ | exact gate h | trivial
/-- Two fills on one set that agree at more holders than this set has agree everywhere. -/
theorem fill_agree {H R : Type} [CommRing R] {π : SeedEngine.Points H R} (z : π.Slot 0) {B P : Finset H} (more : #B < #P) {v v' : R}
    {y y' : H → R} (same : ∀ j ∈ P, π.fill 0 B v y j = π.fill 0 B v' y' j) (l : H) : π.fill 0 B v y l = π.fill 0 B v' y' l := by
  obtain ⟨g, d, -, e⟩ := SeedEngine.Points.shares_fill z Set.univ B v y
  obtain ⟨g', d', -, e'⟩ := SeedEngine.Points.shares_fill z Set.univ B v' y'
  rw [← e l trivial, ← e' l trivial, SeedEngine.Interp.ext π.x P (fun i _ j _ => π.apart i j) g g' (d.trans_lt more) (d'.trans_lt more)
    fun j hj => by rw [e j trivial, e' j trivial, same j hj]]
end ExactSeeds.Joined.Proof.Aside
