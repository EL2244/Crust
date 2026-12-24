import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Proof.StartOpen
import Refine.MoulinMajorityFull.Proof.TaskParties
open Common MoulinMajority
set_option linter.unusedSimpArgs false
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Refine.MoulinMajorityFull.Code
variable {G : Setup} {X : Tables} {s : Wires G} {j : Party G} {a : Asked} {t : MoulinMajority.Task G}

def homeIn (s : Wires G) (y : Bytes) : Option ℕ := (s.committees.find? (·.2.2 = y)).map (·.1)
def heldBy (s : Wires G) (j : Party G) (called : Bytes) (ρ : ℕ) (S : Finset (Party G)) : Option (Party G × Bytes × KeyInfo × (Party G → ℕ)) :=
  s.stored.find? fun y => y.2.1 = called ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
def Kinded (X : Tables) (home : Bytes → Option ℕ) (a : Asked) : MoulinMajority.Task G → Prop
  | .keygen _ => a.kind = 1
  | .batch _ key K => a.kind = (if K.slots = 0 then 2 else 4) ∧ a.key = some (X.keyHash key.rho key.t)
  | .reshare _ key ρ => a.kind = 3 ∧ a.key = some (X.keyHash key.rho key.t) ∧ a.new.bind home = some ρ
structure AskedIs (X : Tables) (home : Bytes → Option ℕ) (a : Asked) (t : MoulinMajority.Task G) : Prop where
  committee : home a.committee = some t.committee
  within : t.parties ⊆ G.members t.committee
  parties : a.parties = partyPoints t.parties
  attempts : a.attempts.val = t.attempts
  kind : Kinded X home a t
  size : ∀ S key K, t = .batch S key K → (K.slots, K.signerCount) = a.pack.elim (0, 0) fun x => (x.1.val, x.2.val)
def Backed (s : Wires G) (j : Party G) (a : Asked) (keys : Party G → ℕ) : MoulinMajority.Task G → Prop
  | .keygen _ => keys = 0
  | .batch S key _ => ∃ x ∈ heldBy s j (a.keyShare.getD []) key.committee S, key = x.2.2.1 ∧ keys = x.2.2.2
  | .reshare S key _ => ∃ x ∈ heldBy s j (a.keyShare.getD []) key.committee S, key = x.2.2.1 ∧ keys = if j ∈ S then x.2.2.2 else 0
def Sized (s : Wires G) : Prop := (∀ x ∈ s.committees, x.2.2.length = 64) ∧ ∀ y ∈ s.stored, y.2.1.length = 64

theorem homeIn_length (h : Sized s) {y ρ} (e : homeIn s y = some ρ) : y.length = 64 := by
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 e
  have : x.2.2 = y := by simpa using List.find?_some hx
  exact this ▸ h.1 x (List.mem_of_find?_eq_some hx)
theorem heldBy_facts {c ρ S x} (e : heldBy s j c ρ S = some x) : x ∈ s.stored ∧ x.2.1 = c ∧ x.2.2.1.committee = ρ := by
  unfold heldBy at e
  have := List.find?_some e
  rw [decide_eq_true_iff] at this
  exact ⟨List.mem_of_find?_eq_some e, this.1, this.2.1⟩

theorem asked_of_testsOf (ok : G.Ok) (sized : Sized s) {data parts keys} (h : testsOf X s j data = some (parts, t, keys)) :
    ∃ a, taskIn data = some a ∧ parts = a.parts ∧ AskedIs X (homeIn s) a t ∧ Backed s j a keys t := by
  unfold testsOf at h
  split at h
  swap
  · cases h
  next _ ver kd kb ros sts nm more hd =>
  dsimp only at h
  split at h
  swap
  · cases h
  next ρ hρ =>
  generalize hS : (G.members ρ).filter (fun i => sts.tail.contains (.ofNat 256 (G.point i))) = S at h
  have sub : S ⊆ G.members ρ := hS ▸ filter_subset _ _
  have rise := partyPoints_rising ok sub
  have lr := homeIn_length sized hρ
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
  split at h
  · next e1 =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain rfl : kd = 1 := Fin.ext e1
    have := Asked.of_key lr rise 0
    exact ⟨_, taskIn_of_decode this.1 hd, rfl, ⟨hρ, subset_rfl, rfl, rfl, rfl, nofun⟩, rfl⟩
  · next y x e2 hx =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain rfl : kd = 2 := Fin.ext e2
    obtain ⟨m, rfl, rfl⟩ := heldBy_facts hx
    have := Asked.of_batch lr rise (sized.2 x m) (keyHash_length X x.2.2.1.rho x.2.2.1.t) kb
    exact ⟨_, taskIn_of_decode this.1 hd, rfl, ⟨hρ, sub, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ e => by cases e; rfl⟩, x, hx, rfl, rfl⟩
  · next u v y x e4 hx =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨nz, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain rfl : kd = 4 := Fin.ext e4
    obtain ⟨m, rfl, rfl⟩ := heldBy_facts hx
    have := Asked.of_packed lr rise (sized.2 x m) (keyHash_length X x.2.2.1.rho x.2.2.1.t) kb u v
    exact ⟨_, taskIn_of_decode this.1 hd, rfl, ⟨hρ, sub, rfl, rfl, ⟨(if_neg fun e => nz (Fin.ext e)).symm, rfl⟩,
      fun _ _ _ e => by cases e; rfl⟩, x, hx, rfl, rfl⟩
  · next new y x e3 hx =>
    split at h
    swap
    · cases h
    next ρ' hρ' =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain rfl : kd = 3 := Fin.ext e3
    obtain ⟨m, rfl, rfl⟩ := heldBy_facts hx
    have := Asked.of_reshare lr rise (sized.2 x m) (homeIn_length sized hρ') (keyHash_length X x.2.2.1.rho x.2.2.1.t) 0
    rw [partyPoints_length] at this
    exact ⟨_, taskIn_of_decode this.1 (hd.trans (congrArg some this.2.symm)), this.2.symm, ⟨hρ, sub, rfl, rfl, ⟨rfl, rfl, hρ'⟩, nofun⟩, x, hx, rfl, rfl⟩
  · cases h

end Refine.MoulinMajorityFull
