import Ogive.Proof.Three.HalvesFrame
import Ogive.Proof.Three.Base
/-! # The code that sends on a label, as a program on cells, and what the other honest parties hold at the last Release -/
noncomputable section
namespace Ogive.Three.Proof.HalvesStep
open Classical Finset Function Common Common.Hop Three.Front
open Rime (Challenge)
variable {Γ : Setting} {v : Way} {β : Books Γ} {e : Extra Γ} {α : Type}

section
variable (A : Mat) (w : Written Γ) (S : Seats Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (x : Attempt) (c : Challenge) (lb : Hash)
/-- The responses of all groups, and the known common mask. -/
def responses : Three.Code Γ (Fin 3 → Vec 5 (ZMod p')) :=
  each 3 fun g => (fun y => response (y.getD 0).1 c (triple (allOf r x₀) S g)) <$> nonce A x.pid S x.toss x.j g
def common : Three.Code Γ Resp := do H (.blind (← F (.common (univ.image S) pid)) lb)
def lowMask : L Γ Resp := if Γ.u ∈ univ.image S then low .late A w (common S pid lb) else cell (.bld S pid lb)
def lowHalves : L Γ (Fin 3 → Resp) := low .late A w (responses A S r x₀ x c) >>= fun z => (fun R p => coded p z R) <$> lowMask A w S pid lb
end
variable {A : Mat} {w w' : Written Γ} {S : Seats Γ} {pid : Hash} {r : Γ.Party → Pair} {x₀ : Option Pair} {x : Attempt} {c : Challenge} {lb : Hash}
theorem under_realHalves {γ : Type} (P : Pool Γ) (f : (Fin 3 → Resp) → C Γ γ) :
    under .late A w (realHalves A P pid r x₀ x c lb >>= f) = lowHalves A w P.S pid r x₀ x c lb >>= fun m => under .late A w (f m) := by
  simp only [realHalves, lowHalves, lowMask, LawfulMonad.bind_assoc, bind_map_left, under_run_bind]
  refine congrArg _ (funext fun z => ?_)
  split_ifs
  · simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, under_run_bind]; rfl
  · simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, under_bind, under_sec, serveSec, bind_map_left]; rfl
theorem only_responses {U} (h : ∀ g, Streams U x.pid S g (.nonce x.toss x.j)) : Only U (responses A S r x₀ x c) := only_each fun g => only_map _ (only_nonce (h g))
theorem only_common {U : Ora .three Γ → Prop} (h : ∀ G, U (ky (.common G pid))) (h' : ∀ k, U (pt (.blind k lb))) : Only U (common S pid lb) :=
  only_bind (only_F (h _)) fun _ => only_H (h' _)
theorem soft_responses : Only Soft (responses A S r x₀ x c) := only_responses fun _ => soft_streams nofun
theorem soft_common : Only Soft (common S pid lb) := only_common (fun _ => trivial) fun _ => trivial
/-- The true halves keep their values. -/
theorem lowHalves_kept (g : Table Γ) (k : Kept β w w') (p : (β.pools x.pid).isSome) :
    Hop.eval g (lowHalves A w' S pid r x₀ x c lb) = Hop.eval g (lowHalves A w S pid r x₀ x c lb) := by
  simp only [lowHalves, lowMask, eval_bind, eval_map, eval_ite, eval_low,
    (only_responses (U := Settled β) fun _ => settled_nonce p).seen_eq .late A g k,
    (only_common (U := Settled β) (S := S) (pid := pid) (lb := lb) (fun _ => trivial) fun _ => trivial).seen_eq .late A g k]
variable {i : Γ.Party} {d pb : Hash} {key l} {P : Pool Γ} {pk : Pick} {b : Told Γ × ℕ × Hash}
/-- A party with the same label stands at another honest place of the same list, with the same call and no open seal. -/
theorem Calls.other (k : Calls v β e i d key l P x pk pb b) (m : v.named = false) {j d' b'} (h : e.lbs (j, d') = some b') (eq : b'.2.2 = b.2.2) :
    d' = d ∧ b' = b ∧ β.lists (j, d) = some l ∧ Called e (j, d) b.2.1 x pk ∧ β.sealed (j, d) = none ∧ (∃ y, β.gave (j, d) = some y) ∧
      ∃ q, q ≠ P.p ∧ P.S q = j ∧ j ≠ Γ.u := by
  have dg := k.tidy.digests (by simp [m])
  obtain ⟨rfl, ne, ds, rfl⟩ := k.same.1 j d' b' h eq
  have gv : (β.gave (j, d')).isSome := (dg.label _).1 (by simp [h])
  obtain ⟨l', hl⟩ := listed_of_gave k.tidy gv
  cases k.tidy.lists.same _ _ _ _ _ hl k.list
  obtain ⟨⟨Q, -, f₁, f₂, f₃, -⟩, -⟩ := at_of_listed k.tidy hl
  refine ⟨rfl, rfl, hl, by simpa only [Called, ds] using k.place, ?_, Option.isSome_iff_exists.1 gv, Q.p, fun e' => ne ?_, ?_, f₃⟩
  · refine Option.not_isSome_iff_eq_none.1 fun s => ?_
    obtain ⟨c, hc⟩ := (dg.sealed _ _ _ hl).1 s
    have := hc P.p (by rw [k.set, k.own]; exact k.honest)
    rw [k.set, k.own] at this
    have := (dg.label (i, d')).1 (by simp [this])
    simp [k.new] at this
  · rw [← f₂, ← f₁, k.set, e', k.own]
  · rw [← k.set, f₁, f₂]
theorem Calls.last (k : Calls v β e i d key l P x pk pb b) (m : v.named = false) (h : LastOn e d P b.2.2) {q} (ne : q ≠ P.p) (hq : P.S q ≠ Γ.u) :
    e.lbs (P.S q, d) = some b ∧ β.lists (P.S q, d) = some l ∧ Called e (P.S q, d) b.2.1 x pk ∧ β.sealed (P.S q, d) = none ∧ ∃ y, β.gave (P.S q, d) = some y := by
  obtain ⟨b', h₁, h₂⟩ := Option.map_eq_some_iff.1 (h q ne hq)
  obtain ⟨-, rfl, a₁, a₂, a₃, a₄, -⟩ := k.other m h₁ h₂
  exact ⟨h₁, a₁, a₂, a₃, a₄⟩
theorem Calls.unsent (k : Calls v β e i d key l P x pk pb b) (m : v.named = false) : e.lbs (i, d) = none ∧ β.sealed (i, d) = none := by
  have dg := k.tidy.digests (by simp [m])
  have : e.lbs (i, d) = none := Option.not_isSome_iff_eq_none.1 fun s => by simpa [k.new] using (dg.label _).1 s
  refine ⟨this, Option.not_isSome_iff_eq_none.1 fun s => ?_⟩
  obtain ⟨c, hc⟩ := (dg.sealed _ _ _ k.list).1 s
  have := hc P.p (by rw [k.set, k.own]; exact k.honest)
  simp_all [k.set, k.own]
/-- After the last Release all honest parties of the list have an open seal, and no other seal changes. -/
theorem unsealed_none {β : Books Γ} {s j d'} (h : (unsealed β P d s).sealed (j, d') = none) : β.sealed (j, d') = none ∧ ¬ ((d' = d ∧ j ≠ Γ.u) ∧ ∃ q, P.S q = j) := by
  simp only [unsealed] at h
  split_ifs at h with c
  exact ⟨h, c⟩
end Ogive.Three.Proof.HalvesStep
