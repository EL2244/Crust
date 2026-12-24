import Gyre.Async.Links.Proof.Quantum
import Gyre.Async.Links.Witness.Hello
import Adaptive.Records.Witness.Link
/-! # A link between two honest parties, and a query of both hashes in superposition -/
open Gyre.Async.Game Common Quantum Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Digests.Wit Gyre.Async.JoinRun Gyre.Async.Base.Ctl Classical

variable [Fintype K48]
abbrev few : Code (digests four 0 0) := code 0 0 (hails.map (·.x.2))
def part : (z : (net few).Cell Unit (Fin 2)) → Fin 2 × few.Body () → z.Val | .tag .., y => y.1 | .pad .., y => y.2
/-- One pair, of the honest parties 0 and 1, under the code that holds the hellos. -/
abbrev pair : Link (net few) (Fin 256) Unit (Fin 2) where
  n := 2
  E := Unit
  Sd := Fin 256
  Cn := Fin 256
  EK := Fin 256
  DK := Fin 256
  CT := Fin 256
  Y := Fin 2 × few.Body ()
  Γ := Adaptive.Records.Witness.blank
  who j := j
  lo _ := 0
  hi _ := 1
  gen d := (d, d)
  enc k c := (c + k, c)
  dec k c := c - k
  text := Adaptive.Records.Witness.written
  cut := part
  apart _ _ _ := rfl
  text_inj := by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [Adaptive.Records.Witness.written]
  cut_law := by
    rintro (_ | _) <;> exact ext_mean fun g => by simp only [Common.mean_map, mean_unif_prod, part, Common.mean_const, Cell.law]
/-- One layer over 257 inputs, the hash of the links under each key and the hash of FIPS 204, and then one action. -/
def spread : pair.Foe := ⟨Wit.one 257, Wit.first 257, fun _ => .layer {0}
  (fun x => if h : x.1 < 256 then .ask (.hash ⟨x, h⟩ 0 (.tag ⟨0, 1, (), ()⟩ 0)) fun t => .ret (if t = 0 then 1 else 0)
    else .ask (.pub (.ask (.inl (.old (.fips []))))) fun _ => .ret 0)
  (.ask (.pub (.act (.start 0 0))) fun _ => .ret ⟨[], [], 0, fun _ => false⟩)⟩
/-- The pair is hidden, and the adversary meets the counts of the claim for quantum adversaries. -/
def Spread : Prop := pair.hidden {j | four.cor j} = {()} ∧
  Counted spread 1 1 0 0 1 0
theorem spreads : Spread := by
  have all (c : pair.Call → Bool) (n) (h : (c (.pub (.act (.start 0 0)))).toNat ≤ n) :
      spread.Meets c (Law.Plain Link.queried · 1) 1 1 n :=
    ⟨Wit.mass_first (by norm_num), fun _ => ⟨fun x => by dsimp only; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩,
      (Finset.card_singleton _).le, le_rfl, h, fun _ => trivial⟩⟩
  exact ⟨by simp [Link.hidden, four, encryptSetup], all _ _ le_rfl, all _ _ le_rfl, all _ _ le_rfl, all _ _ le_rfl⟩
/-- The same pair above hashed digests, under the code of a format with records of 1,024 bytes. -/
abbrev wide (φ : Format K48) : Code (hashed four 0 0) := padded φ (fun _ _ _ => 1023) 1023 fun b => b.1 ∈ joins
abbrev bytePair (φ : Format K48) : Link (net (wide φ)) (Fin 256) Unit (Fin 2) where
  n := 2
  E := Unit
  Sd := Fin 256
  Cn := Fin 256
  EK := Fin 256
  DK := Fin 256
  CT := Fin 256
  Y := Fin 2 × (Fin 1024 → ZMod 256)
  Γ := Adaptive.Records.Witness.blank
  who j := j
  lo _ := 0
  hi _ := 1
  gen d := (d, d)
  enc k c := (c + k, c)
  dec k c := c - k
  text := Adaptive.Records.Witness.written
  cut | .tag .. => (·.1) | .pad k _ => fun y i => y.2 (i.castLE k.hd.2)
  apart _ _ _ := rfl
  text_inj := pair.text_inj
  cut_law z := by have := (sized φ (fun _ _ _ => 1023) 1023 fun b : (hashed four 0 0).A => b.1 ∈ joins).2 Unit (Fin 2) z; cases z <;> exact this
/-- One layer of queries of the hash h, and then one action. -/
def hasher (φ : Format K48) : (bytePair φ).Foe := ⟨Wit.one 256, Wit.first 256, fun _ => .layer {0}
  (fun x => .ask (.pub (.ask (.inl (.hash (.node x 0))))) fun y => .ret (if y.1 = 0 then 1 else 0))
  (.ask (.pub (.act (.start 0 0, ⟨fun _ _ => [], fun _ => [], fun _ => []⟩))) fun _ => .ret ⟨[], [], 0, fun _ => false⟩)⟩
/-- The premises of the claim with hashed digests hold. -/
def Hashing : Prop := ∀ φ, four.Ok ∧ (∀ b, (wide φ).admits b → Quantum.Lazy.short 0 b.1) ∧ Counted (hasher φ) 1 1 0 0 1 0
theorem hashing : Hashing := fun φ => by
  have all (c : (bytePair φ).Call → Bool) (n) (h : (c (.pub (.act (.start 0 0, ⟨fun _ _ => [], fun _ => [], fun _ => []⟩)))).toNat ≤ n) :
      (hasher φ).Meets c (Law.Plain Link.queried · 1) 1 1 n :=
    ⟨Wit.mass_first (by norm_num), fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, h, fun _ => trivial⟩⟩
  exact ⟨encryptSetup_ok _, fun b m => (witnesses.1.1 0 0 []).2.2.2.2 b.1 m, all _ _ le_rfl, all _ _ le_rfl, all _ _ le_rfl, all _ _ le_rfl⟩
def Met : Prop := Claim ∧ Spread ∧ Hashing
end Gyre.Async.Links.Witness
