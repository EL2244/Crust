import Gyre.Records.Witness.TypedCalls
import Gyre.Records.Witness.Toys
import Gyre.Records.Proof.TypedDefs
/-! # Encodings, scenes on toy primitives, and positive chances -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite muOf)
open Gyre.Keyed (Key Digest Nil closed dist dist_bind dist_map dist_sample)
open Gyre.Records.Witness (hostOf Fine chance_pos unit_inj mem_each)
variable {p : Setup} {π : Primitives}

instance : Countable Use := Function.Injective.countable (β := ℕ) (f := fun
  | .link => 0 | .hello => 1 | .header => 2 | .objection => 3 | .statement => 4 | .approval => 5 | .certificate => 6 | .given => 7
  | .stored => 8) fun a b e => by cases a <;> cases b <;> simp_all
/-- If keys and ciphertexts are countable, the signed texts of both games have one-to-one encodings. -/
theorem encodes [Countable π.kem.EK] [Countable π.kem.CT] : (∃ enc : Use × Digest → Bytes, enc.Injective) ∧
    ∃ enc₀ : Text p π.bare → Bytes, enc₀.Injective := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Use × Digest)
  have : Countable π.bare.kem.EK := ‹Countable π.kem.EK›
  have : Countable π.bare.kem.CT := ‹Countable π.kem.CT›
  exact ⟨⟨fun t => List.replicate (f t) 0, fun a b e => hf (by simpa using congrArg List.length e)⟩, Records.Witness.encodes⟩

/-! ## Scenes -/
/-- Sound seeds give a scene on each table. -/
theorem scene {z : Seeds p.N π} (hz : Fine z) (ideal g enc mat) :
    ∃ w : Scene p π, w.ideal = ideal ∧ w.z = z ∧ w.g = g ∧ w.enc = enc ∧ w.mat = mat := by
  choose sg h h' using hz.signs
  obtain ⟨e, he⟩ := (dist π.kem.keygen).support_nonempty
  exact ⟨⟨ideal, z, g, enc, mat, sg, e, hz.apart, hz.sound, h, h', he, hz.seats⟩, rfl, rfl, rfl, rfl, rfl⟩
/-- Toy primitives with `n` slots and 128 seats. An identity key is a uniform string, and each signature passes the check of the scheme. A link key is a
uniform string, a ciphertext is the coin, and the encapsulated key is their sum, so that only the right slot opens a link. -/
def toy (n : ℕ) : Primitives := { Records.Witness.toy with
  sig := ⟨Key, Unit, Unit, (fun k => (k, ())) <$> sample (unif Key), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  checks _ _ _ := True
  verify_eq _ _ _ := rfl
  slots := n }
variable {n : ℕ}
instance : Countable (toy n).kem.EK := inferInstanceAs (Countable Key)
instance : Countable (toy n).sig.PK := inferInstanceAs (Countable Key)
instance : Countable (toy n).kem.CT := inferInstanceAs (Countable Key)
instance : Inhabited (toy n).kem.EK := inferInstanceAs (Inhabited Key)
instance : Inhabited (toy n).kem.CT := inferInstanceAs (Inhabited Key)
instance : Inhabited (toy n).sig.Sig := inferInstanceAs (Inhabited Unit)
/-- Party `i` and slot `b` have the keys with a single 1 at place `i` and at place `b`. -/
def toySeeds (N n : ℕ) : Seeds N (toy n) :=
  ⟨fun i => (Records.Witness.unit i, ()), fun b => (Records.Witness.unit b, Records.Witness.unit b), fun _ b => ((0 : Key), 0 + Records.Witness.unit b), fun _ _ => 0⟩
theorem toy_fine (hn : n ≤ 256) (hT : p.T ≤ 128) : Fine (p := p) (toySeeds p.N n) := by
  have u {α : Type} (f : Key → α) (k) : f k ∈ (dist (f <$> sample (unif Key))).support := by
    rw [dist_map, dist_sample]; exact (PMF.mem_support_map_iff ..).2 ⟨k, PMF.mem_support_uniformOfFintype _, rfl⟩
  refine ⟨?_, fun a b e => Fin.ext (unit_inj (a.2.trans_le hn) e), fun _ _ => rfl,
    fun _ _ => ⟨(), (PMF.mem_support_pure_iff ..).2 rfl, trivial⟩, hT⟩
  simp only [seeds, dist_bind, PMF.mem_support_bind_iff, dist_sample]
  exact ⟨_, mem_each fun i => u (fun k => (k, ())) (Records.Witness.unit i), _, mem_each fun b => u (fun k => (k, k)) (Records.Witness.unit b), _,
    mem_each fun _ => mem_each fun b => u (fun r => (r, r + Records.Witness.unit b)) 0, _, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem toy_apart {N : ℕ} (hN : N ≤ 256) : (toySeeds N n).public.Injective := fun a _ e => Fin.ext (unit_inj (a.2.trans_le hN) e)
/-- The string of zeros is the key of no slot. -/
theorem toy_other (hn : n ≤ 256) (N : ℕ) (b : Slot (toy n)) : ((toySeeds N n).kem b).1 ≠ (0 : Key) := fun e => by
  simpa [toySeeds, Records.Witness.unit] using congrFun e ⟨b, b.2.trans_le hn⟩
theorem toy_scene (hn : n ≤ 256) (hT : p.T ≤ 128) (ideal g enc mat) : ∃ w : Scene p (toy n), w.ideal = ideal ∧ w.g = g ∧ w.enc = enc ∧ w.mat = mat ∧
    w.z ∈ (dist (seeds (toy n))).support ∧ ∃ ek, ∀ b, (w.z.kem b).1 ≠ ek := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := scene (toy_fine (p := p) hn hT) ideal g enc mat
  exact ⟨w, h1, h3, h4, h5, h2 ▸ (toy_fine hn hT).drawn, _, h2 ▸ toy_other hn _⟩

/-! ## Positive chances -/
variable [Inhabited π.kem.EK]
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) in
/-- The chance of an event of the adversary's output and the last state of the parties, with the real or the ideal service. -/
def odds (ideal : Prop) (𝒜 : Adversary p π) (φ : Digest × Bytes × Sig → State p π → Prop) : ℝ :=
  chance p.C ideal fun keys => (fun r => φ r.1 r.2) <$> aside In.law (served enc mat Γ H E 𝒜 keys)
variable {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} (c : Cfg w Γ H E)
/-- A run on the table can occur on the oracle. -/
theorem Cfg.oracle (out) : (((out, c.s), c.b) : _ × Book p.N π) ∈ (lawWith (hostOf p.C w.ideal w.z)
    (aside In.law (served w.enc w.mat Γ H E (script (c.log.map (·.1)) out) w.z.public)) .empty).support := by
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none)
    nofun _ _ c.occurs
  refine mem_lawWith_map.2 ⟨(((out, c.s), T), c.b), ?_, rfl⟩
  rw [served, script, serve_map, serve_map]
  exact mem_lawWith_map.2 ⟨_, hT, rfl⟩
theorem Cfg.odds_pos (hz : w.z ∈ (dist (seeds π)).support) {out φ} (h : φ out c.s) :
    0 < odds w.enc w.mat Γ H E w.ideal (script (c.log.map (·.1)) out) φ :=
  chance_pos hz (mem_lawWith_map.2 ⟨_, c.oracle out, rfl⟩) h
theorem Cfg.client_pos (hz : w.z ∈ (dist (seeds π)).support) {out NG N} (h : Won H E NG N out c.s) :
    0 < chance p.C w.ideal (client w.enc w.mat Γ H E NG N (script (c.log.map (·.1)) out)) := by
  obtain ⟨name, m, σ⟩ := out
  obtain ⟨⟨k, v⟩, hk, acc, rest⟩ := h
  have valid : Engine.Valid H (k.rho, E k.rho) k.t m σ := by
    unfold Accepts at acc
    erw [Engine.accepts_eq] at acc
    exact (PMF.mem_support_pure_iff _ _).1 (acc ▸ (PMF.mem_support_pure_iff _ _).2 rfl :
      Engine.Valid H (k.rho, E k.rho) k.t m σ ∈ (PMF.pure True).support) ▸ trivial
  refine chance_pos hz (r := (Engine.Valid H (k.rho, E k.rho) k.t m σ ∧ k.fit ∧ (∀ x ∈ c.s.first, x.root = k.root → ¬ x.breaks) ∧
    ¬ c.s.Excused k.root m ∧ c.s.born.length ≤ NG ∧ (c.s.first.map (·.count)).sum ≤ N, c.b)) (mem_lawWith_seq.2 ⟨_, c.oracle _, ?_⟩) ?_
  · dsimp only
    rw [Option.mem_def.1 hk]
    dsimp only
    erw [Engine.accepts_eq]; exact mem_lawWith_pure.2 rfl
  exact ⟨valid, rest⟩
omit [Inhabited π.kem.EK] in
/-- Under a key with a short secret, each message has a signature that passes. -/
theorem forges (H : Bytes → Out) (E : Rho → Mat) (rho : Rho) {key : Pair} (hk : Online.Short key) (m : Bytes) :
    ∃ σ, Accepts H E rho (image (E rho) key) m σ := by
  obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E rho) hk 0 (muOf H (.of (rho, E rho) (image (E rho) key)) m)
  have := Online.passOut_valid (a := (rho, E rho)) hk (Online.forward hk Online.inRange_zero h).1
  rw [Engine.accepts_eq] at this
  refine ⟨σ, ?_⟩
  unfold Accepts; erw [Engine.accepts_eq]
  exact congrArg PMF.pure (by injection this)
end Gyre.Records.Typed.Witness
