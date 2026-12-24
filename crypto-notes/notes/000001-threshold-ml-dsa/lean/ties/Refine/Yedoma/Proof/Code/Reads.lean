import Refine.Yedoma.Statement.Code
import Refine.Yedoma.Proof.Basics
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # From claims on the code to steps, and the vectors that a caller reads -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open _root_.seed_engine (Abort)
open _root_.seed_engine.program (Plan Wire Public)
variable {σ α β : Type}

/-! ## Steps -/
theorem returned {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) : ∃ a, returns r = some a ∧ p a :=
  let ⟨a, e, t⟩ := spec_imp_exists h; ⟨a, returns_eq_some.2 e, t⟩
theorem reads_of {f : σ → Result β} {g : β → Option α} {s : σ} {p : β → Prop} {post : α → Prop} (h : f s ⦃ p ⦄)
    (hg : ∀ b, p b → ∃ a ∈ g b, post a) : Reads (reads f g) s post := by
  obtain ⟨b, e, t⟩ := returned h
  obtain ⟨a, ea, ta⟩ := hg b t
  exact ⟨a, by simp [Yedoma.reads, e, Option.mem_def.1 ea], ta⟩
theorem answers_of {f : σ → Result (α × σ)} (g : α → β) {s : σ} {p : α → σ → Prop} (h : f s ⦃ a t => p a t ⦄) :
    ∃ a t, (g <$> Yedoma.answers True f) s = some (g a, t) ∧ p a t := by
  obtain ⟨⟨a, t⟩, e, pt⟩ := returned h
  exact ⟨a, t, run_map.2 ⟨a, t, by simp [Yedoma.answers, e], rfl⟩, pt⟩
theorem changes_of {f : σ → Result σ} {fits : Prop} {s : σ} {p : σ → Prop} (hf : fits) (h : f s ⦃ p ⦄) :
    ∃ t, changes fits f s = some ((), t) ∧ p t := by
  obtain ⟨t, e, pt⟩ := returned h
  exact ⟨t, by simp [changes, hf, e], pt⟩
/-- A result of the code that is no refusal matches a value. -/
theorem matched {γ : Type} {rel : α → β → Prop} {o : Outcome α} {e : Except Abort β} (h : Matches rel o e) {g : α → γ} {c : γ}
    (t : c ∈ (outcome g o).toOption) : ∃ a b, o = .Ok a ∧ e = .ok b ∧ rel a b ∧ c = g a := by
  cases o <;> cases e <;> simp_all [Matches, outcome, Except.toOption]
theorem passed {γ : Type} {rel : α → β → Prop} {o : Outcome α} {e : Except Abort β} (h : Matches rel o e) {g : α → γ}
    (t : (outcome g o).toOption ≠ none) : ∃ b, e = .ok b :=
  let ⟨_, c⟩ := Option.ne_none_iff_exists'.1 t; let ⟨_, b, _, e, _⟩ := matched h c; ⟨b, e⟩
theorem done_ok {rel : Unit → Unit → Prop} {o : Outcome Unit} {e : Except Abort Unit} (h : Matches rel o e) (t : outcome id o = .ok ()) :
    e = .ok () := let ⟨_, e⟩ := passed h (g := id) (by rw [t]; nofun); e

/-! ## Plans -/
variable {P : Plan} {n : Net} {R : ℕ}
theorem Planned.plain (h : Planned P n R) : Plain P := by
  cases e : n.run
  exacts [(h.batch e).1.plain, (h.run e).1.plain.1]
theorem Planned.small (h : Planned P n R) : R < 2 ^ 40 := by
  have := h.plain.lengths.2.2.2.2.2.1
  have := h.plan.2.1
  rw [cap_eq] at *; omega

/-! ## Vectors -/
theorem part {c : ℕ} (h : c < lanes) : (c + 63) / 64 < lanes := by simp only [lanes] at *; omega
theorem some_words {l : Slice U64} {post : List U64 → Prop} (h : l.val.length < lanes) (p : post l.val) : ∃ a ∈ someWords l, post a :=
  ⟨_, if_pos h, p⟩
theorem filled_of {m c l x} (h : Planes m 1 c l x) : Filled c l := ⟨by simpa using h.1, fun _ hi => h.high hi⟩
theorem bits_there {m c v l} (a : AsBits m 1 .Bit c v l) (t : v.There) (hc : c < lanes) : ∃ y ∈ someWords l, Filled c y := by
  rw [AsBits, if_pos ⟨rfl, t⟩] at a
  exact some_words ((filled_of a).1 ▸ part hc) (filled_of a)
theorem residues_there {m planes ring c d v} (h : IsVec m planes ring c d v) (t : v.There) (hr : ring = .Residue ∨ ring = .Short) (hc : c < lanes)
    {l : Slice U32} (a : AsResidues v l) : ∃ y ∈ someUnder (modulus ring) l, y.length = c := by
  have key (lt : ∀ x ∈ l.val, x.val < modulus ring) (len : l.val.length = c) : ∃ y ∈ someUnder (modulus ring) l, y.length = c :=
    ⟨_, if_pos ⟨len ▸ hc, lt⟩, by simpa [nats] using len⟩
  rcases hr with rfl | rfl
  · obtain ⟨b, -, rfl, len, -⟩ := h.residue t
    exact key a.1 (by simpa [Vec.qs, len] using congrArg List.length a.2)
  · obtain ⟨b, -, rfl, len, -⟩ := h.ten t
    exact key a.1 (by simpa [len] using congrArg List.length a.2)
theorem residues_none {m : ℕ} {l : Slice U32} (a : AsResidues .none l) : ∃ y ∈ someUnder m l, y.length = 0 := by
  have e : l.val = [] := by simpa [Vec.qs] using a.2
  exact ⟨_, if_pos ⟨by simp [e, lanes], by simp [e]⟩, by simp [e, nats]⟩

/-- The replies up to round r stand, if those of the places with no mask are there. -/
theorem stand (h : Pictures P n) {l x} (S : Batch.Shows P l x) {bits : Public → Result (Slice U64)} {residues : Public → Result (Slice U32)} {r : ℕ}
    (tells : ∀ u : Public, u.val < P.publics.val.length →
      bits u ⦃ AsBits (deg P) 1 (shown P u.val).ring (shown P u.val).count.val (x u.val) ⦄ ∧ residues u ⦃ AsResidues (x u.val) ⦄)
    (there : ∀ s ∈ P.steps.val, s.round.val ≤ r → s.mask = none → ∀ u ∈ s.public, (x u.val).There) : (Replies.of bits residues).Stand n r := by
  intro u y hy re le hc
  obtain ⟨lt, ring, count, -, -, given, pl⟩ := h.shown u y hy
  obtain ⟨s, hs, pu, ma, -, ro⟩ := pl re
  have t := there s hs (ro ▸ le) ma u pu
  obtain ⟨b, q⟩ := tells u lt
  rw [ring, count] at b
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨a, ea, pa⟩ := returned b
    simpa only [Replies.of, ea, Option.bind_some] using bits_there (e ▸ pa) t hc
  · obtain ⟨a, ea, pa⟩ := returned q
    have is := (S.2 u.val (S.1 ▸ lt)).isVec fun c => by simp [c.1, re] at given
    rw [ring, count] at is
    simpa only [Replies.of, ea, Option.bind_some] using residues_there is t e hc pa

end Refine.Yedoma.Joined
