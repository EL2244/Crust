import Refine.GyreHelpedBatch.Proof.Play.Hashed.Runs
/-! # What a path with no bad event gives -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {u : (s : Spot c) → s.V} {τ : Bool} {t t' t'' : Trace c}

/-- The digest of a spot. -/
abbrev digOf (u : (s : Spot c) → s.V) (s : Spot c) : Option Bytes := s.value (u s)
/-- The digests and inputs of read spots are named, and the digests are distinct. -/
structure Apart (u : (s : Spot c) → s.V) (t : Trace c) : Prop where
  value : ∀ s ∈ t.read, ∀ d ∈ digOf u s, d ∈ t.named
  parts : ∀ s ∈ t.read, ∀ p ∈ s.parts, p ∈ t.named
  inj : ∀ s ∈ t.read, ∀ s' ∈ t.read, ∀ d ∈ digOf u s, d ∈ digOf u s' → s = s'
theorem apart_empty : Apart u Trace.empty := ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
theorem steady_apart : Steady u fun t t' => (¬ t.bad → Apart u t) → ¬ t'.bad → Apart u t' where
  refl _ := id
  trans h h' := h' ∘ h
  used t s h nb := by
    obtain ⟨nb, new⟩ := not_or.1 nb
    have a := h nb
    have one (s') (hs : s' ∈ t.read) (d) (h1 : d ∈ digOf u s) (h2 : d ∈ digOf u s') : s = s' := by
      by_cases old : s ∈ t.read
      · exact a.inj s old s' hs d h1 h2
      · exact (new ⟨old, d, h1, List.mem_append_left _ (a.value s' hs d h2)⟩).elim
    refine ⟨fun s' hs d hd => ?_, fun s' hs p hp => ?_, fun x hx y hy d h1 h2 => ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact List.mem_append_right _ (Option.mem_toList.2 hd)
      · exact List.mem_append_left _ (List.mem_append_left _ (a.value s' hs d hd))
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact List.mem_append_left _ (List.mem_append_right _ hp)
      · exact List.mem_append_left _ (List.mem_append_left _ (a.parts s' hs p hp))
    · rcases List.mem_cons.1 hx with e | hx <;> rcases List.mem_cons.1 hy with e' | hy
      exacts [e.trans e'.symm, e.trans (one y hy d (e ▸ h1) h2), (e'.trans (one x hx d (e' ▸ h2) h1)).symm, a.inj x hx y hy d h1 h2]
  taken _ _ h nb := let a := h nb; ⟨a.value, a.parts, a.inj⟩
  bad _ _ h nb := let a := h fun b => nb (.inl b); ⟨a.value, a.parts, a.inj⟩
  named _ _ h nb := let a := h nb
    ⟨fun s hs d hd => List.mem_append_left _ (a.value s hs d hd), fun s hs d hd => List.mem_append_left _ (a.parts s hs d hd), a.inj⟩
  twice _ h nb := let a := h nb; ⟨a.value, a.parts, a.inj⟩
/-- The trace grows, and a digest that is read for the first time was not named before. -/
structure Later (u : (s : Spot c) → s.V) (t t' : Trace c) : Prop extends Grows t t' where
  late : ¬ t'.bad → ∀ s ∈ t'.read, s ∉ t.read → ∀ d ∈ digOf u s, d ∉ t.named
  apart : (¬ t.bad → Apart u t) → ¬ t'.bad → Apart u t'
theorem steady_later : Steady u (Later u) where
  refl t := ⟨.refl t, fun _ _ h h' => (h' h).elim, id⟩
  trans := fun {a b d} h h' => ⟨h.toGrows.trans h'.toGrows, fun nb s hs ns x hx m => by
    by_cases mid : s ∈ b.read
    · exact h.late (fun e => nb (h'.bad e)) s mid ns x hx m
    · exact h'.late nb s hs mid x hx (h.named.subset m), h'.apart ∘ h.apart⟩
  used t s := ⟨grows_used s, fun nb s' hs ns d hd m => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact nb (.inr ⟨ns, d, hd, List.mem_append_left _ m⟩)
    · exact ns hs, steady_apart.used t s⟩
  taken t s := ⟨grows_taken s, fun _ _ h h' => (h' h).elim, steady_apart.taken t s⟩
  bad t P := ⟨steady_grows (u := u).bad t P, fun _ _ h h' => (h' h).elim, steady_apart.bad t P⟩
  named t l := ⟨steady_grows (u := u).named t l, fun _ _ h h' => (h' h).elim, steady_apart.named t l⟩
  twice t := ⟨steady_grows (u := u).twice t, fun _ _ h h' => (h' h).elim, steady_apart.twice t⟩
theorem Later.refl (t : Trace c) : Later u t t := steady_later.refl t
theorem Later.trans (h : Later u t t') (h' : Later u t' t'') : Later u t t'' := steady_later.trans h h'
theorem Later.good (h : Later u t t') (nb : ¬ t'.bad) : ¬ t.bad := fun b => nb (h.bad b)
theorem Later.keeps (h : Later u t t') (a : Apart u t) (nb : ¬ t'.bad) : Apart u t' := h.apart (fun _ => a) nb
/-- A named string that is the digest of no read spot. It stays so. -/
def Dead (u : (s : Spot c) → s.V) (t : Trace c) (d : Bytes) : Prop := d ∈ t.named ∧ ∀ s ∈ t.read, d ∉ digOf u s
theorem Dead.later {d} (h : Dead u t d) (l : Later u t t') (nb : ¬ t'.bad) : Dead u t' d :=
  ⟨l.named.subset h.1, fun s hs hd => if old : s ∈ t.read then h.2 s old hd else l.late nb s hs old d hd h.1⟩
/-- A named string that is the digest of a spot read later was the digest of that spot already. -/
theorem Later.already (l : Later u t t') (nb : ¬ t'.bad) {s d} (hs : s ∈ t'.read) (hd : d ∈ digOf u s) (m : d ∈ t.named) : s ∈ t.read :=
  by_contra fun ns => l.late nb s hs ns d hd m
theorem Apart.dig_inj (a : Apart u t) {z z' : Inp} (h : Spot.dig z ∈ t.read) (h' : Spot.dig z' ∈ t.read)
    (e : ofFn (u (.dig z)) = ofFn (u (.dig z'))) : z = z' := Spot.dig.inj (a.inj _ h _ h' _ rfl (congrArg some e.symm))
end Refine.GyreHelpedBatch.Play.Hashed
