import Aggregate.Half.Proof.Joined
import Aggregate.Half.Proof.Relay
open Aggregate.Quantum Quantum.Extract

/-! # The half aggregate for quantum adversaries that call SHAKE256: cores and code -/

noncomputable section
namespace Aggregate.Half
open Classical Common MeasureTheory Aggregate.Form Function Finset Digest.Family _root_.Quantum Aggregate.Quantum
open Aggregate.Quantum.Tables hiding forger
open Quantum.Extract (empty Ends)
open Fips204 (real Bound Long xofOf world tables)
open Aggregate.Flat (addr Addr)
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {U : ℕ} {Place W : Type} [Fintype Place] [Fintype W] {K : ℕ} {D : DigestScheme Place} (P : Shape D)
  (names : Shown → List Place) (b : Bound) {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

/-- The hash that holds the values of `T` at the points that the check reads. -/
def seenAt (T : Bytes → Long) (x : Shown) : Shake :=
  shakeAt (tableOf (((x.signers.sort (· ≤ ·)).flatMap (four T x)).map fun y => (y, T y)))
theorem seen_via {hash : Bytes → Prog Q R Long} (σ : (x : Q) → Prog Q' R' (R x)) (T) (h : ∀ y, (hash y).via σ = pure (T y)) (x) :
    (seen hash x).via σ = pure (seenAt T x) := by
  rw [seen, via_map, Common.via_via]
  simp only [h]
  rw [points_via]; rfl
theorem seen_calls {hash : Bytes → Prog Q R Long} {o : Q → Bool} {c} (h : ∀ y, (hash y).Calls o c) {x : Shown}
    (hx : #x.signers ≤ 1024) : (seen hash x).Calls o (c * 4096) :=
  Prog.Calls.map (calls_mono (Lazy.Proof.calls_via (c := c) (fun y => by simpa using h y) (points_calls _ _))
    (by rw [length_sort]; exact Nat.mul_le_mul_left _ (by omega)))
theorem look_via' {Z : Type} {E : Z → Type} [∀ z, Nonempty (E z)] (σ : (x : Q) → Prog Q' R' (R x))
    (read : (z : Z) → Prog Q R (E z)) (l) : (Tables.look read l).via σ = Tables.look (fun z => (read z).via σ) l := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [Tables.look, Common.via_bind, ih]; rfl
theorem verify_at {S S' : Shake} {x : Shown} (h : Agrees S S' x) (M π) :
    (@system S).verify (M, x) π = (@system S').verify (M, x) π := by
  simp only [system, Outer.Compiled.system, compiled, Outer.Check.named, Outer.Check.under, Outer.Check.keyed, core,
    known_eq h, verify_eq h]
theorem extract_at {S S' : Shake} {x : Shown} (h : Agrees S S' x) (l r M π) :
    (@compiled S).extract l r (M, x) π = (@compiled S').extract l r (M, x) π := by
  have e' (a c) := congrFun₂ (extract_eq h M π) a c
  simp only [compiled, Outer.Check.named, Outer.Check.under, Outer.Check.keyed, core, known_eq h]
  exact congrArg₂ (Option.elim _) (e' _ _) (funext fun _ => congrArg₂ (Option.elim _) (e' _ _) (funext fun _ => e' _ _))
theorem relaxed_congr {X X' : Fips204.Xof} {pk M w₁ z} (e : expandAt X = expandAt X')
    (s : Fips204.sampleInBall Fips204.ml65 X ⟨1032, 0, 0, 0⟩ (X.h (X.h (X.h pk 64 ++ M) 64 ++ w₁) 48) =
      Fips204.sampleInBall Fips204.ml65 X' ⟨1032, 0, 0, 0⟩ (X'.h (X'.h (X'.h pk 64 ++ M) 64 ++ w₁) 48)) :
    RelaxedAt X pk M w₁ z ↔ RelaxedAt X' pk M w₁ z := by
  simp only [RelaxedAt, e, s]
theorem holds_at {T T' : Bytes → Long} {x : Shown} (h : Agrees (shakeAt T) (shakeAt T') x) (M w) :
    @Shown.Holds (shakeAt T) x M w ↔ @Shown.Holds (shakeAt T') x M w := by
  refine and_congr_right' (forall₂_congr fun i hi => ?_)
  obtain ⟨-, a, c⟩ := h i hi
  have e : expandAt (xofOf T Fips204.real.G) = expandAt (xofOf T' Fips204.real.G) := (expandAt_G _).trans (expandAt_G (xofOf T' Fips204.real.G)).symm
  have s : @challenge (shakeAt T) (@Shown.tilde (shakeAt T) x i) = @challenge (shakeAt T') (@Shown.tilde (shakeAt T') x i) := by
    rw [a, c]
  exact relaxed_congr e s

/-- The counts of a core with SHAKE256 left open. -/
structure Fair (R : OpenCore U D) (t e m h s : ℕ) : Prop where
  caps : R.Meets (fun _ => false) (Law.Plain isOracle · 1) t e 0
  ends : ∀ pk, Extract.Ends (fun r => #r.1.signers ≤ 1024) (R.tree pk)
  reads : ∀ pk, Law.Calls Sum.isRight (R.tree pk).skel m
  hashes : ∀ pk, Law.Calls isHash (R.tree pk).skel h
  signs : ∀ pk, Law.Calls isSign (R.tree pk).skel s

section Seekers
variable [Fintype system.In] [LinearOrder system.In] [Inhabited system.Out] [AddCommGroup system.Out]
  (B : Seeker U W K D) (g : Budget)
/-- `Reader.checked` of the reader at `T`, on plain types. -/
def checkedAt (T : Bytes → Long) (pk : Fin U → Bytes) : Program system.In system.Out W K ((formAt P b T).Call U ⊕ (Place ⊕ Unit))
    (Two Call.Answer (Entries D)) ((Shown × system.Pf) × (Flat.Table × Shown) × Prop) :=
  Tables.closing (fun y : Shown × system.Pf => do
    let X ← Tables.look (E := Entries D) (fun z => call (Sum.inl (Sum.inr z))) (named names y.1)
    let x := (P.matrices (fun β => X (.inl β)) y.1, y.1)
    let v : Prog system.In (fun _ => system.Out) Prop := (@system (shakeAt T)).verify x y.2
    pure (y, x, ← v.via Aggregate.Quantum.query)) (reroute (answer P b T) (B.tree pk))
theorem checked_at (T pk) : reroute (answer P b T) (B.checked P names pk) =
    relabel (fun r => (r, seenAt T r.2.1.2)) (checkedAt P names b B T pk) := by
  rw [Seeker.checked, reroute_closing, checkedAt, ← closing_map]
  refine congrArg (Tables.closing · _) (funext fun y => ?_)
  have hs := seen_via (hash := fun c => Aggregate.Quantum.lower (C := system.In) (V := system.Out) (call (R := Open U D) (Sum.inl (Sum.inl c))))
    (lifted (answer P b T)) T (fun _ => rfl) y.1
  refine (Common.via_bind ..).trans (Eq.trans ?_ (_root_.map_bind ..).symm)
  refine congrArg₂ (· >>= ·) (look_via' ..) (funext fun X => ?_)
  refine (Common.via_bind ..).trans ((congrArg (· >>= _) hs).trans ((pure_bind ..).trans ?_))
  refine (Common.via_bind ..).trans (Eq.trans ?_ (_root_.map_bind ..).symm)
  exact congrArg (· >>= _) ((Common.via_via ..).trans (congrArg (Prog.via Aggregate.Quantum.query) (verify_at (agrees T y.1) _ _)))
theorem recording_at (T pk) : ((B.at P names b T).recording g (@compiled (shakeAt T)).extract).tree pk =
    Aggregate.Quantum.through (answer P b T) ((B.recording P names g).tree pk) := by
  refine Eq.trans ?_ (Steps.shorten_serve ..)
  refine congrArg (shorten _) (Eq.trans ?_ (stepped_reroute ..))
  refine Eq.trans ?_ (congrArg (Steps.stepped _ · _ _) (checked_at P names b B T pk)).symm
  refine Eq.trans ?_ (stepped_relabel ..).symm
  exact congrArg (Steps.stepped · (checkedAt P names b B T pk) _ _) (funext fun r => funext₂ fun l m =>
    congrArg (fun w => (r.1.1, r.2.2, w)) (extract_at (agrees T r.2.1.2) l m r.2.1.1 r.1.2).symm)
theorem hashing_at (k T pk) : ((B.at P names b T).hashing k (0 : ℕ → Digits flatRing)).tree pk =
    Aggregate.Quantum.through (answer P b T) ((B.hashing P names k).tree pk) := by
  refine congrArg (Tree.draw k.ω) (funext fun κ => Eq.trans ?_ (hashed_reroute ..))
  refine Eq.trans ?_ (congrArg (Tables.hashed _ _) (checked_at P names b B T pk)).symm
  refine Eq.trans ?_ (hashed_relabel (k.tab κ) _ _ (checkedAt P names b B T pk)).symm
  rfl
variable {B g names} {h s : ℕ} (hB : B.Meets g h s) (hn : ∀ x : Shown, #x.signers ≤ 1024 → (names x).length ≤ 1024)
theorem system_calls (S : Shake) (x π) : ((@system S).verify x π).Calls (fun _ => true) 4096 :=
  Outer.named_calls (@core S) (·.2.hashes) Flat3.cv (c := 4094) (fun _ π => ⟨by simp, fun u => @verify_calls S _ _ π u⟩) x π
include hB hn
theorem meets_at (T) : (B.at P names b T).Meets g := by
  refine ⟨hB.1, fun x π => calls_mono (system_calls _ x π) hB.2.2.1, fun pk => ⟨spends_reroute _ (fun f hf => Aggregate.Quantum.plain_via (answer P b T) (fun x hx => ?_) hf) (hB.2.2.2 pk).1,
    ?_, ends_reroute _ (ends_mono (fun y hy => ?_) (hB.2.2.2 pk).2.1)⟩⟩
  · rcases x with (y | r | i) | z
    exacts [trivial, (nomatch hx), (nomatch hx), ⟨rfl, one_pos, fun _ => trivial⟩]
  · refine (skel_reroute (answer P b T) (B.tree pk)).symm ▸ law_via _ (fun x => ?_) (hB.2.2.2 pk).2.2.1
    rcases x with ((y | r | i) | z) | c <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · have := hn _ hy; have := hB.2.1
    show (named names y.1).length ≤ _
    rw [List.length_cons, List.length_map]; omega
theorem checked_fair (pk) : Aggregate.Quantum.Spends (Law.Plain isOracle · 1) (B.checked P names pk) g.q g.d (g.n + g.c) g.t g.e ∧
    Extract.Ends (fun r => #r.1.1.1.signers ≤ 1024) (B.checked P names pk) ∧
    let Few (o : Ask U ⊕ (Place ⊕ Unit) → Bool) := Law.Calls (Sum.elim o fun _ => false) (B.checked P names pk).skel
    Few Sum.isRight (g.m + g.L) ∧ Few isHash (h + 4096) ∧ Few isSign s := by
  obtain ⟨sp, en, f1, f2, f3⟩ := hB.2.2.2 pk
  have last (o : (Ask U ⊕ (Place ⊕ Unit)) ⊕ system.In → Bool) (u v w : ℕ) (hu : ∀ z, (o (.inl (.inr z))).toNat ≤ u)
      (hv : ∀ c, (o (.inl (.inl (.inl c)))).toNat ≤ v) (hw : ∀ c, (o (.inr c)).toNat ≤ w) (y : Shown × system.Pf)
      (hy : v = 0 ∨ #y.1.signers ≤ 1024) : Prog.Calls (R := Two (Open U D) fun _ => system.Out) o (do
        let X ← Tables.look (E := Entries D) (fun z => Aggregate.Quantum.lower (call (Sum.inr z))) (named names y.1)
        let x := (P.matrices (fun β => X (.inl β)) y.1, y.1)
        let S ← seen (fun c => Aggregate.Quantum.lower (call (Sum.inl (Sum.inl c)))) y.1
        let v : Prog system.In (fun _ => system.Out) Prop := (@system S).verify x y.2
        pure ((y, x, ← v.via Aggregate.Quantum.query), S)) (u * (named names y.1).length + (v * 4096 + (w * 4096 + 0))) := by
    refine calls_bind (calls_look (fun z => once_calls _ (hu z)) _) fun X => calls_bind ?_ fun S => calls_bind
      (Lazy.Proof.calls_via (c := w) (fun c => once_calls _ (by simpa using hw c)) (system_calls S _ _)) fun _ => trivial
    rcases hy with rfl | hy
    · exact Prog.Calls.map (calls_mono (Lazy.Proof.calls_via (c := 0) (fun c => once_calls _ (by simpa using hv c))
        (points_calls _ _)) (by omega))
    · exact seen_calls (fun c => once_calls _ (hv c)) hy
  have len (y : Shown × system.Pf) (hy : #y.1.signers ≤ 1024) : (named names y.1).length ≤ g.L := by
    have := hn _ hy; have := hB.2.1
    rw [List.length_cons, List.length_map]; omega
  have := hB.2.2.1
  refine ⟨spends_closing (fun y => calls_mono (last _ 0 0 1 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) y (.inl rfl))
      (by omega)) sp, ends_closing (fun _ hy => Lazy.Proof.leaves_bind _ fun _ => Lazy.Proof.leaves_bind _ fun _ =>
      Lazy.Proof.leaves_bind _ fun _ => hy) en,
    calls_closing (fun y hy => law_calls (calls_mono (last _ 1 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) y (.inl rfl))
      (by have := len y hy; omega))) f1 en,
    calls_closing (fun y hy => law_calls (calls_mono (last _ 0 1 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) y (.inr hy))
      (by omega))) f2 en,
    calls_closing (L := 0) (fun y _ => law_calls (calls_mono (last _ 0 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) y
      (.inl rfl)) (by omega))) f3 en⟩
theorem recording_fair : Fair (B.recording P names g) g.t g.e (g.m + g.L) (h + 4096) s := by
  have c := checked_fair P hB hn
  have few {o n} (pk) (u : Law.Calls (Sum.elim o fun _ => false) (B.checked P names pk).skel n) :
      Law.Calls o ((B.recording P names g).tree pk).skel n :=
    (caps_shorten (caps_of_skel (Steps.caps_stepped _ (c pk).1 _ _) (Steps.calls_stepped _ u _ _))).skel
  exact ⟨⟨((mass_widen (within_empty _) (Nat.zero_le _)).trans (Extract.mass_empty _)).trans hB.1,
      fun pk => caps_shorten (S := Aggregate.Quantum.regs _ _ W K) (Steps.caps_stepped _ (c pk).1 _ _)⟩,
    fun pk => ends_shorten _ (ends_stepped (by exact fun _ _ _ u => u) (c pk).2.1 _ _),
    fun pk => few pk (c pk).2.2.1, fun pk => few pk (c pk).2.2.2.1, fun pk => few pk (c pk).2.2.2.2⟩
theorem hashing_fair (k) : Fair (B.hashing P names k) g.t g.e (g.m + g.L) (h + 4096) s := by
  have c := checked_fair P hB hn
  have few {o n} (pk) (u : Law.Calls (Sum.elim o fun _ => false) (B.checked P names pk).skel n) :
      Law.Calls o ((B.hashing P names k).tree pk).skel n := fun κ _ => (caps_hashed (V := system.Out) _ _ (c pk).1 u).skel
  exact ⟨⟨hB.1, fun pk κ _ => caps_hashed (V := system.Out) _ _ (c pk).1 (by
      rw [show (Sum.elim (fun _ => false) fun _ => false : _ ⊕ system.In → Bool) = fun _ => false from
        funext fun x => by cases x <;> rfl]; exact law_calls (none_calls _))⟩,
    fun pk κ _ => ends_hashed (V := system.Out) _ (by exact fun _ u => u) (c pk).2.1,
    fun pk => few pk (c pk).2.2.1, fun pk => few pk (c pk).2.2.2.1, fun pk => few pk (c pk).2.2.2.2⟩
end Seekers
end Aggregate.Half
