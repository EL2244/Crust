import Aggregate.Readers.Counts.Statement
import Aggregate.Readers.Main
import Aggregate.Trees.Proof.Top
/-! # Counts, bounds on families, and the sum at the tree game: proofs -/

noncomputable section
namespace Aggregate
open Classical Common _root_.Quantum Form Aggregate.Quantum.Tables Digest.Family
open Aggregate.Flat.Proof Aggregate.Flat3.Proof Aggregate.Outer.Proof
open Aggregate.Iop.KeyLists (Addr addr sName)

namespace Quantum.Tables
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
  {P : Lazy.Pointwise D} {Y : Layout F} [Fintype F.proof.In] [AddCommGroup F.proof.Out] {ext : Extractor F.proof}
omit [Fintype F.proof.In] [AddCommGroup F.proof.Out] in
theorem kept {U} (R : Core U Y) {t e m L s r} (hR : R.Reads t e m L) (a₁ : R.Asks (· matches .sign ..) s)
    (a₂ : R.Asks (· matches .register _) r) : Kept P R t e (m + L) s r := fun aim users => by
  refine ⟨fun good ks _ => ?_, (requests _ _ _ _ s hR).1 a₁, ?_, (requests (P := P) _ _ _ _ r hR).2 a₂⟩
  · have hp : ∀ (keys : Fin U → Γ.PK × Γ.SK) z, Law.Plain (Sum.elim (fun _ => true) fun _ => true)
      (passes (Y := Y) P (aim (pub keys)) z) 1 := by
      rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
    have caps := around_caps (first := fun _ : Unit => inside (each U fun _ => Γ.keygen)) (keys := id) (out := fun keys r X =>
      (r.target aim users (pub keys)).isSome ∧ good (F.stmt X.table X.salt r.sub) r.wit)
      (sign := fun k u m => inside (Γ.sign (id k u).2 m)) (salt := fun _ => sample (unif F.Salt)) hR hp
      (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ => calls_inside _ _) (fun _ _ _ => calls_inside _ _)
      fun _ _ => trivial
    exact caps_serves ks caps (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf
  · have hp : ∀ (_ : Fin U → Γ.PK × Γ.SK) z, Law.Plain Sum.isRight (call (Sum.inr z) :
      Prog (F.List' ⊕ (Place ⊕ Y.J)) (Two (fun _ => F.Salt) Y.Value) _) 1 := fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩
    exact around_caps hR hp (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => trivial) (fun _ _ _ => calls_inside _ _)
      fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem countsAt : CountsAt P Y ext := by
  intro U W K _ _ _ B b s r asks h hs hr
  have rec' : (B.recording b ext).Reads b.t b.e (b.m + b.L) b.L :=
    ⟨⟨((mass_widen (within_empty _) (Nat.zero_le _)).trans (Extract.mass_empty _)).trans h.1, fun pk => caps_shorten
    (caps_of_skel (Steps.caps_stepped _ (checked_spends h pk) _ _) (Steps.calls_stepped _ (checked_calls h pk) _ _))⟩,
    fun pk => ends_shorten _ (ends_stepped (by exact fun _ _ _ u => u) (checked_ends h pk) _ _)⟩
  rw [show b.m + 2 * b.L = b.m + b.L + b.L by omega]
  exact ⟨kept _ rec' ((ask h _ s hs).1 ext) ((ask h _ r hr).1 ext), fun kh w₀ _ =>
    kept _ (hashing_reads h kh) ((ask h _ s hs).2 kh w₀) ((ask h _ r hr).2 kh w₀)⟩
omit [Fintype F.proof.In] [AddCommGroup F.proof.Out] in
theorem onFamily {U} (R : Core U Y) : OnFamily P R := fun t e m L aim users u kc k hR hk =>
  (exchange kc k 1 t e (m + L) (by rwa [mul_one])).2.2 Γ _
    ((forging_light (Y := Y) (P := P) (aim := aim) (users := users) u L).caps hR.1 hR.2)
theorem familiesAt {Λ ε c addr narrow wide} {hides : Test Place D.Entry → ℝ} (h : Fit P Y Λ ext ε c)
    (hh : ∀ t e m (A : Test Place D.Entry), A.Caps (fun _ => true) 1 t e m → Lazy.gap P.make (A.shadow ()) ≤ hides A)
    (hp : ∀ o e, F.place o e = addr e.1) (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e) (hb : D.Binds narrow)
    (hw : D.wide narrow ≤ wide) (hf : F.Faithful) : FamiliesAt P Y ext hides ε addr wide := by
  intro U W K _ _ _ B b w₀ kf hB aim
  have f := familyBounds B b P w₀ ext ε addr narrow kf h.lawful h.near hB h.extracts hp hd hb hf
  have c := (machines B b h.near hB).1 ext
  refine ⟨fun u => pseudorandom B b P (aim u) (· = u) w₀, fun ks hk => (f.1 ks hk).trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add (add_le_add_left
      (hh _ _ _ _ (tester_eq h.lawful h.near c.1 c.2 _ ks ?_).1) _) hw) _),
    fun kt => (f.2 kt).trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add (add_le_add_left (add_le_add_left
      (hh _ _ _ _ (((pseudorandom B b P (aim u) (· = u) w₀ hB).2.1 ⊤).2.1 kt)) _) _) hw) _)⟩
  rwa [show b.m + b.L + b.L = b.m + 2 * b.L by omega]
theorem onStreams {p} (S : Streams.Source (KeyMatrix p)) (k k') t e m (A : Test Place S.X)
    (h : A.Caps (fun _ => true) 1 t e m) :
    Lazy.gap (Streams.pointwise S Place).make (A.shadow ()) ≤ streamTerm p S.write k k' A :=
  (hidingOnFamilies p t e m k).2.1 S k' A h
theorem onModule (k k') t e m (A : Test Place Digest.Stream) (h : A.Caps (fun _ => true) 1 t e m) :
    Lazy.gap (Lazy.streams Place).make (A.shadow ()) ≤ streamTerm module Digest.plant k k' A :=
  (hidingOnFamilies module t e m k).2.2 k k' A h
theorem shownFamilyAt {Λ ε c addr} {hides : Test Place D.Entry → ℝ} (h : Fit P Y Λ ext ε c)
    (hh : ∀ t e m (A : Test Place D.Entry), A.Caps (fun _ => true) 1 t e m → Lazy.gap P.make (A.shadow ()) ≤ hides A)
    (hp : ∀ o e, F.place o e = addr e.1) (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e) :
    ShownFamilyAt P Y ext hides ε addr := by
  intro U W K _ _ _ B b w₀ kf ks hB hs aim R
  obtain ⟨kh, wh⟩ : ∃ k : Keyed fun _ : F.proof.In => F.proof.Out, ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  obtain ⟨kc, wc⟩ : ∃ k : Keyed (Y.Coins P), ∀ N, k.Wise N := ⟨⟨_, _, id⟩, fun _ => wise_whole _⟩
  have bd := (((bounds (P := P) (B := B) (ks := ks) (kc := kc) hides ⟨h.lawful, h.near, hB, h.extracts, hs, wc _⟩
    fun A => hh _ _ _ A).2 addr hp).2 kh w₀ (wh _) hd).1
  have ps (u : Fin U) := pseudorandom B b P (aim u) (· = u) w₀
  exact ⟨ps, bd.trans (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add_left
    (add_le_add_right (((ps u hB).1 u).2.2 kh kc kf (wh _) (wc _)).le _) _) _)⟩
omit P Y ext in
theorem counted : Counts := fun _ _ _ _ _ _ _ _ => ⟨fun _ => countsAt, fun _ => onFamily⟩
end Quantum.Tables

attribute [local irreducible] Flat.Ring.source in
theorem forms_near : FormsNear where
  built F b := ⟨⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, Quantum.Tables.short _ _ (Built.form_local F b _)⟩,
    Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, local_of (Built.form_local F b _)
      (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) fun T s s' o h => by
      have e : s (sName (Built.keys o.list)) = s' (sName (Built.keys o.list)) := h _ List.mem_cons_self
      exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl⟩
  ring F b := ⟨⟨(Streams.carries _ _).2.2.2.1, Quantum.Tables.short _ _ (RingForm.form_local F b _)⟩,
    (Streams.carries _ _).2.2.2.1, local_of (RingForm.form_local F b _)
      (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) fun T s s' o h => by
      have e : s (sName (RingForm.keys o.list)) = s' (sName (RingForm.keys o.list)) := h _ List.mem_cons_self
      exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl⟩
  high F _ := ⟨(Streams.carries _ _).2.2.2.1, Quantum.Tables.short _ _ (High.form_local F _ _)⟩
  unregistered F b := by
    have all {S} : Lazy.Local (F := Unregistered.form F b S) fun _ => List.finRange 1008 := fun T T' o h => by
      obtain rfl : T = T' := funext fun β => h β (List.mem_finRange β)
      exact ⟨fun _ => rfl, fun _ => .rfl, fun _ _ _ _ => rfl⟩
    refine ⟨⟨(Streams.carries _ _).2.2.2.1, Quantum.Tables.short _ _ all⟩, (Streams.carries _ _).2.2.2.1, local_of all
      (fun o β h => List.mem_append_right _ (List.mem_map_of_mem h)) fun T s s' o h => ?_⟩
    have e : Unregistered.Sub.Salted o (Unregistered.shown.fits s) ↔ Unregistered.Sub.Salted o (Unregistered.shown.fits s') :=
      and_congr (forall₂_congr fun c hc => iff_of_eq (congrArg (Unregistered.Sub.salt o c = ·) (h _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hc)))))))
      (iff_of_eq (congrArg (Unregistered.Sub.id o = ·) (h _ (List.mem_append_left _ List.mem_cons_self))))
    exact if_congr e rfl rfl
  tree _ _ _ _ :=
    have law {V O dec} := Tree.lawful_of (Streams.pointwise Tree.source Addr) (Streams.carries _ _).2.2.2.1 V O dec
    ⟨⟨law, Quantum.Tables.short _ _ (Tree.form_local _ _ _ _)⟩, law, local_of (Tree.form_local _ _ _ _)
      (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) fun T s s' o h => by
      have e : s (Tree.nameOf (Tree.keys o.list)) = s' (Tree.nameOf (Tree.keys o.list)) := h _ List.mem_cons_self
      exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl⟩
  alone _ ys _ _ b := ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, Quantum.Tables.short _ _ (Alone.shown_local ys b)⟩
  flat _ _ := ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ Flat.digest_local⟩
  half b := ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (Half.digest_local b)⟩
  registered b := ⟨⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (Registered.digest_local b)⟩,
    Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (Registered.digest_local b)⟩

theorem Flat.digestFamilies {b} {S : ProofSystem (Flat.Table × Flat.Shown)} {read : S.Wit → ℕ → Digits flatRing} [Fintype S.In] [AddCommGroup S.Out] {ext ε c}
    (hS : ∀ y w, S.rel y w → y.2.Holds y.1 (read w)) (h : ∀ T, Quantum.QExtracts (S.on (Flat.Under T)) ext ε)
    (hc : ∀ x π, (S.verify x π).Calls (fun _ => true) c) : Flat.DigestFamilies b S ext ε := by
  have one := fun T (_ : Unit) => Flat.on_mono' (ok' := fun y => ∃ o, y = (Flat.byDigest b S).stmt T () o)
    (fun _ ⟨_, e⟩ => by rw [e]; exact Flat.under_cut _ _) (h _)
  have fit : Fit (F := Flat.byDigest b S) (Streams.pointwise Flat.Ring.source Flat.Addr)
      (.short (Flat.byDigest b S) Flat.Shown.places) (.streams _ Flat.Ring.source.write) ext ε c :=
    ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ Flat.digest_local, solves_streams _, one, hc⟩
  exact fun k k' => familiesAt fit (onStreams _ k k') (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    Flat.tails.1 Flat.tails.2 (Flat.digest_faithful hS)
theorem Flat.on_families : Flat.Families := fun _ a e ha he =>
  ⟨fun {i g} => Flat.digestFamilies (S := digestSystem) (read := @id (ℕ → Digits flatRing)) (fun _ _ h => h) (fun T => @(digestExtracts T).2 i g a e ha he)
      (Outer.named_calls Flat.digestCore (·.2.hashes) _ (Flat.digest_fails Flat.ringOwes DigestRing.digestMeaning 0).1),
    fun {i g} => Flat.digestFamilies (S := Flat3.system) (read := @id (ℕ → Digits flatRing)) (fun _ _ h => h) (fun T => @(Flat3.Proof.extracts T).2 i g a e ha he)
      (Outer.named_calls Flat3.core (·.2.hashes) _ (c := 4094) fun _ π =>
        ⟨by simp, fun id => Flat3.verify_calls Flat3.Proof.frontShaped π id⟩)⟩

attribute [local irreducible] Flat.Ring.source in
theorem Half.on_families [Half.Shake] : Half.Families := by
  intro b i g a e ha he Y
  have h := fun T => @(Proof.extracts T).2 i g a e ha he
  have hc := Outer.named_calls Half.core (·.2.hashes) Flat3.cv (c := 4094) fun _ π => ⟨by simp, fun id => Half.verify_calls π id⟩
  have fit : Fit (F := Half.byDigest b) Half.planted Y (.streams flatRing Flat.Ring.source.write) compiled.extract
      (Flat3.quantumError a e) 4096 :=
    ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (Half.digest_local b), solves_streams Flat.Ring.source,
      Half.atTables h, hc⟩
  exact fun k k' => familiesAt fit (onStreams Flat.Ring.source k k') (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) Half.binds Flat.tails.2 (Half.digest_faithful b)

attribute [local irreducible] Flat.Ring.source in
theorem Registered.families_of {E : Type} [Field E] [Algebra Iop.Fields.K E] [Fintype E] [CharP E 2] {c : Coins E}
    [Fact (c.hw ≤ 8)] (hc : Good c) : Families c := fun b _ _ a e ha he =>
  have fit : Fit (F := byDigest c b) entries (.short (byDigest c b) Claim.places) (.streams flatRing Flat.Ring.source.write)
      (extract c) (quantumError c a e) (2 ^ 25) :=
    ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (digest_local b), solves_streams Flat.Ring.source,
      atTables ((extracts_of hc).2 a e ha he), (fails hc).1⟩
  fun k k' => familiesAt fit (onStreams Flat.Ring.source k k') (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) tails.1 tails.2 (digest_faithful b)

theorem Alone.on_families : Alone.Families := fun _ ys _ _ _ h b a e ha he k k' =>
  have fit : Fit (F := Alone.shown ys b) (Lazy.streams Addr) (.short (Alone.shown ys b) Alone.Claim.places)
      (.streams module Digest.plant) (Alone.compiled ys).extract (Alone.quantumError a e) (2 ^ 23) :=
    ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, Quantum.Tables.short _ _ (Alone.shown_local ys b), solves_module,
      atTables (Alone.extracts_quantum h ha he), fun _ _ => Alone.verify_calls⟩
  familiesAt fit (onModule k k') (fun _ _ => rfl) (fun _ _ _ _ => rfl) (moduleBinds Addr) wide_top.le (Alone.shown_faithful ys b)

attribute [local irreducible] High.source in
theorem High.on_families : High.Families := by
  intro F b i g a e ha he k k'
  have fit : Fit (F := High.scheme F b) (Streams.pointwise High.source Addr) (.short (High.scheme F b) High.named)
      (.streams _ High.source.write) ((High.core F).keyed Flat3.cv).extract (High.quantumError a e) 2048 :=
    ⟨(Streams.carries _ _).2.2.2.1, Quantum.Tables.short _ _ (High.form_local F _ b), solves_streams _,
      atTables (@(Proof.extracts F).2 i g a e ha he), keyed_calls (High.core F) _ (High.fails F).1⟩
  exact shownFamilyAt fit (onStreams High.source k k') (fun _ _ => rfl) fun _ _ _ _ => rfl

theorem Tree.sumAt {F J f b} [Fintype (scheme F J f b).proof.In] [AddCommGroup (scheme F J f b).proof.Out] {Y a e} (hf : f.Tested)
    (h : LayersAt pointwise Y (.streams _ source.write) ((check (fixed F f) J).keyed Aggregate.Reader.cv).extract
      (quantumError a e) 1703 addr) : SumAt F J f b Y a e := fun lose =>
  ⟨h.1, fun U W K _ _ _ B x ks kc k kh hB h₁ h₂ h₃ h₄ => le_trans (h.2 U W K B x ks kc k kh hB h₁ h₂ h₃ h₄)
    (add_le_add_right (Finset.sum_le_sum fun _ _ => add_le_add_right (Proof.enters F J f b hf lose _) _) _)⟩
theorem Tree.quantum_sum : Tree.QuantumAtTreeGame := fun F J f b a e ha he hf =>
  ⟨Tree.sumAt hf (Tree.readers F J f b a e ha he), Tree.sumAt hf (Tree.saltReaders F J f b a e ha he)⟩
end Aggregate
