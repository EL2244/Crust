import Aggregate.Alone.Proof.Bounds
import Aggregate.Built.Proof.OnDemand
import Aggregate.Flat.Proof.Bounds
import Aggregate.Flat.Proof.DigestBounds
import Aggregate.Flat3.Proof.Bounds
import Aggregate.Half.Proof.Bounds
import Aggregate.High.Proof.Games
import Aggregate.High.Proof.Outer
import Aggregate.Readers.Statement
import Aggregate.Registered.Proof.Bounds
import Aggregate.RingForm.Proof.Form
import Aggregate.Trees.Proof.Bounds
import Aggregate.Unregistered.Proof.Headline
open Aggregate.Flat.Proof Aggregate.Flat3.Proof Aggregate.Iop.Fidelity Aggregate.Outer.Proof Aggregate.Tree.Proof

/-! # The built forms against readers: proofs -/

noncomputable section
namespace Aggregate
open Classical Aggregate.Quantum.Tables Digest.Family
open Aggregate.Iop.KeyLists (Addr addr SName sName)

theorem keyed_calls {T : Iop.Compile.Sorts} {St I : Type} (X : Outer.Check T St) (key : T.Val → I) {c : ℕ}
    (h : ∀ x π, (X.plain.verify x π).Calls (fun _ => true) c) (x π) :
    ((X.keyed key).verify x π).Calls (fun _ => true) (c + 1) :=
  ⟨Nat.le_add_left _ _, fun u => ⟨(h x π).1, fun _ => Outer.calls_via _ ((h x π).2 u)⟩⟩
/-- A layout that names the places of a local form, and pieces that fix the statement, is local. -/
theorem local_of {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {Y : Layout F} {names}
    (hL : Lazy.Local (F := F) names) (hn : ∀ o, ∀ β ∈ names o, .inl β ∈ Y.names o)
    (hs : ∀ T s s' o, (∀ y, .inr y ∈ Y.names o → Y.split s y = Y.split s' y) → F.stmt T s o = F.stmt T s' o) : Y.Local := by
  intro X X' o h
  have := hL X.table X'.table o fun β hβ => h _ (hn o β hβ)
  refine ⟨(this.1 _).trans (hs _ _ _ o fun y hy => ?_), this.2⟩
  simpa only [Layout.Both.salt, Equiv.apply_symm_apply] using h _ hy

theorem Built.readers : Built.Readers := by
  intro F₀ sol hs b a e ha he F i g bound
  have ext := @extracts_quantum _ (closed.2 F₀ sol hs).1 (closed.2 F₀ sol hs).2 i g a e ha he
  have one {S} (Y : Layout (Built.form F b S)) (hY : Y.Local) : bound Y :=
    letI : Fintype (Built.form F b S).proof.In := i; letI : AddCommGroup (Built.form F b S).proof.Out := g
    Fit.layers ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, hY, solves_module, atTables ext,
      keyed_calls (Outer.core F) _ (Outer.fails F (closed.2 F₀ sol hs).1 (closed.2 F₀ sol hs).2).1⟩ fun _ _ => rfl
  refine ⟨one _ (Quantum.Tables.short _ _ (Built.form_local F b _)), one _ (local_of (Built.form_local F b _)
    (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) fun T s s' o h => ?_)⟩
  have e : s (sName (Built.keys o.list)) = s' (sName (Built.keys o.list)) := h _ List.mem_cons_self
  exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl

theorem RingForm.readers : RingForm.Readers := by
  intro F₀ sol hs b a e ha he F i g bound
  have ext := @(Proof.extracts_closed.2 F₀ sol hs).2 i g a e ha he
  have one {S} (Y : Layout (RingForm.form F b S)) (hY : Y.Local) : bound Y :=
    letI : Fintype (RingForm.form F b S).proof.In := i; letI : AddCommGroup (RingForm.form F b S).proof.Out := g
    Fit.layers ⟨(Streams.carries _ _).2.2.2.1, hY, solves_streams _, atTables ext,
      keyed_calls (RingForm.Outer.core F) _ fun x _ => calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (RingForm.Outer.calls_check F x) fun _ => trivial⟩ fun _ _ => rfl
  refine ⟨one _ (Quantum.Tables.short _ _ (RingForm.form_local F b _)), one _ (local_of (RingForm.form_local F b _)
    (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) fun T s s' o h => ?_)⟩
  have e : s (sName (RingForm.keys o.list)) = s' (sName (RingForm.keys o.list)) := h _ List.mem_cons_self
  exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl

theorem High.readers : High.Readers := fun F b i g a e ha he =>
  Fit.shown ⟨(Streams.carries _ _).2.2.2.1, Quantum.Tables.short _ _ (High.form_local F _ b), solves_streams _,
    atTables (@(Proof.extracts F).2 i g a e ha he), keyed_calls (High.core F) _ (High.fails F).1⟩ (fun _ _ => rfl)
      fun _ _ _ _ => rfl

theorem Unregistered.readers : Readers := by
  intro F b a e ha he i g bound
  have all {S} : Lazy.Local (F := form F b S) fun _ => List.finRange 1008 := fun T T' o h => by
    obtain rfl : T = T' := funext fun β => h β (List.mem_finRange β)
    exact ⟨fun _ => rfl, fun _ => .rfl, fun _ _ _ _ => rfl⟩
  have one {S} (Y : Layout (form F b S)) (hY : Y.Local) : bound Y :=
    letI : Fintype (form F b S).proof.In := i; letI : AddCommGroup (form F b S).proof.Out := g
    Fit.positions ⟨(Streams.carries _ _).2.2.2.1, hY, solves_streams _,
      atTables (@More.Proof.extractsQuantum F.Ms len fits i g a e ha he), fun x π =>
        ⟨by simp, fun w => Outer.calls_via _ (by
          simpa using calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (Outer.calls_prog (More.check_calls x π))
            fun _ => trivial)⟩⟩
  refine ⟨one _ (Quantum.Tables.short _ _ all), one _ (local_of all (fun o β h => List.mem_append_right _ (List.mem_map_of_mem h))
    fun T s s' o h => ?_)⟩
  have e : Sub.Salted o (shown.fits s) ↔ Sub.Salted o (shown.fits s') := and_congr
    (forall₂_congr fun c hc => iff_of_eq (congrArg (Sub.salt o c = ·) (h _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 hc)))))))
    (iff_of_eq (congrArg (Sub.id o = ·) (h _ (List.mem_append_left _ List.mem_cons_self))))
  exact if_congr e rfl rfl

theorem Flat.digestReaders {b S read} [Fintype S.In] [AddCommGroup S.Out] {ext ε c}
    (hS : ∀ y w, S.rel y w → y.2.Holds y.1 (read w)) (h : ∀ T, Quantum.QExtracts (S.on (Flat.Under T)) ext ε)
    (hc : ∀ x π, (S.verify x π).Calls (fun _ => true) c) : Flat.DigestReaders b S read ext ε c := by
  have one := fun T (_ : Unit) => Flat.on_mono' (ok' := fun y => ∃ o, y = (Flat.byDigest b S).stmt T () o)
    (fun _ ⟨_, e⟩ => by rw [e]; exact Flat.under_cut _ _) (h _)
  have fit : Fit (F := Flat.byDigest b S) (Streams.pointwise Flat.Ring.source Flat.Addr)
      (.short (Flat.byDigest b S) Flat.Shown.places) (.streams _ Flat.Ring.source.write) ext ε c :=
    ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ Flat.digest_local, solves_streams _, one, hc⟩
  exact ⟨fit.digest (fun _ _ => rfl) (fun _ _ _ _ => rfl) Flat.tails.1 Flat.tails.2 (Flat.digest_faithful hS),
    fun T => plainAt (fun _ _ => Flat.on_mono' (Flat.under_whole T) (h T)) hc (Flat.extraction_faithful hS T)⟩
theorem Flat.readers : Flat.Readers := fun b a e ha he =>
  ⟨fun {i g} => plainAt (atTables (@Proof.extracts.2 i g a e ha he))
      (Outer.named_calls Flat.core _ _ (Flat.fails shaped Proof.frontSound Proof.meaning).1) (Flat.faithful b),
    fun {i g} => Flat.digestReaders (fun _ _ h => h) (fun T => @(digestExtracts T).2 i g a e ha he)
      (Outer.named_calls Flat.digestCore (·.2.hashes) _ (Flat.digest_fails Flat.ringOwes DigestRing.digestMeaning 0).1)⟩
theorem Flat3.readers : Flat3.Readers := fun _ i g a e ha he =>
  Flat.digestReaders (fun _ _ h => h) (fun T => @(Proof.extracts T).2 i g a e ha he)
    (Outer.named_calls Flat3.core (·.2.hashes) _ (c := 4094) fun _ π => ⟨by simp, fun id => Flat3.verify_calls frontShaped π id⟩)

theorem Half.atTables [Half.Shake] {b} [Fintype Half.system.In] [AddCommGroup Half.system.Out] {ext : Quantum.Extractor Half.system} {ε}
    (h : ∀ T, Quantum.QExtracts (Half.system.on fun y => Flat.Under T (y.1, y.2.toShown)) ext ε) (T s) :
    Quantum.QExtracts ((Half.byDigest b).at T s) ext ε :=
  Flat.on_mono' (ok' := fun y => ∃ o, y = (Half.byDigest b).stmt T () o)
    (fun _ ⟨_, e⟩ => by rw [e]; exact Flat.under_cut _ _) (h _)
attribute [local irreducible] Flat.Ring.source in
theorem Half.readers [Half.Shake] : Half.Readers := by
  intro b i g a e ha he ext ε
  have h := fun T => @(Proof.extracts T).2 i g a e ha he
  have hc := Outer.named_calls Half.core (·.2.hashes) Flat3.cv (c := 4094) fun _ π => ⟨by simp, fun id => Half.verify_calls π id⟩
  have fit : Fit (F := Half.byDigest b) Half.planted (.short (Half.byDigest b) fun x : Half.Shown => x.places)
      (.streams flatRing Flat.Ring.source.write) ext ε 4096 :=
    ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (Half.digest_local b), solves_streams Flat.Ring.source,
      Half.atTables h, hc⟩
  exact ⟨fit.digest (fun _ _ => rfl) (fun _ _ _ _ => rfl) Half.binds Flat.tails.2 (Half.digest_faithful b),
    fun T => plainAt (fun _ _ => Flat.on_mono' (Half.under_all T) (h T)) hc (Half.extraction_faithful b T)⟩

attribute [local irreducible] Flat.Ring.source in
theorem Registered.readers_of {E : Type} [Field E] [Algebra Iop.Fields.K E] [Fintype E] [CharP E 2] {c : Coins E}
    [Fact (c.hw ≤ 8)] (hc : Good c) : Readers c := fun b _ _ a e ha he =>
  have h := (extracts_of hc).2 a e ha he
  ⟨Fit.digest (F := byDigest c b) (P := entries) ⟨Flat.carried.2.2.2.1, Quantum.Tables.short _ _ (digest_local b),
      solves_streams Flat.Ring.source,
      atTables h, (fails hc).1⟩ (fun _ _ => rfl) (fun _ _ _ _ => rfl) tails.1 tails.2 (digest_faithful b),
    fun T => plainAt (atTables h) (fails hc).1 (extraction_faithful b T)⟩
theorem Registered.readers : Readers three ∧ Readers Registered.one :=
  ⟨readers_of three_good, readers_of one_good⟩

theorem Alone.readers {β : Type} (ys : List (Shown.System β)) [Fintype (Iop.Oracle.Cell Shown.sorts)]
    [Fintype Shown.sorts.Val] [AddCommGroup Shown.sorts.Val] : Alone.Readers ys := fun h b _ _ ha he =>
  ⟨Fit.digest ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, Quantum.Tables.short _ _ (Alone.shown_local ys b), solves_module,
      atTables (Alone.extracts_quantum h ha he), fun _ _ => Alone.verify_calls⟩ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (moduleBinds Addr) wide_top.le (Alone.shown_faithful ys b),
    plainAt (atTables (Alone.extracts_quantum h ha he)) (fun _ _ => Alone.verify_calls) (Alone.extracted_faithful ys b)⟩

theorem Tree.readers : Tree.Readers := fun _ J _ _ i g a e ha he =>
  Fit.layers (P := Tree.pointwise) ⟨Tree.lawful_of (Streams.pointwise Tree.source Addr) (Streams.carries _ _).2.2.2.1 _ _ _,
    Quantum.Tables.short _ _ (Tree.form_local _ _ _ _), fun k t e m A hk hA => Tree.gap_of
      (Streams.pointwise Tree.source Addr) _ _ _ _ (solves_streams Tree.source k t e m A hk hA), atTables (@(Proof.extracts _ J).2 i g a e ha he),
    keyed_calls (Tree.check _ J) _ Tree.fails.1⟩ fun _ _ => rfl
theorem Tree.saltReaders : Tree.SaltReaders := fun _ J _ _ i g a e ha he =>
  Fit.layers (P := Tree.pointwise) ⟨Tree.lawful_of (Streams.pointwise Tree.source Addr) (Streams.carries _ _).2.2.2.1 _ _ _,
    local_of (Tree.form_local _ _ _ _) (fun o β h => List.mem_cons_of_mem _ (List.mem_map_of_mem h)) (fun T s s' o h => by
      have e : s (Tree.nameOf (Tree.keys o.list)) = s' (Tree.nameOf (Tree.keys o.list)) := h _ List.mem_cons_self
      exact if_congr (iff_of_eq (congrArg (o.salt = ·) e)) rfl rfl),
    fun k t e m A hk hA => Tree.gap_of
      (Streams.pointwise Tree.source Addr) _ _ _ _ (solves_streams Tree.source k t e m A hk hA), atTables (@(Proof.extracts _ J).2 i g a e ha he),
    keyed_calls (Tree.check _ J) _ Tree.fails.1⟩ fun _ _ => rfl
end Aggregate
