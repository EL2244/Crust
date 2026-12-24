import NistP.Small.Across.PiecesMain
import NistP.Small.Across.FieldsX86
import NistP.Small.Across.FieldsA64
import NistP.Small.Prep.Joined
import NistP.Small.Init.Joined
/-! # The writers -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Aeneas.Join Prep
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump}

theorem _root_.NistP.Small.Prep.Stepped.each {Q st move i} (h : Stepped Q C R X D st move i) {x} (hx : x ∈ D.pieces i) : ∃ f, Q x.1 f := by
  obtain ⟨_, a, -⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨-, f, q, -⟩ := (List.forall₂_iff_get.1 a).2 k hk (a.length_eq ▸ hk)
  exact ⟨f, q⟩

theorem _root_.NistP.Small.Prep.Stepped.among {Q Q' : List ℕ → (List W → List W) → Prop} {st move i} (h : Stepped Q C R X D st move i) (k : ∀ x ∈ D.pieces i, ∀ f, Q x.1 f → Q' x.1 f) : Stepped Q' C R X D st move i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, ((List.forall₂_and_left ..).2 ⟨k, a⟩).imp fun _ _ ⟨k, w, f, q, r⟩ => ⟨w, f, k _ q, r⟩, b⟩

theorem writers86 {f free} (cpu) (cl : closed D) (fr : free = if (X86.field f).ifma then [109, 129] else [109, 119, 129]) (fits : ∀ i ∈ [0, 1, 3], Prep.fit D (X86.state D) (X86.inState D) i)
    (h : ∀ x ∈ (X86.field f).each [0, 1, 3], Stepped (fun l g => ∀ v ∈ x.1, Settled env X86.machine sysV (X86.call X86.machine (X86.field f) (X86.writerRun (D.paced v) l)) g) C R X D (X86.state D) (X86.inState D) x.2) :
    Writers env X86.machine [sysV] (call86 f) C D R X free (X86.state D) (Prep.paceOf cpu) where
  once := Prep.x86_nodup _
  stepped i hi := ⟨_, fits i hi, by
    subst fr
    cases e : (X86.field f).ifma
    · exact (h (pacesOf 2, i) (List.mem_flatMap.2 ⟨_, by simp [X86.Field.paces, e], List.mem_map_of_mem (List.mem_filter.2 ⟨hi, rfl⟩)⟩)).among fun x hx _ q => List.forall_mem_singleton.2 fun v hv => (call86_piece (r := onCells (D.paced v) (X86.state D) x.1) cl hi hx rfl).symm ▸ (q v (List.mem_append_left _ (List.mem_range.2 (by have := List.mem_range.1 hv.1; omega)))).performs rfl (by decide)
    · exact (x86_stepped h cpu hi).among fun x hx _ q => List.forall_mem_singleton.2 fun v hv => (call86_piece (r := onCells (D.paced v) (X86.state D) x.1) cl hi hx rfl).symm ▸ (q v (by simpa using hv.2 (by simp))).performs rfl (by decide)⟩
  told i hi x hx := List.forall_mem_singleton.2 fun v hv => by
    replace hv : v < 16 := List.mem_range.1 hv
    obtain ⟨vs, a, b, c⟩ : ∃ vs ∈ (X86.field f).paces, v ∈ vs ∧ vs.headD 0 < 16 := by unfold X86.Field.paces; split_ifs <;> revert v <;> decide
    obtain ⟨g, q⟩ := (h (vs, i) (List.mem_flatMap.2 ⟨vs, a, List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by simp only [c, decide_true, Bool.true_or]⟩)⟩)).each hx
    exact (call86_piece (r := onCells (D.paced v) (X86.state D) x.1) cl hi hx rfl).symm ▸ .of_settled86 (q v b) rfl

theorem writers64 {F cpu pace} (fits : ∀ i ∈ [0, 1, 3], Prep.fit D A64.state A64.inState i)
    (h : ∀ i < 4, Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env A64.machine (A64.aapcs dit) (A64.call A64.machine F (A64.writerRun (A64.forCpu D cpu v) l)) 0 f) C R X (A64.forCpu D cpu 0) A64.state A64.inState i)
    (runs : ∀ m ∈ A64.modes, ∀ v, Tells env A64.machine F (A64.inMode D m.1 cpu v) m.2)
    (left : ∀ m ∈ A64.modes, ∀ v, ∀ r ∈ A64.publicRuns (A64.inMode D m.1 cpu v), ∃ f, Settled env A64.machine (A64.aapcs m.2) (A64.call A64.machine F r) f) :
    Writers env A64.machine abis (A64.call A64.machine F) C { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } R X [109, 119] A64.state pace where
  once := Prep.a64_nodup
  stepped i hi := ⟨_, (Prep.fit_set ..).trans (fits i hi), (Stepped.unpaced (v := 0) (h i (by simp at hi; omega))).mono fun _ _ q => both fun dit hd v _ => q dit hd v⟩
  told i hi x hx := both fun dit hd v _ =>
    let ⟨_, q⟩ := left _ (A64.mode_mem cpu hd) v _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, by simp at hi ⊢; omega, hx⟩)))
    .of_settled q rfl ((runs _ (A64.mode_mem cpu hd) v).piece i (by simp at hi; omega) x hx)

theorem three {Q : ℕ → Prop} (a : Q 0) (b : Q 1) (c : Q 3) : ∀ i ∈ [0, 1, 3], Q i := by simp [a, b, c]

theorem small_with {i} (h : smallish D i) {l} (e : l.length = D.constants.length) : smallish { D with constants := l } i := by
  simp only [smallish, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨e ▸ h.1, h.2⟩
def allSmall (D : Dump) : Bool := smallish D 0 && smallish D 3 && smallish (Small.Init.both D) 0 && Small.Init.fit D
theorem all_with (h : allSmall D) {l} (e : l.length = D.constants.length) : allSmall { D with constants := l } := by
  simp only [allSmall, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨small_with h.1.1.1 e, small_with h.1.1.2 e⟩, small_with h.1.2 e⟩, h.2⟩

variable {p As at' stack call free st pace P control place Y} {R' : C.S} (M : Assembly env p As at' stack call C D R X free) (W : Writers env p As call C D R' X free st pace) (s : allSmall D)
  (h : ∀ u, Foreign env p at' stack As "fastp_code" [u] control place Y)
include M W s h
theorem Readies.whole {i} (hi : i ∈ [0, 3]) (k : Readies C X D free pace P i) : PreparesFrom Y C X D P i := by
  simp only [allSmall, Bool.and_eq_true] at s
  exact k.crossed M W hi (by simp at hi; rcases hi with rfl | rfl <;> simp [s]) h
theorem Starts.whole {head known} (k : Starts C X D free pace P head known) : MakesFrom Y C X D P head known := by
  simp only [allSmall, Bool.and_eq_true] at s
  exact k.crossed M W s.1.2 s.2 h

end NistP.Small.Across
