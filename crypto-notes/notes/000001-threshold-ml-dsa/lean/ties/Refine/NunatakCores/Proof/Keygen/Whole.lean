import Refine.NunatakCores.Proof.Keygen.Script
/-! # The whole program of a key generation -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family Program Parties)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Build hiding slotOf

section
variable (p : Profile) (t : Terms)
def r0 := begun p.sealed t (parties p) (all p)
def r1 := source .All .Residue (word 5640) (r0 p t)
def r2 := keep (product (r1 p t).1 (r1 p t).1) (all p) (word 0) (r1 p t).2
def r3 := Build.open (product (r1 p t).1 (r2 p t).1) (all p) (word 0) (r2 p t).2
def r4 := (List.range p.n.val).mapM (tag p) (r3 p t).2
def r5 := turnTo (word 0) (r4 p t).2
def r6 := given .F (word 256) (word 2) (set 0) (r5 p t)
def r7 := (r4 p t).1.mapM (sigma p (r6 p t).1) (r6 p t).2
def r8 := source .All .Bit (word 256) (r7 p t).2
def r9 := Build.open (linear (r8 p t).1) (few p) (word 2) (r8 p t).2
def r10 := given .Residue (word 1536) (word 3) (set 0) (r9 p t).2
def r11 := Build.open (linear (r10 p t).1) (first p) (word 0) (r10 p t).2
theorem built_eq : built p t = (⟨(r1 p t).1, (r2 p t).1, (r3 p t).1, (r4 p t).1, (r6 p t).1, (r7 p t).1, (r9 p t).1, (r10 p t).1,
    (r11 p t).1⟩, (r11 p t).2) := by
  unfold built calls
  simp only [bind_run, begun_eq]
  rfl

/-- Each call may follow, and the finished program holds these wires. -/
structure Whole : Prop where
  m1 : May (r0 p t) (.source .All .Residue (word 5640))
  m2 : May (r1 p t).2 (.keep (product (r1 p t).1 (r1 p t).1) (all p) (word 0))
  m3 : May (r2 p t).2 (.open (product (r1 p t).1 (r2 p t).1) (all p) (word 0))
  s3 : St p t (r3 p t).2 4
  m5 : May (r4 p t).2 (.turnTo (word 0))
  m6 : May (r5 p t) (.given .F (word 256) (word 2) (set 0))
  s6 : ∃ k ≤ 1000, St p t (r6 p t).2 k
  w6 : Is (r6 p t).2 (r6 p t).1 .F 256 2 0 0 ∧ (r4 p t).1.length = p.n.val ∧ ∀ x ∈ (r4 p t).1, ∃ u, Is (r6 p t).2 x.1 .F 256 0 u 0
  m8 : May (r7 p t).2 (.source .All .Bit (word 256))
  m9 : May (r8 p t).2 (.open (linear (r8 p t).1) (few p) (word 2))
  m10 : May (r9 p t).2 (.given .Residue (word 1536) (word 3) (set 0))
  m11 : May (r10 p t).2 (.open (linear (r10 p t).1) (first p) (word 0))
  last : ∃ k ≤ 2000, St p t (r11 p t).2 k
  lines : (r11 p t).2.plan.lines.val ≠ []
  a : Is (r11 p t).2 (r1 p t).1 .Residue 5640 0 0 0 ∧ Sourced (r11 p t).2 (r1 p t).1 .All
  squares : Is (r11 p t).2 (r2 p t).1 .Residue 5640 1 0 0 ∧ OpIs (r11 p t).2 (r2 p t).1 .Shown
  cubes : Opens (r11 p t).2 (r3 p t).1 .Residue 5640 2
  tags : ∀ x ∈ (r4 p t).1.zipIdx, IsTag p (r11 p t).2 x
  scaled : Is (r11 p t).2 (r6 p t).1 .F 256 2 0 0 ∧ OpIs (r11 p t).2 (r6 p t).1 .Given
  sigmas : (r7 p t).1.length = p.n.val ∧ ∀ w ∈ (r7 p t).1, Is (r11 p t).2 w .F 256 3 0 0 ∧ OpIs (r11 p t).2 w .Shown
  rho : Opens (r11 p t).2 (r9 p t).1 .Bit 256 3
  side : Is (r11 p t).2 (r10 p t).1 .Residue 1536 3 0 0 ∧ OpIs (r11 p t).2 (r10 p t).1 .Given
  t : Opens (r11 p t).2 (r11 p t).1 .Residue 1536 4
end

theorem whole {p : Profile} {t : Terms} (h : Row p) (hs : Serves t p) : Whole p t := by
  have f := h.f_le; have sl := h.slots_le; have n := h.n_le
  have res : PlainRing .Residue := .inr (.inl rfl)
  have at0 (c : Program) : slotAt c .Residue = 0 := by simp [slotAt]
  have atF (c : Program) : slotAt c .F = 0 := by simp [slotAt]
  obtain ⟨m1, g1, -, -, a, a'⟩ := (start h hs).source (family := .All) (n := 5640) (by norm_num) res (by norm_num) (by simp [room]) trivial
  rw [at0] at a
  obtain ⟨m2, g2, e2, -, b, b'⟩ := g1.keep (by norm_num) (flat_product a a g1.built.sound) (at0 _) (by norm_num) (by simp [room])
    (by norm_num) (g1.wide h hs _)
  obtain ⟨m3, g3, e3, -, d, -⟩ := g2.open (after := 0) (by norm_num) (flat_product (a.mono e2) b g2.built.sound) (at0 _) (by norm_num)
    (by simp [room]) (by norm_num) (by norm_num) (g2.wide h hs _)
  obtain ⟨g4, e4, l4, t4⟩ := tags_to h hs g3 (by norm_num) _ le_rfl
  have k4 : p.n.val * (1 + 2 * p.slots.val) ≤ 31 * 19 := Nat.mul_le_mul n.2 (by omega)
  obtain ⟨m5, g5, e5, s5⟩ := g4.turn (by omega) (s := 0) (by rw [hs.2.2]; omega) (by norm_num)
  obtain ⟨m6, g6, e6, s6, u, u'⟩ := g5.given (ring := .F) (n := 256) (r := 2) (by omega) (.inr (.inr (.inr rfl))) (by norm_num) (by norm_num)
  rw [atF] at u
  have w6 : ∀ x ∈ (r4 p t).1, ∃ u, Is (r6 p t).2 x.1 .F 256 0 u 0 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, (t4 (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))).1.1.mono (e5.trans e6)⟩
  have l4' : (r4 p t).1.length = p.n.val := l4
  obtain ⟨g7, e7, s7, l7, t7⟩ := sigmas_to h hs g6 u (r4 p t).1 (by omega) w6
  obtain ⟨m8, g8, e8, s8, v, -⟩ := g7.source (family := .All) (ring := .Bit) (n := 256) (by omega) (.inl rfl) (by norm_num) (by simp [room]) trivial
  have z7 : (r7 p t).2.slot.val = 0 := by rw [show (r7 p t).2.slot = _ from s7.trans s6]; exact s5
  have z8 : slotAt (r8 p t).2 .Bit = 0 := by rw [slotAt, if_neg (by simp), show (r8 p t).2.slot = _ from s8]; exact z7
  rw [show slotAt _ .Bit = 0 by rw [slotAt, if_neg (by simp)]; exact z7] at v
  obtain ⟨m9, g9, e9, -, x, -⟩ := g8.open (after := 2) (by omega) (flat_linear v g8.built.sound) z8 (by norm_num) (by simp [room])
    (by norm_num) (by norm_num) (g8.few h hs _)
  obtain ⟨m10, g10, e10, -, y, y'⟩ := g9.given (ring := .Residue) (n := 1536) (r := 3) (by omega) res (by norm_num) (by norm_num)
  rw [at0] at y
  obtain ⟨m11, g11, e11, -, z, z'⟩ := g10.open (after := 0) (by omega) (flat_linear y g10.built.sound) (at0 _) (by norm_num)
    (by simp [room]) (by norm_num) (by norm_num) (g10.narrow h hs _)
  have f10 := e11
  have f9 := e10.trans f10
  have f7 := (e8.trans e9).trans f9
  have f6 := e7.trans f7
  have f4 := (e5.trans e6).trans f6
  have f3 := e4.trans f4
  have f2 := e3.trans f3
  have f1 := e2.trans f2
  exact ⟨m1, m2, m3, g3, m5, m6, ⟨_, by omega, g6⟩, ⟨u, l4, w6⟩, m8, m9, m10, m11, ⟨_, by omega, g11⟩, z', ⟨a.mono f1, a'.mono f1⟩,
    ⟨b.mono f2, b'.mono f2⟩, d.mono f3, fun x hx => (t4 x hx).mono f4, ⟨u.mono f6, u'.mono f6⟩,
    ⟨l7.trans l4, fun w hw => ⟨(t7 w hw).1.mono f7, (t7 w hw).2.mono f7⟩⟩, x.mono f9, ⟨y.mono f10, y'.mono f10⟩, z⟩

end Refine.NunatakCores.Keygen
