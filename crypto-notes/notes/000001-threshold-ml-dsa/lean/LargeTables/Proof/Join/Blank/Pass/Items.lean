import LargeTables.Proof.Join.Blank.Pass.Frame

/-! # The first pass of a batch of items -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules}

/-- The wire is neither given from outside nor chosen. -/
def Inner {G : Setting} {ρ : G.Rg} : G.Role ρ → Prop | .stored _ | .carried .. | .chosen _ => False | _ => True
theorem start_inner {G : Setting} {P : G.Program} (C' : Finset G.H) (gv gv' pv pv' piece shift) {ρ x} (h : Inner (P.role ρ x)) :
    (P.start C' gv pv piece shift).1 ρ x = (P.start C' gv' pv' piece shift).1 ρ x := by
  simp only [Program.start]; cases e : P.role ρ x <;> simp_all [Inner]
theorem slotsAt_congr {e e' : F.setting.Func} {g} {P : F.setting.Program} {W W' y} (h : e.made g = some (P.outs C' W y)) (h' : e'.made g = some (P.outs C' W' y))
    {ρ x} (k : W.1 ρ x = W'.1 ρ x) : slotsAt e g ρ x = slotsAt e' g ρ x := by
  funext a; simp only [slotsAt, point, Func.outs, h, h', Option.map_some, Option.getD_some, Program.outs, k]
theorem known_congr {e e' : F.setting.Func} {g} {P : F.setting.Program} {W W' y} (h : e.made g = some (P.outs C' W y)) (h' : e'.made g = some (P.outs C' W' y))
    {l} (hl : l ∈ C') : e.outs l g = e'.outs l g := by
  simp only [Func.outs, h, h', Option.map_some, Option.getD_some]; exact outs_known _ _ _ _ hl
theorem inner_attempts (kid n) (L : F.Layout) {ρ} (x : F.Wires ρ) (h : ∀ e, ¬ ∃ r : ρ = .short, r ▸ x = ShortWire.key e) : Inner (((F.attempts kid n).program L).role ρ x) := by
  rcases ρ with _ | _ | _ | _ <;> cases x <;> first | exact (h _ ⟨rfl, rfl⟩).elim | skip
  case short.x i e => cases e <;> simp only [Sketch.program, attempts] <;> split_ifs <;> trivial
  all_goals simp only [Sketch.program, attempts]; (try split_ifs) <;> trivial
theorem inner_kits (n) (L : F.Layout) {ρ} (x : F.Wires ρ) : Inner (((F.kits n).program L).role ρ x) := by
  rcases ρ with _ | _ | _ | _ <;> cases x <;> simp only [Sketch.program, kits] <;> (try split_ifs) <;> trivial

theorem named_kits (n) (L : F.Layout) {e e' : F.setting.Func} {g gv gv' pv pv' piece shift y} : let P := (F.kits n).program L
    e.made g = some (P.outs C' (P.last (P.start C' gv pv piece shift)) y) → e'.made g = some (P.outs C' (P.last (P.start C' gv' pv' piece shift)) y) →
    namedFor e g = namedFor e' g := by
  intro P h h'
  have : P.start C' gv pv piece shift = P.start C' gv' pv' piece shift :=
    Prod.ext (funext fun ρ => funext fun x => start_inner C' _ _ _ _ _ _ (inner_kits n L x)) rfl
  exact namedFor_same fun j => by simp only [Func.outs, h, h', this]

theorem named_attempts (ok : Setup F X C C') (kid n) (L : F.Layout) {e e' : F.setting.Func} {g gv gv' pv pv' piece shift y} : let P := (F.attempts kid n).program L
    piece ∈ P.pieces.support → P.Within shift →
    e.made g = some (P.outs C' (P.last (P.start C' gv pv piece shift)) y) → e'.made g = some (P.outs C' (P.last (P.start C' gv' pv' piece shift)) y) →
    ∀ o a z, trim C' (namedFor e g o n a z) = trim C' (namedFor e' g o n a z) := by
  intro P hp hs h h' o a z
  have hP := sane_attempts ok.frame kid n L
  have hw := begins_start hP C' gv pv hp hs; have hw' := begins_start hP C' gv' pv' hp hs
  have same {ρ} (x : F.Wires ρ) (k : ∀ e, ¬ ∃ r : ρ = .short, r ▸ x = ShortWire.key e) := start_inner (P := P) C' gv gv' pv pv' piece shift (inner_attempts kid n L x k)
  generalize hw₁ : P.start C' gv pv piece shift = w at *
  generalize hw₂ : P.start C' gv' pv' piece shift = w' at *
  have two : w.2 = w'.2 := by rw [← hw₁, ← hw₂]; rfl
  have bit (x) : bitAt w x = bitAt w' x := funext fun a => by simp only [bitAt, same (ρ := .bit) x (by simp)]
  have nonce : nonceAt w = nonceAt w' := by
    funext i a
    have l : liftAt w = liftAt w' := by funext ρ l a; simp only [liftAt, two]
    have e₁ (k) : wideBits w i k a = wideBits w' i k a := by funext t; cases t <;> simp only [wideBits, l, bit]
    have e₂ (k) : narrowBits w i k a = narrowBits w' i k a := by funext t; cases t <;> simp only [narrowBits, l, bit]
    simp only [nonceAt, e₁, e₂]
  have idle {ρ} (x : F.Wires ρ) (k : P.role ρ x = .idle) : (P.last w).1 ρ x = (P.last w').1 ρ x := by
    rw [last_source (by simp [k]) (by simp [k]), last_source (by simp [k]) (by simp [k]), ← hw₁, ← hw₂]
    exact start_inner C' _ _ _ _ _ _ (by rw [k]; trivial)
  have ex (i t) : slotsAt e g .short (.x i t) = slotsAt e' g .short (.x i t) := slotsAt_congr h h' (by
    by_cases hi : Has n i
    · rw [attempts_x ok.frame hw hi, attempts_x ok.frame hw' hi, nonce]
    · exact idle _ (by cases t <;> simp [P, Sketch.program, attempts, hi]))
  have er (k) : slotsAt e g .long (.rho k) = slotsAt e' g .long (.rho k) := slotsAt_congr h h' (idle _ rfl)
  have eu (k b) (hb : ¬ ∃ z : F.Index × Fin 256, (z.1.val < n ∧ (F.uAt z).1 = k) ∧ pos .short (F.base, (F.uAt z).2) = (F.base, b)) :
      F.short.out (slotsAt e g .short (.u k) F.base) b = F.short.out (slotsAt e' g .short (.u k) F.base) b := by
    have used : F.base ∈ (P.shape .short (.u k)).used := by
      have := (ok.frame.shapes .short .lanes).1; simp only at this
      show F.base ∈ (F.shape .short .lanes).used; rw [this]; exact mem_singleton_self _
    rw [slotsAt_outs ok h ⟨_, rfl, rfl⟩ used, slotsAt_outs ok h' ⟨_, rfl, rfl⟩ used, attempts_u_free' hP k hb, attempts_u_free' hP k hb,
      same (ρ := .short) (.u k) (by simp)]
  cases z with
  | attempt k =>
    simp only [namedFor, trim, ex]
    congr 1
    · funext key V t; congr 1; funext b
      unfold named; split_ifs with hb
      exacts [rfl, eu _ b hb]
    · funext l; split_ifs with hl
      exacts [by rw [known_congr h h' hl], rfl]
  | kit k =>
    simp only [namedFor, trim, er]
    congr 1; funext l; split_ifs with hl
    exacts [by rw [known_congr h h' hl], rfl]
  | coin k =>
    simp only [namedFor, trim]
    congr 1; funext l; split_ifs with hl
    exacts [by rw [known_congr h h' hl], rfl]

end LargeTables.Run.Blank
