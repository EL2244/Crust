import Rime.Estimates.Repair.Proof.End.Spec
import Rime.Estimates.Repair.Proof.Game.Top
import Rime.Estimates.Repair.Proof.Guarded.Small
import Rime.Proof.End.Faces.Small
open Rime.Bound Rime.Estimates.Bound Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Strict
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.End
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Low Few low_quantum search_le masked_end row_caps work_small chosen chosen_ok few row_sizes)
variable [Caps]
omit [Caps] in
theorem end_le {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (cap : Bound.Capped W) {e weak E δ}
    (H : EndBox e (Rest.Core.Many.frame ρ W 512) weak E δ) (v : Gains) (L : Bound.Low v (2 ^ 137) (2 ^ 141)) :
    Rest.Core.endAdv (Rest.Core.Many.frame ρ W 512) v E ≤ δ + 1 / 2 ^ 86 :=
  have na : W.qS * ρ.K ≤ 2 ^ 64 * 1000 := Nat.mul_le_mul cap.2.2.2.2 (row_caps ρ hl).2.2.2
  (min_le_right _ _).trans (add_le_add ((e.le _).trans H.2) (((L.under (c := id) (B' := 2) (fun _ h => h)
    (by change 2 + 8 * (16 * (513 * (W.qS * ρ.K)) + 16) ≤ _; omega)).factor 2 (by norm_num) 2 le_rfl (2 ^ 512)).trans (by norm_num)))
theorem sizedLax {p : Bound.Route} (hp : ∀ G, Few G → p.width G ≤ 8) (toll : Cheap p.S) (Q : Strict.Quantum p) : SizedLax p := fun e _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  intro ρ hl W C' ld A q d h N f cap mv ⟨w, a, s⟩ c H
  obtain ⟨n10, t8, parts, k⟩ := row_caps ρ hl
  have hN := w.2.2.2.2
  have l := few hl f
  have g : Few (Masked.setting ρ W) := ⟨n10, show #W.C ≤ 7 by omega, parts⟩
  have u := Q ρ hl W C' ld Bound.chosen f Bound.chosen_ok A q d h N a s
  have b : Strict.termsFlags p C' Bound.chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (302 / 2 ^ 76) :=
    Bound.whole_small hκ (rest := fun weak B v N => Bound.masked C' Bound.chosen weak ((Shown.toShown C').run ((laxFlags ρ W).run B))
        (v.under (max · 1) (8 * (N + 2))) N + Strict.rooted v (Rest.Share.work ρ) N)
      (Bound.low_quantum w (by norm_num)) (Bound.low_quantum w (by norm_num)) (exact_quantum w) g (hp _ g) toll cap mv (cover_small hl f)
      (work_small hl) hN H.1 fun r hr v' L =>
      (add_le_add (Bound.masked_end hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr).1
        (end_le hl cap (H.2 r hr))) (Strict.rooted_le L (work_small hl) (by omega))).trans (by linarith only [hκ])
  have z := Bound.search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))⟩
theorem sized {p : Bound.Route} (hp : ∀ G, Few G → p.width G ≤ 8) (toll : Cheap p.S) (Q : Bound.Quantum p) : Sized p := fun e _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  intro ρ hl W C' ld A q d h N f cap mv ⟨w, a, s⟩ c H
  obtain ⟨n10, t8, parts, k⟩ := row_caps ρ hl
  have hN := w.2.2.2.2
  have l := few hl f
  have g : Few (Masked.setting ρ W) := ⟨n10, show #W.C ≤ 7 by omega, parts⟩
  have u := Q ρ hl W C' ld Bound.chosen f Bound.chosen_ok A q d h N a s
  have b : Bound.termsFlags p C' Bound.chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (302 / 2 ^ 76) :=
    Bound.whole_small hκ (Bound.low_quantum w (by norm_num)) (Bound.low_quantum w (by norm_num)) (exact_quantum w) g (hp _ g) toll cap mv
      (cover_small hl f) (work_small hl) hN H.1 fun r hr v' L =>
      (Bound.masked_end hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr).1
        (end_le hl cap (H.2 r hr))).trans (by linarith only [hκ])
  have z := Bound.search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  have t₁ : (game _ c).chance A.shadow ≤ 64 * (κ * (1 / 2 ^ 73)) := (u.1 c).trans (b.trans (by linarith only [hκ]))
  have t₂ (e : c = .released) : (Recorded.game _ Recorded.Released).chance A.shadow ≤ 64 * (κ * (1 / 2 ^ 73)) := by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))
  have r := Plain.rare ρ hl W C' ld Bound.chosen f Bound.chosen_ok _ _ N ((tools.meets _ _ _ _ _).2 A q d h a) s
  have y := Plain.zero_small hl W w
  exact ⟨⟨t₁, t₂⟩, (r.1 c).trans (add_le_add t₁ y), fun e => r.2.trans (add_le_add (t₂ e) y)⟩
open Rime.Estimates.Bound.Idle (Only Any None run_quiet only_sample only_all hardBox ideal_only sums_only world)
omit [Caps] in
theorem only_base {Q α : Type} {R : Q → Type} {S P} {p : Prog Q R α} (h : Only S P p) : Rime.Bound.Idle.Only S P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
omit [Caps] in
theorem endBox (e) (F : Rest.Core.Frame) (weak : Bool) {E : Rest.Core.Reader F.t} (h : ∀ i, Only None Any (E i)) : EndBox e F weak E 0 := by
  have m x : Only Any (·.2.ct = []) ((Rest.Core.toMu F).run E x) :=
    run_quiet (Rest.Core.toMu F) (fun s : Rest.Core.State => s.dealt = none) x ((only_sample _).bind fun _ _ => rfl) h
      fun a s _ k => by simp only [Rest.Core.toMu, k]; exact rfl
  have r i : Only Any (·.2.ct = []) (rename ((Rest.Core.toMu F).run E) i) := by
    unfold rename
    exact (only_all _).bind fun _ _ => ((m i).via fun _ _ => only_all _).bind fun _ u => u
  exact ⟨(hardBox F weak h).1, (Idle.gain_zero e fun i => only_base (r i)).le⟩
theorem box_zero {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {B : Shown.Player ρ W} {P} (b : ∀ i, Only None P (B i))
    (e) (weak : Bool) : EndBox e (Rest.Core.Many.frame ρ W 512) weak
      ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run ((Shown.toShown C').run B))) 0 :=
  endBox e (Rest.Core.Many.frame ρ W 512) weak (ideal_only C' (sums_only C' (Idle.shown_only C' b)))
theorem hard {p : Bound.Route} (q : Idle.Quiet p) {ρ : Row} {W : World ρ.n}
    (hK : ∀ x m, W.kem.dec (W.kem.gen x).2 (W.kem.enc (W.kem.gen x).1 m).1 = (W.kem.enc (W.kem.gen x).1 m).2)
    (C' : PieceSet (Masked.setting ρ W)) (ld f e c) : Hard C' p e ld c (fun _ => .ret f) 0 0 :=
  And.intro (Bound.Idle.hardKey (T := Masked.signer ρ W) C' ld f q hK c) fun r _ =>
    box_zero C' (Bound.Idle.dealt_only (T := Masked.signer ρ W) C' ld r f q) e _
theorem idle {p : Bound.Route} (q : Idle.Quiet p) : Idle p := fun ρ hl => by
  obtain ⟨t, n, -⟩ := Bound.row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (world ρ.n C h)) t n.le ⟨C, c⟩
  exact ⟨world ρ.n C h, ⟨C, c⟩, ld, Bound.Idle.still (Bound.Idle.junk _ (0, [], [])), c, ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num,
    fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _,
    hard q (fun _ _ => rfl) _ _ _⟩
theorem idleLax {p : Bound.Route} (q : Idle.Quiet p) : IdleLax p := fun ρ hl => by
  obtain ⟨t, n, -⟩ := Bound.row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (world ρ.n C h)) t n.le ⟨C, c⟩
  exact ⟨world ρ.n C h, ⟨C, c⟩, ld, Bound.Idle.still (Bound.Idle.junk _ (0, [], [])), c, ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num,
    fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Bound.Idle.keeps _, fun u c =>
    And.intro (Bound.Idle.hardKey (T := Strict.Masked.signer ρ _) _ ld _ q (fun _ _ => rfl) c) fun r _ => box_zero _
      (fun i => run_quiet (laxFlags ρ _) Any i trivial (Bound.Idle.dealt_only (T := Strict.Masked.signer ρ _) _ ld r _ q)
        fun _ _ _ _ => trivial) u _⟩
end Rime.Estimates.Repair.End
