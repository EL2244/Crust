import Rime.Estimates.Proof.HashBytes.Join
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.HashBytes.Lift
import Rime.Estimates.Repair.Proof.HashBytes.StrayBack
noncomputable section
set_option linter.unusedSectionVars false
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [Caps]
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Keygen
export Rime.Estimates.Whole (fit_at silent)
theorem met_at (a b : ℕ) (ha : a = 2592) (hb : b = 1568) : Met := fun ρ h => by
  have z := row_sizes ρ h
  have bytes_injective (n : ℕ) : Function.Injective (B.bytes (n := n)) := fun _ _ => bytes_inj.1
  obtain ⟨C', ld, f⟩ := fit_at (Masked.setting ρ (silent _ (by omega) a b)) z.2.1.le z.1 rfl rfl fun _ _ _ _ => rfl
  exact ⟨_, C', ld, ⟨170, _, B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩, f, ⟨bytes_injective a, bytes_injective b,
    bytes_injective b, fun x => (bytes_length (n := a) x).trans ha, fun x => (bytes_length (n := b) x).trans hb⟩,
    fun x => (bytes_length (n := b) x).trans hb, rfl⟩
variable (p : Route)
structure Steps : Prop where
  (tools : Tools) (top : Bound.Bound p) (sounds : Sounds) (tabled : Tabled) (strays : Strays) (orders : Orders) (cleans : Cleans)
  (rares : Rares) (halves : Halves) (back : Back) (laws : Laws) (row : Row) (behind : Behind) (one : OneToOne)
variable {p} (H : Steps p)
include H
theorem under {G : Setting} {T : Signer G} {C : Coding T} {whole w E A v N terms tag C' ld} (s : C.Sound) (z : Sizes C.w)
    (c : Clean C) (f : Keygen.Fit T C' ld w) (few : Few T w) (p : Pos v) (b : v.Bounds Ask.isOra A) (n : Sends Ask.isOra A N)
    (h : ∀ B u, Pos u → u.Bounds Call.isOra B → Sends Call.isOra B N →
      (∀ c, (Repair.game T c).chance B ≤ terms c B u) ∧ (Recorded.game T E).chance B ≤ tag B u) :
    Under C whole w E A v N terms tag := by
  obtain ⟨b', n'⟩ := typed_pass C H.tools whole b n
  have p' := pos_under p (weight whole) 0
  have k (l) (e : Ending l) : (game C whole l).chance A ≤ (typed l).chance ((toTyped C whole).run A) +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.strays G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares.2 G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
  have k' (l) (e : Ending l) : (typed l).chance ((toTyped C whole).run A) ≤ (game C whole l).chance A +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.back G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares.2 G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
  have t := h _ _ p' b' n'
  exact ⟨fun c => ⟨(k _ (.inl ⟨c, rfl⟩)).trans (add_le_add (t.1 c) le_rfl), k' _ (.inl ⟨c, rfl⟩)⟩, (k _ (.inr ⟨E, rfl⟩)).trans (add_le_add t.2 le_rfl)⟩
omit H in
theorem few_mono {G : Setting} {T : Signer G} {w w'} (h : Few T w) (l : w ≤ w') : Few T w' := fun g a r x s => by
  have := h g a r x s
  generalize T.step g a r x s = p at this
  induction p with
  | ret y => exact le_trans this l
  | draw q k ih => exact fun y => ih y (this y)
  | ask y k ih => exact fun y => ih y (this y)
theorem bound : Bound p := by
  have a : ∀ ρ ∈ rows, ρ.n ≤ 10 := by decide
  intro ρ hl W C' ld x f ok w whole A v N i q n
  exact under H (H.sounds ρ hl W w i.1 i.2.2) ⟨i.1, i.2.1, a ρ hl, by change w.pre.length ≤ 16; rw [i.2.2]; decide⟩ (H.cleans ρ hl W w)
    (fitFlags hl f) (few_mono (H.rares.1 ρ W) (by unfold Rest.Share.work; nlinarith)) q.1 q.2 n
    fun B u q b n => H.top ρ hl W C' ld x f ok B u N q b n
theorem each_of {P : ∀ {G} {T : Signer G} {C : Coding T}, Attacker C → Gains → Prop}
    (h : ∀ G (T : Signer G) (C : Coding T) A v, P (C := C) A v → Pos v ∧ v.Bounds Ask.isOra A) : Each p P :=
  fun ρ hl W C' ld x f ok w whole A v N i q => bound H ρ hl W C' ld x f ok w whole A v N i (h _ _ _ A v q)
theorem counted_of : Counted p := each_of H fun _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (H.tools.meets _ _ _ _ _).1 A q c⟩
theorem quantum_of : Quantum p := each_of H fun _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (H.tools.meets _ _ _ _ _).2 F q d h c⟩
theorem claims_of : Through p :=
  ⟨bound H, counted_of H, quantum_of H, host, shape, H.row, H.behind, lifts, H.laws, met_at _ _ rfl rfl, shared, H.one⟩
end Rime.Estimates.Repair.Whole
