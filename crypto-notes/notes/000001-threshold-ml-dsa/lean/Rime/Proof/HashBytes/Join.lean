import Rime.Proof.Bound.Fit
import Rime.Proof.HashBytes.Lift
import Rime.Proof.HashBytes.StrayBack
noncomputable section
namespace Rime.Whole
open Classical Finset Shared.Games Common Rime.Encoding Rime.Bound Rime.Keygen
structure Steps : Prop where
  (tools : Tools) (top : Bound.Bound) (sounds : Sounds) (tabled : Tabled) (strays : Strays) (orders : Orders) (cleans : Cleans)
  (rares : Rares) (halves : Halves) (back : Back) (laws : Laws) (row : Row) (behind : Behind)
variable (H : Steps)
include H
theorem under {G : Setting} {T : Signer G} {C : Coding T} {whole w E A v N terms tag C' ld} (s : C.Sound) (z : Sizes C.w)
    (c : Clean C) (f : Keygen.Fit T C' ld w) (few : Few T w) (p : Pos v) (b : v.Bounds Ask.isOra A) (n : Sends Ask.isOra A N)
    (h : ∀ B u, Pos u → u.Bounds Call.isOra B → Sends Call.isOra B N →
      (∀ c, (Rime.game T c).chance B ≤ terms c B u) ∧ (Recorded.game T E).chance B ≤ tag B u) :
    Under C whole w E A v N terms tag := by
  obtain ⟨b', n'⟩ := typed_pass C H.tools whole b n
  have p' := pos_under p (weight whole) 0
  have k (l) (e : Ending l) : (game C whole l).chance A ≤ (typed l).chance ((toTyped C whole).run A) +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.strays G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares.2.2 G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
  have k' (l) (e : Ending l) : (typed l).chance ((toTyped C whole).run A) ≤ (game C whole l).chance A +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.back G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares.2.2 G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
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
theorem bound : Bound := by
  have a : ∀ ℓ ∈ lines, ℓ.n ≤ 5 := by decide
  have a' : ∀ ρ ∈ allowed, ρ.n ≤ 5 := by decide +kernel
  refine ⟨fun ℓ hl W C' ld x f ok w whole A v N i p n => ?_, fun ρ hl W C' ld x f ok w whole A v N i p n => ?_⟩
  · exact under H (H.sounds.1 ℓ hl W w i.1 i.2.2) ⟨i.1, i.2.1, a ℓ hl, by change w.pre.length ≤ 16; rw [i.2.2]; decide⟩ (H.cleans.1 ℓ hl W w)
      (fitOpen hl f) (few_mono (H.rares.1 ℓ W) (by unfold Sess.work; omega)) p.1 p.2 n
      fun B u p b n => H.top.1 ℓ hl W C' ld x f ok B u N p b n
  · exact under H (H.sounds.2 ρ hl W w i.1 i.2.2) ⟨i.1, i.2.1, a' ρ hl, i.2.2.short⟩ (H.cleans.2 ρ hl W w i.2.2.short)
      (fitMasked hl f) (few_mono (H.rares.2.1 ρ W) (by unfold Share.work; nlinarith)) p.1 p.2 n
      fun B u p b n => H.top.2 ρ hl W C' ld x f ok B u N p b n
theorem each_of {P : ∀ {G} {T : Signer G} {C : Coding T}, Attacker C → Gains → Prop}
    (h : ∀ G (T : Signer G) (C : Coding T) A v, P (C := C) A v → Pos v ∧ v.Bounds Ask.isOra A) : Each P :=
  ⟨fun ℓ hl W C' ld x f ok w whole A v N i p => (bound H).1 ℓ hl W C' ld x f ok w whole A v N i (h _ _ _ A v p),
    fun ρ hl W C' ld x f ok w whole A v N i p => (bound H).2 ρ hl W C' ld x f ok w whole A v N i (h _ _ _ A v p)⟩
theorem counted_of : Counted := each_of H fun _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (H.tools.meets _ _ _ _ _).1 A q c⟩
theorem quantum_of : Quantum := each_of H fun _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (H.tools.meets _ _ _ _ _).2 F q d h c⟩
omit H in
theorem fit_at (G : Setting) (h : G.t ≤ G.n) (h' : 1 ≤ G.t) (e : G.W.C = ∅) (m : G.W.qRun = 0)
    (s : ∀ x c m rnd, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = none) : ∃ C' ld, Bound.Fit (G := G) C' ld := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Party G))) (n := G.t - 1) (by simp; omega)
  have : ∃ i, i ∉ S := by
    by_contra c; push Not at c
    have := card_le_card (fun i _ => c i : (univ : Finset (Party G)) ⊆ S); simp at this; omega
  obtain ⟨i, hi⟩ := this
  obtain ⟨ld, hl⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := List.finRange G.n) (p := fun j => decide (j ∉ S)).2 ⟨i, by simp, by simpa⟩)
  exact ⟨⟨S, hS⟩, ld, by simp [Honest, e], by simp [e], hl, by simp [m], fun x c m r y h => by simp [s] at h⟩
omit H in
theorem met_at (a b : ℕ) (ha : a = 2592) (hb : b = 1568) : Met := by
  refine ⟨fun ℓ h => ?_, fun ρ h => ?_⟩
  · have z := line_sizes ℓ h
    obtain ⟨C', ld, f⟩ := fit_at (Open.setting ℓ (strings _ (by omega) a b)) z.2.1 z.1 rfl rfl fun _ _ _ _ => rfl
    exact ⟨_, C', ld, ⟨168, _, B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩, f, ⟨bytes_injective a, bytes_injective b,
      bytes_injective b, fun x => (bytes_length (n := a) x).trans ha, fun x => (bytes_length (n := b) x).trans hb⟩,
      fun x => (bytes_length (n := b) x).trans hb, rfl⟩
  · have z := row_sizes ρ h
    obtain ⟨C', ld, f⟩ := fit_at (Masked.setting ρ (strings _ (by omega) a b)) z.2.1 z.1 rfl rfl fun _ _ _ _ => rfl
    exact ⟨_, C', ld, ⟨167, _, B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩, f, ⟨bytes_injective a, bytes_injective b,
      bytes_injective b, fun x => (bytes_length (n := a) x).trans ha, fun x => (bytes_length (n := b) x).trans hb⟩,
      fun x => (bytes_length (n := b) x).trans hb, rfl⟩
theorem claims_of : Claims := ⟨bound H, counted_of H, quantum_of H, host, shape, H.row, H.behind, lifts, H.laws, met_at _ _ rfl rfl, shared⟩
end Rime.Whole
