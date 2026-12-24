import LargeTables.Proof.Join.Bad.Defs
import LargeTables.Proof.Join.Keeps.Good
import LargeTables.Proof.Join.Values
import Common.Tools.Ring

/-! # The entries of lists lie on polynomials -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

/-- Residues, as a map of rings. -/
abbrev qmap (F : Frame p) : F.res.P →+* Fq := F.toQ.toRingHom
/-- Each entry lies on a polynomial of its degree, with the slots m. -/
structure HasE (S : Finset p.Party) (y : p.Party → F.Entries) (m : F.σ → F.Entries) : Prop where
  e : ∀ t, F.long.toRing.Has (.id _) S F.setting.f' (fun l => (y l).e t) fun a => (m a).e t
  d : F.long.toRing.Has (.id _) S p.f (fun l => (y l).d) fun a => (m a).d
  less : F.bits.toRing.Has (.id _) S F.setting.f' (fun l => (y l).less) fun a => (m a).less
  v : ∀ k, F.long.toRing.Has (.id _) S F.setting.f' (fun l => (y l).v k) fun a => (m a).v k
  v' : ∀ k, F.res.toRing.Has (qmap F) S F.setting.f' (fun l => (y l).v' k) fun a => (m a).v' k
  seed : ∀ t, F.bits.toRing.Has (.id _) S p.f (fun l => (y l).seed t) fun a => (m a).seed t
  t : ∀ i, F.res.toRing.Has (qmap F) S (F.setting.f' + Fintype.card F.σ - 1) (fun l => (y l).t i) fun a => (m a).t i

theorem entries_ext {a b : F.Entries} (e : a.e = b.e) (d : a.d = b.d) (l : a.less = b.less) (v : a.v = b.v) (v' : a.v' = b.v') (s : a.seed = b.seed) (t : a.t = b.t) :
    a = b := by cases a; cases b; simp_all
theorem weight_q (ok : F.Ok) (z : F.res.P) (S : Finset p.Party) (l) : F.ptsQ.weight (F.toQ z) S l = qmap F (F.res.pts.weight z S l) := by
  rw [Ring.map_weight, Points.weight]; simp [ok.residues.2.2.1]
/-- Interpolation through d + 1 points reaches all holders. -/
theorem has_shown {σ R : Type} {k : Ring p.Party σ} [CommRing R] (φ : k.P →+* R) {S : Finset p.Party} {d : ℕ} (hS : #S = d + 1) (y : p.Party → R) :
    k.Has φ univ d (fun l => ∑ j ∈ S, φ (k.pts.weight (k.pts.x l) S j) * y j) fun s => ∑ j ∈ S, φ (k.pts.weight (k.slots.a s) S j) * y j := by
  have := Ring.has_through φ S y
  rw [hS, Nat.add_sub_cancel] at this
  exact this.extended (by omega) univ
theorem slots_pos (F : Frame p) : 1 ≤ Fintype.card F.σ := Fintype.card_pos_iff.2 ⟨F.base⟩
theorem at_has (ok : F.Ok) (y : p.Party → F.Entries) : HasE univ (fun i => Entries.at y (.inl i)) fun a => Entries.at y (.inr a) := by
  have s₀ : #(F.shown p.f) = p.f + 1 := ok.engine.shown.1
  have s₁ : #(F.shown F.setting.f') = F.setting.f' + 1 := ok.engine.shown.2
  have s₂ : #(F.shown (F.setting.f' + Fintype.card F.σ - 1)) = F.setting.f' + Fintype.card F.σ - 1 + 1 := by have := slots_pos F; rw [ok.last]; omega
  have res {d} (hd : #(F.shown d) = d + 1) (g : p.Party → Fq) : F.res.toRing.Has (qmap F) univ d
      (fun i => ∑ l ∈ F.shown d, F.ptsQ.weight (F.ptsQ.x i) (F.shown d) l * g l) fun a => ∑ l ∈ F.shown d, F.ptsQ.weight (F.slotsQ.a a) (F.shown d) l * g l := by
    refine (has_shown (qmap F) hd g).congr (fun i _ => ?_) fun a => ?_
    · simp only [← ok.residues.2.2.1, weight_q ok]
    · simp only [← ok.residues.2.2.2, weight_q ok]
  exact ⟨fun t => has_shown _ s₁ _, has_shown _ s₀ _, has_shown _ s₁ _, fun k => has_shown _ s₁ _, fun k => res s₁ _, fun t => has_shown _ s₀ _, fun i => res s₂ _⟩
theorem HasE.subset {S S' y m} (h : HasE (F := F) S y m) (hS : S' ⊆ S) : HasE S' y m :=
  ⟨fun t => (h.e t).subset hS, h.d.subset hS, h.less.subset hS, fun k => (h.v k).subset hS, fun k => (h.v' k).subset hS, fun t => (h.seed t).subset hS,
    fun i => (h.t i).subset hS⟩
theorem HasE.congr {S y y' m} (h : HasE (F := F) S y m) (e : ∀ j ∈ S, y j = y' j) : HasE S y' m :=
  ⟨fun t => (h.e t).congr (fun j hj => by rw [e j hj]) fun _ => rfl, h.d.congr (fun j hj => by rw [e j hj]) fun _ => rfl,
    h.less.congr (fun j hj => by rw [e j hj]) fun _ => rfl, fun k => (h.v k).congr (fun j hj => by rw [e j hj]) fun _ => rfl,
    fun k => (h.v' k).congr (fun j hj => by rw [e j hj]) fun _ => rfl, fun t => (h.seed t).congr (fun j hj => by rw [e j hj]) fun _ => rfl,
    fun i => (h.t i).congr (fun j hj => by rw [e j hj]) fun _ => rfl⟩
theorem HasE.unique {S y m m'} (h : HasE (F := F) S y m) (h' : HasE S y m') (hS : F.setting.f' + Fintype.card F.σ - 1 < #S) : m = m' := by
  have := slots_pos F
  have e : F.setting.f' = p.f + Fintype.card F.σ - 1 := rfl
  exact funext fun a => entries_ext (funext fun t => congrFun ((h.e t).unique (h'.e t) (by omega)) a) (congrFun (h.d.unique h'.d (by omega)) a)
    (congrFun (h.less.unique h'.less (by omega)) a) (funext fun k => congrFun ((h.v k).unique (h'.v k) (by omega)) a)
    (funext fun k => congrFun ((h.v' k).unique (h'.v' k) (by omega)) a) (funext fun t => congrFun ((h.seed t).unique (h'.seed t) (by omega)) a)
    (funext fun i => congrFun ((h.t i).unique (h'.t i) hS) a)
/-- The slots of a list whose entries fit. -/
theorem HasE.slots (ok : F.Ok) {y m} (h : HasE (F := F) univ y m) : (fun a => Entries.at y (.inr a)) = m := by
  have s₀ : #(F.shown p.f) = p.f + 1 := ok.engine.shown.1
  have s₁ : #(F.shown F.setting.f') = F.setting.f' + 1 := ok.engine.shown.2
  have s₂ : #(F.shown (F.setting.f' + Fintype.card F.σ - 1)) = F.setting.f' + Fintype.card F.σ - 1 + 1 := by have := slots_pos F; rw [ok.last]; omega
  refine funext fun a => entries_ext (funext fun t => (h.e t).extend (subset_univ _) (by omega) a) (h.d.extend (subset_univ _) (by omega) a)
    (h.less.extend (subset_univ _) (by omega) a) (funext fun k => (h.v k).extend (subset_univ _) (by omega) a) (funext fun k => ?_)
    (funext fun t => (h.seed t).extend (subset_univ _) (by omega) a) (funext fun i => ?_)
  · rw [← (h.v' k).slot (subset_univ (F.shown F.setting.f')) (by omega) a]
    simp only [Entries.at, Sum.elim_inr, ← ok.residues.2.2.2, weight_q ok]
  · rw [← (h.t i).slot (subset_univ (F.shown (F.setting.f' + Fintype.card F.σ - 1))) (by omega) a]
    simp only [Entries.at, Sum.elim_inr, ← ok.residues.2.2.2, weight_q ok]
theorem honest_many (ok : Setup F X C C') : F.setting.f' + Fintype.card F.σ - 1 < #Cᶜ := by
  have h : 2 * F.setting.f' + 1 ≤ Fintype.card p.Party := ok.frame.engine.holders
  have e : F.setting.f' = p.f + Fintype.card F.σ - 1 := rfl
  have := card_le_card ok.sets.1; have := ok.sets.2; have := slots_pos F
  rw [card_compl]; omega

/-! ## Outputs -/
section Outs
variable {f : F.setting.Func} {g : F.Dg}
/-- The slots of all outputs, in the form of outputs. -/
def slotOuts (f : F.setting.Func) (g : F.Dg) (a : F.σ) : F.setting.Outs := fun ρ x => some (∅, slotsAt f g ρ x a)
theorem point_slot (a ρ x) : point (slotOuts f g a) ρ x = slotsAt f g ρ x a := rfl
variable (ok : Setup F X C C') {P : F.setting.Program} {w y} (h : f.made g = some (P.outs C' w y))
include ok h
theorem has_out (ρ x) : (F.kind ρ).toRing.Has (.id _) univ (p.f + #(P.shape ρ x).used - 1) (fun j => point (f.outs j g) ρ x) (slotsAt f g ρ x) := by
  by_cases ho : P.output ρ x
  · obtain ⟨m, -, hm⟩ := Ring.has_fill (k := (F.kind ρ).toRing) (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) univ
    have e := funext (point_outs h ho)
    rw [← e] at hm
    rw [← ok.sets.2]
    exact hm.congr (fun _ _ => rfl) fun a => (hm.extend subset_rfl (degree_lt ok _) a).symm
  · have e : (fun j => point (f.outs j g) ρ x) = fun _ => 0 := funext fun j => by simp [point, outs_eq h, Program.outs, ho]
    refine (Ring.Has.zero _ _ _).congr (fun j _ => (congrFun e j).symm) fun a => ?_
    rw [slotsAt, e, Ring.extend_zero]
theorem has_packed (ρ x) : (F.kind ρ).toRing.Has (.id _) univ F.setting.f' (fun j => point (f.outs j g) ρ x) (slotsAt f g ρ x) :=
  (has_out ok h ρ x).mono (by have := card_le_univ (P.shape ρ x).used; show _ ≤ p.f + Fintype.card F.σ - 1; exact Nat.sub_le_sub_right (Nat.add_le_add_left this _) _)
theorem has_single {ρ x} (e : (P.shape ρ x).used = {F.base}) : (F.kind ρ).toRing.Has (.id _) univ p.f (fun j => point (f.outs j g) ρ x) (slotsAt f g ρ x) := by
  have := has_out ok h ρ x; rwa [e, card_singleton, Nat.add_sub_cancel] at this
theorem has_res (x) : F.res.toRing.Has (qmap F) univ F.setting.f' (fun j => F.toQ (point (f.outs j g) .res x)) fun a => F.toQ (slotsAt f g .res x a) :=
  (has_packed ok h .res x).map (qmap F).toAddMonoidHom (fun _ _ => map_mul (qmap F) _ _) fun _ _ => map_mul (qmap F) _ _
end Outs

end LargeTables.Run.Over.Bad
