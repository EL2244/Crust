import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedTies
import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedLaw
import SeedEngine.Proof.Layouts
import ExactSeeds.SlotBatch.Proof.Prep.Relaid
/-! # The program computes a run of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open ExactSeeds.Proof
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators

variable {D : Design}
theorem plain_program (y : D.Order) : ExactSeeds.Prep.Plain { flat y with test := fun _ _ => True } where
  roles p := by
    dsimp only
    rw [show (flat y).role p = role y p from rfl]
    cases p <;> simp only [role]
    all_goals split_ifs <;> dsimp only
    intros; trivial
  claims c := c.elim
  tests _ _ := trivial
  carried _ a := a.elim
  outputs s o u a := by
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 a).2
    rfl
  reads _ _ _ := ⟨rfl, rfl⟩
  bare s := s (.image ⟨0, by decide⟩)
theorem no_sum (y : D.Order) (p S term ws cut fixed) : (flat y).role p ≠ .sum S term ws cut fixed := fun a => by
  change role y p = _ at a
  cases p <;> simp only [role] at a <;> (try split_ifs at a) <;> cases a
theorem slip_congr (y : D.Order) (t) {e e' : D.setting.Replies} (δ) {a : Col D.n D.ι} (u : D.Used a)
    (h : ∀ p, D.when p ≤ D.times.enter a.1 → e p = e' p) : slip y t e δ a = slip y t e' δ a := by
  unfold slip
  have w (i : Fin 23) (hi : i.val < width a.1) : D.when (.enter (a, i)) = D.times.enter a.1 :=
    congrArg (Option.getD · 0) (if_pos (show D.Used a ∧ _ from ⟨u, hi⟩))
  rw [bits_congr fun i hi => congrArg (· + _) (h (.enter (a, i)) (w i hi).le)]
end ExactSeeds.SlotBatch.Prep.Key.Values

namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical KeyBatch Key Key.Design Key.Values
open SeedEngine (Setting)
open SeedEngine.Setting (known)
theorem keyComputed : Key.Design.Computed := fun D π hD X P get sh => by
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 get
  obtain ⟨rfl, hy⟩ := π.ok _ _ get
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := hD.times
  refine generates_laid ?_
  have ties (t e r o) : π.link.Ties (program y) t e r o ↔
      ∀ a, D.times.enter a.1 ≤ r → D.Used a → y.dealer a.2.2 ∈ D.base.plus.1 → slip y t e o.diff a = 0 := by
    simp only [Picker.link, get, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨plain_program y, ⟨no_sum y, fun _ a => a.elim⟩, fun t => ?_, fun t e o => (ties ..).2 fun a le => ?_,
    fun t e e' r r' o le h a => (ties ..).2 fun b lt u d => ?_, fun o rho t rho' t' p lt => ?_, ?_⟩
  · change _ = (do pure (π.link.build (program y) t (← draw D.c D.g) (← π.link.rest (program y))))
    simp only [Picker.link, get, Option.elim_some]
    exact streams_law y t
  · exact absurd ((t₀ _).1.trans le) (by decide)
  · exact (slip_congr y t _ u fun p hp => h p (hp.trans lt)).trans ((ties ..).1 a b (lt.trans le) u d)
  · cases p with
    | seed i e => exact (lt_irrefl _ lt).elim
    | image n => exact absurd lt (Nat.not_lt.2 (Nat.le_succ _))
    | opens o => obtain ⟨i, _ | _⟩ := o <;> rfl
    | _ => rfl
  rintro h x e r ⟨_, ξ, T⟩ κ - rfl true built run tied
  let c : Key.Values.Scene D := ⟨y, h, x, e, r, ξ, κ⟩
  have k : c.Ok := ⟨hD, Key.Values.inverts hD hy, fun n => ((sh.places (.node n)).1 : 1 ≤ _ ∧ _).1,
    fun p => sh.round_depth (p := p) fun ⟨_, _, _, c⟩ => by
      change roleIn _ (role y p) = _ at c
      cases p <;> simp only [role] at c <;> (try split_ifs at c) <;> (cases c),
    by
      change _ = π.link.build (program y) _ _ _ at built
      simpa only [Picker.link, get, Option.elim_some, Key.Design.plus_eq] using built⟩
  have same (a : tied) (le : D.times.high ≤ r + 1) :
      c.X.opened = Run.opened ⟨D.expandA, ξ, T⟩ ∧ c.X.key = Run.key ⟨D.expandA, ξ, T⟩ :=
    (ExactSeeds.Proof.keyOpens _ _ _ _ _ _ (fun _ => True) fun F _ =>
      ⟨k.true (fun b => (ties ..).1 a b (by have := (t₀ b.1).2.2; omega)) F, true F⟩).2 fun _ => trivial
  refine ⟨fun a p how b le => (k.right_open b (k.until le)).trans ?_, fun done => ⟨⟨fun g => ?_, fun a _ => ?_⟩, fun a => ?_⟩⟩
  · cases p with
    | opens o => rw [(same a ((k.opens_pos o).1.trans le)).1]; rfl
    | image n => rw [(same a (by change D.times.seed + 1 ≤ _ at le; omega)).1]; rfl
    | cube l => exact Eq.refl (D.toQ (ξ.drawn l ^ 3))
    | diff j => exact Eq.refl (D.toQ (c.δ j))
    | seed i n => exact Eq.refl (Lines.bit (c.X.rho i) n)
    | _ => exact Eq.refl 0
  · refine (ties ..).2 fun b _ u d => (Scene.lack_inside (c := c) d).symm.trans ?_
    exact (if_pos u).symm.trans ((k.gap done b).symm.trans
      (congrFun (g ⟨y.dealer b.2.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, b, u, rfl⟩⟩) _))
  · funext ⟨_, b, rfl⟩
    refine (k.gap done b).trans ?_
    split_ifs with u
    · by_cases d : y.dealer b.2.2 ∈ D.base.plus.1
      · exact (Scene.lack_inside (c := c) d).trans ((ties ..).1 a b ((t₀ _).2.1.trans (t₅.trans done)) u d)
      · exact Scene.lack_outside (c := c) d
    · rfl
  · have done' : D.times.depth ≤ r := done
    obtain ⟨opened, key⟩ := same a (by omega)
    have d : D.decode ((flat y).pub run) = seen D c.X.opened (D.times.depth + 1) := (decode_pub ..).trans (k.decode_run done)
    refine ⟨(k.tests done).trans (iff_of_eq (congrArg (·.toEarly.Full) opened)), fun s hs => ⟨?_, ?_, fun s' o u b => ?_⟩⟩
    · exact (congrArg (·.rho) d).trans (seen_rho c.X (by omega))
    · show some ((D.decode _).t.getD 0) = _
      rw [d, seen_t c.X (by omega), opened, Run.opened, Option.mem_def.1 hs]
      rfl
    · obtain ⟨w, b', rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 b).2
      exact k.outputs done (key.trans hs) s' o.1 o.2 b'
end ExactSeeds.SlotBatch.Prep.Proof
