import MoulinMajority.Sealed.Keys.Witness.HandsMake
import MoulinMajority.Witness.Runs.MoreHandAll
/-! # The steps of a resharing whose streams are 0 -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Sessions (types Memory Batch send)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent put_at)
open MoulinMajority.Witness (sent0 sent1 sent2 handKept handQ keyLate_pure)
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {d p : ℕ} {c : Config (layered W)} {x : Dig × (Party G → Said G)} {th rid : Dig}
  {i : Party G} {t : Task G} {M : Task G → Dig → Prop}

theorem joint_blank (s sp) : joint t s sp (fun _ => {}) = {} :=
  congrArg₂ (fun s l => ({ sum := s, list := l } : Broadcast G)) sum_const_zero (funext fun _ => ite_self _)
/-- A round of all machines in which nobody stores. -/
theorem round_all (f : Flat o) (hW : Undoes W dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) {S key ρ} (ht : t = .reshare S key ρ) (all : everyone t = univ) (hM : M t rid)
    (hd : d < 5) {P P' : Party G → Memory G → Prop} {v b b' E E' R Z} (h : Now o dec p t rid d M P v b E R Z c x)
    (step : ∀ i m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid x.1 th') (replied i t m (v i) rid 0 (joint t (everyone t) false b) (handedTo t false b i) fun j => tagsAt (inner o) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧ m'.batch.isSome ∧ Slim (b' i) ∧ P' i m') :
    ∃ x' c', ran o (roundOn W dec p t false x) c = (x', c') ∧ Now o dec p t rid (d + 1) M P' v b' E' R (fun _ => none) c' x' := by
  have tg (k) (hk : k < 6) : tagging t k = everyone t := by subst ht; exact if_neg (by omega)
  obtain ⟨x', c', e, h'⟩ := round_on (z := fun _ => none) f hW hw (fun _ _ _ e => nomatch ht.symm.trans e) hM (tg _ (by omega)) (tg _ (by omega))
    (fun _ u => hd.ne u.2.2) h false (fun i _ => step i) fun j m => (m (all ▸ mem_univ j)).elim
  exact ⟨x', c', e, h'.mono (fun _ _ _ => id) rfl rfl (funext fun _ => List.append_nil _) rfl⟩
theorem slim_blank : Slim ({} : Message G) := slim_of (ends_zero _) (ends_zero _) fun _ => ends_zero _
/-- Before the commit point party j has streams 0 and has sent s. -/
def Bare (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (j : Party G) (m : Memory G) : Prop :=
  ∃ a : Batch G, m = { batch := some a } ∧ a.party = j ∧ a.own = ⟨fun _ => (0, 0), 0, 0⟩ ∧ On a s k
theorem bare_step {s k m v} {E : Party G → Finset (Party G)} (hs : t.slots = 0) (h : Bare s k i m) (sp : s.spread = false) (blank : s.body ⟨fun _ => (0, 0), 0, 0⟩ = {})
    (ok : ∀ j ∈ s.echo, j ∈ E j) : ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧
    ∃ a' : Batch G, a'.party = i ∧ a'.own = ⟨fun _ => (0, 0), 0, 0⟩ ∧ ∀ th',
      let z := eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m v rid 0 (joint t (everyone t) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 th E (fun _ => {}) j i)
      (∀ s' k', k {} 0 = .send s' k' → let q := eval (needsAt (inner o) i (bare G i) rid th th') (send t false a' (.send s' k'))
        z = (q.1, { batch := some q.2 }, none)) ∧
      ∀ κ, k {} 0 = .done κ → z = eval (needsAt (inner o) i (bare G i) rid th th') (entered i t m v rid 0 a' κ) := by
  obtain ⟨a, e, hi, ow, hon⟩ := h
  rw [joint_blank]
  exact ⟨by simp [Proc.waits, e, hon.1], ⟨a.party, ⟨t, {} :: a.transcript.past⟩, ⟨fun _ => (0, 0), 0, 0⟩, a.log, none, a.result⟩, hi, rfl, fun th' =>
    early_step (y := {}) (handed := 0) (b := fun _ => {}) e hi hon sp (by rw [ow, blank]) rfl (fun j m => ⟨ok j m, rfl⟩)
      (by rw [ow]; exact congrArg (PartyState.mk _ · _) (by rw [Task.hands_plain hs, ite_self]))⟩
/-- The first three messages of a resharing. -/
theorem hand_opens (hne : t.receivers ≠ ∅) (j) : ∃ K₀ k₁ k₂, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } k₁ ∧
    k₁ {} 0 = .send { echo := everyone t, step := .commit } k₂ ∧ k₂ {} 0 = .done (handKept t) := by
  simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
/-- The steps after the commit point, on the reply y to round 4 and empty replies after it. -/
theorem hand_steps (key ρ no j) (y : Broadcast G) (l) {c₁ cy : ℕ → Vals} (h₁ : fit G.point t.parties t.f 0 = some c₁) (hy : fit G.point t.receivers (G.f ρ) 0 = some cy)
    (chk : ResharingField.wide (c₁ 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c₁ 0)) y.sum)) :
    ∃ k₀, ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) = .send (sent0 t j) k₀ ∧ ∃ k₁, k₀ y l = .send (sent1 t j) k₁ ∧
      ∃ k₂, k₁ {} 0 = .send (sent2 t j (ResharingField.wide (c₁ 0))) k₂ ∧ (j ∈ t.receivers → ∃ k₃, k₂ {} 0 =
        .ask (.store { key with runNo := no, committee := ρ } fun o => cut (2944, 1280) (o .keyMask + y.sum)) fun _ => .send { echo := t.receivers } k₃) := by
  simp only [resharing, listing, storing, exchange, fitted, require, MoulinMajority.ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp]
  refine ⟨_, rfl, _, rfl, ?_⟩
  simp only [h₁, Option.elim, PartySteps.bind, keyLate_pure]
  refine ⟨_, rfl, fun hj => ?_⟩
  simp only [h₁, hy, hj, chk, if_true, Option.elim, PartySteps.bind, keyLate_pure]
  exact ⟨_, rfl⟩
/-- At the commit point an old party holds its share and zeros, and a new party holds zeros. -/
theorem entered_zero {S key ρ m v} {a : Batch G} (ow : a.own = ⟨fun _ => (0, 0), 0, 0⟩) : entered i (.reshare S key ρ) m v rid 0 a (handKept (.reshare S key ρ)) =
    onward (.reshare S key ρ) { m with batch := some a } ⟨i, a.transcript, fun x => if i ∈ S ∧ x = .key then v else 0, [], none, none⟩ (handQ S key ρ i (code rid)) := by
  unfold entered; dsimp only
  refine congrArg (fun o => onward _ _ ⟨i, _, o, [], none, none⟩ _) (funext fun x => ?_)
  have hp b := Witness.points_zeroK (.reshare S key ρ : Task G) (Task.reshare S key ρ).plan i ⟨fun _ => (0, 0), 0, 0⟩ rfl (fun _ _ => rfl) b
  have hc := Witness.curve_zeroK (.reshare S key ρ : Task G) i ⟨fun _ => (0, 0), 0, 0⟩ rfl true 0
  simp only [ow, handKept, hp, hc, Witness.outputs_zero, Witness.padOver_zeroK, Pi.add_apply]
  by_cases hj : i ∈ S <;> cases x <;> simp [hj, Witness.cut_zero', Witness.skip_zero']
theorem look_up {l : List (Record G)} {key v} (all : ∀ y ∈ l.map fun z => (z.1, z.2.1), y.2 = v) (m : key ∈ (l.map fun z => (z.1, z.2.1)).map (·.1)) :
    ∃ κ, l.lookup key = some (v, κ) := by
  rw [List.map_map] at m
  obtain ⟨y, m, e⟩ := List.mem_map.1 m
  obtain ⟨z, e'⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨y, m, by simp [show y.1 = key from e]⟩ : (l.lookup key).isSome)
  exact ⟨z.2, e'.trans (congrArg (fun x => some (x, z.2)) (all _ (List.mem_map.2 ⟨_, lookup_mem e', rfl⟩)))⟩
end MoulinMajority.Sealed.Keys.Seen
