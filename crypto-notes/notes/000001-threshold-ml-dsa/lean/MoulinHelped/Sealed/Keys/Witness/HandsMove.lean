import MoulinHelped.Sealed.Keys.Witness.HandsMake
import MoulinHelped.Witness.Runs.MoreHandAll
/-! # The steps of a resharing whose streams are 0 -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority
open MoulinHelped.Sessions (types Memory Batch send)
open MoulinHelped.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinHelped.Witness (sent0 listH heldH restH moreH handKept handQ late_pure_bind EveryL Served)
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {d p : ℕ} {c : Config (layered W)} {x : Dig × (Party G → Said G)} {th rid : Dig}
  {i : Party G} {t : Task G} {M : Task G → Dig → Prop}

theorem joint_blank (s sp) : joint t s sp (fun _ => {}) = {} :=
  congrArg₂ (fun s l => ({ sum := s, list := l } : Broadcast G)) sum_const_zero (funext fun _ => ite_self _)
theorem marked_blank : marked [] ({} : Broadcast G) = {} := rfl
/-- A round of all parties of a resharing in which nobody stores. -/
theorem round_all (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) {S key ρ} (ht : t = .reshare S key ρ) (hM : M t rid)
    (hd : d < 5) {P P' : Party G → Memory G → Prop} {v b b' E E' R Z} (h : Now o dec p t rid d M P v b E R Z c x)
    (step : ∀ i ∈ everyone t, ∀ m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid x.1 th') (replied i t m (v i) rid 0 (joint t (everyone t) false b) (handedTo t false b i) fun j => tagsAt (inner o) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧ m'.batch.isSome ∧ Narrow (b' i) ∧ P' i m') (out : ∀ j ∉ everyone t, b' j = {} ∧ E' j = ∅) :
    ∃ x' c', ran o (roundOn W dec p t false x) c = (x', c') ∧ Now o dec p t rid (d + 1) M P' v b' E' R (fun _ => none) c' x' := by
  have tg (k) (hk : k < 6) : tagging t k = everyone t := by subst ht; exact if_neg (by omega)
  obtain ⟨x', c', e, h'⟩ := round_on (z := fun _ => none) f hW hw (fun _ _ _ e => nomatch ht.symm.trans e) hM (tg _ (by omega)) (tg _ (by omega))
    (fun _ u => hd.ne u.2.2) h false step fun j m => ⟨(out j m).1, (out j m).2, rfl⟩
  exact ⟨x', c', e, h'.mono (fun _ _ _ => id) rfl rfl (funext fun _ => List.append_nil _) rfl⟩
theorem slim_blank : Narrow ({} : Message G) := narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _
/-- Before the commit point party j has streams 0 and has sent s. -/
def Bare (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (n : ℕ) (j : Party G) (m : Memory G) : Prop :=
  ∃ a : Batch G, m = { batch := some a } ∧ a.party = j ∧ a.transcript.past.length = n ∧ a.own = ⟨fun _ => (0, 0), 0, 0⟩ ∧ On a s k
theorem bare_step {s k m v n} {E : Party G → Finset (Party G)} (hs : t.slots = 0) (h : Bare s k n i m) (sp : s.spread = false) (blank : s.body ⟨fun _ => (0, 0), 0, 0⟩ = {})
    (ok : ∀ j ∈ s.echo, j ∈ E j) : ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.past.length = n + 1 ∧ a'.own = ⟨fun _ => (0, 0), 0, 0⟩ ∧ ∀ th',
      let z := eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m v rid 0 (joint t (everyone t) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 th E (fun _ => {}) j i)
      (∀ s' k', k {} 0 = .send s' k' → let q := eval (needsAt (inner o) i (bare G i) rid th th') (send t false a' (.send s' k'))
        z = (q.1, { batch := some q.2 }, none)) ∧
      ∀ κ, k {} 0 = .done κ → z = eval (needsAt (inner o) i (bare G i) rid th th') (entered i t m v rid 0 a' κ) := by
  obtain ⟨a, e, hi, len, ow, hon⟩ := h
  rw [joint_blank]
  exact ⟨by simp [Proc.waits, e, hon.1], ⟨a.party, ⟨t, {} :: a.transcript.past⟩, ⟨fun _ => (0, 0), 0, 0⟩, a.log, none, a.result⟩, hi, congrArg (· + 1) len, rfl, fun th' =>
    early_step (y := {}) (handed := 0) (b := fun _ => {}) e hi hon sp (by rw [ow, blank]) rfl (fun j m => ⟨ok j m, rfl⟩)
      (by rw [ow]; exact congrArg (PartyState.mk _ · _) (by rw [Task.hands_plain hs, ite_self]))⟩
/-- The first three messages of a resharing. -/
theorem hand_opens (hne : t.receivers ≠ ∅) (j) : ∃ K₀ k₁ k₂, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } k₁ ∧
    k₁ {} 0 = .send { echo := everyone t, step := .commit } k₂ ∧ k₂ {} 0 = .done (handKept t) := by
  simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
/-- The steps of a new party after its message of round 4. -/
theorem hand_steps (key ρ no j) (hj : j ∈ t.receivers) {k₀} (e : ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) = .send (sent0 t ρ j) k₀)
    (y : Broadcast G) (l) : let x := heldH y.sum; let s := restH y.sum; let F := fit G.point t.testers (t.degree true)
    ∃ k₁, k₀ y l = .send (listH t j 2 key.keyNo x s (entryCoin 7)) k₁ ∧ ∀ y₁ l₁ c₁, F l₁ = some c₁ →
    ∃ k₂, k₁ y₁ l₁ = .send (listH t j 3 key.keyNo x s (entryKey x moreH (wide (c₁ 0)))) k₂ ∧ ∀ y₂ l₂ c₂, F l₂ = some c₂ →
    ∃ k₃, k₂ y₂ l₂ = .send (listH t j 4 key.keyNo x s (entryGap x s (wide (c₁ 0)) (c₂ 0))) k₃ ∧ ∀ y₃ l₃ c₃, F l₃ = some c₃ →
    ∃ k₄, k₃ y₃ l₃ = .send (listH t j 5 key.keyNo x s (entryTest s (wide (c₃ 0)))) k₄ ∧ ∀ y₄ l₄ c₄, F l₄ = some c₄ → wide (c₄ 0) = 0 →
    ∃ k₅, k₄ y₄ l₄ = .ask (.store { key with runNo := no, committee := ρ } x) fun _ => .send { echo := t.receivers } k₅ := by
  intro x s F
  simp only [resharing, exchange, PartySteps.bind_eq, PartySteps.bind, Functor.map] at e
  obtain ⟨-, rfl⟩ := PartySteps.send.inj e
  simp only [require, if_pos hj, tested_eq, testedKey, testedGap, testedTest, tagList, listing, exchange, storing, MoulinHelped.ask, fitted, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind]
  refine ⟨_, rfl, fun _ _ c₁ h₁ => ?_⟩
  simp only [F] at h₁; simp only [h₁, Option.elim, PartySteps.bind, late_pure_bind]
  refine ⟨_, rfl, fun _ _ c₂ h₂ => ?_⟩
  simp only [F] at h₂; simp only [h₂, Option.elim, PartySteps.bind, late_pure_bind]
  refine ⟨_, rfl, fun _ _ c₃ h₃ => ?_⟩
  simp only [F] at h₃; simp only [h₃, Option.elim, PartySteps.bind, late_pure_bind]
  refine ⟨_, rfl, fun _ _ c₄ h₄ hz => ?_⟩
  simp only [F] at h₄; simp only [h₄, hz, if_true, Option.elim, PartySteps.bind, late_pure_bind]
  exact ⟨_, rfl⟩
/-- An old party has taken n replies and has sent b with no tags. -/
def Idle (n : ℕ) (b : Message G) (j : Party G) (m : Memory G) : Prop := ∃ a s k, m.batch.isSome ∧ m.phases 0 = some a ∧ a.party = j ∧
  a.transcript.past.length = n ∧ On a s k ∧ s.echo = ∅ ∧ s.spread = false ∧ b = s.body a.own
theorem idle_inner (hd : Departs i t) {n m v y handed} {b b' : Party G → Message G} {E E' : Party G → Finset (Party G)} (h : Idle n (b i) i m) (hn : n ≤ 4)
    (own : y.list i = (b i).entry i) (hE : E' i = ∅) (hb : b' i = {}) :
    ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th', eval (needsAt (inner o) i (bare G i) rid th th')
      (replied i t m v rid 0 y handed fun j => tagsAt (inner o) 0 th E b j i) = ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧
      m'.batch.isSome ∧ Narrow (b' i) ∧ Idle (n + 1) (b' i) i m' := by
  obtain ⟨a, s, k, ok, hp, hi, len, hon, ec, sp, bd⟩ := h
  refine ⟨by simp [Proc.waits, hp, hon.1], { m with phases := update m.phases 0 (some ⟨a.party, ⟨t, y :: a.transcript.past⟩, a.own,
    ({}, {}) :: a.log, some fun _ _ => .fail, a.result⟩) }, fun th' => ?_, ok, hb ▸ slim_blank, _, {}, _, ok, put_at .., hi, congrArg (· + 1) len, ⟨rfl, rfl⟩, rfl, rfl, hb⟩
  simp only [replied, hp]
  rw [Hop.eval_bind, Sealed.Seen.heard keyed_bare true hi hon (l := y.list) (by rw [sp]; rfl) bd own (by rw [ec]; nofun)]
  dsimp only
  rw [if_pos hd, lingers, if_pos (len ▸ hn)]
  exact eval_onward (P := fun _ => True) (s := {}) (k := fun _ _ => .fail) { a with transcript := ⟨t, y :: a.transcript.past⟩, wait := none }
    ⟨trivial, fun _ _ => trivial⟩ rfl hi hE hb
/-- A round of process p among the new parties, in which nobody stores. -/
theorem pass_new (aux : List ℕ) (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid)
    (tg : t.receivers = tagging t (d + 1)) (sub : t.receivers ⊆ tagging t d) {w b b' E E'} (car : Carry o dec (tagging t d) th d w b (tagsAt (inner o) 0 th E b))
    {P P' : Party G → Memory G → Prop} {a : Party G → Seat G}
    (ha : ∀ i ∈ t.receivers, (c.state i).2.procs p = some (a i) ∧ Stand t rid th d (a i).proc ∧ P i (a i).proc.memory ∧ (a i).proc.age = d)
    (step : ∀ i ∈ t.receivers, ∀ m v, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid th th') (replied i t m v rid 0 (marked aux (joint t (tagging t d) false b)) (handedTo t false b i) fun j => tagsAt (inner o) 0 th E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧ m'.batch.isSome ∧ Narrow (b' i) ∧ P' i m') (out : ∀ j ∉ t.receivers, b' j = {} ∧ E' j = ∅) :
    ∃ z w' c', ∃ a' : Party G → Seat G, ran o (replyOn W dec t (tagging t d) false (th, w) aux) c = (z, c) ∧ ran o (toEach W t.receivers fun i => .give p (z.2 i)) c = (w', c') ∧
      Tidy M c' ∧ Carry o dec (tagging t (d + 1)) z.1 (d + 1) w' b' (tagsAt (inner o) 0 z.1 E' b') ∧
      (∀ i ∈ t.receivers, (c'.state i).2.procs p = some (a' i) ∧ Stand t rid z.1 (d + 1) (a' i).proc ∧ P' i (a' i).proc.memory ∧ (a' i).proc.age = d + 1) ∧
      (∀ i, (c'.state i).2.records = (c.state i).2.records ∧ ∀ q ≠ p, (c'.state i).2.procs q = (c.state i).2.procs q) ∧
      ∀ i r, ages c'.log i r = (if i ∈ t.receivers ∧ rid = r then [d] else []) ++ ages c.log i r := by
  obtain ⟨sum, list, hl, hsum, r₁⟩ := reply_marked car t false c aux
  have : Nonempty (Memory G) := ⟨{}⟩
  choose! wt m e hb slim pm using fun i u => step i u _ (a i).share (ha i u).2.2.1
  obtain ⟨w', c', a', zz, r₂, tidy, car', went, -, fin⟩ := answers (p := p) (s' := t.receivers) (b' := b') (z := fun _ => none) (m := m) (y' := tagsAt (inner o) 0 _ E' b') f hW hw h nb hM
    (fun i u => ⟨(ha i u).1, (ha i u).2.1, wt i u⟩) hl (fun i u => hsum i (sub u)) rfl (fun i u => ⟨e i u _, hb i u, slim i u⟩)
    fun j u => ⟨(out j u).1, if_neg (by rw [(out j u).2]; exact notMem_empty _)⟩
  refine ⟨_, w', c', a', r₁, r₂, tidy, tg ▸ car' tg, fun i u => ⟨by rw [went.desk, if_pos u]; exact update_self .., (fin i u).2.2.2.2.2.2 fun v => v.2.1 u,
    (fin i u).2.2.2.2.1 ▸ pm i u, by rw [(fin i u).2.2.2.2.2.1, (ha i u).2.2.2]⟩, fun i => ?_, fun i r => ?_⟩
  · rw [went.desk]; split_ifs with u
    · rw [show zz i = none from Option.map_eq_none_iff.1 (fin i u).2.2.1]
      exact ⟨List.append_nil _, fun q v => update_of_ne v ..⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  · rw [went.ages]
    by_cases u : i ∈ t.receivers
    · rw [if_pos u, adds, (fin i u).1, (ha i u).2.2.2]; by_cases v : rid = r <;> simp [u, v, Option.filter]
    · simp [u]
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
end MoulinHelped.Sealed.Keys.Seen
