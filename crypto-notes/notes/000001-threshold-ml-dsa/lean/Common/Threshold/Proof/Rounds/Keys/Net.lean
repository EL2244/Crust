import Common.Threshold.Proof.Rounds.Keys.Step
/-! # The toy of keys: what holds of the machines and the channels in each run of the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}

variable (Φ) in
/-- The ways in which a step changes a store. -/
inductive Effect (i : Fin N) (run : ℕ) (s : Store F G N) : Command (types F G N) ⊕ In G N → Result F G N → Prop
  | same (x o) : Effect i run s x ((o, []), s, [])
  | job {y o l} (planned : (plan y).isSome) (shares : ∀ m ∈ l, ∃ r v, m.2 = .share r v) :
      Effect i run s (.inl y) ((o, []), { s with job := update s.job run (some y) }, l)
  | sign {r o d} : Effect i run s (.inl (.sign r))
      ((o, []), { s with job := update s.job run (some (.sign r)), nonce := update s.nonce run d }, [])
  | accept {y D c k C C' z} (job : s.job run = some y) (planned : plan y = some (D, c, k)) (mem : i ∈ c.parties)
      (new : s.view run = none) (key : ∀ X ∈ k, C 0 = X) (fits : z • Φ.b = valueAt c.T C (Φ.point i)) :
      Effect i run s (.inr (.deals C')) ((.ok, []), { s with view := update s.view run (some C), value := update s.value run (some z) },
        c.parties.toList.map fun j => (j, .echo run C))
  | finish {y D c k C z} (job : s.job run = some y) (planned : plan y = some (D, c, k)) (view : s.view run = some C)
      (value : s.value run = some z) (echoes : ∀ d ∈ c.parties, (d, .echo run C) ∈ s.inbox) :
      Effect i run s (.inr .finish) ((.ok, [.key (C 0), .token run]), { s with held := update s.held run (some ⟨C 0, c⟩) },
        D.toList.map fun j => (j, .receipt y))
  | erase {h c v} (job : s.job run = some (.reshare h c v)) (held : s.held v.1 = some h)
      (receipts : 0 < c.T ∧ c.T ≤ #{d ∈ c.parties | (d, .receipt (.reshare h c v)) ∈ s.inbox}) :
      Effect i run s (.inr .erase) ((.ok, [.erased h]), s.erase v.1, [])
  | answer {R o} : Effect i run s (.inr (.challenge R)) ((o, [.release ()]), { s with nonce := update s.nonce run none }, [])
theorem effect (i : Fin N) (run x a e) (s : Store F G N) : Effect Φ i run s x (react Φ .none i run x a e s) := by
  have deal : ∀ (c : Committee (types F G N)) (a : ℕ → F), ∀ m ∈ c.parties.toList.map fun j =>
      ((j, .share run (valueAt c.T a (Φ.point j))) : Fin N × Letter F G N), ∃ r v, m.2 = .share r v := by
    intro c a m hm
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm; exact ⟨_, _, rfl⟩
  unfold react
  split
  · exact .job rfl (deal _ _)
  · simp only [reduceCtorEq, if_false]
    split_ifs <;> try split
    all_goals first | exact .job rfl (deal _ _) | exact .job (l := []) rfl nofun
  · split
    exacts [.sign, .same _ _]
  · split <;> exact .same _ _
  · rename_i C y hy
    split
    · rename_i D c k hp
      dsimp only
      split_ifs with h h'
      · exact .same _ _
      · exact .same _ _
      · push Not at h h'
        refine .accept hy hp h.1 (by simpa using h.2.1) h.2.2 ?_
        rw [Finset.sum_smul, valueAt_sum]
        exact sum_congr rfl fun d hd => (epsilon_spec (h' d hd)).2
    · exact .same _ _
  · rename_i y hy
    split
    · rename_i D c k C z hp hv hz
      simp only [reduceCtorEq, if_false]
      split_ifs with h
      · exact .same _ _
      · push Not at h
        exact .finish hy hp hv hz h
    · exact .same _ _
  · rename_i h c v hy
    simp only [reduceCtorEq, or_false]
    split_ifs with h₁ h₂
    exacts [.same _ _, .erase hy (not_not.1 h₁) h₂, .same _ _, .same _ _]
  · split
    · split_ifs
      exacts [.answer, .same _ _]
    · exact .same _ _
  · exact .same _ _

abbrev State (Φ : Setting F G N) := Config (scheme Φ .none)
variable (c : State Φ)
/-- The message from `d` has been delivered to `j`, or `j` has read it. -/
def Arrived (d j : Fin N) (m : Letter F G N) : Prop := (d, j, m) ∈ c.shared.2 ∨ (d, m) ∈ (c.state j).inbox
/-- It is in flight, or has arrived. -/
def Around (d j : Fin N) (m : Letter F G N) : Prop := (d, j, m) ∈ c.shared.1 ∨ Arrived c d j m
/-- The party noted that it erased its share of `h`, in a resharing of `h` whose run meets `P` and in which enough takers
took the key. -/
def Erased (w : Log (scheme Φ .none)) (P : ℕ → Prop) (i : Fin N) (h : Holding (types F G N)) : Prop :=
  ∃ run new a, P run ∧ w.Started i run (.reshare h new a) ∧ w.Noted i run (.erased h) ∧ (i ∈ h.com.parties ∧ 0 < new.T) ∧
    new.T ≤ #{d ∈ new.parties | w.Clean d → Got w ⟨h.key, new⟩ d fun _ _ y => y = .reshare h new a}
/-- What holds of the store of an honest machine. -/
structure Sound (i : Fin N) : Prop where
  job : ∀ run y, (c.state i).job run = some y → c.log.Started i run y
  view : ∀ run C, (c.state i).view run = some C → ∃ y D a k, (c.state i).job run = some y ∧ plan y = some (D, a, k) ∧
    i ∈ a.parties ∧ (∀ X ∈ k, C 0 = X) ∧ ∀ z, (c.state i).value run = some z → z • Φ.b = valueAt a.T C (Φ.point i)
  value : ∀ run z, (c.state i).value run = some z → ∃ C, (c.state i).view run = some C
  held : ∀ run h, (c.state i).held run = some h → ∃ y D k C z, (c.state i).job run = some y ∧ plan y = some (D, h.com, k) ∧
    (c.state i).view run = some C ∧ C 0 = h.key ∧ (c.state i).value run = some z ∧ 
    (c.log.Noted i run (.key h.key) ∧ c.log.Noted i run (.token run)) ∧ ∀ d ∈ h.com.parties, (d, .echo run C) ∈ (c.state i).inbox
  key : ∀ run X, c.log.Noted i run (.key X) → ∃ y D a k, (c.state i).job run = some y ∧ plan y = some (D, a, k) ∧
    ((c.state i).held run = some ⟨X, a⟩ ∨ Erased c.log (fun _ => True) i ⟨X, a⟩)
  token : ∀ run x, c.log.Noted i run (.token x) → x = run
  echo : ∀ j run C, Around c i j (.echo run C) → (c.state i).view run = some C
  receipt : ∀ j h a v, Around c i j (.receipt (.reshare h a v)) → Got c.log ⟨h.key, a⟩ i fun _ _ y => y = .reshare h a v
/-- What holds in each state of the game. -/
structure Net : Prop where
  sound : ∀ i, ¬ c.log.Corrupt i → Sound c i
  once : ∀ i run y y', c.log.Started i run y → c.log.Started i run y' → y = y'
variable {c}
/-- A party that holds a share is a member of the committee. -/
theorem Sound.member {i run h} (S : Sound c i) (q : (c.state i).held run = some h) : i ∈ h.com.parties := by
  obtain ⟨_, _, _, _, _, r₁, r₂, r₃, -⟩ := S.held _ _ q
  obtain ⟨_, _, _, _, t₁, t₂, t₃, -⟩ := S.view _ _ r₃
  obtain rfl := Option.some.inj (r₁.symm.trans t₁)
  obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using r₂.symm.trans t₂
  exact t₃
theorem noted_step {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (pub : τ.Pub) (l : List (Event S)) (j k x o n i run y) :
    (Log.mk pub (.step j k x o n :: l)).Noted i run y ↔ (j = i ∧ k = run ∧ y ∈ n) ∨ (Log.mk pub l).Noted i run y := by
  simp only [Log.Noted, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨x', o', n', ⟨rfl, rfl, -, -, rfl⟩ | h, hy⟩
    · exact .inl ⟨rfl, rfl, hy⟩
    · exact .inr ⟨x', o', n', h, hy⟩
  · rintro (⟨rfl, rfl, hy⟩ | ⟨x', o', n', h, hy⟩)
    · exact ⟨x, o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hy⟩
    · exact ⟨x', o', n', .inr h, hy⟩
theorem noted_suffix {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {w w' : Log S} (h : w.events <:+ w'.events) {i run y}
    (n : w.Noted i run y) : w'.Noted i run y := by
  obtain ⟨x, o, l, a, b⟩ := n; exact ⟨x, o, l, h.subset a, b⟩
theorem started_suffix' {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {w w' : Log S} (h : w.events <:+ w'.events) {i run y}
    (n : w.Started i run y) : w'.Started i run y := by
  obtain ⟨o, l, a⟩ := n; exact ⟨o, l, h.subset a⟩
theorem got_suffix {w w' : Log (scheme Φ .none)} (h : w.events <:+ w'.events) {x d} {P P' : Fin N → ℕ → Command (types F G N) → Prop}
    (e : Got w x d P) (hP : ∀ i r y, P i r y → P' i r y) : Got w' x d P' := by
  obtain ⟨i, a, r, y, b, s, t, p⟩ := e; exact ⟨i, a, r, y, b, started_suffix' h s, noted_suffix h t, hP _ _ _ p⟩
theorem Erased.suffix {w w' : Log (scheme Φ .none)} (h : w.events <:+ w'.events) {P P' : ℕ → Prop} {i x} (e : Erased w P i x)
    (hP : ∀ r, P r → P' r) : Erased w' P' i x := by
  obtain ⟨r, n, a, p, s, t, o, u⟩ := e
  exact ⟨r, n, a, hP r p, started_suffix' h s, noted_suffix h t, o, u.trans (card_le_card (monotone_filter_right _ fun d _ q cl =>
    got_suffix h (q ((clean_iff _ _).2 fun z => (clean_iff _ _).1 cl (h.subset z))) fun _ _ _ => id))⟩

section
variable {i : Fin N} {run : ℕ} {x : Command (types F G N) ⊕ In G N} {y : Result F G N}
theorem stepped_self : (stepped c i run x y).state i = y.2.1 := afterStep_self ..
theorem stepped_ne {j} (h : j ≠ i) : (stepped c i run x y).state j = c.state j := afterStep_ne _ h ..
theorem stepped_suffix : c.log.events <:+ (stepped c i run x y).log.events := List.suffix_cons _ _
theorem stepped_started {j r t} : (stepped c i run x y).log.Started j r t ↔ (i = j ∧ run = r ∧ x = .inl t) ∨ c.log.Started j r t :=
  started_step ..
theorem stepped_noted {j r t} : (stepped c i run x y).log.Noted j r t ↔ (i = j ∧ run = r ∧ t ∈ y.1.2) ∨ c.log.Noted j r t :=
  noted_step ..
theorem stepped_corrupt {j} : (stepped c i run x y).log.Corrupt j ↔ c.log.Corrupt j := corrupt_step ..
/-- The store with the delivered messages read. -/
abbrev reading (c : State Φ) (i : Fin N) : Store F G N := { c.state i with inbox := (c.state i).inbox ++ arrived c.shared.2 i }
theorem Effect.inbox {s} (e : Effect Φ i run s x y) : y.2.1.inbox = s.inbox := by cases e <;> rfl
theorem mem_reading {d m} : (d, m) ∈ (reading c i).inbox ↔ Arrived c d i m := by
  simp only [List.mem_append, mem_arrived, Arrived, or_comm]
theorem stepped_arrived (e : Effect Φ i run (reading c i) x y) {d j m} : Arrived (stepped c i run x y) d j m ↔ Arrived c d j m := by
  by_cases h : j = i
  · subst h
    rw [← mem_reading (c := c), ← e.inbox, Arrived, stepped_self]
    exact or_iff_right fun q => (mem_others.1 q).2 rfl
  · rw [Arrived, Arrived, stepped_ne h]
    exact or_congr_left (mem_others.trans (and_iff_left h))
theorem stepped_around (e : Effect Φ i run (reading c i) x y) {d j m} :
    Around (stepped c i run x y) d j m ↔ Around c d j m ∨ d = i ∧ (j, m) ∈ y.2.2 := by
  rw [Around, Around, stepped_arrived e]
  show (d, j, m) ∈ c.shared.1 ++ _ ∨ _ ↔ _
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ((h | ⟨m', a, rfl, rfl⟩) | h)
    exacts [.inl (.inl h), .inr ⟨rfl, a⟩, .inl (.inr h)]
  · rintro ((h | h) | ⟨rfl, a⟩)
    exacts [.inl (.inl h), .inr h, .inl (.inr ⟨_, a, rfl, rfl⟩)]
/-- What a step leaves as it was, at any run. -/
theorem Effect.keeps {s} (e : Effect Φ i run s x y) (fresh : x.isLeft → s.job run = none) (r : ℕ) :
    (∀ t, s.job r = some t → y.2.1.job r = some t) ∧ (∀ C, s.view r = some C → y.2.1.view r = some C) ∧
    (r ≠ run → y.2.1.job r = s.job r ∧ y.2.1.view r = s.view r ∧ y.2.1.nonce r = s.nonce r) := by
  by_cases h : r = run
  · subst h
    cases e <;> simp_all [Store.erase]
  · cases e <;> simp [Store.erase, update_of_ne h]
theorem Effect.value {s} (e : Effect Φ i run s x y) (r : ℕ) : y.2.1.value r = s.value r ∨ y.2.1.value r = none ∨
    r = run ∧ s.view run = none ∧ (y.2.1.view run).isSome := by
  cases e with
  | accept _ _ _ new => by_cases h : r = run <;> simp [h, new]
  | @erase h c v => by_cases h : r = v.1 <;> simp [Store.erase, h]
  | _ => exact .inl rfl
theorem Net.step (h : Net c) (hi : ¬ c.log.Corrupt i) (fresh : x.isLeft → ∀ t, ¬ c.log.Started i run t)
    (e : Effect Φ i run (reading c i) x y) : Net (stepped c i run x y) := by
  have S := h.sound i hi
  have nojob : x.isLeft → (c.state i).job run = none := fun l => by
    cases q : (c.state i).job run with
    | none => rfl
    | some t => exact absurd (S.job _ _ q) (fresh l t)
  have K := e.keeps nojob
  have st {j r t} : c.log.Started j r t → (stepped c i run x y).log.Started j r t := started_suffix' stepped_suffix
  have nt {j r t} : c.log.Noted j r t → (stepped c i run x y).log.Noted j r t := noted_suffix stepped_suffix
  have er {j t} : Erased c.log (fun _ => True) j t → Erased (stepped c i run x y).log (fun _ => True) j t :=
    fun q => q.suffix stepped_suffix fun _ => id
  have nw {t} : t ∈ y.1.2 → (stepped c i run x y).log.Noted i run t := fun q => stepped_noted.2 (.inl ⟨rfl, rfl, q⟩)
  have sw {t} : x = .inl t → (stepped c i run x y).log.Started i run t := fun q => stepped_started.2 (.inl ⟨rfl, rfl, q⟩)
  refine ⟨fun j hj => ?_, fun j r t t' a b => ?_⟩
  · have T := h.sound j (mt stepped_corrupt.2 hj)
    by_cases hji : j = i
    · subst hji
      have inb : ∀ m ∈ (c.state j).inbox, m ∈ (reading c j).inbox := fun m => List.mem_append_left _
      refine ⟨fun r t q => ?_, fun r C q => ?_, fun r z q => ?_, fun r t q => ?_, fun r X q => ?_, fun r X q => ?_,
        fun d r C q => ?_, fun d h' a v q => ?_⟩
      · rw [stepped_self] at q
        by_cases old : (c.state j).job r = some t
        · exact st (S.job _ _ old)
        · by_cases hr : r = run
          · subst hr
            cases e with
            | job | sign => exact sw (by simp only [update_self, Option.some.injEq] at q; rw [q])
            | _ => exact absurd q old
          · exact absurd ((K r).2.2 hr).1 fun p => old (p ▸ q)
      · rw [stepped_self] at q ⊢
        by_cases old : (c.state j).view r = some C
        · obtain ⟨t, D, a, k, p₁, p₂, p₃, p₄, p₅⟩ := S.view _ _ old
          refine ⟨t, D, a, k, (K r).1 _ p₁, p₂, p₃, p₄, fun z hz => p₅ z ?_⟩
          rcases e.value r with v | v | ⟨rfl, v, -⟩
          · exact v.symm.trans hz
          · exact absurd (v.symm.trans hz) nofun
          · exact absurd (v.symm.trans old) nofun
        · by_cases hr : r = run
          · subst hr
            cases e with
            | accept p₁ p₂ p₃ _ p₄ p₅ =>
              simp only [update_self, Option.some.injEq] at q ⊢
              subst q
              exact ⟨_, _, _, _, p₁, p₂, p₃, p₄, fun z hz => hz ▸ p₅⟩
            | _ => exact absurd q old
          · exact absurd ((K r).2.2 hr).2.1 fun p => old (p ▸ q)
      · rw [stepped_self] at q ⊢
        rcases e.value r with v | v | ⟨rfl, -, v⟩
        · exact (S.value _ _ (v.symm.trans q)).imp fun C p => (K r).2.1 C p
        · exact absurd (v.symm.trans q) nofun
        · exact Option.isSome_iff_exists.1 v
      · rw [stepped_self] at q ⊢
        have old : (c.state j).held r = some t → y.2.1.value r = (c.state j).value r → ∃ y' D k C z, y.2.1.job r = some y' ∧
            plan y' = some (D, t.com, k) ∧ y.2.1.view r = some C ∧ C 0 = t.key ∧ y.2.1.value r = some z ∧
            ((stepped c j run x y).log.Noted j r (.key t.key) ∧ (stepped c j run x y).log.Noted j r (.token r)) ∧
            ∀ d ∈ t.com.parties, (d, .echo r C) ∈ y.2.1.inbox := fun p v => by
          obtain ⟨t', D, k, C, z, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := S.held _ _ p
          exact ⟨t', D, k, C, z, (K r).1 _ p₁, p₂, (K r).2.1 _ p₃, p₄, v.trans p₅, ⟨nt p₆.1, nt p₆.2⟩,
            fun d hd => e.inbox ▸ inb _ (p₇ d hd)⟩
        cases e with
        | accept _ _ _ v =>
          refine old q (update_of_ne ?_ ..)
          rintro rfl
          obtain ⟨_, _, _, _, _, _, _, p, -⟩ := S.held _ _ q
          exact absurd (v.symm.trans p) nofun
        | finish p₁ p₂ p₃ p₄ p₅ =>
          by_cases hr : r = run
          · subst hr
            simp only [update_self, Option.some.injEq] at q
            subst q
            exact ⟨_, _, _, _, _, p₁, p₂, p₃, rfl, p₄, ⟨nw (by simp), nw (by simp)⟩, p₅⟩
          · exact old (by simpa only [update_of_ne hr] using q) rfl
        | erase =>
          simp only [Store.erase, update_apply] at q
          split_ifs at q with hr
          exact old q (update_of_ne hr ..)
        | _ => exact old q rfl
      · rw [stepped_self]
        rcases stepped_noted.1 q with ⟨-, rfl, q'⟩ | q
        · cases e with
          | finish p₁ p₂ =>
            obtain rfl : X = _ := by simpa using q'
            exact ⟨_, _, _, _, p₁, p₂, .inl (update_self ..)⟩
          | _ => simp at q'
        · obtain ⟨t, D, a, k, p₁, p₂, p₃⟩ := S.key _ _ q
          refine ⟨t, D, a, k, (K r).1 _ p₁, p₂, p₃.elim (fun p => ?_) fun p => .inr (er p)⟩
          cases e with
          | finish q₁ q₂ q₃ =>
            by_cases hr : r = run
            · subst hr
              obtain ⟨_, _, _, _, _, -, -, v, v', -⟩ := S.held _ _ p
              obtain rfl := Option.some.inj (p₁.symm.trans q₁)
              obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using p₂.symm.trans q₂
              obtain rfl := Option.some.inj (v.symm.trans q₃)
              left; simp only [update_self]; rw [v']
            · exact .inl (by simpa only [update_of_ne hr] using p)
          | @erase h' a' v q₁ q₂ q₃ =>
            by_cases hr : r = v.1
            · subst hr
              obtain rfl := Option.some.inj (q₂.symm.trans p)
              refine .inr ⟨run, a', v, trivial, st (S.job _ _ q₁), nw (by simp), ⟨S.member p, q₃.1⟩, q₃.2.trans (card_le_card
                (monotone_filter_right _ fun d _ m cl => got_suffix stepped_suffix ((h.sound d fun z =>
                  (clean_iff _ _).1 cl (stepped_corrupt.2 z)).receipt j _ _ _ (.inr (mem_reading.1 m))) fun _ _ _ => id))⟩
            · exact .inl (by simpa only [Store.erase, update_of_ne hr] using p)
          | _ => exact .inl p
      · rcases stepped_noted.1 q with ⟨-, rfl, q'⟩ | q
        · cases e <;> simp at q'
          exact q'
        · exact S.token _ _ q
      · rw [stepped_self]
        replace q := (stepped_around e).1 q
        rcases q with q | ⟨-, q⟩
        · exact (K r).2.1 _ (S.echo _ _ _ q)
        · cases e with
          | job _ l => obtain ⟨_, _, q⟩ := l _ q; cases q
          | accept => obtain ⟨_, -, q⟩ := List.mem_map.1 q; cases q; exact update_self ..
          | finish => obtain ⟨_, -, q⟩ := List.mem_map.1 q; cases q
          | _ => cases q
      · replace q := (stepped_around e).1 q
        rcases q with q | ⟨-, q⟩
        · exact got_suffix stepped_suffix (S.receipt _ _ _ _ q) fun _ _ _ => id
        · cases e with
          | job _ l => obtain ⟨_, _, q⟩ := l _ q; cases q
          | accept => obtain ⟨_, -, q⟩ := List.mem_map.1 q; cases q
          | finish p₁ p₂ p₃ =>
            obtain ⟨_, -, q⟩ := List.mem_map.1 q; cases q
            obtain ⟨_, _, _, _, r₁, r₂, -, r₄, -⟩ := S.view _ _ p₃
            obtain rfl := Option.some.inj (p₁.symm.trans r₁)
            cases r₂
            exact ⟨j, rfl, run, _, ⟨v, .inr ⟨h'.com, rfl⟩⟩, st (S.job _ _ p₁), nw (by simp [r₄ _ rfl]), rfl⟩
          | _ => cases q
    · refine ⟨fun r t q => ?_, fun r C q => ?_, fun r z q => ?_, fun r t q => ?_, fun r X q => ?_, fun r X q => ?_,
        fun d r C q => ?_, fun d h' a v q => ?_⟩ <;> try rw [stepped_ne hji] at *
      · exact st (T.job _ _ q)
      · exact T.view _ _ q
      · exact T.value _ _ q
      · obtain ⟨t', D, k, C, z, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := T.held _ _ q
        exact ⟨t', D, k, C, z, p₁, p₂, p₃, p₄, p₅, ⟨nt p₆.1, nt p₆.2⟩, p₇⟩
      · obtain ⟨t, D, a, k, p₁, p₂, p₃⟩ := T.key _ _ ((stepped_noted.1 q).resolve_left fun p => hji p.1.symm)
        exact ⟨t, D, a, k, p₁, p₂, p₃.imp_right er⟩
      · exact T.token _ _ ((stepped_noted.1 q).resolve_left fun p => hji p.1.symm)
      · exact T.echo _ _ _ (((stepped_around e).1 q).resolve_right fun p => hji p.1)
      · exact got_suffix stepped_suffix (T.receipt _ _ _ _ (((stepped_around e).1 q).resolve_right fun p => hji p.1)) fun _ _ _ => id
  · replace a := stepped_started.1 a; replace b := stepped_started.1 b
    rcases a with ⟨rfl, rfl, a⟩ | a <;> rcases b with ⟨e₁, e₂, b⟩ | b
    · exact Sum.inl.inj (a.symm.trans b)
    · exact absurd b (fresh (by rw [a]; rfl) _)
    · subst e₁ e₂; exact absurd a (fresh (by rw [b]; rfl) _)
    · exact h.once _ _ _ _ a b
end
theorem Net.corrupt (h : Net c) (i : Fin N) : Net ({ c with log := c.log.add (.corrupt i) } : State Φ) := by
  have suf : c.log.events <:+ (c.log.add (.corrupt i)).events := List.suffix_cons _ _
  have st {j r t} : (c.log.add (.corrupt i)).Started j r t ↔ c.log.Started j r t := started_corrupt ..
  have nt {j r t} : (c.log.add (.corrupt i)).Noted j r t → c.log.Noted j r t := by simp [Log.Noted, Log.add]
  refine ⟨fun j hj => ?_, fun j r t t' a b => h.once _ _ _ _ (st.1 a) (st.1 b)⟩
  have T := h.sound j fun q => hj (suf.subset q)
  refine ⟨fun r t q => st.2 (T.job _ _ q), T.view, T.value, fun r t q => ?_, fun r X q => ?_, fun r x q => T.token _ _ (nt q), T.echo,
    fun d h a v q => got_suffix suf (T.receipt d h a v q) fun _ _ _ => id⟩
  · obtain ⟨t', D, k, C, z, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := T.held _ _ q
    exact ⟨t', D, k, C, z, p₁, p₂, p₃, p₄, p₅, ⟨noted_suffix suf p₆.1, noted_suffix suf p₆.2⟩, p₇⟩
  · obtain ⟨t, D, a, k, p₁, p₂, p₃⟩ := T.key _ _ (nt q)
    exact ⟨t, D, a, k, p₁, p₂, p₃.imp_right fun e => e.suffix suf fun _ => id⟩
theorem Net.shared (h : Net c) {q : Queue F G N × Queue F G N}
    (new : ∀ e, e ∈ q.1 ∨ e ∈ q.2 → e ∈ c.shared.1 ∨ e ∈ c.shared.2 ∨ c.log.Corrupt e.1) : Net ({ c with shared := q } : State Φ) := by
  refine ⟨fun j hj => ?_, h.once⟩
  have T := h.sound j hj
  have old : ∀ d m, Around ({ c with shared := q } : State Φ) j d m → Around c j d m := fun d m a => by
    rcases a with a | a | a
    · exact (new _ (.inl a)).imp_right fun b => .inl (b.resolve_right hj)
    · exact (new _ (.inr a)).imp_right fun b => .inl (b.resolve_right hj)
    · exact .inr (.inr a)
  exact ⟨T.job, T.view, T.value, T.held, T.key, T.token, fun d r C a => T.echo d r C (old _ _ a),
    fun d h a v q => T.receipt d h a v (old _ _ q)⟩
end Common.Threshold.Rounds.Keys
