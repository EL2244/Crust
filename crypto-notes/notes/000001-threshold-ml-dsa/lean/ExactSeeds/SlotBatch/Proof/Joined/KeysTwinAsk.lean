import ExactSeeds.SlotBatch.Proof.Joined.KeysTwin
/-! # Many keys: the side of the adversary, with a true key and with a stand-in -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash user put adversary)
open Prep.Key (generating)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {rho : Rho} {s₀ : Pair} {k : ℕ}
variable {s : S.E.Func} {a : S.E.H → ℕ → S.E.Stand} {b} {v v' : S.E.Dg → Option (Rho × Pair)} {l : List S.E.Dg}
  (t : Twin rho s₀ k ((s, v), l) (({ s with stand := a, made := b }, v'), l))
include t

/-- A new key for a name that is not the planted one. -/
theorem Twin.set {rid} (h : l[k]? ≠ some rid) (y) :
    Twin rho s₀ k ((s, update v rid y), l) (({ s with stand := a, made := b }, update v' rid y), l) := by
  refine ⟨rfl, rfl, t.made, t.stand, fun r hr => ?_, fun r hr => ?_⟩
  · by_cases c : r = rid
    · subst c; simp
    · simpa [update_of_ne c] using t.keys r hr
  · have c : r ≠ rid := fun c => h (c ▸ hr)
    simpa [update_of_ne c] using t.plant r hr
theorem Twin.append (rid) (h : l.length ≠ k) :
    Twin rho s₀ k ((s, v), l ++ [rid]) (({ s with stand := a, made := b }, v'), l ++ [rid]) := by
  have e : (l ++ [rid])[k]? = l[k]? := by
    rcases Nat.lt_or_gt_of_ne h with c | c
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
    · exact List.getElem?_append_left c
  exact ⟨rfl, rfl, t.made, fun i n => e ▸ t.stand i n, fun r hr => t.keys r (e ▸ hr), fun r hr => t.plant r (e ▸ hr)⟩
theorem Twin.planted (rid) (h : l.length = k) :
    Twin rho s₀ k ((s, update v rid (some (rho, s₀))), l ++ [rid]) (({ s with stand := a, made := b },
      update v' rid (some (rho, standIn (image (S.K.expandA rho) s₀)))), l ++ [rid]) := by
  have e : (l ++ [rid])[k]? = some rid := by subst h; simp
  have n : l[k]? = none := List.getElem?_eq_none h.le
  refine ⟨rfl, rfl, t.made, fun i m => (t.stand i m).imp id fun ⟨_, _, _, _, _, _, _, c, _⟩ => absurd (n.symm.trans c) (by simp),
    fun r hr => ?_, fun r hr => ?_⟩
  · have c : r ≠ rid := fun c => hr (c ▸ e)
    simpa [update_of_ne c] using t.keys r (by simp [n])
  · obtain rfl : rid = r := Option.some.inj (e.symm.trans hr)
    simp
/-- The seed and `t` of a name agree. -/
theorem Twin.shown (rid) : (v' rid).map (fun y => (y.1, Common.image (S.K.expandA y.1) y.2)) =
    (v rid).map fun y => (y.1, Common.image (S.K.expandA y.1) y.2) := by
  by_cases c : l[k]? = some rid
  · obtain ⟨h, h'⟩ := t.plant rid c
    dsimp only at h h'
    simp [h, h', image_standIn]
  · exact congrArg _ (t.keys rid c)

theorem twin_draw (rid) : Side (After rho s₀ k (.inr (.draw rid))) (stepWith (some (rho, s₀)) k (.inr (.draw rid)) ((s, v), l))
    (stepWith (some (rho, standIn (image (S.K.expandA rho) s₀))) k (.inr (.draw rid))
      (({ s with stand := a, made := b }, v'), l)) := by
  have sh := t.shown rid
  rw [step_draw, step_draw]
  by_cases j : ∃ R ∈ s.records rid, R.Joined
  swap
  · simp only [j, and_false, if_false, generating]
    exact .pure (.inr ⟨rfl, t⟩)
  cases h : v rid with
  | none =>
    have h' : v' rid = none := by simpa [h] using sh
    have np : l[k]? ≠ some rid := fun c => by have := (t.plant rid c).1; simp [h] at this
    by_cases c : l.length = k
    · simp only [h, h', j, c, and_self, if_true, generating, update_self, Option.elim, update_idem]
      exact .pure (.inr ⟨by simp [image_standIn], t.planted rid c⟩)
    · simp only [h, h', j, c, and_self, if_true, if_false, generating, Option.elim]
      exact ⟨_, _, _, _, (map_bind ..).trans (bind_pure_comp ..), (map_bind ..).trans (bind_pure_comp ..),
        fun y => .inr ⟨rfl, (t.set np _).append rid c⟩⟩
  | some y =>
    obtain ⟨y', h', e⟩ : ∃ y', v' rid = some y' ∧ (y'.1, Common.image (S.K.expandA y'.1) y'.2) = (y.1, Common.image (S.K.expandA y.1) y.2) := by
      simpa [h] using sh
    simp only [h, h', j, reduceCtorEq, false_and, if_false, if_true, generating, Option.elim]
    refine .pure (.inr ⟨congrArg some e.symm, ?_⟩)
    simpa only [← h, ← h', update_eq_self] using t

theorem twin_spoil (o o' rid) : Side (After rho s₀ k (.inr (.spoil rid))) (stepWith o k (.inr (.spoil rid)) ((s, v), l))
    (stepWith o' k (.inr (.spoil rid)) (({ s with stand := a, made := b }, v'), l)) := by
  rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
  simp only [generating]
  cases h : s.records rid with
  | none => exact .pure (.inr ⟨rfl, t⟩)
  | some R =>
    dsimp only
    split
    swap
    · exact .pure (.inr ⟨rfl, t⟩)
    by_cases c : l[k]? = some rid
    · obtain ⟨e, e'⟩ := t.plant rid c
      dsimp only at e e'
      simp only [e, e', Option.elim]
      exact .pure (.inl ⟨rid, { R with spoiled := True }, c, by simp [SeedEngine.Setting.Func.note], trivial⟩)
    · have e : v' rid = v rid := t.keys rid c
      rw [e]
      exact ⟨_, _, _, _, (map_bind ..).trans (bind_pure_comp ..), (map_bind ..).trans (bind_pure_comp ..), fun y => .inr ⟨rfl,
        (t.keep (s₁ := s.note rid { R with spoiled := True }) rfl rfl (firstOn_note h fun _ _ e => e)).set c _⟩⟩

theorem twin_judge (o o' i n x) : Side (After rho s₀ k (.inr (.judge i n x))) (stepWith o k (.inr (.judge i n x)) ((s, v), l))
    (stepWith o' k (.inr (.judge i n x)) (({ s with stand := a, made := b }, v'), l)) := by
  rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
  refine .pure (.inr ⟨rfl, ?_⟩)
  dsimp only
  cases h : s.stand i n with
  | passed out =>
    obtain ⟨out', h'⟩ := t.passed h
    simpa only [h'] using t
  | idle | «over» =>
    have h' := (t.same (by simp [h])).trans h
    simpa only [h'] using t
  | joined rid =>
    have h' := (t.same (by simp [h])).trans h
    simpa only [h'] using t.put i n .over
  | going rid r =>
    have h' := (t.same (by simp [h])).trans h
    rcases x with _ | ⟨d, shown, y⟩
    · simpa only [h'] using t.put i n .over
    simp only [h']
    have sh := t.shown rid
    cases hR : s.records rid with
    | none => exact t.put i n .over
    | some R =>
      cases hv : v rid with
      | none =>
        have : v' rid = none := by simpa [hv] using sh
        simpa only [this] using t.put i n .over
      | some κ =>
        obtain ⟨κ', hv', e⟩ : ∃ y', v' rid = some y' ∧ (y'.1, Common.image (S.K.expandA y'.1) y'.2) = (κ.1, Common.image (S.K.expandA κ.1) κ.2) := by
          simpa [hv] using sh
        simp only [hv', e, t.unmade]
        split
        swap
        · exact t.put i n .over
        rename_i ok
        have keep := t.keep (s₁ := s.note rid { R with first := some (d, (R.first.map (·.2)).getD y) }) rfl rfl
          (firstOn_note hR fun g z e => by have := ok.2.2; simp_all)
        refine ⟨rfl, rfl, fun g => ?_, fun j m => ?_, t.keys, t.plant⟩
        · by_cases c : g = d
          · subst c; simp only [update_self, Option.map_some, Option.map_map]; rfl
          · simpa only [update_of_ne c] using t.made g
        · by_cases c : j = i ∧ m = n
          · obtain ⟨rfl, rfl⟩ := c
            by_cases p : l[k]? = some rid
            · have w (z : S.E.H → ℕ → S.E.Stand) (x) : put z j m x j m = x := by simp [put]
              exact .inr ⟨_, _, rid, w .., w .., rfl, rfl, p, { R with first := some (d, (R.first.map (·.2)).getD y) }, _,
                by simp [SeedEngine.Setting.Func.note], rfl⟩
            · obtain rfl : κ' = κ := Option.some.inj (hv'.symm.trans ((t.keys rid p).trans hv))
              exact .inl (by simp [put])
          · have (z : S.E.H → ℕ → S.E.Stand) (w) : put z i n w j m = z j m := by
              unfold put
              by_cases h : j = i
              · subst h; simp [update_of_ne fun e => c ⟨rfl, e⟩]
              · simp [update_of_ne h]
            simp only [this]; exact keep.stand j m

omit t in
theorem twin_step {d d' : Desk S} (t : Twin rho s₀ k d d') (c : Ask S) (hc : ∀ i n, c ≠ .inl (.result i n)) :
    Side (After rho s₀ k c) (stepWith (some (rho, s₀)) k c d)
      (stepWith (some (rho, standIn (image (S.K.expandA rho) s₀))) k c d') := by
  rcases c with c | c
  · exact twin_user t _ _ c fun i n e => hc i n (congrArg _ e)
  obtain ⟨⟨s, v⟩, l⟩ := d
  obtain ⟨⟨s', v'⟩, l'⟩ := d'
  obtain rfl : l' = l := t.order
  obtain ⟨a, b, rfl⟩ : ∃ a b, s' = { s with stand := a, made := b } := ⟨_, _, t.func⟩
  cases c with
  | draw rid => exact twin_draw t rid
  | spoil rid => exact twin_spoil t _ _ rid
  | judge i n x => exact twin_judge t _ _ i n x
  | hash z =>
    rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
    exact ⟨_, call z, _, _, Functor.map_map .., Functor.map_map .., fun _ => .inr ⟨rfl, t⟩⟩
  | fix | points =>
    rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
    exact .pure (.inr ⟨rfl, t.keep rfl rfl fun _ _ f => f⟩)
  | look =>
    rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
    refine .pure (.inr ⟨?_, t⟩)
    have e₁ : (Prep.bare { s with stand := a, made := b }).stand = (Prep.bare s).stand := by
      funext i n
      obtain e | ⟨_, _, _, e, e', _⟩ := t.stand i n <;> dsimp only at e
      · simp only [Prep.bare, e]
      · dsimp only at e'; simp only [Prep.bare, e, e']
    have e₂ : (fun g => (b g).map fun _ (k : S.E.S) (_ : S.E.Out k) => (none : Option (Option S.E.Address × (S.E.kind k).P))) =
        fun g => (s.made g).map fun _ _ _ => none := by
      funext g
      have := t.unmade g
      cases h : b g <;> cases h' : s.made g <;> simp_all
    exact (congrArg₂ (fun z z' => ({ Prep.bare s with stand := z, made := z' } : S.E.Func)) e₁ e₂).symm
  | go i n =>
    rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
    refine .pure (.inr ⟨rfl, ?_⟩)
    dsimp only
    cases h : s.stand i n with
    | passed out => obtain ⟨out', h'⟩ := t.passed h; simpa only [h'] using t
    | idle | «over» | going => have h' := (t.same (by simp [h])).trans h; simpa only [h'] using t
    | joined rid =>
      have h' := (t.same (by simp [h])).trans h
      simp only [h']
      cases s.records rid with
      | none => exact t
      | some R =>
        dsimp only
        split
        exacts [(t.keep (s₁ := { s with went := put s.went i n (some (R.req.prog, rid)) }) rfl rfl fun _ _ f => f).put .., t]
  | take i n =>
    rw [step_other _ _ _ (by simp), step_other _ _ _ (by simp)]
    refine .pure (.inr ⟨rfl, ?_⟩)
    dsimp only
    cases h : s.stand i n with
    | passed out => obtain ⟨out', h'⟩ := t.passed h; simpa only [h'] using t
    | idle | «over» | joined => have h' := (t.same (by simp [h])).trans h; simpa only [h'] using t
    | going rid r =>
      have h' := (t.same (by simp [h])).trans h
      simp only [h']
      exact (t.keep (s₁ := { s with entry := put s.entry i n none }) rfl rfl fun _ _ f => f).put ..
end ExactSeeds.SlotBatch.Joined.Proof.Keys
