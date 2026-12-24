import GyreHelped.Engine.Proof.Correct
import GyreHelped.Engine.Proof.Deal.Maps
/-! # One key for each run

Every honest helper that keeps a key of a run keeps the run's key (`keyOf`), with no luck needed. A helper's key generation
stands at a sealed list only twice, for `ρ` and for `t`, each time after batch 1 has passed on a prefix of its view, and it opens
its points of batch 1's outputs there. A sealed list is accepted only on each honest helper's entry made on the same view, and
its columns fit degree `h`. So each column is the polynomial of degree at most `h` through the honest helpers' outputs of batch 1,
and its value at 0 is the weighted sum over the `h + 1` helpers `J (h + 1)`, which is how `keyOf` reads the key. -/
noncomputable section
namespace GyreHelped.Engine.OneKey
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## Runs of plans -/

section Runs
variable {κ : ℕ} {S α β : Type}
theorem bind_after {c : Plan κ S α} (k : α → Plan κ S β) (hc : ¬ c.Passed) (i : Input κ) :
    (c.bind k).after i = (c.after i).bind k := by
  cases c <;> cases i <;> simp only [Plan.bind, Plan.after] <;> first | rfl | (split_ifs <;> rfl) | exact absurd trivial hc
/-- A run of a plan and its sequel: the plan passed on a prefix and the sequel runs on the rest, or the plan has not passed. -/
theorem bind_split (c : Plan κ S α) (k : α → Plan κ S β) (W : List (Input κ)) :
    (∃ W₁ U a, W = W₁ ++ U ∧ c.run W₁ = .pass a ∧ (c.bind k).run W = (k a).run U) ∨
      (¬ (c.run W).Passed ∧ (c.bind k).run W = (c.run W).bind k) := by
  induction W generalizing c with
  | nil =>
    by_cases hp : c.Passed
    · cases c <;> first | exact Or.inl ⟨[], [], _, rfl, rfl, rfl⟩ | exact hp.elim
    · exact Or.inr ⟨hp, rfl⟩
  | cons i W ih =>
    by_cases hp : c.Passed
    · cases c <;> first | exact Or.inl ⟨[], i :: W, _, rfl, rfl, rfl⟩ | exact hp.elim
    · rcases ih (c.after i) with ⟨W₁, U, a, h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨i :: W₁, U, a, by rw [h1]; rfl, h2, by rw [Shape.run_cons, bind_after k hp, h3]⟩
      · exact Or.inr ⟨h1, by rw [Shape.run_cons, bind_after k hp, h2]; rfl⟩
theorem bind_eq_pass {c : Plan κ S α} {k : α → Plan κ S β} {b : β} (h : c.bind k = .pass b) : ∃ a, c = .pass a ∧ k a = .pass b := by
  cases c <;> first | exact ⟨_, rfl, h⟩ | cases h
theorem bind_eq_sealed {c : Plan κ S α} {k : α → Plan κ S β} (hc : ¬ c.Passed) {v : List (S × ℕ)} {k' : List Fq[X] → Plan κ S β}
    (h : c.bind k = .sealed v k') : ∃ k'', c = .sealed v k'' := by
  cases c <;> first | exact absurd trivial hc | cases h | skip
  exact ⟨_, rfl⟩
theorem bind_eq_echo {c : Plan κ S α} {k : α → Plan κ S β} (hc : ¬ c.Passed) {k' : Plan κ S β} (h : c.bind k = .echo k') :
    ∃ c', c = .echo c' ∧ k' = c'.bind k := by
  cases c <;> first | exact absurd trivial hc | cases h | skip
  exact ⟨_, rfl, rfl⟩

variable {U : List (Input κ)} {X : Plan κ S α}
theorem deal_run {r n : ℕ} {k : Plan κ S α} (h : (Plan.deal r n k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .deal r n k) ∨ ∃ U', U = .dealt :: U' ∧ k.run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' => cases e <;> first | exact Or.inr ⟨_, rfl, h⟩ | exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem take_run {k : Plan κ S α} (h : (Plan.take k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .take k) ∨ ∃ U', U = .taken :: U' ∧ k.run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' => cases e <;> first | exact Or.inr ⟨_, rfl, h⟩ | exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem echo_run {k : Plan κ S α} (h : (Plan.echo k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .echo k) ∨ ∃ U', U = .echoed :: U' ∧ k.run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' => cases e <;> first | exact Or.inr ⟨_, rfl, h⟩ | exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem coin_run {t : Tag} {k : Ext Fq → Plan κ S α} (h : (Plan.coin t k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .coin t k) ∨ ∃ r U', U = .coin r :: U' ∧ (k r).run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' => cases e <;> first | exact Or.inr ⟨_, _, rfl, h⟩ | exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem list_run {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : (Plan.list v k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .list v k) ∨ ∃ ps U', U = .listed ps :: U' ∧ (k ps).run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' =>
    cases e <;> first | exact absurd (h.symm.trans (Shape.run_stop _)) hX | skip
    rw [Shape.run_cons, Plan.after] at h
    split_ifs at h
    · exact Or.inr ⟨_, _, rfl, h⟩
    · exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem sealed_run {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : (Plan.sealed v k).run U = X) (hX : X ≠ .stop) :
    (U = [] ∧ X = .sealed v k) ∨ ∃ ps U', U = .sealed ps :: U' ∧ (k ps).run U' = X := by
  cases U with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | cons e U' =>
    cases e <;> first | exact absurd (h.symm.trans (Shape.run_stop _)) hX | skip
    rw [Shape.run_cons, Plan.after] at h
    split_ifs at h
    · exact Or.inr ⟨_, _, rfl, h⟩
    · exact absurd (h.symm.trans (Shape.run_stop _)) hX
theorem pass_run {a : α} (h : (Plan.pass a : Plan κ S α).run U = X) (hX : X ≠ .stop) : U = [] ∧ X = .pass a := by
  cases U with
  | nil => exact ⟨rfl, h.symm⟩
  | cons e U' => cases e <;> exact absurd (h.symm.trans (Shape.run_stop _)) hX
end Runs

/-! ## The rest of key generation -/

/-- A plan stands at its last echo, or has passed, with the value `o`. -/
def Final {κ : ℕ} {S α : Type} (o : α) (X : Plan κ S α) : Prop := X = .echo (.pass o) ∨ X = .pass o

section Rest
variable {S : Type} [AddCommGroup S] [Module Fq S] {L : Layer.LockField} {sl : Key.Slots L} {N M h : ℕ} {levels : List ℕ}
  {E : Rho → Mat} {pub : (Fin 1 → Fq) →ₗ[Fq] S} {F : Key.Forms S N M L.ℓ sl.d} {τ₂ τ₂' : ℕ → S} {o : Key.Out1 S}
  {U : List (Input 1)}

/-- The values of `ρ`'s sealed list. -/
abbrev rhoList (h : ℕ) (o : Key.Out1 S) : List (S × ℕ) := (List.ofFn o.rho).map (·, h)
/-- The values of `t`'s sealed list, after `ρ`'s opened as `pr`. -/
abbrev tList (E : Rho → Mat) (h : ℕ) (o : Key.Out1 S) (pr : List Fq[X]) : List (S × ℕ) :=
  (List.ofFn (Gyre.Circuit.matAct (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 + o.s2)).map (·, h)

/-- Where a run of the rest can stand: in the test of form, at `ρ`'s sealed list, at `t`'s, or past both. -/
theorem rest_cases {X : Plan 1 S (Key.Held S N L.ℓ sl.d)}
    (hr : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U = X) (hX : X ≠ .stop) :
    (∃ v k, X = .list v k) ∨ (∃ t k, X = .coin t k) ∨ (∃ v k, X = .echo (.list v k)) ∨ ∃ c δ f,
      (U = [.listed c, .coin δ, .echoed, .listed f] ∧ ∃ k, X = .sealed (rhoList h o) k) ∨ ∃ pr,
      (U = [.listed c, .coin δ, .echoed, .listed f, .sealed pr] ∧ ∃ k, X = .sealed (tList E h o pr) k) ∨ ∃ pt U',
        U = [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt] ++ U' ∧
        ((batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ₂ τ₂'
          (Key.products pub sl N F.key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) o.s1) τ₂)).bind fun x =>
            Plan.echo (.pass (⟨o.s1, Key.sigmaOf sl N x, F.keyAt, Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩ :
              Key.Held S N L.ℓ sl.d))).run U' = X := by
  unfold Key.rest Key.formPlan at hr
  rcases list_run hr hX with ⟨-, e⟩ | ⟨c, U₁, rfl, h1⟩
  · exact Or.inl ⟨_, _, e⟩
  rcases coin_run h1 hX with ⟨-, e⟩ | ⟨δ, U₂, rfl, h2⟩
  · exact Or.inr (Or.inl ⟨_, _, e⟩)
  rcases echo_run h2 hX with ⟨-, e⟩ | ⟨U₃, rfl, h3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, e⟩))
  rcases list_run h3 hX with ⟨-, e⟩ | ⟨f, U₄, rfl, h4⟩
  · exact Or.inl ⟨_, _, e⟩
  refine Or.inr (Or.inr (Or.inr ⟨c, δ, f, ?_⟩))
  split_ifs at h4
  swap
  · exact absurd (h4.symm.trans (Shape.run_stop _)) hX
  rcases sealed_run h4 hX with ⟨rfl, e⟩ | ⟨pr, U₅, rfl, h5⟩
  · exact Or.inl ⟨rfl, _, e⟩
  refine Or.inr ⟨pr, ?_⟩
  split_ifs at h5
  swap
  · exact absurd (h5.symm.trans (Shape.run_stop _)) hX
  rcases sealed_run h5 hX with ⟨rfl, e⟩ | ⟨pt, U₆, rfl, h6⟩
  · exact Or.inl ⟨rfl, _, e⟩
  exact Or.inr ⟨pt, U₆, rfl, h6⟩

/-- The rest stands at a sealed list only for `ρ` and for `t`. -/
theorem rest_sealed {v : List (S × ℕ)} {k : List Fq[X] → Plan 1 S (Key.Held S N L.ℓ sl.d)}
    (hr : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U = .sealed v k) : ∃ c δ f,
      (U = [.listed c, .coin δ, .echoed, .listed f] ∧ v = rhoList h o) ∨
      ∃ pr, U = [.listed c, .coin δ, .echoed, .listed f, .sealed pr] ∧ v = tList E h o pr := by
  rcases rest_cases hr (by simp) with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨c, δ, f, ⟨hU, _, e⟩ | ⟨pr, ⟨hU, _, e⟩ | ⟨pt, U', -, e⟩⟩⟩
  · cases e
  · cases e
  · cases e
  · exact ⟨c, δ, f, Or.inl ⟨hU, (Plan.sealed.inj e).1⟩⟩
  · exact ⟨c, δ, f, Or.inr ⟨pr, hU, (Plan.sealed.inj e).1⟩⟩
  · exfalso
    rcases bind_split _ _ U' with ⟨W₁, U₁, a, -, -, h3⟩ | ⟨h1, h2⟩
    · rw [e] at h3
      rcases echo_run h3.symm (by simp) with ⟨-, e'⟩ | ⟨U₂, -, e'⟩
      · cases e'
      · cases (pass_run e' (by simp)).2
    · rw [e] at h2
      obtain ⟨k'', hk⟩ := bind_eq_sealed h1 h2.symm
      exact Shape.batch_not_sealed _ _ _ _ _ _ _ hk

/-- What the rest keeps: `ρ` and `t` as its two sealed lists opened. -/
theorem rest_final {o' : Key.Held S N L.ℓ sl.d} (hr : Final o' ((Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U)) :
    ∃ c δ f pr pt U', U = [.listed c, .coin δ, .echoed, .listed f, .sealed pr, .sealed pt] ++ U' ∧
      o'.rho = Key.rhoOf (Key.atZero 32 pr) ∧ o'.t = Key.atZero (6 * 256) pt ∧ o'.s1 = o.s1 := by
  have hX : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U ≠ .stop := by
    rcases hr with e | e <;> rw [e] <;> simp
  rcases rest_cases rfl hX with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨c, δ, f, ⟨hU, _, e⟩ | ⟨pr, ⟨hU, _, e⟩ | ⟨pt, U', hU, e⟩⟩⟩
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  refine ⟨c, δ, f, pr, pt, U', hU, ?_⟩
  rw [← e] at hr hX
  rcases bind_split _ _ U' with ⟨W₁, U₁, a, -, -, h3⟩ | ⟨h1, h2⟩
  · rw [h3] at hr hX
    rcases echo_run rfl hX with ⟨-, e'⟩ | ⟨U₂, -, e'⟩
    · rw [e'] at hr
      rcases hr with e'' | e''
      · obtain rfl := Plan.pass.inj (Plan.echo.inj e'')
        exact ⟨rfl, rfl, rfl⟩
      · cases e''
    · have e3 := (pass_run e' hX).2
      rw [e3] at hr
      rcases hr with e'' | e''
      · cases e''
      · obtain rfl := Plan.pass.inj e''
        exact ⟨rfl, rfl, rfl⟩
  · exfalso
    rw [h2] at hr
    rcases hr with e'' | e''
    · obtain ⟨c', -, hc'⟩ := bind_eq_echo h1 e''
      obtain ⟨a, -, ha⟩ := bind_eq_pass hc'.symm
      cases ha
    · obtain ⟨a, ha, -⟩ := bind_eq_pass e''
      rw [ha] at h1
      exact h1 trivial
end Rest

/-! ## A helper's key generation -/

variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}

theorem findSome_unique {α β : Type} {f : α → Option β} {l : List α} {c : β} (h1 : ∀ a ∈ l, ∀ b, f a = some b → b = c)
    (h2 : ∃ a ∈ l, f a = some c) : l.findSome? f = some c := by
  cases h : l.findSome? f with
  | none =>
    obtain ⟨a, ha, e⟩ := h2
    rw [List.findSome?_eq_none_iff.1 h a ha] at e
    cases e
  | some b =>
    obtain ⟨a, ha, e⟩ := List.exists_of_findSome?_eq_some h
    rw [h1 a ha b e]

section Out
variable {κ : ℕ} {α : Type} {f : List (Input κ) → Plan κ Fq α} {V : List (Input κ)} {o : α}
theorem final_iff (X : Plan κ Fq α) :
    (match X with | .echo (.pass o) => some o | .pass o => some o | _ => none) = some o ↔ Final o X := by
  unfold Final
  split <;> simp_all [eq_comm]
/-- What `lastOut` gives is read at a prefix of the view. -/
theorem lastOut_spec (h : lastOut f V = some o) : ∃ W, W <+: V ∧ Final o (f W) := by
  obtain ⟨W, hW, e⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨W, (List.mem_inits _ _).1 hW, (final_iff _).1 e⟩
/-- What `firstPass` gives is read at a prefix of the view. -/
theorem firstPass_spec (h : firstPass f V = some o) : ∃ W, W <+: V ∧ f W = .pass o := by
  obtain ⟨W, hW, e⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨W, (List.mem_inits _ _).1 hW, ?_⟩
  split at e <;> simp_all
end Out

theorem keyProc_party {a : Role p} {r : Run p} {y : Proc p 1} (hy : s.keyProc a r = some y) : y.party = a ∧ y.run = r := by
  simpa using List.find?_some hy

/-- Batch 1 reads takes 1 and 2 alone. -/
theorem keyBatch1_congr (y : Proc p 1) (b : Fin p.M) {W W' : List (Input 1)} (h : 3 ≤ takesIn W) (h' : 3 ≤ takesIn W') :
    keyBatch1 ω y b W = keyBatch1 ω y b W' := by
  have e : ∀ k < 3, y.held ω (.inr ()) W k = y.held ω (.inr ()) W' k := fun k hk => by
    unfold Proc.held
    split
    · rw [if_pos (by omega), if_pos (by omega)]
    · rfl
  unfold keyBatch1
  rw [e 1 (by omega), e 2 (by omega)]

/-- Batch 1 takes two dealings before it passes. -/
theorem keyBatch1_takes {y : Proc p 1} {b : Fin p.M} {V W : List (Input 1)} {o : Option (Key.Out1 Fq)}
    (h : (keyBatch1 ω y b V).run W = .pass o) : 2 ≤ takesIn W := by
  obtain ⟨V₁, δ, ps, i, F, G, H, rfl, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ h
  exact (Shape.batch_coin_takes _ _ _ _ _ _ _ hk).trans (takesIn_mono (List.prefix_append _ _))

/-- A helper's key generation that stands at a sealed list, at its last echo or at its pass has passed batch 1 on a prefix of the
view, after the dealing and the take of the forms, and the rest of key generation runs on the rest of the view. -/
theorem keyAt_split {y : Proc p 1} {b : Fin p.M} (hp : y.party = .inl b) {V : List (Input 1)} {X : Plan 1 Fq (KeyOut p L sl)}
    (hr : y.keyAt E sl ω V = X) (hX : (∃ v k, X = .sealed v k) ∨ ∃ o, Final o X) :
    ∃ W₁ U o, V = .dealt :: .taken :: (W₁ ++ U) ∧ (keyBatch1 ω y b V).run W₁ = .pass (some o) ∧
      (Key.rest sl p.N p.M p.h p.levels E (pubAt b) (y.forms sl ω V) (y.held ω (.inr ()) V 3).1 (y.held ω (.inr ()) V 4).1
        (some o)).run U = X := by
  have hs : X ≠ .stop := by
    rcases hX with ⟨v, k, e⟩ | ⟨o, e | e⟩ <;> rw [e] <;> simp
  unfold Proc.keyAt Proc.keyPlan at hr
  rw [hp] at hr
  dsimp only at hr
  unfold Key.plan at hr
  rcases deal_run hr hs with ⟨-, e⟩ | ⟨V₁, hV, h1⟩
  · rw [e] at hX; rcases hX with ⟨v, k, e'⟩ | ⟨o, e' | e'⟩ <;> cases e'
  rcases take_run h1 hs with ⟨-, e⟩ | ⟨V₂, hV₁, h2⟩
  · rw [e] at hX; rcases hX with ⟨v, k, e'⟩ | ⟨o, e' | e'⟩ <;> cases e'
  rcases bind_split _ _ V₂ with ⟨W₁, U, a, hV₂, h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2] at h4
    cases a with
    | none => exact absurd (h4.trans (Shape.run_stop U)) hs
    | some o => exact ⟨W₁, U, o, by rw [hV, hV₁, hV₂], h3, h4.symm⟩
  · exfalso
    rw [h2] at h4
    rcases hX with ⟨v, k, e⟩ | ⟨o, e | e⟩ <;> rw [e] at h4
    · obtain ⟨k'', hk⟩ := bind_eq_sealed h3 h4.symm
      exact Shape.batch_not_sealed _ _ _ _ _ _ _ hk
    · obtain ⟨c', -, hc'⟩ := bind_eq_echo h3 h4.symm
      obtain ⟨a, -, ha⟩ := bind_eq_pass hc'.symm
      cases a <;> cases ha
    · obtain ⟨a, ha, -⟩ := bind_eq_pass h4.symm
      rw [ha] at h3
      exact h3 trivial

/-- Batch 1's outputs at a helper are those with which batch 1 passed on a prefix of its view. -/
theorem batch1Out_eq {r : Run p} {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) {V W₁ U : List (Input 1)}
    (hV : V <+: y.view) (hVe : V = .dealt :: .taken :: (W₁ ++ U)) {o : Key.Out1 Fq}
    (ho : (keyBatch1 ω y b V).run W₁ = .pass (some o)) : batch1Out ω s b r = some o := by
  have h2 := keyBatch1_takes ho
  have tk : ∀ Y : List (Input 1), takesIn (Input.dealt :: .taken :: Y) = takesIn Y + 1 := fun Y => by simp [takesIn]
  have h3 : 3 ≤ takesIn V := by
    have := takesIn_mono (List.prefix_append W₁ U)
    rw [hVe, tk]; omega
  obtain ⟨Z, hZ⟩ := hV
  have hl : lastOut (fun W => (keyBatch1 ω y b W).run (W.drop 2)) y.view = some (some o) := by
    refine findSome_unique (fun W hW o' e => ?_) ⟨.dealt :: .taken :: W₁, (List.mem_inits _ _).2 ?_, (final_iff _).2 (Or.inr ?_)⟩
    · have hf : Final o' ((keyBatch1 ω y b W).run (W.drop 2)) := (final_iff _).1 e
      have hW := (List.mem_inits _ _).1 hW
      have hY : 2 ≤ takesIn (W.drop 2) := by
        rcases hf with e' | e'
        · have e2 : (keyBatch1 ω y b W).run (W.drop 2 ++ [.echoed]) = .pass o' := by rw [Plan.run_concat, e']; rfl
          have := keyBatch1_takes e2
          simpa [takesIn, List.filter_append] using this
        · exact keyBatch1_takes e'
      obtain ⟨Y, rfl⟩ : ∃ Y, W = .dealt :: .taken :: Y := by
        rw [← hZ, hVe] at hW
        match W, hW, hY with
        | [], _, hY => simp [takesIn] at hY
        | [i], _, hY => simp [takesIn] at hY
        | i :: i' :: Y, hW, _ =>
          obtain ⟨e1, hW2⟩ := List.cons_prefix_cons.1 hW
          obtain ⟨e2, -⟩ := List.cons_prefix_cons.1 hW2
          exact ⟨Y, by rw [e1, e2]⟩
      simp only [List.drop_succ_cons, List.drop_zero] at hf hY
      rw [keyBatch1_congr y b (W' := V) (by rw [tk]; omega) h3] at hf
      rw [← hZ, hVe] at hW
      have hY' : Y <+: W₁ ++ U ++ Z := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 hW).2).2
      have hW₁ : W₁ <+: W₁ ++ U ++ Z := by rw [List.append_assoc]; exact List.prefix_append _ _
      rcases List.prefix_or_prefix_of_prefix hY' hW₁ with ⟨T, rfl⟩ | ⟨T, rfl⟩
      · rw [Shape.run_append] at ho
        rcases hf with e' | e' <;> rw [e'] at ho
        · rcases echo_run ho (by simp) with ⟨-, e''⟩ | ⟨T', -, e''⟩
          · cases e''
          · exact (Plan.pass.inj (pass_run e'' (by simp)).2).symm
        · exact (Plan.pass.inj (pass_run ho (by simp)).2).symm
      · rw [Shape.run_append, ho] at hf
        rcases hf with e' | e'
        · cases (pass_run e' (by simp)).2
        · exact Plan.pass.inj (pass_run e' (by simp)).2
    · rw [← hZ, hVe]
      exact ⟨U ++ Z, by simp⟩
    · simp only [List.drop_succ_cons, List.drop_zero]
      rw [keyBatch1_congr y b (W' := V) (by rw [tk]; omega) h3, ho]
  unfold batch1Out
  rw [hy, Option.bind_some, hl]
  rfl

/-- A helper's key generation stands at a sealed list for `ρ`, after the list of the test of form, or for `t`, after `ρ`'s sealed
list, and opens its points of batch 1's outputs. -/
theorem keyAt_sealed {r : Run p} {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) {V : List (Input 1)}
    (hV : V <+: y.view) {w : List (Fq × ℕ)} {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)} (h : y.keyAt E sl ω V = .sealed w k) :
    ∃ W₁ o c δ f, (keyBatch1 ω y b V).run W₁ = .pass (some o) ∧ batch1Out ω s b r = some o ∧
      ((V = (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed]) ++ [.listed f] ∧ w = rhoList p.h o) ∨
        ∃ pr, V = (.dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed, .listed f]) ++ [.sealed pr] ∧ w = tList E p.h o pr) := by
  obtain ⟨W₁, U, o, hVe, ho, hr⟩ := keyAt_split (keyProc_party hy).1 h (Or.inl ⟨_, _, rfl⟩)
  obtain ⟨c, δ, f, ⟨hU, hw⟩ | ⟨pr, hU, hw⟩⟩ := rest_sealed hr
  · exact ⟨W₁, o, c, δ, f, ho, batch1Out_eq hy hV hVe ho, Or.inl ⟨by rw [hVe, hU]; simp, hw⟩⟩
  · exact ⟨W₁, o, c, δ, f, ho, batch1Out_eq hy hV hVe ho, Or.inr ⟨pr, by rw [hVe, hU]; simp, hw⟩⟩

theorem keyAt_rho {r : Run p} {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) {V' : List (Input 1)}
    {f : List Fq[X]} (hV : V' ++ [.listed f] <+: y.view) {w : List (Fq × ℕ)} {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)}
    (h : y.keyAt E sl ω (V' ++ [.listed f]) = .sealed w k) : ∃ o, batch1Out ω s b r = some o ∧ w = rhoList p.h o := by
  obtain ⟨W₁, o, c, δ, f', -, ho, ⟨-, hw⟩ | ⟨pr, e, -⟩⟩ := keyAt_sealed hy hV h
  · exact ⟨o, ho, hw⟩
  · cases List.singleton_inj.1 (List.append_inj' e rfl).2
theorem keyAt_t {r : Run p} {b : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) {V' : List (Input 1)}
    {pr : List Fq[X]} (hV : V' ++ [.sealed pr] <+: y.view) {w : List (Fq × ℕ)} {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)}
    (h : y.keyAt E sl ω (V' ++ [.sealed pr]) = .sealed w k) : ∃ o, batch1Out ω s b r = some o ∧ w = tList E p.h o pr := by
  obtain ⟨W₁, o, c, δ, f', -, ho, ⟨e, -⟩ | ⟨pr', e, hw⟩⟩ := keyAt_sealed hy hV h
  · cases List.singleton_inj.1 (List.append_inj' e rfl).2
  · cases List.singleton_inj.1 (List.append_inj' e rfl).2
    exact ⟨o, ho, hw⟩

/-! ## Sealed lists as accepted -/

/-- A sealed list as accepted: each column fits its degree, and takes at each honest helper's point the value that the helper's
plan opens at the same view. -/
theorem sealed_true (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x)
    {V : List (Input 1)} {ps : List Fq[X]} (hV : V ++ [.sealed ps] <+: x.view) :
    ∃ v k, x.keyAt E sl ω V = .sealed v k ∧ ps.length = v.length ∧
      (∀ i < v.length, (v.getD i (0, 0)).2 < p.M → (ps.getD i 0).natDegree ≤ (v.getD i (0, 0)).2) ∧
      ∀ b, b ∉ p.Ch → ∃ y w k', s.keyProc (.inl b) r = some y ∧ V <+: y.view ∧ y.keyAt E sl ω V = .sealed w k' ∧
        ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (w.map (·.1)).getD i 0 := by
  obtain ⟨v, k, Ls, h1, hO, hps, h4⟩ := hb.keySealed r a x V ps hx hV
  refine ⟨v, k, h1, by rw [hps]; simp [polysOf], fun i hi hd => ?_, fun b hbh => ?_⟩
  · rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi)]
    simp only [polysOf, List.getElem_map, List.getElem_range]
    exact throughPts_natDegree_le hp.helperPt_injective hd (hO.2.2 i hi)
  · by_cases e : b = a
    · subst e
      exact ⟨x, v, k, hx, (List.prefix_append _ _).trans hV, h1, fun i hi => by
        rw [hps, polysOf_eval hp.helperPt_injective Ls hi b, hO.2.1]⟩
    · obtain ⟨y, hy, hVy, w, k', hw, hL⟩ := (hb.said _ _ (h4 b hbh e)).2
      exact ⟨y, w, k', hy, hVy, hw, fun i hi => by rw [hps, polysOf_eval hp.helperPt_injective Ls hi b, hL]⟩

theorem getD_pairs {n d : ℕ} (u : Fin n → Fq) (i : Fin n) :
    (((List.ofFn u).map (·, d)).getD i (0, 0)).2 = d ∧ ((((List.ofFn u).map (·, d)).map (·.1)).getD i 0) = u i := by
  simp [List.getD_eq_getElem?_getD]

theorem h_lt_M (hp : p.Ok) : 2 * p.h < p.M := by
  have h1 := hp.1.1
  have h2 := hp.1.2.2.1
  unfold Geometry.D₀ at h2
  omega

/-- `ρ`'s list as accepted: 32 polynomials of degree at most `h` through the honest helpers' points of `ρ`. -/
theorem rho_true (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x)
    {V' : List (Input 1)} {f pr : List Fq[X]} (hV : V' ++ [.listed f] ++ [.sealed pr] <+: x.view) :
    pr.length = 32 ∧ ∀ i : Fin 32, (pr.getD i 0).natDegree ≤ p.h ∧
      ∀ b, b ∉ p.Ch → ∃ o, batch1Out ω s b r = some o ∧ (pr.getD i 0).eval (helperPt b) = o.rho i := by
  obtain ⟨v, k, h1, h2, h3, h4⟩ := sealed_true hp hb hx hV
  obtain ⟨o, -, rfl⟩ := keyAt_rho hx ((List.prefix_append _ _).trans hV) h1
  have hl : (rhoList p.h o).length = 32 := by simp only [rhoList, List.length_map, List.length_ofFn]
  refine ⟨h2.trans hl, fun i => ⟨?_, fun b hbh => ?_⟩⟩
  · have := h3 i (by rw [hl]; exact i.2)
    rw [(getD_pairs o.rho i).1] at this
    exact this (by have := h_lt_M hp; omega)
  · obtain ⟨y, w, k', hy, hVy, hw, he⟩ := h4 b hbh
    obtain ⟨o', ho', rfl⟩ := keyAt_rho hy hVy hw
    exact ⟨o', ho', (he i (by rw [hl]; exact i.2)).trans (getD_pairs o'.rho i).2⟩

/-- `t`'s list as accepted: polynomials of degree at most `h` through the honest helpers' points of `A s₁ + s₂`, with `A` from
`ρ`'s list. -/
theorem t_true (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x)
    {V' : List (Input 1)} {pr pt : List Fq[X]} (hV : V' ++ [.sealed pr] ++ [.sealed pt] <+: x.view) :
    pt.length = 6 * 256 ∧ ∀ i : Fin (6 * 256), (pt.getD i 0).natDegree ≤ p.h ∧
      ∀ b, b ∉ p.Ch → ∃ o, batch1Out ω s b r = some o ∧
        (pt.getD i 0).eval (helperPt b) = ((E (Key.rhoOf (Key.atZero 32 pr))).app o.s1 + o.s2) i := by
  obtain ⟨v, k, h1, h2, h3, h4⟩ := sealed_true hp hb hx hV
  obtain ⟨o, -, hv⟩ := keyAt_t hx ((List.prefix_append _ _).trans hV) h1
  have hl : v.length = 6 * 256 := by rw [hv, tList, List.length_map, List.length_ofFn]
  refine ⟨h2.trans hl, fun i => ⟨?_, fun b hbh => ?_⟩⟩
  · have := h3 i (by rw [hl]; exact i.2)
    rw [hv, tList, (getD_pairs _ i).1] at this
    exact this (by have := h_lt_M hp; omega)
  · obtain ⟨y, w, k', hy, hVy, hw, he⟩ := h4 b hbh
    obtain ⟨o', ho', hw'⟩ := keyAt_t hy hVy hw
    refine ⟨o', ho', (he i (by rw [hl]; exact i.2)).trans ?_⟩
    rw [hw', tList, (getD_pairs _ i).2]
    rfl

/-! ## The key at 0 -/

/-- The first `n` members outside `X` number `n` when there are that many. -/
theorem card_firstOut {m : ℕ} (X : Finset (Fin m)) {n : ℕ} (hn : n ≤ m - #X) : #(firstOut X n) = n := by
  let Y : Finset (Fin m) := univ \ X
  let rank (j : Fin m) : ℕ := #{i | i ∉ X ∧ i < j}
  have hY : #Y = m - #X := by rw [Finset.card_univ_sdiff, Fintype.card_fin]
  have hsub (j : Fin m) : ({i | i ∉ X ∧ i < j} : Finset (Fin m)) ⊆ Y := fun i hi => by
    simp only [Y, mem_sdiff, mem_univ, true_and]
    exact (mem_filter.1 hi).2.1
  have hmono : ∀ j ∈ Y, ∀ j' ∈ Y, j < j' → rank j < rank j' := by
    intro j hj j' _ hjj'
    have hjX : j ∉ X := (mem_sdiff.1 hj).2
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.trans hjj'⟩
    · have : j ∈ ({i | i ∉ X ∧ i < j'} : Finset (Fin m)) := by simp [hjX, hjj']
      have := hs this
      simp at this
  have hinj : Set.InjOn rank Y := by
    intro j hj j' hj' e
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd e (hmono j hj j' hj' h).ne
    · exact h
    · exact absurd e.symm (hmono j' hj' j hj h).ne
  have hlt : ∀ j ∈ Y, rank j < #Y := fun j hj => Finset.card_lt_card ⟨hsub j, fun hs => by
    have := hs hj
    simp at this⟩
  have himg : Y.image rank = range #Y := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hlt j hj)
    · rw [card_range, card_image_of_injOn hinj]
  have hfo : firstOut X n = Y.filter fun j => rank j < n := by
    ext j; simp [firstOut, Y, rank]
  have hfi : (Y.filter fun j => rank j < n).image rank = (Y.image rank).filter (· < n) := by
    rw [Finset.filter_image]
  rw [hfo, ← card_image_of_injOn (hinj.mono (filter_subset _ _)), hfi, himg]
  rw [show (range #Y).filter (· < n) = range n by ext x; simp only [mem_filter, mem_range]; omega, card_range]

/-- `J (h + 1)` has `h + 1` helpers. -/
theorem card_J (hp : p.Ok) : #(p.J (p.h + 1)) = p.h + 1 := by
  have hM := h_lt_M hp
  have hC : #p.Ch ≤ p.h := hp.2.2.2.2.1
  have h1 : #(firstOut p.Ch (p.h - #p.Ch)) = p.h - #p.Ch := card_firstOut _ (by omega)
  have h2 : #p.C' ≤ p.h := (Finset.card_union_le _ _).trans (by omega)
  exact card_firstOut _ (by omega)
theorem J_honest {n : ℕ} {b : Fin p.M} (hb : b ∈ p.J n) : b ∉ p.Ch := by
  simp only [Setup.J, firstOut, Setup.C', Finset.mem_filter, Finset.mem_union, not_or] at hb
  exact hb.2.1.1

/-- A polynomial of degree at most `h` through the honest helpers' values `v` has at 0 the weighted sum over `J (h + 1)`. -/
theorem sum_J (hp : p.Ok) {P : Fq[X]} (hP : P.natDegree ≤ p.h) {v : Fin p.M → Fq}
    (hv : ∀ b, b ∉ p.Ch → P.eval (helperPt b) = v b) :
    ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * v j = P.eval 0 := by
  refine sum_helperWeight_of_fit (by have := hp.1.small; omega) ?_ (fun j hj => hv j (J_honest hj)) 0
  rw [card_J hp]
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)

/-- The matrix acts linearly on weighted sums. -/
theorem app_sum {ι : Type} (A : Mat) (J : Finset ι) (w : ι → Fq) (v : ι → Vec 5 Fq) (c : Fin (6 * 256)) :
    A.app (fun i => ∑ j ∈ J, w j * v j i) c = ∑ j ∈ J, w j * A.app (v j) c := by
  simp only [Mat.app, ringMul, Finset.mul_sum]
  rw [Finset.sum_comm (s := J)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := J)]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring

/-- `ρ` and `t` as two sealed lists opened in a helper's view are the run's key. -/
theorem opened_eq_keyOf (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1}
    (hx : s.keyProc (.inl a) r = some x) {V' : List (Input 1)} {f pr pt : List Fq[X]}
    (hV : V' ++ [.listed f] ++ [.sealed pr] ++ [.sealed pt] <+: x.view) :
    ((Key.rhoOf (Key.atZero 32 pr), E (Key.rhoOf (Key.atZero 32 pr))), Key.atZero (6 * 256) pt) = keyOf E ω s r := by
  obtain ⟨-, h1⟩ := rho_true hp hb hx ((List.prefix_append _ _).trans hV)
  obtain ⟨-, h2⟩ := t_true hp hb hx hV
  have hρ : (fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * (batch1Out ω s j r).elim 0 (·.rho i)) =
      Key.atZero 32 pr := funext fun i => sum_J hp (h1 i).1 fun b hbh => by
    obtain ⟨o, ho, e⟩ := (h1 i).2 b hbh
    rw [e, ho]; rfl
  unfold keyOf
  dsimp only
  rw [hρ]
  refine Prod.ext rfl (funext fun i => ?_)
  have e := sum_J hp (h2 i).1 (v := fun b => (batch1Out ω s b r).elim 0 fun o =>
    ((E (Key.rhoOf (Key.atZero 32 pr))).app o.s1 + o.s2) i) fun b hbh => by
      obtain ⟨o, ho, e⟩ := (h2 i).2 b hbh
      rw [e, ho]; rfl
  change (pt.getD i 0).eval 0 = _
  dsimp only
  rw [← e, Pi.add_apply, app_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hbJ => ?_
  obtain ⟨o, ho, -⟩ := (h2 i).2 b (J_honest hbJ)
  rw [ho, ← mul_add]
  rfl

/-- What a helper keeps at its last echo or its pass, on a prefix of its view, holds the run's key. -/
theorem final_eq_keyOf (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1}
    (hx : s.keyProc (.inl a) r = some x) {W : List (Input 1)} (hW : W <+: x.view) {o : KeyOut p L sl}
    (ho : Final o (x.keyAt E sl ω W)) : ((o.rho, E o.rho), o.t) = keyOf E ω s r := by
  obtain ⟨W₁, U, o₁, hVe, -, hr⟩ := keyAt_split (keyProc_party hx).1 rfl (Or.inr ⟨o, ho⟩)
  rw [← hr] at ho
  obtain ⟨c, δ, f, pr, pt, U', hU, h1, h2, -⟩ := rest_final ho
  rw [h1, h2]
  refine opened_eq_keyOf hp hb hx (V' := .dealt :: .taken :: W₁ ++ [.listed c, .coin δ, .echoed]) (f := f)
    (List.IsPrefix.trans ⟨U', ?_⟩ hW)
  rw [hVe, hU]
  simp

/-- **What a helper will keep holds the run's key.** -/
theorem helperHeld_eq_keyOf (hp : p.Ok) (hb : Basic E sl ω s) {j : Fin p.M} {r : Run p} {o : KeyOut p L sl}
    (h : helperHeld E sl ω s j r = some o) : ((o.rho, E o.rho), o.t) = keyOf E ω s r := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, hf⟩ := lastOut_spec ho
  exact final_eq_keyOf hp hb hx hW hf
/-- **What a helper keeps holds the run's key.** -/
theorem helperKey_eq_keyOf (hp : p.Ok) (hb : Basic E sl ω s) {j : Fin p.M} {r : Run p} {o : KeyOut p L sl}
    (h : helperKey E sl ω s j r = some o) : ((o.rho, E o.rho), o.t) = keyOf E ω s r := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, hf⟩ := firstPass_spec ho
  exact final_eq_keyOf hp hb hx hW (Or.inr hf)

theorem eq_of_keyOf {k : (Rho × Mat) × Vec 6 Fq} {o o' : KeyOut p L sl} (h : ((o.rho, E o.rho), o.t) = k)
    (h' : ((o'.rho, E o'.rho), o'.t) = k) : o.rho = o'.rho ∧ o.t = o'.t := by
  have e := h.trans h'.symm
  exact ⟨congrArg (·.1.1) e, congrArg (·.2) e⟩
/-- **One key**: two helpers that keep a key of a run keep one `ρ` and one `t`. -/
theorem helperKey_agree (hp : p.Ok) (hb : Basic E sl ω s) {a c : Fin p.M} {r : Run p} {o o' : KeyOut p L sl}
    (h : helperKey E sl ω s a r = some o) (h' : helperKey E sl ω s c r = some o') : o.rho = o'.rho ∧ o.t = o'.t :=
  eq_of_keyOf (helperKey_eq_keyOf hp hb h) (helperKey_eq_keyOf hp hb h')
theorem helperHeld_agree (hp : p.Ok) (hb : Basic E sl ω s) {a c : Fin p.M} {r : Run p} {o o' : KeyOut p L sl}
    (h : helperHeld E sl ω s a r = some o) (h' : helperHeld E sl ω s c r = some o') : o.rho = o'.rho ∧ o.t = o'.t :=
  eq_of_keyOf (helperHeld_eq_keyOf hp hb h) (helperHeld_eq_keyOf hp hb h')

/-- A member of a signing batch holds its run's key. -/
theorem member_pk (hp : p.Ok) (hb : Basic E sl ω s) {rid : Rid p} {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y) :
    y.pk = ((keyOf E ω s rid.run).1.1, (keyOf E ω s rid.run).2) := by
  obtain ⟨h1, -, -, h4, -⟩ := State.member_spec hy
  obtain ⟨j, -, -, -, -, -, o, ho, hpk⟩ := hb.batches _ _ h1
  rw [hpk, ← h4, ← helperKey_eq_keyOf hp hb ho]
/-- The members of a signing batch hold one key. -/
theorem member_pk_agree (hp : p.Ok) (hb : Basic E sl ω s) {rid : Rid p} {a b : Fin p.M} {x y : Proc p p.κ}
    (hx : s.member rid a = some x) (hy : s.member rid b = some y) : y.pk = x.pk :=
  (member_pk hp hb hy).trans (member_pk hp hb hx).symm

/-! ## One view and one list -/

/-- Batch 1 reads no sealed list. -/
theorem keyBatch1_no_sealed {y : Proc p 1} {b : Fin p.M} {V W : List (Input 1)} {o : Option (Key.Out1 Fq)}
    (h : (keyBatch1 ω y b V).run W = .pass o) (u : List Fq[X]) : Input.sealed u ∉ W := by
  intro hm
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
  have hne := Plan.run_after_ne_stop (c := keyBatch1 ω y b V) (V := A) (e := .sealed u) (W := A ++ .sealed u :: B) ⟨B, by simp⟩
    (by rw [h]; trivial)
  cases hA : (keyBatch1 ω y b V).run A with
  | sealed v k => exact Shape.batch_not_sealed _ _ _ _ _ _ _ hA
  | _ => rw [hA] at hne; exact hne rfl

/-- A helper's key generation stands at `ρ`'s sealed list at one prefix of its view, and at `t`'s at one. -/
theorem sealed_prefix_unique {r : Run p} {c : Fin p.M} {y : Proc p 1} (hy : s.keyProc (.inl c) r = some y) {V V₂ : List (Input 1)}
    (hV : V <+: y.view) (hV₂ : V₂ <+: y.view) {w w₂ : List (Fq × ℕ)} {k k₂ : List Fq[X] → Plan 1 Fq (KeyOut p L sl)}
    (h : y.keyAt E sl ω V = .sealed w k) (h₂ : y.keyAt E sl ω V₂ = .sealed w₂ k₂)
    (hk : (∃ u, Input.sealed u ∈ V) ↔ ∃ u, Input.sealed u ∈ V₂) : V = V₂ := by
  obtain ⟨W₁, o, c₁, δ, f, ho, -, hc⟩ := keyAt_sealed hy hV h
  obtain ⟨W₂, o₂, c₂, δ₂, f₂, ho₂, -, hc₂⟩ := keyAt_sealed hy hV₂ h₂
  have p₁ : .dealt :: .taken :: W₁ <+: V := by
    rcases hc with ⟨e, -⟩ | ⟨pr, e, -⟩ <;> rw [e, List.append_assoc] <;> exact List.prefix_append _ _
  have p₂ : .dealt :: .taken :: W₂ <+: V₂ := by
    rcases hc₂ with ⟨e, -⟩ | ⟨pr, e, -⟩ <;> rw [e, List.append_assoc] <;> exact List.prefix_append _ _
  have tk : ∀ Y : List (Input 1), takesIn (Input.dealt :: .taken :: Y) = takesIn Y + 1 := fun Y => by simp [takesIn]
  have t₁ := takesIn_mono p₁
  have t₂ := takesIn_mono p₂
  rw [tk] at t₁ t₂
  have u₁ := keyBatch1_takes ho
  have u₂ := keyBatch1_takes ho₂
  have n₁ := keyBatch1_no_sealed ho
  have n₂ := keyBatch1_no_sealed ho₂
  rw [keyBatch1_congr y c (W' := V) (by omega) (by omega)] at ho₂
  have hW : W₁ = W₂ := by
    rcases List.prefix_or_prefix_of_prefix (p₁.trans hV) (p₂.trans hV₂) with h' | h'
    · obtain ⟨T, rfl⟩ := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h').2).2
      rw [Shape.run_append, ho] at ho₂
      rw [(pass_run ho₂ (by simp)).1, List.append_nil]
    · obtain ⟨T, rfl⟩ := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h').2).2
      rw [Shape.run_append, ho₂] at ho
      rw [(pass_run ho (by simp)).1, List.append_nil]
  subst hW
  have hl : V.length = V₂.length := by
    rcases hc with ⟨e, -⟩ | ⟨pr, e, -⟩ <;> rcases hc₂ with ⟨e₂, -⟩ | ⟨pr₂, e₂, -⟩
    · rw [e, e₂]; simp
    · obtain ⟨u, hu⟩ := hk.2 ⟨pr₂, by rw [e₂]; simp⟩
      rw [e] at hu
      simp [n₁ u] at hu
    · obtain ⟨u, hu⟩ := hk.1 ⟨pr, by rw [e]; simp⟩
      rw [e₂] at hu
      simp [n₁ u] at hu
    · rw [e, e₂]; simp
  exact (List.prefix_of_prefix_length_le hV hV₂ hl.le).eq_of_length hl

theorem eq_of_getD {ps ps' : List Fq[X]} {n : ℕ} (h : ps.length = n) (h' : ps'.length = n)
    (e : ∀ i : Fin n, ps.getD i 0 = ps'.getD i 0) : ps = ps' :=
  List.ext_getElem (h.trans h'.symm) fun i hi hi' => by
    have := e ⟨i, h ▸ hi⟩
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

/-- **One view and one list**: two helpers, the second honest, that accepted `ρ`'s sealed list (no sealed list before it in either
view), or both `t`'s (a sealed list before it in both), did so on one view and with the same polynomials. -/
theorem sealed_agree (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} {a c : Fin p.M} (hc : c ∉ p.Ch) {x y : Proc p 1}
    (hx : s.keyProc (.inl a) r = some x) (hy : s.keyProc (.inl c) r = some y) {V V₂ : List (Input 1)} {ps ps₂ : List Fq[X]}
    (hV : V ++ [.sealed ps] <+: x.view) (hV₂ : V₂ ++ [.sealed ps₂] <+: y.view)
    (hk : (∃ u, Input.sealed u ∈ V) ↔ ∃ u, Input.sealed u ∈ V₂) : V = V₂ ∧ ps = ps₂ := by
  obtain ⟨v, k, h1, -, -, h4⟩ := sealed_true hp hb hx hV
  obtain ⟨y', w, k', hy', hVy, hw, -⟩ := h4 c hc
  obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
  obtain ⟨v₂, k₂, h1₂, -⟩ := sealed_true hp hb hy hV₂
  obtain rfl := sealed_prefix_unique hy hVy ((List.prefix_append _ _).trans hV₂) hw h1₂ hk
  refine ⟨rfl, ?_⟩
  have hh := hp.h_lt_honest
  obtain ⟨W₁, o, c₁, δ, f, -, -, ⟨e, -⟩ | ⟨pr, e, -⟩⟩ := keyAt_sealed hy hVy hw
  · rw [e] at hV hV₂
    obtain ⟨l₁, r₁⟩ := rho_true hp hb hx hV
    obtain ⟨l₂, r₂⟩ := rho_true hp hb hy hV₂
    refine eq_of_getD l₁ l₂ fun i => eq_of_honest hp ((r₁ i).1.trans_lt hh) ((r₂ i).1.trans_lt hh) fun b hbh => ?_
    obtain ⟨o₁, ho₁, e₁⟩ := (r₁ i).2 b hbh
    obtain ⟨o₂, ho₂, e₂⟩ := (r₂ i).2 b hbh
    rw [e₁, e₂, Option.some.inj (ho₁.symm.trans ho₂)]
  · rw [e] at hV hV₂
    obtain ⟨l₁, r₁⟩ := t_true hp hb hx hV
    obtain ⟨l₂, r₂⟩ := t_true hp hb hy hV₂
    refine eq_of_getD l₁ l₂ fun i => eq_of_honest hp ((r₁ i).1.trans_lt hh) ((r₂ i).1.trans_lt hh) fun b hbh => ?_
    obtain ⟨o₁, ho₁, e₁⟩ := (r₁ i).2 b hbh
    obtain ⟨o₂, ho₂, e₂⟩ := (r₂ i).2 b hbh
    rw [e₁, e₂, Option.some.inj (ho₁.symm.trans ho₂)]
end GyreHelped.Engine.OneKey
