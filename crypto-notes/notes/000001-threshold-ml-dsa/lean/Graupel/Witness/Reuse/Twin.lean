import Graupel.Witness.Reuse.Real
/-! # Graupel: two games side by side, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {α β γ δ : Type} {g : (z : Oracle) → z.Ans}

/-! ## Programs side by side -/
variable (g) in
/-- Each event after p is at most as likely as an event after p' that holds at least as often on related results. -/
def Twin (p : Prog Oracle Oracle.Ans α) (p' : Prog Oracle Oracle.Ans β) (R : α → β → Prop) : Prop :=
  ∀ f f', (∀ a b, R a b → fixed g (f a) True ≤ fixed g (f' b) True) → fixed g (p >>= f) True ≤ fixed g (p' >>= f') True
variable {p : Prog Oracle Oracle.Ans α} {p' : Prog Oracle Oracle.Ans β} {R R' : α → β → Prop}
theorem Twin.mono (h : Twin g p p' R) (l : ∀ a b, R a b → R' a b) : Twin g p p' R' := fun f f' u => h f f' fun a b r => u a b (l a b r)
theorem Twin.bind {k : α → Prog Oracle Oracle.Ans γ} {k' : β → Prog Oracle Oracle.Ans δ} {S} (h : Twin g p p' R)
    (h' : ∀ a b, R a b → Twin g (k a) (k' b) S) : Twin g (p >>= k) (p' >>= k') S := fun f f' u => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h _ _ fun a b r => h' a b r f f' u
theorem twin_pure {a : α} {b : β} (h : R a b) : Twin g (pure a) (pure b) R := fun _ _ u => u a b h
theorem twin_self (p : Prog Oracle Oracle.Ans α) : Twin g p p Eq := fun _ _ u => fixed_mono (sure_all _ fun a => u a a rfl)
theorem Twin.sure {P P'} (h : Twin g p p' R) (l : Sure g p P) (l' : Sure g p' P') :
    Twin g p p' fun a b => R a b ∧ P a ∧ P' b := fun f f' u => by
  refine (fixed_mono (f' := fun a => if P a then f a else pure False) (l.mono fun a v => by rw [if_pos v])).trans
    ((h _ (fun b => if P' b then f' b else pure True) fun a b r => ?_).trans (fixed_mono (l'.mono fun b v => by rw [if_pos v])))
  split_ifs with v v' v'
  · exact u a b ⟨r, v, v'⟩
  · exact (PMF.coe_le_one ..).trans_eq (fixed_one (p := pure True) trivial).symm
  all_goals exact (fixed_zero (p := pure False) id).trans_le zero_le

/-! ## Moves side by side -/
variable {E : Evaluator} {F : Primitives E} {T N n n' run : ℕ} {st st' : State E → ℕ → Input → Code E (Output × State E)}
  {C : Finset Party} {pub : Table} {x x' : Command types ⊕ Input}
theorem serve_asks (p : Prog Oracle Oracle.Ans α) (w : ConfOf F T N st) :
    (asksOf F T N st p).serve (modelOf F T N st).answer w = (·, w) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem serve_link (p : Prog Oracle Oracle.Ans α) (bad i) :
    (onOracles p).serve ((schemeOf F T N st).link bad i) () = (·, ()) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
variable (F st) in
/-- What a party does with a command or a message. -/
def acts (s : State E) (run : ℕ) (x : Command types ⊕ Input) : Prog Oracle Oracle.Ans ((Output × List (Note types)) × State E) :=
  (input s.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, notes y.1), y.2)) <$> (st s run x).via (primitives F s.secrets.keys)
theorem answer_eq {w : ConfOf F T N st} {i}
    (ok : ¬ w.log.Corrupt i ∧ (modelOf F T N st).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)) :
    (modelOf F T N st).answer (.step i run x) w = sample (pure ()) >>= fun _ => acts F st (w.state i) run x >>= fun y =>
      pure (some y.1, ⟨w.log.add (.step i run x y.1.1 y.1.2), update w.state i y.2, ()⟩) := by
  unfold Model.answer
  dsimp only
  refine (if_pos ok).trans <| bind_congr fun _ => (congrArg (· >>= _) (serve_link (acts F st (w.state i) run x) ..)).trans ?_
  rw [map_eq_pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => (pure_bind ..).trans (by dsimp only; congr; exact Subsingleton.elim ..))
theorem twin_round (l : List Party) (nd : l.Nodup) {w : ConfOf F T N st} {w' : ConfOf F T N st'} {cmd cmd'}
    (sh : ShapeOf pub C n cmd w.log) (sh' : ShapeOf pub C n cmd' w'.log) (small : n + l.length ≤ 2 ^ 40) (good : ∀ j ∈ l, j ∉ C)
    (fresh : x.isLeft → ∀ j ∈ l, ∀ c, ¬ cmd j run c) (fresh' : x'.isLeft → ∀ j ∈ l, ∀ c, ¬ cmd' j run c)
    (same : ∀ j, w'.state j = w.state j) (eq : ∀ j ∈ l, acts F st' (w.state j) run x' = acts F st (w.state j) run x) :
    Twin g ((roundOf F T N st run x l).serve (modelOf F T N st).answer w)
      ((roundOf F T N st' run x' l).serve (modelOf F T N st').answer w') fun r r' => r'.1 = r.1 ∧ ∀ j, r'.2.state j = r.2.state j := by
  induction l generalizing w w' n cmd cmd' with
  | nil => exact twin_pure ⟨rfl, same⟩
  | cons i l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {j} (m : j ∈ l) : j ≠ i := fun e => out (e ▸ m)
    simp only [List.length_cons] at small
    unfold roundOf
    rw [serve_bindOf, serve_bindOf]
    refine Twin.bind (R := fun r r' => ∃ y : (Output × List (Note types)) × State E,
      r = (some y.1, ⟨w.log.add (.step i run x y.1.1 y.1.2), update w.state i y.2, ()⟩) ∧
      r' = (some y.1, ⟨w'.log.add (.step i run x' y.1.1 y.1.2), update w'.state i y.2, ()⟩)) ?_ ?_
    · show Twin g ((modelOf F T N st).answer (.step i run x) w >>= pure) ((modelOf F T N st').answer (.step i run x') w' >>= pure) _
      rw [bind_pure, bind_pure, answer_eq ⟨mt (sh.corrupt i).1 (good i (.head _)), allows_shortOf (by have := sh.short; omega) ..,
        fun u c s => fresh u i (.head _) c (sh.started _ _ _ s)⟩, answer_eq ⟨mt (sh'.corrupt i).1 (good i (.head _)),
        allows_shortOf (by have := sh'.short; omega) .., fun u c s => fresh' u i (.head _) c (sh'.started _ _ _ s)⟩, same i,
        eq i (.head _)]
      exact (twin_self _).bind fun _ _ _ => (twin_self _).bind fun y _ e => e ▸ twin_pure ⟨y, rfl, rfl⟩
    rintro _ _ ⟨y, rfl, rfl⟩
    rw [serve_bindOf, serve_bindOf]
    refine (ih nd (cmd := fun j r c => cmd j r c ∨ j = i) (cmd' := fun j r c => cmd' j r c ∨ j = i)
      ((sh.more le_rfl fun _ _ _ => .inl).add fun _ _ => .inr rfl) ((sh'.more le_rfl fun _ _ _ => .inl).add fun _ _ => .inr rfl)
      (by omega) (fun j m => good j (.tail _ m)) (fun u j m c v => v.elim (fresh u j (.tail _ m) c) (other m))
      (fun u j m c v => v.elim (fresh' u j (.tail _ m) c) (other m)) (fun j => ?_) fun j m => ?_).bind
      fun r r' e => twin_pure ⟨congrArg (update · i _) e.1, e.2⟩
    · show update w'.state i y.2 j = update w.state i y.2 j
      rw [funext same]; rfl
    · exact (congrArg (fun s : State E => acts F st' s run x' = acts F st s run x) (update_of_ne (other m) ..)).mpr (eq j (.tail _ m))

/-! ## Coordinators side by side -/
variable {cmd cmd' cmd₂ cmd₂' : Party → ℕ → Command types → Prop} {w : ConfOf F T N st} {w' : ConfOf F T N st'}
/-- The two games have the same states, and short logs. -/
def Level (pub : Table) (C : Finset Party) (n : ℕ) (cmd cmd' : Party → ℕ → Command types → Prop) (w : ConfOf F T N st)
    (w' : ConfOf F T N st') : Prop :=
  ShapeOf pub C n cmd w.log ∧ ShapeOf pub C n cmd' w'.log ∧ ∀ j, w'.state j = w.state j
variable (g) in
/-- The two coordinators give the same result, and end in related states. -/
def Alike (p : PlayerOf F T N st α) (p' : PlayerOf F T N st' α) (w : ConfOf F T N st) (w' : ConfOf F T N st')
    (L : α → ConfOf F T N st → ConfOf F T N st' → Prop) : Prop :=
  Twin g (p.serve (modelOf F T N st).answer w) (p'.serve (modelOf F T N st').answer w') fun r r' => r'.1 = r.1 ∧ L r.1 r.2 r'.2
theorem Alike.bind {p : PlayerOf F T N st α} {p' : PlayerOf F T N st' α} {k : α → PlayerOf F T N st β} {k' : α → PlayerOf F T N st' β}
    {L L'} (h : Alike g p p' w w' L) (h' : ∀ a v v', L a v v' → Alike g (k a) (k' a) v v' L') :
    Alike g (p >>= k) (p' >>= k') w w' L' := by
  unfold Alike
  rw [serve_bindOf, serve_bindOf]
  exact Twin.bind h fun r r' e => e.1 ▸ h' r.1 r.2 r'.2 e.2
theorem alike_pure {a : α} {L : α → ConfOf F T N st → ConfOf F T N st' → Prop} (h : L a w w') :
    Alike g (pure a) (pure a) w w' L := twin_pure ⟨rfl, h⟩
theorem alike_asks (p : Prog Oracle Oracle.Ans α) {L : ConfOf F T N st → ConfOf F T N st' → Prop} (h : L w w') :
    Alike g (asksOf F T N st p) (asksOf F T N st' p) w w' fun _ => L := by
  unfold Alike
  rw [serve_asks, serve_asks, map_eq_pure_bind, map_eq_pure_bind]
  exact (twin_self p).bind fun _ _ e => twin_pure ⟨e.symm, h⟩
theorem alike_round {S : Finset Party} (h : Level pub C n cmd cmd' w w') (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    (fresh : x.isLeft → ∀ j c, ¬ cmd j run c) (fresh' : x'.isLeft → ∀ j c, ¬ cmd' j run c)
    (more : ∀ i r c, cmd i r c → cmd₂ i r c) (more' : ∀ i r c, cmd' i r c → cmd₂' i r c)
    (u : ∀ j ∈ S, ∀ c, x = .inl c → cmd₂ j run c) (u' : ∀ j ∈ S, ∀ c, x' = .inl c → cmd₂' j run c)
    (eq : ∀ j ∈ S, acts F st' (w.state j) run x' = acts F st (w.state j) run x) :
    Alike g (roundOf F T N st run x S.toList) (roundOf F T N st' run x' S.toList) w w' fun _ => Level pub C (n + 128) cmd₂ cmd₂' := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  exact ((twin_round S.toList S.nodup_toList h.1 h.2.1 (by omega) (fun j m => good j (mem_toList.1 m)) (fun l j _ => fresh l j)
    (fun l j _ => fresh' l j) h.2.2 fun j m => eq j (mem_toList.1 m)).sure
    (round_shapeOf S.toList (h.1.more le_rfl more) fun j m => u j (mem_toList.1 m))
    (round_shapeOf S.toList (h.2.1.more le_rfl more') fun j m => u' j (mem_toList.1 m))).mono
    fun _ _ e => ⟨e.1.1, e.2.1.more (by omega) fun _ _ _ => id, e.2.2.more (by omega) fun _ _ _ => id, e.1.2⟩
theorem acts_agree (ag : Agrees st) {s : State E} (h : ∀ sg rid I m, input s.secrets x ≠ some (.sign sg rid I m)) :
    acts F st s run x = acts F step s run x := by
  unfold acts
  cases e : input s.secrets x with
  | none => rfl
  | some y => exact congrArg (fun p => _ <$> Prog.via _ p) (ag s run y fun _ _ _ _ n => h _ _ _ _ (n ▸ e))
theorem alike_message {S : Finset Party} {y : Input} (ag : Agrees st) (ag' : Agrees st') (h : Level pub C n cmd cmd' w w')
    (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C) :
    Alike g (roundOf F T N st run (.inr y) S.toList) (roundOf F T N st' run (.inr y) S.toList) w w'
      fun _ => Level pub C (n + 128) cmd cmd' := by
  have no (p sg rid I m) : input p (.inr y) ≠ some (.sign sg rid I m) := by cases y <;> nofun
  exact alike_round (x := .inr y) (x' := .inr y) h small good nofun nofun (fun _ _ _ => id) (fun _ _ _ => id) (fun _ _ => nofun)
    (fun _ _ => nofun) fun _ _ => (acts_agree ag' (no _)).trans (acts_agree ag (no _)).symm
theorem alike_prepare {t : Task} (ag : Agrees st) (ag' : Agrees st') (h : Level pub C 128 (fun _ _ _ => False) (fun _ _ _ => False) w w')
    (good : ∀ j ∈ t.signers, j ∉ C) : Alike g (prepareOf F T N st t) (prepareOf F T N st' t) w w'
      fun _ => Level pub C 640 (Began t) (Began t) :=
  (alike_round (cmd₂ := Began t) (cmd₂' := Began t) h (by omega) good (fun _ _ _ => id) (fun _ _ _ => id) nofun nofun
    (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩) (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩)
    fun _ _ => (acts_agree ag' fun _ _ _ _ e => by cases Option.some.inj e).trans
      (acts_agree ag fun _ _ _ _ e => by cases Option.some.inj e).symm).bind fun _ _ _ h =>
  (alike_message ag ag' h (by omega) good).bind fun _ _ _ h => (alike_message ag ag' h (by omega) good).bind fun _ _ _ h =>
  (alike_message ag ag' h (by omega) good).bind fun _ _ _ h => alike_pure h
end Graupel.Reuse
