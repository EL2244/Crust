import Ml87.Glaze.Centred.Proof.Plants.RareTame
-- A copy of `Glaze.Centred.Proof.Plants.RareOps` at the constants of ML-DSA-87.
/-! # The calls of the machine at the last two levels -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rarely
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr c c' : ℕ} {z : Stock Γ π R₀} {X X' : Fin R → Full Γ} {m m' m'' : Mach π D R}

/-- Numbers lie under the count, and no two names have one number. -/
def Numbered (m : Mach π D R) : Prop := ∀ sid k, m.number sid = some k → k < m.count ∧ ∀ sid', m.number sid' = some k → sid' = sid
/-- Numbers and first lists stay, and the count and the hashed records grow by at most `c`. -/
structure Grow (c : ℕ) (m m' : Mach π D R) : Prop where
  numbered : Numbered m → Numbered m'
  number : ∀ sid k, m.number sid = some k → m'.number sid = some k
  echo : ∀ sid, m.echo sid ≠ none → m'.echo sid ≠ none
  count : m'.count ≤ m.count + c
  asked : m'.asked.encard ≤ m.asked.encard + c
def Calm (m m' : Mach π D R) : Prop := m'.number = m.number ∧ m'.echo = m.echo ∧ m'.count = m.count ∧ m'.asked = m.asked
theorem Calm.refl (m : Mach π D R) : Calm m m := ⟨rfl, rfl, rfl, rfl⟩
theorem Calm.grow (h : Calm m m') : Grow c m m' := by
  obtain ⟨a, b, d, e⟩ := h
  exact ⟨by simp only [Numbered, a, d]; exact id, by simp [a], by simp [b], by simp [d], by simp [e]⟩
theorem Grow.trans (h : Grow c m m') (h' : Grow c' m' m'') {d} (le : c + c' ≤ d) : Grow d m m'' :=
  ⟨h'.1 ∘ h.1, fun _ _ e => h'.2 _ _ (h.2 _ _ e), fun _ e => h'.3 _ (h.3 _ e), by have := h.4; have := h'.4; omega,
    h'.5.trans ((add_le_add_left h.5 _).trans (by rw [add_assoc]; gcongr; exact_mod_cast le))⟩
theorem grow_insert {x} (h : m'.number = m.number ∧ m'.echo = m.echo ∧ m'.count = m.count ∧ m'.asked = insert x m.asked) : Grow 1 m m' := by
  obtain ⟨a, b, d, e⟩ := h
  exact ⟨by simp only [Numbered, a, d]; exact id, by simp [a], by simp [b], by simp [d], e ▸ Set.encard_insert_le ..⟩
/-- The records that the notes after a call add. -/
def extra : Inner π Γ → ℕ | .ora _ | .act _ _ (.ora _) | .act _ _ (.store ..) => 1 | _ => 0
theorem grow_after (y : Inner π Γ) (a : y.Ans) : Grow (extra y) m (m.after C y a) := by
  have note (y : Ora₅ π Γ.ρ) : Grow 1 m (m.note y) := by cases y <;> first | exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩ | exact grow_insert ⟨rfl, rfl, rfl, rfl⟩
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  · exact note y
  · cases x <;> exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  · cases x with
    | ora y => exact note y
    | store => exact grow_insert ⟨rfl, rfl, rfl, rfl⟩
    | meet => simp only [Mach.after]; split <;> exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
    | _ => exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  · exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  · exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩

theorem quiet_offer (x : Offer D R) (h : ¬ Loud (π := π) (.ext (.inl x))) : Quiet (fun _ => True) (offer x : Code π D R _) := .call h
theorem quiet_asking {j} (h : Calm m m') (c x) : Quiet (Calm m ·.2) (asking C j c x m') := by
  have own (x : Ask₅ Γ π) : Quiet (Calm m ·.2) ((fun r => (r.1, { m' with register := r.2 })) <$> register (· ∈ C) c x m'.register : Code π D R _) :=
    .all (by cases x <;> [trivial; trivial; exact .map (.sample _)]) fun _ => h
  cases x with
  | coins kid y => exact .elim (own _) fun k => .seq (quiet_offer (.inr (k, .inl (.inl (.ideal c y)))) id) fun _ => .elim (own _) fun _ => h
  | _ => exact own _
theorem quiet_agreeing {j} (h : Calm m m') (i r out l) : Quiet (Calm m ·.2) (agreeing C U j X i r out l m') :=
  .ite (fun _ => .all (quiet_fetch _ _ (.agree ..)) fun _ => h) fun _ => .ite (fun _ => .all (quiet_fetch _ _ (.agree ..)) fun _ => h) fun _ =>
    .all (.elim (.map (.sample _)) fun _ => trivial) fun _ => h
theorem quiet_numbering {j} (sid cms) : Quiet (Grow 1 m) (numbering C U j X sid cms m) := by
  unfold numbering; split
  · next h =>
    have g (coins) : Grow 1 m { m with count := m.count + 1, number := update m.number sid (some ⟨_, h.2.2⟩), coins := coins } := by
      refine ⟨fun a s k e => ?_, fun s k e => (update_of_ne (fun c => by rw [c, h.2.1] at e; cases e) ..).trans e, fun _ => id, le_rfl, le_self_add⟩
      have new (s') (e : update m.number sid (some ⟨_, h.2.2⟩) s' = some k) : s' = sid ∧ k.val = m.count ∨ m.number s' = some k := by
        by_cases c : s' = sid
        · subst c; rw [update_self] at e; cases e; exact .inl ⟨rfl, rfl⟩
        · rw [update_of_ne c] at e; exact .inr e
      refine ⟨?_, fun s' e' => ?_⟩
      · rcases new s e with ⟨-, b⟩ | b
        exacts [b.le.trans_lt (Nat.lt_succ_self _), (a s k b).1.trans (Nat.lt_succ_self _)]
      · rcases new s e with ⟨d, b⟩ | b <;> rcases new s' e' with ⟨d', b'⟩ | b'
        exacts [d'.trans d.symm, ((a _ k b').1.ne b).elim, ((a _ k b).1.ne b').elim, (a _ k b).2 _ b']
    exact .seq (quiet_safe .peek) fun _ => .ite (fun _ => .seq (.sample _) fun _ => .seq (.across fun _ => .ite (fun _ => trivial) fun _ =>
      .elim trivial fun _ => .map (quiet_safe (.root ..))) fun _ => .all (quiet_safe (.put ..)) fun _ => g _) fun _ => g _
  · exact (Calm.refl m).grow
theorem quiet_naming (r k) : Quiet (fun m' => Grow 1 m m') (naming C U 6 X r k m) := by
  unfold naming; dsimp only; split
  · refine .seq (quiet_safe (.pub (.list ..))) fun _ => .seq (quiet_stopIf (by simp)) fun _ => .seq (quiet_safe (.pub (.id _))) fun kid => .seq (quiet_stopIf fun _ => rfl) fun _ => ?_
    exact .seq (.across fun _ => .ite (fun _ => quiet_safe (.root ..)) fun _ => trivial) fun _ => .seq (quiet_safe (.put ..)) fun _ => grow_insert ⟨rfl, rfl, rfl, rfl⟩
  · exact (Calm.refl m).grow
theorem naming_last (r k) : naming C U 7 X r k m = naming C U 6 X r k m := by simp [naming]
theorem grow_echo (sid e p) : Grow 0 m { m with echo := update m.echo sid (some e), parts := p } :=
  ⟨id, fun _ _ => id, fun s a => by by_cases c : s = sid <;> simp [c, update_of_ne, a], le_rfl, le_self_add⟩
/-- The call is the first opening on the name with the number `k`. -/
def Aims (k : Fin R) (y : Inner π Γ) (m : Mach π D R) : Prop := ∃ i run r, y = .act i run (.open r) ∧ m.echo r.sid = none ∧ m.number r.sid = some k
/-- That opening is past. -/
def Past (k : Fin R) (m : Mach π D R) : Prop := ∃ sid, m.number sid = some k ∧ m.echo sid ≠ none
theorem guess_fixing {r : Run π Γ.ρ} {k} (h : m.number r.sid = some k) :
    Guess k m.asked (fun m' => Grow 1 m m' ∧ m'.echo r.sid ≠ none) (fixing C U 6 X r m) (fixing C U 7 X r m) := by
  refine .first _ _ _ (quiet_safe .peek) fun T => ?_
  simp only [h, Nat.reduceLeDiff, if_true, if_false, naming_last, Nat.reduceEqDiff, decide_true, decide_false]
  refine .first _ _ _ (.across fun _ => .ite (fun _ => quiet_fetch _ _ (.mask ..)) fun _ => trivial) fun _ => .shift _ _ fun y => ?_
  exact .seq trivial fun _ => .seq (.sample _) fun _ => (quiet_naming r k).mono fun m' g => ⟨(grow_echo ..).trans g le_rfl, g.echo _ (by simp)⟩
theorem guess_machine {k y} (h : Aims k y m) :
    Guess k m.asked (fun r => Grow (cost y) m r.2 ∧ Past k r.2) (machine test C U n Qr 6 z X y m) (machine test C U n Qr 7 z X y m) := by
  obtain ⟨i, run, r, rfl, e, h⟩ := h
  simp only [machine, Nat.reduceLeDiff, true_and]; split
  · exact .halt
  simp only [answer, acting, e, Nat.reduceLeDiff, if_true, if_false, map_eq_pure_bind, bind_assoc]
  refine (guess_fixing h).next fun m' g => .seq (.sample _) fun _ => .seq (quiet_safe (.put ..)) fun _ => ?_
  simp only [pure_bind]
  exact ⟨g.1.trans (grow_after (C := C) (.act i run (.open r)) 0) (by simp [extra, cost]), r.sid, g.1.number _ _ h, g.2⟩
theorem quiet_answer {y} (h : ∀ k, ¬ Aims k y m) : Quiet (fun r => Grow (cost y - extra y) m r.2) (answer test C U 6 z X y m) := by
  have calm := (Calm.refl m).grow (c := cost y - extra y)
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact .all (quiet_offer (.inl y) id) fun _ => calm
  · exact .all (quiet_safe (.pub _)) fun _ => calm
  · exact (quiet_asking (.refl m) c x).mono fun _ h => h.grow
  swap
  · exact calm
  swap
  · simp only [answer, Nat.reduceLeDiff, if_false]
    exact .all (.elim trivial fun _ => .call id) fun _ => calm
  cases x with
  | ora y => exact .all (quiet_safe (.pub _)) fun _ => calm
  | describe => exact (quiet_asking (j := 6) (.refl m) _ .describe).mono fun _ h => h.grow
  | toss | commit => exact .all (.sample _) fun _ => calm
  | deal => exact .seq (quiet_stopIf (by simp)) fun _ => .all (quiet_safe (.deal ..)) fun _ => calm
  | greet => exact .seq (quiet_stopIf (by simp)) fun _ => .all (quiet_safe (.greet ..)) fun _ => calm
  | take => exact .all (quiet_safe (.take ..)) fun _ => calm
  | meet => exact .all (quiet_safe (.meet ..)) fun _ => calm
  | coin r =>
    refine .seq (.sample _) fun c => .seq (quiet_safe (.put ..)) fun _ => ?_
    simp only [pure_bind]
    refine .seq (quiet_stopIf fun _ => rfl) fun _ => .map ((quiet_numbering ..).mono fun _ g => ?_)
    refine Grow.trans (c := 0) ?_ g (by simp [cost, extra])
    exact Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  | draw r coins =>
    exact .seq (quiet_safe (.pub (.toss ..))) fun _ => .seq (quiet_safe (.pub (.matrix _))) fun _ => .seq (quiet_stopIf fun _ => rfl) fun _ =>
      .elim calm fun k => .all (quiet_offer (.inr (k, .inr i)) id) fun _ => calm
  | agree r l => exact (quiet_agreeing (j := 6) (.refl m) i r true l).mono fun _ h => h.grow
  | check r agree => exact .map (.mono (.serve (I := Calm m) (fun l _ h => quiet_agreeing h ..) _ (.refl m)) fun _ => Calm.grow)
  | «open» r =>
    simp only [answer, acting, Nat.reduceLeDiff, if_false]
    refine .ite (fun e => .bind (P := Grow 0 m) (.seq (quiet_safe .peek) fun T => ?_) fun m' g => ?_) fun _ => ?_
    · simp only [show m.number r.sid = none from Option.eq_none_iff_forall_ne_some.2 fun k a => h k ⟨i, run, r, rfl, e, a⟩, ite_self]
      exact grow_echo ..
    · exact .seq (.sample _) fun _ => .all (quiet_safe (.put ..)) fun _ => g.trans (c' := 0) (Calm.refl _).grow (Nat.zero_le _)
    · rw [pure_bind]; exact .seq (.sample _) fun _ => .all (quiet_safe (.put ..)) fun _ => calm
  | store =>
    refine .seq (quiet_safe (.pub (.list ..))) fun _ => .seq (quiet_safe (.pub (.id _))) fun _ => .seq (quiet_stopIf fun _ => rfl) fun _ => ?_
    simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, false_and, if_false]; exact calm
  | sign t => exact .all (.closed _) fun _ => Calm.grow ⟨rfl, rfl, rfl, rfl⟩
  | verify | load => exact calm
  | session kid y => exact .elim calm fun k => .all (quiet_offer (.inr (k, .inl (.inl (.step i run y)))) id) fun _ => calm
theorem extra_le (y : Inner π Γ) : extra y ≤ cost y := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> [skip; skip; skip; cases x; skip; skip] <;> simp [extra, cost]
theorem quiet_machine {y} (h : ∀ k, ¬ Aims k y m) : Quiet (fun r => Grow (cost y) m r.2) (machine test C U n Qr 6 z X y m) :=
  .ite (fun _ => quiet_stop) fun _ => .map ((quiet_answer h).mono fun _ g => g.trans (grow_after ..) (Nat.sub_add_cancel (extra_le y)).le)
theorem machine_last {y} (h : ∀ k, ¬ Aims k y m) : machine test C U n Qr 7 z X y m = machine test C U n Qr 6 z X y m := by
  suffices answer test C U 7 z X y m = answer test C U 6 z X y m by simp only [machine, this, Nat.reduceLeDiff]
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> try rfl
  cases x with
  | deal | greet | store | draw => simp only [answer, acting, Nat.reduceLeDiff, Nat.reduceEqDiff, false_and, true_and, if_true, if_false]
  | «open» r =>
    simp only [answer, acting, Nat.reduceLeDiff, if_false]; split
    · next e => simp only [fixing, show m.number r.sid = none from Option.eq_none_iff_forall_ne_some.2 fun k a => h k ⟨i, run, r, rfl, e, a⟩, ite_self]
    · rfl
  | _ => rfl
/-- The machine reads of the deals what they show at the start. -/
theorem machine_shows (e : shows C U X = shows C U X') : machine (D := D) test C U n Qr 6 z X = machine test C U n Qr 6 z X' := by
  funext y m
  suffices answer test C U 6 z X y m = answer test C U 6 z X' y m by simp only [machine, this]
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  rotate_left 4
  · rfl
  · simp only [answer, Nat.reduceLeDiff, if_false]; rw [e]
  iterate 3 rfl
  have ag : agreeing (π := π) (D := D) C U 6 X = agreeing C U 6 X' := by funext; simp only [agreeing, Nat.reduceLeDiff, if_false]; rw [e]
  cases x with
  | coin | draw | «open» => simp only [answer, acting, numbering, fixing, naming, Nat.reduceLeDiff, if_true, if_false]; rw [e]
  | commit | agree | check | store => simp only [answer, acting, ag, Nat.reduceLeDiff, Nat.reduceEqDiff, false_and, if_true, if_false]
  | _ => rfl

end Glaze.Game.Generated.Plants.Rarely
