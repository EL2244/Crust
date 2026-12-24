import Refine.MoulinBlock.Proof.Attempts
import Refine.MoulinBlock.Proof.Feed
/-! # The machines on code follow the model's -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided moulin_mpc Finset Classical Function
open _root_.MoulinUnaided (Auth Attempt assemble Accepted group)
open Refine.MoulinUnaided (Setup Setting Gives SentVIs Word must must_eq must_of KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
namespace Played
variable (σ : Setup) (i n : ℕ) (m : Machine)

theorem sh_eq (o : ℕ) : (dealt m o).1 + (sums m o).1 = m.sh o := by
  unfold dealt sums Machine.sh; cases m.stored o <;> simp
theorem sq_eq (o : ℕ) : (dealt m o).2.1 + modq (sums m o).2 = m.sq o := by
  unfold dealt sums Machine.sq; cases m.stored o
  · funext j; simp [modq]
  · rfl
section
variable [X : Ext]
omit g in
theorem rho_eq {I} (sd) : @must _ I (rhoOf σ sd) = sd.rho := must_eq (MoulinUnaided.Code.rhoOf_eq σ sd)
theorem listing_eq (me sid sd u) : must (MoulinUnaided.Code.listing σ (keyed me) (weights σ sid sd u)) = listing u me.dealt.2 :=
  must_eq (MoulinUnaided.Code.listing_eq σ (MoulinUnaided.Code.weights_are σ _ _ _) _)
theorem conforms_eq {c} (h : Sized (committee c)) (sid sd u D a db Xi l) :
    must (conforms σ (weights σ sid sd u) D a db Xi (committee c) l) = Conforms c u Xi (dqOf D a) l :=
  must_eq (MoulinUnaided.Code.conforms_eq σ (MoulinUnaided.Code.weights_are σ _ _ _) _ _ _ _ h _)
theorem first_eq {I me} (fit : KeyingFits (keyed me)) (first gen l dealt D₀) :
    renamed (@must _ I (firstMessage σ (keyed me) first gen l dealt D₀)) = me.keying.first gen me.wide (l • (dealt + D₀)) := by
  rw [must_eq (MoulinUnaided.Code.firstMessage_eq σ _ fit _ _ _ _)]; exact renamed_first ..
theorem seed_eq {I me} (fit : KeyingFits (keyed me)) (first gen) : renamed (@must _ I (seed σ (keyed me) first gen)) = me.keying.seed := by
  rw [must_eq (MoulinUnaided.Code.seed_eq σ _ fit _)]; exact renamed_seed _
theorem opened_eq {I me} (fit : KeyingFits (keyed me)) (first gen sid sd u rho A D a db) :
    renamed (@must _ I (opened σ (keyed me) first gen (weights σ sid sd u) rho A D a db)) = me.keying.opened gen u A +
      if first then Field.opened.of (fun ι => group (shift u (if gen then 0 else D) db) ι, 0) else 0 := by
  rw [must_eq (MoulinUnaided.Code.opened_eq σ _ fit _ (MoulinUnaided.Code.weights_are σ _ _ _) _ _ _ _ _), renamed_add]
  refine congrArg₂ _ (renamed_opened _) ?_
  cases first
  exacts [renamed_zero, renamed_opened _]
theorem openedCheck_eq {I me} (fit : KeyingFits (keyed me)) (first gen sid sd u rho A D a db Xi b t) :
    @must _ I (openedCheck σ (keyed me) first gen (weights σ sid sd u) rho A D a db Xi b t) =
      me.keying.openedCheck gen u A (Xi - shift u (if gen then 0 else D) db) b t :=
  must_eq (MoulinUnaided.Code.openedCheck_eq σ _ fit _ (MoulinUnaided.Code.weights_are σ _ _ _) _ _ _ _ _ _ _ _)
theorem batchFirst_eq {I me} (fit : Fits me) (first pk l dealt D₀) : @must _ I (Code.batchFirst σ me first pk l dealt D₀) =
    me.batch.first (l • (dealt + D₀)) fun a => packed pk.A (me.lifted first a) := must_eq (Code.batchFirst_eq σ _ _ fit _ _ _)
end
theorem other_eq (h : σ.lenient) (r) : other σ m r = r := if_pos h
theorem keying_eq (sid t L) (ok : σ.lenient ∨ KeyingFits (keyed (m.got sid false)) ∧ ∀ c, t = .keygen c → Sized (committee c)) : keying σ i n m sid t L = m.keying i n sid t L := by
  let _ := σ.ext σ.off
  unfold keying
  dsimp only
  by_cases fit : KeyingFits (keyed (m.got sid false))
  swap; · rw [if_pos fit, other_eq σ m (ok.resolve_right fun h => fit h.1)]
  rw [if_neg (not_not.2 fit)]
  split
  · rw [first_eq σ fit, sh_eq]; cases t <;> rfl
  · rw [seed_eq σ fit]; rfl
  · rw [must_eq (MoulinUnaided.Code.seedCheck_eq σ _ fit _ _ _)]; cases t <;> rfl
  · rw [rho_eq]
    refine congrArg (m.given _) (bind_congr fun u => bind_congr fun A => ?_)
    rw [opened_eq σ fit, listing_eq]; cases t <;> rfl
  · rw [rho_eq]
    refine bind_congr fun u => bind_congr fun A => ?_
    rw [openedCheck_eq σ fit]; cases t <;> rfl
  · rename_i c
    by_cases sized : Sized (committee c)
    swap; · rw [if_pos sized, other_eq σ m (ok.resolve_right fun h => sized (h.2 c rfl))]
    simp only [if_neg (not_not.2 sized), must_eq (MoulinUnaided.Code.accepted_eq σ _ _), conforms_eq σ sized]
    rfl
  · rfl
theorem join_eq (sid t h b L) (ok : σ.lenient ∨ Sized (committee h.com)) : join σ n m sid t h b L = m.join n sid t h b L := by
  let _ := σ.ext σ.off
  unfold join
  split
  · simp only [listing_eq]
    unfold Machine.join
    congr 2
    funext r
    cases r <;> rfl
  · by_cases sized : Sized (committee h.com)
    swap; · rw [if_pos sized, other_eq σ m (ok.resolve_right sized)]
    simp only [if_neg (not_not.2 sized), conforms_eq σ sized]
    rfl
  · rfl
theorem batch_eq (sid t old h L) (ok : σ.lenient ∨ Fits (m.got sid false)) : batch σ i n m sid t old h L = m.batch i n sid t old h L := by
  let _ := σ.ext σ.off
  unfold batch
  dsimp only
  by_cases fit : Fits (m.got sid false)
  swap; · rw [if_pos fit, other_eq σ m (ok.resolve_right fit)]
  rw [if_neg (not_not.2 fit)]
  split
  · refine bind_congr fun A => ?_
    rw [batchFirst_eq σ fit, sh_eq]
  · rw [must_eq (MoulinUnaided.Code.batchCheck_eq σ _ _ _)]; rfl
  · rfl

/-! ## Attempts -/
/-- The attempt of a kept state, for the flag first and the matrix A of its round 2. -/
abbrev Kept.setting (x : Kept) (a : Slot) (first : Bool) (A : Mat) : Setting :=
  settingOf x.1 true first ⟨x.2.1.hold.key.1, A, x.2.1.hold.key.2⟩ x.2.1.D.1 (x.2.1.dw a) a
/-- A kept state belongs to the attempt of its run. -/
def Holds (r : Option Run) (x : Option Kept) : Prop := ∀ sid a msg p L, r = some (.online sid a msg (some p) L) → ∀ y ∈ x,
  ∃ A H mu W', L.getLast? = some (.W W') ∧ SentVIs (Kept.setting y a (y.2.1.task.first i) A) H mu W' p y.2.2
def Link (m : Machine) (s : State) : Prop := s.1 = m ∧ ∀ n, Holds i (m.runs n) (s.2 n)
abbrev Both := fun (y : (Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine)
  (y' : (Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × State) => y.1 = y'.1 ∧ Link i y.2 y'.2
variable {E : Env Oracle Oracle.Answer} {κ : ℕ → Option Kept}
/-- All results of a program meet p. -/
def Always {α : Type} (p : α → Prop) : Party α → Prop
  | .ret a => p a
  | .draw _ k => ∀ b, Always p (k b)
  | .ask _ k => ∀ b, Always p (k b)
theorem Always.bind {α β : Type} {p : α → Prop} {q : β → Prop} {f : α → Party β} (hf : ∀ a, p a → Always q (f a)) :
    ∀ {x : Party α}, Always p x → Always q (x >>= f)
  | .ret a, h => hf a h
  | .draw _ _, h => fun b => Always.bind hf (h b)
  | .ask _ _, h => fun b => Always.bind hf (h b)
theorem Always.any {α β : Type} {q : β → Prop} {f : α → Party β} (hf : ∀ a, Always q (f a)) : ∀ x : Party α, Always q (x >>= f)
  | .ret a => hf a
  | .draw _ k => fun b => Always.any hf (k b)
  | .ask _ k => fun b => Always.any hf (k b)
theorem near_keeping {r : Machine.Result} (h : Always (fun y => ∀ n, Holds i (y.2.runs n) (κ n)) r) :
    Near E ora (Both i) r (keeping κ r) := by
  induction r with
  | ret a => exact .pure ⟨rfl, rfl, h⟩
  | draw d k ih => exact .draw d fun b => ih b (h b)
  | ask x k ih => exact .ask x fun b => ih b (h b)
theorem Always.mono {α : Type} {p q : α → Prop} (e : ∀ a, p a → q a) {x : Party α} (h : Always p x) : Always q x := by
  induction x with
  | ret a => exact e a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- The step changes run n alone, and leaves it as it was or at a place with no pick. -/
def Mild (m' : Machine) : Prop := ∀ n', m'.runs n' = m.runs n' ∨ n' = n ∧ ∀ sid a msg p L, m'.runs n ≠ some (.online sid a msg (some p) L)
variable {i n m}
theorem Mild.holds {m'} (h : Mild n m m') (link : ∀ n, Holds i (m.runs n) (κ n)) (n') : Holds i (m'.runs n') (κ n') := by
  rcases h n' with e | ⟨rfl, e⟩
  · exact e ▸ link n'
  · exact fun _ _ _ _ _ e' => absurd e' (e _ _ _ _ _)
theorem Mild.same {m' : Machine} (e : m'.runs = m.runs) : Mild n m m' := fun _ => .inl (e ▸ rfl)
theorem Mild.set {m' : Machine} {r} (e : m'.runs = update m.runs n r) (h : ∀ sid a msg p L, r ≠ some (.online sid a msg (some p) L)) :
    Mild n m m' := fun n' => by
  by_cases hn : n' = n
  · exact .inr ⟨hn, by rw [e, update_self]; exact h⟩
  · exact .inl (by rw [e, update_of_ne hn])
theorem keying_mild {m₀ : Machine} (e : m.runs = m₀.runs) (sid t L) : Always (fun y => Mild n m₀ y.2) (m.keying i n sid t L) := by
  have next {r} (h : ∀ sid a msg p L, r ≠ some (Run.online sid a msg (some p) L)) : Mild n m₀ (m.set n r) := .set (e ▸ rfl) h
  have same : Mild n m₀ m := .same e
  have given {x k} (h : Always (fun y => Mild n m₀ y.2) k) : Always (fun y => Mild n m₀ y.2) (m.given x k) :=
    Always.any (fun _ => by split_ifs; exacts [h, same]) x
  unfold Machine.keying
  dsimp only
  split
  · exact fun _ => next (by simp)
  · exact fun _ => next (by simp)
  · exact fun _ => next (by simp)
  · exact given (next (by simp))
  · exact given fun _ _ _ => next (by simp)
  · exact fun _ _ _ => next (by simp)
  · split
    · exact given fun _ => by
        show Always _ (ite _ _ _)
        split_ifs
        exacts [Mild.set (r := none) (e ▸ rfl) (by simp), same]
    · exact given (next (by simp))
  · exact same
theorem fetch_runs (sid t new) : Always (fun r => ∀ m' ∈ r, m'.runs = m.runs) (m.fetch sid t new) := fun r => by
  cases r <;> simp [Always]
theorem join_mild (sid t h b L) : Always (fun y => Mild n m y.2) (m.join n sid t h b L) := by
  have given {x k} (h : Always (fun y => Mild n m y.2) k) : Always (fun y => Mild n m y.2) (m.given x k) :=
    Always.any (fun _ => by split_ifs; exacts [h, Mild.same rfl]) x
  unfold Machine.join
  split
  · refine given (Always.bind (fun r e => ?_) (fetch_runs sid t true))
    cases r with
    | none => exact Mild.same rfl
    | some m' => exact fun _ => Mild.set (congrArg (update · n _) (e m' rfl)) (by simp)
  · exact given fun _ => by
      show Always _ (ite _ _ _)
      split_ifs
      exacts [Mild.set (r := none) rfl (by simp), Mild.same rfl]
  · exact Mild.same rfl
theorem batch_mild {m₀ : Machine} (e : m.runs = m₀.runs) (sid t old h L) :
    Always (fun y => Mild n m₀ y.2) (m.batch i n sid t old h L) := by
  have next {r} (h : ∀ sid a msg p L, r ≠ some (Run.online sid a msg (some p) L)) : Mild n m₀ (m.set n r) := .set (e ▸ rfl) h
  have same : Mild n m₀ m := .same e
  have given {x k} (h : Always (fun y => Mild n m₀ y.2) k) : Always (fun y => Mild n m₀ y.2) (m.given x k) :=
    Always.any (fun _ => by split_ifs; exacts [h, same]) x
  unfold Machine.batch
  dsimp only
  split
  · exact fun _ _ => next (by simp)
  · exact fun _ => next (by simp)
  · exact given (next (by simp))
  · exact given (Mild.set (r := none) (e ▸ rfl) (by simp))
  · exact same
/-- A step of an attempt changes its own run alone. -/
theorem online_own (sid a msg c L) : Always (fun y => ∀ n' ≠ n, y.2.runs n' = m.runs n') (m.online i n sid a msg c L) := by
  have next (r) : ∀ n' ≠ n, (m.set n r).runs n' = m.runs n' := fun n' h => update_of_ne h _ _
  unfold Machine.online
  cases m.loaded sid with
  | none => exact fun _ _ => rfl
  | some b =>
    intro A
    dsimp only [Prog.bind]
    split
    · exact fun _ _ => next _
    · refine Always.any (fun mu => Always.any (fun r => ?_) _) _
      rcases r with _ | ⟨p, v⟩
      exacts [next _, fun _ => next _]
    · exact fun _ => next _
    · exact fun _ => next _
    · exact fun _ _ => rfl
variable (link : ∀ n, Holds i (m.runs n) (κ n))
include link
theorem near_mild {r : Machine.Result} (h : Always (fun y => Mild n m y.2) r) : Near E ora (Both i) r (keeping κ r) :=
  near_keeping i (h.mono fun _ e => e.holds link)
theorem near_model (sid a msg c L) :
    Near E ora (Both i) (m.online i n sid a msg c L) (keeping (update κ n none) (m.online i n sid a msg c L)) :=
  near_keeping i ((online_own sid a msg c L).mono fun y e n' => by
    by_cases h : n' = n
    · subst h; rw [update_self]; exact fun _ _ _ _ _ _ _ h => nomatch h
    · rw [update_of_ne h, e n' h]; exact link n')
end Played
end Refine.MoulinBlock
