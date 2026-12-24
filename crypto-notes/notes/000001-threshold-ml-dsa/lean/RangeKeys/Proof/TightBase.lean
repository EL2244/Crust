import RangeKeys.Proof.TightPlan
import RangeKeys.Proof.Guesses
import RangeKeys.Proof.FewRankWithin
import ShortLived.Proof.ManyLate
/-! # The forger against many signers on fixed cells, and code that stays in one session -/
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

abbrev Slots (G : Setting) := Many.Signers G.signer
abbrev Noted (G : Setting) := List (Fin G.U) × Shown G
def lateM (u : ℕ) (a : Rho × Mat) : (m : ToMany G) → Slots G → P (m.Reply × Slots G) := Many.lateStep G.signer u a
def signingM (u : ℕ) (a : Rho × Mat) : (y : ToMany G ⊕ Own G) → Slots G → OnCells G (Two Many.Move.Reply Own.Ans y × Slots G)
  | .inl m, S => RangeKeys.onH (lateM u a m S)
  | .inr z, S => (·, S) <$> call (Sum.inr z)
theorem signingM_keeps (u : ℕ) (a : Rho × Mat) (b : Above G α) (fin : α → Slots G → P β) (S : Slots G) (T) :
    Prod.fst <$> (b.serve (signingM u a) S >>= fun r => RangeKeys.onH (fin r.1 r.2)).serve (keeps Own.law) T =
      (Prod.fst <$> b.serve (keeps Own.law) T).serve (lateM u a) S >>= fun r => fin r.1 r.2 := by
  induction b using Prog.induction_do generalizing S T with
  | hp x => simp [onH_keeps]
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢; simp only [ih]
  | hc y k ih =>
    rcases y with m | z
    · simp only [serve_seq, serve_call, signingM, onH_keeps, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      simp only [ih]
    · simp only [serve_seq, serve_call, signingM, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      cases T z <;> simp only [serve_map, serve_pure, serve_sample, bind_map_left, pure_bind, ih]
variable (E : Fin G.f ↪ Party G)
def body (𝒜 : RangeKeys.Adversary G) (a : Rho × Mat) :=
  middle (R' := Many.Move.Reply) hashed (([], fun _ => none) : Noted G) (meets E) 𝒜 a
def whole (𝒜 : RangeKeys.Adversary G) (a : Rho × Mat) : Above G (ℕ × Bytes × List Sig) := do
  let r ← body E 𝒜 a; let mu ← digest hashed r.2.1.1.pk r.2.1.1.msg
  pure (r.2.2.1.findIdx (Short a r.2.1.1 mu r.2.1.2 ·), r.2.1.1.msg, r.2.1.1.sigs)
def noSlots (G : Setting) : Slots G := ⟨fun _ => none, 0⟩
def winsAt (a : Rho × Mat) (out : ℕ × Bytes × List Sig) (S : Slots G) : P Prop :=
  Many.wins G.signer call a out (fun j => (S.slots j).bind (·.t)) fun j k => (S.slots j).bind (·.sessions k)
def manyRun (u : ℕ) (𝒜 : RangeKeys.Adversary G) : OnCells G Prop := do
  let a ← sample (unif (Rho × Mat)); let r ← (whole E 𝒜 a).serve (signingM u a) (noSlots G)
  RangeKeys.onH (winsAt a r.1 r.2)
theorem toMany_whole (𝒜 : RangeKeys.Adversary G) (a) : toMany E 𝒜 a = aside Own.law (whole E 𝒜 a) := by
  simp only [toMany, whole, body, middle, LawfulMonad.bind_assoc, bind_map_left]
  congr 1; refine congrArg _ (funext fun k => ?_); congr 2; funext x K; cases x <;> rfl
theorem many_eq (u : ℕ) (𝒜 : RangeKeys.Adversary G) : Many.chance G.signer u (toMany E 𝒜) =
    (mean (lazy (Cell.law G) (manyRun E u 𝒜) fun _ => none) ind).toReal := by
  have m := moved _ _ _ _ _ (fun _ : Bytes => unif Out) Own.law (manyRun E u 𝒜) (fun _ => none) fun _ => none
  have e : Many.lateGame G.signer u (toMany E 𝒜) = Prod.fst <$> (manyRun E u 𝒜).serve (keeps Own.law) fun _ => none := by
    simp only [Many.lateGame, manyRun, serve_seq (keeps Own.law) (sample _), serve_sample, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    refine Eq.trans ?_ (signingM_keeps u a (whole E 𝒜 a) (winsAt a) (noSlots G) fun _ => none).symm
    rw [toMany_whole, aside]
    rfl
  rw [Many.chanceLate, Pr, law_eq_lazy, e, m, mean_ind_true]
  congr 3 <;> (funext z; rcases z with z | z <;> rfl)

/-! ## The host of many signers -/
variable (g : Cells G) (u : ℕ) (a : Rho × Mat)
def evM : (y : ToMany G ⊕ Own G) → Slots G × Vecs G → PMF (Two Many.Move.Reply Own.Ans y × Slots G × Vecs G) :=
  Common.under (cells g) (signingM u a)
theorem evM_own (z : Own G) (S T) : evM g u a (.inr z) (S, T) = (cells g (.inr z) T).map fun r => (r.1, S, r.2) := by
  simp only [evM, Common.under, signingM, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem evM_move (m : ToMany G) (S T) :
    evM g u a (.inl m) (S, T) = (fixed (gH g) (lateM u a m S)).map fun r => (r.1, r.2, T) := by
  simp only [evM, Common.under, signingM, cells_onH, PMF.map_comp]; rfl
/-- The calls of the one-signer code, sent to signer `j`. -/
def evAt (j : ℕ) (y : LowCall G) (σ : Slots G × Vecs G) := lawWith (evM g u a) (atSigner j y) σ
theorem evAt_own (j) (z : Own G) (S T) : evAt g u a j (.inr z) (S, T) = (cells g (.inr z) T).map fun r => (r.1, S, r.2) :=
  (lawWith_call ..).trans (evM_own ..)
theorem evAt_still (j) {y : LowCall G} (h : Still y) (σ) : evAt g u a j y σ = .pure (gl g y, σ) := by
  obtain ⟨S, T⟩ := σ
  rcases y with m | z
  · cases m <;> first | exact h.elim | exact (lawWith_call ..).trans ((evM_move ..).trans (PMF.pure_map ..))
  · rw [evAt_own]; cases z <;> first | exact h.elim | (rw [cells_other g id T]; exact PMF.pure_map ..)
theorem evAt_signer {j} {S : Slots G} {st} (h : S.slots j = some st) (m : ToSigner G) (T) : evAt g u a j (.inl m) (S, T) =
    (fixed (gH g) (late a m st)).map fun r => (r.1, { S with slots := update S.slots j (some r.2) }, T) := by
  have one (m : ToSigner G) : lawWith (evM g u a) (call (Sum.inl (Many.Move.signer j m : ToMany G))) (S, T) =
      (fixed (gH g) (late a m st)).map fun r => (r.1, { S with slots := update S.slots j (some r.2) }, T) := by
    rw [lawWith_call, evM_move]
    simp only [lateM, Many.lateStep, h]
    erw [Hop.fixed_map, PMF.map_comp]; rfl
  cases m with
  | hash x =>
    rw [evAt_still g u a j (y := .inl (.hash x)) trivial]
    refine Eq.trans ?_ (PMF.pure_map _ (gH g x, st)).symm
    simp only [← h, update_eq_self]; rfl
  | _ => exact one _

/-! ## Code that stays in session `κ` -/
variable (κ : Fin G.U)
def Local : LowCall G → Prop | .inr (.vec e) => e.1 = κ | _ => True
def Marks (s s' : Shown G) : Prop := Stays s s' ∧ ∀ e, s' e ≠ none → s e ≠ none ∨ e.1 = κ
structure Near (p : Sim G α) : Prop where
  run : ∀ s, Only (Local κ) (p s) ∧ Leaves (fun r => Marks κ s r.2) (p s)
variable {κ}
theorem Marks.refl (s : Shown G) : Marks κ s s := ⟨fun _ _ => id, fun _ => .inl⟩
theorem Marks.trans {s s' s'' : Shown G} (h : Marks κ s s') (h' : Marks κ s' s'') : Marks κ s s'' :=
  ⟨fun e y x => h'.1 e y (h.1 e y x), fun e x => (h'.2 e x).elim (h.2 e) .inr⟩
namespace Near
theorem pure (x : α) : Near κ (Pure.pure x : Sim G α) := ⟨fun _ => ⟨trivial, .refl _⟩⟩
theorem bind {p : Sim G α} {f : α → Sim G β} (h : Near κ p) (h' : ∀ x, Near κ (f x)) : Near κ (p >>= f) :=
  ⟨fun s => ⟨only_seq (h.run s).1 fun r => ((h' r.1).run r.2).1,
    RangeKeys.leaves_bind (h.run s).2 fun r x => leaves_mono ((h' r.1).run r.2).2 fun _ => x.trans⟩⟩
theorem map {p : Sim G α} (f : α → β) (h : Near κ p) : Near κ (f <$> p) := bind (f := fun x => Pure.pure (f x)) h fun _ => pure _
theorem get : Near κ (get : Sim G (Shown G)) := ⟨fun _ => ⟨trivial, .refl _⟩⟩
theorem own {z : Own G} (h : Local κ (.inr z)) : Near κ (own z) := ⟨fun _ => ⟨⟨h, fun _ => trivial⟩, fun _ => .refl _⟩⟩
theorem signer (m : ToSigner G) : Near κ (signer m) := ⟨fun _ => ⟨⟨trivial, fun _ => trivial⟩, fun _ => .refl _⟩⟩
theorem ite {c : Prop} [Decidable c] {p p' : Sim G α} (h : Near κ p) (h' : Near κ p') : Near κ (if c then p else p') := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Sim G α} (h : ∀ i, Near κ (f i)) : Near κ (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => pure _
theorem display {e : Label G} (he : e.1 = κ) {c : Sim G (Cover G)} (h : Near κ c) (k : ∀ s, Leaves (·.2 = s) (c s)) :
    Near κ (display e c) := ⟨fun s => by
  rw [display_eq]; split
  · rename_i z
    refine ⟨only_seq (h.run s).1 fun _ => ⟨trivial, fun _ _ => trivial⟩, RangeKeys.leaves_bind (k s) fun r x _ op => ?_⟩
    show Marks κ s (update r.2 e _)
    rw [x]; refine ⟨update_stays z _, fun e' c => ?_⟩
    by_cases c' : e' = e
    · exact .inr (c' ▸ he)
    · exact .inl (by rwa [update_of_ne c'] at c)
  · exact ⟨trivial, .refl _⟩⟩
theorem reveal (A : Mat) {e : Label G} (he : e.1 = κ) : Near κ (reveal A e) := display he (map _ (own he)) fun _ _ => rfl
theorem opShare (e : Label G) (l) : Near κ (opShare E e l) := bind (own trivial) fun _ => bind get fun _ => pure _
theorem vecShare {e : Label G} (he : e.1 = κ) (l) : Near κ (vecShare E e l) := bind (own trivial) fun _ => bind (own he) fun _ => pure _
theorem side (π : Plan G) (v l) : Near κ (side E κ π v l) := bind (each fun _ => ite (pure _) (vecShare E (by rfl) _)) fun _ => pure _
theorem answerG (e : Label G) (op) : Near κ (answerG e op) := bind get fun _ => by
  split
  exacts [map _ (own trivial), bind (own trivial) fun _ => bind (own trivial) fun _ => pure _]
theorem rest (π : Plan G) (w) : Near κ (rest κ π w) :=
  bind (each fun _ => ite (pure _) (ite (own trivial) (bind get fun _ => pure _))) fun _ => pure _
theorem planted (A) (π : Plan G) (w) : Near κ (planted A κ π w) :=
  bind (own trivial) fun _ => bind (rest ..) fun _ => by rcases w with _ | ⟨v, r⟩ <;> exact bind (signer _) fun _ => pure _
end Near
theorem each_fixes {n : ℕ} {f : Fin n → Sim G α} (h : ∀ i s, Leaves (·.2 = s) (f i s)) (s) : Leaves (·.2 = s) (each n f s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    exact RangeKeys.leaves_bind (h 0 s) fun r x => RangeKeys.leaves_bind (ih (fun i => h i.succ) r.2) fun r' y => y.trans x
theorem bind_fixes {p : Sim G α} {f : α → Sim G β} (h : ∀ s, Leaves (·.2 = s) (p s)) (h' : ∀ x s, Leaves (·.2 = s) (f x s)) (s) :
    Leaves (·.2 = s) ((p >>= f) s) := RangeKeys.leaves_bind (h s) fun r x => x ▸ h' r.1 r.2
theorem planted_fixes (A) (π : Plan G) (w) : ∀ s, Leaves (·.2 = s) (planted A κ π w s) :=
  bind_fixes (fun _ _ => rfl) fun _ => bind_fixes (bind_fixes (each_fixes fun i s => by
      split
      · rfl
      · split
        · exact fun _ => rfl
        · rfl) fun _ _ => rfl) fun _ s => by rcases w with _ | ⟨v, q⟩ <;> exact fun _ => rfl
theorem near_simulated (A : Mat) (τ) {y : Need G} (h : Here κ y) : Near κ (simulated E A τ y) := by
  cases y with
  | hash x => exact .signer _
  | commit e op => exact .answerG ..
  | test e op => exact .bind .get fun _ => .ite (.map _ (.answerG ..)) (.pure _)
  | sealed e => exact .own trivial
  | points e => exact .map _ (.own trivial)
  | spare e l =>
    exact .bind (.reveal A h) fun _ => .bind (.opShare ..) fun _ => .bind (.vecShare E h _) fun _ => .bind (.own h) fun _ =>
      .bind .get fun _ => .pure _
  | openings κ' π w l =>
    obtain rfl : κ' = κ := h
    have tail : Near κ' (each G.D fun i => if (π.place (w.map (·.1)) i).1 ∈ G.C then pure 0
        else opShare E (κ', π.place (w.map (·.1)) i) l) := .each fun _ => .ite (.pure _) (.opShare ..)
    refine .bind (.map _ (.each fun _ => .ite (.pure _) (.reveal A (by rfl)))) fun _ => ?_
    exact .ite (.bind (.display (by rfl) (.planted ..) (planted_fixes A π w)) fun _ => tail) (.bind (.reveal A (by rfl)) fun _ => tail)
  | response κ' π v l c =>
    obtain rfl : κ' = κ := h
    have tail (top : Vec 5 Fq) : Near κ' (do pure (top + (← side E κ' π (some v) l) + scale c (← side E κ' π none l)) : Sim G _) :=
      .bind (.side ..) fun _ => .bind (.side ..) fun _ => .pure _
    exact .ite (.bind (.signer _) fun _ => .bind (.own trivial) fun _ => .bind (.own trivial) fun _ => .bind (.pure _) tail)
      (.bind (.vecShare E (by rfl) _) fun _ => .bind (.vecShare E (by rfl) _) fun _ => .bind (.pure _) tail)
/-- Such code leaves the short vectors of other sessions as they are. -/
theorem evL_outside {p : RangeKeys.Lower G α} (hp : Only (Local κ) p) (T : Vecs G) :
    ∀ r ∈ (lawWith (evL g) p T).support, ∀ e, e.1 ≠ κ → r.2 e = T e := by
  induction p generalizing T with
  | ret x => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact fun _ _ => rfl
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) T r hb
  | ask y k ih =>
    intro r hr e he
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih b.1 (hp.2 _) b.2 r hr e he).trans ?_
    by_cases c : ∃ e', y = .inr (.vec e')
    · obtain ⟨e', rfl⟩ := c
      rw [evL_own, cells_vec, vecDraw] at hb
      cases z : T e' with
      | some x => rw [z] at hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]
      | none =>
        rw [z] at hb
        obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
        exact update_of_ne (fun c : e = e' => he (c ▸ hp.1)) ..
    · have : evL g y T = .pure (gl g y, T) := by
        rcases y with m | z
        · cases m <;> first | exact evL_still g (y := .inl (.hash _)) trivial T | rfl
        · exact evL_still g (by cases z <;> first | trivial | exact c ⟨_, rfl⟩) T
      rw [this] at hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]
end RangeKeys.Tight
