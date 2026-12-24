import Graupel.Keygen.Whole.Proof.Step
import Graupel.Keygen.Whole.Proof.Late
/-! # Key generation: shares that a run does not read before the last message of a round -/
noncomputable section
namespace Graupel.Keygen.Whole.Unread
open Classical Finset Function Common Common.Threshold _root_.Graupel.Keygen.Whole.Order
open Late (seen)
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}

/-! ## The honest parties and their shares -/
theorem lead_mem (h : Fit T N C) : lead N C ∈ honest N C := by
  have : (honest N C).Nonempty := by
    by_contra e
    have sub : range N ⊆ C.image Fin.val := fun k hk => by
      have hk := mem_range.1 hk
      by_contra hc
      exact e ⟨⟨k, hk.trans_le h.2.1⟩, mem_filter.2 ⟨mem_univ _, hk, fun m => hc (mem_image_of_mem _ m)⟩⟩
    have := (card_le_card sub).trans card_image_le
    rw [card_range] at this
    exact absurd (h.2.2.trans_le h.1) (not_lt.2 this)
  rw [lead, dif_pos this]; exact min'_mem _ _
theorem handed_eq (σ : Names) (w : Held) (j : Party) :
    handed N C σ w j = (if j = lead N C then w else 0) + handed N C σ 0 j := by
  unfold handed; split_ifs
  · abel
  · rw [zero_add]
/-- Before round 31 a share reads the values of the long row and one coin. -/
theorem share_congr (v : View) {h h' : Held} (own : Cell → ℤ) (one : Moulin.Fp) {ι : ℕ} (hι : ι ≠ 31) (e : h.1 = h'.1)
    (e' : ∀ k : Fin 4, ι = 23 + 2 * k.val → h.2.2.1 k = h'.2.2.1 k) : v.share h own one ι = v.share h' own one ι := by
  unfold View.share
  dsimp only
  split
  · rw [e, e' 0 rfl]
  · rw [e' 1 rfl]
  · rw [e]
  · rw [e' 2 rfl]
  · rw [e]
  · rw [e' 3 rfl]
  · exact absurd rfl hι
  · rfl
theorem holding_share (s : Run) (n : Option Names) {w w' : Held} (j : Party) (v : View) {ι : ℕ} (hι : ι ≠ 31) (e : w.1 = w'.1)
    (e' : ∀ k : Fin 4, ι = 23 + 2 * k.val → w.2.2.1 k = w'.2.2.1 k) :
    (s.holding N C n w).share T j v ι = (s.holding N C n w').share T j v ι := by
  refine share_congr v _ _ hι ?_ fun k hk => ?_
  · show (handed N C _ w j).1 = (handed N C _ w' j).1
    rw [handed_eq _ w, handed_eq _ w']
    split_ifs
    · exact congrArg (· + _) e
    · rfl
  · show (handed N C _ w j).2.2.1 k = (handed N C _ w' j).2.2.1 k
    rw [handed_eq _ w, handed_eq _ w']
    split_ifs
    · exact congrArg (· + _) (e' k hk)
    · rfl

/-! ## One step on other shares -/
/-- All honest parties have sent in round ι. -/
def Sent (N : ℕ) (C : Finset Party) (ι : ℕ) (s : Run) : Prop := ∀ j ∈ honest N C, (s.sent j ι).isSome
/-- The state s with the shares h. -/
def holds (s : Run) (h : Party → Held) : Run := { s with held := h }
section
variable (s : Run) (h : Party → Held) (i : Party) (x : Reply) (ι : ℕ) (v v' : View) (u : Padded)
theorem passes_holds : (holds s h).Passes T N C loads i v v' ι = s.Passes T N C loads i v v' ι := by
  unfold Run.Passes; split <;> rfl
theorem note_holds : (holds s h).note i x = holds (s.note i x) h := by cases x <;> rfl
theorem secrets_holds : (holds s h).secrets T N C i v = s.secrets T N C i v := rfl
theorem send_holds : (holds s h).send T N C i ι v u =
    ({ (s.send T N C i ι v u).1 with padded := Order.padded T N C (holds s h) i ι v u }, holds { (s.send T N C i ι v u).2 with
      pads := update s.pads i (update (s.pads i) ι (Order.padded T N C (holds s h) i ι v u)) } h) := by
  have e : ∀ m m' : Message, ({ m with padded := 0 } : Message) = { m' with padded := 0 } →
      m = { m' with padded := m.padded } := fun m m' e => by cases m; cases m'; cases e; rfl
  refine Prod.ext ?_ rfl
  rw [← send_padded]
  refine e _ _ ?_
  unfold Run.send
  simp only [apply_ite fun m : Message => ({ m with padded := 0 } : Message)]
  rfl
theorem after_holds : after T N C loads (holds s h) i x v =
    if ¬ s.Passes T N C loads i (s.view i) v (s.round i) then pure (none, holds { s with round := update s.round i 0 } h) else
    if s.round i = 31 then pure (some (.inr ((s.note i x).secrets T N C i v)),
      holds { s.note i x with round := update (s.note i x).round i 32 } h) else
    (fun u => (some (.inl ((holds (s.note i x) h).send T N C i (s.round i + 1) v u).1),
      ((holds (s.note i x) h).send T N C i (s.round i + 1) v u).2)) <$> sample (unif Padded) := by
  unfold after
  rw [passes_holds, note_holds, secrets_holds]
  rfl
end
/-- A test g that does not read the shares, and that does not see them in a message, has one law on any shares. -/
theorem step_holds {β : Type} (g : Option (Message ⊕ Secrets) × Run → β) (s : Run) (h h' : Party → Held) (i : Party) (x : Reply)
    (still : ∀ o (s' : Run), g (o, holds s' h) = g (o, holds s' h'))
    (sends : ∀ v u, let y (h : Party → Held) := (holds (s.note i x) h).send T N C i (s.round i + 1) v u
      g (some (.inl (y h).1), (y h).2) = g (some (.inl (y h').1), (y h').2)) :
    g <$> (holds s h).step T N C loads i x = g <$> (holds s h').step T N C loads i x := by
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none (s := holds s h) e, step_none (s := holds s h') e, map_pure, map_pure, still]
  rw [step_some (s := holds s h) e, step_some (s := holds s h') e, _root_.map_bind, _root_.map_bind]
  refine congrArg _ (funext fun v => ?_)
  rw [after_holds, after_holds]
  split_ifs
  · rw [map_pure, map_pure, still]
  · simp only [Functor.map_map]
    exact congrArg (· <$> _) (funext (sends v))
  · rw [map_pure, map_pure, still]

variable {E : Evaluator} {F : Primitives E} {w w' : Held} {lift : Party → RQ}
/-- The named shares, and the state of key generation without its padded messages. -/
def known (u : Stage T N F) : Option Names × Run := (u.1, { u.2.1 with pads := 0 })
/-- The answer and the state of the game after a step with the result y. -/
def post (lift : Party → RQ) (i : Party) (n : Option Names) (g : Config (scheme F T N)) (l : List Graupel.Release.Entry)
    (y : Option (Message ⊕ Secrets) × Run) : Option Message × Stage T N F :=
  (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 }, (y.1.bind Sum.getRight?).elim g fun p =>
    ⟨{ g.log with pub := p.table }, update g.state i ⟨{ p with share := p.share + lift i }, fun _ => .idle, fun _ => none⟩, ()⟩, l)
theorem fixed_post (i : Party) (x : Reply) (n s g l) : fixed T N C loads F w lift (.inl (.inr (.inr (i, x)))) (n, s, g, l) =
    if i ∉ honest N C then pure (none, n, s, g, l) else
      post lift i n g l <$> (holds s (handed N C (n.getD 0) w)).step T N C loads i x := rfl
theorem known_post (i n g l) (s : Run) (h : Party → Held) (m : Message) (p : Party → ℕ → Padded) :
    known (post (F := F) (T := T) (N := N) lift i n g l (some (.inl m), holds { s with pads := p } h)).2 =
      (n, { s with held := 0, pads := 0 }) := rfl
theorem post_holds (i n g l o) (s : Run) (h h' : Party → Held) :
    post (F := F) (T := T) (N := N) lift i n g l (o, holds s h) = post lift i n g l (o, holds s h') := rfl
/-- The last message of round ι shows the shares, and a message of another round shows them only through their sum. -/
theorem post_seen {ι ι' : ℕ} {i : Party} (n g l) (s : Run) (h h' : Party → Held) (v : View) (u : Padded)
    (hw : ι' ≠ ι → (∀ j ∈ honest N C, j ≠ i → (s.sent j ι').isSome) → ∀ j, (holds s h).share T j v ι' = (holds s h').share T j v ι') :
    let y (h : Party → Held) := (holds s h).send T N C i ι' v u
    seen (fun u : Stage T N F => Sent N C ι u.2.1) known (post lift i n g l (some (.inl (y h).1), (y h).2)) =
      seen (fun u : Stage T N F => Sent N C ι u.2.1) known (post lift i n g l (some (.inl (y h').1), (y h').2)) := by
  intro y
  by_cases op : Sent N C ι (s.send T N C i ι' v u).2
  · simp only [y, send_holds]
    unfold seen
    rw [if_pos (by exact op), if_pos (by exact op), known_post, known_post]
  have same : Order.padded T N C (holds s h) i ι' v u = Order.padded T N C (holds s h') i ι' v u := by
    unfold Order.padded
    refine if_ctx_congr Iff.rfl (fun all => ?_) fun _ => rfl
    have all' : Sent N C ι' (s.send T N C i ι' v u).2 := fun j hj => by
      have := congrArg Option.isSome (all j hj)
      rwa [Option.isSome_map] at this
    refine congrArg (· - _) (sum_congr rfl fun j _ => hw (fun e => op (e ▸ all')) (fun k hk ne => ?_) j)
    have := all' k hk
    rwa [send_sent, update_of_ne ne] at this
  simp only [y, send_holds, same]
  rw [post_holds _ _ _ _ _ _ h h']
/-- In each round other than ι in which one party is the last to send, the shares of w and w' agree. -/
def Agree (T N : ℕ) (C : Finset Party) (w w' : Held) (ι : ℕ) (n : Option Names) (s : Run) : Prop :=
  ∀ i ∈ honest N C, s.round i + 1 ≠ ι → (∀ j ∈ honest N C, j ≠ i → (s.sent j (s.round i + 1)).isSome) →
    ∀ j v, (s.holding N C n w).share T j v (s.round i + 1) = (s.holding N C n w').share T j v (s.round i + 1)
theorem fixed_seen {ι : ℕ} (x : Call T N F ⊕ Names) (u : Stage T N F) (hw : Agree T N C w w' ι u.1 u.2.1) :
    seen (fun u : Stage T N F => Sent N C ι u.2.1) known <$> fixed T N C loads F w lift x u =
      seen (fun u : Stage T N F => Sent N C ι u.2.1) known <$> fixed T N C loads F w' lift x u := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · rw [fixed_move, fixed_move]
  · rw [fixed_stream, fixed_stream]
  swap
  · rw [fixed_name, fixed_name]
  rw [fixed_post, fixed_post]
  refine (apply_ite ..).trans (Eq.trans (if_ctx_congr Iff.rfl (fun _ => rfl) fun hi => ?_) (apply_ite ..).symm)
  have e : ∀ h j v ι, (holds (s.note i x) h).share T j v ι = (holds s h).share T j v ι := fun _ _ _ _ => by cases x <;> rfl
  unfold holds at e
  unfold Agree Run.holding at hw
  dsimp only at hw
  generalize handed N C (n.getD 0) w = h at *
  generalize handed N C (n.getD 0) w' = h' at *
  refine (Functor.map_map ..).trans (Eq.trans ?_ (Functor.map_map ..).symm)
  refine step_holds _ s h h' i x (fun _ _ => congrArg _ (post_holds ..)) fun v u => post_seen n g l _ h h' v u fun ne all j => ?_
  rw [note_sent] at all
  exact (e ..).trans ((hw i (not_not.1 hi) ne all j v).trans (e ..).symm)

/-! ## Whole runs -/
variable (T N C loads F) in
/-- The host of a run on the sum w of all shares, over the random oracles. -/
abbrev served (w : Held) (lift : Party → RQ) := under (ro dist) (fixed T N C loads F w lift)
theorem served_seen {ι : ℕ} (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) (hw : Agree T N C w w' ι u.1.1 u.1.2.1) :
    (served T N C loads F w lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) =
      (served T N C loads F w' lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) := by
  have e : ∀ w, (served T N C loads F w lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) =
      (lawWith (ro dist) (seen (fun u : Stage T N F => Sent N C ι u.2.1) known <$> fixed T N C loads F w lift x u.1) u.2).map
        fun y => y.1.elim (fun k => .inl (k, y.2)) fun r => .inr (r.1, r.2, y.2) := fun w => by
    rw [served, under, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp_apply, seen]
    split_ifs <;> rfl
  rw [e, e, fixed_seen x u.1 hw]
variable (T N C loads) in
/-- The order of a run, and the rounds before the shares are named. -/
def Good (w : Held) (u : Stage T N F × Answers) : Prop :=
  Orderly T N C loads (u.1.2.1.holding N C u.1.1 w) u.2 ∧ (u.1.1 = none → ∀ j, u.1.2.1.round j = 21)
/-- The state u' keeps the named shares, the views on which parties sent and the answers of the state u. -/
def Later (u u' : Stage T N F × Answers) : Prop :=
  (∀ σ, u.1.1 = some σ → u'.1.1 = some σ) ∧ (∀ j ι v, u.1.2.1.sent j ι = some v → u'.1.2.1.sent j ι = some v) ∧ Grows u.2 u'.2
theorem good_step (H : Orders) (fit : Fit T N C) (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Good T N C loads w u) :
    ∀ r ∈ (served T N C loads F w lift x u).support, Good T N C loads w r.2 := fun r hr =>
  let ⟨a, b, _⟩ := (H T N C loads E F fit).2.1 w lift x u hu.1 hu.2 r hr; ⟨a, b⟩
theorem later_step (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Good T N C loads w u) :
    ∀ r ∈ (served T N C loads F w lift x u).support, Later u r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨hm, hg⟩ := moved hy
  refine and_assoc.1 ⟨?_, hg⟩
  dsimp only
  generalize y.1.2.1 = n, y.1.2.2.1 = s at hm
  cases hm with
  | still => exact ⟨fun _ => id, fun _ _ _ => id⟩
  | named σ h => exact ⟨fun _ e => by simp [h] at e, fun _ _ _ => id⟩
  | step i x z hi h =>
    refine ⟨fun _ => id, fun j ι v e => ?_⟩
    cases h with
    | sent v' a h hι hp =>
      show (Run.send T N C _ _ _ _ a).2.sent j ι = _
      rw [send_sent, note_sent]
      by_cases hj : j = i
      · subst hj
        have := (hu.1.range j ι v e).2.2.2
        have := h.range
        rw [update_self, update_of_ne (by omega)]
        exact e
      · rw [update_of_ne hj]; exact e
    | _ => exact e
theorem later_run (H : Orders) (fit : Fit T N C) {α : Type} (p : Prog _ _ α) {u : Stage T N F × Answers}
    (hu : Good T N C loads w u) :
    ∀ r ∈ (lawWith (served T N C loads F w lift) p u).support, Good T N C loads w r.2 ∧ Later u r.2 :=
  lawWith_inv (Inv := fun u' => Good T N C loads w u' ∧ Later u u') (fun x u' h r hr =>
    let ⟨a, b, c⟩ := later_step x u' h.1 r hr
    ⟨good_step H fit x u' h.1 r hr, fun σ e => a σ (h.2.1 σ e), fun j ι v e => b j ι v (h.2.2.1 j ι v e), h.2.2.2.trans c⟩)
    p ⟨hu, fun _ => id, fun _ _ _ => id, .refl _⟩
/-- Once all honest parties have sent in a round, the named shares and the view of that round stay. -/
theorem Later.fixed (fit : Fit T N C) {u u' : Stage T N F × Answers} (h : Later u u') (hu : Good T N C loads w u) {ι : ℕ}
    (op : Sent N C ι u.1.2.1) : u'.1.1 = u.1.1 ∧ u'.1.2.1.at N C ι = u.1.2.1.at N C ι := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (op _ (lead_mem fit))
  refine ⟨?_, by rw [Run.at, Run.at, h.2.1 _ _ _ hv, hv]⟩
  rcases e : u.1.1 with _ | σ
  · have a := hu.1.range _ _ _ hv
    have b : (u.1.2.1.holding N C u.1.1 w).round (lead N C) = 21 := hu.2 e _
    omega
  · exact h.1 σ e
theorem settled (H : Orders) (fit : Fit T N C) {u : Stage T N F × Answers} (hu : Good T N C loads w u)
    (st : u.1.2.1.stored.isSome) : Settled T N C (u.1.2.1.holding N C u.1.1 w) u.2 (u.1.2.1.at N C 31) :=
  (H T N C loads E F fit).2.2.2 _ _ hu.1 st
theorem sent_of_settled {s : Run} {t : Answers} {v : View} (h : Settled T N C s t v) {ι : ℕ} (a : 23 ≤ ι) (b : ι ≤ 31) :
    Sent N C ι s := fun j hj => by rw [h.common ι a b j hj]; rfl
theorem good_start (H : Orders) (fit : Fit T N C) (L : Lead) (R : Others) (t : Answers) :
    Good T N C loads w (F := F) ((none, L.start N C R, firstConfig T N C F, []), t) :=
  ⟨(H T N C loads E F fit).1 L R w t, fun _ _ => rfl⟩
theorem not_sent_start (fit : Fit T N C) (L : Lead) (R : Others) (ι : ℕ) : ¬ Sent N C ι (L.start N C R) :=
  fun h => Bool.noConfusion (h _ (lead_mem fit))
/-- A test of the last state of key generation, as a mean over the run of the adversary alone. -/
theorem mean_outcome (A : Adversary T N C loads F) (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (ψ : Run → ℝ≥0∞) :
    mean (outcome T N C loads F A t L ω R lift) (fun r => ψ r.2) =
      mean (lawWith (served T N C loads F (L.whole ω R) lift) (A ()) ((none, L.start N C R, firstConfig T N C F, []), t))
        fun r => ψ (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)) := by
  rw [outcome, mean_map, program, mean_lawWith_seq]
  refine (mean_lawWith_serve ..).trans (mean_congr _ fun r _ => (mean_lawWith_seq ..).trans ?_)
  exact (mean_congr _ fun _ _ => mean_lawWith_pure ..).trans (mean_const _ (ψ _))
end Graupel.Keygen.Whole.Unread
