import Graupel.Keygen.Links.Proof.Sim.PadLaw
/-! # The padded messages of rounds 23 and 25 to 29 -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (update_twice)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early} {W : World Λ} {i : Party} {κ : ℕ} {a : Seat Λ} {w : View} {m : Mid Λ}

theorem PadRound.slot (p : PadRound κ) : slot κ = κ := if_neg (by unfold PadRound at p; omega)
theorem World.Ready.last (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) (p : PadRound κ)
    (l : ∀ j ∈ (honest N C).erase i, (W.m.shown κ j).isSome) (s : ¬ W.m.t.Split N C i κ a.hist) :
    ∀ j ∈ (honest N C).erase i, ∃ w', W.s.sent j κ = some w' ∧ w'.padName κ = w.padName κ ∧
      W.m.fixed κ j = some (W.s.share T j w κ) ∧ W.m.shown κ j = some (W.s.pads j κ) := fun j hj => by
  have n : κ ≠ 31 := by unfold PadRound at p; omega
  obtain ⟨h, e⟩ := c.of_shown (l j hj)
  obtain ⟨x, y, z, q, q'⟩ := (c.sent _ _ _ e).pad p
  obtain rfl : h = a.hist := by
    by_contra d; exact s ⟨j, hj, _, y, fun e => d (congrArg Prod.snd e)⟩
  obtain ⟨w', t, t', -⟩ := (c.sent _ _ _ e).view
  obtain rfl : w' = w := (t.unique r.hist.2).2.trans (r.view.1 n).symm
  refine ⟨w', t' n, rfl, by rw [x, t' n]; rfl, ?_⟩
  rcases q' with rfl | q'
  · exact q
  · have := q' i r.mem; rw [r.fresh c le_rfl] at this; cases this
theorem World.Core.padded (c : W.Core T N C v) (p : PadRound κ) (d : Mid.Drew i κ W.m m) {x u y : Padded}
    (e : x = y ∨ ∀ j ∈ (honest N C).erase i, (W.m.shown κ j).isSome) :
    W.Spoke T N C v i κ a w x { a with round := κ } ((m.fixedAt i κ a.hist (W.s.share T i w κ) u).shownAt i κ y) := by
  obtain ⟨ρ, χ, rfl⟩ : ∃ ρ χ, m = { W.m with read := ρ, used := χ } := ⟨_, _, d.rest⟩
  have two : ∀ {β : Type} (f : ℕ → Party → β) (z : β) ι j, j ≠ i ∨ ι ≠ κ → update f κ (update (f κ) i z) ι j = f ι j :=
    fun f z ι j n => (update_twice ..).trans (if_neg fun q => n.elim (· q.2) (· q.1))
  have one : ∀ {β : Type} (f : ℕ → Party → β) (z : β), update f κ (update (f κ) i z) κ i = z :=
    fun f z => (update_twice ..).trans (if_pos ⟨rfl, rfl⟩)
  have q := p; unfold PadRound at q
  refine ⟨rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, by omega, ⟨rfl, c.fine⟩, fun ι j n => ?_, fun ι j => two _ _ ι j,
    ⟨fun _ _ => rfl, by omega⟩, fun _ _ _ _ _ => id, d.read, d.due, d.spent,
    fun _ => ⟨one _ _, one _ _, y, one _ _, e.imp id fun e k hk => ?_⟩, by omega, by omega, by omega⟩
  · have n' : j ≠ i ∨ ι ≠ κ := n.imp id fun n e => n (e ▸ p.slot)
    exact ⟨two _ _ ι j n', two _ _ ι j n', two _ _ ι j n'⟩
  · obtain ⟨h, e⟩ := c.of_shown (e k hk); simp [e]
/-- The padded part of a message is one on both sides, and the relation holds after it. -/
theorem pad_stage (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) (p : PadRound κ) (d : Mid.Drew i κ W.m m) :
    Exact (fun (y : Padded × Answers × Mid Λ) (z : Padded × Padded) =>
        y.1 = Order.padded T N C (W.noted T N C i κ a) i κ w z.1 + z.2 + W.m.t.bare.sides N C i κ a.hist ∧ y.2.1 = W.o ∧
        y.2.2.t.bare = { W.m.t.bare with said := update W.m.t.bare.said κ (update (W.m.t.bare.said κ) i (W.m.t.names i, a.hist)) } ∧
        (W.sends T N C i κ a w { a with round := κ } y.2.2 z.1).Core T N C v)
      (lawWith (lower N C v) (prim (.pad i κ a.hist (W.s.share T i w κ))) (W.o, m))
      ((unif Padded).bind fun u => (if W.m.t.bare.Split N C i κ a.hist then unif Padded else .pure 0).map (u, ·)) := by
  have n : κ ≠ 31 := by unfold PadRound at p; omega
  have f := r.fresh c le_rfl
  obtain ⟨ρ, χ, rfl⟩ : ∃ ρ χ, m = { W.m with read := ρ, used := χ } := ⟨_, _, d.rest⟩
  have split : W.m.t.bare.Split N C i κ a.hist = W.m.t.Split N C i κ a.hist := by
    simp only [Tables.Split, Tables.bare, update_of_ne n]
  rw [lower_prim, Mid.pad_new (m := { W.m with read := ρ, used := χ }) _ _ r.mem ((c.now i).unfixed κ (p.slot.symm ▸ f)).1 ((c.now i).unsent κ f).2, PMF.map_comp, split,
    ← PMF.map_id (PMF.bind (unif Padded) _)]
  refine Exact.map (Exact.imp (pad_tie (World.padded_free (a := a) (w := w) c (.inl p))
    fun l s => World.padded_last r.mem (r.last c p l s)) fun y _ z _ e => ⟨congrArg (· + _) e.1, rfl, ?_, c.send r (c.padded p d e.2)⟩)
  simp only [comp, Mid.shownAt, Mid.fixedAt, Tables.bare, update_of_ne n, update_comm n]

variable {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
/-- The message without its tags. -/
def bodyOf (T : ℕ) (a : Seat Λ) (κ : ℕ) (x : Padded) : Message :=
  { padded := used κ x, shown := if κ = 26 ∧ a.me.val < T then a.draw.projected a.view.bits else 0,
    list := if κ = 29 then a.view.list a.points else 0 }
/-- The rest of the step after the pad, at the party and at the simulator. -/
def restReal (T N : ℕ) (a : Seat Λ) (κ : ℕ) (x : Padded) : Steps Λ (Message × Seat Λ) :=
  if κ = 28 then (fun t => ({ bodyOf T a κ x with tags := t }, { a with round := κ })) <$> a.tagsTo N .weights
  else pure (bodyOf T a κ x, { a with round := κ })
variable (T N C F) in
def restIdeal (b : Seat Λ) (κ : ℕ) (y : Whole.Message) (t : Tables Λ) (u : Padded) : Moves T N F (Message × Seat Λ × Tables Λ) :=
  let z : Message := { padded := used κ (y.padded + u + t.sides N C b.me κ b.hist), shown := y.shown, list := y.list }
  let t' := { t with said := update t.said κ (update (t.said κ) b.me (t.names b.me, b.hist)) }
  if κ = 28 then (fun r => ({ z with tags := r.1 }, { b with round := κ }, r.2)) <$> running T N C F (b.tagsTo N .weights) t'
  else pure (z, { b with round := κ }, t')
theorem speak_pad (p : PadRound κ) :
    a.speak T N κ = prim (.pad a.me κ a.hist (Seat.share T { a with round := κ } κ)) >>= restReal T N a κ := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : κ = 23 ∨ κ = 25 ∨ κ = 26 ∨ κ = 27 ∨ κ = 28 ∨ κ = 29 := by unfold PadRound at p; omega
  all_goals
    unfold restReal
    simp only [Seat.speak, bodyOf, bind_map_left, bind_pure_comp, Nat.reduceEqDiff, false_and, true_and, if_false, if_true]
    rfl
theorem dress_pad (p : PadRound κ) (b : Seat Λ) (y : Whole.Message) (t : Tables Λ) : dress T N C F b κ y t =
    (if t.Split N C b.me κ b.hist then sample (unif Padded) else pure 0) >>= restIdeal T N C F b κ y t := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : κ = 23 ∨ κ = 25 ∨ κ = 26 ∨ κ = 27 ∨ κ = 28 ∨ κ = 29 := by unfold PadRound at p; omega
  all_goals
    unfold restIdeal
    simp only [dress]
    split_ifs <;> rfl
theorem send_rest (s : Whole.Run) (h : κ ≠ 24) (u : Padded) :
    (s.send T N C i κ w u).1.shown = (if κ = 26 ∧ i.val < T then (s.draws i).projected w.bits else 0) ∧
    (s.send T N C i κ w u).1.list = if κ = 29 then w.list (s.points T N C i) else 0 := by
  unfold Run.send; dsimp only
  rw [if_neg (show ¬ (κ = 24 ∧ i.val < T) from fun q => h q.1)]
  by_cases q : κ = 26 ∧ i.val < T
  · rw [if_pos q, if_pos q, if_neg (show κ ≠ 29 by omega)]; exact ⟨rfl, rfl⟩
  rw [if_neg q, if_neg q]
  by_cases q' : κ = 29
  · rw [if_pos q', if_pos q']; exact ⟨rfl, rfl⟩
  · rw [if_neg q', if_neg q']; exact ⟨rfl, rfl⟩
theorem World.Ready.body (c : W.Core T N C v) (r : W.Ready T N C v i κ a w) (p : PadRound κ) (x u : Padded) :
    bodyOf T a κ x = { padded := used κ x, shown := ((W.noted T N C i κ a).send T N C i κ w u).1.shown,
                       list := ((W.noted T N C i κ a).send T N C i κ w u).1.list } := by
  unfold PadRound at p
  have e₁ : (if κ = 26 ∧ a.me.val < T then a.draw.projected a.view.bits else 0) =
      if κ = 26 ∧ i.val < T then ((W.noted T N C i κ a).draws i).projected w.bits else 0 := by
    rw [r.me, r.view.1 (by omega)]
    refine if_ctx_congr .rfl (fun q => ?_) fun _ => rfl
    rw [r.draw q.2, if_neg (by omega), ← c.first.1]; rfl
  have e₂ : (if κ = 29 then a.view.list a.points else 0) = if κ = 29 then w.list ((W.noted T N C i κ a).points T N C i) else 0 := by
    refine if_ctx_congr .rfl (fun q => ?_) fun _ => rfl
    rw [r.points, if_neg (by omega), if_neg (by omega), World.noted_eq (by omega) (by omega), r.view.1 (by omega)]
  rw [bodyOf, e₁, e₂, (send_rest _ (by omega) u).1, (send_rest _ (by omega) u).2]
/-- **The padded messages.** -/
theorem speaks_pad (κ : ℕ) (p : PadRound κ) : Speaks κ := by
  intro Λ T N C loads E F v W i a w m n g l _ c r d _
  have q := p; unfold PadRound at q
  obtain rfl := r.me
  have e : ∀ (x : Prop) [Decidable x] (s : Played T N F × Answers), lawWith (game T N C loads F)
      (if x then sample (unif Padded) else pure 0) s = (if x then unif Padded else .pure 0).map (·, s) := fun x _ s => by
    split_ifs
    exacts [rfl, by rw [PMF.pure_map]; rfl]
  have := (pad_stage c r p d).bind (S := Said T N C F v W a.me n g l) (f := fun y => lawWith (lower N C v) (restReal T N a κ y.1) y.2)
    (g := fun z => lawWith (game T N C loads F)
      (restIdeal T N C F a.face κ ((W.noted T N C a.me κ a).send T N C a.me κ w z.1).1 W.m.t.bare z.2)
      ((n, ((W.noted T N C a.me κ a).send T N C a.me κ w z.1).2, g, l), W.o)) ?_
  · rw [speak_pad p, r.share c (by omega)]
    simp only [dress_pad p, lawWith_seq, e, PMF.bind_bind, PMF.bind_map, comp_def] at this ⊢
    exact this
  rintro ⟨x, o, m'⟩ - ⟨u, u'⟩ - ⟨ex, eo, et, k⟩
  dsimp only at ex eo et k ⊢
  simp only [restReal, restIdeal, show a.face.me = a.me from rfl, show a.face.hist = a.hist from rfl,
    show W.m.t.bare.names a.me = W.m.t.names a.me from rfl]
  rw [← et, Order.send_padded, r.body c p _ u, ← ex, eo]
  split_ifs with h
  · subst h
    rw [lawWith_map, lawWith_map]
    refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a .weights ((update_twice ..).trans (if_pos ⟨rfl, rfl⟩)) _) ?_)
    rintro y - _ - ⟨rfl, o, k'⟩
    exact ⟨rfl, rfl, o, _, _, rfl, k'⟩
  · exact .pure ⟨rfl, rfl, rfl, _, _, rfl, k⟩
end Graupel.Keygen.Links
