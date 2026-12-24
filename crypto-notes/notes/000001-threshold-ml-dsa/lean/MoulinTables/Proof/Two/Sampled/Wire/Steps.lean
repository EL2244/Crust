import MoulinTables.Proof.Two.Sampled.Wire.Frame

/-! # The two hosts in two rounds, move by move -/
noncomputable section
namespace MoulinTables.Two.Wire.Chained
open Common Common.KeyOnly Function Classical
open Finset hiding image
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

abbrev Ans : Bytes ⊕ Wire.Move R → Type := Two (fun _ => Out) Wire.Move.Reply
abbrev Run (R : Rings p) := With R Bytes fun _ => Out
abbrev Both (R : Rings p) := Desk R × Vault p
def hostOf (g : (x : Wire.Move R) → Both R → Run R (x.Reply × Both R)) : (x : Bytes ⊕ Wire.Move R) → Both R → Run R (Ans x × Both R)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => g x s
/-- Named values with other moves. -/
def shifted (m : Named R) (δ : p.Party → Shift) : Named R := { m with move₁ := fun l => (δ l).1, move₂ := fun l => (δ l).2 }
def movesOf (m : Named R) : p.Party → Shift := fun l => (m.move₁ l, m.move₂ l)
def relay (μ : PMF Shift) : (x : Bytes ⊕ Wire.Move R) → Player R (Ans x)
  | .inr (.call (.hold j (.attempt a)) named) => do
    let δ ← sample (each p.N fun _ => μ)
    call (R := Ans) (.inr (.call (.hold j (.attempt a)) (update named (some (.attempt a)) (shifted (named (some (.attempt a))) δ))))
  | x => call (R := Ans) x
theorem moving_eq (μ) (A : Player R α) : Wire.moving μ A = A.via (relay μ) := by
  unfold Wire.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | _ | _ | _ | ⟨x, _⟩ <;> try rfl
abbrev Cells (p : Profile) := Option Item → p.Party → Shift
/-- The desk with the moves of the cells. -/
def place (u : Cells p) (W : Desk R) : Desk R := { W with named := fun k => (W.named k).map (shifted · (u k)) }
def lift {β : Type} (u : Cells p) (r : β × Both R) : β × Both R := (r.1, place u r.2.1, r.2.2)
def level (σ : Setting R) : Setting R := ⟨σ.A, shifted σ.key 0, fun y => shifted (σ.named y) 0, σ.chals⟩
theorem send_level (σ : Setting R) (o y j l) : send C C' (level σ) o y j l = send C C' σ o y j l := by cases l <;> rfl
theorem at_place (u) (W : Desk R) (k) : shifted ((place u W).at' k) 0 = shifted (W.at' k) 0 := by
  simp only [Desk.at', place]
  cases W.named k <;> rfl
theorem send_place (u) (W : Desk R) (c o y j l) : send C C' ((place u W).setting c) o y j l = send C C' (W.setting c) o y j l := by
  rw [← send_level, ← send_level C C' (W.setting c)]
  simp only [level, Desk.setting, at_place]
  rfl
theorem bunch_place (u) (W : Desk R) (k s a j b) : ((place u W).at' k).bunch C C' s a j b = (W.at' k).bunch C C' s a j b :=
  congrArg (fun m : Named R => m.bunch C C' s a j b) (a₁ := shifted ((place u W).at' k) 0) (a₂ := shifted (W.at' k) 0) (at_place u W k)

theorem mono {Z β : Type} {Y : Z → Type} {P P' : β → Prop} {c : Prog Z Y β} (h : Ends P c) (i : ∀ b, P b → P' b) : Ends P' c := by
  have := h.bind (P' := P') (f := pure) i
  rwa [bind_pure] at this
/-- Neither a commit nor a pass. -/
def Plain : Bytes ⊕ Wire.Move R → Prop | .inr (.commit ..) | .inr (.call (.hold ..) _) => False | _ => True
/-- The desk after such a move. -/
def Still (W W' : Desk R) : Prop := Calm W.book W'.book ∧ W'.named = W.named ∧ W'.committed = W.committed
theorem note_place (u) (W : Desk R) (named B) {x : Call p} (hx : ∀ j y, x ≠ .hold j y) (r) :
    (place u W).note named B x r = ((place u (W.note named B x r).1), (W.note named B x r).2) ∧ (W.note named B x r).1 = { W with book := B } := by
  cases x with
  | hold j y => exact (hx j y rfl).elim
  | list | step => cases r <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
theorem plain (ν μ) {x : Bytes ⊕ Wire.Move R} (hx : Plain x) (W : Desk R) (V : Vault p) :
    (∀ u, (relay μ x).serve (hostOf (Wire.move C C' Q key)) (place u W, V) = lift u <$> hostOf (moveWith ν C C' Q key) x (W, V)) ∧
    Ends (fun r => Still W r.2.1) (hostOf (moveWith ν C C' Q key) x (W, V)) := by
  have same : Still W W := ⟨.refl _, rfl, rfl⟩
  rcases x with z | z | ⟨j, a⟩ | ⟨j, n, i, k⟩ | ⟨x, named⟩
  · exact ⟨fun u => by simp only [relay, serve_call, hostOf, Functor.map_map, lift], .map (.all _ fun _ => same)⟩
  · exact ⟨fun u => by simp only [relay, serve_call, hostOf, moveWith, Wire.move, Functor.map_map, lift], .map (.all _ fun _ => same)⟩
  · exact hx.elim
  · have e (u) : (place u W).sentAt j n i = W.sentAt j n i := rfl
    simp only [relay, serve_call, hostOf, moveWith, Wire.move, e, bunch_place]
    cases W.sentAt j n i with
    | none => exact ⟨fun _ => rfl, same⟩
    | some κ =>
      simp only [Option.elim_some, _root_.map_bind]
      refine ⟨fun u => congrArg _ (funext fun s => ?_), .after _ fun s => .ite (fun _ => .map ?_) same⟩
      · split_ifs
        · rw [Functor.map_map]; rfl
        · rfl
      · exact mono ((leaves_step W.book (x := .reclaim j n i) trivial).serve _ V) fun o h => ⟨h, rfl, rfl⟩
  · have nh : ∀ j y, x ≠ .hold j y := fun j y e => by subst e; exact hx
    have r : relay μ (.inr (.call x named)) = call (R := Ans) (.inr (.call x named)) := by
      cases x <;> first | rfl | exact hx.elim
    have ad (u) : (place u W).Admits x = W.Admits x := by cases x <;> rfl
    have bk (u) : (place u W).book = W.book := rfl
    have pk (u) (W : Desk R) (l) : (place u W).picks l = W.picks l := by cases l <;> rfl
    simp only [r, serve_call, hostOf, moveWith, Wire.move, ad, bk]
    by_cases g : W.Admits x
    · simp only [if_pos g, _root_.map_bind]
      have q : Quiet x := by cases x <;> first | trivial | exact g.elim | exact hx.elim
      refine ⟨fun u => congrArg _ (funext fun o => ?_), ((leaves_step W.book q).serve _ V).bind fun o h => ?_⟩
      · obtain ⟨⟨r, B⟩, V'⟩ := o
        simp only [(note_place u W named B nh r).1]
        split
        · simp only [send_place, pk, _root_.map_bind, Functor.map_map, lift]
        · rfl
      · obtain ⟨⟨r, B⟩, V'⟩ := o
        have s : Still W (W.note named B x r).1 := by rw [(note_place 0 W named B nh r).2]; exact ⟨h, rfl, rfl⟩
        dsimp only
        split
        · exact .after _ fun _ => .map (.all _ fun _ => s)
        · exact s
    · simp only [if_neg g]; exact ⟨fun _ => rfl, same⟩

/-! ## A pass -/
/-- The desk after a pass. -/
def passed (W : Desk R) (named : Option Item → Named R) (j : p.Party) (y : Item) : Desk R := (W.note named (held C W.book j y) (.hold j y) ()).1
theorem move_hold (W : Desk R) (V : Vault p) (j y named) :
    Wire.move C C' Q key (.call (.hold j y) named) (W, V) = pure (((), none), passed C W named j y, V) := by
  rw [Wire.move, if_pos (by trivial), beside, step_hold]; rfl
/-- Cells that were not named take new values. -/
def merge (W : Desk R) (u n : Cells p) : Cells p := fun k => if W.named k = none then n k else u k
theorem passed_place (u n : Cells p) (W : Desk R) (named j y) :
    passed C (place u W) (fun k => shifted (named k) (n k)) j y = place (merge W u n) (passed C W named j y) := by
  simp only [passed, Desk.note, place, merge]
  congr 1
  funext k
  by_cases g : (held C W.book j y).mark j y ≠ none ∧ (k = none ∨ k = some y) <;> simp only [g, if_true, if_false] <;>
    cases e : W.named k <;> simp [shifted] <;> split_ifs <;> rfl
/-- The values that a pass names for new cells. -/
def fresh (μ : PMF Shift) (named : Option Item → Named R) : Item → PMF (Cells p)
  | .attempt a => (each p.N fun _ => μ).map (update (fun k => movesOf (named k)) (some (.attempt a)))
  | _ => .pure fun k => movesOf (named k)
theorem relay_hold (μ u) (W : Desk R) (V : Vault p) (j y named) {τ : Type} (h t) (ψ : (Ans (R := R) (.inr (.call (.hold j y) named)) × Both R) × τ → ENNReal) :
    mean (lawWith h ((relay μ (.inr (.call (.hold j y) named))).serve (hostOf (Wire.move C C' Q key)) (place u W, V)) t) ψ =
      mean (fresh μ named y) fun n => ψ ((((), none), place (merge W u n) (passed C W named j y), V), t) := by
  cases y with
  | attempt a =>
    simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left, hostOf, move_hold, lawWith_sample_seq, mean_bind, fresh, mean_map,
      lawWith_pure, mean_pure]
    refine mean_congr _ fun δ _ => ?_
    rw [← passed_place]
    congr 5
    funext k
    by_cases e : k = some (.attempt a)
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]; rfl
  | kit | coin =>
    simp only [relay, serve_call, hostOf, move_hold, fresh, lawWith_pure, mean_pure]
    rw [← passed_place]; rfl

/-! ## A commit -/
/-- The book after the ideal commit. -/
def counted (W : Desk R) (a : Name) : Book p :=
  if Commits C Q W.book a ((W.at' (some (.attempt a))).split C' a) then { W.book with committed := insert a W.book.committed, tries := W.book.tries + 1 }
  else W.book
theorem booked_commit (W : Desk R) (V : Vault p) (a) (s : Split p) (e : Commits C Q W.book a s = Commits C Q W.book a ((W.at' (some (.attempt a))).split C' a)) :
    ∃ r, beside (R := R) key (Book.step C C' Q (.commit a s) W.book) V = pure ((r, counted C C' Q W a), V) := by
  rw [beside, step_commit, counted, e]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- The message and the desk after a commit with the noise `y`. -/
def after (W : Desk R) (V : Vault p) (j : p.Party) (a : Name) (y : Pair) : Run R (Option (Message R) × Both R) := do
  let u ← send C C' (W.setting []) (values key V) y j (.commit a)
  pure (some ⟨.commit a, u⟩, { W with book := counted C C' Q W a, committed := insert (j, a) W.committed }, V)
def sharesOf (W : Desk R) (V : Vault p) (j : p.Party) (a : Name) : Shares := let m := W.at' (some (.attempt a)); let x := (V.attempts a).x
  (fun i => (m.share₁ C' a x.1 j i).val, fun i => (m.share₂ C' a x.2 j i).val)
/-- The commit is sent. -/
def Sends (W : Desk R) (j : p.Party) (a : Name) : Prop := W.Waits j a ∧ a ∈ (counted C C' Q W a).committed
theorem with_commit (ν) (W : Desk R) (V : Vault p) (j a) : moveWith ν C C' Q key (.commit j a) (W, V) =
    if Sends C C' Q W j a then sample (ν (sharesOf C' W V j a)) >>= after C C' Q key W V j a else pure (none, W, V) := by
  obtain ⟨r, e⟩ := booked_commit C C' Q key W V a _ rfl
  simp only [moveWith, e, pure_bind, Sends]
  by_cases g : W.Waits j a <;> by_cases g' : a ∈ (counted C C' Q W a).committed <;> simp only [g, g', if_true, if_false, and_self, and_false, false_and]
  rfl
theorem move_commit (u) (W : Desk R) (V : Vault p) (j a) (hn : W.Waits j a → W.named (some (.attempt a)) ≠ none) :
    Wire.move C C' Q key (.commit j a) (place u W, V) = if Sends C C' Q W j a then
      sample (exactNoise p.row.n p.dev (sharesOf C' W V j a) (u (some (.attempt a)) j)) >>= fun y => lift u <$> after C C' Q key W V j a y
    else pure (none, place u W, V) := by
  by_cases g : W.Waits j a
  · obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (hn g)
    have a₁ : W.at' (some (.attempt a)) = m := by simp [Desk.at', hm]
    have a₂ : (place u W).at' (some (.attempt a)) = shifted m (u (some (.attempt a))) := by simp [Desk.at', place, hm]
    obtain ⟨r, e⟩ := booked_commit C C' Q key W V a ((shifted m (u (some (.attempt a)))).split C' a) (by rw [a₁]; rfl)
    have e : beside (R := R) key (Book.step C C' Q (.commit a ((shifted m (u (some (.attempt a)))).split C' a)) (place u W).book) V = pure ((r, counted C C' Q W a), V) := e
    have g₂ : (place u W).Waits j a := g
    rw [Wire.move, if_pos g₂]
    dsimp only
    rw [a₂, e]
    simp only [pure_bind, Sends, g, true_and]
    split_ifs
    · simp only [send_place, after, sharesOf, a₁, _root_.map_bind, map_pure, lift]
      congr 1
    · rfl
  · have g₂ : ¬ (place u W).Waits j a := g
    simp only [Wire.move, if_neg g₂, Sends, g, false_and, if_false]

end MoulinTables.Two.Wire.Chained
