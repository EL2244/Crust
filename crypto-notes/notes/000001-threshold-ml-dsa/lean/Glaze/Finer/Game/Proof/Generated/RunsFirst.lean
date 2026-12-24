import Glaze.Finer.Game.Proof.Generated.RunsSteps
-- A copy of `Glaze.Game.Proof.Generated.RunsFirst` for cells of 11 bits and more signers.
/-! # Honest key generation: steps 1 to 4 -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {w : Around Γ u} {R₀ Qa Qs Qr : ℕ} {z : Outer Γ test binds u} {r : Turn Γ test binds}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {x : PieceSet Γ.ρ → B32}

theorem deals_unique {U : PieceSet Γ.ρ} {j} (a : Deals i U) (b : Deals j U) : i = j := WithTop.coe_injective (a.symm.trans b)
theorem deals_not_mem {U : PieceSet Γ.ρ} (a : Deals i U) : i ∉ U.1 := mem_compl.1 (mem_of_min a)
theorem exists_deals (lt : Γ.ρ.T < Γ.ρ.N) (U : PieceSet Γ.ρ) : ∃ i, Deals i U := by
  refine min_of_nonempty (card_pos.1 ?_)
  rw [card_compl, U.2, Fintype.card_fin]; omega
/-- The seeds of party `i`. -/
def held (x : PieceSet Γ.ρ → B32) (i : Party Γ.ρ) : SeedList Γ.ρ := fun U => if i ∈ U.1 then none else some (x U)

theorem first_step {st c a} (pos : 0 < R₀) (tied : Tied st z.1) (cor : z.1.log.Corrupt = bad)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.1.log.events) (un : ∀ l x, .inr x ∉ z.1.shared.signed l) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inl (.keygen c a)) st) z fun r y => ∃ es sec, At bad [] es sec r y ∧
      Grows (fun _ => False) z.around y.around ∧ ∀ i, y.2.2 (.coin i (sec i).coin) = some (es i).digest := by
  refine (round _ (fun i y s => Posted i [] (fun b s w => w.2.2 (.coin i s.coin) = some b.digest) y (s.1 0)) tied
    (fun i => ⟨?_, fun _ t ⟨o, n, m⟩ => quiet _ _ _ _ _ m⟩) (fun i j w o n ne l => ⟨?_, fun c t ⟨o, n, m⟩ =>
      (List.mem_cons.1 m).elim (fun m => ne (by injection m with m; exact m.symm)) fun m => l.2 c t ⟨o, n, m⟩⟩)
    (fun i => only_step (only_bind (only_call trivial) fun _ => only_post ..))
    (fun i j y s w w' n b p => p.keep b.toExt fun _ _ => b.table _ _) fun i bad w g _ => ?_).mono fun _ _ c => cor ▸
      c.1.at (F := fun i b s w => w.2.2 (.coin i s.coin) = some b.digest) id un (fun _ _ _ _ _ _ m => (quiet _ _ _ _ _ m).elim) nofun c.2
  · refine lt_of_eq_of_lt (List.countP_eq_zero.2 fun e m => ?_) pos
    split
    exacts [(quiet _ _ _ _ _ m).elim, nofun]
  · refine lt_of_eq_of_lt ?_ l.1
    exact List.countP_cons_of_neg (by simpa using ne)
  · refine sat_turn (P := fun y r _ => Posted i [] (fun b s w => w.2.2 (.coin i s.coin) = some b.digest) y r) ?_
    exact does_bind (does_op (sat_bind.2 (sat_sample fun c => sat_map.2 (sat_holds.mono fun v w' e => does_post fun _ x _ => x.table _ _ e))))

theorem second_step {tag} (lt : Γ.ρ.T < Γ.ρ.N) (h : At bad [] e₁ sec r z) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2 >>= fun y => everyone (.inr (.seal tag)) y.2) z
      fun r y => ∃ e₂, ∃ x : PieceSet Γ.ρ → B32, At bad [e₁] e₂ sec r y ∧ Grows (· = 0) z.around y.around ∧
        ∀ (U : PieceSet Γ.ρ) l, l ∉ U.1 → y.1.shared.mail (e₁, U, l) = some (x U) := by
  rw [h.bodies]
  refine (h.round' e₁ (fun i y s w => (y = .quiet ∧ s = (some ⟨[e₁], e₁ i, none, true⟩, sec i)) ∧
      ∃ x : PieceSet Γ.ρ → B32, ∀ U l, Deals i U → l ∉ U.1 → w.1.mail (e₁, U, l) = some (x U))
    (fun i j _ s w w' n b ⟨e, x, p⟩ => ⟨e, x, fun U l d m => (b.dealt _ _ _ fun c => n (deals_unique c d)).trans (p U l d m)⟩)
    fun i bad ld w g _ => does_advance (fun l => g.signed l (h.signed l)) ?_).bind fun r y ⟨a, p⟩ => ?_
  · refine does_bind (does_op (sat_bind.2 (sat_sample fun x => sat_bind.2 ((sat_across (fun _ => True)
      (fun p _ w => Deals i p.1 → p.2 ∉ p.1.1 → w.1.mail (e₁, p.1, p.2) = some (x p.1)) (fun ⟨U, l⟩ w _ => ?_) trivial).mono
        fun _ w' c => sat_pure.2 (sat_pure.2 ⟨⟨rfl, rfl⟩, x, fun U l => c.2 (U, l)⟩)))))
    dsimp only
    split
    · next d =>
      refine sat_send d.1 ⟨trivial, fun _ _ => update_self .., fun p ne _ c a b => (update_of_ne (fun e => ne ?_) ..).trans (c a b)⟩
      exact (Prod.mk.inj e).2
    · next d => exact sat_pure.2 ⟨trivial, fun a b => (d ⟨a, b⟩).elim, fun _ _ _ => id⟩
  choose e x p using p
  choose d hd using exists_deals lt
  refine (round (x := .inr (.seal tag)) (fun _ => False) (fun i y s => Posted i [e₁] (fun _ s _ => s = sec i) y (s.1 0)) a.tied
    (fun _ => ⟨trivial, nofun⟩) (fun _ _ _ _ _ _ _ => ⟨trivial, nofun⟩) (fun i => only_step (only_elim only_pure fun _ => only_post ..))
    (fun i j y s _ _ _ b p => p.keep b.toExt fun _ _ => id) fun i bad w _ _ => ?_).mono fun r' y' c => ?_
  · refine sat_turn (P := fun y r _ => Posted i [e₁] (fun _ s _ => s = sec i) y r) ?_
    rw [(e i).2]
    exact does_post fun _ _ _ => rfl
  obtain ⟨es, sec', a', g', q⟩ := c.1.at (F := fun i _ s _ => s = sec i) id (fun l x m => h.unsigned l x (a.grows.unsigned (by simp) l x m))
    (fun _ => a.logged h.logged nofun fun i _ _ c => by cases (e i).1.symm.trans c) nofun c.2
  obtain rfl : sec' = sec := funext q
  exact ⟨es, fun U => x (d U) U, (a.corrupt.trans h.corrupt) ▸ a',
    a.grows.trans ⟨g'.toExt, fun _ => g'.mail id, fun _ => g'.fresh (by simp), fun _ => g'.unsigned id⟩,
    fun U l m => (congrFun (g'.mail id) _).trans (p _ U l (hd U) m)⟩

theorem third_step (h : At bad [e₁] e₂ sec r z) (mail : ∀ U l, l ∉ U.1 → z.1.shared.mail (e₁, U, l) = some (x U)) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2) z fun r y => ∃ e₃,
      At bad [e₁, e₂] e₃ (fun i => { sec i with seeds := held x i }) r y ∧ Grows (· = 1) z.around y.around ∧
      ∀ i U, i ∉ U.1 → y.2.2 (.digest e₁ U (x U)) = some ((e₃ i).digests U) := by
  refine (h.next (by simp) (fun i b s w => s = { sec i with seeds := held x i } ∧ ∀ U, i ∉ U.1 → w.2.2 (.digest e₁ U (x U)) = some (b.digests U))
    (fun i j _ s w w' _ b p => ⟨p.1, fun U m => b.table _ _ (p.2 U m)⟩) fun i bad ld w g => ?_).mono fun r y ⟨es, sec', a, g, p⟩ => ?_
  · refine does_bind (does_op (sat_bind.2 ((gives_across (v := held x i) fun U => ?_).sat ?_)))
    · unfold held; split
      · exact sat_pure.2 ⟨rfl, rfl⟩
      · next m => rw [← mail U i m, ← g.mail (by simp)]; exact gives_read
    rw [if_pos fun U m => by simp [held, m]]
    refine sat_map.2 ((sat_across (fun _ => True) (fun U v w => i ∉ U.1 → w.2.2 (.digest e₁ U (x U)) = some v) (fun U w _ => ?_) trivial).mono
      fun d w' c => does_post fun _ e _ => ⟨rfl, fun U m => e.table _ _ (c.2 U m)⟩)
    unfold held; split
    · next m => exact sat_pure.2 ⟨trivial, fun n => (n m).elim, fun _ _ _ => id⟩
    · exact (sat_holds.and (sat_ext _)).mono fun _ _ c => ⟨trivial, fun _ => c.1, fun _ _ _ a m => c.2.table _ _ (a m)⟩
  · obtain rfl : sec' = _ := funext fun i => (p i).1
    exact ⟨es, a, g, fun i => (p i).2⟩

theorem fourth_step (h : At bad [e₁, e₂] e₃ sec r z) (same : ∀ i U, i ∉ U.1 → z.2.2 (.digest e₁ U (x U)) = some ((e₃ i).digests U)) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (everyone (.inr (.next (bodies r.1))) r.2) z fun r y => ∃ e₄,
      At bad [e₁, e₂, e₃] e₄ sec r y ∧ Grows (· = 2) z.around y.around ∧ ∀ i, (e₄ i).bytes = (sec i).coin := by
  refine (h.next (by simp) (fun i b s _ => s = sec i ∧ b.bytes = s.coin) (fun _ _ _ _ _ _ _ _ => id)
    fun i bad ld w g => ?_).mono fun r y ⟨es, sec', a, g, p⟩ => ?_
  · change Does H test bad i (ite _ _ _) _ _ _
    rw [if_pos fun U m l n => Option.some.inj ((same l U n).symm.trans (same i U m))]
    exact does_bind (does_op (sat_pure.2 (does_post fun _ _ _ => ⟨rfl, rfl⟩)))
  · obtain rfl : sec' = _ := funext fun i => (p i).1
    exact ⟨es, a, g, fun i => (p i).2⟩

/-- The coins are open, and all parties hold their seeds. -/
structure Opened (bad : Party Γ.ρ → Prop) (e₁ e₂ e₃ e₄ : Entries Γ.ρ) (sec : Party Γ.ρ → Secrets Γ.ρ) (x : PieceSet Γ.ρ → B32)
    (r : Turn Γ test binds) (z : Outer Γ test binds u) : Prop where
  stage : At bad [e₁, e₂, e₃] e₄ sec r z
  seeds : ∀ i, (sec i).seeds = held x i
  coins : ∀ i, z.2.2 (.coin i (e₄ i).bytes) = some (e₁ i).digest
theorem four_steps {st} (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀) (tied : Tied st z.1) (cor : z.1.log.Corrupt = bad)
    (quiet : ∀ i run x o n, .step i run x o n ∉ z.1.log.events) (un : ∀ l x, .inr x ∉ z.1.shared.signed l) (fresh : Fresh z.2.2) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (relayed st 3) z fun r y =>
      ∃ e₁ e₂ e₃ e₄ sec x, Opened bad e₁ e₂ e₃ e₄ sec x r y ∧ Fresh y.2.2 := by
  simp only [relayed, if_true, Nat.succ_ne_zero, if_false, bind_pure]
  refine Sat.bind (Sat.bind (Sat.bind (first_step pos tied cor quiet un) fun r y ⟨e₁, sec, a, g, c⟩ => (second_step lt a).mono
    fun r' y' ⟨e₂, x, a', g', m⟩ => (⟨e₁, e₂, sec, x, a', g'.fresh (by simp) (g.fresh (by simp) fresh), fun i => g'.table _ _ (c i), m⟩ :
      ∃ e₁ e₂ sec, ∃ x : PieceSet Γ.ρ → B32, At bad [e₁] e₂ sec r' y' ∧ Fresh y'.2.2 ∧ (∀ i, y'.2.2 (.coin i (sec i).coin) = some (e₁ i).digest) ∧
        ∀ (U : PieceSet Γ.ρ) l, l ∉ U.1 → y'.1.shared.mail (e₁, U, l) = some (x U))) fun r y ⟨e₁, e₂, sec, x, a, f, c, m⟩ => (third_step a m).mono
    fun r' y' ⟨e₃, a', g', d⟩ => (⟨e₁, e₂, e₃, _, x, a', g'.fresh (by simp) f, fun i => g'.table _ _ (c i), fun _ => rfl, d⟩ :
      ∃ e₁ e₂ e₃ sec x, At bad [e₁, e₂] e₃ sec r' y' ∧ Fresh y'.2.2 ∧ (∀ i, y'.2.2 (.coin i (sec i).coin) = some (e₁ i).digest) ∧
        (∀ i, (sec i).seeds = held x i) ∧ ∀ i (U : PieceSet Γ.ρ), i ∉ U.1 → y'.2.2 (.digest e₁ U (x U)) = some ((e₃ i).digests U)))
    fun r y ⟨e₁, e₂, e₃, sec, x, a, f, c, s, d⟩ => (fourth_step a d).mono fun r' y' ⟨e₄, a', g', b⟩ =>
      ⟨e₁, e₂, e₃, e₄, sec, x, ⟨a', s, fun i => b i ▸ g'.table _ _ (c i)⟩, g'.fresh (by simp) f⟩

end Glaze.Game.Generated.Runs
