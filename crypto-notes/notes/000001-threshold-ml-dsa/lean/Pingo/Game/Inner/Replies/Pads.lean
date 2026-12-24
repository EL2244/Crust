import Pingo.Game.Inner.Replies.Moves

/-! # Pingo: padded cells, and the call that opens a state -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {T pick}
  {s : St Γ} {t : Fips}

/-- Each leaf has its secrets. -/
def Leafed (l : Ledger Γ) (s : St Γ) : Prop := ∀ pid b k j, l.Has (.leaf pid b k j) → s.att pid b k j ≠ none
theorem padOf_cells {pid b k j w} (h : l.twist pid b k j = none) (v : Pad 10) (z : Secret Γ) :
    padOf key (⟨.cells pid b k j w, v⟩ :: l) { s with toTruth := s.put pid b k j z } =
      fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then v - cellsOf key z.nonce else padOf key l s p b' j' k' := by
  funext p b' j' k'
  by_cases e : (p, b', j', k') = (pid, b, j, k)
  · cases e; simp only [padOf, twist_hit, if_true, Option.elim, got_hit, Option.getD_some, Truth.put]
  · have e₁ : (pid, b, k, j) ≠ (p, b', k', j') := fun c => e (by cases c; rfl)
    have e₂ : ∀ w', Inner.cells p b' k' j' w' ≠ .cells pid b k j w := fun _ c => e (by cases c; rfl)
    simp only [padOf, twist_hit, if_neg e, if_neg e₁, if_neg e₁.symm, got_skip (e₂ _), Truth.put]
theorem moves_cells (g : Good C l) (f : Leafed l s) {pid b k j w} (h : l.Allows C T pick (.cells pid b k j w)) :
    Moves C key part l s t (.cells pid b k j w) 0 := fun G _ => by
  obtain ⟨ht, hc, L, hL, -, -, -, hk⟩ := id h
  obtain ⟨L', hL', hl⟩ := g.commit _ _ _ hc
  cases Option.mem_unique hL hL'
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (f _ _ _ _ (hl k hk))
  have lifted : ∀ v z U V, lift C key (⟨.cells pid b k j w, v⟩ :: l) { s with toTruth := s.put pid b k j z } U V =
      fill { s with toTruth := s.put pid b k j z } (sdOf l U (coverOf C l V))
        (fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then v - cellsOf key z.nonce else padOf key l s p b' j' k')
        (coverOf C l V) := fun v z U V => by
    have : coverOf C (⟨.cells pid b k j w, v⟩ :: l) V = coverOf C l V := by funext ct p j; exact coverOf_other g h nofun nofun
    rw [lift, this, sdOf_skip g h nofun nofun, padOf_cells ht]
  have hz' : ∀ U V, (lift C key l s U V).att pid b k j = some z := fun _ _ => hz
  simp only [stage, Nat.reduceLT, if_true, if_false, base, truth, Option.mem_def.1 hL, hz, hz', Option.elim, Option.bind_some, Option.map_some,
    St.commit, mean_lawWith_map, mean_lawWith_sample_seq, mean_lawWith_sample, mean_lawWith_pure, mean_map', add_zero, lifted]
  rw [both_comm]
  refine mean_mono _ fun y _ => le_of_eq ?_
  rw [both_comm]
  refine Eq.trans ?_ (mean_unif_equiv (Equiv.addLeft (cellsOf key y.1)) _)
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, fill, lift, Truth.put, cellsOf]

theorem below_map {Q α β : Type} {R : Q → Type} (n : Serial) (z : α) (z' : β) (f : Serial → Common.Prog Q R α) (f' : Serial → Common.Prog Q R β)
    (φ : Serial → α → β) (e : ∀ k < n, f' k = φ k <$> f k) :
    below n z' f' = (fun v k => if k < n then φ k (v k) else z') <$> below n z f := by
  have : (fun k : Fin n.val => f' (k.castLE n.2.le)) = fun k => φ (k.castLE n.2.le) <$> f (k.castLE n.2.le) :=
    funext fun k => e _ k.2
  rw [below, below, this, each_map, Functor.map_map, Functor.map_map]
  refine congrArg (· <$> _) (funext fun v => funext fun k => ?_)
  by_cases c : k.val < n.val
  · simp only [dif_pos c, if_pos (show k < n from c)]; rfl
  · rw [dif_neg c, if_neg (show ¬ k < n from c)]
theorem below_bind {Q α β γ : Type} {R : Q → Type} (n : Serial) (z : α) (z' : β) (f : Serial → Common.Prog Q R α) (f' : Serial → Common.Prog Q R β)
    (φ : Serial → α → β) (e : ∀ k < n, f' k = φ k <$> f k) (K : (Serial → α) → Common.Prog Q R γ) (K' : (Serial → β) → Common.Prog Q R γ)
    (hK : ∀ v, (∀ k, ¬ k < n → v k = z) → K v = K' fun k => if k < n then φ k (v k) else z') : below n z f >>= K = below n z' f' >>= K' := by
  rw [below_map n z z' f f' φ e, bind_map_left, below, bind_map_left, bind_map_left]
  exact congrArg _ (funext fun v => hK _ fun k c => dif_neg c)
theorem below_pure {Q α : Type} {R : Q → Type} (n : Serial) (z : α) :
    below n z (fun _ => (pure z : Common.Prog Q R α)) = pure fun _ => z := by
  rw [below, each_pure, map_pure]; simp only [dite_eq_ite, ite_self]
theorem moves_opens (g : Good C l) {ct j last} (h : l.Allows C T pick (.opens ct j last)) :
    Moves C key part l s t (.opens ct j last) 0 := by
  obtain ⟨⟨u, hu⟩, ⟨pid, b, L⟩, hy, -, hg, -⟩ := id h
  obtain ⟨-, y, hy', -, ht⟩ := g.reply _ _ _ hu
  cases Option.mem_unique hy hy'
  have hy := Option.mem_def.1 hy
  have sent : Sent l pid b j ct := ⟨⟨L, hy⟩, has_reply.2 ⟨u, hu⟩⟩
  have sd : ∀ U V, sdOf l U (coverOf C l V) pid b j = (l.replied ct j).getD 0 - ∑ p, (l.got (.gate ct p j)).elim 0 (·.2) := fun U V => by
    rw [g.sent sent]
    refine congrArg _ (sum_congr rfl fun p _ => ?_)
    rcases e : l.got (.gate ct p j) with _ | z
    · have : ¬ Hides C l ct p j := fun ⟨y, m, a, b, c⟩ => by
        cases Option.mem_unique m hy; exact got_eq_none.1 e (hg a p c b)
      simp [coverOf, e, this]
    · simp [coverOf, e]
  have past : ∀ k, ¬ k < L.size → padOf key l s pid b j k = 0 := fun k c => by
    rcases e : l.twist pid b k j with _ | w
    · simp only [padOf, e, Option.elim]
    · obtain ⟨-, M, hM, c'⟩ := g.cells _ _ _ _ _ (twist_mem e)
      cases Option.mem_unique hM (place_layout hy); exact (c c').elim
  refine moves_of_fill g h nofun nofun nofun nofun ?_ fun U V => ?_
  · simp only [stage, Nat.reduceLT, if_false, opens, hy, Option.elim, if_true, pure_bind]
    refine .seq _ fun r => .pure ?_
    cases last <;> exact holds_refl (by simp) _
  · have pad : ∀ v : Serial → Option Challenge,
        (fun k => (if k < L.size then (padOf key l s pid b j k, v k) else (0, none)).1) = padOf key l s pid b j := fun v => by
      funext k; split_ifs with c
      exacts [rfl, (past k c).symm]
    have body : ∀ k < L.size, ∃ w, l.twist pid b k j = some w := fun k hk => Option.ne_none_iff_exists'.1 (ht k hk)
    simp only [replied] at sd
    simp only [stage, Nat.reduceLT, if_false, opens, hy, if_true, pure_bind, base, truth, map_bind, map_pure, Option.elim_some, lift, fill]
    cases last with
    | none =>
      rw [below_map L.size none (0, none) (fun _ => pure none) _ (fun k c => (padOf key l s pid b j k, c)) fun k hk => ?_]
      · simp only [Option.elim_none, below_pure, map_pure, pure_bind, pad (fun _ => none), sd]
        exact congrArg (fun z : Option Sd => (pure ((z.getD 0 - _, _), _) : Common.P ((Sd × Cells) × St Γ))) (by rfl)
      · obtain ⟨w, hw⟩ := body k hk
        simp only [hw, padOf, Option.elim_some, Option.elim_none, map_pure, pure_bind, St.nonce, cellsOf, Nat.reduceLT, if_true, Option.map_none]
    | some y =>
      simp only [Option.elim_some, map_bind, map_pure]
      refine below_bind _ _ _ _ _ (fun k c => (padOf key l s pid b j k, c)) (fun k hk => ?_) _ _ fun v hv => ?_
      · obtain ⟨w, hw⟩ := body k hk
        simp only [hw, padOf, Option.elim_some, map_pure, map_bind, bind_assoc, St.nonce, cellsOf, Nat.reduceLT, if_true]
      · have : (fun k => (if k < L.size then (padOf key l s pid b j k, v k) else (0, none)).2) = v := by
          funext k; split_ifs with c
          exacts [rfl, (hv k c).symm]
        simp only [pad, this, sd]
        exact congrArg (fun z : Option Sd => (pure ((z.getD 0 - _, _), _) : Common.P ((Sd × Cells) × St Γ))) (by rfl)
end Pingo.Game.Replies
