import OutsideTables.Proof.Wire.Ends.Relay.Defs

/-! # One call in three runs: on the ideal steps, in the translator's copy, and on messages -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} (g : (z : U R) → UV R z) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key) {α : Type}

/-! ## Hosts -/
def ownOf : (z : Own R) → z.Val := fun z => g (.inr (.inr z))
/-- What answers the cells. -/
def lower : (x : Cell R) → Unit → PMF (x.Val R × Unit) := fun x _ => .pure (g (.inr x), ())
/-- What answers the calls of the translator. -/
def upper := fun x s => fixed g (above (R := R) C Cs cap key x s)
theorem owns_lower : Owns (ownOf g) (lower g) := fun _ _ => rfl
theorem owns_upper : Owns (ownOf g) (upper g C Cs cap key) := fun z t => by
  simp only [upper, above, cells, mine, via_call, fixed_map, fixed_call, PMF.pure_map]; rfl
theorem fixed_cells (c : Work R α) : fixed g (cells c) = (lawWith (lower g) c ()).map Prod.fst := by
  induction c with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => simp only [lawWith, lower, PMF.pure_bind]; exact ih _
theorem upper_hash (z : Bytes) (u) : lawWith (upper g C Cs cap key) (pass (.inl z)) u = .pure (hashOf g z, u) := by
  simp only [pass, lawWith_call, upper, above, hashed, fixed_map, fixed_call, PMF.pure_map]
/-- A step on the ideal steps. -/
abbrev ideal' (x : Call p) (B : Book p) (V : Vault p) := stepBy (hashOf g) C Cs cap (Vault.answer key) (B.Lets x) x B V
theorem upper_call (x : Call p) (B V) : lawWith (upper g C Cs cap key) (pass (.inr x)) (B, V) =
    (ideal' g C Cs cap key x B V).map fun o => (o.1.1, o.1.2, o.2) := by
  have : (fun x V => fixed g (guard (R := R) key x V)) = beside (hashOf g) (Vault.answer key) := by
    funext x V
    rcases x with x | x
    · simp only [guard, hashed, fixed_map, fixed_call, PMF.pure_map, beside]
    · exact fixed_sample _ _
  simp only [pass, lawWith_call, upper, above, fixed_map, fixed_serve, this]; rfl
theorem fixed_stepsMove {C'} (x s) : fixed g (stepsMove C C' Cs cap key x s) =
    (lawWith (upper g C Cs cap key) (relay C C' Cs cap x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [stepsMove, fixed_map, fixed_serve]; rfl

/-! ## The copy -/
/-- The answers that the copy of the book gets. -/
def echoed : (x : Call p) → x.Reply → Answers p
  | .key, r, .key, V => .pure (r, V)
  | .list .., r, .complete .., V | .mask .., r, .mask .., V => .pure (r.join.getD 0, V)
  | .ask .., r, .verdict .., V => .pure (r.join, V)
  | _, _, .plus e l i, V => Vault.answer key (.plus e l i) V
  | _, _, y, V => .pure (blank y, V)
theorem echoed_plus (x : Call p) (r e l i V) : echoed key x r (.plus e l i) V = Vault.answer key (.plus e l i) V := by cases x <;> rfl
theorem upper_via (x : Call p) (r : x.Reply) (c : Code p α) (B V) (hk : B.key ≠ none) :
    lawWith (upper g C Cs cap key) (c.via fun | .inl z => pass (.inl z) | .inr z => echo x r z) (B, V) =
      (lawWith (beside (hashOf g) (echoed key x r)) c V).map fun o => (o.1, B, o.2) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · erw [upper_hash]; simp only [beside, PMF.pure_bind]; exact ih _ _
    · have : lawWith (upper g C Cs cap key) (echo x r z) (B, V) = (echoed key x r z V).map fun o => (o.1, B, o.2) := by
        have pl (e l i) : lawWith (upper g C Cs cap key) (pass (.inr (.plus e l i))) (B, V) =
            (Vault.answer key (.plus e l i) V).map fun o => (o.1, B, o.2) := by
          obtain ⟨k, h⟩ := Option.ne_none_iff_exists'.1 hk
          rw [upper_call]; simp only [stepBy, Book.step, h, act, lawWith_map, PMF.map_comp]; erw [law_vault]; rfl
        cases z with
        | plus => rw [echoed_plus]; cases x <;> exact pl ..
        | _ => cases x <;> simp only [echo, echoed, lawWith_pure, PMF.pure_map]
      exact (congrArg (PMF.bind · _) this).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun o => ih _ _)))
variable {C Cs cap key} {H : Bytes → Out} {gate : Prop} {B : Book p}
theorem pure_inj {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
variable (Cs) in
/-- The end of Mask, where `d` is the number that the ideal step shows. -/
def finish (d : Pick → Fp) (B : Book p) (j : p.Holder) (n : Name) (o : Open p) : Option Pick → Option (Option Fp) × Book p
  | none => (none, B.close j n)
  | some π => let B' := B.masked j n o π
    (B.records n).elim (some none, B') fun r => if B'.Agreed Cs o.list (.mask o.list o.picks.length π) then
      (some (some (d π)), B'.note n { r with masks := update r.masks o.picks.length (some (π, d π)) }) else (some none, B')
theorem law_mask {ans : Answers p} (hp : ∀ e l i V, ans (.plus e l i) V = Vault.answer key (.plus e l i) V) (d : Vault p → Name → Name → MoulinCores.Chal → Fp)
    (hm : ∀ a κ c V, ans (.mask a κ c) V = .pure (d V a κ c, V)) (hB : B.key = some key.pub) {j n o e} (ho : B.lists j n = some o) (he : o.seeds = some e)
    (lt : o.picks.length < o.list.positions.length) (V) : let x := o.list.at o.picks.length
    stepBy H C Cs cap ans gate (.mask j n o.picks.length) B V = (Vault.answer key (.plus e o.list o.picks.length) V).map fun y =>
      (finish Cs (fun π => d y.2 x.attempt x.kit π.chal) B j n o (pickOn H key o.list o.picks.length y.1), y.2) := by
  simp only [stepBy, Book.step, hB, act, ho, Option.elim, he, lt, and_self, if_true]
  rw [lawWith_seq, law_pick, hp, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  simp only [comp_apply]
  rcases pickOn H key o.list o.picks.length y.1 with _ | π
  · rfl
  show lawWith _ (Option.elim (B.records n) _ _) _ = _
  simp only [finish]
  rcases B.records n with _ | r
  · simp only [Option.elim, ← he]; rfl
  · simp only [Option.elim, ← he]
    by_cases w : (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π)
    · erw [if_pos w, if_pos w, lawWith_map, law_vault, hm, PMF.pure_map]; rfl
    · erw [if_neg w, if_neg w]; rfl
theorem mask_shut (hB : B.key ≠ none) {j n i o} (ho : B.lists j n = some o) (h : ¬ (o.seeds ≠ none ∧ i = o.picks.length ∧ i < o.list.positions.length)) :
    Book.step C Cs cap gate (.mask j n i) B = pure (none, B.close j n) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hB
  simp only [Book.step, e, act, ho, Option.elim]
  split
  · next c hc => rw [if_neg fun u => h ⟨by simp [hc], u⟩]
  · rfl
/-- The copy repeats the step. -/
theorem replay (hk : ∀ k ∈ B.key, k = key.pub) (x : Call p) (V) {o} (ho : o ∈ (stepBy H C Cs cap (Vault.answer key) gate x B V).support) :
    ∃ r, stepBy H C Cs cap (echoed key x o.1.1) gate x B o.2 = .pure ((r, o.1.2), o.2) := by
  have ret {α : Type} {a : α} {o : α × Vault p} {V} (e : o ∈ (lawWith (beside H (Vault.answer key)) (pure a) V).support) : o = (a, V) :=
    (PMF.mem_support_pure_iff ..).1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} {V} (e : o ∈ (lawWith (beside H (Vault.answer key)) (f <$> vault z) V).support) :
      ∃ r ∈ (Vault.answer key z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, law_vault] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have out {α : Type} {z : Ask p} {f : z.Reply → α} {r y W} (e : echoed key x r z W = .pure (y, W)) :
      lawWith (beside H (echoed key x r)) (f <$> vault z) W = .pure (f y, W) := by rw [lawWith_map, law_vault, e, PMF.pure_map]
  unfold stepBy Book.step at ho ⊢
  cases hB : B.key with
  | none =>
    rw [hB] at ho
    cases x with
    | key =>
      dsimp only at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨_, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
    | _ => rw [ret ho]; exact ⟨_, rfl⟩
  | some k =>
    obtain rfl := hk k hB
    rw [hB] at ho
    dsimp only at ho ⊢
    by_cases hx : Still x
    · obtain ⟨a, e, -⟩ := act_quiet C Cs cap (B := B) gate key.pub hx
      rw [e] at ho ⊢; rw [ret ho]; exact ⟨_, rfl⟩
    cases x with
    | plus e l i =>
      obtain ⟨r, a, rfl⟩ := ask ho
      exact ⟨_, out (plus_again key (plus_grown key a).2)⟩
    | nonce | kit =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨_, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
    | commit =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
      · rw [ret ho]; exact ⟨_, rfl⟩
    | list j n msg pairs named =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
      all_goals rw [ret ho]; exact ⟨_, rfl⟩
    | mask j n i =>
      rcases hs : B.lists j n with _ | s
      · simp only [act, hs, Option.elim] at ho ⊢; rw [ret ho]; exact ⟨_, rfl⟩
      have back (ans : Answers p) (V) : lawWith (beside H ans) (B.act C Cs cap gate key.pub (.mask j n i)) V = stepBy H C Cs cap ans gate (.mask j n i) B V := by
        simp only [stepBy, Book.step, hB]
      rw [back] at ho ⊢
      by_cases u : s.seeds ≠ none ∧ i = s.picks.length ∧ i < s.list.positions.length
      swap
      · simp only [stepBy, mask_shut (by simp [hB]) hs u] at ho ⊢; rw [ret ho]; exact ⟨_, rfl⟩
      obtain ⟨u, rfl, lt⟩ := u
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 u
      rw [law_mask (fun _ _ _ _ => rfl) _ (fun _ _ _ _ => rfl) hB hs hc lt] at ho
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
      rw [law_mask (echoed_plus key _ _) _ (fun _ _ _ _ => rfl) hB hs hc lt, plus_again key (plus_grown key hy).2, PMF.pure_map]
      dsimp only
      rcases pickOn H key s.list s.picks.length y.1 with _ | π
      · exact ⟨_, rfl⟩
      simp only [finish]
      rcases B.records n with _ | r
      · exact ⟨_, rfl⟩
      · simp only [Option.elim]; split_ifs <;> exact ⟨_, rfl⟩
    | ask n i =>
      simp only [act] at ho ⊢
      rcases hr : B.records n with _ | r
      · rw [hr] at ho; rw [ret ho]; exact ⟨_, rfl⟩
      rcases hy : r.masks i with _ | y
      · simp only [hr, Option.elim, hy] at ho ⊢; rw [ret ho]; exact ⟨_, rfl⟩
      simp only [hr, Option.elim, hy] at ho ⊢
      split_ifs at ho ⊢
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
      · rw [ret ho]; exact ⟨_, rfl⟩
    | _ => exact (hx trivial).elim
theorem Goes.key_stays {ans x r B' V V'} (h : Goes H key C Cs cap ans gate B V x r B' V') (e : B.key ≠ none) : B'.key = B.key := by
  cases h <;> first | rfl | exact (e ‹_›).elim
/-- **A call of the game with the step of the copy** is the step on the ideal steps. -/
theorem law_both (x : Call p) (W : Desk R) (V) (hk : ∀ k ∈ W.book.key, k = key.pub) :
    lawWith (upper g C Cs cap key) (both C Cs cap x W) (W.book, V) =
      (ideal' g C Cs cap key x W.book V).map fun o => ((o.1.1, { W with book := o.1.2 }), o.1.2, o.2) := by
  rw [both, lawWith_seq]; erw [upper_call]; rw [PMF.bind_map, ← PMF.bind_pure_comp]
  refine bind_congr_support _ fun o ho => ?_
  obtain ⟨r, e⟩ := replay hk x V ho
  have c : lawWith (upper g C Cs cap key) ((Book.step C Cs cap (W.book.Lets x) x W.book).via fun | .inl z => pass (.inl z) | .inr z => echo x o.1.1 z)
      (o.1.2, o.2) = .pure ((r, o.1.2), o.1.2, o.2) := by
    by_cases n : W.book.key = none
    · unfold stepBy at e
      simp only [Book.step, n] at e ⊢
      cases x with
      | key =>
        dsimp only at e ⊢; split_ifs at e ⊢
        · simp only [via_pure, lawWith_pure] at e ⊢; rw [(Prod.mk.inj (pure_inj e)).1]
        · simp only [via_map, vault, via_call, lawWith_map, lawWith_call, beside, echo, echoed, lawWith_pure, PMF.pure_map] at e ⊢
          rw [(Prod.mk.inj (pure_inj e)).1]
      | _ => simp only [via_pure, lawWith_pure] at e ⊢; rw [(Prod.mk.inj (pure_inj e)).1]
    · rw [upper_via g C Cs cap key x _ _ _ _ (((goes (fair_true key) hk x V ho).key_stays n).symm ▸ n)]
      exact (congrArg (PMF.map _) e).trans (PMF.pure_map ..)
  simp only [comp_apply, lawWith_map]
  exact (congrArg (PMF.map _) c).trans (PMF.pure_map ..)

/-! ## The book with other records -/
def swap (B : Book p) (ρ : Name → Option (Record p)) : Book p := { B with records := ρ }
/-- The same coins have records. -/
def Same (ρ ρ' : Name → Option (Record p)) : Prop := ∀ n, ρ n = none ↔ ρ' n = none
theorem Same.update {ρ ρ'} (h : Same (p := p) ρ ρ') (n) (r r' : Record p) : Same (update ρ n (some r')) (update ρ' n (some r)) := fun m => by
  by_cases e : m = n
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]; exact h m
/-- The calls that read no record. -/
def Blind : Call p → Prop | .list .. | .mask .. | .ask .. => False | _ => True
theorem step_swap {x : Call p} (hx : Blind x) (ρ) : Book.step C Cs cap gate x (swap B ρ) = (fun o => (o.1, swap o.2 ρ)) <$> Book.step C Cs cap gate x B := by
  have upon (j n) (f f' : Open p → Option (Book p)) (h : ∀ o, f' o = (f o).map (swap · ρ)) :
      (swap B ρ).onList j n f' = ((B.onList j n f).1, swap (B.onList j n f).2 ρ) := by
    unfold onList
    rw [show (swap B ρ).lists j n = B.lists j n from rfl]
    rcases B.lists j n with _ | o
    · rfl
    · simp only [Option.elim, h]; rcases f o with _ | _ <;> rfl
  unfold Book.step
  rw [show (swap B ρ).key = B.key from rfl]
  cases B.key with
  | none => cases x <;> first | rfl | (dsimp only; erw [apply_ite (Functor.map _)]; simp only [map_pure, Functor.map_map]; rfl)
  | some k =>
    cases x with
    | list | mask | ask => exact hx.elim
    | nonce | kit | commit => simp only [act]; erw [apply_ite (Functor.map _)]; simp only [map_pure, Functor.map_map]; rfl
    | key | drop | close | restart => rfl
    | plus => simp only [act, Functor.map_map]
    | order | draw | join => simp only [act, map_pure]; erw [apply_ite (fun o : _ × Book p => (o.1, swap o.2 ρ))]; rfl
    | take j b => simp only [act, map_pure]; by_cases e : b ∈ B.live j <;> by_cases gate <;> simp only [swap, *, if_true, if_false] <;> rfl
    | spend j y => simp only [act, map_pure]; rw [show (swap B ρ).mark j y = B.mark j y from rfl]; cases B.mark j y <;> rfl
    | answer j n i =>
      simp only [act, map_pure]; refine congrArg _ (upon _ _ _ _ fun o => ?_)
      split
      · split_ifs <;> rfl
      · rfl
    | _ => simp only [act, map_pure]; refine congrArg _ (upon _ _ _ _ fun o => ?_); split_ifs <;> rfl
theorem local_swap {ρ} (h : (swap B ρ).Local Cs) : B.Local Cs :=
  h.of_stays (.of_marks rfl rfl rfl rfl rfl rfl (fun _ _ e => e) fun _ _ e => e) rfl rfl rfl h.newest h.live

end OutsideTables.Wire.Ends
