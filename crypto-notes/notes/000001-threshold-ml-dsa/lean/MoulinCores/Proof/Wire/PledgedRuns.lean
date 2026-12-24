import MoulinCores.Proof.Wire.PledgedForced

/-! # The game with pledges beside the translator, with the entries ahead filled in -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer Joined.Second
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair} {π : Open p}
  {W : Desk R} {V V' : Vault p} {y : Name → p.Party → Vec 5 Fq} {K : Patch p} {a : Name}

variable (key ν) in
/-- The law of the entries that are still to come. -/
def coming (V : Vault p) (a : Name) : PMF (p.Party → Pair × Vec 6 Fq) :=
  entries (Common.image key.1.2) (noiseOf ν V a) ((V.tries a).plan.honest \ (V.tries a).entered).toList (base key V a)
theorem Still.coming (h : Still π V V') (m : π a ≠ none) : coming key ν V' a = coming key ν V a := by
  obtain ⟨e₁, e₂, e₃⟩ := h a m
  simp only [Pledges.coming, base, e₁, e₂]
  exact entries_congr (fun j z => by simp only [noiseOf, e₁, e₃ j (mem_sdiff.1 (mem_toList.1 z)).1]) _
theorem Still.lag (h : Still π V V') : lag π V' = lag π V := funext fun a => by
  unfold Pledges.lag; split_ifs with m
  exacts [rfl, by rw [(h a m).1]]
variable (R) in
/-- The game with pledges, the list of the pledged attempts, and the values `R` of last entries after a pledge. -/
abbrev Ghost := (State (R := R) × Open p) × List Name × (Name → Vec 6 Fq)
/-- The memory of the translator and the state of its game, for the entries `τ` ahead. -/
def both (u : Ghost R) (τ : Name → p.Party → Pair × Vec 6 Fq) : Ahead p × State (R := R) :=
  let S := lag u.1.2 u.1.1.2.1
  (⟨u.1.2, {a | u.1.2 a ≠ none ∧ a ∈ u.1.1.1.book.rounded}, fun a j => if j ∈ S a then some (τ a j).2 else none⟩, fwd u.1.2 ⟨S, τ, u.2.2⟩ u.1.1)
variable (key ν) in
def fill (u : Ghost R) : PMF (Ahead p × State (R := R)) := (draws (coming key ν u.1.1.2.1) u.2.1).map (both u)
def ghost : (Bytes ⊕ Move R) ⊕ Name × Pledge p → Ghost R → List Name × (Name → Vec 6 Fq)
  | .inl (.inr (.call (.act n (.enter i j E _)) ..)), u => if lag u.1.2 u.1.1.2.1 (n, i) = {j} then (u.2.1, update u.2.2 (n, i) E) else u.2
  | .inr (a, _), u => if Started u.1.1.1.book a ∧ u.1.2 a = none then (a :: u.2.1, u.2.2) else u.2
  | _, u => u.2
variable (C) in
def Good (u : Ghost R) : Prop := Inv C u.1.2 u.1.1.1.book u.1.1.2.1 ∧ (∀ a, a ∈ u.2.1 ↔ u.1.2 a ≠ none) ∧ ∀ a, u.1.2 a = none ∨ lag u.1.2 u.1.1.2.1 a ≠ ∅ → u.2.2 a = 0

theorem fwd_redeem {J υ v} (e : π a = some (J, υ, v)) (g : p.OnGrid J) (o : a ∉ W.book.rounded) : fwd π K (roundAt a J υ v (W, V, y)) = fwd π K (W, V, y) := by
  have φ (b) : pending π { W.book with rounded := insert a W.book.rounded } b = if b = a then none else pending π W.book b := by
    by_cases z : b = a <;> simp [pending, z]
  have φ' : pending π W.book a = some (J, υ, v) := by rw [pending, if_neg o, e]
  have gr : grid (J, υ, v) = J := if_pos g
  simp only [fwd, roundAt, ahead, up, fore, φ]
  congr 2
  · congr 1
    exact Set.ext fun b => ⟨fun h => h.elim (·.elim (fun z => .inr (by simp [z, e])) .inl) .inr, fun h => h.imp_left .inr⟩
  · funext b
    by_cases z : b = a
    · subst z; simp only [if_pos, φ', gr, update_self, Option.elim]
    · simp only [if_neg z, update_of_ne z]
  · congr 1; funext b
    by_cases z : b = a
    · subst z; simp only [if_pos, φ', gr, grow, update_self, Option.elim]; rfl
    · simp only [if_neg z, update_of_ne z, rounded, grow]
theorem lag_pledge {t} (b) : lag (update π a (some t)) V b = if b = a then (V.tries a).plan.honest \ (V.tries a).entered else lag π V b := by
  by_cases z : b = a <;> simp [lag, z]
theorem fwd_pledge {t τ off x} (e : π a = none) (o : a ∉ W.book.rounded) (z : off a = 0) :
    fwd (update π a (some t)) ⟨lag (update π a (some t)) V, update τ a x, off⟩ (W, V, y) =
      roundAt a (grid t) t.2.1 t.2.2 (fillAt a ((V.tries a).plan.honest \ (V.tries a).entered) x (fwd π ⟨lag π V, τ, off⟩ (W, V, y))) := by
  have φ (b) : pending (update π a (some t)) W.book b = if b = a then some t else pending π W.book b := by
    by_cases z : b = a <;> simp [pending, z, o]
  have φ' : pending π W.book a = none := pending_none (.inl e)
  have l : lag π V a = ∅ := if_pos e
  simp only [fwd, roundAt, fillAt, ahead, up, fore, φ, lag_pledge, update_idem]
  congr 2
  · congr 1
    · ext b
      by_cases z : b = a <;> simp [z]
    · funext b
      by_cases z : b = a <;> simp [z, l]
  · funext b
    by_cases z : b = a
    · subst z; simp only [if_pos, update_self, Option.elim]
    · simp only [if_neg z, update_of_ne z]
  · congr 1; funext b
    by_cases c : b = a
    · subst c; simp only [if_pos, φ', update_self, Option.elim, rounded, grow, grown, lag_pledge, l, z, sum_empty, union_empty, add_zero, sub_zero]
    · simp only [if_neg c, update_of_ne c, rounded, grow, grown, lag_pledge]
  · funext b j
    by_cases c : b = a
    · subst c; simp [noisy, lag_pledge, l]
    · simp [noisy, lag_pledge, c]
theorem lag_enter {j z d} (m : j ∈ lag π V a) : lag π (enterAt a j z d (W, V, y)).2.1 = update (lag π V) a ((lag π V a).erase j) := funext fun b => by
  have : π a ≠ none := fun e => by simp [lag, e] at m
  by_cases c : b = a
  · subst c; simp only [lag, enterAt, update_self, if_neg this, sdiff_insert]
  · simp only [lag, enterAt, update_of_ne c]
theorem fwd_enter {j z d E τ x} {off off' : Name → Vec 6 Fq} (m : j ∈ lag π V a) (e : ∀ b, b ≠ a → off' b = off b) (e' : off' a = off a + E) :
    fwd π ⟨lag π (enterAt a j z (d + E) (W, V, y)).2.1, update τ a x, off'⟩ (enterAt a j z (d + E) (W, V, y)) =
      fwd π ⟨lag π V, update τ a (update x j (z, d)), off⟩ (W, V, y) := by
  have u (E : Finset p.Party) : insert j E ∪ (lag π V a).erase j = E ∪ lag π V a := by rw [insert_union, ← union_insert, insert_erase m]
  have σ {M : Type} [AddCommMonoid M] (f : Pair × Vec 6 Fq → M) : ∑ l ∈ lag π V a, f (update x j (z, d) l) = f (z, d) + ∑ l ∈ (lag π V a).erase j, f (x l) := by
    rw [← add_sum_erase _ _ m, update_self]
    exact congrArg _ (sum_congr rfl fun l m => by rw [update_of_ne (ne_of_mem_erase m)])
  rw [lag_enter m]
  have g : grow ⟨update (lag π V) a ((lag π V a).erase j), update τ a x, off'⟩ (enterAt a j z (d + E) (W, V, y)).2.1 =
      grow ⟨lag π V, update τ a (update x j (z, d)), off⟩ V := by
    simp only [grow, enterAt]; congr 1; funext b
    by_cases c : b = a
    · subst c; simp only [grown, update_self, u, σ Prod.fst, σ Prod.snd, e', add_assoc]; congr 1; abel
    · simp only [grown, update_of_ne c, e b c]
  simp only [fwd, g]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [ahead, up, enterAt]; congr 2; funext b
    by_cases c : b = a
    · subst c; simp only [update_self, u]
    · simp only [update_of_ne c]
  · funext b l
    by_cases c : b = a
    · subst c
      by_cases c' : l = j
      · subst c'; simp [noisy, enterAt, m]
      · simp [noisy, enterAt, c']
    · simp [noisy, enterAt, c]

variable (ν C C' N key) in
abbrev real (c) (w : Ahead p × State (R := R)) := (fun r => (r.1.1, r.1.2, r.2)) <$> (redeem c w.1).serve (hostOf (moveWith ν C C' N key)) w.2
variable (ν C C' N key) in
abbrev virt (c) (u : Ghost R) := (fun r => (r.1, r.2, ghost c u)) <$> pledged ν C C' N key c u.1
variable (ν C C' N key) in
def Step (c : (Bytes ⊕ Move R) ⊕ Name × Pledge p) (u : Ghost R) : Prop := (sample (fill key ν u) >>= real C C' N key ν c).Same (virt C C' N key ν c u >>= fun r => (r.1, ·) <$> sample (fill key ν r.2)) ∧
  Ends (fun r => Good C r.2) (virt C C' N key ν c u)
/-- A step that reads no entry ahead. -/
theorem step_of {c} {u : Ghost R} (g : ghost c u = u.2) (a : ∀ τ, ((fun r => (r.1, both (r.2, u.2) τ)) <$> pledged ν C C' N key c u.1).Same (real C C' N key ν c (both u τ)))
    (b : Ends (fun r => Good C (r.2, u.2) ∧ ∀ a ∈ u.2.1, coming key ν r.2.1.2.1 a = coming key ν u.1.1.2.1 a) (pledged ν C C' N key c u.1)) : Step C C' N key ν c u := by
  refine ⟨?_, (Ends.map_iff _ _).2 (b.mono fun r h => g ▸ h.1)⟩
  rw [virt, g, bind_map_left, fill]
  refine (Prog.Same.sample_map _ _ _).trans ((Prog.Same.right _ fun τ => (a τ).symm).trans ((Prog.Same.sample_comm _ _ _).trans (b.same fun r h => ?_)))
  rw [fill, draws_congr h.2]
  exact (Prog.Same.sample_map _ (both (r.2, u.2)) fun x => pure (r.1, x)).symm
theorem Calm.good {L off} {r : State (R := R)} (h : Good C (((W, V, y), π), L, off)) (k : Calm C π W.book V r) :
    Good C ((r, π), L, off) ∧ ∀ a ∈ L, coming key ν r.2.1 a = coming key ν V a :=
  ⟨⟨k.1, h.2.1, by simp only [k.2.2.lag]; exact h.2.2⟩, fun a m => k.2.2.coming ((h.2.1 a).1 m)⟩

theorem step_plain {L off} (h : Good C (((W, V, y), π), L, off)) {x : Call p} (u : Usual π (lag π V) W.book x) (named marks)
    (g : ghost (.inl (.inr (.call x named marks))) (((W, V, y), π), L, off) = (L, off))
    (e : pledged ν C C' N key (.inl (.inr (.call x named marks))) ((W, V, y), π) = (fun r => (r.1, r.2, π)) <$> moveWith ν C C' N key (.call x named marks) (W, V, y))
    (e' : ∀ τ, redeem (.inl (.inr (.call x named marks))) (both (((W, V, y), π), L, off) τ).1 =
      (·, (both (((W, V, y), π), L, off) τ).1) <$> call (R := Two (fun _ => Out) (Move.Reply (R := R))) (.inr (.call x named marks))) :
    Step C C' N key ν (.inl (.inr (.call x named marks))) (((W, V, y), π), L, off) := by
  have k (τ) := usual (C' := C') (N := N) (key := key) (ν := ν) (y := y) (K := ⟨lag π V, τ, off⟩) h.1 ⟨rfl, fun a m => h.2.2 a (.inl m)⟩ u named marks
  refine step_of g (fun τ => ?_) (by rw [e]; exact (Ends.map_iff _ _).2 ((k 0).2.mono fun r z => z.good h))
  simp only [real, e, e', serve_map, serve_call, Functor.map_map, hostOf]
  refine Prog.Same.trans ?_ ((k τ).1.map _)
  rw [Functor.map_map]
  refine (k τ).2.same (f := fun r => pure _) (f' := fun r => pure _) fun r z => .of_eq ?_
  simp only [both, z.2.2.lag]
  congr 4
  exact Set.ext fun a => and_congr_right (z.2.1 a)
theorem step_hash {L off} (h : Good C (((W, V, y), π), L, off)) (z : Hash R) : Step C C' N key ν (.inl (.inr (.hash z))) (((W, V, y), π), L, off) := by
  have plain (e : ∀ a v, z = .weights a v → π a = none)
      (e' : pledged ν C C' N key (.inl (.inr (.hash z))) ((W, V, y), π) = (fun r => (r.1, r.2, π)) <$> moveWith ν C C' N key (.hash z) (W, V, y)) :
      Step C C' N key ν (.inl (.inr (.hash z))) (((W, V, y), π), L, off) := by
    have e (τ) : (both (((W, V, y), π), L, off) τ).2.1.Answers z ↔ W.Answers z := by
      cases z
      exacts [⟨fun k => k.elim id (· (e _ _ rfl) |>.elim), .inl⟩, .rfl, .rfl]
    refine step_of rfl (fun τ => ?_) ?_
    all_goals simp only [real, redeem, e', serve_map, serve_call, Functor.map_map, hostOf, moveWith, Wire.move, e]; split_ifs
    exacts [.of_eq (by simp only [Functor.map_map]), .refl _, fun _ => ⟨h, fun _ _ => rfl⟩, ⟨h, fun _ _ => rfl⟩]
  cases z with
  | weights a v =>
    by_cases e : π a = none
    · exact plain (by rintro _ _ ⟨⟩; exact e) (if_pos e)
    · refine step_of rfl (fun τ => ?_) ?_
      · have : (both (((W, V, y), π), L, off) τ).2.1.Answers (.weights a v) := .inr e
        simp only [real, pledged, redeem, if_neg e, serve_map, serve_call, Functor.map_map, hostOf, moveWith, Wire.move, if_pos this]
        exact .refl _
      · simp only [pledged, if_neg e]; exact fun _ => ⟨h, fun _ _ => rfl⟩
  | wrap | lock => exact plain nofun rfl
theorem step_pass {L off} (h : Good C (((W, V, y), π), L, off)) (n j points named marks) :
    Step C C' N key ν (.inl (.inr (.call (.act n (.pass j points)) named marks))) (((W, V, y), π), L, off) := by
  by_cases e : ∃ i, π (n, i) ≠ none ∧ (n, i) ∉ {a | π a ≠ none ∧ a ∈ W.book.rounded}
  · have : moveWith ν C C' N key (.call (.act n (.pass j points)) named marks) (W, V, y) = pure ((none, none), W, V, y) := by
      obtain ⟨i, e₁, e₂⟩ := e
      obtain ⟨r, hr, pr, sz, -⟩ := h.1.tidy.started _ (h.1.pledged _ e₁).2
      rw [move_call (by intro _ _ _ _ _ z; cases z), if_pos (by trivial)]
      simp only [Book.step, show W.book.requests[n]? = _ from hr]
      rcases W.book.key with _ | k
      · rfl
      · simp only [Book.act]
        rw [if_neg fun c => e₂ ⟨e₁, c.2.2.2.2.1 pr i sz⟩]; rfl
    refine step_of rfl (fun τ => ?_) ?_ <;> simp only [pledged, this]
    · simp only [real, redeem]; rw [if_pos (by exact e)]; exact .refl _
    · exact ⟨h, fun _ _ => rfl⟩
  · exact step_plain h (x := .act n (.pass j points)) (fun i m => by_contra fun k => e ⟨i, m, fun z => k z.2⟩) _ _ rfl rfl fun τ => if_neg e
theorem step_round {L off} (h : Good C (((W, V, y), π), L, off)) (n i J υ v named marks) :
    Step C C' N key ν (.inl (.inr (.call (.act n (.round i J υ v)) named marks))) (((W, V, y), π), L, off) := by
  rcases e : π (n, i) with _ | t
  · exact step_plain h (x := .act n (.round i J υ v)) e _ _ rfl (if_pos (by simp [e])) fun τ => if_pos e
  have ne : π (n, i) ≠ none := by simp [e]
  have shut (τ) (c : ¬ (t = (J, υ, v) ∧ p.OnGrid J ∧ (n, i) ∉ W.book.rounded ∧ lag π V (n, i) = ∅)) : real C C' N key ν (.inl (.inr (.call (.act n (.round i J υ v)) named marks)))
      (both (((W, V, y), π), L, off) τ) = pure ((none, none), both (((W, V, y), π), L, off) τ) := by
    simp only [real, redeem]
    rw [if_neg (by exact ne), if_neg fun z => c ⟨Option.some.inj (e.symm.trans z.1), z.2.1, fun m => z.2.2.1 ⟨ne, m⟩,
      eq_empty_of_forall_notMem fun l m => by simpa [both, m] using z.2.2.2 l⟩]; rfl
  by_cases k : t = (J, υ, v)
  swap
  · refine step_of rfl (fun τ => ?_) ?_ <;> simp only [pledged, if_neg fun z : ∀ y, π (n, i) = some y → y = (J, υ, v) => k (z t e)]
    exacts [by rw [shut τ fun z => k z.1]; exact .refl _, ⟨h, fun _ _ => rfl⟩]
  subst k
  obtain ⟨hk, st⟩ := h.1.pledged _ ne
  obtain ⟨r, hr, -, -, -, b₁, -, b₃, -⟩ := h.1.facts st
  have sub : W.book.entered (n, i) ⊆ p.signers r.crew \ C := fun l m => by
    obtain ⟨r', x, z, -⟩ := h.1.tidy.status l n (h.1.tidy.entered _ l m).2
    cases x.symm.trans hr; exact z
  have iff : Entered C W.book (n, i) ↔ (n, i) ∉ W.book.rounded ∧ lag π V (n, i) = ∅ := by
    rw [lag, if_neg ne, b₁, b₃, sdiff_eq_empty_iff_subset]
    exact ⟨fun ⟨_, r', x, _, z, d⟩ => by cases x.symm.trans hr; exact ⟨d, z.ge⟩, fun ⟨d, z⟩ => ⟨hk, r, hr, st, sub.antisymm z, d⟩⟩
  obtain ⟨a, b⟩ := move_round (ν := ν) (C := C) (C' := C') (N := N) (key := key) (W := W) (V := V) (y := y) n i J υ v named marks _ _ rfl rfl
  have pl : pledged ν C C' N key (.inl (.inr (.call (.act n (.round i J υ v)) named marks))) ((W, V, y), π) =
      (fun r => (r.1, r.2, π)) <$> moveWith ν C C' N key (.call (.act n (.round i J υ v)) named marks) (W, V, y) :=
    if_pos fun _ z => (Option.some.inj (e.symm.trans z)).symm
  by_cases c : Entered C W.book (n, i) ∧ p.OnGrid J
  · rw [if_pos c] at a b
    obtain ⟨o, l⟩ := iff.1 c.1
    have tr (b) : ∃ x w, (roundAt (n, i) J υ v (W, V, y)).2.1.tries b = { V.tries b with point := x, arc := w } := by
      by_cases z : b = (n, i)
      · subst z; exact ⟨_, _, by simp only [roundAt, update_self, rounded]; rfl⟩
      · exact ⟨_, _, by simp only [roundAt, update_of_ne z]; rfl⟩
    have lg : lag π (roundAt (n, i) J υ v (W, V, y)).2.1 = lag π V := funext fun b => by obtain ⟨_, _, z⟩ := tr b; simp only [lag, z]
    refine step_of rfl (fun τ => ?_) ?_ <;> rw [pl]
    · refine ((a.map _).map _).trans (.of_eq ?_)
      simp only [real, redeem]
      rw [if_neg (by exact ne), if_pos ⟨e, c.2, fun z => o z.2, fun _ => by simp [both, l]⟩]
      simp only [map_pure, serve_pure, both, lg, fwd_redeem e c.2 o]
      congr 4
      ext b
      by_cases z : b = (n, i) <;> simp [roundAt, z, e]
    · refine (Ends.map_iff _ _).2 (b.mono ?_)
      rintro _ rfl
      refine ⟨⟨⟨{ h.1.tidy with rounded := ?_, phase := fun l a m => .inr (h.1.tidy.phase l a m) }, fun b m r' x => ?_, h.1.pledged⟩, h.2.1, by
        simp only [lg]; exact h.2.2⟩, fun b _ => ?_⟩
      · rintro a (rfl | m)
        exacts [⟨st, let ⟨_, r, x, _, z, _⟩ := c.1; ⟨r, x, z⟩⟩, h.1.tidy.rounded a m]
      · obtain ⟨_, _, z⟩ := tr b; simp only [z]; exact h.1.tied b m r' x
      · obtain ⟨_, _, z⟩ := tr b; simp only [coming, base, z]; exact entries_congr (fun j _ => by simp only [noiseOf, z]; rfl) _
  · rw [if_neg c] at a b
    refine step_of rfl (fun τ => ?_) ?_ <;> rw [pl]
    · rw [shut τ fun z => c ⟨iff.2 z.2.2, z.2.1⟩]; exact (a.map _).map _
    · exact (Ends.map_iff _ _).2 (b.mono (by rintro _ rfl; exact ⟨h, fun _ _ => rfl⟩))

end MoulinCores.Wire.Pledges
