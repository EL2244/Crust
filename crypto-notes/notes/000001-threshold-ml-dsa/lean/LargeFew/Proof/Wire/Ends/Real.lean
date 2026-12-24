import LargeFew.Proof.Wire.Ends.Ghost
import MoulinCores.Proof.Cells

/-! # The game on messages is the caller beside the first boards -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
open MoulinCores (Blur)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key}

abbrev Hashed (R : Rings p) := With R Bytes fun _ => Out
variable (C C' Cs) in
abbrev reals (c : Caller R α) (w : Low R) : OnCells R (α × Low R) := c.serve (both (Toss.real C Cs) (Sum.real C C' Cs)) w
def Near (W : Desk R) (s : State R) : Prop := Ghost W.book s.book ∧ W.vault = s.vault ∧ W.named = s.named
variable (g C C' Cs) in
abbrev Match (c : Hashed R (α × Desk R)) (c' : Caller R (α × State R)) (w : Low R) : Prop :=
  Twin (fun r r' => r.1 = r'.1.1 ∧ Near r.2 r'.1.2) (hashed g c) (reals C C' Cs c' w)
variable {W : Desk R} {s : State R} {w : Low R}
theorem hashed_bind (c : Hashed R α) (f : α → Hashed R β) : hashed g (c >>= f) = hashed g c >>= fun a => hashed g (f a) := via_bind ..
theorem Match.stay (h : Near W s) (a : α) : Match g C C' Cs (pure (a, W)) (pure (a, s)) w := Twin.pure ⟨rfl, h⟩
theorem Match.bind {c : Hashed R (α × Desk R)} {c' : Caller R (α × State R)} {f : α × Desk R → Hashed R (β × Desk R)} {f' : α × State R → Caller R (β × State R)}
    (h : Match g C C' Cs c c' w) (k : ∀ a W s w, Near W s → Match g C C' Cs (f (a, W)) (f' (a, s)) w) : Match g C C' Cs (c >>= f) (c' >>= f') w := by
  unfold Match reals; rw [serve_seq, hashed_bind]
  refine Twin.bind h ?_
  rintro ⟨a, W⟩ ⟨⟨_, s⟩, w⟩ ⟨x, e⟩
  dsimp only at x e; subst x
  exact k a W s w e
/-- The vault of the game, with a seed from code. -/
def served (g : Bytes → Out) (key : Key) (seed : Hashed R Word) : (z : Bytes ⊕ Ask p) → Vault p → Hashed R (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr .seed, V | .inr (.complete ..), V => (·, V) <$> seed
  | .inr z, V => sample (Vault.answer key z V)
theorem booked_eq (gate x) (seed : Hashed R Word) : booked C Cs Q key gate x W seed =
    (fun r => (r.1.1, { W with book := r.1.2, vault := r.2 })) <$> (Book.step C Cs Q gate x W.book).serve (served g key seed) W.vault := by
  unfold booked; congr 3
theorem Unseeded.served {c : Code p α} (h : Unseeded c) (seed : Hashed R Word) (e : Word) (V : Vault p) :
    (hashed g (c.serve (served g key seed) V)).Same (sample (lawWith (whole g key e) c V)) := by
  induction c generalizing V with
  | ret a => exact (Prog.Same.sample_pure _ pure).symm
  | draw q k ih =>
    rw [Prog.draw_eq, serve_seq, serve_sample, bind_map_left, hashed_bind, lawWith_sample_seq, ← bind_pure (sample (q.bind _))]
    exact (Prog.Same.right _ fun b => (ih b (h b) V).trans (.of_eq (bind_pure _).symm)).trans (Prog.Same.sample_bind _ _ _).symm
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, hashed_bind, lawWith_call_seq, ← bind_pure (sample (PMF.bind _ _))]
    refine Prog.Same.trans (Prog.Same.bind (p' := sample (whole g key e x V)) ?_ fun r => (ih r.1 (h.2 _) r.2).trans (.of_eq (bind_pure _).symm))
      (Prog.Same.sample_bind _ _ _).symm
    rcases x with x | x
    · exact (Prog.Same.sample_pure _ pure).symm
    · cases x <;> first | exact (h.1 trivial).elim | rfl
theorem Match.step (h : Near W s) (gate) {x : Call p} (hx : Blind x) : Match g C C' Cs (booked C Cs Q key gate x W) (s.step g C Cs Q key gate x) w := by
  obtain ⟨⟨b, r, e⟩, hV, hN⟩ := h
  have no : ¬ IsList x := by cases x <;> first | exact id | exact hx.elim
  unfold Match reals
  rw [booked_eq (g := g), State.step, serve_sample, e, step_ghost gate hx, lawWith_map, ← hV, hashed, via_map]
  refine Twin.of_same (((unseeded_step gate no).served _ 0 _).map _) (.refl _) (Twin.map (Twin.draws ?_))
  rw [PMF.map_comp, ← PMF.map_id (lawWith _ _ _), PMF.map_comp]
  exact coupled_self _ fun a _ => ⟨rfl, ⟨b, r, rfl⟩, rfl, hN⟩
/-- A call of the functionality on the right side alone. -/
theorem Match.aside {c : Hashed R (α × Desk R)} (h : Near W s) {x : Call p} (hx : ¬ Blind x) (hx' : ¬ IsList x) {f : x.Reply × State R → Caller R (α × State R)}
    (k : ∀ a s, Near W s → Match g C C' Cs c (f (a, s)) w) : Match g C C' Cs c (s.step g C Cs Q key True x >>= f) w := by
  unfold Match reals
  rw [serve_seq, State.step, serve_sample, bind_map_left]
  refine Twin.right fun o ho => ?_
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  have := h.1.step True 0 s.vault hx hx' a ha
  exact k _ _ ⟨this.1, h.2.1.trans this.2.symm, h.2.2⟩
theorem Match.void {c : Hashed R (α × Desk R)} (h : Near W s) (l b) {f : State R → Caller R (α × State R)}
    (k : ∀ s, Near W s → Match g C C' Cs c (f s) w) : Match g C C' Cs c (s.void g C Cs Q key l b >>= f) w := by
  rcases b with _ | b
  · exact k s h
  · simp only [State.void, Option.elim, bind_map_left]; exact Match.aside h (x := .void l b) id id fun _ => k
theorem Match.asides {γ δ : Type} {c : Hashed R (α × Desk R)} {f : γ × State R → δ → Caller R (γ × State R)}
    (step : ∀ u i (f' : γ × State R → Caller R (α × State R)), Near W u.2 → (∀ u, Near W u.2 → Match g C C' Cs c (f' u) w) → Match g C C' Cs c (f u i >>= f') w)
    (l : List δ) {u} (h : Near W u.2) {f' : γ × State R → Caller R (α × State R)} (k : ∀ u, Near W u.2 → Match g C C' Cs c (f' u) w) :
    Match g C C' Cs c (l.foldlM f u >>= f') w := by
  induction l generalizing u with
  | nil => exact k u h
  | cons i l ih => rw [List.foldlM_cons, LawfulMonad.bind_assoc]; exact step u i _ h fun u e => ih e
theorem Match.asking {c : Hashed R (α × Desk R)} (h : Near W s) (v) {f : Shown × State R → Caller R (α × State R)}
    (k : ∀ u, Near W u.2 → Match g C C' Cs c (f u) w) : Match g C C' Cs c (s.asking g C Cs Q key v >>= f) w := by
  rw [State.asking, LawfulMonad.bind_assoc]
  refine Match.asides (fun u i f' e k => ?_) _ h fun u e => Match.asides (fun u i f' e k => ?_) _ e k
  · rcases v.picks[i.val]?.filter fun _ => decide (Masks v i) with _ | π
    · exact k u e
    · simp only [Option.elim, bind_map_left]; exact Match.aside e (x := .number _ _ _) id id fun _ s e => k (_, s) e
  · split_ifs
    · simp only [bind_map_left]; exact Match.aside e (x := .ask v) id id fun _ s e => k (_, s) e
    · exact k u e
theorem Match.toss {x : Toss.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Coins p} (e : Toss.real C Cs x w.1 = u <$> onCells q)
    {f : γ → Hashed R (α × Desk R)} {f' : x.Reply → Caller R (α × State R)} (k : ∀ a, Match g C C' Cs (f a) (f' (u a).1) ((u a).2, w.2)) :
    Match g C C' Cs (lift q >>= f) (toss x >>= f') w := by
  unfold Match reals
  rw [serve_seq, hashed_bind, hashed_lift, Wire.toss, serve_call, both, e]
  simp only [bind_map_left]
  exact Twin.same _ k
theorem Match.sum {x : Sum.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Sums R} (e : Sum.real C C' Cs x w.2 = u <$> onCells q)
    {f : γ → Hashed R (α × Desk R)} {f' : x.Reply → Caller R (α × State R)} (k : ∀ a, Match g C C' Cs (f a) (f' (u a).1) (w.1, (u a).2)) :
    Match g C C' Cs (lift q >>= f) (sum x >>= f') w := by
  unfold Match reals
  rw [serve_seq, hashed_bind, hashed_lift, Wire.sum, serve_call, both, e]
  simp only [bind_map_left]
  exact Twin.same _ k
theorem Match.last {x : Toss.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Coins p} (e : Toss.real C Cs x w.1 = u <$> onCells q) (h : Near W s)
    {f : γ → α} {f' : x.Reply → α} (k : ∀ a, f a = f' (u a).1) : Match g C C' Cs ((fun a => (f a, W)) <$> lift q) ((fun r => (f' r, s)) <$> Wire.toss x) w := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact Match.toss q e fun a => k a ▸ .stay h _
theorem Match.last' {x : Sum.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Sums R} (e : Sum.real C C' Cs x w.2 = u <$> onCells q) (h : Near W s)
    {f : γ → α} {f' : x.Reply → α} (k : ∀ a, f a = f' (u a).1) : Match g C C' Cs ((fun a => (f a, W)) <$> lift q) ((fun r => (f' r, s)) <$> Wire.sum x) w := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact Match.sum q e fun a => k a ▸ .stay h _
theorem Near.lists (h : Near W s) : s.book.lists = W.book.lists := by obtain ⟨⟨_, _, e⟩, -⟩ := h; rw [e]; rfl
theorem Match.filter {j n} {r : Prop} {f : View p → Hashed R (Option α × Desk R)} {f' : View p → Caller R (Option α × State R)} (h : Near W s)
    (k : ∀ v, Match g C C' Cs (f v) (f' v) w) : Match g C C' Cs (((W.book.lists j n).filter fun _ => decide r).elim (pure (none, W)) f)
      (((s.book.lists j n).filter fun _ => decide r).elim (pure (none, s)) f') w := by
  rw [h.lists]
  rcases (W.book.lists j n).filter fun _ => decide r with _ | v
  exacts [.stay h none, k v]

section Moves
variable (h : Near W s)
variable (g C C' Cs Q key W s w) in
abbrev Meets (x : Move R) : Prop := Match g C C' Cs (move C C' Cs Q key x W) (s.move g C Cs Q key x) w
include h
theorem meets_hash (z) : Meets g C C' Cs Q key W s w (.hash z) := by
  cases z with
  | commit j n i e =>
    simp only [Meets, State.move, move]; rw [← lift_look]; exact Match.last (x := .hash j n i e) (f := id) (f' := id) _ (onCells_map ..) h fun _ => rfl
  | lock v i j k =>
    simp only [Meets, State.move, move]; rw [← lift_look]; exact Match.last' (x := .hash (.lock v i j k)) (f := id) (f' := id) _ (onCells_map ..) h fun _ => rfl
  | body v i j k =>
    simp only [Meets, State.move, move]; rw [← lift_look]; exact Match.last' (x := .hash (.body v i j k)) (f := id) (f' := id) _ (onCells_map ..) h fun _ => rfl
  | tell v i j k =>
    simp only [Meets, State.move, move]; rw [← lift_look]; exact Match.last' (x := .hash (.tell v i j k)) (f := id) (f' := id) _ (onCells_map ..) h fun _ => rfl
theorem meets_hand (a x ν) : Meets g C C' Cs Q key W s w (.hand a x ν) := by
  simp only [Meets, State.move, move]
  refine (Match.step h True (x := .hand a x) trivial).bind fun r W s w h => ?_
  dsimp only
  split_ifs
  swap; · exact .stay h none
  rw [← h.2.2]
  generalize (W.named x).getD ν = ν
  have first : Near { W with named := update W.named x (some ν) } { s with named := update W.named x (some ν) } := ⟨h.1, h.2.1, rfl⟩
  generalize ({ W with named := update W.named x (some ν) } : Desk R) = W, ({ s with named := update W.named x (some ν) } : State R) = s at first
  generalize (univ : Finset (Fin p.most × Slot R)).toList = l
  induction l generalizing W s w with
  | cons z l ih =>
    simp only [List.foldlM_cons, LawfulMonad.bind_assoc, bind_map_left]
    exact (Match.step first True (x := .commit x _ _) trivial).bind fun _ _ _ _ e => ih _ _ _ e
  | nil =>
    simp only [List.foldlM_nil, pure_bind]
    rw [← lift_hand, first.2.1]
    refine Match.sum (x := .hand a x ⟨key, s.vault, ν⟩ _ _) (hand C C' Cs key s.vault ν x a) (u := (·, w.2)) (onCells_map ..) fun u => ?_
    rw [← lift_macs]
    exact Match.last (x := .macs a x) (f := fun c => some (Handed.mk u.1 u.2 c)) (f' := fun c => some (Handed.mk u.1 u.2 c)) _ (onCells_map ..) first fun _ => rfl
theorem meets_draw (j coins) : Meets g C C' Cs Q key W s w (.draw j coins) := by
  simp only [Meets, State.move, move]
  refine (Match.step h True (x := .draw j coins) trivial).bind fun r W s w h => ?_
  rcases r with _ | n
  · exact .stay h none
  · have e : (each p.most fun i => if i.val < coins then do look (.hash (.commit j n i (← look (.seed j n i)))) else pure 0 : Hashed R (Fin p.most → Digest)) =
        lift (each p.most fun i => if i.val < coins then Toss.sealed j n i else pure 0) := by simp only [lift_each, lift_ite, lift_pure, Toss.sealed, lift_bind]; rfl
    simp only [Option.elim]; rw [e]
    exact Match.last (x := .draw j n coins) (f := fun c => some (n, c)) (f' := fun c => some (n, c)) _ (onCells_map ..) h fun _ => rfl
theorem meets_take (j x w' mac) : Meets g C C' Cs Q key W s w (.take j x w' mac) := by
  have same : s.book.Takes j x ↔ W.book.Takes j x := by obtain ⟨⟨_, _, e⟩, -⟩ := h; rw [e]; rfl
  simp only [Meets, State.move, move, same]
  split_ifs with t
  · rw [← lift_macsHold]
    exact Match.toss (x := .take j x mac _) _ (onCells_map ..) fun ok => Match.step h ok (x := .take j x w') trivial
  · have e : W.book.step C Cs Q False (.take j x w') = pure (False, W.book) := by
      rcases hk : W.book.key with _ | k
      · simp only [Book.step, hk]; rfl
      · rw [step_some hk]; simp only [Book.act, if_neg t]
    rw [pure_bind, booked_eq (g := g), e]
    exact .stay h False
theorem meets_seeds (j n e) : Meets g C C' Cs Q key W s w (.seeds j n e) := by
  have same : s.book.shown = W.book.shown := by obtain ⟨⟨_, _, e⟩, -⟩ := h; rw [e]; rfl
  simp only [Meets, State.move, move]
  rw [h.lists, same]
  rcases W.book.lists j n with _ | v
  · exact .stay h False
  simp only [Option.elim]
  split_ifs with c
  · have e₁ : (opening (look <| .hash <| .commit · · · ·) v.list e : Hashed R _) = lift (opening (look <| .hash <| .commit · · · ·) v.list e) := by
      rw [lift_opening]; rfl
    rw [e₁, bind_map_left]
    refine Match.toss (x := .test j v.list _ e _) _ (onCells_map ..) fun a => ?_
    dsimp only
    generalize Gives j v.list (W.book.shown v.list j) e a = t, List.foldl _ _ _ = M
    split_ifs
    · exact Match.void h _ _ fun s h => Match.step h t (x := .seeds j n e) trivial
    · rw [pure_bind]; exact Match.step h t (x := .seeds j n e) trivial
  · simpa only [pure_bind, if_false] using Match.step h False (x := .seeds j n e) trivial
theorem meets_step (j n y count) : Meets g C C' Cs Q key W s w (.step j n y count) := by
  simp only [Meets, State.move, move]
  rw [h.lists]
  rcases W.book.lists j n with _ | v
  · exact .stay h none
  simp only [Option.elim]
  refine (Match.step h _ (x := .step j n _ count y) trivial).bind fun r W s w h => Match.filter h fun v => ?_
  dsimp only
  rw [← lift_send]
  split_ifs
  · simp only [bind_map_left]
    exact Match.asking h v fun u h => Match.last' (x := .step j v _ _) (f := some) (f' := some) _ (onCells_map ..) h fun _ => rfl
  · simp only [pure_bind]; exact Match.last' (x := .step j v _ none) (f := some) (f' := some) _ (onCells_map ..) h fun _ => rfl
theorem meets_respond (j n i) : Meets g C C' Cs Q key W s w (.respond j n i) := by
  simp only [Meets, State.move, move]
  refine (Match.step h True (x := .respond j n i) trivial).bind fun r W s w h => Match.filter h fun v => ?_
  rw [← lift_respond]; exact Match.last' (x := .respond j (home v i) i) (f := some) (f' := some) _ (onCells_map ..) h fun _ => rfl
theorem meets_show (j n i k) : Meets g C C' Cs Q key W s w (.show j n i k) := by
  simp only [Meets, State.move, move, h.lists]
  rcases W.book.lists j n with _ | v
  · exact .stay h False
  simp only [Option.elim]
  split_ifs with c
  · rw [← lift_look, bind_map_left]
    exact Match.sum (x := .show j (home v i) i k _) _ (onCells_map ..) fun a => Match.step h _ (x := .show j n i) trivial
  · simpa only [pure_bind] using Match.step h False (x := .show j n i) trivial
theorem meets_call (x) : Meets g C C' Cs Q key W s w (.call x) := by
  simp only [Meets, State.move, move]
  split_ifs with c
  · exact Match.step h True (by cases x <;> first | trivial | exact c.elim)
  · exact .stay h _
end Moves

variable (Cs) in
/-- The true commitments of the honest signers of a list. -/
def allSealed (l : Listing p) : Bare R (p.Signer → Digest) := each p.N' fun i => if i ∈ l.signers \ Cs then Toss.sealed i (l.coin.1.salt i) l.coin.2 else pure 0
variable (g C C' Cs Q key) in
/-- The game, where the last call of List first reads these commitments. -/
def padded : (x : Bytes ⊕ Move R) → Desk R → OnCells R (Two (fun _ => Out) Move.Reply x × Desk R)
  | .inr (.list j n msg root pairs), W => let l := W.book.listing j n msg root pairs
    (if (W.book.key ≠ none ∧ W.book.Lists j l) ∧ ∀ i ∈ (l.signers \ Cs).erase j, { list := l } ∈ W.book.called i then onCells (allSealed Cs l) else pure 0) >>=
      fun _ => wired g C C' Cs Q key (.inr (.list j n msg root pairs)) W
  | x, W => wired g C C' Cs Q key x W
theorem score_padded (A : Player R α) (φ : α → Desk R → ℝ≥0∞) : score (wired g C C' Cs Q key) {} A φ = score (padded g C C' Cs Q key) {} A φ := by
  have e (x W) : Blur Table.law (wired g C C' Cs Q key x W) (padded (R := R) g C C' Cs Q key x W) := by
    rcases x with z | x
    · exact .refl _
    cases x <;> first | exact .refl _ | exact (Blur.drop _ _).symm
  have := congrArg (fun l => mean l fun r => φ r.1 r.2) (Blur.serve e A {} _ pure fun _ => none)
  simpa only [score, bind_pure, Blur.lazy_ro, mean_map, mean_lawWith_serve] using this
theorem afterList' (B : Book p) (j l named) : (fun e : Word => (some e, { W with book := afterList Cs B j l named e })) = fun e : Word =>
    (some e, { W with book := if (B.marked j l).Agreed Cs (base l) then (if B.barred l = none then B.completed Cs j l e named else B.voided j l e) else B.listed j l e }) := rfl
theorem meets_list (h : Near W s) (j n msg root pairs) : Twin (fun r r' => r.1 = r'.1.1 ∧ Near r.2 r'.1.2)
    (padded g C C' Cs Q key (.inr (.list j n msg root pairs)) W) (reals C C' Cs (s.move g C Cs Q key (.list j n msg root pairs)) w) := by
  obtain ⟨B, V, N, I⟩ := s
  obtain ⟨⟨b, r, rfl⟩, rfl, rfl⟩ : Ghost W.book B ∧ W.vault = V ∧ W.named = N := h
  simp only [padded, wired, move, State.move]
  change Twin _ _ (reals C C' Cs (if W.book.key ≠ none ∧ W.book.Lists j (W.book.listing j n msg root pairs) then
    toss (.list j (W.book.listing j n msg root pairs) (∀ i ∈ ((W.book.listing j n msg root pairs).signers \ Cs).erase j,
      { list := W.book.listing j n msg root pairs } ∈ W.book.called i)) >>= _ else _) w)
  by_cases t : W.book.key ≠ none ∧ W.book.Lists j (W.book.listing j n msg root pairs)
  swap
  · rw [if_neg t, if_neg fun z => t z.1, pure_bind, booked_eq (g := g), list_refused t]
    exact Twin.pure ⟨rfl, ⟨b, r, rfl⟩, rfl, rfl⟩
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 t.1
  set l := W.book.listing j n msg root pairs with hl
  have left : hashed g (booked C Cs Q key True (.list j n msg root pairs 0) W (look (.seed j (n.1.salt j) n.2))) =
      (fun e : Word => (some e, { W with book := afterList Cs W.book j l 0 e })) <$> call (R := Table.Val) (.seed j (n.1.salt j) n.2) := by
    rw [booked_eq (g := g), step_some hk, Book.act_list]
    dsimp only
    rw [← hl, if_pos t.2, afterList']
    split_ifs <;> rfl
  have tail (b' : Option p.Signer) (named : Seeds p) (e : Word) (w : Low R) : Twin (fun r r' => r.1 = r'.1.1 ∧ Near r.2 r'.1.2)
      (pure (some e, { W with book := afterList Cs W.book j l 0 e }))
      (reals C C' Cs ((State.mk (ghost b r W.book) W.vault W.named I).void g C Cs Q key l b' >>= fun s =>
        s.step g C Cs Q key True (.list j n msg root pairs named) e) w) := by
    refine Match.void (g := g) (W := W) (c := pure (some e, { W with book := afterList Cs W.book j l 0 e })) ⟨⟨b, r, rfl⟩, rfl, rfl⟩ l b' ?_
    rintro ⟨B, V, N, I⟩ z
    obtain ⟨⟨b, r, rfl⟩, rfl, rfl⟩ : Ghost W.book B ∧ W.vault = V ∧ W.named = N := z
    unfold Match reals
    rw [State.step, serve_sample, list_whole (B := ghost b r W.book) hk t.2, PMF.pure_map, ← bind_pure_comp]
    exact Twin.of_same (.refl _) (Prog.Same.sample_pure _ _) (Twin.pure ⟨rfl, Ghost.afterList ⟨b, r, rfl⟩ j l 0 named e, rfl, rfl⟩)
  rw [if_pos t, left]
  unfold reals
  rw [serve_seq, Wire.toss, serve_call, both, Toss.real]
  simp only [eq_true t, true_and]
  split_ifs
  · simp only [Toss.barring, onCells, allSealed, via_bind, via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    refine Twin.same _ fun c => ?_
    rw [← bind_pure_comp]
    exact Twin.same (call (R := Table.Val) (.seed j (n.1.salt j) n.2)) fun e => tail _ _ e _
  · simp only [onCells, via_bind, via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    rw [← bind_pure_comp]
    exact Twin.same (call (R := Table.Val) (.seed j (n.1.salt j) n.2)) fun e => tail _ _ e _

theorem partReal : PartReal := fun p R C C' Cs Q A g _ => by
  rw [win_outer, fixed_game]
  refine mean_mono _ fun key _ => ?_
  rw [score_padded]
  refine score_twin (fun W u => Near W u.1) ?_ ⟨⟨_, _, rfl⟩, rfl, rfl⟩ A (fun _ _ => last_le ..) fun a W u z => by obtain ⟨⟨_, _, e⟩, -⟩ := z; rw [e]; rfl
  rintro x W ⟨s, w⟩ h
  rcases x with x | x
  · exact Twin.pure ⟨rfl, h⟩
  have last {c : OnCells R (x.Reply × Desk R)} (z : Twin (fun r r' => r.1 = r'.1.1 ∧ Near r.2 r'.1.2) c (reals C C' Cs (s.move g C Cs Q key x) w)) :
      Twin (fun r r' => r.1 = r'.1 ∧ Near r.2 r'.2.1) c (beside g C Cs Q key (Toss.real C Cs) (Sum.real C C' Cs) (.inr x) (s, w)) := by
    rw [← id_map c]; exact Twin.map z
  refine last ?_
  cases x with
  | hash => apply meets_hash h
  | hand => apply meets_hand h
  | draw => apply meets_draw h
  | take => apply meets_take h
  | list => apply meets_list h
  | seeds => apply meets_seeds h
  | step => apply meets_step h
  | respond => apply meets_respond h
  | «show» => apply meets_show h
  | call => apply meets_call h

end LargeFew.Wire.Ends
