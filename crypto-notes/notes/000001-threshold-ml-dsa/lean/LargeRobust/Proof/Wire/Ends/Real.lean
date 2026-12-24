import LargeRobust.Proof.Wire.Ends.Like
import LargeRobust.Proof.Wire.Ends.Lift
import LargeRobust.Proof.Wire.Ends.Rules
import LargeTables.Proof.Signer.Ruled.Top

/-! # The game on messages is at most the game of the caller beside the true messages -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial ENNReal
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
open LargeTables.Signer.Ruled (withHash)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State W} {D : Desk W} {j : p.Party}
  {v : View W} {α : Type}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt Vault.value pick

variable (g key C') in
def told (N : Names W) : Host W
  | .inl z, V => .pure (g z, V)
  | .inr (.onP i a κ c _ P), V => .pure (P.eval (W.pts.x i) = W.pts.fill W.slot C' (V.value key a κ c) ((N.later (a, κ, some c)).getD {}).number i, V)
  | .inr (.onB i _ κ d _ P), V => .pure (P.eval (W.ptsE.x i) = W.ptsE.fill W.slotE C' (if V.Bit κ d then 1 else 0) ((N.of (.kit κ)).bit · (cell d)) i, V)
  | .inr z, V => Vault.answer key z V
variable (key C') in
def onNames (N : Names W) (V : Vault W) : Tests W := ⟨fun i a κ c P => P.eval (W.pts.x i) = W.pts.fill W.slot C' (V.value key a κ c) ((N.later (a, κ, some c)).getD {}).number i,
  fun i κ d P => P.eval (W.ptsE.x i) = W.ptsE.fill W.slotE C' (if V.Bit κ d then 1 else 0) ((N.of (.kit κ)).bit · (cell d)) i⟩
omit [Fintype W.E] in
theorem tested_told (N : Names W) (V) : Tested C' key (told C' g key N) (onNames C' key N V) V :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => PMF.pure_map .., fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => PMF.pure_map .., fun _ _ => rfl⟩
omit [Fintype W.E] in
theorem told_only {N : Names W} {c : Code W α} (h : Only (fun | .inl _ | .inr (.plus ..) => True | _ => False) c) (V) :
    lawWith (told C' g key N) c V = lawWith (withHash g (Vault.answer key)) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ fun b e => ih b (h b e) V
  | ask x k ih =>
    have e : told C' g key N x V = withHash g (Vault.answer key) x V := by rcases x with x | x; exacts [rfl, by cases x <;> first | rfl | exact h.1.elim]
    simp only [lawWith, e, ih _ (h.2 _)]
omit [Fintype W.E] in
open LargeTables.Signer.Ruled in
theorem told_pick {N : Names W} (k l t V) : lawWith (told C' g key N) (pick k l t) V = lawWith (withHash g (Vault.answer key)) (pick k l t) V := by
  refine told_only ?_ V
  unfold pick
  exact only_bind (only_call trivial) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial) fun _ =>
    only_map _ (only_each fun _ => only_map _ (only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => trivial))
omit [Fintype W.E] in
theorem told_plain {N : Names W} {x : Call W} (hx : Plain x) (B : Book W) (V) :
    lawWith (told C' g key N) (B.step C C' Q x) V = lawWith (withHash g (Vault.answer key)) (B.step C C' Q x) V := by
  unfold Book.step; split
  swap
  · split
    · split_ifs; exacts [rfl, by simp only [lawWith_map, vault, lawWith_call]; rfl]
    · rfl
  cases x with
  | nonce | kit | coin | commit => simp only [act]; split_ifs <;> first | rfl | (simp only [lawWith_map, vault, lawWith_call]; rfl)
  | plus => simp only [act, lawWith_map, vault, lawWith_call]; rfl
  | key | take | close | spend | restart => rfl
  | _ => exact hx.elim
omit [Fintype W.E] in
theorem coupled_right {β γ : Type} {Rel : β → γ → Prop} {l : PMF β} {l' : PMF γ} (c : Coupled Rel 1 0 l l') : Coupled (fun a b => Rel a b ∧ b ∈ l'.support) 1 0 l l' :=
  fun F F' h1 hF => by
    rw [mean_congr l' (g' := fun b => if b ∈ l'.support then F' b else 1) fun b hb => (if_pos hb).symm]
    refine c F _ h1 fun a b r => ?_
    split_ifs with e; exacts [hF a b ⟨r, e⟩, h1 a]
def back (D : Desk W) (J : Finset p.Party) (B : Book W) (V : Vault W) : Desk W :=
  { D with book := { B with votes := fun i => if i ∈ J then B.votes i else D.book.votes i, opened := D.book.opened }, vault := V }
theorem booked_same (x : Call W) (J see) : (hashed g (D.booked (R := R) C C' Q key x J see)).Same
    (sample ((lawWith (told C' g key D.names) (Book.step C C' Q x (see D.book)) D.vault).map fun r => (r.1.1, back D J r.1.2 r.2))) := fun σ h T => by
  rw [Desk.booked, hashed_map, lawWith_map, lawWith_sample, PMF.map_comp]
  generalize Book.step C C' Q x (see D.book) = c
  suffices ∀ V, lawWith h (hashed g (c.serve _ V)) T = (lawWith (told C' g key D.names) c V).map (·, T) by rw [this, PMF.map_comp]; rfl
  induction c using Prog.induction_do with
  | hp a => intro V; simp only [serve_pure, hashed, via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => intro V; simp only [serve_seq, serve_sample, bind_map_left, hashed_bind, lawWith_sample_seq, PMF.map_bind, ← ih]; exact lawWith_sample_seq ..
  | hc z k ih =>
    intro V
    simp only [serve_seq, serve_call, hashed_bind, lawWith_call_seq, PMF.map_bind, ← ih]
    rcases z with z | z
    · simp only [hashed, via_map, via_call, map_pure, pure_bind, told, PMF.pure_bind]
    · cases z <;> first | exact lawWith_sample_seq .. | simp only [hashed, via_pure, pure_bind, told, PMF.pure_bind]
theorem booked_det {x : Call W} (hx : Det x) (J see) : (hashed g (D.booked (R := R) C C' Q key x J see)).Same (let r := keyed C key (onNames C' key D.names D.vault) D.vault (see D.book) x
    pure (hx.cast r.1, back D J r.2 D.vault)) :=
  Prog.Same.trans (booked_same x J see) (by rw [law_det (tested_told ..) hx, PMF.pure_map]; exact same_pure _)

variable (C C' g key) in
structure Near (D : Desk W) (s : State W) : Prop where
  (good : Good C C' g key s) (vault : D.vault = s.vault) (names : D.names = s.names) (alike : Alike C' s.names D.book s.book) (votes : ∀ j, Votes C' s.names D.book s.book j)
variable (C C' g key) in
abbrev Close (c : With R Bytes (fun _ => Out) (α × Desk W)) (c' : Out' W (α × State W)) : Prop :=
  Until (fun r => r.1.2.dead) (fun r r' => r.1 = r'.1.1 ∧ Near C C' g key r.2 r'.1.2) (hashed g c) (c'.serve (real R C C') ())
omit [Fintype W.E] in
theorem Near.after {J A₁ B₁ V} (a : Alike C' s.names A₁ B₁) (n : D.names = s.names) (gd : Good C C' g key { s with book := B₁, vault := V })
    (w : ∀ i, Votes C' s.names (back D J A₁ V).book B₁ i) : Near C C' g key (back D J A₁ V) { s with book := B₁, vault := V } := ⟨gd, rfl, n, { a with }, w⟩
omit [Fintype W.E] in
theorem Near.then (h : Near C C' g key D s) {J A₁ B₁} (a : Alike C' s.names A₁ B₁) (gd : Good C C' g key { s with book := B₁ })
    (w : ∀ i, Votes C' s.names (back D J A₁ D.vault).book B₁ i) : Near C C' g key (back D J A₁ D.vault) { s with book := B₁ } := ⟨gd, h.vault, h.names, { a with }, w⟩
theorem close_same {c₀ : With R Bytes (fun _ => Out) (Option (Shown W) × Desk W)} {r} {f : _ → With R Bytes (fun _ => Out) (α × Desk W)} {c'}
    (e : (hashed g c₀).Same (pure r)) (h : Close C C' g key (f r) c') : Close C C' g key (c₀ >>= f) c' := fun T => by
  rw [hashed_bind, (e.left _) _ _ T]; exact h T
theorem close_pure {a : α} (h : Near C C' g key D s) : Close (R := R) C C' g key (pure (a, D)) (pure (a, s)) := (Twin.pure ⟨rfl, h⟩).until
theorem close_bare (h : Near C C' g key D s) (q : Bare R (Sent W)) {u} (e : u D = lift q) {sh sh' : Shown W} {s₀} {u' : State W → Out' W (Sent W × State W)}
    (e' : (u' s₀).serve (real R C C') () = (fun a => ((a, s), ())) <$> onCells q) : Close (R := R) C C' g key (onward (some sh, D) u) (State.onward (some sh', s₀) u') := by
  unfold Close onward State.onward
  rw [if_pos (show (some sh).isSome = true from rfl), if_pos (show (some sh').isSome = true from rfl), e, hashed_map, hashed_lift, serve_map, e', Functor.map_map]
  exact (Twin.maps _ fun _ => ⟨rfl, h⟩).until
theorem mine_eq (h : Near C C' g key D s) {X Y} (v j) : (D.mine C' key v j : With R X Y _) = lift (mineOf C' s.names v (vals R key s.vault v) j) := by
  rw [mineOf, lift_map, lift_look, Desk.mine, h.names]; simp only [Desk.values, h.vault]; rfl
theorem close_send (h : Near C C' g key D s) {n} (ho : D.book.lists j n = some v) {sh sh' : Shown W} {last u' s₀} (e : u' s₀ = s.sends R key v j last) :
    Close (R := R) C C' g key (onward (some sh, D) (sending C C' key j n)) (State.onward (some sh', s₀) u') :=
  close_bare h (do send C v (← mineOf C' s.names v (vals R key s.vault v) j) j) (by rw [sending, ho, Option.elim_some, mine_eq h, lift_bind]; simp only [lift_send])
    (by simp only [e, State.sends, post, serve_map, serve_call, real, onCells_map, Functor.map_map])
theorem close_vote (h : Near C C' g key D s) {w} {sh sh' : Shown W} :
    Close (R := R) C C' g key (onward (some sh, D) fun _ => voting C w j) (State.onward (some sh', s) (·.votes w j)) :=
  close_bare h (voting C w j) (lift_voting ..).symm (by simp only [State.votes, post, serve_map, serve_call, real, onCells_map, Functor.map_map])
theorem close_show (h : Near C C' g key D s) {o} {sh sh' : Shown W} {u' s₀} (e : u' s₀ = s.bares R C' key o v j) :
    Close (R := R) C C' g key (onward (some sh, D) (baring C C' key o v j)) (State.onward (some sh', s₀) u') :=
  close_bare h (do bare C o v (← mineOf C' s.names v (vals R key s.vault v) j) j (s.book.lists j v.list.coin = some (s.names.down C' v)))
    (by rw [baring, mine_eq h, lift_bind, propext h.alike.held]; simp only [lift_bare])
    (by simp only [e, State.bares, post, serve_map, serve_call, real, onCells_map, Functor.map_map])
/-- A step that both books allow alike. -/
theorem close_det (h : Near C C' g key D s) {x x' : Call W} {J} {see : Book W → Book W}
    {c₀ : With R Bytes (fun _ => Out) (Option (Shown W) × Desk W)} (same : (hashed g c₀).Same (let r := keyed C key (onNames C' key D.names D.vault) D.vault (see D.book) x
      pure (r.1, back D J r.2 D.vault))) {A₀ : Book W} (e₀ : see D.book = A₀) (hk : A₀.key = s.book.key) {P P' : Prop} [Decidable P] {a a' A₁ B₁}
    (d : det C key (onNames C' key D.names D.vault) D.vault A₀ x = if P then (some a, A₁) else (none, A₀)) (E : Either (s.run C C' key x') s P' a' B₁)
    (iff : P ↔ P') (no : Near C C' g key (back D J A₀ D.vault) s) {u u'}
    (yes : s.book.key ≠ none → P' → s.run C C' key x' = (some a', { s with book := B₁ }) →
      Close (R := R) C C' g key (onward (some a, back D J A₁ D.vault) u) (State.onward (some a', { s with book := B₁ }) u')) : Close (R := R) C C' g key (c₀ >>= fun r => onward r u) (State.onward (s.run C C' key x') u') := by
  refine close_same same ?_
  rw [e₀, keyed, hk, d]
  rcases E with ⟨E, E'⟩ | ⟨k, z, E⟩
  · rw [E]; split_ifs with k z; exacts [close_pure no, (E' ⟨k, iff.1 z⟩).elim, close_pure no]
  · rw [E, if_neg k, if_pos (iff.2 z)]; exact yes k z E
theorem close_count (h : Near C C' g key D s) {w G t} {f : Finset p.Party → With R Bytes (fun _ => Out) (Option (Sent W) × Desk W)} {u}
    (k : ∀ G', (∀ i ∈ G', i ∈ C ∨ i = j ∨ s.names.downVote C' w ∈ s.book.votes i) → Close C C' g key (f G') (u G')) :
    Close C C' g key (counted C w j G t >>= f) (s.counting C C' w j G t u) := by
  simp only [Close, State.counting, hashed_bind, ← lift_counted (X := Bytes), hashed_lift, serve_seq, post, serve_call, real, onCells_map, bind_map_left]
  refine Until.same _ fun G' => ?_
  split_ifs with z
  · exact k G' fun i m => (z i m).imp_right (.imp_right fun y => by simpa [State.voted] using y)
  · exact Until.stop _ trivial
theorem close_key (h : Near C C' g key D s) {k P} {f : With R Bytes (fun _ => Out) (Option (Sent W) × Desk W)} {u} (y : P → Close C C' g key f u) :
    Close C C' g key (do if k = (← look (.key v j)) then f else pure (none, D)) (s.keying v j k P u) := by
  simp only [Close, State.keying, hashed_bind, ← lift_look (X := Bytes), hashed_lift, serve_seq, post, serve_call, real, onCells_map, bind_map_left]
  refine Until.same _ fun b => ?_
  split_ifs with _ z
  exacts [y z, Until.stop _ trivial, close_pure h]
omit [Fintype W.E] in
theorem Near.still (h : Near C C' g key D s) {J A₀} (a : Alike C' s.names A₀ s.book) (w : ∀ i ∈ J, A₀.votes i = D.book.votes i) : Near C C' g key (back D J A₀ D.vault) s :=
  ⟨h.good, h.vault, h.names, { a with }, fun i x => by
    show x ∈ (if i ∈ J then _ else _) ↔ _
    split_ifs with z; exacts [w i z ▸ h.votes i x, h.votes i x]⟩
omit [Fintype W.E] in
theorem Near.heard (h : Near C C' g key D s) {G w} : Alike C' s.names (heard j G w D.book) s.book ∧ ∀ i ∈ ({j} : Finset _), (heard j G w D.book).votes i = D.book.votes i :=
  ⟨{ h.alike with }, fun i e => by rw [mem_singleton.1 e]; exact if_pos rfl⟩
omit [Fintype W.E] in
theorem Near.others (h : Near C C' g key D s) {A₁ B₁ V} (e : B₁.votes = s.book.votes) (i) : Votes C' s.names (back D ∅ A₁ V).book B₁ i := fun x => e ▸ h.votes i x
omit [Fintype W.E] in
theorem Near.mine (h : Near C C' g key D s) {A₁ B₁ V w} (a : A₁.votes j = insert w (D.book.votes j)) (b : B₁.votes = (s.book.vote j (s.names.downVote C' w)).votes) (i) :
    Votes C' s.names (back D {j} A₁ V).book B₁ i := fun x => by
  show x ∈ (if i ∈ {j} then _ else _) ↔ _
  rw [b, vote_votes]
  by_cases e : i = j
  · subst e; rw [if_pos (mem_singleton_self _), a, Set.mem_insert_iff, h.votes]; exact or_congr_left ⟨fun z => ⟨rfl, z ▸ rfl⟩, fun z => downVote_inj z.2⟩
  · rw [if_neg (by simpa using e), h.votes, or_iff_right fun z => e z.1]
section
variable (ok : Bounded W C C') (h : Near C C' g key D s)
include ok h
theorem close_hash' (z) : Close C C' g key (move (R := R) C C' Q key (.hash z) D) (s.act R g C C' Q key (.hash z)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [Close, move, State.act, hashed_map, ← lift_look (X := Bytes), hashed_lift, serve_map, post, serve_call, real, onCells_map, Functor.map_map]
  exact (Twin.maps _ fun _ => ⟨rfl, h⟩).until
theorem close_hold' (j y x) : Close C C' g key (move (R := R) C C' Q key (.hold j y x) D) (s.act R g C C' Q key (.hold j y x)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  rw [move, State.act, Functor.map_map, ← bind_pure_comp]
  refine close_same (c₀ := D.booked C C' Q key (.hold j y)) (booked_det (x := .hold j y) trivial _ _) ?_
  have c : (j ∉ C ∧ y ∈ D.book.made ∧ D.book.mark j y = none) ↔ j ∉ C ∧ y ∈ s.book.made ∧ s.book.mark j y = none := by rw [a.made, a.mark, Option.map_eq_none_iff]
  simp only [keyed, id, a.key, det, c, Det.cast]
  rcases run_hold (C := C) (C' := C') (key := key) (s := s) (j := j) y with ⟨E, E'⟩ | ⟨k, z, E⟩
  · rw [E]
    by_cases k : s.book.key = none
    · rw [if_pos k]; exact close_pure (h.still a (by simp))
    · rw [if_neg k, if_neg fun z => E' ⟨k, z⟩]; exact close_pure (h.still a (by simp))
  · rw [E, if_neg k, if_pos z]
    have m := more_named s.names y x
    have b : Alike C' (named s.names y x) (D.book.holding j y) (s.book.holding j y) := by
      cases y; exacts [(a.more gd ok m).one (m := .waits), (a.more gd ok m).one (m := .free), (a.more gd ok m).one (m := .free)]
    exact close_pure ⟨gd.hold ok (Either.core E gd.toCore ok), hv, congrArg (named · y x) hn, { b with }, fun i => (h.votes i).more gd ok m⟩
theorem close_list' (j l) : Close C C' g key (move (R := R) C C' Q key (.list j l) D) (s.act R g C C' Q key (.list j l)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  have b : Alike C' s.names (D.book.listed j l) (s.book.listed j l) := (a.markAll (m := .listed _)).send (v := base W l)
  simp only [move, State.act]
  refine close_det h (booked_det (x := .list j l) trivial _ _) rfl a.key (P := D.book.Joins j l)
    (a := if (s.book.listed j l).Agreed C (base W l) then { toss := some (s.vault.base.coins l.coin) } else {})
    (A₁ := if (s.book.listed j l).Agreed C (base W l) then D.book.completed j l (s.vault.base.coins l.coin) else D.book.listed j l)
    (by simp only [det, id, ← b.agreed, hv]; split_ifs <;> rfl) (run_list l) a.joins.symm (h.still a (by simp)) fun _ z E => ?_
  refine close_send (v := base W l) (h.then ?_ (gd.list ok z (Either.core E gd.toCore ok) rfl) (h.others ?_)) ?_ rfl
  · split_ifs; exacts [{ b with signed := congrArg (l.msg :: ·) a.signed }, b]
  · split_ifs <;> rfl
  · show Book.lists _ _ _ = _; split_ifs <;> exact send_lists.trans (if_pos ⟨rfl, rfl⟩)
theorem close_number' (j n t y) : Close C C' g key (move (R := R) C C' Q key (.number j n t y) D) (s.act R g C C' Q key (.number j n t y)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act]
  by_cases z : s.book.key ≠ none ∧ ∃ v, s.book.Numbers j n v
  swap
  · have z' : ¬ (D.book.key ≠ none ∧ ∃ v, D.book.Numbers j n v) := fun ⟨k, v, b⟩ => z ⟨a.key ▸ k, _, a.held.2 b.list, b.toss, a.holds.2 b.holds⟩
    refine close_same (r := (none, back D ∅ D.book D.vault)) (Prog.Same.trans (booked_same _ _ _) (by rw [id, number_refused z', lawWith_pure, PMF.pure_map]; exact same_pure _)) fun T => ?_
    rw [serve_seq, serve_sample, State.law, number_refused z, lawWith_pure, PMF.pure_map, bind_map_left, Prog.Same.sample_pure _ _ _ _ T]
    have : ((back D ∅ D.book D.vault).book.lists j n).filter (fun _ => false) = none := by simp
    exact close_pure (D := { back D ∅ D.book D.vault with names := _ }) (by erw [this]; exact h.still a (by simp)) T
  obtain ⟨k, v, z⟩ := z
  have np : v.poly = none := by rw [gd.sound.numbers_base z]
  have z' : D.book.Numbers j n v := ⟨a.held.1 ((down_none np).symm ▸ z.list), z.toss, a.holds.1 ((down_none np).symm ▸ z.holds)⟩
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 k
  have pk : lawWith (told C' g key D.names) (pick k v.list t) s.vault = lawWith (withHash g (Vault.answer key)) (pick k v.list t) s.vault := by
    exact told_pick ..
  intro T
  rw [hashed_bind, Prog.Same.left (booked_same _ _ _) _ _ _ T, id, law_number (fun V => ⟨_, tested_told _ V⟩) (a.key.trans hk) z', hv, pk, serve_seq, serve_sample, bind_map_left,
    State.law, law_number (fun V => ⟨_, tested_true g V⟩) hk z, lawWith_sample_seq, lawWith_sample_seq, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  intro F F' one e
  rw [mean_bind, mean_bind, one_mul, add_zero]
  refine mean_mono _ fun ⟨c, V⟩ hr => ?_
  obtain ⟨B₁, V₁, e₁, cr, -⟩ := gd.law (Q := Q) ok (.number j n t) (r := (_, { s with book := (afterNumber C key V s.book j n (v.tossed t c) t).2, vault := V })) (by
    rw [State.law, law_number (fun V => ⟨_, tested_true g V⟩) hk z, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩)
  obtain ⟨rfl, rfl, -⟩ := State.mk.inj e₁
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, -, x₇, x₈, x₉, xa, xb, xc, xd⟩ := afterNumber_eq (C := C) (key := key) (V := V) (B := s.book) (j := j) (n := n) (v := v.tossed t c) (t := t)
  obtain ⟨y₀, y₁, y₂, y₃, y₄, y₅, -, y₇, y₈, y₉, ya, yb, yc, yd⟩ := afterNumber_eq (C := C) (key := key) (V := V) (B := D.book) (j := j) (n := n) (v := v.tossed t c) (t := t)
  have cn := (gd.sound.held j n v z.list).1
  have l₁ : (afterNumber C key V s.book j n (v.tossed t c) t).2.lists j n = some (v.tossed t c) := by rw [x₂, send_lists, if_pos ⟨rfl, cn.symm⟩]
  have l₂ : (afterNumber C key V D.book j n (v.tossed t c) t).2.lists j n = some (v.tossed t c) := by rw [y₂, send_lists, if_pos ⟨rfl, cn.symm⟩]
  have m := more_name s.names (v.tossed t c) y
  have b := (a.more gd ok m).send (j := j) (v := v.tossed t c)
  rw [down_none (show (v.tossed t c).poly = none from np)] at b
  obtain ⟨sh, x₀⟩ := Option.isSome_iff_exists.1 x₀; obtain ⟨sh', y₀⟩ := Option.isSome_iff_exists.1 y₀
  have := close_send (R := R) (D := { back D ∅ (afterNumber C key V D.book j n (v.tossed t c) t).2 V with names := D.names.name (v.tossed t c) y }) (sh := sh') (sh' := sh)
    (last := (afterNumber C key V s.book j n (v.tossed t c) t).2.Agreed C (v.tossed t c)) (u' := fun s => s.sends R key (v.tossed t c) j _)
    ⟨gd.number ok (y := y) z cr, rfl, by rw [hn], ⟨yb.trans (b.key.trans xb.symm), yc.trans (b.keyed.trans xc.symm), y₈.trans (b.made.trans x₈.symm),
      y₉.trans (b.committed.trans x₉.symm), ya.trans (b.tries.trans xa.symm), y₇.trans (b.took.trans x₇.symm), yd.trans (b.signed.trans xd.symm),
      fun i w => by erw [x₄, y₄]; exact b.mark i w, fun i w => by erw [x₂, y₂]; exact b.lists i w, fun i w => by erw [x₁, y₁]; exact b.called i w,
      fun i w => by erw [x₅, y₅]; exact b.told i w⟩, fun i w => x₃ ▸ (h.votes i).more gd ok m w⟩ l₂ rfl T F F' one e
  simp only [comp_apply, x₀, y₀, State.onward, Option.isSome_some, if_true, l₁, Option.elim_some, one_mul, add_zero] at this ⊢
  erw [l₂]; exact this
theorem close_release' (j n P k) : Close C C' g key (move (R := R) C C' Q key (.release j n P k) D) (s.act R g C C' Q key (.release j n P k)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  have tp {i c P} {v : View W} {N} (e : v.chal = some c) : (onNames C' key N D.vault).P i v.attempt v.kit c P ↔
      (zero C' key s.vault).P i v.attempt v.kit c (P - through C' W.pts W.slot (N.at v).number) := by
    rw [hv, Names.at, e]; exact (point_down ..).symm
  simp only [move, State.act, a.lists j n]
  rcases ho : D.book.lists j n with _ | v
  · exact close_pure h
  simp only [Option.map_some, Option.elim_some, down_poly, a.holds]
  by_cases z : v.chal ≠ none ∧ v.poly = none ∧ D.book.Holds j v
  swap; · erw [if_neg z, if_neg z]; exact close_pure h
  erw [if_pos z, if_pos z]
  have ho' := a.held.2 ho; have hl := a.holds.2 z.2.2
  rw [down_none z.2.1] at ho' hl ⊢
  refine close_key h fun kd => ?_
  refine close_det h (booked_det (x := .release j n P) trivial _ _) rfl a.key (P := ∃ c, Book.Releases { D.book with opened := Set.univ } j n v c ∧ P.natDegree ≤ p.f ∧
    (onNames C' key D.names D.vault).P j v.attempt v.kit c P) (a := {}) (A₁ := Book.send { D.book with opened := Set.univ } j (v.third P))
    (by simp only [det]; erw [ho]; rfl) (run_release ho' _) (exists_congr fun c => ⟨fun ⟨x, y, w⟩ => ⟨⟨ho', x.chal, x.poly, hl, kd⟩, (degree_down _ _ _ ok.card _).2 y,
      (tp x.chal).1 (hn ▸ w)⟩, fun ⟨x, y, w⟩ => ⟨⟨ho, x.chal, x.poly, z.2.2, .inl trivial⟩, (degree_down _ _ _ ok.card _).1 y, hn ▸ (tp x.chal).2 w⟩⟩)
    (h.still { a with } (by simp)) fun hk ⟨c, t, _⟩ E => ?_
  obtain ⟨al, g'⟩ := gd.release ok t (Either.core E gd.toCore ok)
  have b₀ := a.send (j := j) (v := v.third P)
  have b : Alike C' s.names (Book.send { D.book with opened := Set.univ } j (v.third P)) (s.book.send j (s.names.down C' (v.third P))) := { b₀ with }
  have ls : (back D ∅ (Book.send { D.book with opened := Set.univ } j (v.third P)) D.vault).book.lists j n = some (v.third P) :=
    send_lists.trans (if_pos ⟨rfl, (gd.sound.held j n v ho').1.symm⟩)
  by_cases l : (s.book.send j (s.names.down C' (v.third P))).Agreed C (s.names.down C' (v.third P))
  · obtain ⟨x, -, B₁, w, w₁, w₂, w₃, -, w₅, w₆, w₇, w₈, w₉, wa, wb, wc, wd⟩ :=
      Almost.ask (v := s.names.down C' (v.third P)) al ok hk ⟨nofun, .inl ⟨⟨j, send_called.2 (.inl ⟨rfl, rfl⟩)⟩, l⟩⟩
    rw [w] at x
    exact close_send (h.then (B₁ := B₁) ⟨b.key.trans wb.symm, b.keyed.trans wc.symm, b.made.trans w₈.symm, b.committed.trans w₉.symm, b.tries.trans wa.symm, b.took.trans w₇.symm,
      b.signed.trans wd.symm, w₅ ▸ b.mark, w₃ ▸ b.lists, w₁ ▸ b.called, w₆ ▸ b.told⟩ x (h.others w₂)) ls (by dsimp only; erw [if_pos l, w])
  · exact close_send (h.then b (g' l) (h.others rfl)) ls (by dsimp only; erw [if_neg l]; rfl)
theorem close_burning (j v G t) (kn : Known s.names v) : Close C C' g key (counted C (.burn v) j G t >>= fun G => D.booked (R := R) C C' Q key (.burn j v G) {j} (heard j G (.burn v)) >>=
    fun r => onward r fun _ => voting C (.burn v) j) (s.counting C C' (.burn v) j G t fun G =>
      State.onward (s.run C C' key (.burn j (s.names.down C' v) G)) (·.votes (.burn v) j)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  have tp {i c P} {v : View W} {N} (e : v.chal = some c) : (onNames C' key N D.vault).P i v.attempt v.kit c P ↔
      (zero C' key s.vault).P i v.attempt v.kit c (P - through C' W.pts W.slot (N.at v).number) := by
    rw [hv, Names.at, e]; exact (point_down ..).symm
  refine close_count h fun G' st => ?_
  have a' := (h.heard (j := j) (G := G') (w := .burn v)).1
  have ct {k} := counts_heard (C := C) (k := k) (h.votes j) st
  have fr : s.book.All j v.list .free ↔ (heard j G' (.burn v) D.book).All j v.list .free := a'.all (m := .free)
  have sc : s.book.Holds j (s.names.down C' v).second ↔ (heard j G' (.burn v) D.book).Holds j v.second := by
    rw [← a'.holds, down_none (show v.second.poly = none from rfl)]; exact .rfl
  have bu : (heard j G' (.burn v) D.book).Burns j v ↔ s.book.Burns j (s.names.down C' v) :=
    or_congr (and_congr_right' a'.holds.symm) (and_congr down_poly.symm (and_congr a'.witness.symm fr.symm))
  refine close_det h (booked_det (x := .burn j v G') trivial _ _) rfl a.key rfl run_burn (or_congr bu ⟨fun ⟨c, P, x, w, z⟩ => ?one, fun ⟨c, P, x, w, z⟩ => ?two⟩)
    (h.still a' h.heard.2) fun _ z E => ?three
  case one =>
    exact ⟨c, P - through C' W.pts W.slot (s.names.at v).number, ⟨x.chal, by rw [Names.down, x.poly]; rfl, x.role.imp sc.2
      fun r => ⟨a'.witness.2 r.1, fr.2 r.2⟩, x.sub, ct.1 x.votes⟩, (degree_down _ _ _ ok.card _).2 w, (tp x.chal).1 (by rw [← hn]; exact z)⟩
  case two =>
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 (show v.poly.map _ = _ from x.poly)
    exact ⟨c, P, ⟨x.chal, hP, x.role.imp sc.1 fun r => ⟨a'.witness.1 r.1, fr.1 r.2⟩, x.sub, ct.2 x.votes⟩,
      (degree_down _ _ _ ok.card _).1 w, by rw [hn]; exact (tp (v := v) x.chal).2 z⟩
  case three =>
    have b := a'.markAll (j := j) (l := v.list) (m := .burnt v)
    exact close_vote (h.then (by exact ⟨b.key, b.keyed, b.made, b.committed, b.tries, b.took, b.signed, b.mark, b.lists, b.called, b.told⟩)
      (gd.burn (v := s.names.down C' v) ok kn (gd.burn_marks ok z) (Either.core E gd.toCore ok)) (h.mine (w := .burn v) (by simp [burnt, Book.vote, markAll, setMarks, heard]) rfl))
theorem close_burn' (j v G t y) : Close C C' g key (move (R := R) C C' Q key (.burn j v G t y) D) (s.act R g C C' Q key (.burn j v G t y)) :=
  have m := more_name s.names v y
  close_burning (D := { D with names := D.names.name v y }) (s := { s with names := s.names.name v y }) ok
    ⟨h.good.names m, h.vault, congrArg (Names.name · v y) h.names, h.alike.more h.good ok m, fun i => (h.votes i).more h.good ok m⟩ j v G t (known_name _ v y)
theorem close_dispute' (j v G t) : Close C C' g key (move (R := R) C C' Q key (.dispute j v G t) D) (s.act R g C C' Q key (.dispute j v G t)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act]
  refine close_count h fun G' st => ?_
  refine close_det h (booked_det (x := .dispute j v G') trivial _ _) rfl a.key
    (P := (heard j G' (.burn v) D.book).All j v.list (.burnt v) ∧ (heard j G' (.burn v) D.book).Counts C G' (p.N - p.f) (.burn v))
    (a := if v.poly = none then { toss := some (D.vault.base.coins v.list.coin), value := v.chal.map (D.vault.value key v.attempt v.kit) } else { bit := D.vault.Bit v.kit v.number })
    (A₁ := if v.poly = none then { heard j G' (.burn v) D.book with opened := insert v D.book.opened } else
      { heard j G' (.burn v) D.book with told := update D.book.told j (insert v (D.book.told j)) }) (by simp only [det]; split_ifs <;> rfl) run_dispute
    (and_congr (h.heard.1.all (m := .burnt v)).symm (counts_heard (h.votes j) st)) (h.still h.heard.1 (by simp)) fun hk z E => ?_
  have cr := Either.core E gd.toCore ok
  by_cases w : v.poly = none
  · simp only [down_poly, w, if_true] at cr ⊢
    exact close_show (h.then (by exact ⟨a.key, a.keyed, a.made, a.committed, a.tries, a.took, a.signed, a.mark, a.lists, a.called, a.told⟩) (gd.still ok cr rfl rfl rfl (fun _ _ => id) fun _ _ => .inl) (h.others rfl)) rfl
  · simp only [down_poly, w, if_false] at cr ⊢
    obtain ⟨x, -, B₁, e, w₁, w₂, w₃, -, w₅, w₆, w₇, w₈, w₉, wa, wb, wc, wd⟩ := Almost.ask (v := s.names.down C' v) (gd.tells ok cr) ok hk ⟨mt down_poly.1 w, .inr ⟨G', z.2⟩⟩
    have b := a.tell (j := j) (v := v)
    rw [e] at x
    exact close_show (h.then (B₁ := B₁) ⟨b.key.trans wb.symm, b.keyed.trans wc.symm, b.made.trans w₈.symm, b.committed.trans w₉.symm, b.tries.trans wa.symm, b.took.trans w₇.symm,
      b.signed.trans wd.symm, w₅ ▸ b.mark, w₃ ▸ b.lists, w₁ ▸ b.called, w₆ ▸ b.told⟩ x (h.others w₂)) (congrArg (State.bares R C' key · _ _ _) e)
theorem close_pass' (j v P) : Close C C' g key (move (R := R) C C' Q key (.pass j v P) D) (s.act R g C C' Q key (.pass j v P)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  have sl : (s.names.downBit C' v P).eval W.slotE = P.eval W.slotE := by simp [Names.downBit, through_slot]
  simp only [move, State.act]
  refine close_det h (booked_det (x := .pass j v P) trivial _ _) rfl a.key rfl (run_pass _) (and_congr ⟨fun x => ?_, fun x => ?_⟩ ?_) (h.still a fun _ _ => rfl) fun _ _ E => ?_
  · exact ⟨(a.told ..).1 x.told, (a.all (m := .burnt v)).2 x.burnt, fun P' e => x.new (P' + through C' W.ptsE W.slotE ((s.names.of (.kit v.kit)).bit · (cell v.number)))
      ((h.votes j _).2 (by simpa [Names.downVote, Names.downBit] using e)), (degree_down _ _ _ ok.card _).2 x.deg, sl.trans x.one⟩
  · exact ⟨(a.told ..).2 x.told, (a.all (m := .burnt v)).1 x.burnt, fun P' e => x.new _ ((h.votes j (.pass v P')).1 e), (degree_down _ _ _ ok.card _).1 x.deg, sl.symm.trans x.one⟩
  · rw [hn, hv, down_number]; exact (point_down ..).symm
  · exact close_vote (h.then (by exact ⟨a.key, a.keyed, a.made, a.committed, a.tries, a.took, a.signed, a.mark, a.lists, a.called, a.told⟩) (gd.vote ok (fun _ e => by cases e) (Either.core E gd.toCore ok)) (h.mine (w := .pass v P) (by simp [Book.vote]) rfl))
theorem close_finish' (j v P G t) : Close C C' g key (move (R := R) C C' Q key (.finish j v P G t) D) (s.act R g C C' Q key (.finish j v P G t)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act]
  refine close_count h fun G' st => ?_
  refine close_det h (booked_det (x := .finish j v P G') trivial _ _) rfl a.key rfl (run_finish _) (and_congr (by simp only [heard, if_true]; exact h.votes j (.pass v P))
    (and_congr (h.heard.1.all (m := .burnt v)).symm (counts_heard (h.votes j) st))) (h.still h.heard.1 (by simp)) fun _ _ E => ?_
  exact close_show (h.then (by exact ⟨a.key, a.keyed, a.made, a.committed, a.tries, a.took, a.signed, a.mark, a.lists, a.called, a.told⟩) (gd.still ok (Either.core E gd.toCore ok) rfl rfl rfl (fun _ _ => id) fun _ _ => .inl) (h.others rfl)) rfl
theorem close_show' (j n k) : Close C C' g key (move (R := R) C C' Q key (.show j n k) D) (s.act R g C C' Q key (.show j n k)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act, a.lists j n]
  rcases ho : D.book.lists j n with _ | v
  · exact close_pure h
  simp only [Option.map_some, Option.elim_some, ne_eq, down_poly, up_down]
  split_ifs with z
  · exact close_pure h
  refine close_key h fun ps => ?_
  have ho' := a.held.2 ho
  obtain ⟨-, -, E⟩ := (run_show (C := C) (C' := C') (key := key) ho').resolve_left fun e => e.2 ⟨fun e => (nomatch ho'.symm.trans (gd.blank e j n)), mt down_poly.1 z, ps⟩
  rw [E]
  exact close_vote (sh := {}) (D := { D with book := D.book.vote j (.unlock v) }) ⟨gd.vote ok (fun _ e => by cases e) (Either.core E gd.toCore ok), hv, hn, { a with },
    fun i => by by_cases e : i = j; exacts [e ▸ (h.votes j).vote, fun x => by simpa [Book.vote, e] using h.votes i x]⟩
theorem close_help' (j v G t) : Close C C' g key (move (R := R) C C' Q key (.help j v G t) D) (s.act R g C C' Q key (.help j v G t)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act]
  refine close_count h fun G' st => ?_
  have a' := (h.heard (j := j) (G := G') (w := .unlock v)).1
  refine close_det h (booked_det (x := .help j v G') trivial _ _) rfl a.key rfl run_help ⟨fun x => ⟨a'.witness.2 x.witness, mt down_poly.1 x.poly, x.sub,
    (counts_heard (h.votes j) st).1 x.votes, x.mark.imp (a.marked (m := .free)).2 (a.marked (m := .burnt v)).2⟩, fun x => ⟨a'.witness.1 x.witness, mt down_poly.2 x.poly,
    x.sub, (counts_heard (h.votes j) st).2 x.votes, x.mark.imp (a.marked (m := .free)).1 (a.marked (m := .burnt v)).1⟩⟩ (h.still a' (by simp)) fun _ z E => ?_
  have b := a.one (j := j) (y := .attempt v.attempt) (m := .spent)
  exact close_show (h.then (by exact ⟨b.key, b.keyed, b.made, b.committed, b.tries, b.took, b.signed, b.mark, b.lists, b.called, b.told⟩) (gd.help ok z (Either.core E gd.toCore ok)) (h.others rfl)) rfl
theorem close_call' (x) : Close C C' g key (move (R := R) C C' Q key (.call x) D) (s.act R g C C' Q key (.call x)) := by
  have a := h.alike; have hv := h.vault; have hn := h.names; have gd := h.good
  simp only [move, State.act]
  split_ifs with hx
  swap; · exact close_pure h
  refine (Twin.of_same (booked_same _ _ _) (.of_eq (serve_sample ..)) fun T => ?_).until
  rw [lawWith_sample, lawWith_map, lawWith_sample, State.law, id, told_plain hx, hv, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((coupled_right (plain_alike (C := C) (Q := Q) (h := withHash g (Vault.answer key)) hx a s.vault)).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨r, A₁⟩, V⟩ ⟨⟨_, B₁⟩, _⟩ ⟨⟨rfl, rfl, b⟩, e⟩
  obtain ⟨_, _, -, -, -, z⟩ := gd.law (Q := Q) ok x (r := (r, { s with book := B₁, vault := V })) ((PMF.mem_support_map_iff ..).2 ⟨_, e, rfl⟩)
  exact ⟨⟨rfl, Near.after b hn (z hx).2 (h.others (lawWith_leaves (plain_calm hx s.book) _ _ e).votes)⟩, rfl⟩
theorem act_close (x : Move W) : Close C C' g key (move (R := R) C C' Q key x D) (s.act R g C C' Q key x) := by
  cases x
  exacts [close_hash' ok h _, close_hold' ok h _ _ _, close_list' ok h _ _, close_number' ok h _ _ _ _, close_release' ok h _ _ _ _, close_burn' ok h _ _ _ _ _, close_dispute' ok h _ _ _ _, close_pass' ok h _ _ _, close_finish' ok h _ _ _ _ _, close_show' ok h _ _ _, close_help' ok h _ _ _ _, close_call' ok h _]
end
theorem real_le (ok : Bounded W C C') (A : Player W (Bytes × Sig)) : fixed (V := fun _ => Out) g (game R C C' Q A) True ≤ win (real R C C') () (outer R g C C' Q A) := by
  rw [fixed_game, win_outer]
  refine mean_mono _ fun key _ => score_until (fun t => t.1.dead) (fun D t => t.1.dead ∨ Near C C' g key D t.1) (fun x D t h => ?_) (fun x t d => ?_)
    (.inr ⟨.first, rfl, rfl, by constructor <;> simp, fun _ _ => by simp⟩) A (fun _ _ => last_le ..) (fun a D t h => ?_) fun _ _ d => if_pos d
  · by_cases d : t.1.dead
    · rcases x with x | x
      exacts [Until.stop _ d, by simp only [beside, host, State.move, if_pos d, serve_pure, map_pure]; exact Until.stop _ d]
    rcases x with x | x
    · exact (Twin.pure ⟨rfl, h⟩).until
    · simp only [beside, host, State.move, if_neg d, wired]
      rw [← id_map (hashed g _)]
      exact Until.map (dead := fun r => r.1.2.dead) (fun T => (act_close ok (h.resolve_left d) x T).mono (fun _ _ z => z.imp_right fun z => ⟨⟨z.1.1, .inr z.1.2⟩, z.2⟩) le_rfl le_rfl)
        fun _ => id
  · rcases x with x | x
    exacts [⟨_, rfl⟩, ⟨_, by simp only [beside, host, State.move, if_pos d, serve_pure, map_pure]; rfl⟩]
  · split_ifs with d
    · exact last_le ..
    · have b := (h.resolve_left d).alike; simp only [last, won, b.key, b.signed, le_refl]

end LargeRobust.Wire.Ends
