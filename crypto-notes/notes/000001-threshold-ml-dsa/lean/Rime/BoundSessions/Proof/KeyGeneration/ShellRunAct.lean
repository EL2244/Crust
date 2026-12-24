import Rime.BoundSessions.Proof.KeyGeneration.ShellRunOps
open Common Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' calls images slot)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open eo eo_bind eo_map eo_pure ev ev_ask ev_each ev_ret)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Wide
export Rime.Wide (of xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i j : Party G} {s : Box' T}
  {σ rs σ' rs' V V₁ sid : Dig} {ms : Party G → ℕ}
theorem op_seen (o : Open s) {c cs : Party G → Key} {ds : Party G → Dig} {pid : Dig} (t : s.toss = some (c G.W.h, V, cs, ds))
    (hp : s.pid = some pid) (hs : s.star = some ms)
    (h : ∀ j, if Honest j then j ≠ G.W.h → c j = cs j else at' g (.coin pid j (c j)) = ds j) (h' : ∀ x ∈ s.seen, x.1 = c) :
    let x := at' g (.rho V c); wr g C' ld (OptionT.mk (call (Op.seen c))) s =
      some ((x.1, x.2, g (.inl (.a x.1))), { s with seen := some (c, x.1, x.2, g (.inl (.a x.1))) }) := by
  intro x
  refine wr_op o (.seen c) ?_ rfl
  have e : ev g (each G.n fun j => if Honest j then pure 0 else base (.h (.coin pid j (c j)))) =
      some fun j => if Honest j then 0 else at' g (.coin pid j (c j)) := ev_each g fun j => by split_ifs <;> rfl
  simp only [act, eo_bind, eo_got, t, hp, hs, eo_discard, Option.bind_some, Option.map_some, eo_up]
  erw [e]
  rw [Option.bind_some, eo_must]
  · simp only [Keygen.hash, read_zero, ask_zero, eo_up, Option.bind_some]; rfl
  · exact ⟨trivial, fun j => by have := h j; beta_reduce; split_ifs at this ⊢ <;> exact this, h'⟩
def pOf (g : (z : Ora T ⊕ Cell G) → Below T z) (y : G.W.kem.CT × Key × Dig) (a j : Party G) : Dig := at' g (.pair y.2.1 y.2.2 (number a) (number j) y.1)
theorem op_send (o : Open s) (h : Has g s (ms i) σ rs) (h' : Has g s (ms j) σ' rs') (hs : s.star = some ms) (hi : Honest i) (hj : Honest j)
    (hk : s.kem (ms j) = some V₁) {rest : List Key} (t : i < j ∧ s.sent i j = none ∧ j ∉ s.taken ∧ rest.length = (sent i j).length)
    {ek ct key z} (he : (G.W.kem.gen (at' g (.draw σ' V₁ .kem))).1 = ek) (hy : G.W.kem.enc ek (at' g (.draw σ V (.m (number j) ek))) = (ct, key))
    (hz : (if i = ld ∧ C' ∈ sent ld j then rest.set (slot C' ld j) (at' g (.dealDraw rs (.seed C'))) else rest) = z) :
    let p := pOf g (ct, key, V) i j; let x := hide z (at' g (.pad p))
    wr g C' ld (OptionT.mk (call (Op.send i j V rest))) s =
      some (((ct, x), at' g (.tag p x)), { s with sent := update s.sent i (update (s.sent i) j (some (ct, key, V))) }) := by
  intro p x
  subst he; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
  refine wr_op o (.send i j V rest) ?_ rfl
  have d t := eo_dealOf (s := { s with sent := t }) h (.seed C')
  simp only [act, eo_bind, eo_starOf h hs hi, eo_starOf h' hs hj, eo_kemOf h' hk, Option.bind_some, eo_must g t, Nat.reduceLeDiff,
    if_false, eo_drawOf h, pairOf, eo_got, update_self, eo_pure, eo_up, base, call, ev_ask, ev_ret]
  by_cases c : i = ld ∧ C' ∈ sent ld j
  · rw [if_pos c] at hz; subst hz; simp only [if_pos c, eo_map, eo_bind]; erw [d]; simp only [x, p, pOf, at']; rfl
  · rw [if_neg c] at hz; subst hz; simp only [if_neg c, x, p, pOf, at']; rfl
theorem op_ids (o : Open s) (t : Honest i ∧ Honest j ∧ i < j) (hp : G.pairs) {y} (hy : s.sent i j = some y) {x} (hx : s.seen = some x) :
    wr g C' ld (OptionT.mk (call (Op.ids i j))) s = some (idOf (reads g i) (at' g (.pairKey (at' g (.give (pOf g y i j))))) x.2.2.1 i j, s) := by
  refine wr_op o (.ids i j) ?_ rfl
  simp only [act, eo_bind, eo_must g t, Option.bind_some, eo_map, hx, eo_got, bothF, eo_must g hp, Nat.reduceLeDiff, if_false, pairKeyOf,
    pairOf, hy, eo_up, eo_pure]
  rfl
theorem op_lock (o : Open s) (t : Honest i ∧ Honest j ∧ i < j) {y} (hy : s.sent i j = some y) :
    wr g C' ld (OptionT.mk (call (Op.lock i j V))) s = some (at' g (.lock (pOf g y i j) V), s) := by
  refine wr_op o (.lock i j V) ?_ rfl
  simp only [act, eo_bind, eo_must g t, Option.bind_some, eo_map, eo_got, hy, Nat.reduceLeDiff, if_false, pairOf, eo_up, eo_pure]
  rfl
theorem eo_kidOf (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) {x} (hx : s.seen = some x) :
    eo g (kidOf 0 s i) = some (idOf (reads g i) (at' g (.rootKey (at' g (.dealDraw rs .root)))).1 x.2.2.1 i i) := by
  simp only [kidOf, ownF, eo_bind, hx, eo_got, Option.bind_some, eo_up, Nat.reduceLeDiff, if_false, eo_map, eo_keyOf h hs hi]; rfl
theorem op_kid (o : Open s) (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) {x} (hx : s.seen = some x) :
    wr g C' ld (OptionT.mk (call (Op.kid i))) s =
      some (idOf (reads g i) (at' g (.rootKey (at' g (.dealDraw rs .root)))).1 x.2.2.1 i i, { s with kidded := i :: s.kidded }) :=
  wr_op o (.kid i) (by simp only [act, eo_bind, eo_kidOf h hs hi hx]; rfl) rfl
theorem op_vs (o : Open s) (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) :
    wr g C' ld (OptionT.mk (call (Op.vs i))) s = some ((G.W.identity.gen (at' g (.rootKey (at' g (.dealDraw rs .root)))).2).1, s) :=
  wr_op o (.vs i) (by simp only [act, eo_bind, eo_keyOf h hs hi]; rfl) rfl
theorem op_guessKid (o : Open s) (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) {x} (hx : s.seen = some x)
    (n : i ∉ s.kidded) : wr g C' ld (OptionT.mk (call (Op.guessKid i
      (idOf (reads g i) (at' g (.rootKey (at' g (.dealDraw rs .root)))).1 x.2.2.1 i i)))) s = some ((), { s with won := true }) :=
  wr_op o (.guessKid i _) (by
    simp only [act, eo_bind, eo_kidOf h hs hi hx, eo_must g (And.intro n (by decide : 0 < 13)), Option.bind_some, eo_must g trivial]; rfl) rfl
attribute [local irreducible] gaussianSample
theorem tries_cons (o : (z : Ora T) → z.Ans) (key : Key) (C : PieceSet G) (a : Fin 64) (l : List (Fin 64)) {y}
    (hy : G.dist.draw (G.W.prf.use key (.piece (o (.h (.piece sid C a))))) = y) :
    (Hop.eval o (pieceTries (T := T) key sid C (a :: l)).run = y.bind fun E => if G.t < G.n ∨ G.redraw (scaled E) then some (a, E)
      else Hop.eval o (pieceTries (T := T) key sid C l).run) ∧ asked o (pieceTries (T := T) key sid C (a :: l)).run =
      (y.elim [] fun E => if G.t < G.n ∨ G.redraw (scaled E) then [] else asked o (pieceTries (T := T) key sid C l).run) ++ [.h (.piece sid C a)] := by
  rw [pieceTries]
  simp only [eval_optionBind, eval_H, Option.bind_some, eval_need, asked_optionBind, Option.elim_some, asked_H, asked_need, List.append_nil,
    eval_ite, asked_ite, eval_optionPure, asked_optionPure, hy, and_self]
theorem triesOf_cons (key : Key) (a : Fin 64) (l : List (Fin 64)) {used} (n : at' g (.piece sid C' a) ∉ used) {y}
    (hy : G.dist.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) = y) :
    eo g (triesOf C' key sid (a :: l) used) = y.elim (some none) fun E => if G.t < G.n ∨ G.redraw (scaled E) then some (some (a, E))
      else eo g (triesOf C' key sid l (at' g (.piece sid C' a) :: used)) := by
  refine (eo_bind g (up (base (.h (.piece sid C' a)))) _).trans ((eo_bind g (must (at' g (.piece sid C' a) ∉ used)) _).trans ?_)
  rw [eo_must g n, Option.bind_some]
  subst hy
  show eo g (match G.dist.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) with
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (a, E)) else triesOf C' key sid l (at' g (.piece sid C' a) :: used)) = _
  generalize PieceDist.draw _ _ = y
  rcases y with _ | y
  · rfl
  · simp only [Option.elim_some]; split_ifs <;> rfl
theorem asked_tries {o : (z : Ora T) → z.Ans} {key : Key} {C : PieceSet G} {l : List (Fin 64)} {r}
    (h : .h (.piece sid C r) ∈ asked o (pieceTries (T := T) key sid C l).run) : r ∈ l := by
  induction l with
  | nil => rw [pieceTries] at h; simp at h
  | cons b l ih =>
    obtain ⟨y, hy⟩ : ∃ y, G.dist.draw (G.W.prf.use key (.piece (o (.h (.piece sid C b))))) = y := ⟨_, rfl⟩
    rw [(tries_cons o key C b l hy).2] at h; clear hy
    rcases List.mem_append.1 h with k | k
    · rcases y with _ | y
      · simp at k
      simp only [Option.elim_some] at k; split_ifs at k
      · simp at k
      · exact List.mem_cons_of_mem _ (ih k)
    · simp at k; simp [k]
theorem eo_triesOf (key : Key) (l : List (Fin 64)) (used : List Dig) {E} (h : Hop.eval (reads g i) (pieceTries (T := T) key sid C' l).run = some E)
    (n : ∀ r, .h (.piece sid C' r) ∈ asked (reads g i) (pieceTries (T := T) key sid C' l).run → at' g (.piece sid C' r) ∉ used ∧
      ∀ r', .h (.piece sid C' r') ∈ asked (reads g i) (pieceTries (T := T) key sid C' l).run →
        at' g (.piece sid C' r) = at' g (.piece sid C' r') → r = r') (nd : l.Nodup) : eo g (triesOf C' key sid l used) = some (some E) := by
  induction l generalizing used with
  | nil => rw [pieceTries] at h; simp at h
  | cons a l ih =>
    obtain ⟨y, hy⟩ : ∃ y, G.dist.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) = y := ⟨_, rfl⟩
    obtain ⟨e, e'⟩ := tries_cons (reads g i) key C' a l hy
    rw [e] at h; rw [e'] at n; rw [triesOf_cons key a l (n a (by simp)).1 hy]; clear e e' hy
    rcases y with _ | y
    · simp at h
    simp only [Option.bind_some, Option.elim_some] at h n ⊢
    split_ifs at h n ⊢ with c
    · rw [h]
    refine ih _ h (fun r hr => ⟨fun k => ?_, fun r' hr' => (n r (by simp [hr])).2 r' (by simp [hr'])⟩) nd.of_cons
    rcases List.mem_cons.1 k with k | k
    · cases (n r (by simp [hr])).2 a (by simp) k; exact (List.nodup_cons.1 nd).1 (asked_tries hr)
    · exact (n r (by simp [hr])).1 k
theorem op_tries (o : Open s) (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) {x} (hx : s.seen = some x)
    (n : s.piece = none) {E} (e : eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw rs (.seed C'))) x.2.2.1 C')) x.2.2.1 (List.finRange 64) []) =
      some (some E)) : wr g C' ld (OptionT.mk (call Op.tries)) s = some (some E.1, { s with piece := some (some E) }) := by
  refine wr_op o .tries ?_ rfl
  simp only [act, Nat.reduceLeDiff, if_false]
  generalize List.finRange 64 = l at e ⊢
  rw [eo_bind, eo_must g n, Option.bind_some, eo_bind, eo_starOf h hs hi, Option.bind_some, eo_bind, hx, eo_got, Option.bind_some, eo_bind,
    eo_dealOf h, Option.bind_some]
  refine (eo_bind g (up (base (.h (.pieceKey _ _ _)))) _).trans ((eo_bind g (triesOf C' (at' g (.pieceKey _ _ _)) _ l []) _).trans ?_)
  rw [e]; rfl
theorem eo_siOf (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) : eo g (siOf ld 0 s V) = some (at' g (.dealDraw rs (.opening V))) := by
  simp only [siOf, eo_bind, eo_starOf h hs hi, Option.bind_some, Nat.reduceLeDiff, if_false, eo_dealOf h]
theorem op_image (o : Open s) (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) {x} (hx : s.seen = some x)
    {E} (hE : s.piece = some (some E)) {ims} (n : s.image = none ∧ ims.length = (dealtBy ld).length) :
    let y := at' g (.image V ld (at' g (.dealDraw rs (.opening V)))); let r := (y.1, List.zipWith Wide.xor (images C' ld ims (Common.image x.2.2.2 E.2)) (List.ofFn y.2))
    wr g C' ld (OptionT.mk (call (Op.image V ims))) s = some (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (Common.image x.2.2.2 E.2), r) }) := by
  intro y r
  refine wr_op o (.image V ims) ?_ rfl
  simp only [act, eo_bind, eo_must g n, Option.bind_some, hx, hE, eo_got, Nat.reduceLeDiff, if_false, eo_siOf h hs hi, eo_up]; rfl
theorem op_take (o : Open s) (h : Has g s (ms i) σ rs) (hs : s.star = some ms) (hi : Honest i) (hk : s.kem (ms i) = some V₁) (hj : ¬ Honest j)
    {ct} (same : ∀ a y, Honest a → s.sent a i = some y → y.1 = ct → y.2.1 = G.W.kem.dec (G.W.kem.gen (at' g (.draw σ V₁ .kem))).2 ct) :
    wr g C' ld (OptionT.mk (call (Op.take i j V ct))) s = some (takeAt (reads g i) i σ V₁ V j ct, { s with taken := i :: s.taken }) := by
  refine wr_op o (.take i j V ct) ?_ rfl
  simp only [act, eo_bind, eo_starOf h hs hi, eo_kemOf h hk, Option.bind_some, eo_must g hj, eo_map]
  split
  · rename_i a e
    have := List.find?_some e; simp only [decide_eq_true_eq, Option.map_eq_some_iff] at this
    clear e; obtain ⟨ha, y, e, rfl⟩ := this
    simp only [pairOf, eo_bind, eo_got, e, Option.bind_some, Nat.reduceLeDiff, if_false, eo_pure, eo_up]
    rw [same a y ha e rfl]; rfl
  · rw [eo_up]; rfl
theorem op_showSi (o : Open s) (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) {ims r l} (e : s.image = some (V, ims, r))
    (n : s.si = none ∧ l ld = some r) : wr g C' ld (OptionT.mk (call (Op.showSi l))) s =
      some (at' g (.dealDraw rs (.opening V)), { s with si := some (at' g (.dealDraw rs (.opening V))), listed := some l }) :=
  wr_op o (.showSi l) (by simp only [act, eo_bind, e, eo_got, Option.bind_some, eo_must g n, eo_siOf h hs hi]; rfl) rfl
end Rime.BoundSessions.Keygen.Shell.On
