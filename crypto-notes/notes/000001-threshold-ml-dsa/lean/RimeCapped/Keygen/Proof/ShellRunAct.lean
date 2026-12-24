import RimeCapped.Keygen.Proof.ShellInvStep
import RimeCapped.Keygen.Proof.ShellRunOps
open Common Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shell.On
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
  · simp only [Hops.hash, read_zero, ask_zero, eo_up, Option.bind_some]; rfl
  · exact ⟨trivial, fun j => by have := h j; beta_reduce; split_ifs at this ⊢ <;> exact this, h'⟩
def pOf (g : (z : Ora T ⊕ Cell G) → Below T z) (y : G.W.kem.CT × Key × Dig) (a j : Party G) : Dig := at' g (.pair y.2.1 y.2.2 (number a) (number j) y.1)
theorem op_send (o : Open s) (h : Has g s (ms i) σ rs) (h' : Has g s (ms j) σ' rs') (hs : s.star = some ms) (hi : Honest i) (hj : Honest j)
    (hk : s.kem (ms j) = some V₁) {rest : List Key} (t : i < j ∧ s.sent i j = none ∧ j ∉ s.taken ∧ rest.length = (sent i j).length)
    {ek ct key z} (he : (G.W.kem.gen (at' g (.draw σ' V₁ .kem))).1 = ek) (hy : G.W.kem.enc ek (at' g (.draw σ V (.m (number j) ek))) = (ct, key))
    (hz : rest = z) :
    let p := pOf g (ct, key, V) i j; let x := hide z (at' g (.pad p))
    wr g C' ld (OptionT.mk (call (Op.send i j V rest))) s =
      some (((ct, x), at' g (.tag p x)), { s with sent := update s.sent i (update (s.sent i) j (some (ct, key, V))) }) := by
  intro p x
  subst he hz; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
  refine wr_op o (.send i j V rest) ?_ rfl
  simp only [act, eo_bind, eo_starOf h hs hi, eo_starOf h' hs hj, eo_kemOf h' hk, Option.bind_some, eo_must g t, Nat.reduceLeDiff,
    if_false, eo_drawOf h, pairOf, eo_got, update_self, eo_pure, eo_up, base, call, ev_ask, ev_ret]
  simp only [x, p, pOf, at']
theorem op_ids (o : Open s) (t : Honest i ∧ Honest j ∧ i < j) (hp : G.pairs) {y} (hy : s.sent i j = some y) {x} (hx : s.seen = some x) :
    wr g C' ld (OptionT.mk (call (Op.ids i j))) s = some (idOf (reads g i) (at' g (.pairKey (at' g (.give (pOf g y i j))))) x.2.2.1 i j, s) := by
  refine wr_op o (.ids i j) ?_ rfl
  simp only [act, eo_bind, eo_must g t, Option.bind_some, eo_map, hx, eo_got, bothF, eo_must g hp, Nat.reduceLeDiff, if_false, pairKeyOf,
    pairOf, hy, eo_up, eo_pure]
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
theorem tries_cons (o : (z : Ora T) → z.Ans) (key : Key) (C : PieceSet G) (a : Fin 64) (l : List (Fin 64)) (seen) {y x}
    (hy : G.draw (G.W.prf.use key (.piece (o (.h (.piece sid C a))))) = y) (hx : G.samples (G.W.prf.use key (.check (o (.h (.check sid C a))))) = x) :
    (Hop.eval o (pieceTries (T := T) key sid C (a :: l) seen).run = y.bind fun E => if G.check E x then some ((a, seen ++ [x]), E)
      else Hop.eval o (pieceTries (T := T) key sid C l (seen ++ [x])).run) ∧ asked o (pieceTries (T := T) key sid C (a :: l) seen).run =
      (y.elim [] fun E => (if G.check E x then [] else asked o (pieceTries (T := T) key sid C l (seen ++ [x])).run) ++ [.h (.check sid C a)]) ++
        [.h (.piece sid C a)] := by
  rw [pieceTries]
  simp only [eval_optionBind, eval_H, Option.bind_some, eval_need, asked_optionBind, Option.elim_some, asked_H, asked_need, List.append_nil,
    eval_ite, asked_ite, eval_optionPure, asked_optionPure, hy, hx, and_self]
theorem triesOf_cons (key : Key) (a : Fin 64) (l : List (Fin 64)) {used} (seen) (n : at' g (.piece sid C' a) ∉ used) {E x}
    (n' : at' g (.check sid C' a) ∉ at' g (.piece sid C' a) :: used)
    (hy : G.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) = some E) (hx : G.samples (G.W.prf.use key (.check (at' g (.check sid C' a)))) = x) :
    eo g (triesOf C' key sid (a :: l) used seen) = if G.check E x then some (some ((a, seen ++ [x]), E))
      else eo g (triesOf C' key sid l (at' g (.check sid C' a) :: at' g (.piece sid C' a) :: used) (seen ++ [x])) := by
  refine (eo_bind g (up (base (.h (.piece sid C' a)))) _).trans ((eo_bind g (must (at' g (.piece sid C' a) ∉ used)) _).trans ?_)
  rw [eo_must g n, Option.bind_some]
  show eo g (match G.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) with
    | none => pure none
    | some E => up (base (.h (.check sid C' a))) >>= fun lab' => must (lab' ∉ at' g (.piece sid C' a) :: used) >>= fun _ =>
      if G.check E (G.samples (G.W.prf.use key (.check lab'))) then pure (some ((a, seen ++ [G.samples (G.W.prf.use key (.check lab'))]), E))
      else triesOf C' key sid l (lab' :: at' g (.piece sid C' a) :: used) (seen ++ [G.samples (G.W.prf.use key (.check lab'))])) = _
  rw [hy]
  refine (eo_bind g (up (base (.h (.check sid C' a)))) _).trans
    ((eo_bind g (must (at' g (.check sid C' a) ∉ at' g (.piece sid C' a) :: used)) _).trans ?_)
  rw [eo_must g n', Option.bind_some]
  subst hx
  show eo g (if G.check E (G.samples (G.W.prf.use key (.check (at' g (.check sid C' a))))) then _ else _) = _
  split_ifs <;> rfl
/-- The inputs of the labels of a search, and the labels. -/
def labelAt (sid : Dig) (C : PieceSet G) : Fin 64 ⊕ Fin 64 → Point G | .inl r => .piece sid C r | .inr r => .check sid C r
def labelOf (g : (z : Ora T ⊕ Cell G) → Below T z) (sid : Dig) (C : PieceSet G) : Fin 64 ⊕ Fin 64 → Dig
  | .inl r => at' g (.piece sid C r) | .inr r => at' g (.check sid C r)
theorem asked_tries {o : (z : Ora T) → z.Ans} {key : Key} {C : PieceSet G} {l : List (Fin 64)} {seen r}
    (h : .h (labelAt sid C r) ∈ asked o (pieceTries (T := T) key sid C l seen).run) : r.elim id id ∈ l := by
  induction l generalizing seen with
  | nil => rw [pieceTries] at h; simp at h
  | cons b l ih =>
    rw [(tries_cons o key C b l seen rfl rfl).2] at h
    generalize G.draw _ = y at h
    rcases List.mem_append.1 h with k | k
    · rcases y with _ | y
      · simp at k
      rcases List.mem_append.1 k with k | k
      · split_ifs at k
        · simp at k
        · exact List.mem_cons_of_mem _ (ih k)
      · cases r <;> simp [labelAt] at k; simp [k]
    · cases r <;> simp [labelAt] at k; simp [k]
theorem eo_triesOf (key : Key) (l : List (Fin 64)) (used : List Dig) (seen) {E}
    (h : Hop.eval (reads g i) (pieceTries (T := T) key sid C' l seen).run = some E)
    (n : ∀ r, .h (labelAt sid C' r) ∈ asked (reads g i) (pieceTries (T := T) key sid C' l seen).run → labelOf g sid C' r ∉ used ∧
      ∀ r', .h (labelAt sid C' r') ∈ asked (reads g i) (pieceTries (T := T) key sid C' l seen).run →
        labelOf g sid C' r = labelOf g sid C' r' → r = r') (nd : l.Nodup) : eo g (triesOf C' key sid l used seen) = some (some E) := by
  induction l generalizing used seen with
  | nil => rw [pieceTries] at h; simp at h
  | cons a l ih =>
    obtain ⟨y, hy⟩ : ∃ y, G.draw (G.W.prf.use key (.piece (at' g (.piece sid C' a)))) = y := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, G.samples (G.W.prf.use key (.check (at' g (.check sid C' a)))) = x := ⟨_, rfl⟩
    obtain ⟨e, e'⟩ := tries_cons (reads g i) key C' a l seen hy hx
    rw [e] at h; rw [e'] at n; clear e e'
    rcases y with _ | y
    · simp at h
    simp only [Option.bind_some, Option.elim_some] at h n
    have a1 := n (.inl a) (by simp [labelAt])
    have a2 := n (.inr a) (by simp [labelAt])
    rw [triesOf_cons key a l seen a1.1 (fun k => (List.mem_cons.1 k).elim (fun k => nomatch a2.2 (.inl a) (by simp [labelAt]) k) a2.1) hy hx]
    split_ifs at h n ⊢ with c
    · rw [h]
    refine ih _ _ h (fun r hr => ⟨fun k => ?_, fun r' hr' => (n r (by simp [hr])).2 r' (by simp [hr'])⟩) nd.of_cons
    rcases List.mem_cons.1 k with k | k
    · cases (n r (by simp [hr])).2 (.inr a) (by simp [labelAt]) k; exact (List.nodup_cons.1 nd).1 (asked_tries hr)
    rcases List.mem_cons.1 k with k | k
    · cases (n r (by simp [hr])).2 (.inl a) (by simp [labelAt]) k; exact (List.nodup_cons.1 nd).1 (asked_tries hr)
    · exact (n r (by simp [hr])).1 k
theorem op_tries (o : Open s) (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) {x} (hx : s.seen = some x)
    (n : s.piece = none) {E} (e : eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw rs (.seed C'))) x.2.2.1 C')) x.2.2.1 (List.finRange 64) [] []) =
      some (some E)) : wr g C' ld (OptionT.mk (call Op.tries)) s = some (some E.1, { s with piece := some (some E) }) := by
  refine wr_op o .tries ?_ rfl
  simp only [act, Hops.seedOf, Nat.reduceLeDiff, if_false]
  generalize List.finRange 64 = l at e ⊢
  rw [eo_bind, eo_must g n, Option.bind_some, eo_bind, eo_starOf h hs hi, Option.bind_some, eo_bind, hx, eo_got, Option.bind_some, eo_bind,
    eo_dealOf h, Option.bind_some]
  refine (eo_bind g (up (base (.h (.pieceKey _ _ _)))) _).trans ((eo_bind g (triesOf C' (at' g (.pieceKey _ _ _)) _ l [] []) _).trans ?_)
  rw [e]; rfl
theorem eo_siOf (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) : eo g (siOf ld 0 s V) = some (at' g (.dealDraw rs (.opening V))) := by
  simp only [siOf, eo_bind, eo_starOf h hs hi, Option.bind_some, Nat.reduceLeDiff, if_false, eo_dealOf h]
theorem op_image (o : Open s) (h : Has g s (ms ld) σ rs) (hs : s.star = some ms) (hi : Honest ld) {x} (hx : s.seen = some x)
    {E} (hE : s.piece = some (some E)) {ims} (n : s.image = none ∧ ims.length = (dealtBy ld).length) :
    let y := at' g (.image V ld (at' g (.dealDraw rs (.opening V)))); let r := (y.1, List.zipWith Wide.xor (images C' ld ims (G.image x.2.2.2 E.2)) (List.ofFn y.2))
    wr g C' ld (OptionT.mk (call (Op.image V ims))) s = some (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (G.image x.2.2.2 E.2), r) }) := by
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
end RimeCapped.Keygen.Hops.Shell.On
