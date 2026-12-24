import Ml87.Glaze.Groups.Proof.Pool.SimFrameBoard
import Ml87.Glaze.Groups.Proof.Pool.SimAnswerSums
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimPoolIdeal` for keys on small groups.
/-! # The last hop: moves of the network and of cheaters on the session and on the board -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

theorem left_ideal (c x) (s : Left Γ ν) : left ν C Qa Qs k (.ideal c x) s =
    (lawWith (lowL C) (upper ν C Qa (.ideal c x) s.up) s.2.2.2).map fun r => (r.1.1, s.1, s.hash, r.1.2, r.2) := by
  simp only [left, under, calling, lawWith_map, mid, lawWith_call, top_mid, PMF.map_comp]; rfl
theorem owning_cheater {i} (hi : i ∈ C) (a : CoinSt Γ) (x : Run Γ) :
    owning C i a x = ((late Γ).own (· ∈ C) i x a.coins).map fun r => (r.1, { a with coins := r.2 }) := by
  cases x
  case vouch => exact if_pos (.inl hi)
  case passed id =>
    refine .trans ?_ (PMF.pure_map ..).symm
    simp only [owning, hi, if_true, Option.map_bind, comp_def]
  all_goals rfl
theorem left_call {c} (h : ∀ i ∈ c, i ∈ C) (x) (s : Left Γ ν) : left ν C Qa Qs k (.ideal c x) s =
    (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) c x (s.coin.coins, s.up.board)).map fun r =>
      (some r.1, s.1, s.hash, { s.up with board := r.2.2 }, { s.coin with coins := r.2.1 }, s.2.2.2.2) := by
  rw [left_ideal]
  simp only [upper]; rw [if_pos h]
  rcases x with x | x | x
  · refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lowL_net C x _)))).trans ?_
    simp only [ideal₂, PMF.map_comp]; rfl
  · rcases c with _ | i
    · refine (congrArg (PMF.map _) (lawWith_pure ..)).trans ((PMF.pure_map ..).trans (.symm ?_))
      exact PMF.pure_map _ (x.refuse, s.coin.coins, s.up.board)
    · refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lowL_own C i x _)))).trans ?_
      simp only [owning_cheater (h i rfl), ideal₂, Option.elim_some, PMF.map_comp]; rfl
  · simp only [posting, lawWith_map, lawWith_sample, ideal₂, PMF.map_comp]; rfl
theorem right_call {c} (h : ∀ i ∈ c, i ∈ C) (x) (t : Right Γ ν) : right ν C Qa Qs k (.ideal c x) t =
    (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) c x t.stand.ideal).bind fun r =>
      (lawWith (checkHost Qa Qs) (naming t.st { t.stand with ideal := r.2 } x) t.2).map fun y =>
        (some r.1, (t.log, t.st, { t.stand with ideal := r.2 }), y.2) := by
  simp only [right, under, standing]
  rw [if_pos h]
  simp only [lawWith_seq, law_call, PMF.bind_map, PMF.map_bind, Function.comp, lawWith_pure, PMF.pure_map]; rfl

/-! ## The board -/
theorem grows_or {α β : Type} (f : α → Option β) (P : α → Prop) [DecidablePred P] (v : α → Option β) :
    Grows (V := fun _ => β) f fun r => if P r then (f r).or (v r) else f r := fun r w e => by simp [e]
theorem grows_put {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (v) : Grows (V := fun _ => β) f (update f a ((f a).or v)) := fun r w e => by
  by_cases c : r = a
  · subst c; simp [e]
  · rwa [update_of_ne c]
theorem Rel.bind (h : Rel C k s t) {bound keyed} (g : Grows (V := fun _ => _) s.up.board.bound bound) (g' : Grows (V := fun _ => _) s.up.board.keyed keyed) :
    Rel C k (s.1, s.hash, { s.up with board := { s.up.board with bound, keyed } }, s.2.2.2)
      ((t.log, t.st, { t.stand with ideal := (t.stand.ideal.1, { s.up.board with bound, keyed }) }), t.2) :=
  h.board _ g g' subset_rfl ⟨fun r x y e c => let ⟨c, f, a, b⟩ := h.seats.board.blocks r x y e c; ⟨c, f, g _ _ a, b⟩,
    fun r x e c => let ⟨c, f, a, b⟩ := h.seats.board.keys r x e c; ⟨c, f, g' _ _ a, b⟩⟩ fun _ _ _ _ _ _ _ _ _ e => e
theorem shown_proves {y : Sheet} {v : Leaf} {z z' : FullClaim Γ} (e : z.shown = z'.shown) {r} (h : y.Proves v z' r) : y.Proves v z r := by
  obtain ⟨n, ct, c, w, lam, Υ, u, o, link, size⟩ := z
  obtain ⟨n', ct', c', w', lam', Υ', u', o', link', size'⟩ := z'
  simp only [FullClaim.shown, Shown.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e₁, e₂, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  simpa only [Sheet.Proves, Entry.Proves, Entry.InRange, Entry.score, Entry.top, Entry.shell, e₁, e₂] using h
/-- A statement is noted on a node that the caller bound, or on one that no party bound. -/
theorem Rel.note (h : Rel C k s t) {c r} {z : FullClaim Γ} {radius} (hc : ∀ i ∈ c, i ∈ C)
    (ok : (∃ x y, s.up.board.bound r = some (some (c, y)) ∧ y.Proves x z radius) ∨ r.2.1 ∉ C ∧ ∀ i y, s.up.board.bound r ≠ some (some (some i, y))) :
    let b := { s.up.board with proved := update s.up.board.proved (r, z.shown) (some radius) }
    Rel C k (s.1, s.hash, { s.up with board := b }, s.2.2.2) ((t.log, t.st, { t.stand with ideal := (t.stand.ideal.1, b) }), t.2) := by
  refine h.board _ (fun _ _ e => e) (fun _ _ e => e) subset_rfl ⟨fun r' x y a bad => ?_, h.seats.board.keys⟩ fun l id p hp one n d hd x ne => ?_
  · by_cases q : (r', x) = (r, z.shown)
    · cases q
      obtain rfl : radius = y := by simpa using a
      obtain ⟨v, e, he, ok⟩ := ok.resolve_right fun e => e.1 bad
      exact ⟨c, e, he, fun z' q => ⟨v, shown_proves q ok⟩⟩
    · exact h.seats.board.blocks r' x y ((update_of_ne q ..).symm.trans a) bad
  · by_cases q : ((id, l, n, d), x) = (r, z.shown)
    · cases q
      obtain ⟨y, hy⟩ := ((h.seats.sat l id p hp).own one).2 n d hd
      obtain ⟨_, _, e, -⟩ := ok.resolve_right fun e => e.2 _ _ hy
      obtain rfl : c = some l := by simp_all
      exact absurd (hc l rfl) (h.seats.sat l id p hp).honest.1
    · exact (update_of_ne q ..).symm.trans_ne ne
theorem board_keeps (h : Rel C k s t) {c} (hc : ∀ i ∈ c, i ∈ C) (x) : ∀ r ∈ (board (fun _ => ν) (· ∈ C) c x s.up.board).support,
    Rel C k (s.1, s.hash, { s.up with board := r.2 }, s.2.2.2) ((t.log, t.st, { t.stand with ideal := (t.stand.ideal.1, r.2) }), t.2) := by
  have still := h.bind (fun _ _ e => e) fun _ _ e => e
  intro r hr
  cases x
  case commit =>
    cases c
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact still
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h.bind (grows_or _ _ _) (grows_put _ _ _)
  case bind =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs
    exacts [h.bind (grows_or _ _ _) (grows_put _ _ _), still]
  case accept => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h.bind (grows_or _ _ _) (grows_put _ _ _)
  case verify | verifyKey => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact still
  case prove node z radius mine =>
    have no : ¬ ∃ i ∈ c, i ∉ C := fun ⟨i, a, b⟩ => b (hc i a)
    simp only [board, if_neg no] at hr
    split at hr
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hw
      simpa only [reduceCtorEq, if_false] using h.note hc (.inl ‹_›)
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      by_cases ok : c = none ∧ node.2.1 ∉ C ∧ ∀ i y, s.up.board.bound node ≠ some (some (some i, y))
      · simpa only [if_pos ok, reduceCtorEq, if_false] using h.note hc (.inr ok.2)
      · simpa only [if_neg ok, if_true] using still
  case proveKey key z =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split_ifs with ok
    swap; · exact still
    refine h.board _ (fun _ _ e => e) (fun _ _ e => e) (Set.subset_insert ..) ⟨h.seats.board.blocks, fun r x e bad => ?_⟩ fun _ _ _ _ _ _ _ _ _ e => e
    rcases e with e | e
    · cases e; exact ⟨c, ok.resolve_right fun e => e.2.1 bad⟩
    · exact h.seats.board.keys r x e bad

/-! ## The session -/
/-- The two sessions agree in all that honest members did. -/
structure Same (C : Finset (Party Γ.ρ)) (c c' : Late Γ) : Prop where
  (set : c'.set = c.set := by rfl) (order : c'.order = c.order := by rfl) (last : c'.last = c.last := by rfl)
  (taken : ∀ i ∉ C, i ∈ c'.taken ↔ i ∈ c.taken := by exact fun _ _ => .rfl) (sealed : ∀ i ∉ C, i ∈ c'.sealed ↔ i ∈ c.sealed := by exact fun _ _ => .rfl)
  (vouched : ∀ i ∉ C, c'.vouched i = c.vouched i := by exact fun _ _ => rfl) (opened : ∀ i ∉ C, c'.opened i = c.opened i := by exact fun _ _ => rfl)
theorem Same.kept {c c' : Late Γ} (a : Same C c c') (shares : ∀ w ∈ c.shares, w ∈ c'.shares) (i) (hi : i ∉ C) : Kept i c c' :=
  ⟨a.set, a.order, (a.taken i hi).2, a.sealed i hi, a.vouched i hi, shares⟩
/-- A session changes in what honest members do not read. -/
theorem Rel.change (h : Rel C k s t) {id} (f : Late Γ → Late Γ)
    (same : ∀ c ∈ s.coin.coins id, Same C c (f c) ∧ (f c).shares = c.shares ∧ (s.up.lists id ≠ none → (f c).due = c.due)) :
    let z := update s.coin.coins id ((s.coin.coins id).map f)
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }), t.2) := by
  have S := h.seats
  refine h.coins _ (fun id' c hc => ?_) (fun id' c' hc' => ?_) fun id' c' hc' i hi => ?_ <;> by_cases e : id' = id
  · subst e
    obtain ⟨a₁, a₂, a₃⟩ := same c hc
    exact ⟨f c, by simp [Option.mem_def.1 hc], a₂, a₃, a₁.kept fun _ e => a₂ ▸ e⟩
  · exact ⟨c, (update_of_ne e ..).trans hc, rfl, fun _ => rfl, fun _ _ => .refl ..⟩
  · subst e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (show (s.coin.coins id').map f = some c' from (update_self id' _ s.coin.coins).symm.trans hc')
    obtain ⟨a, a₂, a₃⟩ := same c hc
    obtain ⟨b₁, b₂, b₃⟩ := S.taken id' c hc
    refine ⟨by rw [a.set, a.order, a.last]; exact b₁, fun i hi e => by rw [a.taken i hi, a.sealed i hi, a.vouched i hi]; exact b₂ i hi e, fun w hw => ?_⟩
    obtain ⟨v, hv, due, hd, all, sum⟩ := b₃ w (a₂ ▸ hw)
    rw [a.last, a.vouched _ b₁.2.2.2, a₃ (S.listed hc all), a.set, a.order]
    exact ⟨v, hv, due, hd, fun l hl => (a.vouched l (mem_sdiff.1 hl).2).trans (all l hl), sum⟩
  · exact S.taken id' c' ((update_of_ne e ..).symm.trans hc')
  · subst e
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (show (s.coin.coins id').map f = some c' from (update_self id' _ s.coin.coins).symm.trans hc')
    rw [(same c hc).1.opened i hi]; exact S.opened id' c hc i hi
  · exact S.opened id' c' ((update_of_ne e ..).symm.trans hc') i hi
theorem Rel.still (h : Rel C k s t) : Rel C k s ((t.log, t.st, { t.stand with ideal := (s.coin.coins, t.stand.ideal.2) }), t.2) := by
  rw [show s.coin.coins = t.stand.ideal.1 from (congrArg Prod.fst h.tables.ideal).symm]; exact h
theorem own_keeps (h : Rel C k s t) {i} (hi : i ∈ C) (x) : ∀ r ∈ ((late Γ).own (· ∈ C) i x s.coin.coins).support,
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := r.2 }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := (r.2, t.stand.ideal.2) }), t.2) := by
  have ne {l} (hl : l ∉ C) : l ≠ i := fun e => hl (e ▸ hi)
  intro r hr
  cases x <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  case take id S B =>
    rcases hp : s.coin.coins id with _ | p
    · exact h.still
    dsimp only [Option.elim_some]
    split_ifs
    swap; · exact h.still
    have := h.change (id := id) (fun p => { p with taken := insert i p.taken }) fun c _ => ⟨{ taken l hl := by simp [ne hl] }, rfl, fun _ => rfl⟩
    rwa [hp] at this
  case passed => exact h.still
  all_goals refine h.change _ fun c _ => ?_
  all_goals split_ifs
  all_goals refine ⟨?_, rfl, fun _ => rfl⟩
  exacts [{ sealed l hl := by simp [ne hl] }, {}, { opened l hl := update_of_ne (ne hl) .. }, {}, { vouched l hl := update_of_ne (ne hl) .. }, {}]
/-- The simulator names the shares of the links. -/
theorem law_naming {st} {g : Stand Γ} {γ : Game₁ Γ} {id named c u v q} (hc : g.ideal.1 id = some c) (hu : c.shares = some u) (hv : c.vouched c.last = some v)
    (hq : γ.1.shared id = some q) (tossed : q.tossed ≠ none) : lawWith (checkHost Qa Qs) (naming st g (.inl (.finish id named))) γ =
      .pure ((), { γ.1 with shared := update γ.1.shared id (some { q with links := q.links.or (some fun n l =>
        linkOf v.lam (u l n + padsOf st id l n).1 (u l n + padsOf st id l n).2) }) }, γ.2) := by
  simp only [naming, hc, hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, lawWith_map, move, lawWith_call]
  rw [check_ideal _ _ (by simp)]
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, if_pos tossed, lawWith_map, lawWith_pure, PMF.pure_map]
/-- A call to finish that deals nothing names nothing new. -/
theorem Rel.named (h : Rel C k s t) (id named) {b} :
    lawWith (checkHost Qa Qs) (naming t.st { t.stand with ideal := (s.coin.coins, b) } (.inl (.finish id named))) t.2 = .pure ((), t.2) := by
  rcases hc : s.coin.coins id with _ | c
  · simp only [naming, hc, Option.bind_eq_bind, Option.bind_none, Option.elim_none, lawWith_pure]
  rcases hu : c.shares with _ | u
  · simp only [naming, hc, hu, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none, lawWith_pure]
  obtain ⟨v, hv, -, -, all, -⟩ := (h.seats.taken id c hc).2.2 u hu
  obtain ⟨q, c', hq, hc', P, -, tossed⟩ := h.listed (h.seats.listed hc all)
  obtain rfl := Option.mem_unique hc hc'
  obtain ⟨w, hw, -⟩ := P.links.2 u hu
  rw [law_naming hc hu hv hq tossed, Option.mem_def.1 hw, Option.some_or, ← Option.mem_def.1 hw, ← show t.2.1.shared id = _ from hq, update_eq_self]
theorem mem_each {α : Type} {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (m : v ∈ (each n p).support) (i) : v i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ] at m
    obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨w, hw, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact Fin.cases ha (ih hw) i
/-- The values at the pass fit the links. -/
theorem values_link {c : Late Γ} {v x} (hx : x ∈ (c.values v).support) {g} (hg : g < c.order.quartets) : linkOf v.lam (x g).1 (x g).2 = v.links.getD g 0 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_each hy ⟨g, hg⟩)
  simp only [padWith, dif_pos hg, ← e, linkOf, zero_add, sub_add_cancel]
theorem dealt_sum {c : Late Γ} (last : c.last ∈ c.set \ C) (due named x g) : ∑ l ∈ c.set \ C, c.dealt (· ∈ C) due named x l g = x g - due g := by
  have e : (c.set \ C).erase c.last = {l ∈ c.set.erase c.last | l ∉ C} := by ext l; simp [and_assoc]
  rw [← add_sum_erase _ _ last, sum_congr (f := fun l => c.dealt (· ∈ C) due named x l g) (g := fun l => named l g) rfl
    fun l hl => if_neg (ne_of_mem_erase hl), Late.dealt, if_pos rfl, e]
  convert sub_add_cancel ..
/-- The pass: shares are dealt, and the check gets the shares of the links. -/
theorem Rel.finish (h : Rel C k s t) {id c due v q} (named) (hc : s.coin.coins id = some c) (hd : c.due = some due) (new : c.shares = none)
    (all : ∀ l ∈ c.set \ C, c.vouched l = some v) (hq : t.cfg.shared id = some q) {x} (hx : x ∈ (c.values v).support) :
    let u := c.dealt (· ∈ C) due named x; let z := update s.coin.coins id (some { c with shares := some u })
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := z }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := (z, t.stand.ideal.2) }),
      { t.cfg with shared := update t.cfg.shared id (some { q with links := q.links.or (some fun n l =>
        linkOf v.lam (u l n + padsOf t.st id l n).1 (u l n + padsOf t.st id l n).2) }) }, t.table) := by
  intro u z
  have S := h.seats
  refine h.session z _ (fun id' c' hc' => ?_) (fun id' c' hc' => ?_) (fun id' c' hc' => ?_) (h.pools.put hq rfl rfl (fun c' hc' P => ?_)
    fun id' e q c hc P => ⟨c, (update_of_ne e ..).trans hc, P.session z _ rfl rfl rfl fun _ => rfl⟩)
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hc hc'
      exact ⟨_, update_self .., Same.kept {} (by simp [new])⟩
    · exact ⟨c', (update_of_ne e ..).trans hc', fun _ _ => .refl ..⟩
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hc' (update_self ..)
      refine ⟨(S.taken _ c hc).1, (S.taken _ c hc).2.1, ?_⟩
      rintro _ ⟨⟩
      exact ⟨v, all _ (S.last hc), due, hd, all, fun g hg => by rw [← linkOf_sum, dealt_sum (S.last hc), linkOf_sub, values_link hx hg]⟩
    · exact S.taken id' c' ((update_of_ne e ..).symm.trans hc')
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hc' (update_self ..); exact S.opened _ c hc
    · exact S.opened id' c' ((update_of_ne e ..).symm.trans hc')
  obtain rfl := Option.mem_unique hc hc'
  refine ⟨_, update_self .., { P with links := ⟨nofun, ?_⟩ }⟩
  rintro _ ⟨⟩
  refine ⟨_, by rw [P.links.1 new]; rfl, fun l p hp g => ?_⟩
  have A := S.sat l id p hp
  obtain ⟨p', hp', four, rfl⟩ := S.vouched hc A.honest.1 (all l (mem_sdiff.2 ⟨(A.session hc).1 ▸ A.honest.2.1, A.honest.1⟩))
  obtain rfl := Option.mem_unique hp hp'
  have pads : padsOf t.st id l = padsAt C s.key.hidden l id p := by simp only [padsOf, h.parties.stand l A.honest.1, hp']; rfl
  rw [linkOf_add, pads, (A.linked (by omega)).2.2.2 g]; rfl
theorem net_keeps (h : Rel C k s t) (x) : ∀ r ∈ ((late Γ).net (· ∈ C) x s.coin.coins).support, ∃ γ,
    lawWith (checkHost Qa Qs) (naming t.st { t.stand with ideal := (r.2, t.stand.ideal.2) } (.inl x)) t.2 = .pure ((), γ) ∧
    Rel C k (s.1, s.hash, s.up, { s.coin with coins := r.2 }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := (r.2, t.stand.ideal.2) }), γ) := by
  have S := h.seats
  intro r hr
  cases x
  case finish id named =>
    have old : r = ((), s.coin.coins) → ∃ γ, lawWith (checkHost Qa Qs) (naming t.st { t.stand with ideal := (r.2, t.stand.ideal.2) } (.inl (.finish id named))) t.2 =
        .pure ((), γ) ∧ Rel C k (s.1, s.hash, s.up, { s.coin with coins := r.2 }, s.2.2.2.2)
          ((t.log, t.st, { t.stand with ideal := (r.2, t.stand.ideal.2) }), γ) := by rintro rfl; exact ⟨_, h.named .., h.still⟩
    rcases hc : s.coin.coins id with _ | c
    · simp only [hc, Option.bind_eq_bind, Option.bind_none, Option.elim_none] at hr; exact old ((PMF.mem_support_pure_iff ..).1 hr)
    rcases hd : c.due with _ | due
    · simp only [hc, hd, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none] at hr; exact old ((PMF.mem_support_pure_iff ..).1 hr)
    rcases hv : c.vouched c.last with _ | v
    · simp only [hc, hd, hv, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none] at hr; exact old ((PMF.mem_support_pure_iff ..).1 hr)
    simp only [hc, hd, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some] at hr
    split_ifs at hr with ok
    swap; · exact old ((PMF.mem_support_pure_iff ..).1 hr)
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have all (l) (hl : l ∈ c.set \ C) := ok.2 l (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2
    obtain ⟨q, -, hq, -, -, -, tossed⟩ := h.listed (S.listed hc all)
    exact ⟨_, law_naming (update_self ..) rfl hv hq tossed, hd ▸ h.finish named hc hd ok.1 all hq hx⟩
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  all_goals refine ⟨t.2, rfl, ?_⟩
  case make id T B last =>
    dsimp only
    split_ifs with ok
    swap; · exact h.still
    refine h.coins _ (fun id' c hc => ⟨c, ?_, rfl, fun _ => rfl, fun _ _ => .refl ..⟩) (fun id' c hc => ?_) fun id' c hc i hi => ?_
    · exact (update_of_ne (by rintro rfl; cases ok.1.symm.trans hc) ..).trans hc
    all_goals by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique hc (update_self ..); exact ⟨ok.2, by simp, by simp⟩
    · exact S.taken id' c ((update_of_ne e ..).symm.trans hc)
    · subst e; obtain rfl := Option.mem_unique hc (update_self ..)
      rcases hp : s.up.seats i id' with _ | p
      · rw [(S.cells i id').2.2, hp]; rfl
      · obtain ⟨c, hc, -⟩ := (S.sat i id' p hp).coins
        cases ok.1.symm.trans hc
    · exact S.opened id' c ((update_of_ne e ..).symm.trans hc) i hi
  case admit => exact h.change _ fun c _ => ⟨{}, rfl, fun _ => rfl⟩
  case look => exact h.still
  case name id due =>
    refine h.change _ fun c hc => ?_
    split_ifs with free
    · obtain ⟨l, hl, hC, free⟩ := free
      exact ⟨{}, rfl, fun e => (e (S.no_list hc hl hC fun p hp => not_le.1 fun two => free (((S.sat l id p hp).session hc).2.2.2.1.2 two))).elim⟩
    · exact ⟨{}, rfl, fun _ => rfl⟩
theorem follows_ideal (c x) : Follows ν C Qa Qs k (.ideal c x) := fun s t h => by
  by_cases hc : ∀ i ∈ c, i ∈ C
  swap
  · rw [left_ideal]
    simp only [right, under, standing, upper]
    rw [if_neg hc, if_neg hc, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [left_call hc, right_call hc, ← PMF.bind_pure_comp, h.tables.ideal]
  refine Coupled.bind' (coupled_support (Coupled.refl _) (Rel' := fun a b => a ∈ PMF.support _ ∧ a = b) fun _ ha _ e => ⟨ha, e⟩) ?_
  rintro r _ ⟨hr, rfl⟩
  have e₁ : s.coin.coins = t.stand.ideal.1 := (congrArg Prod.fst h.tables.ideal).symm
  have e₂ : s.up.board = t.stand.ideal.2 := (congrArg Prod.snd h.tables.ideal).symm
  suffices ∃ γ, lawWith (checkHost Qa Qs) (naming t.st { t.stand with ideal := r.2 } x) t.2 = .pure ((), γ) ∧ Rel C k
      (s.1, s.hash, { s.up with board := r.2.2 }, { s.coin with coins := r.2.1 }, s.2.2.2.2) ((t.log, t.st, { t.stand with ideal := r.2 }), γ) by
    obtain ⟨γ, e, R⟩ := this
    rw [e, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, R⟩)
  rcases x with x | x | x
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := net_keeps (Qa := Qa) (Qs := Qs) h x y hy
    rwa [← e₂] at this
  · rcases c with _ | i
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨t.2, rfl, by have := h.still; rwa [← e₂] at this⟩
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨t.2, rfl, by have := own_keeps h (hc i rfl) x y hy; rwa [← e₂] at this⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨t.2, rfl, by have := board_keeps h hc x y hy; rwa [← e₁] at this⟩
theorem onIdeal : OnIdeal := fun Γ ν C Qa Qs k x _ _ hx => by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  exacts [(by cases hx), (by cases hx), (by cases hx), follows_ideal c x]

end Glaze.Game.Joined.Hybrid
