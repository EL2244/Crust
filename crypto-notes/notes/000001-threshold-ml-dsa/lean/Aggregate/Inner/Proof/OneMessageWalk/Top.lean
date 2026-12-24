import Aggregate.Inner.Proof.WalkGame.Top
import Aggregate.Inner.Statement.OneMessageWalk
open Compressed

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageWalk

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame

variable {T : Sorts} {U Y S : Type} {c : Reading T U Y S} {G : Game T} {N : Nums}
  {D : DB (Cell T) T.Val}

theorem msgList_view {κ : ℚ} {ch : Chain T} : msgList ((game c κ G).view D ch) = [] :=
  dif_neg fun ⟨_, _, _, _, h⟩ => by cases h

theorem lost_before {κ : ℚ} {ch : Chain T} : (game c κ G).before ((game c κ G).view D ch) ↔
    Doomed (ENNReal.ofReal κ) (c.good ch.start) (((c.q ch.start []).walk
      (c.rows ch.start ((game c κ G).words D ch)) (c.past ch (ch.vals D))).iop.tree
        (c.rows ch.start ((game c κ G).words D ch))) := by
  show c.Lost κ _ (c.left _) ↔ _
  rw [Reading.left, msgList_view]
  rfl

theorem lost_after {κ : ℚ} (ch : Chain T) (u : T.Val) :
    (game c κ G).after ((game c κ G).view D ch) u ↔
    Doomed (ENNReal.ofReal κ) (c.good ch.start) ((((c.q ch.start []).walk
      (c.rows ch.start ((game c κ G).words D ch)) (c.past ch (ch.vals D))).step
        (c.rows ch.start ((game c κ G).words D ch)) (c.stream u) (c.items (lastMsg ch))).iop.tree
        (c.rows ch.start ((game c κ G).words D ch))) := by
  show c.Lost κ _ ((c.left _).step _ _ _) ↔ _
  rw [Reading.left, msgList_view]
  rfl

theorem ext_view {κ : ℚ} (st : Start T) : (game c κ G).ext ((game c κ G).view D (.first st)) ↔
    c.found st (c.rows st ((game c κ G).words D (.first st)) 0)
      (c.rows st ((game c κ G).words D (.first st)) 1) [] := by
  show c.found _ _ _ (msgList _) ↔ _
  rw [msgList_view]
  rfl

theorem rows_com {κ : ℚ} (hst : ¬ (game c κ G).system.ST D) {st : Start T} (ha : c.admits st)
    {com : Pos → T.Ws} (hc : (game c κ G).ComIs D st com) :
    c.rows st ((game c κ G).words D (.first st)) 0 = c.rows st (fun p => {com p}) 0 :=
  c.rows_congr fun p x hp => (Game.words_unique hst _ p).eq_singleton_of_mem
    ((hc ha).2 p ⟨ha, [], x, hp⟩)

variable [Fintype Y] [Nonempty Y]

theorem code_fit (ok : Ok c G N) {st : Start T} {ρ ρ' : List T.Txt}
    (h : (game c N.κ G).Fit st ρ) (h' : (game c N.κ G).Fit st ρ') (he : G.code ρ = G.code ρ') :
    ρ = ρ' := by
  by_cases ha : c.admits st
  · exact (ok st ha).2.2.2.2.2.1 ρ ρ' (h.2.1.trans (if_pos ha).le) (h'.2.1.trans (if_pos ha).le) he
  · have := h.1.trans (h.2.1.trans (if_neg ha).le)
    omega

theorem doom_keeps (ok : Ok c G N) {ch : Chain T} {k : T.CV} {m : T.Msg} {u : T.Val}
    (hr : (game c N.κ G).Ready D (.next ch k m)) (hu : D ch.last = some u)
    (ha : (game c N.κ G).after ((game c N.κ G).view D ch) u) :
    (game c N.κ G).before ((game c N.κ G).view D (.next ch k m)) := by
  obtain ⟨h0, -, -, -, -, -, -, ho, ht, -⟩ := ok ch.start hr.2.1.1
  set ws := c.rows ch.start ((game c N.κ G).words D ch)
  set ws' := c.rows ch.start ((game c N.κ G).words D (.next ch k m))
  set tr := c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] with htr
  have hlen : tr.length = ch.round + 1 := by
    rw [htr, List.length_append, Reading.length_past hr.1.1]
    rfl
  have hagree : ∀ j, Before (c.trees ch.start) (0 + tr.length) j → ws' j = ws j := by
    rintro j ⟨t, ht', hlt⟩
    refine c.rows_congr fun p x hp => words_next ?_
    obtain ⟨t', ht'', hround, -⟩ := locate_tree hp
    obtain rfl := Option.some.inj (ht''.symm.trans ht')
    omega
  obtain ⟨h1, n', h2, h3⟩ := walk_before tr _ 2 0 (by simp [htr]) ho ht
    (fun j hj => let ⟨t, ht', hz⟩ := h0 j hj; ⟨t, ht', by omega⟩) hagree
  have ha' := (lost_after ch u).1 ha
  rw [lost_before]
  show Doomed _ (c.good ch.start) (((c.q ch.start []).walk ws'
    (c.past (.next ch k m) ((Chain.next ch k m).vals D))).iop.tree ws')
  rw [Reading.past_next hu, ← htr, h1, Local.tree_congr _ n' _ ws' h2 fun j hj => hagree j (h3 j hj), htr,
    walk_append]
  exact ha'

theorem doom_refuses (ok : Ok c G N) (hst : ¬ (game c N.κ G).system.ST D) {r : Run T} {u : T.Val}
    (hr : (game c N.κ G).Ready D r.chain) (hl : (game c N.κ G).Named D r.chain.start r.named)
    (ho : ∀ p ws, r.opened p = some ws → ws ∈ (game c N.κ G).words D r.chain p)
    (ha : (game c N.κ G).after ((game c N.κ G).view D r.chain) u) :
    ¬ (game c N.κ G).accepts r (r.chain.vals D) u := by
  rintro ⟨m, out, hend, hgood, hplaces⟩
  have hn : r.named.headD [] = [] := by rw [List.length_eq_zero_iff.1 hl.1]; rfl
  rw [hn] at hend hplaces
  have hf := (ok r.chain.start hr.2.1.1).2.2.2.2.2.2.1
  set ws' := c.rows r.chain.start ((game c N.κ G).words D r.chain)
  have hloc := (Local.walk_local (ws' := ws') m _ _ fun a hmem => by
    obtain ⟨p, hp, hne⟩ := hplaces a hmem
    obtain ⟨row, hrow⟩ := Option.ne_none_iff_exists'.1 hne
    rw [c.rows_eq (w := fun p => {w | r.opened p = some w})
      (fun p _ h _ h' => Option.some.inj (h.symm.trans h')) hp hrow]
    exact c.rows_eq (Game.words_unique hst _) hp (ho p row hrow)).2.2
  have hd : Doomed (ENNReal.ofReal N.κ) (c.good r.chain.start)
      (((c.q r.chain.start []).walk ws' (c.past r.chain (r.chain.vals D) ++
        [(c.items (lastMsg r.chain), c.stream u)])).iop.tree ws') := by
    rw [walk_append]
    exact (lost_after r.chain u).1 ha
  exact ((open_walk U Y T.Ws S _ ws' m (fair_walk ws' _ _ hf)).2.2 _ _ hd).2 out
    (hloc.trans hend) hgood

theorem doom_line [Fintype T.Val] (hκ : 0 ≤ N.κ)
    (hy : ∀ y, chance {u | c.stream u = y} = 1 / Fintype.card Y) (ok : Ok c G N) {ch : Chain T}
    (hr : (game c N.κ G).Ready D ch) (hb : (game c N.κ G).before ((game c N.κ G).view D ch)) :
    chance {u | ¬ (game c N.κ G).after ((game c N.κ G).view D ch) u} ≤ N.κ := by
  set v := (game c N.κ G).view D ch
  have hf : (c.left v).Fair := by
    rw [Reading.left, msgList_view]
    exact fair_walk _ _ _ (ok ch.start hr.2.1.1).2.2.2.2.2.2.1
  have h1 := ((open_walk U Y T.Ws S _ _ (c.items (lastMsg ch)) hf).2.2 _ _ hb).1
  rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)] at h1
  set B := {y | ¬ Doomed (ENNReal.ofReal N.κ) (c.good v.chain.start)
    (((c.left v).step (c.rows v.chain.start v.words) y (c.items (lastMsg ch))).iop.tree
      (c.rows v.chain.start v.words))}
  have h2 := chance_le_of_encard (I := B) (n := B.ncard) (Set.toFinite B).cast_ncard_eq.ge
    (fun y => {u | c.stream u = y}) (B := {u | c.stream u ∈ B}) (p := 1 / Fintype.card Y)
    (by positivity) (fun u hu => ⟨_, hu, rfl⟩) fun y => (hy y).le
  rw [mul_one_div] at h2
  exact h2.trans (by exact_mod_cast h1)

theorem wide_rules : WideRulesStmt := by
  intro T U Y S _ _ _ c G N hκ ⟨hd, hc, hy, hk⟩ ok
  refine ⟨hd, hc, fun st ρ ρ' => code_fit ok, fun st p lab l hs => ?_, ⟨fun ch => ?_, hk⟩,
    fun ch hr => ⟨?_, fun pre hp => ?_⟩, fun ch hr => ⟨?_, fun _ => Nat.zero_le _, fun h => absurd hr.1 h⟩,
    fun st p hp => ?_, fun D st hst hr hx => ?_,
    fun D ch k m u _ hr hu ha => doom_keeps ok hr hu ha,
    fun D r u hst hr hl ho ha => doom_refuses ok hst hr hl ho ha,
    fun D ch _ hr hb _ => doom_line hκ hy ok hr hb, fun _ => ⟨hκ, fun _ => le_rfl⟩,
    fun D st com l hst hr hcom hl hx => ?_⟩
  · by_cases ha : c.admits st
    · obtain ⟨t, ht, h⟩ := label_of_shape ((if_pos ha).symm.trans hs)
      have := (ok st ha).2.2.2.2.1 t ht
      rcases h with rfl | rfl
      exacts [this.1, this.2]
    · cases (if_neg ha).symm.trans hs
  · by_cases ha : c.admits ch.start
    · refine le_trans (le_of_eq (congrArg List.length (if_pos ha))) ?_
      exact (List.length_take_le _ _).trans ((ok _ ha).2.2.2.1 _)
    · exact le_trans (le_of_eq (congrArg List.length (if_neg ha))) (Nat.zero_le _)
  · exact le_trans hr.2 (ok _ hr.1).2.1
  · have hs := Chain.start_of_mem_prefixes hp
    exact ⟨hs ▸ hr.1, hs ▸ lt_of_le_of_lt (Chain.round_le_of_mem_prefixes hp) hr.2⟩
  · have e : {p | (game c N.κ G).shape ch.start p ≠ none} =
        {p | shapeAt c.hw (c.trees ch.start) p ≠ none} :=
      Set.ext fun p => by simp [game, Reading.game, hr.1]
    rw [e]
    exact (encard_shape _ _).trans (by exact_mod_cast (ok _ hr.1).2.2.1)
  · obtain ⟨ha, rest, x, hp⟩ := hp
    obtain ⟨t, ht, hr, -⟩ := locate_tree hp
    obtain ⟨t', ht', hz⟩ := (ok st ha).1 0 Nat.two_pos
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    omega
  · obtain ⟨com, hcom⟩ := hr.2.2.2
    have ha : c.admits st := hr.2.1.1
    rw [lost_before]
    exact (ok st ha).2.2.2.2.2.2.2.2.2.2 _ ((rows_com hst ha hcom).symm ▸ (hcom ha).1)
      fun h => hx ((ext_view st).2 h)
  · have ha : c.admits st := hr.2.1.1
    have h := (ok st ha).2.2.2.2.2.2.2.2.2.1 _ _ ((ext_view st).1 hx)
    show c.holds st (c.rows st (fun p => {com p}) 0) (l.headD [])
    rw [← rows_com hst ha hcom, List.length_eq_zero_iff.1 hl.1]
    exact h

end Aggregate.Iop.OneMessageWalk
