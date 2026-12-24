import Aggregate.Inner.Proof.WalkGame.Top
import Aggregate.Unregistered.Proof.Games.Fold
import Aggregate.Unregistered.Statement.Games.Walk
open Compressed

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK ViewK RunK RulesK)

namespace Aggregate.Iop.WalkGame.Any

open Aggregate.Iop.Oracle

variable {T : Sorts} {U Y S : Type}

namespace Reading
variable {c : Reading T U Y S} {G : GameK T} {N : Nums} {W : ℕ} {D : DB (Cell T) T.Val}

theorem list_mem {κ : ℚ} {ch : Chain T} (hr : (c.game κ G).Ready D ch) :
    list ((c.game κ G).view D ch) ∈ (c.game κ G).lists D ch.start 0 := by
  have h : ((c.game κ G).lists D ch.start 0).Nonempty := hr.2 0 Nat.one_pos
  have e : list ((c.game κ G).view D ch) = h.some := dif_pos h
  rw [e]
  exact h.some_mem

variable [Fintype Y] [Nonempty Y]

theorem room_le (ok : c.Ok G N W) (st : Start T) : (c.game N.κ G).frame.room st ≤ W := by
  by_cases ha : c.frame.admits st
  · exact (if_pos ha).le.trans (ok.2.2 st ha).2.2.2.2.1
  · exact (if_neg ha).le.trans (Nat.zero_le _)

theorem code_fit (ok : c.Ok G N W) {st st' : Start T} {ρ ρ' : List T.Txt}
    (h : (c.game N.κ G).frame.Fit st ρ) (h' : (c.game N.κ G).frame.Fit st' ρ')
    (he : G.frame.code ρ = G.frame.code ρ') : ρ = ρ' :=
  ok.2.1 ρ ρ' (h.2.1.trans (room_le ok st)) (h'.2.1.trans (room_le ok st')) he

theorem list_named (ok : c.Ok G N W) (hst : ¬ (c.game N.κ G).system.ST D) {ch : Chain T}
    (hr : (c.game N.κ G).Ready D ch) {l : List (List (Entry T))}
    (hl : (c.game N.κ G).Named D ch.start l) : list ((c.game N.κ G).view D ch) = l.headD [] := by
  obtain ⟨ρ, rfl⟩ := List.length_eq_one_iff.1 hl.1
  exact FoldGame.Any.lists_unique hst (fun _ _ => code_fit ok) 0 (list_mem hr) (hl.2 0 ρ rfl)

theorem doom_keeps (ok : c.Ok G N W) {ch : Chain T} {k : T.CV} {m : T.Msg} {u : T.Val}
    (hr : (c.game N.κ G).Ready D (.next ch k m)) (hu : D ch.last = some u)
    (ha : (c.game N.κ G).after ((c.game N.κ G).view D ch) u) :
    (c.game N.κ G).before ((c.game N.κ G).view D (.next ch k m)) := by
  obtain ⟨h0, -, -, -, -, -, hq⟩ := ok.2.2 ch.start hr.1.2.1.1
  obtain ⟨-, ho, ht, -⟩ := hq (list ((c.game N.κ G).view D ch))
  set ws := c.frame.rows ch.start ((c.game N.κ G).frame.words D ch)
  set ws' := c.frame.rows ch.start ((c.game N.κ G).frame.words D (.next ch k m))
  set tr := c.frame.past ch (ch.vals D) ++ [(c.frame.items (lastMsg ch), c.frame.stream u)] with htr
  have hlen : tr.length = ch.round + 1 := by
    rw [htr, List.length_append, WalkGame.Reading.length_past hr.1.1.1]
    rfl
  have hagree : ∀ j, Before (c.frame.trees ch.start) (0 + tr.length) j → ws' j = ws j := by
    rintro j ⟨t, ht', hlt⟩
    refine c.frame.rows_congr fun p x hp => words_next ?_
    obtain ⟨t', ht'', hround, -⟩ := locate_tree hp
    obtain rfl := Option.some.inj (ht''.symm.trans ht')
    omega
  obtain ⟨h1, n', h2, h3⟩ := walk_before tr _ 2 0 (by simp [htr]) ho ht
    (fun j hj => let ⟨t, ht', hz⟩ := h0 j hj; ⟨t, ht', by omega⟩) hagree
  show Doomed _ (c.frame.good ch.start) (((c.q ch.start (list ((c.game N.κ G).view D ch))).walk ws'
    (c.frame.past (.next ch k m) ((Chain.next ch k m).vals D))).iop.tree ws')
  rw [WalkGame.Reading.past_next hu, ← htr, h1, Local.tree_congr _ n' _ ws' h2 fun j hj => hagree j (h3 j hj), htr,
    walk_append]
  exact ha

theorem doom_refuses (ok : c.Ok G N W) (hst : ¬ (c.game N.κ G).system.ST D) {r : RunK T} {u : T.Val}
    (hr : (c.game N.κ G).Ready D r.chain) (hl : (c.game N.κ G).Named D r.chain.start r.named)
    (ho : ∀ p ws, r.opened p = some ws → ws ∈ (c.game N.κ G).frame.words D r.chain p)
    (ha : (c.game N.κ G).after ((c.game N.κ G).view D r.chain) u) :
    ¬ (c.game N.κ G).accepts r (r.chain.vals D) u := by
  rintro ⟨m, out, hend, hgood, hplaces⟩
  have hf := ((ok.2.2 r.chain.start hr.1.2.1.1).2.2.2.2.2.2 (r.named.headD [])).1
  set ws' := c.frame.rows r.chain.start ((c.game N.κ G).frame.words D r.chain)
  have hloc := (Local.walk_local (ws' := ws') m _ _ fun a hmem => by
    obtain ⟨p, hp, hne⟩ := hplaces a hmem
    obtain ⟨row, hrow⟩ := Option.ne_none_iff_exists'.1 hne
    rw [c.frame.rows_eq (w := fun p => {w | r.opened p = some w})
      (fun p _ h _ h' => Option.some.inj (h.symm.trans h')) hp hrow]
    exact c.frame.rows_eq (Game.words_unique (G := (c.game N.κ G).frame) hst _) hp (ho p row hrow)).2.2
  have hd : Doomed (ENNReal.ofReal N.κ) (c.frame.good r.chain.start)
      (((c.q r.chain.start (r.named.headD [])).walk ws' (c.frame.past r.chain (r.chain.vals D) ++
        [(c.frame.items (lastMsg r.chain), c.frame.stream u)])).iop.tree ws') := by
    rw [walk_append, ← list_named ok hst hr hl]
    exact ha
  exact ((open_walk U Y T.Ws S _ ws' m (fair_walk ws' _ _ hf)).2.2 _ _ hd).2 out
    (hloc.trans hend) hgood

theorem doom_line [Fintype T.Val] (hκ : 0 ≤ N.κ)
    (hy : ∀ y, chance {u | c.frame.stream u = y} = 1 / Fintype.card Y) (ok : c.Ok G N W) {ch : Chain T}
    (hr : (c.game N.κ G).Ready D ch) (hb : (c.game N.κ G).before ((c.game N.κ G).view D ch)) :
    chance {u | ¬ (c.game N.κ G).after ((c.game N.κ G).view D ch) u} ≤ N.κ := by
  set v := (c.game N.κ G).view D ch
  have hf : (c.left v).Fair := fair_walk _ _ _ ((ok.2.2 ch.start hr.1.2.1.1).2.2.2.2.2.2 (list v)).1
  have h1 := ((open_walk U Y T.Ws S _ _ (c.frame.items (lastMsg ch)) hf).2.2 _ _ hb).1
  rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hκ)] at h1
  set B := {y | ¬ Doomed (ENNReal.ofReal N.κ) (c.frame.good v.chain.start)
    (((c.left v).step (c.frame.rows v.chain.start v.words) y (c.frame.items (lastMsg ch))).iop.tree
      (c.frame.rows v.chain.start v.words))}
  have h2 := chance_le_of_encard (I := B) (n := B.ncard) (Set.toFinite B).cast_ncard_eq.ge
    (fun y => {u | c.frame.stream u = y}) (B := {u | c.frame.stream u ∈ B}) (p := 1 / Fintype.card Y)
    (by positivity) (fun u hu => ⟨_, hu, rfl⟩) fun y => (hy y).le
  rw [mul_one_div] at h2
  exact h2.trans (by exact_mod_cast h1)

end Reading

theorem walk_rules : WalkRulesStmt := by
  intro T U Y S _ _ _ c G N W hκ ⟨hd, hc, hy, hk⟩ ok
  refine ⟨⟨hd, hc, fun _ _ _ _ => Reading.code_fit ok, ⟨ok.1, fun st p lab l hs => ?_⟩, ⟨fun ch => ?_, hk⟩,
    fun ch hr => ⟨?_, fun pre hp => ?_⟩, fun ch hr => ⟨?_, Reading.room_le ok _, fun _ => le_rfl, fun h => absurd hr.1 h⟩,
    fun st p hp => ?_, fun D st hst hr hx => ?_,
    fun D ch k m u _ hr hu ha => Reading.doom_keeps ok hr hu ha,
    fun D r u hst hr hl ho ha => Reading.doom_refuses ok hst hr hl ho ha,
    fun D ch _ hr hb _ => Reading.doom_line hκ hy ok hr hb, fun _ => ⟨hκ, fun _ => le_rfl⟩,
    fun D st com l hst hr hcom hl hx => ?_⟩, fun st _ => Reading.room_le ok st⟩
  · by_cases ha : c.frame.admits st
    · obtain ⟨t, ht, h⟩ := label_of_shape ((if_pos ha).symm.trans hs)
      have := (ok.2.2 st ha).2.2.2.2.2.1 t ht
      rcases h with rfl | rfl
      exacts [this _ (by simp), this _ (by simp)]
    · cases (if_neg ha).symm.trans hs
  · by_cases ha : c.frame.admits ch.start
    · refine le_trans (le_of_eq (congrArg List.length (if_pos ha))) ?_
      exact (List.length_take_le _ _).trans ((ok.2.2 _ ha).2.2.2.1 _)
    · exact le_trans (le_of_eq (congrArg List.length (if_neg ha))) (Nat.zero_le _)
  · exact le_trans hr.2 (ok.2.2 _ hr.1).2.1
  · have hs := Chain.start_of_mem_prefixes hp
    exact ⟨hs ▸ hr.1, hs ▸ lt_of_le_of_lt (Chain.round_le_of_mem_prefixes hp) hr.2⟩
  · have e : {p | (c.game N.κ G).frame.shape ch.start p ≠ none} =
        {p | shapeAt c.frame.hw (c.frame.trees ch.start) p ≠ none} :=
      Set.ext fun p => by simp [Reading.game, WalkGame.Reading.game, hr.1]
    rw [e]
    exact (encard_shape _ _).trans (by exact_mod_cast (ok.2.2 _ hr.1).2.2.1)
  · obtain ⟨ha, rest, x, hp⟩ := hp
    obtain ⟨t, ht, hr, -⟩ := locate_tree hp
    obtain ⟨t', ht', hz⟩ := (ok.2.2 st ha).1 0 Nat.two_pos
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    omega
  · obtain ⟨com, hcom⟩ := hr.1.2.2.2
    have ha : c.frame.admits st := hr.1.2.1.1
    exact ((ok.2.2 st ha).2.2.2.2.2.2 _).2.2.2.2 _ (Reading.list_mem hr).1.1
      (fun x hx => ((Reading.list_mem hr).2 x hx).1)
      ((WalkGame.Reading.rows_com (c := c.frame) (G := G.frame) hst ha hcom).symm ▸ (hcom ha).1) hx
  · have ha : c.frame.admits st := hr.1.2.1.1
    have h := ((ok.2.2 st ha).2.2.2.2.2.2 _).2.2.2.1 _ _ hx
    have e1 := WalkGame.Reading.rows_com (c := c.frame) (G := G.frame) hst ha hcom
    have e2 := Reading.list_named ok hst hr hl
    show c.holds st (c.frame.rows st (fun p => {com p}) 0) (l.headD [])
    rw [← e1, ← e2]
    exact h

end Aggregate.Iop.WalkGame.Any
