import Block.Active.Proof.Lower.Sim
/-! # The move that opens toss 1 of a block -/
noncomputable section
namespace MoulinBlock.Active.Lower
open Common Common.Threshold Moulin Classical Block Block.Joined
open Block.Joined.Toss (Low St prep drop block_iff opens_iff retag setCoins answer_coin write_coin signsOf_overwrite)
open MoulinBlock.Engine (World Signs Sent Got Halt answer_reply answer_reply_idle settle_eq)
open MoulinBlock.Engine.Shared (Naming)
open MoulinBlock.Engine.Toss
open Block.Joined.Layout (signsOf overwrite)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps} {ν : Naming (Z.setup C R)} {n m : ℕ} {D : Set ℕ} {u : Both Q ν}
  {G : List (ℕ × kit.Pub)}

def retoss (c : ℕ) (y : Engine.Seen (Z.setup C R) × Both Q ν) : PMF (Engine.Seen (Z.setup C R) × Both Q ν) :=
  (Toss.low Q true (.inl (.ideal none (.inl (.coin c)))) y.2.2).map fun k =>
    (y.1, (y.2.1.1, retag (fun z => k.1.join.elim z (overwrite · z)) y.2.1.2), k.2)
theorem tossLaw_reply (c r held off) : tossLaw Q n (.reply c r held off) u = (simLaw Q n (lowR Q) (.reply c r held off) u).bind fun y =>
    if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y := by
  refine (congrArg (PMF.map _) (lawWith_seq _ _ _ _)).trans ((PMF.map_bind ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm))
  refine congrArg _ (funext fun y => ?_)
  show PMF.map _ (lawWith _ (if _ then _ else _) _) = if _ then _ else _
  by_cases h : (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.1.isSome
  · erw [if_pos h, if_pos h]
    have e : lowR Q (.inl (.ideal none (.inl (.coin c)))) y.2 = Toss.low Q true (.inl (.ideal none (.inl (.coin c)))) y.2 := PMF.bind_pure _
    dsimp only [Function.comp_apply, retoss]
    erw [← e]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun k => PMF.pure_map ..))
  · erw [if_neg h, if_neg h]
    exact PMF.pure_map ..
theorem tossLaw_eq {x : Play Q Z C R} (hx : ∀ c r held off a, x = .reply c r held off → u.1.2.runs[c]? = some a → Block a → a.dg.2 ≠ []) :
    tossLaw Q n x u = simLaw Q n (lowR Q) x u := by
  cases x
  case reply c r held off =>
    rw [tossLaw_reply]
    refine Eq.trans (congrArg _ (funext fun y => if_neg fun ⟨⟨a, ha, h⟩, _⟩ => ?_)) (PMF.bind_pure _)
    exact hx c r held off a rfl ha (opens_iff.1 h).1 (opens_iff.1 h).2
  all_goals rfl
theorem retoss_eq {c : ℕ} (y : Engine.Seen (Z.setup C R) × Both Q ν) (h : (prep y.2.2.1).Tosses Q c) :
    retoss c y = (unif kit.Pub).map fun k =>
      (y.1, (y.2.1.1, retag (overwrite k) y.2.1.2), setCoins ((prep y.2.2.1).coins ++ [(c, k)]) y.2.2.1, y.2.2.2) := by
  rw [retoss, Toss.low, answer_coin h]
  erw [lazyT_map, PMF.map_comp, PMF.map_comp]
  exact PMF.map_comp ..
theorem answer_none {c : ℕ} {w : St Q Z C R} (h : ¬ (prep w).Tosses Q c) :
    (Joined.drawn Q true Z C R).answer (.inl (.ideal none (.inl (.coin c)))) w = pure (some ((prep w).coins.lookup c), w) := by
  have e1 : gate Q w.1.2 (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 =
      (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 := if_pos trivial
  have e2 : (model Q).answer (.ideal none (.inl (.coin c))) w.1.1 = (fun r => (some r.1, { w.1.1 with shared := r.2 })) <$>
      (scheme Q).ideal w.1.1.log.Corrupt none (.inl (.coin c)) w.1.1.shared := by
    rw [Model.answer]; exact if_pos (by simp)
  have e3 : (protocol Q).ideal w.1.1.log.Corrupt none (.coin c) w.1.1.shared.1 =
      pure ((prep w).coins.lookup c, prep w, w.1.1.shared.1.2) := if_neg h
  exact (congrArg (fun u => _ <$> (_ <$> u)) (e1.trans (e2.trans (congrArg (fun u => _ <$> (_ <$> u)) e3)))).trans rfl
theorem retoss_none {c : ℕ} (y : Engine.Seen (Z.setup C R) × Both Q ν) (h : c ∉ (prep y.2.2.1).joined) (h' : (prep y.2.2.1).coins.lookup c = none) :
    retoss c y = .pure (y.1, (y.2.1.1, retag (fun z => z) y.2.1.2), y.2.2) := by
  rw [retoss, Toss.low, answer_none fun k => h k.1, h']
  erw [PMF.pure_map, PMF.pure_map]; rfl
omit p in
theorem lookup_snoc {β : Type} {L : List (ℕ × β)} {c : ℕ} (h : L.lookup c = none) (z : β) (i : ℕ) :
    (L ++ [(c, z)]).lookup i = if i = c then some z else L.lookup i := by
  rw [List.lookup_append]
  split_ifs with e
  · subst e; simp [h]
  · cases L.lookup i <;> simp [List.lookup, beq_false_of_ne e]
theorem opening_tracks {c r held off} {a : Engine.Run (Z.setup C R)} (hu : Inside Q n D m u G) (ha : u.1.2.runs[c]? = some a) (hB : Block a)
    (h0 : a.dg.2 = []) (hD : c ∈ D) : Tracks (drop2 Q) (fun _ => Good Q n D m)
      (tossLaw Q n (.reply c r held off) u) (simLaw Q n (lowL Q) (.reply c r held off) (drop2 Q u)) := by
  rw [tossLaw_reply, simLaw_eq, simLaw_eq]
  have still (w : World (Z.setup C R)) (hw : Inv (β := kit.Pub) signsOf (rules n) w G) : Tracks (drop2 Q) (fun _ => Good Q n D m)
      ((PMF.pure ((none : Engine.Seen _), (u.1.1, w), u.2)).bind fun y =>
        if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y) (.pure (none, (u.1.1, w), drop Q u.2)) := by
    rw [PMF.pure_bind, if_neg fun h => nomatch h.2]
    exact .pure (s := ((u.1.1, w), u.2)) ⟨G, hw, hu.coins, hu.done, hu.count⟩
  cases hw : a.wait with
  | none =>
    have (h : (x : (face Q Z C R).Q) → Low Q Z C R → PMF ((face Q Z C R).R x × Low Q Z C R)) (t : Low Q Z C R) := congrArg (Engine.Toss.law h · t) (answer_reply_idle (rules n) Engine.Shared.noStr (mode Q n u.1) r held off
      (w := u.1.2) (c := c) fun a' h' => Option.some.inj (ha.symm.trans h') ▸ hw)
    erw [this, this, law_pure, law_pure, PMF.pure_map, PMF.pure_map]
    exact still _ hu.inv
  | some ek =>
    obtain ⟨e, k⟩ := ek
    obtain ⟨rfl, hk⟩ := (hu.inv.zero c a ha hB h0).2 e k hw
    have (h : (x : (face Q Z C R).Q) → Low Q Z C R → PMF ((face Q Z C R).R x × Low Q Z C R)) (t : Low Q Z C R) := congrArg (Engine.Toss.law h · t) (answer_reply (rules n) Engine.Shared.noStr (mode Q n u.1) r held off ha hw)
    erw [this, this]
    split_ifs with hA
    swap
    · erw [law_pure, law_pure, PMF.pure_map, PMF.pure_map]
      exact still _ (hu.inv.drop ha)
    have fresh := hu.inv.fresh ha h0
    have none' : (prep u.2.1).coins.lookup c = none := by rw [hu.coins, fresh, ite_self]
    have e (f : Signs → Signs) (m : Sent (Z.setup C R)) (v k') (hm : m.echo = some .one) :
        retag f (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) (.inr ({ m with coin := some v }, k'))).2 =
          (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off)
            (.inr ({ m with coin := some ((v.1.1, f v.1.2), v.2) }, k'))).2 := by
      have : a.party ∈ Engine.Echo.one.senders a.dg.1 := Finset.mem_union_left _ hB.old
      simp only [retag, World.after, World.heard, hm, Option.filter_some, this, decide_true, if_true, Option.toList_some,
        List.map_cons, List.map_nil, List.cons_append, List.modifyHead_cons, Option.map_some]
    have done (z) : ∀ y ∈ G ++ [(c, z)], y.1 ∈ D := fun y hy => (List.mem_append.1 hy).elim (hu.done y) fun h => List.mem_singleton.1 h ▸ hD
    have stop : Good Q n D m ((u.1.1, (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) (.inl none)).2), u.2) :=
      ⟨G, hu.inv.stopped ha hB h0 hw hA, hu.coins, hu.done, hu.count⟩
    rw [World.fourFor, if_neg nofun, pure_bind, settle_eq, law_map, law_map, law_advance, law_advance]
    simp only [PMF.map_comp]
    by_cases hj : c ∈ (prep u.2.1).joined
    · have mem : c ∈ {c ∈ (prep u.2.1).joined | (prep u.2.1).coins.lookup c = none} := ⟨hj, none'⟩
      have one := Set.encard_sdiff_singleton_add_one mem
      have room : (prep u.2.1).coins.length < Q.blocks := by
        have := hu.count
        rw [← one] at this
        have h2 : ((prep u.2.1).coins.length + 1 : ℕ∞) ≤ Q.blocks := le_trans (by rw [add_comm, add_assoc, add_assoc, ← add_assoc 1]; exact le_add_left le_self_add) this
        exact_mod_cast h2
      conv => enter [4]; rw [← (hk _).redo write_coin, PMF.map_bind]
      erw [PMF.bind_map]
      refine Tracks.draw _ fun y hy => ?_
      show Tracks _ _ (if _ then _ else _) _
      obtain rfl | ⟨m', v, k', rfl, hm, hk'⟩ := (hk _).support _ hy
      · erw [PMF.pure_map, if_neg fun h => nomatch h.2]
        exact .pure (s := ((u.1.1, _), u.2)) stop
      · erw [if_pos (And.intro (by exact ⟨a, ha, opens_iff.2 ⟨hB, h0⟩⟩) (by rfl)), retoss_eq _ ⟨hj, none', room⟩, redo_map]
        refine Tracks.draw _ fun z _ => ?_
        simp only [Function.comp_apply]
        erw [e _ _ _ _ hm]
        have kept := hu.inv.opened (μ := mode Q n u.1) (off := off) (v := ((v.1.1, overwrite z v.1.2), v.2)) ha hB h0 hw hA hm hk'
        erw [signsOf_overwrite] at kept
        refine .pure ⟨_, kept, fun i => ?_, done _, ?_⟩
        · show ((prep u.2.1).coins ++ [(c, z)]).lookup i = if i ∈ (prep u.2.1).joined then _ else _
          rw [lookup_snoc none', lookup_snoc fresh, hu.coins]
          split_ifs with h1 h2 <;> first | rfl | exact absurd (h1 ▸ hj) h2
        · show {i ∈ (prep u.2.1).joined | ((prep u.2.1).coins ++ [(c, z)]).lookup i = none}.encard +
            (((prep u.2.1).coins ++ [(c, z)]).length : ℕ) + _ ≤ _
          have s : {i ∈ (prep u.2.1).joined | ((prep u.2.1).coins ++ [(c, z)]).lookup i = none} =
              {c ∈ (prep u.2.1).joined | (prep u.2.1).coins.lookup c = none} \ {c} := by
            ext i; simp only [lookup_snoc none', Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
            split_ifs with h <;> simp [h]
          refine le_trans (le_of_eq ?_) hu.count
          rw [s, ← one, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring
    · erw [PMF.bind_map]
      refine Tracks.draw _ fun y hy => ?_
      show Tracks _ _ (if _ then _ else _) _
      obtain rfl | ⟨m', v, k', rfl, hm, hk'⟩ := (hk _).support _ hy
      · erw [if_neg fun h => nomatch h.2]
        exact .pure (s := ((u.1.1, _), u.2)) stop
      · erw [if_pos (And.intro (by exact ⟨a, ha, opens_iff.2 ⟨hB, h0⟩⟩) (by rfl)), retoss_none _ hj none']
        simp only [Function.comp_apply]
        erw [e _ _ _ _ hm]
        refine .pure ⟨_, hu.inv.opened (μ := mode Q n u.1) (off := off) (v := v) ha hB h0 hw hA hm hk', fun i => ?_, done _, hu.count⟩
        show (prep u.2.1).coins.lookup i = if i ∈ (prep u.2.1).joined then _ else _
        rw [lookup_snoc fresh, hu.coins]
        split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 ▸ h1) hj
end MoulinBlock.Active.Lower
