import Block.Joined.Proof.Toss.Plain
import Block.Joined.Proof.Toss.Signs
/-! # The move that opens toss 1 of a block -/
noncomputable section
namespace Block.Joined.Toss
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (World Signs Sent Got Halt answer_reply answer_reply_idle settle_eq)
open MoulinBlock.Engine.Toss
open Block.Joined.Layout (signsOf overwrite)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps} {n N : ℕ} {u : Sim Z C R × Low Q Z C R}

def retag (f : Signs → Signs) (w : World (Z.setup C R)) : World (Z.setup C R) :=
  { w with tags := w.tags.modifyHead fun τ => { τ with coin := τ.coin.map fun g => ((g.1.1, f g.1.2), g.2) } }
def retoss (c : ℕ) (y : MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) :
    PMF (MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) :=
  (low Q true (.inl (.ideal none (.inl (.coin c)))) y.2.2).map fun k =>
    (y.1, (y.2.1.1, retag (fun z => k.1.join.elim z (overwrite · z)) y.2.1.2), k.2)
theorem tossLaw_reply (c r held off) : tossLaw Q n (.reply c r held off) u = (simLaw Q n true (.reply c r held off) u).bind fun y =>
    if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y := by
  refine (congrArg (PMF.map _) (lawWith_seq _ _ _ _)).trans ((PMF.map_bind ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm))
  refine congrArg _ (funext fun y => ?_)
  show PMF.map _ (lawWith _ (if _ then _ else _) _) = if _ then _ else _
  by_cases h : (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.1.isSome
  · erw [if_pos h, if_pos h]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun k => PMF.pure_map ..))
  · erw [if_neg h, if_neg h]
    exact PMF.pure_map ..
theorem tossLaw_eq {x : Play Q Z C R} (hx : Mild Q x u) : tossLaw Q n x u = simLaw Q n true x u := by
  cases x
  case reply c r held off =>
    rw [tossLaw_reply]
    refine Eq.trans (congrArg _ (funext fun y => if_neg fun ⟨⟨a, ha, h⟩, _⟩ => ?_)) (PMF.bind_pure _)
    exact hx.reply c r held off a rfl ha (opens_iff.1 h).1 (opens_iff.1 h).2
  all_goals rfl
theorem mild_tracks {x : Play Q Z C R} (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun _ => Good Q n N) (tossLaw Q n x u) (simLaw Q n false x (drop2 Q u)) :=
  tossLaw_eq hx ▸ simLaw_tracks hu hx
theorem retoss_eq {c : ℕ} (y : MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) (h : (prep y.2.2.1).Tosses Q c) :
    retoss c y = (unif kit.Pub).map fun k =>
      (y.1, (y.2.1.1, retag (overwrite k) y.2.1.2), setCoins ((prep y.2.2.1).coins ++ [(c, k)]) y.2.2.1, y.2.2.2) := by
  rw [retoss, low, answer_coin h]
  erw [lazyT_map, PMF.map_comp, PMF.map_comp]
  exact PMF.map_comp ..
theorem opening_tracks {c r held off} {a : MoulinBlock.Engine.Run (Z.setup C R)} (hu : Good Q n N u) (ha : u.1.2.runs[c]? = some a) (hB : Block a)
    (h0 : a.dg.2 = []) (hN : N < Q.blocks) : Tracks (drop2 Q) (fun y => Good Q n (N + y.isSome.toNat))
      (tossLaw Q n (.reply c r held off) u) (simLaw Q n false (.reply c r held off) (drop2 Q u)) := by
  rw [tossLaw_reply, simLaw_eq, simLaw_eq]
  have still (w : World (Z.setup C R)) (hw : Good Q n N ((u.1.1, w), u.2)) : Tracks (drop2 Q) (fun y => Good Q n (N + y.isSome.toNat))
      ((PMF.pure ((none : MoulinBlock.Engine.Seen _), (u.1.1, w), u.2)).bind fun y =>
        if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y) (.pure (none, (u.1.1, w), drop Q u.2)) := by
    rw [PMF.pure_bind, if_neg fun h => nomatch h.2]
    exact .pure (s := ((u.1.1, w), u.2)) hw
  cases hw : a.wait with
  | none =>
    have (b) (t : Low Q Z C R) := congrArg (law (low Q b) · t) (answer_reply_idle (rules n) u.1.1.1 (mode Q n u.1) r held off
      (w := u.1.2) (c := c) fun a' h' => Option.some.inj (ha.symm.trans h') ▸ hw)
    erw [this, this, law_pure, law_pure, PMF.pure_map, PMF.pure_map]
    exact still _ hu
  | some ek =>
    obtain ⟨e, k⟩ := ek
    obtain ⟨rfl, hk⟩ := (hu.inv.zero c a ha hB h0).2 e k hw
    have (b) (t : Low Q Z C R) := congrArg (law (low Q b) · t) (answer_reply (rules n) u.1.1.1 (mode Q n u.1) r held off ha hw)
    erw [this, this]
    have tasks (y) (c' a') (h' : (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) y).2.runs[c']? = some a')
        (hb : Batch a'.dg.1) : c' ∈ (prep u.2.1).joined :=
      have ⟨a'', h1, h2⟩ := after_tasks ha (by rfl) h'
      hu.joined c' a'' h1 (h2 ▸ hb)
    split_ifs with hA
    swap
    · erw [law_pure, law_pure, PMF.pure_map, PMF.pure_map]
      refine still _ ⟨hu.inv.drop ha, hu.count, fun c' a' h' hb => ?_⟩
      obtain ⟨a'', h1, h2⟩ | ⟨j, e, -⟩ := (MoulinBlock.Engine.Moves.refuse (ρ := rules n) (s := u.1.1.1) (μ := mode Q n u.1)
        (r := r) (held := held) (off := off) ha (by rw [hw]; rfl)).tasks h'
      exacts [hu.joined c' a'' h1 (h2 ▸ hb), nomatch e]
    rw [World.fourFor, if_neg nofun, pure_bind, settle_eq, law_map, law_map, law_advance, law_advance]
    simp only [PMF.map_comp]
    conv => enter [4]; rw [← (hk _).redo write_coin, PMF.map_bind]
    erw [PMF.bind_map]
    refine Tracks.draw _ fun y hy => ?_
    show Tracks _ _ (if _ then _ else _) _
    obtain rfl | ⟨m, v, k', rfl, hm, hk'⟩ := (hk _).support _ hy
    · erw [PMF.pure_map, if_neg fun h => nomatch h.2]
      exact .pure (s := ((u.1.1, _), u.2)) ⟨hu.inv.stopped ha hB h0 hw hA, hu.count, tasks _⟩
    · erw [if_pos (And.intro (by exact ⟨a, ha, opens_iff.2 ⟨hB, h0⟩⟩) (by rfl)), retoss_eq _ ⟨hu.joined c a ha (block_iff.1 hB).1, hu.inv.fresh ha h0, hu.count ▸ hN⟩,
        redo_map]
      refine Tracks.draw _ fun z _ => ?_
      have e : retag (overwrite z) (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) (.inr ({ m with coin := some v }, k'))).2 =
          (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off)
            (.inr ({ m with coin := some ((v.1.1, overwrite z v.1.2), v.2) }, k'))).2 := by
        have : a.party ∈ MoulinBlock.Engine.Echo.one.senders a.dg.1 := Finset.mem_union_left _ hB.old
        simp only [retag, World.after, World.heard, hm, Option.filter_some, this, decide_true, if_true, Option.toList_some,
          List.map_cons, List.map_nil, List.cons_append, List.modifyHead_cons, Option.map_some]
      simp only [Function.comp_apply]
      erw [e]
      have kept := hu.inv.opened (μ := mode Q n u.1) (off := off) (v := ((v.1.1, overwrite z v.1.2), v.2)) ha hB h0 hw hA hm hk'
      erw [signsOf_overwrite] at kept
      exact .pure ⟨kept, (List.length_append ..).trans (congrArg (· + 1) hu.count), tasks _⟩
end Block.Joined.Toss
