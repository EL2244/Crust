import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ShownChain
import Aggregate.Circuit.Proof.Fidelity.ShownFold
import Aggregate.Circuit.Statement.Fidelity.OnRows
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Compressed

open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Events Aggregate.Iop.FoldGame Aggregate.Iop.WalkGame
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok Got got_all opening_eq FoldShown fold_shown spread
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading Miss Serves)

namespace Aggregate.Iop.Mod.Fidelity

open Aggregate.Iop.Fields (K E4)

theorem spread {T : Sorts} (b : Labels T) (Z : Statement) : Spread (trees b Z) (InnerGame.innerRounds Z.old) := by
  obtain ⟨⟨t₀, t₁, rest, e, a0, b0, a1, b1, hrest, hnd⟩, hs⟩ := Shown.spread b Z.old
  have ht : trees b Z = { t₀ with rowLen := 218 + Inner.np Z.pins.n } :: t₁ :: rest := by
    rw [trees, e]; rfl
  refine ⟨⟨_, t₁, rest, ht, a0, b0, a1, b1, hrest, hnd⟩, fun t hm a ha => ?_⟩
  rw [ht] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact hs t₀ (by rw [e]; exact List.mem_cons_self) a ha
  · exact hs t (by rw [e]; exact List.mem_cons_of_mem _ hm) a ha

variable {β : Type} {ys : List (Shown.System β)} {d : Doms} {D : DB (Cell sorts) sorts.Val}

theorem lists_linked {X : Model K Q} {s : sorts.Salt} {tag : K} {ch rs} (h : Shown.Lists X s tag ch rs)
    (ha : ∀ c ∈ ch.prefixes, Agrees X D c.last) : (game ys d).Linked D ch := by
  induction h with
  | first m => trivial
  | next k m r h hk _ ih =>
    have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
    obtain ⟨v, hv, e⟩ := lists_cv h (ha' _ (self_mem_prefixes _))
    exact ⟨ih ha', v, hv, List.ofFn_injective (e.trans hk.symm)⟩

structure Got (p : Shown.Play β) (c : ℕ) (l : InnerRows Q β) (L : InnerClaims E4) : Prop where
  hashed : l.hashed.map (vk p.σ) =
    p.y.kind.pre.map Fields.word ++ (l.hashed.drop p.y.kind.pre.length).map (vk p.σ)
  forces : Forces (Shown.unit p.u) p.y.kind.cls p.y.kind.steps p.y.pinned.MU p.y.pinned.M
    p.y.pinned.Cz p.y.pinned.key (fun i => p.σ (stmt (16 + i)))
    ((l.hashed.drop p.y.kind.pre.length).map (vk p.σ)) (p.bm c) (List.ofFn (p.dg c))
    { p.y.ran (Shown.unit p.u) p.σ l.left with left := L }
  climbs : Climbs (Shown.unit p.u) (fun i => p.σ (stmt (16 + i))) (fun i => p.σ (stmt (9 + i)))
    (hashK (Shown.unit p.u) (fun i => p.σ (stmt (16 + i))) 0x1d (l.hashed.map (vk p.σ)))
    ((List.range p.y.levels).map fun l => if (p.shard c).testBit l then 1 else 0)
    (l.kids.map (·.map (vk p.σ)))

theorem got_all {p : Shown.Play β} (hF : Forced p.y) (hS : p.y.pinned.Ok) (hM : Shown.Meets p) :
    ∃ L : ℕ → InnerClaims E4, (∀ c < p.y.pinned.k, ∃ l ∈ p.y.whole.1.1[c]?, Got p c l (L c)) ∧
      Fold.Folds (Shown.unit p.u) embAlg p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.S
        (fun i => p.σ (stmt (16 + i))) (Fields.word 65535)
        (List.ofFn p.y.pinned.name ++ ((List.range p.y.pinned.k).map p.dg).flatMap List.ofFn)
        (foldOf p L).P (foldOf p L).v
        (Fold.acc (Shown.unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6))
        (view (Shown.unit p.u) p.σ p.y.whole.1.2) := by
  have H : OuterAt (Shown.unit p.u) p.σ p.y.dims p.y.stack _ _ p.y.whole.1 := outer_at (X := Shown.unit p.u)
    p.y.dims p.y.stack (fun _ => p.y.verify) (Fold.fold ops p.y.stack p.y.pinned.Cz) _ _
    (fun _ dg cm bm _ => hF p.u p.σ dg cm bm)
    (fun level key claims => Fold.fold_all.1 K Q E4 (Shown.unit p.u) embAlg p.σ _ _ _ level key claims
      Shown.wd_zero) hM.good
  generalize p.y.whole.1 = r at H ⊢
  obtain ⟨outs, t⟩ := r
  obtain ⟨hk, hl, level, key, hlv, hkey, -, -, -, -, hfold⟩ := H
  change outs.length = p.y.pinned.k at hk
  dsimp only at hl hfold ⊢
  have hf := hfold p.y.pinned.S hS.2.2.2.2.2.1
  clear hfold
  have each : ∀ c, ∃ L : InnerClaims E4, ∀ l, outs[c]? = some l → Got p c l L ∧
      l.left.claims.length = 5 ∧ ∀ i < 6, ∃ x ∈ (l.left.claims ++
        [(stackPoint ops p.y.stack l.left.slot l.left.row c, l.left.value)])[i]?,
        x.1.map (Walk.val embAlg p.σ) = List.ofFn (claim p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz
          p.y.pinned.ln c L i).1 ∧ Walk.val embAlg p.σ x.2 = (claim p.y.pinned.MU p.y.pinned.M
          p.y.pinned.Cz p.y.pinned.ln c L i).2 := by
    intro c
    rcases hc : outs[c]? with _ | l
    · exact ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ h => by cases h⟩
    obtain ⟨⟨-, h2, h3, h4, h5, h6, h7⟩, hfit⟩ := hl c l hc
    obtain ⟨pd, pb, pg⟩ := hM.payload c (hk ▸ (List.getElem?_eq_some_iff.1 hc).1)
    have e5 := h5.vk
    obtain ⟨L, a1, a2, a3, a4, a5⟩ := h6 (by simpa [pg] using congrArg List.length e5) fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (List.mem_append.1 ha).elim (hold_word h5 a) (hold_word h2 a)
      · exact hold_word h4 a ha
    rw [h4.vk, e5, pb, pg] at a5
    have l5 : l.left.claims.length = 5 := by simpa using congrArg List.length a1
    refine ⟨L, fun l' h => ?_⟩
    obtain rfl := Option.some.inj h
    refine ⟨⟨h3, a5, pd ▸ h7 fun x hx => ?_⟩, l5, fun i hi => ?_⟩
    · rw [pd] at hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> simp
    by_cases h5' : i < 5
    · have := congrArg (fun l => l[i]?) a1
      simp only [List.getElem?_map, List.getElem?_range h5', Option.map_some,
        List.getElem?_eq_getElem (l5 ▸ h5' : i < l.left.claims.length), Option.some.injEq,
        Prod.mk.injEq] at this
      rw [claim_five _ _ _ _ c 0 L h5']
      exact ⟨l.left.claims[i]'(l5 ▸ h5'), by
        rw [Option.mem_def, List.getElem?_append_left (l5 ▸ h5'), List.getElem?_eq_getElem], this⟩
    · obtain rfl : i = 5 := by omega
      exact ⟨(stackPoint ops p.y.stack l.left.slot l.left.row c, l.left.value),
        by rw [Option.mem_def, List.getElem?_append_right l5.le, l5]; rfl, message_point p.u hM.good.one a2 a3 hfit, a4⟩
  choose L hL using each
  obtain ⟨o1, o2⟩ := order_from (fun x : InnerRows Q β × ℕ => x.1.left.claims ++
    [(stackPoint ops p.y.stack x.1.left.slot x.1.left.row x.2, x.1.left.value)]) outs 0
    fun l hl' c => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hl'
      simp [(hL i l hi).2.1]
  refine ⟨L, fun c hc => ⟨outs[c]'(hk ▸ hc), by simp, (hL c _ (by simp)).1⟩, ?_⟩
  have ek : key.map (vk p.σ) = List.ofFn p.y.pinned.name ++
      ((List.range p.y.pinned.k).map p.dg).flatMap List.ofFn := by
    rw [hkey.vk, hM.key, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun c hc => (hM.payload c (List.mem_range.1 hc)).2.2
  have el : vk p.σ level = Fields.word 65535 := (List.cons.inj hlv.vk).1
  rw [ek, el] at hf
  refine folds_cast (J' := 6 * p.y.pinned.k) (o1.trans (by rw [hk])) (fun j => ?_) hf
  have hj : j.1 < 6 * outs.length := o1 ▸ j.2
  have hc : outs[j.1 / 6]? = some (outs[j.1 / 6]'(by omega)) := by simp
  obtain ⟨x, hx, e1, e2⟩ := (hL _ _ hc).2.2 (j.1 % 6) (by omega)
  have e := o2 _ _ hc (j.1 % 6) (by omega)
  rw [Nat.div_add_mod, zero_add] at e
  have ex : (foldClaims (Shown.unit p.u).O p.y.stack outs)[j] = x :=
    Option.some.inj ((List.getElem?_eq_getElem j.2).symm.trans (e.trans hx))
  have key := at_of_ofFn e1
  subst ex
  exact ⟨funext key, e2⟩

theorem opening_eq (ok : Tested ys d) {p : Shown.Play β} {L : ℕ → InnerClaims E4} {m : sorts.Msg}
    (h : Shown.Opens ys m (foldOf p L)) : ∃ L', (foldReader ys).opening m =
      some ⟨6 * p.y.pinned.k, p.y.pinned.name, (foldOf p L').dgs, L'⟩ ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  have ex : ∃ f, Shown.Opens ys m f := ⟨_, h⟩
  have hs := ex.choose_spec
  simp only [foldReader, dif_pos ex]
  generalize ex.choose = f at hs ⊢
  obtain ⟨tp, dgs, L'⟩ := f
  obtain ⟨a1, a2, ls, a3, a4⟩ := hs
  obtain ⟨b1, b2, ls', b3, b4⟩ := h
  have e := a4.symm.trans b4
  obtain rfl : p.y.pinned = tp := by
    obtain ⟨y, hy, e1⟩ := List.mem_map.1 a1
    obtain ⟨y', hy', e2⟩ := List.mem_map.1 b1
    have : tp.name = p.y.pinned.name := funext fun i =>
      (name_of _ _ _ _ _ i).symm.trans ((congrArg (fun l => (l.headD []).getD (i + 1) 0) e).trans
        (name_of _ _ _ _ _ i))
    exact e2.symm.trans ((ok.keys y' hy' y hy (by rw [e1, e2]; exact this.symm)).trans e1)
  have ld : dgs.length = (foldOf p L).dgs.length := a2.trans b2.symm
  have lk : (List.ofFn p.y.pinned.name ++ dgs.flatMap List.ofFn).length =
      (List.ofFn p.y.pinned.name ++ (foldOf p L).dgs.flatMap List.ofFn).length := by
    rw [List.length_append, List.length_append, flat_len, flat_len, ld]
  have e' := congrArg List.flatten (fill_inj (by
    rw [List.map_append, List.map_append, pieces_len a3 b3, lk]
    exact congrArg (· ++ _) (chunks_len _ _ _ _ (congrArg (· + 1) lk))) e)
  rw [List.flatten_append, List.flatten_append, chunks_flat (by norm_num) _ _ (by simp),
    chunks_flat (by norm_num) _ _ (by simp), List.cons_append, List.cons_append] at e'
  obtain ⟨c1, c2, c3⟩ := (Fold.fold_all.2.2.2 K Q E4 limbs embAlg _ _ _ _ _ _ ls ls' _ _ a3 b3 lk).1
    (List.cons.inj e').2
  obtain rfl : (foldOf p L).dgs = dgs := (flat_inj ld (List.append_cancel_left c1)).symm
  exact ⟨L', rfl, c2, c3⟩

structure FoldShown (ys : List (Shown.System β)) (d : Doms) (D : DB (Cell sorts) sorts.Val) (p : Shown.Play β)
    (L : ℕ → InnerClaims E4) : Prop where
  other : ¬ (game ys d).inner p.fold.start
  salt : p.fold.start.salt = p.call.salt
  tag : p.fold.start.tag = (foldReader ys).tag
  opening : (foldReader ys).opening p.fold.start.msg =
    some ⟨6 * p.y.pinned.k, p.y.pinned.name, (foldOf p L).dgs, L⟩
  linked : (game ys d).Linked D p.fold
  called : (D p.fold.last).isSome
  round : p.fold.round = (order p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz).length
  last : ∀ u, D p.fold.last = some u →
    let s := state (foldReader ys) (foldOf p L) p.fold (p.fold.vals D) ((foldReader ys).draw u)
    let acc := Fold.acc (Shown.unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6)
    acc.1 = s.Q ∧ acc.2 * ClaimFold.weight p.y.pinned.S s.γ (foldOf p L).P s.Q = s.claim

theorem fold_shown (ok : Tested ys d) {p : Shown.Play β} (hy : p.y ∈ ys) (hM : Shown.Meets p)
    (hC : Recorded d D p) : ∃ L L' : ℕ → InnerClaims E4,
      (∀ c < p.y.pinned.k, ∃ l ∈ p.y.whole.1.1[c]?, Got p c l (L c)) ∧ FoldShown ys d D p L' ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  obtain ⟨hS, -, -, -, hF⟩ := ok.systems _ hy
  obtain ⟨L, hL, hf⟩ := got_all hF hS hM
  obtain ⟨-, -, -, -, -, hl, ha⟩ := hC
  have ha := fun c hc => ha c (List.mem_append_right _ hc)
  generalize view (Shown.unit p.u) p.σ p.y.whole.1.2 = m at hf hl
  obtain ⟨s1, s2, s3⟩ := lists_start hl
  obtain ⟨ls, rs, a1, -, a3, a4⟩ := (Fold.fold_all.2.2.1 K Q E4 (Shown.unit p.u) embAlg sorts (foldOf p L) _ _ _
    _ m hf).1
  obtain ⟨L', o1, o2, o3⟩ := opening_eq ok (p := p) (L := L) (m := p.fold.start.msg)
    ⟨List.mem_map_of_mem hy, by simp, ls, a1, by
      rw [a4, List.getLast?_concat, Option.map_some, Option.some.injEq] at s3
      rw [← s3, List.map_reverse, List.reverse_reverse]; rfl⟩
  have hf' := hf
  rw [← o2, ← o3] at hf'
  have := (Fold.fold_all.2.2.1 K Q E4 (Shown.unit p.u) embAlg sorts (foldOf p L') _ _ _ _ m hf').2
    (foldReader ys) D p.fold (by
      rw [word_level, iv_congr (said_wide hM.salt)]
      exact lists_carries hl ha (by rw [a4, List.dropLast_concat]; exact a3))
  obtain ⟨v, hv, -⟩ := ha _ (self_mem_prefixes _)
  refine ⟨L, L', hL, ⟨fun h => h ?_, s1, s2, o1, lists_linked hl ha, by rw [hv]; rfl, this.1, this.2⟩,
    o2, o3⟩
  change (kindOf ys p.fold.start).map _ = none
  rw [Option.map_eq_none_iff, kindOf, List.find?_eq_none]
  intro k hk hd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
  obtain ⟨-, -, t1, t2, -⟩ := (ok.systems y hy).2.2.2.1
  exact t2 (limb_words.2.2.2.2.1 (show _ < 2 ^ 64 by omega) (show _ < 2 ^ 64 by norm_num)
    ((of_decide_eq_true hd).1.symm.trans s2))

end Aggregate.Iop.Mod.Fidelity
