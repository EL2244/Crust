import Aggregate.Circuit.Proof.Fidelity.Fold
import Aggregate.Circuit.Proof.Fidelity.ShownOuter
import Aggregate.Circuit.Proof.Fidelity.ShownPath
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.MessageClaim Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events Aggregate.Iop.FoldGame
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : DB (Cell sorts) sorts.Val}

noncomputable abbrev foldOf (p : Play β) (L : ℕ → InnerClaims E4) : FoldGame.Fold sorts E4 :=
  ⟨p.y.pinned, (List.range p.y.pinned.k).map p.dg, L⟩

structure Got (p : Play β) (c : ℕ) (l : InnerRows Q β) (L : InnerClaims E4) : Prop where
  hashed : l.hashed.map (vk p.σ) =
    p.y.kind.pre.map Fields.word ++ (l.hashed.drop p.y.kind.pre.length).map (vk p.σ)
  forces : Forces (unit p.u) p.y.kind.cls p.y.kind.clearAt p.y.kind.steps p.y.pinned.MU p.y.pinned.M
    p.y.pinned.Cz p.y.pinned.key (fun i => p.σ (stmt (16 + i)))
    ((l.hashed.drop p.y.kind.pre.length).map (vk p.σ)) (p.bm c) (List.ofFn (p.dg c))
    { p.y.ran (unit p.u) p.σ l.left with left := L }
  climbs : Climbs (unit p.u) (fun i => p.σ (stmt (16 + i))) (fun i => p.σ (stmt (9 + i)))
    (hashK (unit p.u) (fun i => p.σ (stmt (16 + i))) 0x1d (l.hashed.map (vk p.σ)))
    ((List.range p.y.levels).map fun l => if (p.shard c).testBit l then 1 else 0)
    (l.kids.map (·.map (vk p.σ)))

theorem hold_word {σ : ℕ → K} {l : List (Lc Q)} {w : List K} (h : Hold σ l w) :
    ∀ a ∈ l, IsWord σ a := fun a ha => by
  have : ev σ a ∈ w.map (algebraMap K Q) := h ▸ List.mem_map_of_mem ha
  obtain ⟨k, -, e⟩ := List.mem_map.1 this
  rw [IsWord, vk_eq e.symm, e]

theorem claim_map {R E : Type} [Field R] [Field E] (φ : R →+* E) {MU M Cz ln c : ℕ}
    {L' : InnerClaims R} {L : InnerClaims E} (hzo : ∀ i < ln, φ (L'.zo i) = L.zo i)
    (hzc : ∀ i < 20, φ (L'.zc i) = L.zc i) (x : Fin (MU + M + 6)) :
    φ ((claim MU M Cz ln c L' 5).1 x) = (claim MU M Cz ln c L 5).1 x := by
  have hb : ∀ t i, φ (MessageClaim.bits t i) = MessageClaim.bits t i := fun t i => by
    unfold MessageClaim.bits ClaimFold.bit; split_ifs <;> simp
  have hx := x.2
  simp only [claim, point, pad, rowOf, selOf,
    OfNat.ofNat_ne_zero, if_false, lt_irrefl]
  split_ifs <;> first
    | exact hb _ _
    | exact map_zero _
    | exact hzo _ (by omega)
    | exact hzc _ (by omega)

theorem at_of_map {σ : ℕ → K} {l : List (Lc Q)} {n : ℕ} {f : ℕ → E4}
    (h : l.map (Walk.val embAlg σ) = (List.range n).map f) :
    l.length = n ∧ ∀ i < n, embAlg (ev σ (l.getD i [])) = f i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
    List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.some.injEq] at this
  rw [List.getD_eq_getElem _ _ (hl ▸ hi)]; exact this

theorem at_of_ofFn {σ : ℕ → K} {l : List (Lc Q)} {n : ℕ} {f : Fin n → E4}
    (h : l.map (Walk.val embAlg σ) = List.ofFn f) (k : Fin n) : Walk.val embAlg σ (l.getD k []) = f k := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have := congrArg (fun l => l[k.1]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, dif_pos k.2,
    List.getElem?_eq_getElem (hl ▸ k.2 : k.1 < l.length), Option.map_some, Option.some.injEq] at this
  rw [List.getD_eq_getElem _ _ (hl ▸ k.2)]
  exact this

theorem message_point (u : (ℕ → K) → ℕ → K) {σ : ℕ → K} (h1 : σ (stmt 0) = 1) {MU M Cz ln c : ℕ} {slot row : List (Lc Q)}
    {L : InnerClaims E4} (hs : slot.map (Walk.val embAlg σ) = (List.range ln).map L.zo)
    (hr : row.map (Walk.val embAlg σ) = (List.range 20).map L.zc)
    (hfit : pointFits ⟨MU, M, 4⟩ slot row c = true) :
    (stackPoint ops ⟨MU, M, 4⟩ slot row c).map (Walk.val embAlg σ) =
      List.ofFn (claim MU M Cz ln c L 5).1 := by
  obtain ⟨rfl, hzo⟩ := at_of_map hs
  obtain ⟨h20, hzc⟩ := at_of_map hr
  let L' : InnerClaims Q :=
    ⟨fun i => ev σ (slot.getD i []), fun i => ev σ (row.getD i []), 0, 0, 0, 0, 0, 0, 0⟩
  have e : (stackPoint ops ⟨MU, M, 4⟩ slot row c).map (ev σ) = _ :=
    point_sound K Q (unit u) σ MU M Cz c slot row L' h1 h20 hfit (fun _ _ => rfl) fun _ _ => rfl
  have key := claim_map embAlg.toRingHom (MU := MU) (M := M) (Cz := Cz) (c := c) (L' := L') (L := L)
    hzo hzc
  rw [← funext key]
  have : Walk.val embAlg σ = embAlg ∘ ev σ := rfl
  rw [this, ← List.map_map, e, List.map_ofFn]
  rfl

theorem claim_five {E : Type} [Field E] (MU M Cz ln c c' : ℕ) (L : InnerClaims E) {i : ℕ} (hi : i < 5) :
    claim MU M Cz ln c L i = claim MU M Cz ln c' L i := by
  unfold claim; rw [if_pos hi, if_pos hi]

theorem folds_cast {X : Model K Q} {MU M Cz S salt lv kk} {J J' : ℕ} (h : J = J')
    {P : Fin J → Fin (MU + M + 6) → E4} {v : Fin J → E4} {P' : Fin J' → Fin (MU + M + 6) → E4}
    {v' : Fin J' → E4} (hP : ∀ j, P j = P' (j.cast h) ∧ v j = v' (j.cast h)) {out m}
    (hf : Fold.Folds X embAlg MU M Cz S salt lv kk P v out m) :
    Fold.Folds X embAlg MU M Cz S salt lv kk P' v' out m := by
  subst h
  obtain rfl : P = P' := funext fun j => (hP j).1
  obtain rfl : v = v' := funext fun j => (hP j).2
  exact hf

theorem got_all {p : Play β} (hF : p.y.Forced) (hS : p.y.pinned.Ok) (hM : Meets p) :
    ∃ L : ℕ → InnerClaims E4, (∀ c < p.y.pinned.k, ∃ l ∈ p.y.whole.1.1[c]?, Got p c l (L c)) ∧
      Fold.Folds (unit p.u) embAlg p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.S
        (fun i => p.σ (stmt (16 + i))) (Fields.word 65535)
        (List.ofFn p.y.pinned.name ++ ((List.range p.y.pinned.k).map p.dg).flatMap List.ofFn)
        (foldOf p L).P (foldOf p L).v
        (Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6))
        (view (unit p.u) p.σ p.y.whole.1.2) := by
  have H : OuterAt (unit p.u) p.σ p.y.dims p.y.stack _ _ p.y.whole.1 := outer_at (X := unit p.u)
    p.y.dims p.y.stack (fun _ => p.y.verify) (Fold.fold ops p.y.stack p.y.pinned.Cz) _ _
    (fun _ dg cm bm _ => hF p.u p.σ dg cm bm)
    (fun level key claims => Fold.fold_all.1 K Q E4 (unit p.u) embAlg p.σ _ _ _ level key claims
      wd_zero) hM.good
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
  have ex : (foldClaims (unit p.u).O p.y.stack outs)[j] = x :=
    Option.some.inj ((List.getElem?_eq_getElem j.2).symm.trans (e.trans hx))
  have key := at_of_ofFn e1
  subst ex
  exact ⟨funext key, e2⟩

theorem chunks_len {α γ : Type} (n : ℕ) : ∀ (f : ℕ) (l : List α) (l' : List γ), l.length = l'.length →
    (chunks n f l).map List.length = (chunks n f l').map List.length
  | 0, _, _, _ => rfl
  | f + 1, [], [], _ => rfl
  | f + 1, a :: l, b :: l', h => by
    simp only [chunks, List.isEmpty_cons, Bool.false_eq_true, if_false, List.map_cons, List.length_take, h]
    rw [chunks_len n f ((a :: l).drop n) ((b :: l').drop n) (by simp only [List.length_drop, h])]
  | _ + 1, [], _ :: _, h => by cases h
  | _ + 1, _ :: _, [], h => by cases h

theorem chunks_flat {α : Type} {n : ℕ} (hn : 0 < n) : ∀ (f : ℕ) (l : List α), l.length ≤ f →
    (chunks n f l).flatten = l
  | 0, l, h => (List.eq_nil_of_length_eq_zero (by omega)).symm
  | f + 1, [], _ => rfl
  | f + 1, a :: l, h => by
    simp only [chunks, List.isEmpty_cons, Bool.false_eq_true, if_false, List.flatten_cons]
    rw [chunks_flat hn f _ (by simp at h ⊢; omega), List.take_append_drop]

theorem fill_inj : ∀ {a b : List (List K)}, a.map List.length = b.map List.length →
    a.map fill = b.map fill → a = b
  | [], [], _, _ => rfl
  | x :: _, y :: _, h, e => by
    simp only [List.map_cons, List.cons.injEq] at h e
    rw [List.append_inj_left e.1 h.1, fill_inj h.2 e.2]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h

theorem pieces_len {J n : ℕ} {P P' : Fin J → Fin n → E4} {v v' ls ls'}
    (h : Fold.Spelled limbs embAlg P v ls) (h' : Fold.Spelled limbs embAlg P' v' ls') :
    (Fold.pieces ls).map List.length = (Fold.pieces ls').map List.length := by
  have one : ∀ {P : Fin J → Fin n → E4} {v ls}, Fold.Spelled limbs embAlg P v ls → ∀ j,
      ((chunks 4 (ls j).length (ls j)).map List.flatten).map List.length =
        ((chunks 4 (n + 1) (List.range (n + 1))).map List.length).map (4 * ·) := by
    intro P v ls h j
    obtain ⟨l1, l4, -⟩ := Fold.spelled_len h j
    rw [← chunks_len 4 (n + 1) (ls j) _ (by simp [l1]), l1, List.map_map, List.map_map]
    exact List.map_congr_left fun g hg => Fold.length_flatten4 g fun e he =>
      l4 e ((Fold.mem_chunks (by norm_num) _ _ g hg).2.2 e he)
  unfold Fold.pieces
  rw [List.map_flatMap, List.map_flatMap, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map,
    List.flatMap_map]
  exact List.flatMap_congr fun j _ => (one h j).trans (one h' j).symm

theorem name_of (j : K) (name : sorts.Dig) (rest : List K) (f : ℕ) (ps : List (List K)) (i : Fin 7) :
    (((chunks 16 (f + 1) (j :: (List.ofFn name ++ rest)) ++ ps).map fill).headD []).getD (i + 1) 0 =
      name i := by
  have hi := i.2
  simp only [chunks, List.isEmpty_cons, Bool.false_eq_true, if_false, List.cons_append, List.map_cons,
    List.headD_cons, fill, List.take_succ_cons, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_take, List.getElem_append_left (by simp), List.getElem_ofFn]

theorem flat_inj : ∀ {a b : List sorts.Dig}, a.length = b.length →
    a.flatMap List.ofFn = b.flatMap List.ofFn → a = b
  | [], [], _, _ => rfl
  | x :: _, y :: _, h, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    rw [List.ofFn_injective e1, flat_inj (Nat.succ.inj h) e2]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h

theorem flat_len (a : List sorts.Dig) : (a.flatMap List.ofFn).length = 7 * a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega

theorem opening_eq (ok : Ok ys d) {p : Play β} {L : ℕ → InnerClaims E4} {m : sorts.Msg}
    (h : Opens ys m (foldOf p L)) : ∃ L', (foldReader ys).opening m =
      some ⟨6 * p.y.pinned.k, p.y.pinned.name, (foldOf p L').dgs, L'⟩ ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  have ex : ∃ f, Opens ys m f := ⟨_, h⟩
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

structure FoldShown (ys : List (System β)) (d : Doms) (D : DB (Cell sorts) sorts.Val) (p : Play β)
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
    let acc := Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6)
    acc.1 = s.Q ∧ acc.2 * ClaimFold.weight p.y.pinned.S s.γ (foldOf p L).P s.Q = s.claim

theorem fold_shown {eA} (ok : Ok ys d) {p : Play β} (hR : Ruled ys d eA D p) (hM : Meets p)
    (hC : Recorded d D p) : ∃ L L' : ℕ → InnerClaims E4,
      (∀ c < p.y.pinned.k, ∃ l ∈ p.y.whole.1.1[c]?, Got p c l (L c)) ∧ FoldShown ys d D p L' ∧
      (foldOf p L').P = (foldOf p L).P ∧ (foldOf p L').v = (foldOf p L).v := by
  obtain ⟨hS, -, -, -, hF⟩ := ok.systems _ hR.system.1
  obtain ⟨L, hL, hf⟩ := got_all hF hS hM
  obtain ⟨-, -, -, -, -, hl, ha⟩ := hC
  have ha := fun c hc => ha c (List.mem_append_right _ hc)
  generalize view (unit p.u) p.σ p.y.whole.1.2 = m at hf hl
  obtain ⟨s1, s2, s3⟩ := lists_start hl
  obtain ⟨ls, rs, a1, -, a3, a4⟩ := (Fold.fold_all.2.2.1 K Q E4 (unit p.u) embAlg sorts (foldOf p L) _ _ _
    _ m hf).1
  obtain ⟨L', o1, o2, o3⟩ := opening_eq ok (p := p) (L := L) (m := p.fold.start.msg)
    ⟨List.mem_map_of_mem hR.system.1, by simp, ls, a1, by
      rw [a4, List.getLast?_concat, Option.map_some, Option.some.injEq] at s3
      rw [← s3, List.map_reverse, List.reverse_reverse]; rfl⟩
  have hf' := hf
  rw [← o2, ← o3] at hf'
  have := (Fold.fold_all.2.2.1 K Q E4 (unit p.u) embAlg sorts (foldOf p L') _ _ _ _ m hf').2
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

end Aggregate.Iop.Fidelity.Shown
