import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeHandParts
/-! # The model's hand-off and the values that it takes -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s : Rec c} {T T' : Tab c} {C C' : Cells c} {x : Code c}
  {t t' : Trace c} {B B' : Back c} {n : ℕ} {e : Entry c} {o : KeyOut c.p lock slots} {τ : Bool}

theorem hand_each {ok} {β : Type} : ∀ {m : ℕ} {f : Fin m → Host c β}, (∀ i, AsksOnly ok (f i)) → AsksOnly ok (each m f)
  | 0, _, _ => trivial
  | _ + 1, _, h => (h 0).bind fun _ => (hand_each fun i => h _).bind fun _ => trivial
theorem hand_mapM {ok} {α β : Type} {f : α → Host c β} : ∀ {l : List α}, (∀ a ∈ l, AsksOnly ok (f a)) → AsksOnly ok (l.mapM f)
  | [], _ => trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind fun _ => (hand_mapM fun b hb => h b (List.mem_cons_of_mem _ hb)).bind fun _ => trivial
/-- A hand-off asks for the streams of its own label alone. -/
theorem hand_asks {O key pk outs named} {rq : Engine.Request c.p} (h1 : s.batches[n]? = some (procOf O key e pk))
    (h2 : helperKey GyreHelped.expand slots ω s e.j e.r = some o)
    (p : (procOf O key e pk).signAt GyreHelped.expand ω (procOf O key e pk).view = .pass outs) (I : List (Fin e.t)) (hI : rq.groups = I.map (·.val)) :
    AsksOnly (fun z => ∃ g ∈ rq.groups, ∃ j ∉ c.Cs, z = .stream ⟨e.rid, rq, I.map fun i => pubOf (outs i)⟩ g e.j j)
      (answer H GyreHelped.expand slots ω (.handoff n rq named) s : Host c _) := by
  have h2' : helperKey GyreHelped.expand slots ω s e.j (procOf O key e pk).run = some o := h2
  have f1 : (procOf O key e pk).party = .inl e.j := rfl
  have f2 : (procOf O key e pk).nonces = some e.ns := rfl
  simp only [answer, answerWith, h1, f1, f2, p, h2']
  have el : (rq.groups.map fun g => ((if h : g < (procOf O key e pk).task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD
      fun _ => (true, 0)) = I.map fun i => pubOf (outs i) := by
    rw [hI, List.map_map]
    exact List.map_congr_left fun i _ => by rw [Function.comp, dif_pos (show i.val < (procOf O key e pk).task.val from i.2)]; rfl
  rw [el]
  split_ifs
  · refine AsksOnly.bind (hand_mapM fun g hg => ?_) fun _ => trivial
    refine AsksOnly.bind (hand_each fun j => ?_) fun _ => trivial
    split_ifs with _ hc
    exacts [trivial, ⟨⟨g, hg, j, hc, rfl⟩, fun _ => trivial⟩, trivial]
  · trivial
/-- What a hand-off adds to the table. -/
theorem hand_fill {w : Where c} {z : Inp} {r S lab a} {G : List ℕ} (w1 : w.labelIn = some <$> use (.dig z)) (w2 : w.S = S) (w3 : w.run = some r)
    {α : Type} {P : Host c α} (al : AsksOnly (fun y => ∃ g ∈ G, ∃ j ∉ c.Cs, y = .stream lab g a j) P) {v}
    (h : Go D.u τ (serveT (cached w) P T) t (v, T') t') : ∀ y u, T' y = some u → T y = some u ∨ ∃ g ∈ G, ∃ j ∉ c.Cs, y = .stream lab g a j ∧
      (τ → HEq u (shareIn S (D.u (.hid r (.val (maskAt zeroKey a j (D.u (.dig z)) g).inp))))) := by
  refine cached_keep (fun T₁ _ => ∀ y u, T₁ y = some u → T y = some u ∨ ∃ g ∈ G, ∃ j ∉ c.Cs, y = .stream lab g a j ∧
      (τ → HEq u (shareIn S (D.u (.hid r (.val (maskAt zeroKey a j (D.u (.dig z)) g).inp)))))) ?_ al (fun _ _ h => .inl h) h
  rintro _ T₁ t₁ u t₂ ⟨g, hg, j, hj, rfl⟩ - old go y u' hy
  by_cases m : y = .stream lab g a j
  · subst m
    rw [update_self] at hy
    cases hy
    refine .inr ⟨g, hg, j, hj, rfl, fun ht => ?_⟩
    simp only [Where.raw, w1, w2, w3] at go
    obtain ⟨l, t₃, g1, g2⟩ := go_bind.1 go
    obtain ⟨l', g0, rfl⟩ := (go_map (p := use (.dig z))).1 g1
    obtain ⟨rfl, -⟩ := go_use.1 g0
    obtain ⟨y, g3, rfl⟩ := go_map.1 g2
    rw [(go_fresh.1 g3).1 ht]
  · exact old y u' (by rwa [update_of_ne m] at hy)
theorem hand_number {a : ℕ} (h : a < 2 ^ 32) : number (le 4 a) = a := by rw [number_le, Nat.mod_eq_of_lt (by omega)]
theorem hand_pair {l : Bytes} (hl : l = label "hand-off" ∨ l = label "mac") (a : Fin c.M) (j : Fin c.N) (k₀ : Bytes) (rest : List Bytes) :
    pairOf c (l, k₀ :: le 4 a :: le 4 j :: rest) = some (.inl a, .inr j) := by
  have e1 := hand_number (helper_lt a)
  have e2 := hand_number (holder_lt j)
  unfold pairOf
  dsimp only
  rw [if_neg (by rcases hl with rfl | rfl <;> decide), if_neg (by rcases hl with rfl | rfl <;> decide),
    if_neg (by rcases hl with rfl | rfl <;> decide), if_pos hl]
  simp only [List.getD_cons_succ, List.getD_cons_zero, e1, e2, a.2, j.2, dif_pos, Option.bind_some, Option.map_some, Fin.eta]
theorem hand_hidMask (S : D.Sound) {r} {a : Fin c.M} {j : Fin c.N} (ha : a ∉ c.Ch) (hj : j ∉ c.Cs) (l : Dig) (g : Fq) :
    flat (D.u (.hid r (.val (maskAt zeroKey a j l g).inp))) = GyreHelped.masks D.O (ofFn (D.key r (.inl a) (.inr j))) a j l g := by
  have := eq_of_heq (S.hid r (maskAt zeroKey a j l g) _ _ (hand_pair (.inl rfl) a j _ _) ha hj)
  exact congrArg flat this
theorem hand_hidMac (S : D.Sound) {r} {a : Fin c.M} {j : Fin c.N} (ha : a ∉ c.Ch) (hj : j ∉ c.Cs) (l : Dig) :
    D.u (.hid r (macAt zeroKey a j l)) = D.g (macAt (ofFn (D.key r (.inl a) (.inr j))) a j l) :=
  eq_of_heq (S.hid r (macAt zeroKey a j l) _ _ (hand_pair (.inr rfl) a j _ _) ha hj)
theorem hand_zero {r} {x y : Role c.p} (hx : ¬ x.Bad) (hy : ¬ y.Bad) : ofFn (D.zero r x y) = zeroKey := by
  rw [Lot.zero, keysOf, if_neg (not_or.2 ⟨hx, hy⟩)]; rfl
theorem hand_shareIn {S : List (Fin c.N)} (nd : S.Nodup) (y : Stream) : Share.flat S (shareIn S y) = Share.flat S (Share.of S (flat y)) := by
  refine flat_tags S fun i hi => ?_
  have : S.idxOf i < 1024 := by
    have h1 := List.idxOf_lt_length_iff.2 hi
    have h2 := nd.length_le_card
    have h3 := c.valid.1.2.2
    rw [Fintype.card_fin] at h2
    omega
  rw [elemsAt, if_pos hi, lockPlace, if_pos ⟨hi, this⟩]
theorem hand_flat {r} {q : GyreHelped.Request} (R : q.Rules (c.setting r 0)) (v : ℕ → Fq) {i} (lt : i < (c.setting r 0).width) :
    (Share.flat (q.S (c.setting r 0)) (Share.of (q.S (c.setting r 0)) v)).getD i 0 = v i := by
  have f := R.facts
  erw [Share.flat_of f.2.2.2.2.1]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, f.2.2.1]; exact lt), List.getElem_map, List.getElem_range]
/-- The crate's values are the model's messages. -/
theorem hand_values {q : GyreHelped.Request} {l : Dig} {outs : Fin e.t → Circuit.Out c.k Fq} {out : List (Share c.N)} {rq : Engine.Request c.p}
    {S : List (Fin c.N)} (hS : S = q.S (c.setting e.r 0)) (R : q.Rules (c.setting e.r 0)) (h1 : rq.signers = (requestOf e.r q).signers) (h2 : rq.level = q.level) (I : List (Fin e.t))
    (msgs : List.Forall₂ (fun (i : Fin e.t) msg => ∃ rs : Fin c.N → Share c.N, msg = Deal.handoffSent rq.signers
      ((outs i).xi, (outs i).x, Layer.packE (outs i).e, Layer.packMask (fun a => ((outs i).m a).value),
        fun a => if a ∈ rq.signers then Layer.dot lock (fun b => slots.elt (o.levels rq.level a b))
          (lock.pack (Layer.packE (outs i).e, (outs i).xi, (outs i).x)) else 0) rs ∧
      ∀ j ∈ S, ∀ p < (c.setting e.r 0).width, ((rs j).flat S).getD p 0 =
        GyreHelped.masks D.O (ofFn (D.key e.r (.inl e.j) (.inr j))) e.j j l (i.val : Fq) p) I out) :
    (I.flatMap fun i => (senderOf D.key e o outs).sent D.O q l i.val (readyOf (outs i))) = out.flatMap (Share.flat S) := by
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by rw [List.length_map, List.length_map, msgs.length_eq]) fun a a1 a2 => ?_)
  rw [List.length_map] at a1 a2
  obtain ⟨rs, em, hr⟩ := (List.forall₂_iff_get.1 msgs).2 a a1 a2
  rw [List.getElem_map, List.getElem_map, show out[a] = _ from em, h1, h2]
  subst hS
  refine (sent_flat _ (senderOf D.key e o outs) (q := q) R _ _ _ _ rs (flat_tags _ fun j hj => ?_) hr).symm
  rw [if_pos (mem_signers.2 hj), show q.level = c.l from requestOf_level R]; rfl
/-- The points that a sender reads. -/
def handList (D : Lot c) (r : Run c.p) (a : Fin c.M) (S : List (Fin c.N)) (G : List Fq) (l : Dig) : List (Point × Bool) :=
  (G.flatMap fun g => (S.filter (· ∈ c.Cs)).map fun j => (maskAt (ofFn (D.zero r (.inl a) (.inr j))) a j l g, false)) ++
    S.map fun j => (macAt (ofFn (D.zero r (.inl a) (.inr j))) a j l, decide (j ∉ c.Cs))
theorem hand_mask {r a S G l g} {j : Fin c.N} (hg : g ∈ G) (hj : j ∈ S) (hc : j ∈ c.Cs) :
    GyreHelped.masks (oraclesOf (D.fetched r (handList D r a S G l))) (ofFn (D.zero r (.inl a) (.inr j))) a j l g =
      GyreHelped.masks D.O (ofFn (D.zero r (.inl a) (.inr j))) a j l g := by
  have : D.fetched r (handList D r a S G l) (maskAt (ofFn (D.zero r (.inl a) (.inr j))) a j l g) = _ :=
    fetched_hit (own := false) (List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨hj, decide_eq_true hc⟩, rfl⟩⟩))
      fun o ho => by
        rcases List.mem_append.1 ho with ho | ho
        · obtain ⟨_, -, ho⟩ := List.mem_flatMap.1 ho
          obtain ⟨_, -, ho⟩ := List.mem_map.1 ho
          exact (Prod.mk.inj ho).2.symm
        · obtain ⟨j', -, ho⟩ := List.mem_map.1 ho
          cases ho
  exact congrArg flat this
theorem hand_mac (Z : D.Sound) {r} {a : Fin c.M} (ha : a ∉ c.Ch) {S G l} {j : Fin c.N} (hj : j ∈ S) :
    GyreHelped.mac D.O (ofFn (D.key r (.inl a) (.inr j))) a j l =
      GyreHelped.mac (oraclesOf (D.fetched r (handList D r a S G l))) (ofFn (D.zero r (.inl a) (.inr j))) a j l := by
  have : D.fetched r (handList D r a S G l) (macAt (ofFn (D.zero r (.inl a) (.inr j))) a j l) = _ :=
    fetched_hit (List.mem_append_right _ (List.mem_map.2 ⟨j, hj, rfl⟩)) fun o ho => by
      rcases List.mem_append.1 ho with ho | ho
      · obtain ⟨_, -, ho⟩ := List.mem_flatMap.1 ho
        obtain ⟨_, -, ho⟩ := List.mem_map.1 ho
        cases ho
      · obtain ⟨j', -, ho⟩ := List.mem_map.1 ho
        simp only [macAt, Prod.mk.injEq, Point.mac.injEq, List.cons.injEq] at ho
        rw [← ho.2, Fin.ext (le4_inj (holder_lt _) (holder_lt _) ho.1.2.2.2.1)]
  refine congrArg ofFn (Eq.trans ?_ this.symm)
  by_cases hc : j ∈ c.Cs
  · rw [if_neg (by simpa using hc), Z.bad _ _ (.inr j) (.inr hc)]; rfl
  · rw [if_pos (by simpa using hc), hand_zero (x := .inl a) (y := .inr j) ha hc, hand_hidMac Z ha hc]; rfl
/-- A helper that has sent a label has spent its groups. -/
theorem hand_spent (r : Reach ω s) {O key pk} (h1 : s.batches[n]? = some (procOf O key e pk)) {lab : Label c.p} (hl : lab.rid = e.rid)
    (sd : (e.j, Said.label lab) ∈ s.said) : ∀ g ∈ lab.req.groups, (n, g) ∈ s.spent := by
  obtain ⟨-, _, -, _, -, -, -, h, -⟩ := r.core.said _ _ sd
  obtain ⟨j, e1, -, -, e2, -⟩ := r.basic.batches n _ h1
  obtain rfl : e.j = j := Sum.inl.inj e1
  intro g hg
  have := (h g hg).2
  rwa [hl, show (e.rid.nonces e.j).val = n from e2 _ rfl] at this
end Refine.GyreHelpedBatch.Play.Hashed
