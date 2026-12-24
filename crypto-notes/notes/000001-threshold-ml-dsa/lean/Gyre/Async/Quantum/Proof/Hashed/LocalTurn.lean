import Gyre.Async.Quantum.Proof.Hashed.LocalRead
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out}
  {τ : Place (V L) → V L} {π : PadName L → V L} {h h' : In (V L) → Ans L} {U : In (V L) → Prop} {x : Proc ℕ (V L)}
  {way : Way (V L)} {b : Async.Local ℕ (V L)} {c c' : Ctx Fq (V L) ℕ}
structure Family (G : (In (V L) → Ans L) → Ctx Fq (V L) ℕ) (h : In (V L) → Ans L) : Prop where
  alike : ∀ h', Alike (G h) (G h')
  digestW : ∀ {h' dg}, h' (.kings dg) = h (.kings dg) → (G h').digestW dg = (G h).digestW dg
  hd : ∀ {h' s i Hd}, On h (ptsD h s i Hd) h' → Luck.HdAgree (G h) (G h') s i Hd.prev Hd.N Hd.roots Hd.masked
  colW : ∀ {h' s i prev N ro}, h' (zero s i prev N ro) = h (zero s i prev N ro) →
    (G h').colW s i prev N (ro.take s.n) = (G h).colW s i prev N (ro.take s.n)
  masked : ∀ {h' s i prev N ro}, h' (zero s i prev N ro) = h (zero s i prev N ro) →
    h' (one h s i prev N ro) = h (one h s i prev N ro) → ∀ y,
    Turned h (h (one h s i prev N ro)) 2 ((G h).masked s i prev N ro y) ((G h').masked s i prev N ro y) h'
  check : ∀ {h' s st j dg η pub a y}, h' (.kings dg) = h (.kings dg) →
    h' (.check s st j dg.deal (h (.kings dg)).1 [a]) = h (.check s st j dg.deal (h (.kings dg)).1 [a]) →
    Turned h (h (.check s st j dg.deal (h (.kings dg)).1 [a])) 1 ((G h).chkMasked s η pub st j dg a y)
      ((G h').chkMasked s η pub st j dg a y) h'
  weight : ∀ {h' s st j hs} {pub : Pub ℕ (V L)}, h' (.prove s pub.deals st j hs) = h (.prove s pub.deals st j hs) →
    (G h').weight s pub.deals st j hs = (G h).weight s pub.deals st j hs
  mul : ∀ {h' s st j hs ts ys} {pub : Pub ℕ (V L)}, h' (.prove s pub.deals st j hs) = h (.prove s pub.deals st j hs) →
    h' (.next (h (.prove s pub.deals st j hs)).1 1 ts) = h (.next (h (.prove s pub.deals st j hs)).1 1 ts) → ∀ y,
    Turned h (h (.next (h (.prove s pub.deals st j hs)).1 1 ts)) 2 ((G h).mulMasked s ys pub st j hs ts y)
      ((G h').mulMasked s ys pub st j hs ts y) h'
theorem family (hp : p.Ok) : Family (gm p u H τ π) h :=
  ⟨fun _ => alike, digestW_on, hd_on hp, colW_on, fun e e' => masked_turned hp e e', chk_turned hp, weight_on, mul_turned⟩
variable {G : (In (V L) → Ans L) → Ctx Fq (V L) ℕ} (F : Family G h)
include F
theorem chain_in_turn (hb : ∀ s n keys N, b ≠ .deal (.deal s n keys N)) :
    Adapt (fun h => chainPts p h (G h) x b) h fun h' => Early b = false → Front p h (G h) x way b h' := by
  have al := F.alike
  have any {α : Type} {o : Option α} {f : α → (In (V L) → Ans L) → List (In (V L))} {A} (a : ∀ y, o = some y → Adapt (f y) h A) :
      Adapt (fun h => (o.map (f · h)).getD []) h A := by
    cases o with
    | none => exact adapt_const []
    | some y => exact a y rfl
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try exact adapt_const []
  · cases a <;> try exact adapt_const []
    case deal s n keys N => exact absurd rfl (hb s n keys N)
    case good => exact (ptsD_adapt _ _ _).mono fun _ _ => trivial
    all_goals exact any fun _ _ => (ptsD_adapt _ _ _).mono fun _ _ => trivial
  · cases a <;> try exact adapt_const []
    case take => exact adapt_const _
    case check s st =>
      refine Adapt.congr (g := fun h' => (((G h).live x s).bind fun y => ((G h).mulOn .none x s st 1).bind fun pub =>
        (x.heldDigest s st).map fun dg => ptsK h' s st y.1 ((G h').checkOn .none s pub st y.1 dg ((G h).myPt x s))).getD [])
        ?_ rfl fun h' _ => by simp only [chainPts, (al h').live, (al h').mulOn, (al h').myPt]
      rcases (G h).live x s with _ | y <;> rcases (G h).mulOn .none x s st 1 with _ | pub <;> try exact adapt_const []
      refine any fun dg _ => Adapt.cons (fun _ _ => rfl) (Adapt.cons (fun h' o => ?_) (chain_adapt fun h' o => ?_))
      · simp only [checkOn, mkCheck, o.2, (al h').chkOn (F.digestW o.2)]
      · simp only [checkOn, mkCheck, o.1.2, (al h').chkOn (F.digestW o.1.2), (al h').shapeOn, (al h').wires]
        refine ⟨o.2, ?_⟩
        split_ifs
        · exact F.check o.1.2 o.2
        · exact ⟨rfl, fun _ _ => rfl⟩
    case endsShow s st run j =>
      rcases run with _ | _ | _ <;> try exact adapt_const []
      exact any fun _ _ => (ptsK_adapt _ _ _ _).mono fun _ _ => trivial
    case proofEcho s st run j =>
      rcases run with _ | _ | _ | _ <;> try exact adapt_const []
      refine Adapt.congr (g := fun h' => (((G h).mulOn .none x s st 2).bind fun pub =>
        (x.firstProof s st 2 j).map (ptsM h' s pub.deals st j)).getD []) ?_ rfl fun h' _ => by simp only [chainPts, (al h').mulOn]
      rcases (G h).mulOn .none x s st 2 with _ | pub
      · exact adapt_const []
      exact any fun _ _ => (ptsM_adapt _ _ _ _ _).mono fun _ _ => trivial
    case mulSend s st salts =>
      refine Adapt.congr (g := fun h' => ((((G h).live x s).filter fun _ => ((G h).actMulSend .none x s st salts).isSome).bind fun y =>
        ((G h).gate .none x s st 2).map fun pub => ptsM h' s pub.deals st y.1 (pfOf (digs p h' h') (G h') x s st salts y.1 pub)).getD [])
        ?_ chain_send fun h' _ => by simp only [chain_send, (al h').live, (al h').send, (al h').gate]
      rcases hy : (G h).live x s with _ | y
      · exact adapt_const []
      by_cases hs : ((G h).actMulSend .none x s st salts).isSome <;> simp only [Option.filter_some, hs, if_true, Option.bind_some]
      swap
      · exact adapt_const []
      refine any fun pub hv => Adapt.cons (fun h' o => ?_) (Adapt.cons (fun h' o => ?_) (chain_adapt fun h' o => ?_))
      · simp only [pfOf, (o rfl).hs (al h') hy hv hs]
      · have e0 := o.2
        simp only [pfOf] at e0
        simp only [pfOf, (o.1 rfl).hs (al h') hy hv hs, e0, F.weight e0, tsOf_on (al h')]
      · have e0 := o.1.2
        have e1 := o.2
        simp only [pfOf] at e0 e1
        simp only [pfOf, (o.1.1 rfl).hs (al h') hy hv hs, e0, e1, F.weight e0, tsOf_on (al h'), (al h').shapes, (al h').wires,
          (al h').myPt, true_and]
        exact F.mul e0 e1 _
theorem deal_in_turn {s n keys N} (hb : b = .deal (.deal s n keys N)) : Adapt (fun h => (chainPts p h (G h) x b).take 1 ++
    totPts p h (G h) x b ++ (chainPts p h (G h) x b).drop 1) h (Front p h (G h) x way b) := by
  subst hb
  have al := F.alike
  rcases hy : (G h).live x s with _ | y
  · exact (adapt_const []).congr (by simp [chainPts, totPts, sums, hy]) fun h' _ => by simp [chainPts, totPts, sums, (al h').live, hy]
  by_cases hs : ((G h).actDeal .none x s n keys N).isSome
  swap
  · exact (adapt_const []).congr (by simp [chainPts, totPts, sums, hy, hs]) fun h' _ => by
      simp only [chainPts, totPts, sums, (al h').live, (al h').deal, hy, Option.filter_some, hs]; rfl
  rcases hv : (G h).prevFor .none x s n with _ | prev
  · exact (adapt_const []).congr (by simp [chainPts, totPts, sums, hv]) fun h' _ => by simp [chainPts, totPts, sums, (al h').prevFor, hv]
  let Hd h' := header (digs p h' h') (G h') s y.1 prev N keys y.2
  have form h' : (chainPts p h' (G h') x (.deal (.deal s n keys N))).take 1 ++ totPts p h' (G h') x (.deal (.deal s n keys N)) ++
      (chainPts p h' (G h') x (.deal (.deal s n keys N))).drop 1 = zero s y.1 prev N (Hd h').roots ::
        (sumPts p h' s (totals (G h') ((G h').weighs s y.1 (Hd h')) s y.1 prev N keys y.2) ++ one h' s y.1 prev N (Hd h').roots ::
          linkPts h' (h' (one h' s y.1 prev N (Hd h').roots)) 2 ((Hd h').masked.take 58)) := by
    simp only [chainPts, totPts, sums, (al h').live, (al h').deal, (al h').prevFor, hy, hv, Option.filter_some, hs, if_true,
      Option.bind_some, Option.map_some, Option.getD_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  refine Adapt.congr ?_ (form h) fun h' _ => form h'
  have R {h'} (o : Front p h (G h) x way (.deal (.deal s n keys N)) h') (e : h' (zero s y.1 prev N (Hd h).roots) =
    h (zero s y.1 prev N (Hd h).roots)) := roots_on (al h') (o.positions (al h') hy hv hs) (F.colW e)
  refine Adapt.cons (fun h' o => congrArg (fun r => In.deal s y.1 ⟨prev, N, r, [], []⟩) (o.positions (al h') hy hv hs))
    (Adapt.append (((sum_adapt _ _).mono fun _ _ => trivial).congr rfl fun h' o => by rw [(R o.1 o.2).1])
      (Adapt.cons (fun h' o => ?_) (chain_adapt fun h' o => ?_)))
  · rw [show (Hd h').roots = (Hd h).roots from (R o.1.1 o.1.2).2 o.2, one, o.1.2]
  · have e : (Hd h').roots = (Hd h).roots := (R o.1.1.1 o.1.1.2).2 o.1.2
    refine ⟨by rw [e, one, o.1.1.2]; exact o.2, ?_⟩
    have := F.masked o.1.1.2 o.2 ((G h).dealTot s y.1 prev N keys y.2)
    show Turned _ _ _ ((G h).masked s y.1 prev N (Hd h).roots _) ((G h').masked s y.1 prev N (Hd h').roots _) _
    rwa [e, (al h').dealTot]
omit F in
theorem tot_nil (hb : ∀ s n keys N, b ≠ .deal (.deal s n keys N)) : totPts p h c x b = [] := by
  cases b with
  | deal a => cases a <;> first | rfl | exact absurd rfl (hb _ _ _ _)
  | _ => rfl
omit F in
theorem way_in_turn : Adapt (fun h => wayPts p h c x way b) h fun _ => True := by
  refine ((adapt_flatMap _ fun z _ => ?_).append ((adapt_flatMap _ fun z _ => ?_).mono fun _ _ => trivial)).append
    ((adapt_flatMap _ fun z _ => ?_).mono fun _ _ => trivial)
  · dsimp only
    split_ifs
    · refine (leafPts_adapt _).append (((path_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => ?_)
      rw [stub_on (e.2 _ List.mem_cons_self), e.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    · exact adapt_const []
  · dsimp only
    split_ifs
    · exact Adapt.cons (fun _ _ => rfl) (((path_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [e.2])
    · exact adapt_const []
  · exact Adapt.cons (fun _ _ => rfl) (((path_adapt _ _ _).mono fun _ _ => trivial).congr rfl fun h' e => by rw [e.2])
theorem act_in_turn (k : Inv p (G h) h U x) : Adapt (fun h => actPts p h (G h) x way b) h fun _ => True := by
  have al := F.alike
  refine Adapt.append (Adapt.append (Adapt.append (Adapt.append (f := fun h => if Early b then chainPts p h (G h) x b else [])
    (g := fun h => wayPts p h (G h) x way b) ?_ ?_) (g := fun h => woodPts p h (G h) x way b) ?_) (g := fun h => vecPts (G h) x b)
    ((adapt_const _).congr rfl fun h' _ => by rw [vecPts, (al h').vecs]; rfl)) ?_
  · split_ifs with e
    · exact (chain_in_turn (way := way) F (by rintro _ _ _ _ rfl; cases e)).mono fun _ _ n => by rw [e] at n; cases n
    · exact adapt_const []
  · exact (way_in_turn.mono fun _ _ => trivial).congr rfl fun h' _ => by rw [wayPts, (al h').tested, (al h').summed]; rfl
  · have g h' (o : On h ((if Early b then chainPts p h (G h) x b else []) ++ wayPts p h (G h) x way b) h') :=
      guard_on k (fun y hy => o y (List.mem_append_right _ hy)) (al h') fun z hz => F.hd fun y hy => o y
        (List.mem_append_left _ (by rwa [if_pos (summed_chain (p := p) (h := h) z hz).1, (summed_chain z hz).2]))
    by_cases e : guard (G h) x way (digs p h h) b
    · exact ((adapt_const _).append (adapt_flatMap (trees (G h) x b) fun z _ => (root_adapt _ _).mono fun _ _ => trivial)).congr
        (if_pos e) fun h' o => by rw [woodPts, if_pos ((g h' o.2).2 e), (al h').trees, (al h').keyed]
    · exact (adapt_const []).congr (if_neg e) fun h' o => if_neg fun n => e ((g h' o.2).1 n)
  have fr {h' l} (o : On h (l ++ wayPts p h (G h) x way b ++
      woodPts p h (G h) x way b ++ vecPts (G h) x b) h') : Front p h (G h) x way b h' :=
    ⟨fun y hy => o y (List.mem_append_left _ (List.mem_append_right _ hy)), fun y hy => o y (List.mem_append_right _ hy)⟩
  split_ifs with e
  · exact adapt_const []
  by_cases hb : ∃ s n keys N, b = .deal (.deal s n keys N)
  · obtain ⟨s, n, keys, N, hb⟩ := hb
    exact (deal_in_turn F hb).mono fun _ o => fr o.2
  have hb : ∀ s n keys N, b ≠ .deal (.deal s n keys N) := fun s n keys N e => hb ⟨s, n, keys, N, e⟩
  exact ((chain_in_turn (way := way) F hb).mono fun _ o _ => fr o.2).congr
    (by rw [tot_nil hb, List.append_nil, List.take_append_drop]) fun h' _ => by
      rw [tot_nil hb, List.append_nil, List.take_append_drop]
end Gyre.Async.Hashed.Loc
