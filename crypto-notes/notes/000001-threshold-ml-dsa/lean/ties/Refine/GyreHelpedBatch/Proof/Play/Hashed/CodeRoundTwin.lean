import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
/-! # The specification under the crate's keys and under the reduction's -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
section Rekeyed
variable {g : Geometry} {α : Type} {O₁ O₂ : Oracles} {w : Part g α} {κ : Fin g.M → Bytes} {y : Helper g} {b : Bytes}
/-- Two oracles under two families of keys give the helper the same streams in both takes. -/
def Rekeyed (O₁ O₂ : Oracles) (w : Part g α) (κ : Fin g.M → Bytes) (y : Helper g) : Prop := ∀ k < 2,
  Out w.me (y.streams O₁ w k) (y.streams O₂ { w with key := κ } k) ∧ Into w.me (y.streams O₁ w k) (y.streams O₂ { w with key := κ } k)
theorem Rekeyed.held (h : Rekeyed O₁ O₂ w κ y) {k} (hk : k < 2) : y.held O₁ w k = y.held O₂ { w with key := κ } k := by
  unfold Helper.held
  rw [(h k hk).1.tape (h k hk).2, (h k hk).1.covers (h k hk).2]
theorem Rekeyed.node (h : Rekeyed O₁ O₂ w κ y) : y.node O₁ w = y.node O₂ { w with key := κ } := by
  unfold Helper.node
  rw [h.held (by omega), h.held (k := 1) (by omega)]
/-- The counts of a delivery at an echo. -/
def round_due (y : Helper g) (me : Fin g.M) {β S : Type} (f : Plan g.κ S β) : Fin g.M → ℕ :=
  if f matches .take _ then fun i => sentCount (y.counts.getLastD ⟨0, 0⟩) i me else 0
/-- `Helper.hear` on a node, the MACs that are due, and the helper with its new digest. -/
def round_hearAt (y : Helper g) (me : Fin g.M) (K : Plan g.κ Fq α) (m : Fin g.M → Bytes) (y₂ : Helper g) (b : Bytes) : Except Abort (Helper g) :=
  let due (i : Fin g.M) : ℕ := sentCount (y.counts.getLastD ⟨0, 0⟩) i me
  let echoed (n : Fin g.M → ℕ) (k : (Fin g.M → List Fq) → Helper g) : Except Abort (Helper g) :=
    match readDelivery n b with
    | some (v, t) => if ∀ i, i ≠ me → t i = m i then .ok (k v) else .error .Echo
    | none => .error .Malformed
  match K with
  | .take _ => match readDelivery due b with
    | some (v, _) => .ok { y.after [.taken] with got := y.got ++ [v] }
    | none => .error .Malformed
  | .echo (.take _) => echoed due fun v => { y.after [.echoed, .taken] with got := y.got ++ [v] }
  | .echo _ => echoed 0 fun _ => y.after [.echoed]
  | .show v _ => match readLanes g.κ v.length b with
    | some o => .ok { y₂.after [.shown o] with pairs := y.pairs + (v.map (·.pairs.length)).sum }
    | none => .error .Malformed
  | .list v _ => match readLists g.M v.length b with
    | some L => if L me ≠ v.map (·.1) then .error .Echo
      else if ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0 then
        .ok (y₂.after [.listed (polysOf g.M v.length L)]) else .error .Fit
    | none => .error .Malformed
  | _ => .error .Step
theorem round_hear_eq : y.hear O₁ w b =
    round_hearAt y w.me (y.node O₁ w) (fun i => y.mac O₁ w i w.me (y.echoStage (y.node O₁ w))) (y.absorb O₁ b) b := rfl
theorem round_hearAt_congr {me} {K : Plan g.κ Fq α} {m m' y₂ y₂'}
    (mac : ∀ f v t, K = .echo f → readDelivery (round_due y me f) b = some (v, t) → ∀ i, i ≠ me → m i = m' i)
    (dg : ((∃ v f, K = .show v f) ∨ ∃ v f, K = .list v f) → y₂ = y₂') : round_hearAt y me K m y₂ b = round_hearAt y me K m' y₂' b := by
  cases K with
  | echo f =>
    have key (n) (hn : n = round_due y me f) (k : (Fin g.M → List Fq) → Helper g) : (match readDelivery n b with
        | some (v, t) => if ∀ i, i ≠ me → t i = m i then (.ok (k v) : Except Abort (Helper g)) else .error .Echo
        | none => .error .Malformed) = match readDelivery n b with
        | some (v, t) => if ∀ i, i ≠ me → t i = m' i then .ok (k v) else .error .Echo
        | none => .error .Malformed := by
      subst hn
      rcases hr : readDelivery (round_due y me f) b with _ | ⟨v, t⟩
      · rfl
      · exact if_congr (forall₂_congr fun i hi => by rw [mac f v t rfl hr i hi]) rfl rfl
    cases f <;> exact key _ rfl _
  | «show» v f => rw [dg (.inl ⟨_, _, rfl⟩)]; rfl
  | list v f => rw [dg (.inr ⟨_, _, rfl⟩)]; rfl
  | _ => rfl
theorem round_hearAt_forged {me} {f : Plan g.κ Fq α} {m y₂ v t a} (hr : readDelivery (round_due y me f) b = some (v, t)) (ha : a ≠ me) (ne : t a ≠ m a) :
    round_hearAt y me (.echo f) m y₂ b = .error .Echo := by
  have key (n) (hn : n = round_due y me f) (k : (Fin g.M → List Fq) → Helper g) : (match readDelivery n b with
      | some (v, t) => if ∀ i, i ≠ me → t i = m i then (.ok (k v) : Except Abort (Helper g)) else .error .Echo
      | none => .error .Malformed) = .error .Echo := by
    subst hn; rw [hr]; exact if_neg fun h => ne (h a ha)
  cases f <;> exact key _ rfl _
theorem Rekeyed.hear (h : Rekeyed O₁ O₂ w κ y)
    (mac : ∀ f v t, y.node O₁ w = .echo f → readDelivery (round_due y w.me f) b = some (v, t) → ∀ i, i ≠ w.me →
      y.mac O₁ w i w.me (y.echoStage (.echo f)) = y.mac O₂ { w with key := κ } i w.me (y.echoStage (.echo f)))
    (dg : ((∃ v f, y.node O₁ w = .show v f) ∨ ∃ v f, y.node O₁ w = .list v f) → y.absorb O₁ b = y.absorb O₂ b) :
    y.hear O₁ w b = y.hear O₂ { w with key := κ } b := by
  rw [round_hear_eq, round_hear_eq, ← h.node]
  exact round_hearAt_congr (fun f v t hn hr i hi => by rw [hn]; exact mac f v t hn hr i hi) dg
theorem Rekeyed.toss (h : Rekeyed O₁ O₂ w κ y) (coin : ∀ t f, y.node O₁ w = .coin t f → y.coin O₁ t = y.coin O₂ t) :
    y.toss O₁ w = y.toss O₂ { w with key := κ } := by
  unfold Helper.toss
  rw [← h.node]
  split
  · rename_i t f hn; rw [coin t f hn]
  · rfl
theorem Rekeyed.speak (h : Rekeyed O₁ O₂ w κ y) (few : (∀ r s f, y.node O₁ w = .deal r s f → y.counts.length < 2) ∧ (y.node O₁ w ≠ .stop → takesIn y.view ≤ 2))
    (mac : ∀ s, ((∃ r a f, y.node O₁ w = .deal r a (.echo f) ∧ s = 0 ∧ ¬ 2 ^ 28 < y.pairs) ∨ ∃ f, y.node O₁ w = .echo f ∧ s = y.echoStage (.echo f)) →
      ∀ j, j ≠ w.me → y.mac O₁ w w.me j s = y.mac O₂ { w with key := κ } w.me j s) :
    y.speak O₁ w = y.speak O₂ { w with key := κ } := by
  have route (v) (st : Option ℕ) (hs : ∀ s ∈ st, ∀ j, j ≠ w.me → y.mac O₁ w w.me j s = y.mac O₂ { w with key := κ } w.me j s) :
      y.route O₁ w v st = y.route O₂ { w with key := κ } v st := by
    unfold Helper.route
    congr 3; funext j
    cases st with
    | none => rfl
    | some s => exact ite_congr rfl (fun _ => rfl) fun hj => hs s rfl j hj
  unfold Helper.speak
  rw [← h.node]
  cases hn : y.node O₁ w with
  | deal r a f =>
    dsimp only
    split_ifs with big
    · rfl
    rw [(h _ (few.1 _ _ _ hn)).1.sent, route]
    intro s hs
    cases f <;> cases hs
    exact mac _ (.inl ⟨_, _, _, hn, rfl, big⟩)
  | «show» v f => dsimp only; rw [h.held (by have := few.2 (by rw [hn]; nofun); omega)]
  | echo f => dsimp only; rw [route _ _ fun s hs => by cases hs; exact mac _ (.inr ⟨_, hn, rfl⟩)]
  | _ => rfl
end Rekeyed

variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k : Notes c} {T : Tab c} {C C' : Cells c} {t : Trace c} {e : Entry c} {n : ℕ} {O O' : Oracles}
  {key : Keys c}
theorem round_procOf (h : O.values = O'.values) (pk) : procOf O key e pk = procOf O' key e pk := by
  unfold procOf Entry.named Helper.streams GyreHelpedBatch.streams
  rw [h]
theorem round_up {pk s} (h : O.values = O'.values) (u : Up O key ω n pk s e) : Up O' key ω n pk s e :=
  ⟨u.reach, round_procOf h pk ▸ u.proc, u.deals⟩
theorem round_nodeOf {pk} (h : O.values = O'.values) : nodeOf O key ω pk e = nodeOf O' key ω pk e := by
  obtain ⟨_, _, v⟩ := O
  obtain ⟨_, _, v'⟩ := O'
  obtain rfl : v = v' := h
  rfl
/-- The crate's streams are the entry's: from the table with honest helpers, and named with corrupt ones. -/
def Feeds (D : Lot c) (ω : Table c.p lock) (e : Entry c) : Prop := ∀ t < 2, ∀ u < 3, ∀ b x y, (x = e.j ∧ y = b ∨ x = b ∧ y = e.j) →
  D.O.values (dealInp D.key e t u b x y).1 (dealInp D.key e t u b x y).2 = if b ∈ c.Ch then
    (D.cor e).values (dealInp D.zero e t u b x y).1 (dealInp D.zero e t u b x y).2
  else fun i => ω.streams e.r (.inl (e.t, e.ns)) t (.inl x) (.inl y) (Nat.pair u i)
theorem Feeds.of {e' : Entry c} (h : Feeds D ω e) (f : e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.ns = e.ns ∧ e'.y.rid = e.y.rid) : Feeds D ω e' := by
  obtain ⟨j, r, t, ns, y, _, _, _⟩ := e
  obtain ⟨j', r', t', ns', y', _, _, _⟩ := e'
  obtain ⟨rfl, rfl, rfl, rfl, f⟩ := f
  replace f : y'.rid = y.rid := f
  intro t ht u hu b x z hb
  simpa only [dealInp, Lot.cor, bought, f] using h t ht u hu b x z hb
theorem round_cor {e' : Entry c} (f : e'.j = e.j ∧ e'.r = e.r ∧ e'.y.rid = e.y.rid) : D.cor e' = D.cor e := by
  simp only [Lot.cor, bought, f.1, f.2.1, f.2.2]
theorem Feeds.twin (h : Feeds D ω e) (sv : Serves O D.zero ω n e O') (hv : O.values = (D.cor e).values) (A) :
    Rekeyed D.O O' (e.part D.key A) (e.part D.zero A).key e.y := fun k hk =>
  ⟨fun b u i hu => by
    show e.y.streams D.O (e.part D.key A) k e.j b _ = e.y.streams O' (e.part D.zero A) k e.j b _
    rw [streams_out _ rfl, streams_out _ rfl, h k hk u hu b _ _ (.inl ⟨rfl, rfl⟩), sv.deal k hk u hu b _ _ (.inl ⟨rfl, rfl⟩), hv],
  fun a u i hu => by
    show e.y.streams D.O (e.part D.key A) k a e.j _ = e.y.streams O' (e.part D.zero A) k a e.j _
    rw [streams_in _ rfl, streams_in _ rfl, h k hk u hu a _ _ (.inr ⟨rfl, rfl⟩), sv.deal k hk u hu a _ _ (.inr ⟨rfl, rfl⟩), hv]⟩
theorem round_bought {z own} (h : (z, own) ∈ bought D.zero e) : own = false ∧ ∃ x, z = .val x := by
  simp only [bought, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
  cases h; exact ⟨rfl, _, rfl⟩
theorem round_pair {u i : ℕ} (hu : u < 3) : Nat.pair u i < 2 ^ 60 ↔ i < 2 ^ 30 := by
  unfold Nat.pair
  split_ifs with h
  · constructor
    · intro x; by_contra n; have := Nat.mul_le_mul (not_lt.1 n) (not_lt.1 n); omega
    · intro x; have := Nat.mul_le_mul (Nat.le_sub_one_of_lt x) (Nat.le_sub_one_of_lt x); omega
  · have : u * u ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    constructor <;> intro <;> omega
theorem round_feeds {B} (S : D.Sound) (m : Mirror D ω k t B) (cells : CellsOk D k C) (J : Joined D k T C e) (le : C.Le C') (hj : e.j ∉ c.Ch) :
    Feeds D (tableOf ω C') e := by
  intro tk ht u hu b x y hb
  split_ifs with bad
  · have mem : (Point.val (dealInp D.zero e tk u b x y), false) ∈ bought D.zero e := by
      simp only [bought, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      refine ⟨tk, ht, u, hu, b, bad, (x, y), ?_, rfl⟩
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have := fetched_hit (D := D) (r := e.r) mem fun o ho => (round_bought ho).1
    have ek : dealInp D.key e tk u b x y = dealInp D.zero e tk u b x y := by rw [dealInp, S.bad e.r (.inl e.j) (.inl b) (.inr bad)]; rfl
    rw [ek]
    funext i
    simp only [Lot.O, Lot.cor, oraclesOf]
    rw [show D.fetched e.r (bought D.zero e) (.val ((dealInp D.zero e tk u b x y).1, (dealInp D.zero e tk u b x y).2)) = _ from this]
    rfl
  · obtain ⟨v, hv⟩ : ∃ v, C e.rid ⟨tk, ht⟩ ⟨u, hu⟩ x y = some v := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Option.isSome_iff_exists.1 (J.cells _ _ _ bad).1, Option.isSome_iff_exists.1 (J.cells _ _ _ bad).2]
    obtain ⟨rid, r1, r2⟩ := cells _ _ _ _ _ _ hv
    obtain rfl := r1.unique m J.rid
    have ek : D.key e.r (.inl x) (.inl y) = D.key e.r (.inl e.j) (.inl b) := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, S.symm _ _ _ bad hj]
    rw [show (e.rid).run = e.r from rfl, ek] at r2
    refine r2.symm.trans (funext fun i => ?_)
    unfold Table.streams
    split_ifs with lt
    · simp only [tableOf, Nat.unpair_pair]
      rw [dif_pos ⟨ht, hu⟩]
      erw [le _ _ _ _ _ _ hv]
      rfl
    · exact dif_neg fun h => lt ⟨by omega, (round_pair hu).2 h⟩
end Refine.GyreHelpedBatch.Play.Hashed
