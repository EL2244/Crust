import Coordinator.JSheet
import Coordinator.JRun
import Model.PH.Names
import Model.PF2.CountGood
/-! The points whose answers must not clash. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
section
variable (Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop) (c : Docket) (w : World Store)
/-- A state that the store z of the coordinator stands for, and the key at place i toward j. -/
def phaseCoordOf (z : Store) : PhaseCoord := if h : ∃ x : Ops × Sheet × PhaseCoord, Rep' x.1 (some x.2) z then (choose h).2.2 else {}
def pkOf (s : Sheet) (i j : Place) : Bytes := cut ((c.partySlots w (s.S.idxOf i)).getD ([], [])).2 (1320 + 64 * j.val) 64
def latePt (s : Sheet) (i j : Place) : Pt := .ro (.key (pkOf c w s i j) (.late s.rid (lo i j) (hi i j) false))
def tagPt (s : Sheet) (y : Y) (i j : Place) : Pt := .ro (.key (pkOf c w s i j) (.vtag j i y none))
/-- The private values of place i, from the answers at the late points. -/
def privOf (s : Sheet) (Ω : Pt → Big) (i : Place) : Sec :=
  ⟨privAt (fun _ a b n => nat (bigP (Ω (latePt c w s i (if a = i then b else a))) n)) s.S i, fun _ => 0⟩
def lastPts (s : Sheet) (D : PhaseCoord) (y : Y) (Ω : Pt → Big) (i : Place) : List Pt :=
  let p := phNo s.I; let v := privOf c w s Ω i
  (sumOf ((s.bound i).map fun j => (Ω (tagPt c w s y i j)).take 64) :: (D.partySlot i).sum.toList).map (fun x => .ro (.key x (.stream y i none))) ++
  ((D.partySlot i).keys.take 3 ++ tab 2 (keyO v p · 0) ++ tab 6 (keyOf v p)).flatMap
    (fun x => tab 2 (fun j => .h (partPt (j + 1) x 0)) ++ tab 6 fun g => .h (encRespPt g x 0)) ++
  (List.range 3).flatMap fun j => (s.peers i).map fun u =>
    .ro (.key (pkOf c w s i u) (ticketCall s.rid i u p j ((val D (2 + j) (ptP u)).headD 0 :: term s D i j u)))
def ghostAt (s : Sheet) (z : Store) : PP Unit :=
  let x : Pt := .ro (.pub (.sign s.th s.I (s.ms ++ s.M)))
  if 128 < s.S.length then .ret () else
  thenG [x] fun Ω₁ => thenG (s.S.flatMap fun i => s.S.flatMap fun j => [latePt c w s i j, tagPt c w s (Ω₁ x).y i j]) fun Ω₂ =>
    thenG (s.S.flatMap (lastPts c w s (phaseCoordOf Rep' z) (Ω₁ x).y Ω₂)) fun _ => .ret ()
def ghost (z : Store) : PP Unit := ghostAt Rep' c w (sheetOf c ⟨0, []⟩) z
end
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {o : Ops} {c : Docket} {w : World Store} {G : Nat → Option SP}
  {s : Sheet} {k : Key}
variable {Ω : Pt → Big} {E : Env} {U : Setup} {z : Store} {l : List Pt}

theorem flat_le {α β : Type} {f : α → List β} {m : Nat} (h : ∀ x, (f x).length ≤ m) : ∀ l : List α, (l.flatMap f).length ≤ m * l.length
  | [] => Nat.le_refl _
  | a :: l => by rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; have := h a; have := flat_le h l; omega
theorem last_le (h : s.S.length ≤ 128) (D : PhaseCoord) (y : Y) (Ω : Pt → Big) (i : Place) : (lastPts c w s D y Ω i).length ≤ 512 := by
  have p : (s.peers i).length ≤ 128 := Nat.le_trans (List.length_filter_le ..) h
  have t : ∀ {α : Type} (n : Nat) (f : Nat → α), (tab n f).length = n := fun n f => by simp [tab]
  unfold lastPts
  dsimp only
  rw [List.length_append, List.length_append]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (show _ ≤ 2 from ?_) (Nat.le_trans (flat_le (m := 8) (fun x => ?_) _) (show _ ≤ 88 from ?_)))
    (flat_le (m := 128) (fun j => ?_) _)) (by decide)
  · rw [List.length_map, List.length_cons]; cases (D.partySlot i).sum <;> simp
  · rw [List.length_append, t, t]
  · rw [List.length_append, List.length_append, t, t, List.length_take]; omega
  · rw [List.length_map]; exact p
theorem ghost_budget : (ghost Rep' c w z).Budget (fun _ => 1) (2 ^ 20) := by
  unfold ghost ghostAt
  generalize sheetOf c ⟨0, []⟩ = s
  dsimp only
  split
  · trivial
  next h =>
  refine (budget_then (n := 2 ^ 18) _ (fun Ω₁ => (budget_then (n := 2 ^ 16) _ (fun Ω₂ => (budget_then (n := 0) (k := fun _ => .ret ()) _ (fun _ => trivial) _).mono ?_) _).mono ?_)
    _).mono (by rw [List.length_singleton]; omega)
  · exact Nat.le_trans (flat_le (last_le (by omega) _ _ _) _) (by omega)
  · refine Nat.le_trans (Nat.add_le_add_right (flat_le (m := 256) (fun i => Nat.le_trans (flat_le (m := 2) (fun _ => Nat.le_refl _) _) ?_) _) _) ?_ <;> omega
theorem ghost_eq (k : Key) : ghost Rep' c w z = ghostAt Rep' c w (sheetOf c k) z := rfl
theorem ghost_asks (h : s.S.length ≤ 128) (Ω : Pt → Big) (E : Env) : let y := s.th1 (opsOf Ω E); let l := asks Ω (ghostAt Rep' c w s z)
    ∃ Ω₂ : Pt → Big, ∀ i ∈ s.S, lastPts c w s (phaseCoordOf Rep' z) y Ω₂ i ⊆ l ∧ ∀ j ∈ s.S, latePt c w s i j ∈ l ∧
      Ω₂ (latePt c w s i j) = Ω (latePt c w s i j) ∧ Ω₂ (tagPt c w s y i j) = Ω (tagPt c w s y i j) := by
  unfold ghostAt
  dsimp only
  rw [if_neg (by omega), show s.th1 (opsOf Ω E) = (Ω (.ro (.pub (.sign s.th s.I (s.ms ++ s.M))))).y from rfl]
  generalize (Pt.ro (.pub (.sign s.th s.I (s.ms ++ s.M)))) = x
  obtain ⟨Ω₁, a1, e1⟩ := asks_then Ω [x] (fun Ω₁ => thenG (s.S.flatMap fun i => s.S.flatMap fun j => [latePt c w s i j, tagPt c w s (Ω₁ x).y i j])
    fun Ω₂ => thenG (s.S.flatMap (lastPts c w s (phaseCoordOf Rep' z) (Ω₁ x).y Ω₂)) fun _ => .ret ()) fun _ => (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
  rw [e1, a1 x (.inl List.mem_cons_self)]
  generalize (Ω x).y = y
  obtain ⟨Ω₂, a2, e2⟩ := asks_then Ω (s.S.flatMap fun i => s.S.flatMap fun j => [latePt c w s i j, tagPt c w s y i j])
    (fun Ω₂ => thenG (s.S.flatMap (lastPts c w s (phaseCoordOf Rep' z) y Ω₂)) fun _ => .ret ()) fun _ => (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
  obtain ⟨_, -, e3⟩ := asks_then Ω (s.S.flatMap (lastPts c w s (phaseCoordOf Rep' z) y Ω₂)) (fun _ => .ret ())
    fun _ => (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
  rw [e2, e3]
  refine ⟨Ω₂, fun i hi => ⟨fun v hv => ?_, fun j hj => ?_⟩⟩
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, hv⟩)))
  · have m : ∀ v ∈ [latePt c w s i j, tagPt c w s y i j], v ∈ s.S.flatMap fun i => s.S.flatMap fun j => [latePt c w s i j, tagPt c w s y i j] :=
      fun v hv => List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨j, hj, hv⟩⟩
    exact ⟨List.mem_append_right _ (List.mem_append_left _ (m _ (by simp))), a2 _ (.inl (m _ (by simp))), a2 _ (.inl (m _ (by simp)))⟩
/-- The store of the process at place i. -/
theorem held_at (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W U o) o U w G) (ag : c.Agreed W w) {i : Place} {Q : SP}
    (hi : i ∈ (sheetOf c k).S) (a : atPlace (sheetOf c k) G i = some Q) : let s := sheetOf c k
    ∃ z cs k', Lay o U Q z s.rid cs k' ∧ Q.i = i ∧ s.S = (U.par Q.hd).S ∧ (∀ j ∈ s.S, j ≠ i → pkOf c w s i j = Q.pk j) ∧ Q.th = s.th ∧
      ∀ j, j < s.n → ∀ m, m < 1536 → wFull (o.E.xa k'.ρ) (U.par Q.hd) cs Q.wh ((nonces s.I).getD j 0) m = s.w j m := by
  obtain ⟨-, -, -, -, -, -, -, f1, -, f2, -⟩ := has_facts hs
  obtain ⟨u1, -, u3, u4, -⟩ := h.up _ Q a
  have st := h.sat ((sheetOf c k).S.idxOf i)
  rw [show G _ = some Q from a] at st
  obtain ⟨-, z, e1, e2, e3⟩ := st
  obtain ⟨rid, cs, k', l⟩ := hL.lay _ _ _ _ _ e2 (e3 u1) u1
  obtain ⟨-, rfl, g3, g4, g5⟩ := agreed_at hs ag e1 (e3 u1) l
  have v := (f1 _ (f2 i hi).1).1
  rw [(f2 i hi).2] at v
  have qi : Q.i = i := by
    rw [l.up.2.2.2.2.2.2.2, u3]
    exact Fin.ext ((Nat.mod_eq_of_lt u4).trans v)
  refine ⟨z, cs, k', l, qi, g4, fun j hj ne => ?_, g3, g5⟩
  rw [pkOf, e1]
  exact l.pk j (g4 ▸ hj) (qi ▸ ne)
theorem val_big (x : Bytes) (u : KCall K) (n : Nat) : (JPf.valP (opsOf Ω E) x u n).val = bigP (Ω (.ro (.key x u))) n := by
  unfold JPf.valP bigP
  split <;> rfl
theorem window {a n y m : Nat} (ha : a < 128) (hn : n < 60) (e : m = 60 * a + n + 262144 * y) :
    m % 8192 / 60 = a ∧ m % 262144 / 8192 = 0 ∧ m % 8192 % 60 = n := by
  have l : 60 * a + n < 8192 := by omega
  have u : m % 8192 = 60 * a + n := by
    rw [e, show 262144 * y = 8192 * (32 * y) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]
  have v : m % 262144 = 60 * a + n := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [u, v]
  exact ⟨by omega, Nat.div_eq_of_lt l, by omega⟩
theorem own_row {Q : SP} {rid : Y} (h : JPf.Priv o U Q rid) {j : Place} (hj : j ∈ (U.par Q.hd).S) (lt : j.val < 128) (ne : j ≠ Q.i) {n : Nat} (hn : n < 60) :
    ownAt Q.out 0 j n = rowAt (JPf.lateOf o Q rid) Q.i j 0 n ∧ farAt Q.out 0 j n = rowAt (JPf.lateOf o Q rid) j Q.i 0 n := by
  have e : Fin.ofNat 256 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have p : pv ≤ pd := by decide
  unfold ownAt farAt
  rw [h _ (by omega), h _ (by omega)]
  unfold privAt
  simp only [Nat.add_sub_cancel_left]
  obtain ⟨a1, a2, a3⟩ := window (y := 0) (m := 8192 * 0 + 60 * j.val + n) lt hn (by omega)
  obtain ⟨b1, b2, b3⟩ := window (y := 1) (m := 262144 + 8192 * 0 + 60 * j.val + n) lt hn (by omega)
  rw [a1, a2, a3, b1, b2, b3, e]
  constructor
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hj, ne⟩, if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hj, ne⟩, if_neg (by omega)]
theorem keys_lt (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W U (opsOf Ω E)) (opsOf Ω E) U w G) (ag : c.Agreed W w)
    (nc : ¬ Clash Ω (asks Ω (ghost Rep' c w z))) {i j : Place} {Q Q' : SP} (hi : i ∈ (sheetOf c k).S) (hj : j ∈ (sheetOf c k).S) (lt : i < j)
    (a : atPlace (sheetOf c k) G i = some Q) (b : atPlace (sheetOf c k) G j = some Q')
    (p1 : ∀ n, n < 60 → ownAt Q.out 0 j n = farAt Q'.out 0 i n) : Q.pk j = Q'.pk i := by
  obtain ⟨-, f1, -, f2, -⟩ := has_facts hs
  obtain ⟨_, _, _, l, rfl, a2, a3, -⟩ := held_at hL hs h ag hi a
  obtain ⟨_, _, _, l', rfl, b2, b3, -⟩ := held_at hL hs h ag hj b
  rw [ghost_eq k] at nc
  obtain ⟨_, g⟩ := ghost_asks (Rep' := Rep') (c := c) (w := w) (z := z) f1 Ω E
  generalize sheetOf c k = s at *
  have ne : Q.i ≠ Q'.i := Fin.ne_of_lt lt
  have m1 := ((g _ hi).2 _ hj).1
  have m2 := ((g _ hj).2 _ hi).1
  rw [latePt, a3 _ hj ne.symm, lo, RO.hi, if_pos lt, if_pos lt] at m1
  rw [latePt, b3 _ hi ne, lo, RO.hi, if_neg (Fin.lt_asymm lt), if_neg (Fin.lt_asymm lt)] at m2
  refine Classical.byContradiction fun n => nc ⟨_, m1, .inr ⟨_, m2, fun e => n (by injection e with e; injection e), .inr ?_⟩⟩
  unfold tip tab
  refine List.map_congr_left fun x hx => ?_
  have hx : x < 60 := Nat.lt_trans (List.mem_range.1 hx) (by decide)
  have e := p1 x hx
  rw [(own_row l.priv (a2 ▸ hj) (f2 _ hj) ne.symm hx).1, (own_row l'.priv (b2 ▸ hi) (f2 _ hi) ne hx).2] at e
  simp only [rowAt, rowNo, JPf.lateOf, if_pos lt, if_neg ne, if_true] at e
  rw [← val_big (E := E), ← val_big (E := E)]
  exact congrArg (·.val) e
/-- Without a clash, late streams that start alike come from one key. -/
theorem keys_eq (hL : Laid code Rep) (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W U (opsOf Ω E)) (opsOf Ω E) U w G) (ag : c.Agreed W w)
    (nc : ¬ Clash Ω (asks Ω (ghost Rep' c w z))) {i j : Place} {Q Q' : SP} (hi : i ∈ (sheetOf c k).S) (hj : j ∈ (sheetOf c k).S) (ne : j ≠ i)
    (a : atPlace (sheetOf c k) G i = some Q) (b : atPlace (sheetOf c k) G j = some Q')
    (p1 : ∀ n, n < 60 → ownAt Q.out 0 j n = farAt Q'.out 0 i n) (p2 : ∀ n, n < 60 → ownAt Q'.out 0 i n = farAt Q.out 0 j n) :
    Q.pk j = Q'.pk i :=
  (Nat.lt_or_gt_of_ne fun e => ne (Fin.ext e)).elim (fun lt => (keys_lt hL hs h ag nc hj hi lt b a p2).symm) fun lt => keys_lt hL hs h ag nc hi hj lt a b p1
theorem six_eq {a b : Nat} {x y : List FP} (h : a :: six x ++ [b] = a :: six y ++ [b]) : x = y := by
  have e : six x = six y := List.append_cancel_right (List.cons.inj h).2
  have l : ∀ x : List FP, (six x).length = 5 * x.length := fun x => by
    rw [six, length_flat (n := 5) fun _ _ => by simp only [tab, List.length_map, List.length_range]]
  refine PF2.six_inj ?_ e
  have := congrArg List.length e
  rw [l, l] at this; omega
theorem key_same {v v' : Sec} {p : Nat} (h : ∀ n, n < 60 → xiAt v p n = xiAt v' p n) {j : Nat} (hj : j < 3) (x : FP) : keyO v p j x = keyO v' p j x := by
  unfold keyO tab
  refine List.map_congr_left fun e he => ?_
  have := List.mem_range.1 he
  rw [h _ (by omega), lsum_congr fun u hu => h _ (by have := List.mem_range.1 hu; omega)]
theorem calm_from (hL : Laid code Rep) (hS : Serves R ask Rep') (hs : c.Has (sheetOf c k)) (h : Cast c (Rep W U (opsOf Ω E)) (opsOf Ω E) U w G)
    (ag : c.Agreed W w) (nc : ¬ Clash Ω (asks Ω (ghost Rep' c w z))) {D : PhaseCoord} (hz : Rep' (opsOf Ω E) (some (sheetOf c k, D)) z) (hon : Place → Prop) :
    Calm (opsOf Ω E) U (sheetOf c k) hon (atPlace (sheetOf c k) G) D := by
  intro i hi Q _ a _
  obtain ⟨_, _, _, l, rfl, a2, a3, -⟩ := held_at hL hs h ag hi a
  have ph := hs.req.2.2.2.1
  rw [ghost_eq k] at nc
  obtain ⟨Ω₂, g⟩ := ghost_asks (Rep' := Rep') (c := c) (w := w) (z := z) (has_facts hs).2.1 Ω E
  generalize sheetOf c k = s at *
  have ex : ∃ x : Ops × Sheet × PhaseCoord, Rep' x.1 (some x.2) z := ⟨(_, _, _), hz⟩
  have one := (hS.one _ _ _ _ _ _ _ hz (choose_spec ex)).2.2
  rw [show (choose ex).2.2 = phaseCoordOf Rep' z by rw [phaseCoordOf, dif_pos ex]] at one
  obtain ⟨g1, g2⟩ := g _ hi
  generalize asks Ω (ghostAt Rep' c w s z) = l₀ at *
  generalize phaseCoordOf Rep' z = D' at *
  generalize s.th1 (opsOf Ω E) = y at *
  have pe : ∀ j ∈ s.peers Q.i, j ∈ s.S ∧ j ≠ Q.i := fun j m => ⟨(List.mem_filter.1 m).1, of_decide_eq_true (List.mem_filter.1 m).2⟩
  have e1 : sumOf ((s.bound Q.i).map fun j => (Ω₂ (tagPt c w s y Q.i j)).take 64) = sumKey (opsOf Ω E) Q y none (s.bound Q.i) :=
    congrArg sumOf (List.map_congr_left fun j m => by
      have m := pe j (List.mem_filter.1 m).1
      rw [(g2 j m.1).2.2, tagPt, a3 j m.1 m.2]; rfl)
  have e2 : ∀ n, n < 60 → xiAt (privOf c w s Ω₂ Q.i) (phNo s.I) n = xiAt Q.out (phNo s.I) n := fun n hn => by
    have b : pv + 8192 * phNo s.I + 7680 + n < pd := by unfold pv pd; omega
    have v : ∀ j ∈ s.S, j ≠ Q.i → ∀ m, (nat (bigP (Ω₂ (latePt c w s Q.i j)) m) : FP) =
        JPf.valP (opsOf Ω E) (Q.pk j) (.late s.rid (lo Q.i j) (RO.hi Q.i j) false) m := fun j m ne x => by
      rw [(g2 j m).2.1, latePt, a3 j m ne, ← val_big (E := E)]
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    unfold xiAt
    rw [l.priv _ (by omega), ← a2]
    simp only [privOf, privAt]
    rw [if_neg (by omega), if_pos b, if_neg (by omega), if_pos b]
    refine lsum_congr fun j m => ?_
    dsimp only
    split
    · next lt => rw [if_pos rfl, v j m (Fin.ne_of_gt lt), lo, RO.hi, if_pos lt, if_pos lt, JPf.lateOf, if_pos rfl]
    · next ge =>
      split
      · next lt => rw [if_neg (Fin.ne_of_lt lt), v j m (Fin.ne_of_lt lt), lo, RO.hi, if_neg ge, if_neg ge, JPf.lateOf, if_neg (Fin.ne_of_lt lt)]
      · rfl
  obtain ⟨o1, o2, o3, o4⟩ := one _ hi
  unfold lastPts at g1
  dsimp only at g1 ⊢
  rw [e1, ← o1, ← o2, List.take_of_length_le o3, List.append_subset, List.append_subset] at g1
  obtain ⟨⟨k1, k2⟩, k3⟩ := g1
  have t : ∀ z : Big, (bytesOf z.y).take 64 = z.take 64 := fun z => (List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))).trans (SB.bytesOf_y z)
  have mt : ∀ {α : Type} {n u : Nat} (f : Nat → α), u < n → f u ∈ tab n f := fun f hu => List.mem_map_of_mem (List.mem_range.2 hu)
  refine ⟨fun x hx e => Classical.byContradiction fun n => nc ⟨_, k1 (List.mem_map_of_mem (a := x) (by rw [hx]; simp)),
    .inr ⟨_, k1 (List.mem_map_of_mem List.mem_cons_self), fun e => n (by injection e with e; injection e), .inl e⟩⟩, fun x hx => ?_, fun j hj u hu e => ?_⟩
  · have mx : x ∈ (D.partySlot Q.i).keys ++ tab 2 (keyO (privOf c w s Ω₂ Q.i) (phNo s.I) · 0) ++ tab 6 (keyOf (privOf c w s Ω₂ Q.i) (phNo s.I)) :=
      List.mem_append_left _ (List.mem_append_left _ hx)
    refine ⟨fun j hj e => Classical.byContradiction fun n => ?_, fun j hj e => Classical.byContradiction fun n => ?_⟩
    · rw [← key_same e2 (by omega)] at e n
      exact nc ⟨_, k2 (List.mem_flatMap.2 ⟨x, mx, List.mem_append_left _ (mt _ hj)⟩), .inr ⟨_, k2 (List.mem_flatMap.2
        ⟨_, List.mem_append_left _ (List.mem_append_right _ (mt _ hj)), List.mem_append_left _ (mt _ hj)⟩), fun z => n (six_eq (Pt.h.inj z)),
        .inl ((t _).symm.trans (e.trans (t _)))⟩⟩
    · rw [show keyOf Q.out (phNo s.I) j = keyOf (privOf c w s Ω₂ Q.i) (phNo s.I) j from (key_same e2 (by omega) _).symm] at e n
      exact nc ⟨_, k2 (List.mem_flatMap.2 ⟨x, mx, List.mem_append_right _ (mt _ hj)⟩), .inr ⟨_, k2 (List.mem_flatMap.2
        ⟨_, List.mem_append_right _ (mt _ hj), List.mem_append_right _ (mt _ hj)⟩), fun z => n (six_eq (Pt.h.inj z)),
        .inl ((t _).symm.trans (e.trans (t _)))⟩⟩
  · have m := pe u hu
    have q := (one u m.1).2.2.2 j hj
    refine nc ⟨_, k3 (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map_of_mem hu⟩), .inl ?_⟩
    rw [a3 u m.1 m.2, ← q.2, term, ← q.1]
    exact e
end
end Threshold.Moulin.Out
