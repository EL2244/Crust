import SeedEngine.Proof.Game.Spread
import SeedEngine.Proof.SharingTools
/-! Rows, terms and lists do not change under later steps, or under worlds that agree on what they read. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {o : Option G.H} {W W' : G.World} {h h' : G.Hand} {v v' v'' : G.Seen}
  {n : ℕ}

/-! ## Rounds of places -/

theorem when_prog_le (P : G.Program) (p : G.Place) : P.when (.prog p) ≤ P.round p := by
  simp only [Program.when]; split <;> simp

theorem when_prog {p : G.Place} (hy : P.when (.prog p) ≠ 0) : P.when (.prog p) = P.round p := by
  revert hy; simp only [Program.when]; split <;> simp

theorem when_nbit_le (P : G.Program) (j t i) : P.when (.nbit j t i) ≤ 1 := by
  simp only [Program.when]; split <;> simp

theorem when_coin_le (P : G.Program) (b) : P.when (.coin b) ≤ P.tied + 3 := by
  simp only [Program.when]; split_ifs <;> omega

theorem when_note_le (P : G.Program) (j t) : P.when (.note j t) ≤ P.tied + 2 := by
  simp only [Program.when]; split <;> simp

theorem when_kbit_le (P : G.Program) (j t i) : P.when (.kbit j t i) ≤ P.tied + 2 := by
  simp only [Program.when]; split <;> simp

theorem when_part_le (P : G.Program) (j i) : P.when (.part j i) ≤ P.tied + 4 := by
  simp only [Program.when]; split <;> simp

theorem when_level_le (P : G.Program) (c i m) : P.when (.level c i m) ≤ P.depth + i + 1 := by
  simp only [Program.when]; split <;> simp

theorem when_opened_le (P : G.Program) (c s) : P.when (.opened c s) ≤ P.last := by
  simp only [Program.when]; split <;> simp [P.closing_le_last]

theorem blocks_le_height (P : G.Program) (c : G.Rg) : (P.blocks c).length ≤ P.height :=
  Finset.le_sup (f := fun c => (P.blocks c).length) (mem_univ c)

theorem depth_le_last (P : G.Program) : P.depth ≤ P.last := P.depth_le_span.trans P.span_le_last

theorem blocks_le_last (P : G.Program) (c : G.Rg) : P.depth + (P.blocks c).length ≤ P.last := by
  have := blocks_le_height P c
  refine le_trans ?_ P.closing_le_last
  unfold Program.closing; omega

theorem blocks_lt_closing {c : G.Rg} (hc : P.Folds c) : P.depth + (P.blocks c).length + 1 ≤ P.closing := by
  have := blocks_le_height P c
  have h0 : 0 < (P.blocks c).length := List.length_pos_iff.2 hc
  unfold Program.closing; split_ifs <;> omega

theorem blocks_lt_last {c : G.Rg} (hc : P.Folds c) : P.depth + (P.blocks c).length + 1 ≤ P.last :=
  (blocks_lt_closing hc).trans P.closing_le_last

theorem round_le_bundle {p : G.Place} {b : G.Bundle} (h : P.bundle p = some b) : P.round p ≤ P.when (.bundle b) :=
  Finset.le_sup (f := P.round) (mem_filter.2 ⟨mem_univ p, h⟩)

/-- Each place that the batch uses lies in a round up to the last. -/
theorem when_le_last (hP : P.Shape X) (y : G.Spot) : P.when y ≤ P.last := by
  have hd := depth_le_last P
  have hl (j) (hj : j ∈ P.dealers) := hP.link ⟨j, hj⟩
  cases y with
  | prog p => exact (when_prog_le P p).trans (hP.round_last p)
  | nbit j t i => exact (when_nbit_le P j t i).trans (hP.depth.trans hd)
  | coin b =>
    by_cases hL : P.Linked
    · have := when_coin_le P b
      have := hP.link hL
      omega
    · simp [Program.when, hL]
  | note j t | kbit j t i =>
    simp only [Program.when]; split_ifs with hj; exacts [by have := hl j (Program.mem_dealing.1 hj).1; omega, Nat.zero_le _]
  | part j i => simp only [Program.when]; split_ifs with hj; exacts [by have := hl j hj.1; omega, Nat.zero_le _]
  | level c i m =>
    have := blocks_le_last P c
    simp only [Program.when]; split_ifs with hj; exacts [by omega, Nat.zero_le _]
  | opened c s => exact when_opened_le P c s
  | bundle b => exact Finset.sup_le fun p _ => hP.round_last p

/-! ## Views that agree up to a round -/

/-- The steps of the rounds up to `n` are equal. -/
def Agree (n : ℕ) (v v' : G.Seen) : Prop := ∀ r ≤ n, v.step r = v'.step r

namespace Agree

theorem refl (n : ℕ) (v : G.Seen) : Agree n v v := fun _ _ => rfl
theorem symm (hv : Agree n v v') : Agree n v' v := fun r hr => (hv r hr).symm
theorem trans (hv : Agree n v v') (hv' : Agree n v' v'') : Agree n v v'' := fun r hr => (hv r hr).trans (hv' r hr)
theorem mono (hv : Agree n v v') {m : ℕ} (hm : m ≤ n) : Agree m v v' := fun r hr => hv r (hr.trans hm)

theorem append (v w : G.Seen) : Agree v.length (v ++ w) v := by
  intro r hr
  unfold Seen.step
  split_ifs with h0
  · rfl
  · rw [List.getElem?_append_left (by omega)]

theorem take (v : G.Seen) (n : ℕ) : Agree n (v.take n) v := by
  intro r hr
  unfold Seen.step
  split_ifs with h0
  · rfl
  · rw [List.getElem?_take, if_pos (by omega)]

theorem of_prefix (hv : v <+: v') : Agree v.length v' v := by
  obtain ⟨w, rfl⟩ := hv
  exact append v w

theorem of_take (hv : v.take n = v'.take n) : Agree n v v' := (take v n).symm.trans (hv ▸ take v' n)

theorem upto (u : G.View) (n : ℕ) : Agree n (u.upto n).seen u.seen := by
  simp only [View.upto, View.seen, List.map_take]
  exact take _ n

theorem reply (hv : Agree n v v') {y : G.Spot} (hy : P.when y ≤ n) : P.reply v y = P.reply v' y := by
  unfold Program.reply; rw [hv _ hy]

theorem replies_at (hv : Agree n v v') {p : G.Place} (hp : P.round p ≤ n) : P.replies v p = P.replies v' p :=
  hv.reply ((when_prog_le P p).trans hp)

theorem before (hv : Agree n v v') {r : ℕ} (hr : r ≤ n + 1) : P.before r (P.replies v) = P.before r (P.replies v') := by
  funext p
  unfold Program.before
  split_ifs with hp
  · exact hv.replies_at (by omega)
  · rfl

theorem replies (hP : P.Shape X) (hv : Agree n v v') (hn : P.span ≤ n) : P.replies v = P.replies v' :=
  funext fun p => hv.replies_at ((hP.places p).2.trans hn)

theorem lam (hv : Agree n v v') (hn : P.tied + 1 ≤ n) : P.lam v = P.lam v' := by
  unfold Program.lam; rw [hv _ hn]

theorem chi (hv : Agree n v v') (hn : P.tied + 3 ≤ n) : P.chi v = P.chi v' := by
  unfold Program.chi; rw [hv _ hn]

theorem hatted (hv : Agree n v v') (hn : P.tied + 1 ≤ n) : P.hatted v = P.hatted v' := by
  funext j t l
  unfold Program.hatted; rw [hv.lam hn, hv.before (by omega)]

theorem eta (hv : Agree n v v') (hn : P.tied + 3 ≤ n) (j : G.H) : P.eta j v = P.eta j v' := by
  funext l
  cases l <;> simp only [Program.eta, hv.chi hn, hv.hatted (show P.tied + 1 ≤ n by omega)]

theorem goal (hv : Agree n v v') (hn : P.tied + 3 ≤ n) (j : G.H) : P.goal j v = P.goal j v' := by
  unfold Program.goal
  simp only [hv.chi hn, fun t => hv.reply (P := P) ((when_note_le P j t).trans (show P.tied + 2 ≤ n by omega))]

theorem omega (hv : Agree n v v') (hn : P.depth ≤ n) (c : G.Rg) : P.omega c v = P.omega c v' := by
  funext l
  unfold Program.omega; rw [hv _ hn]

theorem coinsOf (hv : Agree n v v') (hn : P.tied + 4 ≤ n) (y : G.Spot) : coinsOf P v y = coinsOf P v' y := by
  cases y <;> simp only [Game.coinsOf, hv _ hn]

end Agree

/-! ## What reads the replies of earlier rounds only -/

theorem before_before {r r' : ℕ} (hr : r ≤ r') (e : G.Replies) : P.before r (P.before r' e) = P.before r e := by
  funext p
  unfold Program.before
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

theorem before_of_before {r r' : ℕ} (hr : r ≤ r') {e e' : G.Replies} (he : P.before r' e = P.before r' e') :
    P.before r e = P.before r e' := by
  rw [← before_before hr e, he, before_before hr]

theorem before_congr {r : ℕ} {e e' : G.Replies} (he : ∀ p, P.round p < r → e p = e' p) : P.before r e = P.before r e' := by
  funext p
  unfold Program.before
  split_ifs with hp
  exacts [he p hp, rfl]

theorem truth_before {e e' : G.Replies} {p : G.Place} (he : P.before (P.round p) e = P.before (P.round p) e')
    (h : G.Hand) (x : G.H → G.Priv) : P.truth h x e p = P.truth h x e' p := by
  unfold Program.truth; rw [he]

theorem summed_before {e e' : G.Replies} {p : G.Place} (he : P.before (P.round p) e = P.before (P.round p) e')
    (h : G.Hand) : P.summed h e p = P.summed h e' p := by
  unfold Program.summed; rw [he]

theorem privately_before {e e' : G.Replies} {p : G.Place} (he : P.before (P.round p) e = P.before (P.round p) e')
    (j : G.H) (x : G.Own) (y : G.Entry) : P.privately j x e y p = P.privately j x e' y p := by
  unfold Program.privately; rw [he]

theorem num_before {e e' : G.Replies} (he : P.before (P.tied + 1) e = P.before (P.tied + 1) e') (h : G.Hand) :
    P.num h e = P.num h e' := by
  funext j l
  unfold Program.num; rw [he]

theorem gap_before {e e' : G.Replies} (he : P.before (P.tied + 1) e = P.before (P.tied + 1) e') (h : G.Hand) :
    P.gap h e = P.gap h e' := by
  funext ι
  unfold Program.gap; rw [he, num_before he]

theorem holds_before {e e' : G.Replies} (he : P.before (P.depth + 1) e = P.before (P.depth + 1) e') (h : G.Hand)
    (c : G.Claim) : P.Holds h e c ↔ P.Holds h e' c := by
  unfold Program.Holds; rw [he]

/-! ## Hands that agree on wires -/

/-- The wire takes the same element at the position in both hands, on all replies. -/
def SameWire (P : G.Program) (o : Option G.H) (h h' : G.Hand) {k : Kind G.H G.σ} (w : G.Wire k) : Prop :=
  ∀ e, P.wire w o h e = P.wire w o h' e

/-- The position reads the seed of the set. -/
def Reads (o : Option G.H) (U : G.Sets) : Prop := ∀ j, o = some j → j ∉ U.1

theorem reads_none (U : G.Sets) : Reads none U := fun _ e => nomatch e
theorem reads_some {j : G.H} {U : G.Sets} : Reads (some j) U ↔ j ∉ U.1 :=
  ⟨fun hU => hU j rfl, fun hU _ e => Option.some.inj e ▸ hU⟩

theorem at_congr {R : Type} [CommRing R] (π : Points G.H R) (a : R) {p p' : G.Sets → R} (hp : ∀ U, Reads o U → p U = p' U) :
    π.at a o p = π.at a o p' := by
  cases o with
  | none => exact sum_congr rfl fun U _ => hp U (reads_none U)
  | some j => exact π.point_congr a fun U hU => hp U (reads_some.2 hU)

theorem at_without_congr {R : Type} [CommRing R] (π : Points G.H R) (a : R) (j : G.H) {p p' : G.Sets → R}
    (hp : ∀ U, Reads o U → j ∉ U.1 → p U = p' U) : π.at a o (without j p) = π.at a o (without j p') :=
  at_congr π a fun U hU => by
    unfold without
    split_ifs with hj
    exacts [rfl, hp U hU hj]

theorem linear_congr {k : Kind G.H G.σ} {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, SameWire P o h h' w) (c : G.σ → k.P)
    (e : G.Replies) : P.linear ws c o h e = P.linear ws c o h' e := by
  unfold Program.linear
  rw [List.map_congr_left fun w hm => by rw [hw w hm e]]

theorem form_congr {k : Kind G.H G.σ} {φ : G.Form k} (hw : φ.All (SameWire P o h h')) (c : G.σ → k.P) (e : G.Replies) :
    P.form φ c o h e = P.form φ c o h' e := by
  unfold Program.form
  rw [linear_congr hw.2, List.map_congr_left fun t hm => by rw [(hw.1 t hm).1 e, (hw.1 t hm).2.1 e]]

theorem formRow_congr {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) {φ : G.Form k}
    (hw : φ.All (SameWire P o h h')) (y : G.σ → k.P) (e : G.Replies) : P.formRow ι φ y o h e = P.formRow ι φ y o h' e := by
  unfold Program.formRow
  rw [List.map_congr_left fun t hm => by rw [(hw.1 t hm).1 e, (hw.1 t hm).2.1 e]]
  simp only [linear_congr hw.2]

theorem all_mono {k : Kind G.H G.σ} {φ : G.Form k} {T T' : G.Wire k → Prop} (hφ : φ.All T) (hT : ∀ w, T w → T' w) : φ.All T' :=
  ⟨fun t ht => ⟨hT _ (hφ.1 t ht).1, hT _ (hφ.1 t ht).2.1, (hφ.1 t ht).2.2⟩, fun w hw => hT _ (hφ.2 w hw)⟩

theorem all_refl {k : Kind G.H G.σ} {φ : G.Form k} {T : G.Wire k → Prop} (hφ : φ.All T) : φ.All (SameWire P o h h) :=
  all_mono hφ fun _ _ _ => rfl

/-- Two hands agree at the position on the wires and masks that the check, the sums and the ties read. -/
structure TiedHand (P : G.Program) (o : Option G.H) (h h' : G.Hand) : Prop where
  kept : ∀ p S φ, P.role p = .kept S φ → φ.All (SameWire P o h h') ∧ P.masked p o h = P.masked p o h'
  opened : ∀ p S φ how, P.role p = .opened S φ how → φ.All (SameWire P o h h')
  sum : ∀ p S t ws c b, P.role p = .sum S t ws c b → ∀ w ∈ ws, SameWire P o h h' w
  claim : ∀ c j φ, P.claim c = some (j, φ) → φ.All (SameWire P o h h')
  bit : ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ i, SameWire P o h h' (P.bit j l i)
  side : ∀ ι, SameWire P o h h' (P.side ι)

/-- Two worlds agree in this way, and on the streams of link and check that the position reads. -/
structure Tied (P : G.Program) (o : Option G.H) (W W' : G.World) : Prop where
  hand : TiedHand P o W.toHand W'.toHand
  side : ∀ U, Reads o U → W.side U = W'.side U

/-- They agree on the form and mask of the place if it is loose. -/
def TiedLoose (P : G.Program) (o : Option G.H) (h h' : G.Hand) (p : G.Place) : Prop :=
  ∀ S φ w, P.role p = .loose S φ w → φ.All (SameWire P o h h') ∧ P.masked p o h = P.masked p o h'

theorem TiedLoose.of_not {p : G.Place} (hp : ¬ P.Loose p) : TiedLoose P o h h' p := fun S φ w e => absurd ⟨S, φ, w, e⟩ hp

/-- Two hands agree on the streams, known values and carried wires that the position reads. -/
structure Near (P : G.Program) (o : Option G.H) (h h' : G.Hand) : Prop where
  t : ∀ U, Reads o U → h.t U = h'.t U
  vals : ∀ s c, (∀ j, o = some j → j ∈ P.knows s c) → h.vals s c = h'.vals s c
  car : ∀ s c, (P.reads s c).isSome → h.car s c = h'.car s c

namespace Near

theorem refl (P : G.Program) (o : Option G.H) (h : G.Hand) : Near P o h h := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem las (P : G.Program) (o : Option G.H) (h : G.Hand) (las : G.Lass) : Near P o { h with las := las } h :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem symm (hN : Near P o h h') : Near P o h' h :=
  ⟨fun U hU => (hN.t U hU).symm, fun s c hc => (hN.vals s c hc).symm, fun s c hc => (hN.car s c hc).symm⟩

theorem wire (hN : Near P o h h') {k : Kind G.H G.σ} {w : G.Wire k} {lasting : Prop} (hw : P.Placed lasting w)
    (hl : lasting → ∀ s l, P.needs s l → h.las s l = h'.las s l) : SameWire P o h h' w := by
  intro e
  unfold Program.wire
  congr 2
  · congr 1
    · refine at_congr _ _ fun U hU => ?_
      rw [hN.t U hU]
      congr 1
      funext s c
      unfold Program.within
      split_ifs with hc
      · exact hN.vals s c fun j hj => hc j (hU j hj)
      · rfl
    · refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
      cases hm : w.carried s c e with
      | none => rfl
      | some m =>
        obtain ⟨a, ha, -⟩ := hw.1 s c e (by simp [hm])
        simp only [Option.map_some, Option.getD_some, hN.car s c (by simp [ha])]
  · refine sum_congr rfl fun s _ => sum_congr rfl fun l _ => ?_
    cases hm : w.lasting s l e with
    | none => rfl
    | some m =>
      obtain ⟨h1, h2, -⟩ := hw.2 s l e (by simp [hm])
      simp only [Option.map_some, Option.getD_some, hl h1 s l h2]

theorem masked (hN : Near P o h h') (p : G.Place) : P.masked p o h = P.masked p o h' := by
  unfold Program.masked
  cases P.role p with
  | input j a => exact at_without_congr _ _ j fun U hU _ => by rw [hN.t U hU]
  | kept S φ => exact at_congr _ _ fun U hU => by rw [hN.t U hU]
  | loose S φ w => exact at_congr _ _ fun U hU => by rw [hN.t U hU]
  | _ => rfl

theorem tiedHand (hP : P.Shape X) (hN : Near P o h h') (hl : P.Sealed → ∀ s l, P.needs s l → h.las s l = h'.las s l) :
    TiedHand P o h h' := by
  have key {k : Kind G.H G.σ} (w : G.Wire k) (hw : P.Placed False w) : SameWire P o h h' w := hN.wire hw False.elim
  have fit (p) := (hP.places p).1
  unfold Program.Fitted at fit
  refine ⟨fun p S φ e => ⟨?_, hN.masked p⟩, fun p S φ how e => ?_, fun p S t ws c b e w hw => ?_, fun c j φ e => ?_,
    fun j hj l hl i => key _ (((hP.dealers j hj).2.2.2.1 l hl).2 i).1, fun ι => key _ (hP.sides ι)⟩
  · have := fit p
    rw [e] at this
    exact all_mono this.2.2.1 fun w hw => hN.wire hw fun k => hl k.1
  · have := fit p
    rw [e] at this
    exact all_mono this.2.2.1 fun w hw => hN.wire hw fun k => hl k.1
  · have := fit p
    rw [e] at this
    exact key w (this.2.2.1 w hw)
  · exact all_mono (hP.claims c j φ e).2.1 fun w hw => key w hw.1

theorem tiedLoose (hP : P.Shape X) (hN : Near P o h h') (hl : ∀ s l, P.needs s l → h.las s l = h'.las s l) (p : G.Place) :
    TiedLoose P o h h' p := by
  intro S φ w e
  have := (hP.places p).1
  unfold Program.Fitted at this
  rw [e] at this
  exact ⟨all_mono this.2.2.1 fun w hw => hN.wire hw fun _ => hl, hN.masked p⟩

theorem tied (hP : P.Shape X) (hN : Near P o W.toHand W'.toHand)
    (hl : P.Sealed → ∀ s l, P.needs s l → W.las s l = W'.las s l) (hs : ∀ U, Reads o U → W.side U = W'.side U) :
    Tied P o W W' := ⟨hN.tiedHand hP hl, hs⟩

end Near

theorem TiedHand.refl (hP : P.Shape X) (o : Option G.H) (h : G.Hand) : TiedHand P o h h :=
  (Near.refl P o h).tiedHand hP fun _ _ _ _ => rfl
theorem TiedHand.las (hP : P.Shape X) (hs : ¬ P.Sealed) (o : Option G.H) (h : G.Hand) (las : G.Lass) :
    TiedHand P o { h with las := las } h := (Near.las P o h las).tiedHand hP fun k => absurd k hs
theorem TiedLoose.refl (hP : P.Shape X) (o : Option G.H) (h : G.Hand) (p : G.Place) : TiedLoose P o h h p :=
  (Near.refl P o h).tiedLoose hP (fun _ _ _ => rfl) p
theorem Tied.refl (hP : P.Shape X) (o : Option G.H) (W : G.World) : Tied P o W W := ⟨.refl hP o _, fun _ _ => rfl⟩

theorem TiedHand.symm (hT : TiedHand P o h h') : TiedHand P o h' h :=
  have key {k : Kind G.H G.σ} (w : G.Wire k) (hw : SameWire P o h h' w) : SameWire P o h' h w := fun e => (hw e).symm
  ⟨fun p S φ e => ⟨all_mono (hT.kept p S φ e).1 key, (hT.kept p S φ e).2.symm⟩,
    fun p S φ how e => all_mono (hT.opened p S φ how e) key, fun p S t ws c b e w hw => key w (hT.sum p S t ws c b e w hw),
    fun c j φ e => all_mono (hT.claim c j φ e) key, fun j hj l hl i => key _ (hT.bit j hj l hl i), fun ι => key _ (hT.side ι)⟩

theorem Tied.symm (hT : Tied P o W W') : Tied P o W' W := ⟨hT.hand.symm, fun U hU => (hT.side U hU).symm⟩

theorem all_forall {k : Kind G.H G.σ} {φ : G.Form k}
    (hφ : ∀ e, φ.All fun w => P.wire w o h e = P.wire w o h' e) : φ.All (SameWire P o h h') :=
  ⟨fun t ht => ⟨fun e => ((hφ e).1 t ht).1, fun e => ((hφ e).1 t ht).2.1, ((hφ 0).1 t ht).2.2⟩, fun w hw e => (hφ e).2 w hw⟩

/-- In a program that is not sealed, hands that differ in the pieces of loose places only are tied. -/
theorem TiedHand.of_apart {N : G.Matching} (hA : P.Apart N) (hs : ¬ P.Sealed) (hv : P.Values h) (hN : N.Alike h h')
    (hp : ∀ p, P.Matched p → ¬ P.Loose p → N.piece h.t p = N.piece h'.t p) : TiedHand P none h h' := by
  have key (e) := hA hs h h' e hv hN hp
  refine ⟨fun p S φ e => ⟨all_forall fun e' => ?_, ?_⟩, fun p S φ how e => all_forall fun e' => ?_,
    fun p S t ws c b e w hw e' => ?_, fun c j φ e => all_forall fun e' => (key e').2.1 c j φ e,
    fun j hj l hl i e' => (key e').2.2.1 j hj l hl i, fun ι e' => (key e').2.2.2 ι⟩
  · have := (key e').1 p
    rw [e] at this
    exact this.1
  · have := (key 0).1 p
    rw [e] at this
    exact this.2
  · have := (key e').1 p
    rw [e] at this
    exact this.1
  · have := (key e').1 p
    rw [e] at this
    exact this w hw

/-- The inputs have the same true replies there too. -/
theorem input_of_apart {N : G.Matching} (hA : P.Apart N) (hs : ¬ P.Sealed) (hv : P.Values h) (hN : N.Alike h h')
    (hp : ∀ p, P.Matched p → ¬ P.Loose p → N.piece h.t p = N.piece h'.t p) {p : G.Place} {j a} (hr : P.role p = .input j a)
    (x : G.H → G.Priv) (e : G.Replies) : P.truth h x e p = P.truth h' x e p := by
  have := (hA hs h h' e hv hN hp).1 p
  rw [hr] at this
  exact this x

/-! ## Values of the program -/
namespace TiedHand

theorem masked_checked (hT : TiedHand P o h h') {p : G.Place} (hp : P.Checked p) : P.masked p o h = P.masked p o h' := by
  rcases hp with ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩
  · exact (hT.kept p S φ e).2
  · simp only [Program.masked, e]

theorem net (hT : TiedHand P o h h') {p : G.Place} {e e' : G.Replies} (he : P.before (P.round p) e = P.before (P.round p) e') :
    P.net p o h e = P.net p o h' e' := by
  unfold Program.net
  cases hr : P.role p with
  | kept S φ => simp only [he, form_congr (hT.kept p S φ hr).1, (hT.kept p S φ hr).2]
  | opened S φ how => simp only [he, form_congr (hT.opened p S φ how hr), hT.masked_checked (.inr ⟨how, S, φ, hr⟩)]
  | _ => rfl

theorem truth (hT : TiedHand P none h h') {p : G.Place} (hl : TiedLoose P none h h' p) (hi : ∀ j a, P.role p ≠ .input j a)
    (x x' : G.H → G.Priv) (e : G.Replies) : P.truth h x e p = P.truth h' x' e p := by
  unfold Program.truth
  cases hr : P.role p with
  | input j a => exact absurd hr (hi j a)
  | kept S φ => simp only [form_congr (hT.kept p S φ hr).1, (hT.kept p S φ hr).2]
  | opened S φ how => simp only [form_congr (hT.opened p S φ how hr), hT.masked_checked (.inr ⟨how, S, φ, hr⟩)]
  | loose S φ w => simp only [form_congr (hl S φ w hr).1, (hl S φ w hr).2]
  | _ => rfl

theorem truth_checked (hT : TiedHand P none h h') {p : G.Place} (hp : P.Checked p) (x x' : G.H → G.Priv) (e : G.Replies) :
    P.truth h x e p = P.truth h' x' e p := by
  refine hT.truth (fun S φ w e => ?_) (fun j a e => ?_) x x' e <;>
  · rcases hp with ⟨S, φ, e'⟩ | ⟨how, S, φ, e'⟩ <;> simp [e] at e'

theorem summed (hT : TiedHand P none h h') (e : G.Replies) : P.summed h e = P.summed h' e := by
  funext p
  unfold Program.summed
  cases hr : P.role p with
  | sum S t ws c b => simp only [linear_congr (hT.sum p S t ws c b hr)]
  | _ => rfl

theorem holds (hT : TiedHand P none h h') (e : G.Replies) (c : G.Claim) : P.Holds h e c ↔ P.Holds h' e c :=
  forall₃_congr fun j φ hc => by rw [form_congr (hT.claim c j φ hc)]

theorem num (hT : TiedHand P none h h') (e : G.Replies) {j : G.H} (hj : j ∈ P.dealers) {l : G.Num} (hl : l ∈ P.numbers j) :
    P.num h e j l = P.num h' e j l := by
  unfold Program.num
  simp only [fun i => hT.bit j hj l hl i (P.before (P.tied + 1) e)]

theorem gap (hT : TiedHand P none h h') (e : G.Replies) : P.gap h e = P.gap h' e := by
  funext ι
  unfold Program.gap
  rw [hT.side ι, sum_congr rfl fun j hj => sum_congr rfl fun l hl => by rw [hT.num e hj hl]]

theorem run (hT : TiedHand P none h h') {x x' : G.H → G.Priv}
    (hi : ∀ p j a e, P.role p = .input j a → j ∉ G.plus.1 → P.truth h x e p = P.truth h' x' e p) (named : G.Replies) (r : ℕ) :
    P.run h x named r = P.run h' x' named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    simp only [Program.run, ih]
    split_ifs with h1 h2
    · unfold Program.Formed at h2
      cases hr : P.role p with
      | input j a => exact hi p j a _ hr (by simpa only [hr] using h2)
      | kept S φ => exact hT.truth_checked (.inl ⟨S, φ, hr⟩) _ _ _
      | opened S φ how => exact hT.truth_checked (.inr ⟨how, S, φ, hr⟩) _ _ _
      | _ => simp only [hr] at h2
    · rfl
    · rfl

end TiedHand

theorem truth_las (hP : P.Shape X) (hs : ¬ P.Sealed) (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) {p : G.Place}
    (hp : ¬ P.Loose p) (las : G.Lass) : P.truth { h with las := las } x e p = P.truth h x e p := by
  by_cases hi : ∃ j a, P.role p = .input j a
  · obtain ⟨j, a, hr⟩ := hi
    simp only [Program.truth, Program.masked, hr]
    rfl
  · exact (TiedHand.las hP hs none h las).truth (.of_not hp) (fun j a e => hi ⟨j, a, e⟩) x x e

/-! ## The link and the check -/
namespace Tied

theorem nu (hW : Tied P o W W') (j : G.H) (t : G.Sums) : Program.nu j t o W = Program.nu j t o W' :=
  at_without_congr _ _ j fun U hU _ => by rw [hW.side U hU]

theorem coin (hW : Tied P o W W') (b : Bool) : Program.coin b o W = Program.coin b o W' :=
  at_congr _ _ fun U hU => by rw [hW.side U hU]

theorem partMask (hW : Tied P o W W') (j : G.H) (i) : Program.partMask j i o W = Program.partMask j i o W' :=
  Prod.ext (at_without_congr _ _ j fun U hU _ => by rw [hW.side U hU]) (at_without_congr _ _ j fun U hU _ => by rw [hW.side U hU])

theorem levelMask (hW : Tied P o W W') (c : G.Rg) (i m) : Program.levelMask c i m o W = Program.levelMask c i m o W' :=
  at_congr _ _ fun U hU => by rw [hW.side U hU]

theorem leafBit_num (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied ≤ n) {j : G.H} (hj : j ∈ P.dealers) {l : G.Num}
    (hl : l ∈ P.numbers j) (i : G.Digit) : P.leafBit j o W v (.num l i) = P.leafBit j o W' v' (.num l i) := by
  simp only [Program.leafBit]
  rw [hv.before (by omega), hW.hand.bit j hj l hl i]

theorem leafBit_nu (hW : Tied P o W W') (hv : Agree n v v') (hn : 1 ≤ n) (j : G.H) (t i) :
    P.leafBit j o W v (.nu t i) = P.leafBit j o W' v' (.nu t i) := by
  simp only [Program.leafBit]
  rw [hv.reply ((when_nbit_le P j t i).trans hn)]
  congr 1
  exact at_without_congr _ _ j fun U hU _ => by simp only [hW.side U hU]

theorem leafBit_quot (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) (j : G.H) (t i) :
    P.leafBit j o W v (.quot t i) = P.leafBit j o W' v' (.quot t i) := by
  simp only [Program.leafBit]
  rw [hv.reply ((when_kbit_le P j t i).trans hn)]
  congr 1
  exact at_without_congr _ _ j fun U hU _ => by simp only [hW.side U hU]

theorem leafBit (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) {j : G.H} (hj : j ∈ P.dealers) {l : G.Leaf}
    (hl : P.Uses j l) : P.leafBit j o W v l = P.leafBit j o W' v' l := by
  cases l with
  | num l i => exact hW.leafBit_num hv (by omega) hj hl.1 i
  | nu t i => exact hW.leafBit_nu hv (by omega) j t i
  | quot t i => exact hW.leafBit_quot hv hn j t i

theorem leaves (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 3 ≤ n) {j : G.H} (hj : j ∈ P.dealers) :
    P.leaves j o W v = P.leaves j o W' v' := by
  funext x
  unfold Program.leaves
  cases hl : P.leafAt j x with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.getD_some, hv.eta hn,
      hW.leafBit hv (show P.tied + 2 ≤ n by omega) hj ((hP.dealers j hj).2.2.2.2.1 x l hl)]

theorem partWire (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 4 ≤ n) (j : G.H) :
    P.partWire j o W v = P.partWire j o W' v' := by
  funext i
  unfold Program.partWire
  split_ifs with hi
  · rw [hW.partMask, hv.reply ((when_part_le P j _).trans hn)]
  · rfl

theorem stage (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 4 ≤ n) (j : G.H) :
    P.stage j o W v = P.stage j o W' v' := by
  funext i
  unfold Program.stage
  rw [hW.partWire hv hn, hv.goal (by omega), hv _ hn]

theorem linkRow (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.depth ≤ n) (l : G.Line) :
    P.linkRow o W v l = P.linkRow o W' v' l := by
  have hl (hL : P.Linked) : P.tied + 4 ≤ n := (hP.link hL).2.1.trans hn
  cases l with
  | coin b =>
    simp only [Program.linkRow]
    split_ifs with hL
    · rw [hW.coin, hv.reply ((when_coin_le P b).trans (by have := hl hL; omega))]
    · rfl
  | layer j i =>
    by_cases hj : j ∈ P.dealers
    · simp only [Program.linkRow, hW.stage hv (hl ⟨j, hj⟩), hW.partWire hv (hl ⟨j, hj⟩)]
    · simp only [Program.linkRow, hj, false_and, if_false]
  | leaves j =>
    by_cases hj : j ∈ P.dealers
    · have h4 := hl ⟨j, hj⟩
      simp only [Program.linkRow, hW.stage hv h4, hj, if_true, hv.eta (show P.tied + 3 ≤ n by omega)]
      congr 1
      funext s
      congr 2
      funext x
      cases hx : P.leafAt j x with
      | none => rfl
      | some l =>
        simp only [Option.map_some, Option.getD_some,
          hW.leafBit hv (show P.tied + 2 ≤ n by omega) hj ((hP.dealers j hj).2.2.2.2.1 x l hx)]
    · simp only [Program.linkRow, hj, if_false]
  | place p => rfl
  | claim c => rfl

theorem row (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.depth ≤ n) (c : G.Rg) (l : G.Line) :
    P.row c o W v l = P.row c o W' v' l := by
  cases l with
  | place p =>
    have le (h : ¬ P.Loose p) : P.round p ≤ n := (hP.round_depth h).trans hn
    simp only [Program.row]
    cases hr : P.role p with
    | kept S φ =>
      have := le fun ⟨_, _, _, e⟩ => by rw [hr] at e; cases e
      cases P.into (G.sort p) c with
      | none => rfl
      | some ι =>
        simp only [formRow_congr ι (hW.hand.kept p S φ hr).1, (hW.hand.kept p S φ hr).2, hv.replies_at this,
          hv.before (this.trans n.le_succ)]
    | opened S φ how =>
      have := le fun ⟨_, _, _, e⟩ => by rw [hr] at e; cases e
      cases P.into (G.sort p) c with
      | none => rfl
      | some ι =>
        simp only [formRow_congr ι (hW.hand.opened p S φ how hr), hW.hand.masked_checked (.inr ⟨how, S, φ, hr⟩),
          hv.replies_at this, hv.before (this.trans n.le_succ)]
    | _ => rfl
  | claim m =>
    simp only [Program.row, hv.before (P := P) (Nat.succ_le_succ hn)]
    cases hr : P.claim m with
    | none => rfl
    | some a =>
      cases P.into (G.claimSort m) c with
      | none => rfl
      | some ι => exact formRow_congr ι (hW.hand.claim m a.1 a.2 hr) _ _
  | coin b => cases c <;> first | exact hW.linkRow hP hv hn (.coin b) | rfl
  | layer j i => cases c <;> first | exact hW.linkRow hP hv hn (.layer j i) | rfl
  | leaves j => cases c <;> first | exact hW.linkRow hP hv hn (.leaves j) | rfl

theorem entries (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.depth ≤ n) (c : G.Rg) :
    P.entries c o W v = P.entries c o W' v' := by
  funext s
  unfold Program.entries
  simp only [hW.row hP hv hn, hv.omega hn]

theorem batch (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.depth ≤ n) (c : G.Rg) :
    P.batch c o W v = P.batch c o W' v' := by
  have h1 (s) : ((G.ring c).pts.at ((G.ring c).slot s) o fun U => (W.side U).last c s) =
      (G.ring c).pts.at ((G.ring c).slot s) o fun U => (W'.side U).last c s := at_congr _ _ fun U hU => by rw [hW.side U hU]
  unfold Program.batch Program.products
  simp only [hW.row hP hv hn, hv.omega hn, hW.entries hP hv hn, h1]

theorem levelWire (hW : Tied P o W W') (hv : Agree n v v') (c : G.Rg) {i : ℕ} (hn : P.depth + i + 1 ≤ n) :
    P.levelWire c o W v i = P.levelWire c o W' v' i := by
  funext m
  unfold Program.levelWire
  split_ifs with hi
  · rw [hW.levelMask, hv.reply ((when_level_le P c _ _).trans hn)]
  · rfl

theorem folded (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (c : G.Rg) {i : ℕ} (hn : P.depth + i ≤ n) :
    P.folded c o W v i = P.folded c o W' v' i := by
  induction i with
  | zero => exact hW.batch hP hv hn c
  | succ i ih => simp only [Program.folded, ih (by omega), hW.levelWire hv c hn, hv (P.depth + i + 1) hn]

theorem delta (hW : Tied P o W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) : P.delta o W v = P.delta o W' v' := by
  funext t s
  have hs (ι e) : P.wire (P.side ι) o W.toHand e = P.wire (P.side ι) o W'.toHand e := hW.hand.side ι e
  unfold Program.delta
  simp only [hW.nu, fun j => hv.reply (P := P) ((when_note_le P j t).trans hn), hv.lam (show P.tied + 1 ≤ n by omega),
    hv.before (P := P) (show P.tied + 1 ≤ n + 1 by omega), hs]

theorem tested (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.last ≤ n) (c : G.Rg) :
    P.tested c o W v = P.tested c o W' v' := by
  have hd := (depth_le_last P).trans hn
  funext i s
  cases i with
  | none =>
    cases c with
    | odd =>
      simp only [Program.tested]
      split_ifs with hL
      · rw [hW.delta hv (by have := hP.link hL; omega)]
      · rfl
    | _ => rfl
  | some i =>
    simp only [Program.tested, hW.folded hP hv c ((blocks_le_last P c).trans hn), hW.entries hP hv hd, hW.batch hP hv hd,
      fun s => hv.reply (P := P) ((when_opened_le P c s).trans hn)]

theorem blinded (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') (hn : P.last ≤ n) (c : G.Rg)
    {b b' : G.Sets → G.Tested → (G.ring c).Λ} (hb : ∀ U, Reads o U → b U = b' U) :
    P.blinded c o W v b = P.blinded c o W' v' b' := by
  unfold Program.blinded
  rw [hW.tested hP hv hn]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [at_congr _ _ fun U hU => by rw [hb U hU]]

theorem term_bundle (hW : Tied P o W W') {b : G.Bundle} (hv : ∀ p, P.bundle p = some b →
    P.before (P.round p) (P.replies v) = P.before (P.round p) (P.replies v')) :
    P.term o W v (.bundle b) = P.term o W' v' (.bundle b) := by
  have : P.joined b (P.net · o W.toHand (P.replies v)) = P.joined b (P.net · o W'.toHand (P.replies v')) :=
    funext fun s => sum_congr rfl fun p hp => congrArg _ (hW.hand.net (hv p (mem_filter.1 hp).2.1))
  simp only [Program.term, this]

theorem term (hP : P.Shape X) (hW : Tied P o W W') (hv : Agree n v v') {y : G.Spot} (hy : P.when y ≠ 0)
    (hn : P.when y ≤ n + 1) (hl : ∀ p, y = .prog p → TiedLoose P o W.toHand W'.toHand p) :
    P.term o W v y = P.term o W' v' y := by
  cases y with
  | prog p =>
    rw [when_prog hy] at hn
    simp only [Program.term, hv.before hn]
    cases hr : P.role p with
    | kept S φ => simp only [form_congr (hW.hand.kept p S φ hr).1, (hW.hand.kept p S φ hr).2]
    | opened S φ how =>
      simp only [form_congr (hW.hand.opened p S φ how hr), hW.hand.masked_checked (.inr ⟨how, S, φ, hr⟩)]
    | loose S φ w => simp only [form_congr (hl p rfl S φ w hr).1, (hl p rfl S φ w hr).2]
    | sum S t ws c b => simp only [linear_congr (hW.hand.sum p S t ws c b hr)]
    | _ => rfl
  | coin b => simp only [Program.term, hW.coin]
  | level c i m =>
    have : P.depth + i ≤ n := by
      revert hy hn
      simp only [Program.when]
      split_ifs <;> omega
    simp only [Program.term, hW.folded hP hv c this, hW.levelMask]
  | opened c s =>
    have : P.depth + (P.blocks c).length ≤ n := by
      revert hy hn
      simp only [Program.when]
      split_ifs with hc
      · have := blocks_lt_closing hc
        omega
      · omega
    simp only [Program.term, hW.folded hP hv c this]
  | bundle b => exact hW.term_bundle fun p hp => hv.before ((round_le_bundle hp).trans hn)
  | _ => rfl

/-- On one view no round is asked for. -/
theorem term_same (hP : P.Shape X) (hW : Tied P o W W') (v : G.Seen) {y : G.Spot}
    (hl : ∀ p, y = .prog p → TiedLoose P o W.toHand W'.toHand p) : P.term o W v y = P.term o W' v y := by
  cases y with
  | prog p =>
    by_cases hy : P.when (.prog p) = 0
    · simp only [Program.term]
      cases hr : P.role p with
      | kept S φ => simp only [form_congr (hW.hand.kept p S φ hr).1, (hW.hand.kept p S φ hr).2]
      | opened S φ how =>
        simp only [form_congr (hW.hand.opened p S φ how hr), hW.hand.masked_checked (.inr ⟨how, S, φ, hr⟩)]
      | loose S φ w => simp only [form_congr (hl p rfl S φ w hr).1, (hl p rfl S φ w hr).2]
      | sum S t ws c b => simp only [linear_congr (hW.hand.sum p S t ws c b hr)]
      | _ => rfl
    · exact hW.term hP (.refl _ v) hy (Nat.le_succ _) hl
  | coin b => simp only [Program.term, hW.coin]
  | level c i m => simp only [Program.term, hW.folded hP (.refl _ v) c le_rfl, hW.levelMask]
  | opened c s => simp only [Program.term, hW.folded hP (.refl _ v) c le_rfl]
  | bundle b => exact hW.term_bundle fun _ _ => rfl
  | _ => rfl

theorem numN (hW : Tied P none W W') (hv : Agree n v v') (hn : 1 ≤ n) (j : G.H) : numN P W v j = numN P W' v' j := by
  funext t
  simp only [Game.numN, hW.leafBit_nu hv hn]

theorem numK (hW : Tied P none W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) (j : G.H) : numK P W v j = numK P W' v' j := by
  funext t
  simp only [Game.numK, hW.leafBit_quot hv hn]

theorem num (hW : Tied P none W W') (hv : Agree n v v') (hn : P.tied ≤ n) {j : G.H} (hj : j ∈ P.dealers) {l : G.Num}
    (hl : l ∈ P.numbers j) : P.num W.toHand (P.replies v) j l = P.num W'.toHand (P.replies v') j l := by
  rw [hW.hand.num _ hj hl, num_before (hv.before (by omega))]

theorem gap (hW : Tied P none W W') (hv : Agree n v v') (hn : P.tied ≤ n) :
    P.gap W.toHand (P.replies v) = P.gap W'.toHand (P.replies v') := by
  rw [hW.hand.gap, gap_before (hv.before (by omega))]

theorem eps (hW : Tied P none W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) {j : G.H} (hj : j ∈ P.dealers) :
    eps P W v j = eps P W' v' j := by
  funext t
  unfold Game.eps
  rw [hW.numN hv (by omega), hW.numK hv hn, hv.hatted (by omega), hv.reply ((when_note_le P j t).trans hn),
    sum_congr rfl fun l hl => by rw [hW.num hv (by omega) hj hl]]

theorem lucky_false (hW : Tied P none W W') (hv : Agree n v v') (h1 : 1 ≤ n) (hn : P.tied ≤ n) (a : G.Expansion) :
    Lucky P W v a false ↔ Lucky P W' v' a false := by
  simp only [Lucky, hW.gap hv hn, hW.numN hv h1, hW.nu]

theorem lucky_true (hW : Tied P none W W') (hv : Agree n v v') (hn : P.tied + 2 ≤ n) (a : G.Expansion) :
    Lucky P W v a true ↔ Lucky P W' v' a true := by
  simp only [Lucky]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [hW.eps hv hn hj]
  refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun l hl => ?_
  rw [hW.eps hv hn hl]

theorem slipped (hP : P.Shape X) (hW : Tied P none W W') (hv : Agree n v v') (hn : P.last ≤ n) (c : G.Rg) :
    Slipped P W v c ↔ Slipped P W' v' c := by
  have hd := (depth_le_last P).trans hn
  have hr (y) : P.reply v y = P.reply v' y := hv.reply ((when_le_last hP y).trans hn)
  have ht (y) (hy : P.when y ≠ 0) (h0 : ∀ p, y ≠ .prog p) : P.term none W v y = P.term none W' v' y :=
    hW.term hP hv hy (((when_le_last hP y).trans hn).trans (Nat.le_succ _)) fun p e => absurd e (h0 p)
  unfold Slipped
  simp only [hW.row hP hv hd, hW.tested hP hv hn, hr]
  refine and_congr_left fun _ => or_congr_right (or_congr ?_ ?_)
  · exact exists₂_congr fun i m => and_congr_right fun hy => by rw [ht _ hy (fun p e => by cases e)]
  · refine exists_congr fun s => and_congr_right fun hc => ?_
    have := blocks_lt_closing hc
    rw [ht _ (by simp only [Program.when, if_pos hc]; omega) (fun p e => by cases e)]

theorem forged (hP : P.Shape X) (hW : Tied P none W W') (hv : Agree n v v') (hn : P.depth ≤ n) (j : G.H) :
    Forged P W v j ↔ Forged P W' v' j := by
  refine and_congr_right fun hj => ?_
  have h4 : P.tied + 4 ≤ n := (hP.link ⟨j, hj⟩).2.1.trans hn
  rw [hW.leaves hP hv (by omega) hj, hv.goal (by omega), hW.partWire hv h4, hv _ h4]

end Tied

theorem term_append (hP : P.Shape X) (o : Option G.H) {y : G.Spot} (v w : G.Seen) (hy : P.when y ≠ 0)
    (h : P.when y ≤ v.length + 1) : P.term o W (v ++ w) y = P.term o W v y :=
  (Tied.refl hP o W).term hP (.append v w) hy h fun p _ => .refl hP o _ p

/-- Sum places read no lasting wire. -/
theorem term_las (hP : P.Shape X) (o : Option G.H) {y : G.Spot} (hy : P.IsSum y) (v : G.Seen) (las : G.Lass) :
    P.term o ⟨{ W.toHand with las := las }, W.side⟩ v y = P.term o W v y := by
  obtain ⟨p, S, a, ws, c, b, rfl, e⟩ := hy
  have hf := (hP.places p).1
  simp only [Program.Fitted, e] at hf
  simp only [Program.term, e]
  rw [linear_congr fun w hw => (Near.las P o W.toHand las).wire (hf.2.2.1 w hw) False.elim]

/-- Leaves read no lasting wire. -/
theorem leaves_las (hP : P.Shape X) (o : Option G.H) {j : G.H} (hj : j ∈ P.dealers) (v : G.Seen) (las : G.Lass) :
    P.leaves j o ⟨{ W.toHand with las := las }, W.side⟩ v = P.leaves j o W v := by
  funext x
  unfold Program.leaves
  cases hl : P.leafAt j x with
  | none => rfl
  | some l =>
    cases l with
    | num l i =>
      simp only [Option.map_some, Option.getD_some, Program.leafBit]
      rw [(Near.las P o W.toHand las).wire
        (((hP.dealers j hj).2.2.2.1 l ((hP.dealers j hj).2.2.2.2.1 x _ hl).1).2 i).1 False.elim]
    | _ => rfl

/-! ## Lists -/
namespace Agree

theorem total (hv : Agree n v v') (hn : P.tied + 1 ≤ n) (j : G.H) (W : G.World) : P.total j W v = P.total j W v' := by
  funext t
  unfold Program.total
  rw [hv.hatted hn, num_before (hv.before (by omega))]

theorem quotient (hv : Agree n v v') (hn : P.tied + 1 ≤ n) (j : G.H) (W : G.World) : P.quotient j W v = P.quotient j W v' := by
  funext t
  unfold Program.quotient
  rw [hv.total hn]

theorem leafBit (hv : Agree n v v') (hn : P.tied + 2 ≤ n) (j : G.H) (o : Option G.H) (W : G.World) :
    P.leafBit j o W v = P.leafBit j o W v' := by
  funext l
  cases l with
  | num l i => simp only [Program.leafBit, hv.before (P := P) (show P.tied + 1 ≤ n + 1 by omega)]
  | nu t i => simp only [Program.leafBit, hv.reply ((when_nbit_le P j t i).trans (show 1 ≤ n by omega))]
  | quot t i => simp only [Program.leafBit, hv.reply ((when_kbit_le P j t i).trans hn)]

theorem leaves (hv : Agree n v v') (hn : P.tied + 3 ≤ n) (j : G.H) (o : Option G.H) (W : G.World) :
    P.leaves j o W v = P.leaves j o W v' := by
  funext x
  unfold Program.leaves
  rw [hv.eta hn, hv.leafBit (by omega)]

theorem listed (hv : Agree n v v') {y : G.Spot} (hy : P.when y ≠ 0) (hn : P.when y ≤ n + 1) (W : G.World) (x : G.Priv)
    (d : G.Replies) (z : ℕ → G.K.Λ) : P.listed W x v d z y = P.listed W x v' d z y := by
  cases y with
  | prog p =>
    rw [when_prog hy] at hn
    simp only [Program.listed, hv.before hn]
  | note j t =>
    have : P.tied + 1 ≤ n := by
      revert hy hn
      simp only [Program.when]
      split_ifs <;> omega
    simp only [Program.listed, hv.total this]
  | kbit j t i =>
    have : P.tied + 1 ≤ n := by
      revert hy hn
      simp only [Program.when]
      split_ifs <;> omega
    simp only [Program.listed, hv.quotient this]
  | part j i =>
    have : P.tied + 3 ≤ n := by
      revert hy hn
      simp only [Program.when]
      split_ifs <;> omega
    simp only [Program.listed, hv.leaves this]
  | _ => rfl

theorem term (hP : P.Shape X) (hv : Agree n v v') {y : G.Spot} (hy : P.when y ≠ 0) (hn : P.when y ≤ n + 1) (o : Option G.H)
    (W : G.World) : P.term o W v y = P.term o W v' y :=
  (Tied.refl hP o W).term hP hv hy hn fun p _ => .refl hP o _ p

theorem actual (hP : P.Shape X) (hv : Agree n v v') {y : G.Spot} (hy : P.when y ≠ 0) (hn : P.when y ≤ n + 1) (W : G.World)
    (x : G.H → G.Priv) (z : ℕ → G.K.Λ) : actual P W x v z y = actual P W x v' z y := by
  unfold Game.actual
  cases P.owner y with
  | none => exact hv.term hP hy hn none W
  | some j => exact hv.listed hy hn W _ _ z

theorem truth (hv : Agree n v v') {p : G.Place} (hn : P.round p ≤ n + 1) (h : G.Hand) (x : G.H → G.Priv) :
    P.truth h x (P.replies v) p = P.truth h x (P.replies v') p := truth_before (hv.before hn) h x

theorem summed (hv : Agree n v v') {p : G.Place} (hn : P.round p ≤ n + 1) (h : G.Hand) :
    P.summed h (P.replies v) p = P.summed h (P.replies v') p := summed_before (hv.before hn) h

theorem privately (hv : Agree n v v') {p : G.Place} (hn : P.round p ≤ n + 1) (j : G.H) (x : G.Own) (y : G.Entry) :
    P.privately j x (P.replies v) y p = P.privately j x (P.replies v') y p := privately_before (hv.before hn) j x y

theorem num (hv : Agree n v v') (hn : P.tied ≤ n) (h : G.Hand) : P.num h (P.replies v) = P.num h (P.replies v') :=
  num_before (hv.before (by omega)) h

theorem gap (hv : Agree n v v') (hn : P.tied ≤ n) (h : G.Hand) : P.gap h (P.replies v) = P.gap h (P.replies v') :=
  gap_before (hv.before (by omega)) h

theorem holds (hv : Agree n v v') (hn : P.depth ≤ n) (h : G.Hand) (c : G.Claim) :
    P.Holds h (P.replies v) c ↔ P.Holds h (P.replies v') c := holds_before (hv.before (by omega)) h c

end Agree

theorem listed_append (hP : P.Shape X) {y : G.Spot} (v w : G.Seen) (hy : P.when y ≠ 0) (h : P.when y ≤ v.length + 1)
    (x : G.Priv) (d : G.Replies) (z : ℕ → G.K.Λ) : P.listed W x (v ++ w) d z y = P.listed W x v d z y :=
  have _ := hP
  (Agree.append v w).listed hy h W x d z

theorem actual_append (hP : P.Shape X) {y : G.Spot} (v w : G.Seen) (hy : P.when y ≠ 0) (h : P.when y ≤ v.length + 1)
    (x : G.H → G.Priv) (z : ℕ → G.K.Λ) : actual P W x (v ++ w) z y = actual P W x v z y :=
  (Agree.append v w).actual hP hy h W x z

/-- Lists read no lasting wire. -/
theorem listed_las (x : G.Priv) (v : G.Seen) (d : G.Replies) (z : ℕ → G.K.Λ) (las : G.Lass) (y : G.Spot) :
    P.listed ⟨{ W.toHand with las := las }, W.side⟩ x v d z y = P.listed W x v d z y := by
  cases y <;> rfl

end SeedEngine.Proof.Game
