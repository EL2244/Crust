import SeedEngine.Proof.Game.Spread
import SeedEngine.Proof.SharingTools
/-! Values that a party knows: two worlds that agree on what it holds give it the same lists, leaves and own rows. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {P : G.Program} {W W' W'' : G.World} {D D' : G.H → G.World} {S S' : Set G.H} {j : G.H}

/-- Two worlds agree on the streams of the sets without `j` and on the carried values that `j` knows. -/
structure Sees (P : G.Program) (j : G.H) (W W' : G.World) : Prop where
  t : ∀ U : G.Sets, j ∉ U.1 → W.t U = W'.t U ∧ W.side U = W'.side U
  vals : ∀ s c, j ∈ P.knows s c → W.vals s c = W'.vals s c

/-- They also hold the same elements at the carried wires that `j` knows. -/
structure Knows (P : G.Program) (j : G.H) (W W' : G.World) : Prop extends Sees P j W W' where
  car : ∀ s c, j ∈ P.knows s c → W.car s c = W'.car s c

theorem without_congr {H R : Type} [Zero R] {f : ℕ} {i : H} {p p' : Sets H f → R} (h : ∀ U : Sets H f, i ∉ U.1 → p U = p' U) :
    without i p = without i p' := by
  funext U
  unfold without
  split_ifs with hU
  exacts [rfl, h U hU]

theorem reads_of_knows {s : G.S} {c : G.Car s} (h : j ∈ P.knows s c) : ∃ a, P.reads s c = some a ∧ j ∈ a.knows := by
  unfold Program.knows at h
  cases ha : P.reads s c with
  | none => simp [ha] at h
  | some a => exact ⟨a, rfl, by simpa [ha] using h⟩

namespace Sees

theorem refl (P : G.Program) (j : G.H) (W : G.World) : Sees P j W W := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

theorem symm (h : Sees P j W W') : Sees P j W' W :=
  ⟨fun U hU => ⟨(h.t U hU).1.symm, (h.t U hU).2.symm⟩, fun s c hc => (h.vals s c hc).symm⟩

theorem trans (h : Sees P j W W') (h' : Sees P j W' W'') : Sees P j W W'' :=
  ⟨fun U hU => ⟨(h.t U hU).1.trans (h'.t U hU).1, (h.t U hU).2.trans (h'.t U hU).2⟩,
    fun s c hc => (h.vals s c hc).trans (h'.vals s c hc)⟩

theorem inside (P : G.Program) (j : G.H) (W : G.World) : Sees P j (P.inside j W) W :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ hc => if_pos hc⟩

theorem within (h : Sees P j W W') {U : G.Sets} (hU : j ∉ U.1) : P.within U.1 W.vals = P.within U.1 W'.vals := by
  funext s c
  unfold Program.within
  split_ifs with hc
  exacts [h.vals s c (hc j hU), rfl]

theorem mine_vals (h : Sees P j W W') : (P.mine j W.toHand).vals = (P.mine j W'.toHand).vals := by
  funext s c
  show (if j ∈ P.knows s c then W.vals s c else none) = if j ∈ P.knows s c then W'.vals s c else none
  split_ifs with hc
  exacts [h.vals s c hc, rfl]

theorem held (h : Sees P j W W') : Program.held j W.t = Program.held j W'.t := by
  funext U
  unfold Program.held
  split_ifs with hU
  exacts [rfl, congrArg some (h.t U hU).1]

theorem own (h : Sees P j W W') (x : G.Priv) : P.own j W.toHand x = P.own j W'.toHand x := by
  unfold Program.own
  rw [h.mine_vals, h.held]

/-- The worlds in which `j` computes agree on all that it knows. -/
theorem knows (h : Sees P j W W') : Knows P j (P.inside j W) (P.inside j W') :=
  ⟨((inside P j W).trans h).trans (inside P j W').symm, fun s c _ =>
    congrArg (fun x : G.Vals => (x s c).getD 0) h.mine_vals⟩

/-- Against a world of values, the world in which `j` computes holds the values. -/
theorem knows_values (h : Sees P j W W') (hv : P.Values W'.toHand) : Knows P j (P.inside j W) W' :=
  ⟨(inside P j W).trans h, fun s c hc => by
    obtain ⟨a, ha, -⟩ := reads_of_knows hc
    show (if j ∈ P.knows s c then W.vals s c else none).getD 0 = W'.car s c
    rw [if_pos hc, h.vals s c hc, (hv.1 s c).2, ha]
    rfl⟩

theorem nu (h : Sees P j W W') (t : G.Sums) (o : Option G.H) : Program.nu j t o W = Program.nu j t o W' := by
  unfold Program.nu
  rw [without_congr fun U hU => by rw [(h.t U hU).2]]

theorem nbitMask (h : Sees P j W W') (t : G.Sums) (i : Fin (G.modulus t.1).nbits) (o : Option G.H) :
    Program.bitMask j (fun U => (W.side U).nbit j t i) o = Program.bitMask j (fun U => (W'.side U).nbit j t i) o :=
  congrArg _ (without_congr fun U hU => by simp only [(h.t U hU).2])

theorem kbitMask (h : Sees P j W W') (t : G.Sums) (i : Fin (G.modulus t.1).kbits) (o : Option G.H) :
    Program.bitMask j (fun U => (W.side U).kbit j t i) o = Program.bitMask j (fun U => (W'.side U).kbit j t i) o :=
  congrArg _ (without_congr fun U hU => by simp only [(h.t U hU).2])

theorem partMask (h : Sees P j W W') (i : Fin (parts G.deep)) (o : Option G.H) :
    Program.partMask j i o W = Program.partMask j i o W' := by
  unfold Program.partMask
  rw [without_congr (p := fun U => ((W.side U).part j i).1) fun U hU => by rw [(h.t U hU).2],
    without_congr (p := fun U => ((W.side U).part j i).2) fun U hU => by rw [(h.t U hU).2]]

theorem masked (h : Sees P j W W') {p : G.Place} {a} (hp : P.role p = .input j a) (o : Option G.H) :
    P.masked p o W.toHand = P.masked p o W'.toHand := by
  unfold Program.masked
  simp only [hp]
  rw [without_congr fun U hU => by rw [(h.t U hU).1]]

theorem partWire (h : Sees P j W W') (o : Option G.H) (v : G.Seen) : P.partWire j o W v = P.partWire j o W' v := by
  funext i
  unfold Program.partWire
  split_ifs
  exacts [by rw [h.partMask], rfl]

theorem stage (h : Sees P j W W') (o : Option G.H) (v : G.Seen) (i : ℕ) : P.stage j o W v i = P.stage j o W' v i := by
  unfold Program.stage
  rw [h.partWire]

theorem privately (h : Sees P j W W') (x : G.Priv) (e : G.Replies) (y : G.Entry) :
    P.privately j (P.own j W.toHand x) e y = P.privately j (P.own j W'.toHand x) e y := by rw [h.own]

/-- The true reply of an input of `j`. -/
theorem truth (h : Sees P j W W') {p : G.Place} {a} (hp : P.role p = .input j a) {x x' : G.H → G.Priv} (hx : x j = x' j)
    (e : G.Replies) : P.truth W.toHand x e p = P.truth W'.toHand x' e p := by
  have hm := h.masked hp none
  unfold Program.truth
  simp only [hp]
  rw [hm, h.own, hx]

end Sees

namespace Knows

theorem refl (P : G.Program) (j : G.H) (W : G.World) : Knows P j W W := ⟨Sees.refl P j W, fun _ _ _ => rfl⟩

theorem symm (h : Knows P j W W') : Knows P j W' W := ⟨h.toSees.symm, fun s c hc => (h.car s c hc).symm⟩

theorem trans (h : Knows P j W W') (h' : Knows P j W' W'') : Knows P j W W'' :=
  ⟨h.toSees.trans h'.toSees, fun s c hc => (h.car s c hc).trans (h'.car s c hc)⟩

theorem wire (h : Knows P j W W') {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Placed False w) (hk : P.Known j w)
    (o : Option G.H) (e : G.Replies) : P.wire w o W.toHand e = P.wire w o W'.toHand e := by
  unfold Program.wire
  have h1 : (fun U : G.Sets => w.piece U (W.t U) (P.within U.1 W.vals) e) =
      fun U : G.Sets => w.piece U (W'.t U) (P.within U.1 W'.vals) e := by
    funext U
    by_cases hU : j ∈ U.1
    · rw [hk.1 U _ _ _ hU, hk.1 U _ _ _ hU]
    · rw [(h.t U hU).1, h.toSees.within hU]
  have h2 : ∀ s c, ((w.carried s c e).map fun m => m.map (W.car s c)).getD 0 =
      ((w.carried s c e).map fun m => m.map (W'.car s c)).getD 0 := by
    intro s c
    cases hm : w.carried s c e with
    | none => rfl
    | some m => rw [h.car s c (hk.2 s c e (by rw [hm]; rfl))]
  have h3 : ∀ s l, w.lasting s l e = none := fun s l => by
    cases hm : w.lasting s l e with
    | none => rfl
    | some m => exact (hw.2 s l e (by rw [hm]; rfl)).1.elim
  simp only [h1, h2, h3, Option.map_none]

theorem linear (h : Knows P j W W') {k : Kind G.H G.σ} {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, P.Placed False w ∧ P.Known j w)
    (c : G.σ → k.P) (o : Option G.H) (e : G.Replies) : P.linear ws c o W.toHand e = P.linear ws c o W'.toHand e := by
  unfold Program.linear
  rw [List.map_congr_left fun w hw' => by rw [h.wire (hw w hw').1 (hw w hw').2]]

theorem form (h : Knows P j W W') {k : Kind G.H G.σ} {φ : G.Form k} (hφ : φ.All fun w => P.Placed False w ∧ P.Known j w)
    (c : G.σ → k.P) (o : Option G.H) (e : G.Replies) : P.form φ c o W.toHand e = P.form φ c o W'.toHand e := by
  unfold Program.form
  rw [h.linear hφ.2, List.map_congr_left fun t ht => by
    rw [h.wire (hφ.1 t ht).1.1 (hφ.1 t ht).1.2, h.wire (hφ.1 t ht).2.1.1 (hφ.1 t ht).2.1.2]]

theorem formRow (h : Knows P j W W') {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) {φ : G.Form k}
    (hφ : φ.All fun w => P.Placed False w ∧ P.Known j w) (y : G.σ → k.P) (o : Option G.H) (e : G.Replies) :
    P.formRow ι φ y o W.toHand e = P.formRow ι φ y o W'.toHand e := by
  unfold Program.formRow
  rw [List.map_congr_left fun t ht => by
    rw [h.wire (hφ.1 t ht).1.1 (hφ.1 t ht).1.2, h.wire (hφ.1 t ht).2.1.1 (hφ.1 t ht).2.1.2]]
  simp only [h.linear hφ.2]

theorem num (hP : P.Shape X) (h : Knows P j W W') (hj : j ∈ P.dealers) {l : G.Num} (hl : l ∈ P.numbers j) (e : G.Replies) :
    P.num W.toHand e j l = P.num W'.toHand e j l := by
  have hb := ((hP.dealers j hj).2.2.2.1 l hl).2
  unfold Program.num
  simp only [fun i => h.wire (hb i).1 (hb i).2]

theorem leafBit (hP : P.Shape X) (h : Knows P j W W') (hj : j ∈ P.dealers) (o : Option G.H) (v : G.Seen) {l : G.Leaf}
    (hl : P.Uses j l) : P.leafBit j o W v l = P.leafBit j o W' v l := by
  cases l with
  | num l i => exact h.wire (((hP.dealers j hj).2.2.2.1 l hl.1).2 i).1 (((hP.dealers j hj).2.2.2.1 l hl.1).2 i).2 _ _
  | nu t i => exact congrArg (· + _) (h.toSees.nbitMask t i o)
  | quot t i => exact congrArg (· + _) (h.toSees.kbitMask t i o)

theorem leaves (hP : P.Shape X) (h : Knows P j W W') (hj : j ∈ P.dealers) (o : Option G.H) (v : G.Seen) :
    P.leaves j o W v = P.leaves j o W' v := by
  funext x
  unfold Program.leaves
  cases hl : P.leafAt j x with
  | none => rfl
  | some l => simp only [Option.map_some, h.leafBit hP hj o v ((hP.dealers j hj).2.2.2.2.1 x l hl)]

theorem numN (h : Sees P j W W') (v : G.Seen) (t : G.Sums) : numN P W v j t = numN P W' v j t := by
  unfold Game.numN Program.leafBit
  simp only [h.nbitMask]

theorem numK (h : Sees P j W W') (v : G.Seen) (t : G.Sums) : numK P W v j t = numK P W' v j t := by
  unfold Game.numK Program.leafBit
  simp only [h.kbitMask]

theorem eps (hP : P.Shape X) (h : Knows P j W W') (hj : j ∈ P.dealers) (v : G.Seen) : eps P W v j = eps P W' v j := by
  funext t
  unfold Game.eps
  rw [numN h.toSees, numK h.toSees, sum_congr rfl fun l hl => by rw [h.num hP hj hl]]

theorem holds (hP : P.Shape X) (h : Knows P j W W') {n : G.Claim} {φ} (hn : P.claim n = some (j, φ)) (e : G.Replies) :
    P.Holds W.toHand e n ↔ P.Holds W'.toHand e n := by
  unfold Program.Holds
  refine forall_congr' fun j' => forall_congr' fun φ' => imp_congr_right fun hn' => ?_
  obtain ⟨rfl, rfl⟩ : j = j' ∧ φ = φ' := by simpa [hn] using hn'
  rw [h.form (hP.claims n j φ hn).2.1]

theorem row_claim (hP : P.Shape X) (h : Knows P j W W') (c : G.Rg) (o : Option G.H) (v : G.Seen) {n : G.Claim} {φ}
    (hn : P.claim n = some (j, φ)) : P.row c o W v (.claim n) = P.row c o W' v (.claim n) := by
  unfold Program.row
  simp only [hn]
  cases P.into (G.claimSort n) c with
  | none => rfl
  | some ι => exact h.formRow ι (hP.claims n j φ hn).2.1 _ _ _

theorem linkRow_layer (h : Sees P j W W') (o : Option G.H) (v : G.Seen) (i : Fin (parts G.deep)) :
    P.linkRow o W v (.layer j i) = P.linkRow o W' v (.layer j i) := by
  simp only [Program.linkRow, h.stage, h.partWire]

theorem linkRow_leaves (hP : P.Shape X) (h : Knows P j W W') (o : Option G.H) (v : G.Seen) :
    P.linkRow o W v (.leaves j) = P.linkRow o W' v (.leaves j) := by
  simp only [Program.linkRow, h.toSees.stage]
  split_ifs with hj
  · congr 1
    funext s
    congr 2
    funext x
    cases hl : P.leafAt j x with
    | none => rfl
    | some l => simp only [Option.map_some, h.leafBit hP hj o v ((hP.dealers j hj).2.2.2.2.1 x l hl)]
  · rfl

theorem row_layer (h : Sees P j W W') (c : G.Rg) (o : Option G.H) (v : G.Seen) (i : Fin (parts G.deep)) :
    P.row c o W v (.layer j i) = P.row c o W' v (.layer j i) := by
  cases c
  exacts [linkRow_layer h o v i, rfl, rfl]

theorem row_leaves (hP : P.Shape X) (h : Knows P j W W') (c : G.Rg) (o : Option G.H) (v : G.Seen) :
    P.row c o W v (.leaves j) = P.row c o W' v (.leaves j) := by
  cases c
  exacts [h.linkRow_leaves hP o v, rfl, rfl]

end Knows

theorem dealer_of_when {y : G.Spot} (hy : P.when y ≠ 0) (ho : P.owner y = some j) (hp : ∀ p, y ≠ .prog p) : j ∈ P.dealers := by
  cases y with
  | prog p => exact absurd rfl (hp p)
  | nbit l t i | note l t | kbit l t i =>
    obtain rfl : l = j := Option.some.inj ho
    by_contra hl
    exact hy (if_neg fun h => hl (Program.mem_dealing.1 h).1)
  | part l i =>
    obtain rfl : l = j := Option.some.inj ho
    by_contra hl
    exact hy (if_neg fun h => hl h.1)
  | coin b | level c i m | opened c s | bundle b => cases ho

namespace Sees

theorem total (hP : P.Shape X) (h : Sees P j W W') (hj : j ∈ P.dealers) (v : G.Seen) (t : G.Sums) :
    P.total j W v t = P.total j W' v t :=
  sum_congr rfl fun _ hl => congrArg _ (h.knows.num hP hj hl _)

theorem quotient (hP : P.Shape X) (h : Sees P j W W') (hj : j ∈ P.dealers) (v : G.Seen) (t : G.Sums) :
    P.quotient j W v t = P.quotient j W' v t := by
  unfold Program.quotient
  rw [h.total hP hj, h.nu]

theorem listed (hP : P.Shape X) (h : Sees P j W W') {y : G.Spot} (hy : P.when y ≠ 0) (ho : P.owner y = some j) (x : G.Priv)
    (v : G.Seen) (d : G.Replies) (z : ℕ → G.K.Λ) : P.listed W x v d z y = P.listed W' x v d z y := by
  cases y with
  | prog p =>
    unfold Program.owner at ho
    cases hp : P.role p with
    | input l a =>
      obtain rfl : l = j := by simpa [hp] using ho
      have hm := h.masked hp none
      simp only [Program.listed, hp]
      rw [hm, h.own]
    | note l a =>
      obtain rfl : l = j := by simpa [hp] using ho
      simp only [Program.listed, hp]
      rw [h.own]
    | _ => simp [hp] at ho
  | nbit l t i =>
    obtain rfl : l = j := Option.some.inj ho
    simp only [Program.listed, h.nu, h.nbitMask]
  | note l t =>
    obtain rfl : l = j := Option.some.inj ho
    simp only [Program.listed, h.nu, h.total hP (dealer_of_when hy ho nofun)]
  | kbit l t i =>
    obtain rfl : l = j := Option.some.inj ho
    simp only [Program.listed, h.kbitMask, h.quotient hP (dealer_of_when hy ho nofun)]
  | part l i =>
    obtain rfl : l = j := Option.some.inj ho
    simp only [Program.listed, h.partMask, h.knows.leaves hP (dealer_of_when hy ho nofun)]
  | coin b | level c i m | opened c s | bundle b => cases ho

end Sees

/-- On values, the sum of a dealer is the sum over the values of its numbers. -/
theorem total_values (hP : P.Shape X) (hv : P.Values W.toHand) (hj : j ∈ P.dealers) (v : G.Seen) (t : G.Sums) :
    P.total j W v t = ∑ l ∈ P.numbers j, P.hatted v j t l * P.num W.toHand (P.replies v) j l :=
  sum_congr rfl fun _ hl => congrArg _ (((Sees.refl P j W).knows_values hv).num hP hj hl _)

theorem leaves_inside (hP : P.Shape X) (hv : P.Values W.toHand) (hj : j ∈ P.dealers) (o : Option G.H) (v : G.Seen) :
    P.leaves j o (P.inside j W) v = P.leaves j o W v := ((Sees.refl P j W).knows_values hv).leaves hP hj o v

namespace Spread

theorem sees (h : Spread P W D S) (hj : j ∈ S) : Sees P j (D j) W := ⟨h.t j hj, h.vals j hj⟩

theorem knows (h : Spread P W D S) (hj : j ∈ S) : Knows P j (P.inside j (D j)) W := (h.sees hj).knows_values h.values

theorem refl (hv : P.Values W.toHand) (S : Set G.H) : Spread P W (fun _ => W) S :=
  ⟨hv, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => Points.Shares.const _ _ _ _ _⟩

theorem mono (h : Spread P W D S) (hS : S' ⊆ S) : Spread P W D S' :=
  ⟨h.values, fun j hj => h.t j (hS hj), fun j hj => h.vals j (hS hj), fun s c a ha => (h.car s c a ha).subset hS⟩

/-- Worlds that agree on what each holder reads. -/
theorem congr (h : Spread P W D S) (hs : ∀ j ∈ S, Sees P j (D' j) (D j))
    (hc : ∀ j ∈ S, ∀ s c, (P.reads s c).isSome → (D' j).car s c = (D j).car s c) : Spread P W D' S :=
  ⟨h.values, fun j hj => ((hs j hj).trans (h.sees hj)).t, fun j hj => ((hs j hj).trans (h.sees hj)).vals,
    fun s c a ha => (h.car s c a ha).congr (fun j hj => (hc j hj s c (by rw [ha]; rfl)).symm) rfl⟩

theorem congr_on (h : Spread P W D S) (hD : ∀ j ∈ S, D' j = D j) : Spread P W D' S :=
  h.congr (fun j hj => hD j hj ▸ Sees.refl P j _) fun j hj _ _ _ => by rw [hD j hj]

/-- Other lasting wires at the holders. -/
theorem las_left (h : Spread P W D S) (las : G.H → G.Lass) :
    Spread P W (fun j => ⟨{ (D j).toHand with las := las j }, (D j).side⟩) S := ⟨h.values, h.t, h.vals, h.car⟩

/-- Other lasting values. -/
theorem las_right (h : Spread P W D S) {las : G.Lass} (hl : ∀ s l, las s l ∈ (G.kind s).W) :
    Spread P ⟨{ W.toHand with las := las }, W.side⟩ D S := ⟨⟨h.values.1, hl⟩, h.t, h.vals, h.car⟩

/-- The worlds of the simulator with other lasting points. -/
theorem track {T : G.Track} {t : G.Table} {rid : G.Dg} {las : G.Lass} (h : Spread P W (T.world t rid las) S)
    (las' : G.H → G.Lass) : Spread P W (fun l => T.world t rid (las' l) l) S := h.las_left las'

end Spread

theorem wire_known (h : Spread P W D S) {j : G.H} (hj : j ∈ S) {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Placed False w)
    (hk : P.Known j w) (e : G.Replies) : P.wire w none (P.mine j (D j).toHand) e = P.wire w none W.toHand e :=
  (h.knows hj).wire hw hk none e

theorem own_eq (h : Spread P W D S) {j : G.H} (hj : j ∈ S) (x : G.Priv) : P.own j (D j).toHand x = P.own j W.toHand x :=
  (h.sees hj).own x

theorem listed_eq (hP : P.Shape X) (h : Spread P W D S) {j : G.H} (hj : j ∈ S) {y : G.Spot} (hy : P.when y ≠ 0)
    (ho : P.owner y = some j) (x : G.Priv) (v : G.Seen) (d : G.Replies) (z : ℕ → G.K.Λ) :
    P.listed (D j) x v d z y = P.listed W x v d z y := (h.sees hj).listed hP hy ho x v d z

theorem after_congr {K : Type} [CommRing K] {pos : ℕ → ℕ} {c₀ : K} {part part' : ℕ → K × K} {z z' : ℕ → K} :
    ∀ {i : ℕ}, (∀ k < i, part k = part' k) → (∀ k < i, z k = z' k) →
      Stage.afterAt pos c₀ part z i = Stage.afterAt pos c₀ part' z' i
  | 0, _, _ => rfl
  | i + 1, hp, hz => by
    simp only [Stage.afterAt]
    rw [after_congr (fun k hk => hp k (by omega)) fun k hk => hz k (by omega), hp i (by omega), hz i (by omega)]

/-- A part reads earlier coins only. -/
theorem listed_coins {j : G.H} {i : Fin (parts G.deep)} {z z' : ℕ → G.K.Λ} (h : ∀ k < i.val, z k = z' k) (x : G.Priv)
    (v : G.Seen) (d : G.Replies) : P.listed W x v d z (.part j i) = P.listed W x v d z' (.part j i) := by
  simp only [Program.listed]
  rw [after_congr (fun _ _ => rfl) h]

/-- Only parts read the coins of the tree. -/
theorem listed_no_coins {y : G.Spot} (hy : ∀ j i, y ≠ .part j i) (x : G.Priv) (v : G.Seen) (d : G.Replies) (z z' : ℕ → G.K.Λ) :
    P.listed W x v d z y = P.listed W x v d z' y := by
  cases y with
  | part j i => exact absurd rfl (hy j i)
  | _ => rfl

/-- Only notes of the program read padded terms. -/
theorem listed_no_terms {y : G.Spot} (hy : ∀ p j a, y = .prog p → P.role p ≠ .note j a) (x : G.Priv) (v : G.Seen)
    (d d' : G.Replies) (z : ℕ → G.K.Λ) : P.listed W x v d z y = P.listed W x v d' z y := by
  cases y with
  | prog p =>
    simp only [Program.listed]
    cases hp : P.role p with
    | note j a => exact absurd hp (hy p j a rfl)
    | _ => rfl
  | _ => rfl

/-- Places outside the program read no private value. -/
theorem listed_no_priv {y : G.Spot} (hy : ∀ p, y ≠ .prog p) (x x' : G.Priv) (v : G.Seen) (d d' : G.Replies) (z : ℕ → G.K.Λ) :
    P.listed W x v d z y = P.listed W x' v d' z y := by
  cases y with
  | prog p => exact absurd rfl (hy p)
  | _ => rfl

theorem listed_input {p : G.Place} {a} (hp : P.role p = .input j a) (x : G.H → G.Priv) (v : G.Seen) (d : G.Replies)
    (z : ℕ → G.K.Λ) : P.listed W (x j) v d z (.prog p) = P.truth W.toHand x (P.replies v) p := by
  simp only [Program.listed, Program.truth, hp]

theorem listed_note {p : G.Place} {a} (hp : P.role p = .note j a) (x : G.Priv) (v : G.Seen) (d : G.Replies) (z : ℕ → G.K.Λ) :
    P.listed W x v d z (.prog p) = a (P.own j W.toHand x) (P.pub (P.before (P.round p) (P.replies v))) d := by
  simp only [Program.listed, hp]

theorem term_truth {p : G.Place} (h : P.Checked p ∨ P.Loose p) (x : G.H → G.Priv) (v : G.Seen) :
    P.term none W v (.prog p) = P.truth W.toHand x (P.replies v) p := by
  rcases h with (⟨S, φ, hp⟩ | ⟨how, S, φ, hp⟩) | ⟨S, φ, w, hp⟩ <;>
    simp only [Program.term, Program.truth, hp, weights, Pi.one_apply, one_mul]

theorem term_summed {p : G.Place} (h : P.IsSum (.prog p)) (v : G.Seen) :
    P.term none W v (.prog p) = P.summed W.toHand (P.replies v) p := by
  obtain ⟨p', S, a, w, c, b, hp', hp⟩ := h
  cases hp'
  simp only [Program.term, Program.summed, hp, weights]

theorem actual_none {y : G.Spot} (ho : P.owner y = none) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z y = P.term none W v y := by simp only [actual, ho]

theorem actual_some {y : G.Spot} (ho : P.owner y = some j) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z y = P.listed W (x j) v 0 z y := by simp only [actual, ho]

theorem actual_prog {p : G.Place} (h : P.Matched p ∨ P.Formed p) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z (.prog p) = P.truth W.toHand x (P.replies v) p := by
  cases hp : P.role p with
  | input j a => rw [actual_some (j := j) (by simp only [Program.owner, hp]), listed_input hp]
  | kept S φ => rw [actual_none (by simp only [Program.owner, hp]), term_truth (.inl (.inl ⟨S, φ, hp⟩))]
  | opened S φ how => rw [actual_none (by simp only [Program.owner, hp]), term_truth (.inl (.inr ⟨how, S, φ, hp⟩))]
  | loose S φ w => rw [actual_none (by simp only [Program.owner, hp]), term_truth (.inr ⟨S, φ, w, hp⟩)]
  | _ => simp [Program.Matched, Program.Formed, hp] at h

end SeedEngine.Proof.Game
