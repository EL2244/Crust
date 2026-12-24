import Ml87.Nilas.Proof.UCells
import Ml87.Nilas.Proof.Steps.Quantum
import Ml87.ShortLived.Proof.ManyQuantum
import Ml87.Nilas.Statement.QuantumU
-- A copy of `Nilas.Proof.UQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B's layer as a layer of quantum programs

The layer answers a call of an oracle from the box: a point of `H` by one call, a point of a commitment by the written cell or by
two private calls (the digest, then the pad of the digest), and any other point by one private call. A message makes at most
`2 (cost + qI) + T` calls of `H` and private calls, and at most one message to the game of `ShortLived.Many`; the first step
makes `U` signers. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop Quantum ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Layers
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {α : Type}

/-! ## All calls -/
/-- The calls of `H` and the private calls. -/
abbrev allU : Many.Move (Pad P.b) (Mat × Pad P.b) ⊕ Local P I → Bool := Sum.elim Many.Move.isHash fun _ => true
/-- The calls of the code on the box that cost a call: the box's reads and the points. -/
def boxAll : BoxCall P U ⊕ Point I.PK P.b → Bool
  | .inl (.ask ..) => true | .inl (.look ..) => true | .inl _ => false | .inr _ => true
theorem calls_read (b : Box P U) (p : Label × Seed) :
    ((b.read p).via fun z => side P I (.inr z)).Calls (allU (P := P) (I := I)) 2 := by
  unfold ShortLived.Veiled.Late.read
  cases b.cells p with
  | none => exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  | some v => trivial
theorem calls_lateAll (J : Set (Handle P U)) (c : BoxCall P U) (b : Box P U) :
    ((ShortLived.Veiled.lateHost J c b).via fun z => side P I (.inr z)).Calls (allU (P := P) (I := I)) (2 * (boxAll (.inl c : BoxCall P U ⊕ Point I.PK P.b)).toNat) := by
  cases c with
  | ask x n =>
    show (((·, b) <$> b.read (x, n)).via fun z => side P I (.inr z)).Calls _ (2 * 1)
    rw [Hop.via_map]; exact (calls_read b _).map
  | look x n =>
    simp only [ShortLived.Veiled.lateHost, boxAll, Bool.toNat_true, mul_one]
    rw [Hop.via_map]; exact (calls_read b _).map
  | note x d => exact Prog.Calls.pure _ _
  | commit h x p f =>
    simp only [ShortLived.Veiled.lateHost]
    split
    · exact Prog.Calls.pure _ _
    · split
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  | «show» h =>
    simp only [ShortLived.Veiled.lateHost]
    split
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
theorem calls_boxedAll (J : Set (Handle P U)) {p : Boxed P I U α} {k : ℕ} (h : p.Calls (boxAll (P := P) (I := I) (U := U)) k)
    (b : Box P U) : (boxed P I U J p b).Calls (allU (P := P) (I := I)) (2 * k) := by
  unfold boxed
  refine Prog.Calls.serve (o := boxAll (P := P) (I := I) (U := U)) (o' := allU (P := P) (I := I)) (k := 2) (fun x b => ?_) h b
  rcases x with c | x
  · exact calls_lateAll J c b
  · cases x with
    | h y => exact (Prog.Calls.call (o := allU (P := P) (I := I)) (.inl (.hash y))).map.mono (by simp [boxAll, Many.Move.isHash])
    | _ => exact (Prog.Calls.call (o := allU (P := P) (I := I)) _).map.mono (by simp [boxAll])
theorem calls_routeOwnAll (x : Point I.PK P.b) : (routeOwn P I U x).Calls (boxAll (P := P) (I := I) (U := U)) 1 := by
  cases x <;> exact (Prog.Calls.call (o := boxAll (P := P) (I := I) (U := U)) _).mono (Bool.toNat_le _)
theorem calls_viaOwnAll {p : Code I.PK P.b α} {j : ℕ} (h : p.Calls (fun _ => true) j) :
    (p.via (routeOwn P I U)).Calls (boxAll (P := P) (I := I) (U := U)) j := by
  simpa using Prog.Calls.via (k := 1) (fun x => (calls_routeOwnAll x).mono (by simp)) h
theorem calls_boxCallAll (c : BoxCall P U) (h : boxAll (.inl c : BoxCall P U ⊕ Point I.PK P.b) = false) :
    (toBoxCall P I U c).Calls (boxAll (P := P) (I := I) (U := U)) 0 :=
  (Prog.Calls.call (o := boxAll (P := P) (I := I) (U := U)) _).mono (by simp [h])
theorem marks_all {IK : Type} {b : ℕ} : Marks (fun _ : Point IK b => true) 1 1 1 := by constructor <;> intros <;> exact le_rfl
variable {qI : ℕ} (hI : Bounded I qI)
include hI
/-- A move of the adversary makes at most `cost + qI` reads and points on the box. -/
theorem calls_boxHostAll {x : Move P I} (hx : ¬ x.isOracle) (s : Held P I) :
    (boxHost P I U x s).Calls (boxAll (P := P) (I := I) (U := U)) (cost P.T 1 1 1 + 1 * qI) := by
  have pl : ∀ s, (Steps.plain P I U x s).Calls (boxAll (P := P) (I := I) (U := U)) (cost P.T 1 1 1 + 1 * qI) :=
    fun s => calls_viaOwnAll (calls_step marks_all hI hx s)
  have cm : ∀ ℓ j x p f, (commitAt P I U ℓ j x p f).Calls (boxAll (P := P) (I := I) (U := U)) 0 := fun ℓ j x p f => by
    unfold commitAt; split
    · exact calls_boxCallAll _ rfl
    · exact Prog.Calls.pure _ _
  have sh : ∀ ℓ j, (showAt P I U ℓ j).Calls (boxAll (P := P) (I := I) (U := U)) 0 := fun ℓ j => by
    unfold showAt; split
    · exact calls_boxCallAll _ rfl
    · exact Prog.Calls.pure _ _
  have nt : ∀ label S ds, (notes P I U label S ds).Calls (boxAll (P := P) (I := I) (U := U)) 0 := fun label S ds =>
    (calls_forM (k := 0) _ (fun _ => calls_boxCallAll _ rfl) _).mono (by simp)
  have ss : ∀ ℓ r s, (showShareBox P I U ℓ r s).Calls (boxAll (P := P) (I := I) (U := U)) 0 := fun ℓ r s =>
    Prog.Calls.bind (b := 0) (sh ..) fun _ => Prog.Calls.pure _ _
  have sn : ∀ ℓ r j e s, (showNonceBox P I U ℓ r j e s).Calls (boxAll (P := P) (I := I) (U := U)) 0 := fun ℓ r j e s =>
    Prog.Calls.bind (b := 0) (sh ..) fun _ => Prog.Calls.pure _ _
  have c1 : (1 : ℕ) ≤ cost P.T 1 1 1 + 1 * qI := by unfold cost; omega
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := 1) (b := 0) (calls_routeOwnAll _)
          (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (cm ..) (fun v => ?_) le_rfl) (by omega)
        split <;> exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · exact Prog.Calls.pure _ _
      · refine Prog.Calls.bind_le (calls_viaOwnAll (calls_open marks_all ..)) (fun y => ?_) (b := 0) (by unfold cost; omega)
        split
        · exact Prog.Calls.bind_le (nt ..) (fun _ => (ss ..).map) (by simp)
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | commit ℓ =>
    simp only [boxHost]
    split
    · split_ifs
      · exact Prog.Calls.pure _ _
      · split
        · refine Prog.Calls.bind_le (a := 0) (b := 0) (cm ..) (fun v => ?_) (Nat.zero_le _)
          split <;> exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · split <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · exact Prog.Calls.pure _ _
      · refine Prog.Calls.bind_le (calls_viaOwnAll (calls_reveal marks_all ..)) (fun y => ?_) (b := 0) (by unfold cost; omega)
        split
        · exact Prog.Calls.bind_le (nt ..) (fun _ => (sn ..).map) (by simp)
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | corrupt p =>
    simp only [boxHost]
    refine Prog.Calls.bind_le (a := 0) (calls_foldl_box _ (fun s ℓ => ?_) _ _) (fun _ => pl _) (by simp)
    unfold showRunBox
    split
    · exact Prog.Calls.pure _ _
    · split
      · exact (ss ..).map
      · refine calls_foldl_box _ (fun s j => ?_) _ _
        split
        · split
          · split_ifs
            · exact Prog.Calls.pure _ _
            · exact (sn ..).map
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
  | finish => exact pl s
  | answer => exact pl s
  | other => exact pl s
omit hI

/-! ## The steps of the layer -/
theorem calls_padOfAll (b : Box P U) (x : Label) (d : Dig) : (padOf P I b x d).Calls (allU (P := P) (I := I)) 1 := by
  unfold padOf; split
  · exact Prog.Calls.pure _ _
  · exact (Prog.Calls.call (o := allU (P := P) (I := I)) _).mono (by simp)
theorem calls_othersShareAll (b : Box P U) (h S) (ds : List Dig) (g place) :
    (othersShare P I b h S ds g place).Calls (allU (P := P) (I := I)) ds.length := by
  unfold othersShare
  refine Prog.Calls.bind_le (b := 0) (calls_mapM (c := 1) fun x _ => ?_) (fun _ => Prog.Calls.pure _ _) ?_
  · exact Prog.Calls.ite (Prog.Calls.pure _ _) (calls_padOfAll ..).map
  · simp [List.length_zipIdx, List.length_zip]
theorem calls_othersNonceAll (b : Box P U) (h S) (ds : List Dig) (g place) :
    (othersNonce P I b h S ds g place).Calls (allU (P := P) (I := I)) ds.length := by
  unfold othersNonce
  refine Prog.Calls.bind_le (b := 0) (calls_mapM (c := 1) fun x _ => ?_) (fun _ => Prog.Calls.pure _ _) ?_
  · exact Prog.Calls.ite (Prog.Calls.pure _ _) (calls_padOfAll ..).map
  · simp [List.length_zipIdx, List.length_zip]
theorem calls_manyAll {y : Many.Move (Pad P.b) (Mat × Pad P.b)} (h : y.isHash = false) :
    (many P I y).Calls (allU (P := P) (I := I)) 0 :=
  (Prog.Calls.call (o := allU (P := P) (I := I)) (.inl y)).mono (by simp [h])
theorem calls_notesAll (b : Box P U) (label S ds) :
    (boxed P I U ∅ (notes P I U label S ds) b).Calls (allU (P := P) (I := I)) 0 := by
  have h : (notes P I U label S ds).Calls (boxAll (P := P) (I := I) (U := U)) 0 := by
    unfold notes
    exact (calls_forM (k := 0) _ (fun _ => calls_boxCallAll _ rfl) _).mono (by simp)
  simpa using calls_boxedAll ∅ h b
/-- The most calls of `H` and private calls that a message to the layer makes. -/
def hostAll (T qI : ℕ) : ℕ := 2 * (cost T 1 1 1 + 1 * qI) + T
include hI
theorem calls_plainAll (J : Set (Handle P U)) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I U) :
    (Nilas.U.plain P I J x d).Calls (allU (P := P) (I := I)) (2 * (cost P.T 1 1 1 + 1 * qI)) :=
  (calls_boxedAll J (calls_boxHostAll hI hx d.s) d.b).map
omit hI in
theorem calls_openTargetAll (ℓ S ds salt sum terms r) (d : Desk P I U) :
    (openTarget P I ℓ S ds salt sum terms r d).Calls (allU (P := P) (I := I)) (2 * (cost P.T 1 1 1 + 1 * qI) + P.T) := by
  unfold openTarget
  refine calls_bind_leaves ((calls_boxedAll ∅ (calls_viaOwnAll (calls_open marks_all ..)) _).mono (b := 2 * (cost P.T 1 1 1 + 1 * qI)) (by omega))
    (leaves_out (Nilas.Plan.leaves_via (Nilas.Plan.ok_open ..) _) _ _) fun y hy => ?_
  split
  · next z o e1 e2 =>
    have l := hy z e1
    refine Prog.Calls.bind_le (a := 0) (b := P.T) (calls_notesAll ..).map (fun b => ?_) (by simp)
    refine Prog.Calls.bind_le (calls_othersShareAll ..) (fun _ => ?_) (b := 0) (by rw [l]; omega)
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_manyAll (by rfl)) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
    unfold showAs
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
omit hI in
theorem calls_revealTargetAll (ℓ n salt ds sum ctx M r) (d : Desk P I U) :
    (revealTarget P I ℓ n salt ds sum ctx M r d).Calls (allU (P := P) (I := I)) (2 * (cost P.T 1 1 1 + 1 * qI) + P.T) := by
  unfold revealTarget
  refine calls_bind_leaves ((calls_boxedAll ∅ (calls_viaOwnAll (calls_reveal marks_all ..)) _).mono (b := 2 * (cost P.T 1 1 1 + 1 * qI)) (by omega))
    (leaves_out (Nilas.Plan.leaves_via (Nilas.Plan.ok_reveal ..) _) _ _) fun y hy => ?_
  split
  · next z o w op cm β e1 e2 e3 =>
    have l := hy z e1
    refine Prog.Calls.bind_le (a := 0) (b := P.T) (calls_notesAll ..).map (fun b => ?_) (by simp)
    refine Prog.Calls.bind_le (calls_othersNonceAll ..) (fun _ => ?_) (b := 0) (by rw [l]; omega)
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_manyAll (by rfl)) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
    unfold showAs
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
/-- A message to the layer makes at most `hostAll` calls of `H` and private calls. -/
theorem calls_hostAll (J : Set (Handle P U)) (pick start : ℕ) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I U) :
    (host P I J pick start x d).Calls (allU (P := P) (I := I)) (hostAll P.T qI) := by
  have pl := fun J d => (calls_plainAll (U := U) hI J hx d).mono (b := hostAll P.T qI) (by unfold hostAll; omega)
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i => exact (pl _ d).map
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs
      · exact calls_openTargetAll ..
      · exact pl _ d
    · exact pl _ d
  | commit ℓ => exact pl _ d
  | finish ℓ ops => exact (pl _ d).map
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · refine Prog.Calls.map ?_
      split_ifs
      · exact calls_revealTargetAll ..
      · exact pl _ d
    · exact pl _ d
  | answer ℓ n ops =>
    simp only [host]
    refine Prog.Calls.bind_le (pl _ d) (fun y => ?_) (b := 0) (by omega)
    split_ifs
    · exact Prog.Calls.bind_le (a := 0) (b := 0) (calls_manyAll (y := .signer ℓ (.answer (d.slots ℓ n))) rfl)
        (fun _ => Prog.Calls.pure _ _) le_rfl
    · exact Prog.Calls.pure _ _
  | corrupt p => exact (pl _ d).map
  | other p ctx M => exact pl _ d
omit hI

/-! ## Messages to the game of many signers -/
/-- The messages to `ShortLived.Many` other than calls of `H`. -/
abbrev msgU : Many.Move (Pad P.b) (Mat × Pad P.b) ⊕ Local P I → Bool := onBelow (fun y => !Many.Move.isHash y)
theorem calls_boxedMsg (J : Set (Handle P U)) (p : Boxed P I U α) (b : Box P U) :
    (boxed P I U J p b).Calls (msgU (P := P) (I := I)) 0 := by
  unfold boxed
  refine (Prog.Calls.serve (o := fun _ => false) (o' := msgU (P := P) (I := I)) (k := 0) (fun x b => ?_)
    (calls_none (o := fun _ => false) (fun _ => rfl) p) b).mono (by simp)
  rcases x with c | x
  · have := Prog.Calls.via (o' := msgU (P := P) (I := I)) (k := 0) (g := fun z => side P I (.inr z))
      (fun z => (Prog.Calls.call (o := msgU (P := P) (I := I)) (.inr (.inr z))).mono (by simp))
      (calls_none (o := fun _ => false) (fun _ => rfl) (ShortLived.Veiled.lateHost J c b))
    rw [zero_mul] at this
    exact this.mono (Nat.zero_le _)
  · refine Prog.Calls.map ?_
    cases x with
    | h y => exact (Prog.Calls.call (o := msgU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [Many.Move.isHash])
    | _ => exact (Prog.Calls.call (o := msgU (P := P) (I := I)) _).mono (by simp)
theorem calls_hostMsg (J : Set (Handle P U)) (pick start : ℕ) (x : Move P I) (d : Desk P I U) :
    (host P I J pick start x d).Calls (msgU (P := P) (I := I)) 1 := by
  have pl : ∀ (J : Set (Handle P U)) (x : Move P I) (d : Desk P I U), (Nilas.U.plain P I J x d).Calls (msgU (P := P) (I := I)) 1 :=
    fun J x d => (calls_boxedMsg J _ _).map.mono (Nat.zero_le _)
  have one : ∀ y, (many P I y).Calls (msgU (P := P) (I := I)) 1 := fun y => (Prog.Calls.call _).mono (Bool.toNat_le _)
  cases x with
  | point x => exact ((calls_boxedMsg ∅ _ _).map).mono (Nat.zero_le _)
  | offer p L i => exact (pl ..).map
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs
      · unfold openTarget
        refine Prog.Calls.bind_le (a := 0) (b := 1) (calls_boxedMsg ..) (fun y => ?_) (by simp)
        split
        · refine Prog.Calls.bind_le (a := 0) (b := 1) (calls_boxedMsg ..).map (fun b => ?_) (by simp)
          refine Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun _ => ?_) (by simp)
          · unfold othersShare
            refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
            refine (calls_mapM (c := 0) fun x _ => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.map ?_)).mono (by simp)
            unfold padOf; split
            · exact Prog.Calls.pure _ _
            · exact (Prog.Calls.call (o := msgU (P := P) (I := I)) _).mono (by simp)
          · refine Prog.Calls.bind_le (a := 1) (b := 0) (one _) (fun _ => ?_) le_rfl
            refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
            unfold showAs
            exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact pl ..
    · exact pl ..
  | commit ℓ => exact pl ..
  | finish ℓ ops => exact (pl ..).map
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · refine Prog.Calls.map ?_
      split_ifs
      · unfold revealTarget
        refine Prog.Calls.bind_le (a := 0) (b := 1) (calls_boxedMsg ..) (fun y => ?_) (by simp)
        split
        · refine Prog.Calls.bind_le (a := 0) (b := 1) (calls_boxedMsg ..).map (fun b => ?_) (by simp)
          refine Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun _ => ?_) (by simp)
          · unfold othersNonce
            refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
            refine (calls_mapM (c := 0) fun x _ => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.map ?_)).mono (by simp)
            unfold padOf; split
            · exact Prog.Calls.pure _ _
            · exact (Prog.Calls.call (o := msgU (P := P) (I := I)) _).mono (by simp)
          · refine Prog.Calls.bind_le (a := 1) (b := 0) (one _) (fun _ => ?_) le_rfl
            refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
            unfold showAs
            exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact pl ..
    · exact pl ..
  | answer ℓ n ops =>
    simp only [host]
    refine Prog.Calls.bind_le (a := 0) (b := 1) ((calls_boxedMsg ..).map) (fun y => ?_) (by simp)
    split_ifs
    · exact Prog.Calls.bind_le (a := 1) (b := 0) (one _) (fun _ => Prog.Calls.pure _ _) le_rfl
    · exact Prog.Calls.pure _ _
  | corrupt p => exact (pl ..).map
  | other p ctx M => exact pl ..

/-! ## The layer with the output cut -/
variable (I) in
/-- The output with its list of signatures cut to the first `w`. -/
def cutO (w : ℕ) (o : Output I) : Output I := { o with sigs := o.sigs.take w }
variable (I) in
/-- The layer of `toCoreU` on the cut adversary, with the cut made in its last step. -/
def layerC (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start w : ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
      (Many.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (Prop × ℕ × Bytes × List Sig) :=
  ⟨Desk P I U, Local P I, Local.Ans P I, Local.law P I, first P I U n grp, host P I J pick start, fun o d => last P I n (cutO I w o) d⟩
variable (I) in
def layerCOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start w : ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
      (Many.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (ℕ × Bytes × List Sig) :=
  ⟨Desk P I U, Local P I, Local.Ans P I, Local.law P I, first P I U n grp, host P I J pick start,
    fun o d => (·.2) <$> last P I n (cutO I w o) d⟩
theorem serve_cutO {σ γ : Type} {Q' : Type} {R' : Q' → Type} (w : ℕ) (h : (x : Move P I) → σ → Prog Q' R' (x.Reply × σ))
    (𝒜 : Adversary P I) (i s) (f : Output I × σ → Prog Q' R' γ) :
    (cut w 𝒜 i).serve h s >>= f = (𝒜 i).serve h s >>= fun r => f (cutO I w r.1, r.2) :=
  (congrArg (Prog.bind · f) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
theorem layerC_run (n : ℕ) (grp : Option (ℕ × ℕ)) (u w : ℕ) (𝒜 : Adversary P I) :
    (layerC I (U := U) n ∅ grp u u w).run 𝒜 = toCoreU P I U n grp u (cut w 𝒜) := by
  funext a
  show aside (Local.law P I) (first P I U n grp a >>= fun y => (𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      last P I n (cutO I w r.1) r.2) =
    aside (Local.law P I) (first P I U n grp a >>= fun y => (cut w 𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      last P I n r.1 r.2)
  congr 1
  exact congrArg (Prog.bind _) (funext fun y => (serve_cutO w (host P I ∅ u u) 𝒜 y.1 y.2 (fun r => last P I n r.1 r.2)).symm)
theorem layerCOut_run (n : ℕ) (grp : Option (ℕ × ℕ)) (u w : ℕ) (𝒜 : Adversary P I) :
    (layerCOut I (U := U) n ∅ grp u u w).run 𝒜 = (toCoreU P I U n grp u (cut w 𝒜)).out := by
  funext a
  show aside (Local.law P I) (first P I U n grp a >>= fun y => (𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      (·.2) <$> last P I n (cutO I w r.1) r.2) =
    (·.2) <$> aside (Local.law P I) (first P I U n grp a >>= fun y => (cut w 𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      last P I n r.1 r.2)
  rw [map_eq_bind_pure_comp, show (pure ∘ fun x : Prop × ℕ × Bytes × List Sig => x.2) = fun x => pure x.2 from rfl,
    Quantum.Lifting.aside_map]
  simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc]
  congr 1
  exact congrArg (Prog.bind _) (funext fun y => (serve_cutO w (host P I ∅ u u) 𝒜 y.1 y.2 (fun r => last P I n r.1 r.2 >>= fun a => pure a.2)).symm)

/-! ## The shape of the layer -/
include hI in
theorem calls_firstAll (n : ℕ) (grp : Option (ℕ × ℕ)) (a : Rho × Mat) :
    (first P I U n grp a).Calls (allU (P := P) (I := I)) (n * qI) := by
  unfold first
  refine Prog.Calls.bind_le (a := 0) (b := n * qI) ((Prog.Calls.each (a := 0) fun _ => calls_manyAll (y := .new) rfl).mono (by simp))
    (fun _ => ?_) (by simp)
  refine Prog.Calls.bind_le (b := 0) (Prog.Calls.each (a := qI) fun _ => ?_) (fun _ => Prog.Calls.pure _ _) le_rfl
  simpa using Prog.Calls.via (k := 1) (g := fun y => many P I (.hash y))
    (fun y => (Prog.Calls.call (o := allU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [Many.Move.isHash])) hI.1
theorem calls_firstMsg (n : ℕ) (grp : Option (ℕ × ℕ)) (a : Rho × Mat) :
    (first P I U n grp a).Calls (msgU (P := P) (I := I)) U := by
  unfold first
  refine Prog.Calls.bind_le (a := U) (b := 0) ((Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call _).mono (Bool.toNat_le _)).mono (by simp))
    (fun _ => ?_) (by simp)
  refine Prog.Calls.bind_le (b := 0) (Prog.Calls.each (a := 0) fun _ => ?_) (fun _ => Prog.Calls.pure _ _) (by simp)
  have := Prog.Calls.via (o' := msgU (P := P) (I := I)) (k := 0) (g := fun y => many P I (.hash y))
    (fun y => (Prog.Calls.call (o := msgU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [Many.Move.isHash]))
    (calls_none (o := fun _ => false) (fun _ => rfl) I.keygen)
  simpa using this
theorem calls_lastAll (n w : ℕ) (o : Output I) (d : Desk P I U) :
    (last P I n (cutO I w o) d).Calls (allU (P := P) (I := I)) (7 * w + 3) := by
  unfold last
  refine Prog.Calls.bind_le (a := 1) (b := 7 * w + 2) ((Prog.Calls.call (o := allU (P := P) (I := I)) _).mono (by simp))
    (fun _ => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
  refine (Prog.Calls.via (o := fun _ => true) (k := 1) (m := 7 * (shown (cutO I w o) d.grp).length + 2)
    (fun y => (Prog.Calls.call (o := allU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [Many.Move.isHash])) ?_).mono
    (by have := (length_shown (cutO I w o) d.grp).trans (List.length_take_le w o.sigs); omega)
  exact ShortLived.Layers.calls_wins (S := signer P) (fun _ => none) ..
theorem calls_lastMsg (n : ℕ) (o : Output I) (d : Desk P I U) : (last P I n o d).Calls (msgU (P := P) (I := I)) 0 := by
  unfold last
  refine Prog.Calls.bind_le (a := 0) (b := 0) ((Prog.Calls.call (o := msgU (P := P) (I := I)) _).mono (by simp))
    (fun _ => ?_) le_rfl
  refine Prog.Calls.bind_le (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
  refine (Prog.Calls.via (o' := msgU (P := P) (I := I)) (k := 0) (g := fun y => many P I (.hash y))
    (fun y => (Prog.Calls.call (o := msgU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [Many.Move.isHash]))
    (calls_none (o := fun _ => false) (fun _ => rfl) _)).mono (by simp)
/-- The cells of the box. -/
abbrev CellsU (P : Params) := (p : Label × Seed) → Option (Dig × p.1.Pd P.b)
/-- The answer to a call of an oracle, from the cells. -/
def fromCells (t : CellsU P) : (x : Point I.PK P.b) → Low P I x.Ans
  | .h y => many P I (.hash y)
  | .list L => side P I (.inl (.list L))
  | .share h i op => (t (.share h i, op)).elim
      (do let dg ← side P I (.inr (.inl (.share h i, op))); let pd ← side P I (.inr (.inr (.share h i, dg))); pure (dg, pd)) pure
  | .key h S ds salt terms => side P I (.inl (.key h S ds salt terms))
  | .turn kid => side P I (.inl (.turn kid))
  | .nonce kid i op => (t (.nonce kid i, op)).elim
      (do let dg ← side P I (.inr (.inl (.nonce kid i, op))); let pd ← side P I (.inr (.inr (.nonce kid i, dg))); pure (dg, pd)) pure
  | .spin kid mu salt ds => side P I (.inl (.spin kid mu salt ds))
theorem host_cells (J : Set (Handle P U)) (pick start : ℕ) (x : Point I.PK P.b) (d : Desk P I U) :
    host P I J pick start (.point x) d = (·, d) <$> fromCells d.b.cells x := by
  cases x with
  | share h i op =>
    simp only [host, boxed, route, toBoxCall, fromCells, Common.serve_call, ShortLived.Veiled.lateHost, ShortLived.Veiled.Late.read]
    cases d.b.cells (.share h i, op) <;> rfl
  | nonce kid i op =>
    simp only [host, boxed, route, toBoxCall, fromCells, Common.serve_call, ShortLived.Veiled.lateHost, ShortLived.Veiled.Late.read]
    cases d.b.cells (.nonce kid i, op) <;> rfl
  | _ => rfl
theorem weigh_fromCells (t : CellsU P) (x : Point I.PK P.b) (k : ℕ) :
    Weigh Many.Move.isHash k (fromCells t x) (max k 2) := by
  cases x with
  | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
  | share h i op =>
    simp only [fromCells]
    cases t (.share h i, op)
    · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    · trivial
  | nonce kid i op =>
    simp only [fromCells]
    cases t (.nonce kid i, op)
    · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    · trivial
  | _ => exact ⟨by omega, fun _ => trivial⟩
/-- The code of a pad is that of the commitment's whole value. -/
def sideU {G : Type} (code : (β : Type) → β → G) : (z : Local P I) → Local.Ans P I z → G
  | .inr (.inr (.share .., d)) => fun pad => code (Dig × Vec 8 Fq) (d, pad)
  | .inr (.inr (.nonce .., d)) => fun pad => code (Dig × Pad P.b) (d, pad)
  | z => code (Local.Ans P I z)
theorem coded_cells : Coded Move.isOracle Many.Move.isHash
    (fun t : CellsU P => onPoint (P := P) (I := I) (fromCells t)) 2 := fun G _ code => by
  refine ⟨sideU code, fun u z v => ?_, fun t x hx => ?_⟩
  · rcases z with x | ⟨c | ⟨⟨h, i⟩ | ⟨h, i⟩, d⟩⟩
    · exact v
    · exact v
    · exact fun _ _ e => (Prod.mk.inj (u (.point (.share h i 0)) rfl e)).2
    · exact fun _ _ e => (Prod.mk.inj (u (.point (.nonce h i 0)) rfl e)).2
  · cases x with
    | point x =>
      cases x with
      | h y => exact .inl ⟨.hash y, id, rfl, rfl, fun _ => rfl⟩
      | share h i op =>
        refine .inr ?_
        simp only [onPoint, fromCells]
        cases t (.share h i, op)
        · exact ends_two (R := Two Many.Move.Reply (Local.Ans P I)) (o := onSide fun _ => true)
            (x := Sum.inr (.inr (.inl (.share h i, op)))) rfl (y := fun d => Sum.inr (.inr (.inr (.share h i, d)))) fun _ => rfl
        · trivial
      | nonce h i op =>
        refine .inr ?_
        simp only [onPoint, fromCells]
        cases t (.nonce h i, op)
        · exact ends_two (R := Two Many.Move.Reply (Local.Ans P I)) (o := onSide fun _ => true)
            (x := Sum.inr (.inr (.inl (.nonce h i, op)))) rfl (y := fun d => Sum.inr (.inr (.inr (.nonce h i, d)))) fun _ => rfl
        · trivial
      | _ => exact .inr (ends_one rfl _)
    | _ => cases hx
theorem hash_reply (y : Many.Move (Pad P.b) (Mat × Pad P.b)) (hy : y.isHash) :
    ∃ x : Move P I, x.isOracle ∧ x.Reply = y.Reply := by
  rcases y with y | _ | ⟨j, m⟩
  · exact ⟨.point (.h y), rfl, rfl⟩
  · cases hy
  · cases m with
    | hash y => exact ⟨.point (.h y), rfl, rfl⟩
    | _ => cases hy
theorem readsC (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start w : ℕ) :
    (layerC I (U := U) n J grp pick start w).Reads Move.isOracle Many.Move.isHash (·.b.cells)
      (fun t => onPoint (fromCells t)) (fun k => max k 2) where
  host s x hx := by
    cases x with
    | point x => exact host_cells J pick start x s
    | _ => cases hx
  weigh t x k hx := by
    cases x with
    | point x => exact weigh_fromCells t x k
    | _ => cases hx
theorem readsCOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start w : ℕ) :
    (layerCOut I (U := U) n J grp pick start w).Reads Move.isOracle Many.Move.isHash (·.b.cells)
      (fun t => onPoint (fromCells t)) (fun k => max k 2) :=
  ⟨(readsC n J grp pick start w).host, (readsC n J grp pick start w).weigh⟩
/-- The most calls of `H` and private calls in one step of the layer. -/
def stepAll (T n w qI : ℕ) : ℕ := n * qI + hostAll T qI + (7 * w + 3)
include hI in
theorem aboveC (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (u w : ℕ) :
    ShapedAbove (layerC I (U := U) n J grp u u w) Move.isOracle Many.Move.isHash (·.b.cells)
      (fun t => {x | t x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ)) (fun k => max k 2) (stepAll P.T n w qI) (U + 1) 2 True :=
  ⟨_, Tidy u u, readsC n J grp u u w,
    ⟨fun a => spends_of (P := fun y : _ × Desk P I U => Tidy u u y.2)
        ((calls_firstAll hI n grp a).mono (by unfold stepAll; omega)).law (tidy_first u n grp a),
      fun x s hx t => spends_of (P := fun y : _ × Desk P I U => Tidy u u y.2)
        ((calls_hostAll hI J u u hx s).mono (by unfold stepAll; omega)).law (tidy_host J x t),
      fun o s _ => ((calls_lastAll n w o s).mono (by unfold stepAll; omega)).law⟩,
    ⟨fun a => spends_of (P := fun y : _ × Desk P I U => Tidy u u y.2) ((calls_firstMsg n grp a).mono (by omega)).law
        (tidy_first u n grp a),
      fun x s _ t => spends_of (P := fun y : _ × Desk P I U => Tidy u u y.2) ((calls_hostMsg J u u x s).mono (by omega)).law
        (tidy_host J x t),
      fun o s _ => ((calls_lastMsg n _ s).mono (Nat.zero_le _)).law⟩,
    fun _ t => t.box.le, fun _ => ⟨coded_cells, hash_reply⟩⟩
include hI in
theorem aboveCOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (u w : ℕ) :
    ShapedAbove (layerCOut I (U := U) n J grp u u w) Move.isOracle Many.Move.isHash (·.b.cells)
      (fun t => {x | t x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ)) (fun k => max k 2) (stepAll P.T n w qI) (U + 1) 2 True :=
  let ⟨ans, Inv, r, s, m, f, c⟩ := aboveC hI n J grp u w
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨s.first, s.host, fun o d t => Law.calls_map.2 (s.last o d t)⟩,
    ⟨m.first, m.host, fun o d t => Law.calls_map.2 (m.last o d t)⟩, f, c⟩

/-! ## The two lattice solvers -/
theorem uniform_own : Uniform (V := Two (Local.Ans P I) Nothing) (laws (Local.law P I) fun e : Empty => e.elim) (kinds P) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rcases z with z | z
    · rcases z with x | c
      · exact uniform_point x
      · rcases c with c | c
        · exact ⟨_, inferInstance, rfl⟩
        · exact ⟨_, inferInstance, rfl⟩
    · exact z.elim
  · rcases z with z | z
    · rcases z with x | c
      · exact kinds_point x
      · rcases c with c | ⟨x, d⟩
        · simp [kinds]
        · cases x <;> simp [kinds]
    · exact z.elim
theorem route_box (t : CellsU P) (tab : Bytes → Option Out) (x : Point I.PK P.b) :
    (fromCells t x).via (readsBoth (Q' := Many.Move (Pad P.b) (Mat × Pad P.b)) (Z₀ := Local P I) (V₀ := Local.Ans P I)
      (Many.Layers.reading (signer P)) tab) = fromBox P I (t, tab) x := by
  cases x with
  | h y =>
    simp only [fromCells, many, fromBox]
    rw [Common.via_call]
    simp only [readsBoth, Many.Layers.reading, look]
    cases tab y <;> rfl
  | share h i op =>
    simp only [fromCells, fromBox]
    cases t (.share h i, op) <;> rfl
  | nonce kid i op =>
    simp only [fromCells, fromBox]
    cases t (.nonce kid i, op) <;> rfl
  | _ => rfl
include hI in
theorem solves_keyT (W : Widths) (σ0 : ℝ × ℝ) (n w u : ℕ) :
    Nilas.Solves P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toKeyT W σ0 U u (toCoreU P I U n none u (cut w 𝒜)) i.1 i.2)
      (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3 := by
  have s0 := Many.Layers.shaped (signer P) U Prod.fst (Many.Layers.keyMake W σ0 u)
    (fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (c := id) (fun _ => le_rfl)
    (n := P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_keyMake W σ0 u i)
    (fun i k => (Many.Layers.calls_keyMake W σ0 u i k).mono (by simp; omega)) (fun _ _ _ => Prog.Calls.pure _ _)
  have s := (Shaped.comp one_le_two (aboveC hI n ∅ none u w) s0).mono
    (w' := perMoveU P n U w qI) (fits' := SmallU P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerC I (U := U) n ∅ none u u w) _ _ _ _ _
    (readsC n ∅ none u u w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer P) U Prod.fst (Many.Layers.keyMake W σ0 u)
      fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (fun _ => true) (·.2.table)
    (Many.Layers.reading (signer P)) id (Many.Layers.reads (signer P) U Prod.fst _ _ (fun _ => le_rfl))
  refine pinned _ _ (fun x t => ?_) (s.reduction (fun 𝒜 => ?_) rfl uniform_own small_moves (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩)))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerC_run]
    exact Many.Layers.toKeyT_eq W σ0 u _
include hI in
theorem solves_sis (W : Widths) (n w : ℕ) (g : ℕ × ℕ) :
    Nilas.Solves P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toSisMany W U (Many.cut w (toCoreU P I U n (some g) 0 (cut w 𝒜)).out) i.1 i.2)
      (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3 := by
  have s0 := Many.Layers.shaped (signer P) U Prod.fst (Many.Layers.sisMake W) (Many.Layers.sisFin w) (c := id) (fun _ => le_rfl)
    (n := P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_sisMake W i)
    (fun i k => (Many.Layers.calls_sisMake W i k).mono (by simp; omega))
    (fun i out d => (Many.Layers.calls_sisFin w i out d).mono (by omega))
  have s := (Shaped.comp one_le_two (aboveCOut hI n ∅ (some g) 0 w) s0).mono
    (w' := perMoveU P n U w qI) (fits' := SmallU P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerCOut I (U := U) n ∅ (some g) 0 0 w) _ _ _ _ _
    (readsCOut n ∅ (some g) 0 0 w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer P) U Prod.fst (Many.Layers.sisMake W)
      (Many.Layers.sisFin w)) (fun _ => true) (·.2.table) (Many.Layers.reading (signer P)) id
    (Many.Layers.reads (signer P) U Prod.fst _ _ (fun _ => le_rfl))
  refine pinned _ _ (fun x t => ?_) (s.reduction (fun 𝒜 => ?_) rfl uniform_own small_moves (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩)))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerCOut_run]
    exact Many.Layers.toSisMany_eq w W _
theorem solvers : Solvers := fun _ _ _ W σ0 n _ w _ hI =>
  ⟨fun 𝒜 h => ⟨cut_same 𝒜 h, fun g => Many.Layers.cut_eq w _ fun a =>
      ShortLived.Layers.leaves_fmap (leaves_toCoreU n (some g) 0 h a)⟩,
    fun u => solves_keyT hI W σ0 n w u, fun g => solves_sis hI W n w g⟩
theorem boundQuantum_of (h : BoundRules) : BoundQuantum :=
  fun P I _ W σ0 eS μ n R qS U w qI q d k 𝒜 fit split hI moves ranked caps =>
    h P I W σ0 eS μ n R qS U w qI 𝒜.shadow _ fit split hI moves ranked ((Common.Hop.rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
end Nilas.U
