import Ml87.Nilas.Proof.UPlan
import Ml87.Nilas.Proof.Steps.BoxCounts
import Ml87.Nilas.Proof.Steps.Core
import Ml87.ShortLived.Proof.QuantumLayer
import Ml87.Quantum.Lift.Proof.Ladder
-- A copy of `Nilas.Proof.UCounts` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The calls of Theorem B's layer, and the rules on oracles through it

A call of an oracle is answered from the box, by at most two private calls, or by one call of `H`. A message makes at most
`2 + qI` calls of `H`: the game's own step, played on the box, which calls `H` only through the points of `H`; a target adds
messages to the game of `ShortLived.Many` and private calls alone. The first step makes the signers and the identity keys,
and the last step checks at most `w` signatures. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {α β : Type}

/-! ## Marks -/
/-- The calls of `H` among the layer's. -/
abbrev lowU : Many.Move (Pad P.b) (Mat × Pad P.b) ⊕ Local P I → Bool := onBelow Many.Move.isHash
/-- The calls of `H` among the code on the box. -/
def boxH : BoxCall P U ⊕ Point I.PK P.b → Bool | .inr x => ofH x | .inl _ => false

theorem calls_none {Q : Type} {R : Q → Type} {o : Q → Bool} (h : ∀ x, o x = false) (p : Prog Q R α) : p.Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact ⟨by simp [h x], fun r => by simpa [h x] using ih r⟩
theorem calls_sideOnly (p : Prog (Label × Seed ⊕ Label × Dig) (Veiled.Cell Seed Dig (Label.Pd P.b)) α) :
    (p.via fun z => side P I (.inr z)).Calls (lowU (P := P) (I := I)) 0 := by
  have := Prog.Calls.via (o' := lowU (P := P) (I := I)) (k := 0) (g := fun z => side P I (.inr z))
    (fun z => (Prog.Calls.call (o := lowU (P := P) (I := I)) (.inr (.inr z))).mono (by simp)) (calls_none (o := fun _ => false) (fun _ => rfl) p)
  simpa using this
theorem calls_point (x : Point I.PK P.b) : (point P I x).Calls (lowU (P := P) (I := I)) (ofH x).toNat := by
  cases x with
  | h y => exact (Prog.Calls.call (o := lowU (P := P) (I := I)) (.inl (.hash y))).mono (by simp [ofH, Many.Move.isHash])
  | _ => exact (Prog.Calls.call (o := lowU (P := P) (I := I)) _).mono (by simp)
theorem calls_boxed (J : Set (Handle P U)) {p : Boxed P I U α} {k : ℕ} (h : p.Calls (boxH (P := P) (I := I) (U := U)) k)
    (b : Box P U) : (boxed P I U J p b).Calls (lowU (P := P) (I := I)) k := by
  unfold boxed
  refine (Prog.Calls.serve (o := boxH (P := P) (I := I) (U := U)) (o' := lowU (P := P) (I := I)) (k := 1)
    (fun x b => ?_) h b).mono (by simp)
  rcases x with c | x
  · exact (calls_sideOnly _).mono (Nat.zero_le _)
  · exact (calls_point x).map.mono (by simp [boxH])

/-! ## The game's code on the box -/
theorem calls_routeOwnH (x : Point I.PK P.b) : (routeOwn P I U x).Calls (boxH (P := P) (I := I) (U := U)) (ofH x).toNat := by
  cases x with
  | share h i op => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
  | nonce h i op => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
  | _ => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
theorem calls_viaOwnH {p : Code I.PK P.b α} {j : ℕ} (h : p.Calls ofH j) :
    (p.via (routeOwn P I U)).Calls (boxH (P := P) (I := I) (U := U)) j := by
  simpa using Prog.Calls.via (k := 1) (fun x => (calls_routeOwnH x).mono (by simp)) h
theorem calls_boxCall (c : BoxCall P U) : (toBoxCall P I U c).Calls (boxH (P := P) (I := I) (U := U)) 0 :=
  (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
theorem calls_commitAtH (ℓ j x p f) : (commitAt P I U ℓ j x p f).Calls (boxH (P := P) (I := I) (U := U)) 0 := by
  unfold commitAt; split
  · exact calls_boxCall _
  · trivial
theorem calls_showAtH (ℓ j : ℕ) : (showAt P I U ℓ j).Calls (boxH (P := P) (I := I) (U := U)) 0 := by
  unfold showAt; split
  · exact calls_boxCall _
  · trivial
theorem calls_notesH (label : ℕ → Label) (S : List ℕ) (ds : List Dig) :
    (notes P I U label S ds).Calls (boxH (P := P) (I := I) (U := U)) 0 :=
  (calls_forM (k := 0) _ (fun _ => calls_boxCall _) _).mono (by simp)
theorem calls_showShareBoxH (ℓ r s) : (showShareBox P I U ℓ r s).Calls (boxH (P := P) (I := I) (U := U)) 0 :=
  Prog.Calls.bind (b := 0) (calls_showAtH ..) fun _ => trivial
theorem calls_showNonceBoxH (ℓ r j e s) : (showNonceBox P I U ℓ r j e s).Calls (boxH (P := P) (I := I) (U := U)) 0 :=
  Prog.Calls.bind (b := 0) (calls_showAtH ..) fun _ => trivial
theorem calls_showRunBoxH (s ℓ) : (showRunBox P I U s ℓ).Calls (boxH (P := P) (I := I) (U := U)) 0 := by
  unfold showRunBox
  split
  · trivial
  · split
    · exact (calls_showShareBoxH ..).map
    · refine calls_foldl_box _ (fun s j => ?_) _ _
      split
      · split
        · split_ifs
          · trivial
          · exact (calls_showNonceBoxH ..).map
        · trivial
      · trivial
variable {qI : ℕ} (hI : Bounded I qI)
include hI
/-- A move of the adversary makes at most `2 + qI` calls of `H` on the box. -/
theorem calls_boxHostH {x : Move P I} (hx : ¬ x.isOracle) (s : Held P I) :
    (boxHost P I U x s).Calls (boxH (P := P) (I := I) (U := U)) (cost P.T 1 0 0 + 1 * qI) := by
  have pl : ∀ s, (Steps.plain P I U x s).Calls (boxH (P := P) (I := I) (U := U)) (cost P.T 1 0 0 + 1 * qI) :=
    fun s => calls_viaOwnH (calls_step marks_ofH hI hx s)
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := 0) (b := 0) ((calls_routeOwnH _).mono (by simp [ofH]))
          (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (calls_commitAtH ..) (fun v => ?_) le_rfl) (Nat.zero_le _)
        split <;> trivial
      · trivial
    · trivial
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine Prog.Calls.bind_le (calls_viaOwnH (calls_open marks_ofH ..)) (fun y => ?_) (b := 0) (by unfold cost; omega)
        split
        · exact Prog.Calls.bind_le (calls_notesH ..) (fun _ => (calls_showShareBoxH ..).map) (by simp)
        · trivial
    · trivial
  | commit ℓ =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · split
        · refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_commitAtH ..) (fun v => ?_) (Nat.zero_le _)
          split <;> trivial
        · trivial
      · split <;> trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine Prog.Calls.bind_le (calls_viaOwnH (calls_reveal marks_ofH ..)) (fun y => ?_) (b := 0) (by unfold cost; omega)
        split
        · exact Prog.Calls.bind_le (calls_notesH ..) (fun _ => (calls_showNonceBoxH ..).map) (by simp)
        · trivial
    · trivial
  | corrupt p =>
    simp only [boxHost]
    exact Prog.Calls.bind_le (a := 0) (calls_foldl_box _ (calls_showRunBoxH) _ _) (fun _ => pl _) (by simp)
  | finish => exact pl s
  | answer => exact pl s
  | other => exact pl s
omit hI

/-! ## The layer's steps -/
theorem calls_mapM_zero {γ δ : Type} (f : γ → Low P I δ) (h : ∀ x, (f x).Calls (lowU (P := P) (I := I)) 0) :
    ∀ l : List γ, (l.mapM f).Calls (lowU (P := P) (I := I)) 0
  | [] => Prog.Calls.pure _ _
  | x :: l => by
    rw [List.mapM_cons]
    exact Prog.Calls.bind_le (a := 0) (b := 0) (h x)
      (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (calls_mapM_zero f h l) (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
theorem calls_padOf (b : Box P U) (x : Label) (d : Dig) : (padOf P I b x d).Calls (lowU (P := P) (I := I)) 0 := by
  unfold padOf; split
  · trivial
  · exact (Prog.Calls.call (o := lowU (P := P) (I := I)) _).mono (by simp)
theorem calls_othersShareU (b : Box P U) (h S ds g place) : (othersShare P I b h S ds g place).Calls (lowU (P := P) (I := I)) 0 := by
  unfold othersShare
  refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_mapM_zero _ (fun x => ?_) _) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact Prog.Calls.ite (Prog.Calls.pure _ _) (calls_padOf ..).map
theorem calls_othersNonceU (b : Box P U) (h S ds g place) : (othersNonce P I b h S ds g place).Calls (lowU (P := P) (I := I)) 0 := by
  unfold othersNonce
  refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_mapM_zero _ (fun x => ?_) _) (fun _ => Prog.Calls.pure _ _) le_rfl
  exact Prog.Calls.ite (Prog.Calls.pure _ _) (calls_padOf ..).map
theorem calls_many {y : Many.Move (Pad P.b) (Mat × Pad P.b)} (h : y.isHash = false) :
    (many P I y).Calls (lowU (P := P) (I := I)) 0 :=
  (Prog.Calls.call (o := lowU (P := P) (I := I)) (.inl y)).mono (by simp [h])
theorem calls_manyHash (y : Bytes) : (many P I (.hash y)).Calls (lowU (P := P) (I := I)) 1 :=
  Prog.Calls.call_one _
include hI
theorem calls_plainU (J : Set (Handle P U)) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I U) :
    (Nilas.U.plain P I J x d).Calls (lowU (P := P) (I := I)) (cost P.T 1 0 0 + 1 * qI) :=
  (calls_boxed J (calls_boxHostH hI hx d.s) d.b).map
omit hI in
theorem calls_openTarget (ℓ S ds salt sum terms r) (d : Desk P I U) :
    (openTarget P I ℓ S ds salt sum terms r d).Calls (lowU (P := P) (I := I)) (cost P.T 1 0 0 + 1 * qI) := by
  unfold openTarget
  refine Prog.Calls.bind_le (calls_boxed ∅ (calls_viaOwnH (calls_open marks_ofH ..)) _) (fun y => ?_) (b := 0) (by unfold cost; omega)
  split
  · refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_boxed ∅ (calls_notesH ..) _).map (fun b => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_othersShareU ..) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_many (by rfl)) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
    unfold showAs
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
omit hI in
theorem calls_revealTarget (ℓ n salt ds sum ctx M r) (d : Desk P I U) :
    (revealTarget P I ℓ n salt ds sum ctx M r d).Calls (lowU (P := P) (I := I)) (cost P.T 1 0 0 + 1 * qI) := by
  unfold revealTarget
  refine Prog.Calls.bind_le (calls_boxed ∅ (calls_viaOwnH (calls_reveal marks_ofH ..)) _) (fun y => ?_) (b := 0) (by unfold cost; omega)
  split
  · refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_boxed ∅ (calls_notesH ..) _).map (fun b => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_othersNonceU ..) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) (calls_many (by rfl)) (fun _ => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
    unfold showAs
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _
/-- A message to the layer makes at most `2 + qI` calls of `H`. -/
theorem calls_hostU (J : Set (Handle P U)) (pick start : ℕ) {x : Move P I} (hx : ¬ x.isOracle) (d : Desk P I U) :
    (host P I J pick start x d).Calls (lowU (P := P) (I := I)) (cost P.T 1 0 0 + 1 * qI) := by
  have pl := fun J d => calls_plainU (U := U) hI J hx d
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i => exact (pl _ d).map
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs
      · exact calls_openTarget ..
      · exact pl _ d
    · exact pl _ d
  | commit ℓ => exact pl _ d
  | finish ℓ ops => exact (pl _ d).map
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · refine Prog.Calls.map ?_
      split_ifs
      · exact calls_revealTarget ..
      · exact pl _ d
    · exact pl _ d
  | answer ℓ n ops =>
    simp only [host]
    refine Prog.Calls.bind_le (pl _ d) (fun y => ?_) (b := 0) (by omega)
    split_ifs
    · exact Prog.Calls.bind_le (a := 0) (b := 0) (calls_many (y := .signer ℓ (.answer (d.slots ℓ n))) rfl)
        (fun _ => Prog.Calls.pure _ _) le_rfl
    · exact Prog.Calls.pure _ _
  | corrupt p => exact (pl _ d).map
  | other p ctx M => exact pl _ d
theorem calls_firstU (n : ℕ) (grp : Option (ℕ × ℕ)) (a : Rho × Mat) :
    (first P I U n grp a).Calls (lowU (P := P) (I := I)) (n * qI) := by
  unfold first
  refine Prog.Calls.bind_le (a := 0) (b := n * qI) ((Prog.Calls.each (a := 0) fun _ => calls_many (y := .new) rfl).mono (by simp))
    (fun _ => ?_) (by simp)
  refine Prog.Calls.bind_le (b := 0) (Prog.Calls.each (a := qI) fun _ => ?_) (fun _ => Prog.Calls.pure _ _) le_rfl
  simpa using Prog.Calls.via (k := 1) (fun y => (calls_manyHash (P := P) (I := I) y).mono (by simp)) hI.1
omit hI in
theorem length_shown (o : Output I) (grp) : (shown o grp).length ≤ o.sigs.length := by unfold shown; split_ifs <;> simp
omit hI in
theorem calls_lastU (n : ℕ) (o : Output I) (d : Desk P I U) :
    (last P I n o d).Calls (lowU (P := P) (I := I)) (7 * o.sigs.length + 2) := by
  unfold last
  refine Prog.Calls.bind_le (a := 0) (b := 7 * o.sigs.length + 2) ((Prog.Calls.call (o := lowU (P := P) (I := I)) (.inr (.inl (.list o.L)))).mono (by simp))
    (fun _ => ?_) (by simp)
  refine Prog.Calls.bind_le (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
  refine (Prog.Calls.via (o := fun _ => true) (k := 1) (m := 7 * (shown o d.grp).length + 2)
    (fun y => (calls_manyHash (P := P) (I := I) y).mono (by simp)) ?_).mono (by have := length_shown o d.grp; omega)
  exact ShortLived.Layers.calls_wins (S := signer P) (fun _ => none) ..

omit hI
/-! ## Counts -/
theorem calls_routeH (x : Point I.PK P.b) : (route P I U x).Calls (boxH (P := P) (I := I) (U := U)) (ofH x).toNat := by
  cases x with
  | share h i op => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
  | nonce h i op => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
  | _ => exact (Prog.Calls.call (o := boxH (P := P) (I := I) (U := U)) _).mono (by simp [boxH])
theorem calls_hostPoint (J : Set (Handle P U)) (pick start : ℕ) (x : Point I.PK P.b) (d : Desk P I U) :
    (host P I J pick start (.point x) d).Calls (lowU (P := P) (I := I)) 1 :=
  (calls_boxed ∅ (calls_routeH x) d.b).map.mono (Bool.toNat_le _)
theorem leaves_toCoreU (n : ℕ) (grp : Option (ℕ × ℕ)) (u : ℕ) {𝒜 : Adversary P I} {w : ℕ}
    (h : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) (a : Rho × Mat) :
    Leaves (fun r => r.2.2.2.length ≤ w) (toCoreU P I U n grp u 𝒜 a) := by
  unfold toCoreU Layer.run
  refine leaves_aside _ (Hop.leaves_bind (Hop.leaves_true _) fun y _ => Hop.leaves_bind (leaves_out (h _) _ _) fun r hr => ?_)
  show Leaves _ (last P I n r.1 r.2)
  unfold last
  exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => (length_shown ..).trans hr
theorem counts : Counts := by
  intro P I n q qS U w qI 𝒜 hI hA grp u a
  refine ⟨?_, leaves_toCoreU n grp u (fun i => (hA i).2.2.2) a⟩
  unfold toCoreU Layer.run
  refine calls_aside _ ?_
  refine Prog.Calls.bind_le (calls_firstU hI n grp a) (fun y => ?_) (b := 1 * q + (cost P.T 1 0 0 + 1 * qI) * qS + (7 * w + 2)) ?_
  · refine calls_bind_leaves (Prog.Calls.serve_two (k := 1) (k' := cost P.T 1 0 0 + 1 * qI) (fun x d => ?_) (hA _).1 (hA _).2.1 _)
      (leaves_out (hA _).2.2.2 _ _) fun r hr => ?_
    · split_ifs with hx
      · cases x with
        | point x => exact calls_hostPoint ∅ u u x d
        | _ => cases hx
      · exact calls_hostU hI ∅ u u hx d
    · exact (calls_lastU n r.1 r.2).mono (by omega)
  · unfold calls cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (qS * qI)]

/-! ## The rules through the layer -/
theorem weigh_read (b : Box P U) (p : Label × Seed) (k : ℕ) :
    Weigh ShortLived.Many.Move.isHash k ((b.read p).via fun z => side P I (.inr z)) 2 := by
  unfold ShortLived.Veiled.Late.read
  cases b.cells p with
  | none => exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  | some v => trivial
theorem weigh_hostPoint (x : Point I.PK P.b) (d : Desk P I U) (k : ℕ) :
    Weigh ShortLived.Many.Move.isHash k ((·.1) <$> boxed P I U ∅ (route P I U x) d.b) (max k 2) := by
  cases x with
  | h y =>
    show Weigh _ _ (_ <$> ((fun r => (r, d.b)) <$> many P I (.hash y) >>= fun r => pure r)) _
    exact weigh_map _ (weigh_bind (m := 0) (weigh_map _ (weigh_below rfl (le_max_left _ _))) fun _ => trivial)
  | share h i op =>
    show Weigh _ _ (_ <$> (((ShortLived.Veiled.lateHost ∅ (.ask (.share h i) op) d.b).via fun z => side P I (.inr z)) >>= fun r => pure r)) _
    refine weigh_map _ (weigh_bind (m := 0) ?_ fun _ => trivial)
    show Weigh _ _ (((·, d.b) <$> d.b.read (.share h i, op)).via fun z => side P I (.inr z)) _
    rw [Hop.via_map]
    exact weigh_map _ (Hop.weigh_mono (weigh_read d.b _ k) (le_max_right _ _))
  | nonce kid i op =>
    show Weigh _ _ (_ <$> (((ShortLived.Veiled.lateHost ∅ (.ask (.nonce kid i) op) d.b).via fun z => side P I (.inr z)) >>= fun r => pure r)) _
    refine weigh_map _ (weigh_bind (m := 0) ?_ fun _ => trivial)
    show Weigh _ _ (((·, d.b) <$> d.b.read (.nonce kid i, op)).via fun z => side P I (.inr z)) _
    rw [Hop.via_map]
    exact weigh_map _ (Hop.weigh_mono (weigh_read d.b _ k) (le_max_right _ _))
  | list L => exact Hop.weigh_mono (weigh_map _ (weigh_bind (n := 1) (m := 0) (weigh_map _ (weigh_side _ le_rfl)) fun _ => trivial)) (by omega)
  | key h S ds salt terms => exact Hop.weigh_mono (weigh_map _ (weigh_bind (n := 1) (m := 0) (weigh_map _ (weigh_side _ le_rfl)) fun _ => trivial)) (by omega)
  | turn kid => exact Hop.weigh_mono (weigh_map _ (weigh_bind (n := 1) (m := 0) (weigh_map _ (weigh_side _ le_rfl)) fun _ => trivial)) (by omega)
  | spin kid mu salt ds => exact Hop.weigh_mono (weigh_map _ (weigh_bind (n := 1) (m := 0) (weigh_map _ (weigh_side _ le_rfl)) fun _ => trivial)) (by omega)

theorem profile_layer (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) :
    (layer P I U n J grp pick start).Profile Move.isOracle Many.Move.isHash (fun k => max k 2) := by
  intro x s hx
  cases x with
  | point x =>
    refine ⟨(·.1) <$> boxed P I U ∅ (route P I U x) s.b, ?_, weigh_hostPoint x s⟩
    exact comp_map (fun r : (Move.point x : Move P I).Reply × Box P U => r.1) (fun y => (y, s)) (boxed P I U ∅ (route P I U x) s.b)
  | _ => cases hx
/-- The layer with the verdict left out of its output. -/
def layerOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
      (Many.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (ℕ × Bytes × List Sig) :=
  ⟨Desk P I U, Local P I, Local.Ans P I, Local.law P I, first P I U n grp, host P I J pick start, fun o d => (·.2) <$> last P I n o d⟩
theorem layerOut_run (n : ℕ) (grp : Option (ℕ × ℕ)) (u : ℕ) (𝒜 : Adversary P I) :
    (layerOut (U := U) n ∅ grp u u).run 𝒜 = (toCoreU P I U n grp u 𝒜).out := by
  funext a
  show aside (Local.law P I) (first P I U n grp a >>= fun y => (𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      (·.2) <$> last P I n r.1 r.2) =
    (·.2) <$> aside (Local.law P I) (first P I U n grp a >>= fun y => (𝒜 y.1).serve (host P I ∅ u u) y.2 >>= fun r =>
      last P I n r.1 r.2)
  rw [map_eq_bind_pure_comp, show (pure ∘ fun x : Prop × ℕ × Bytes × List Sig => x.2) = fun x => pure x.2 from rfl,
    Quantum.Lifting.aside_map]
  simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc]
  rfl
theorem profile_layerOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) :
    (layerOut (I := I) n J grp pick start).Profile Move.isOracle Many.Move.isHash (fun k => max k 2) :=
  profile_layer (I := I) n J grp pick start
include hI
theorem own_layer (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) {𝒜 : Adversary P I} {qS w : ℕ}
    (h : ∀ y, (𝒜 y).Calls (!·.isOracle) qS) (hw : ∀ y, Leaves (fun o => o.sigs.length ≤ w) (𝒜 y)) :
    (layer P I U n J grp pick start).Own Move.isOracle lowU 𝒜 (n * qI + ((cost P.T 1 0 0 + 1 * qI) * qS + (7 * w + 2))) := by
  intro a
  refine Law.spends_of_calls (calls_firstU hI n grp a).law (Nat.le_add_right _ _) fun y k l =>
    Hop.Pass.mine_mono (mine_of (L := layer P I U n J grp pick start) (fun _ => 0) (fun o : Output I => o.sigs.length ≤ w)
      (w₁ := 7 * w + 2) (N := qS)
      (fun x s hx => Hop.spends_of (calls_hostU hI J pick start hx s).law (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
      (fun o s ho _ => ((calls_lastU n o s).mono (by omega)).law) (hw y.1) (h y.1).law (by simp)) (by omega)
theorem own_layerOut (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start : ℕ) {𝒜 : Adversary P I} {qS w : ℕ}
    (h : ∀ y, (𝒜 y).Calls (!·.isOracle) qS) (hw : ∀ y, Leaves (fun o => o.sigs.length ≤ w) (𝒜 y)) :
    (layerOut n J grp pick start).Own Move.isOracle lowU 𝒜 (n * qI + ((cost P.T 1 0 0 + 1 * qI) * qS + (7 * w + 2))) := by
  intro a
  refine Law.spends_of_calls (calls_firstU hI n grp a).law (Nat.le_add_right _ _) fun y k l =>
    Hop.Pass.mine_mono (mine_of (L := layerOut n J grp pick start) (fun _ => 0) (fun o : Output I => o.sigs.length ≤ w)
      (w₁ := 7 * w + 2) (N := qS)
      (fun x s hx => Hop.spends_of (calls_hostU hI J pick start hx s).law (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
      (fun o s ho _ => ((calls_lastU n o s).map.mono (by omega)).law) (hw y.1) (h y.1).law (by simp)) (by omega)
omit hI
theorem passes : Passes := by
  intro P I n qS U w qI 𝒜 v giv hv grp u
  have hI := giv.1
  have le : n * qI + ((cost P.T 1 0 0 + 1 * qI) * qS + (7 * w + 2)) ≤ own P n qS w qI := by
    unfold own cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le ((w + P.T) * (12 + qI))]
  have init : Nonempty (Desk P I U) := ⟨⟨(((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩), ⟨[], fun _ => none, [], [], fun _ => none, False⟩,
    none, fun _ => none, fun _ _ => 0, fun _ _ => none, .fair⟩⟩
  refine ⟨?_, ?_⟩
  · exact Hop.rulesPass _ _ _ _ _ _ _ _ (layer P I U n ∅ grp u u) _ _ _ (profile_layer n ∅ grp u u) init 𝒜 v _
      (fun a => Hop.Pass.spends_up (own_layer hI n ∅ grp u u (fun y => (giv.2 y).1) (fun y => (giv.2 y).2.2) a) le
        fun _ _ _ e l => Hop.Pass.mine_mono e (by omega)) hv
  · rw [← layerOut_run]
    exact Hop.rulesPass _ _ _ _ _ _ _ _ (layerOut n ∅ grp u u) _ _ _ (profile_layerOut n ∅ grp u u) init 𝒜 v _
      (fun a => Hop.Pass.spends_up (own_layerOut hI n ∅ grp u u (fun y => (giv.2 y).1) (fun y => (giv.2 y).2.2) a) le
        fun _ _ _ e l => Hop.Pass.mine_mono e (by omega)) hv
end Nilas.U
