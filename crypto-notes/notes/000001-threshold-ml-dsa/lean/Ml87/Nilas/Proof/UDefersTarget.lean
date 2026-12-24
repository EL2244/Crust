import Ml87.Nilas.Proof.UDefersSim
import Ml87.Nilas.Proof.UGroups
-- A copy of `Nilas.Proof.UDefersTarget` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A target's Open and Reveal, with the secret of `a` early or late -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {s : ℕ}
variable {a : Handle P U} {X : Set Label}

/-- A run's bodies are those of the late world, away from `a`. -/
theorem shareBody_back (t : Box P U) {ℓ : ℕ} (hℓ : handle P U ℓ 0 ≠ some a)
    (K : Option Pair → List ((x : Label) × Dig × x.Pd P.b)) (L : Option Pair → Prop) (o : Option Pair) :
    shareBody (t.back a o (K o) (L o)) ℓ = shareBody t ℓ := by
  unfold shareBody
  cases e : handle P U ℓ 0 with
  | none => rfl
  | some h =>
    have ne : h ≠ a := fun c => hℓ (c ▸ e)
    simp only [Option.bind, Veiled.Late.back, Function.update, ne, dite_false]
theorem nonceBody_back (t : Box P U) {ℓ n : ℕ} (hℓ : handle P U ℓ (n + 1) ≠ some a)
    (K : Option Pair → List ((x : Label) × Dig × x.Pd P.b)) (L : Option Pair → Prop) (o : Option Pair) :
    nonceBody (t.back a o (K o) (L o)) ℓ n = nonceBody t ℓ n := by
  unfold nonceBody
  cases e : handle P U ℓ (n + 1) with
  | none => rfl
  | some h =>
    have ne : h ≠ a := fun c => hℓ (c ▸ e)
    simp only [Option.bind, Veiled.Late.back, Function.update, ne, dite_false]
theorem open_signers (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms) (r : Run I.PK P.b) :
    Leaves (fun y : Result I.PK P.b Seed => (∃ z, y.1 = .ok z) → SignerSet P.T r.L S r.i) («open» P S ds salt sum terms r) := by
  unfold «open»
  have bad (y : Result I.PK P.b Seed) (h : ∀ z, y.1 ≠ .ok z) : (∃ z, y.1 = .ok z) → SignerSet P.T r.L S r.i :=
    fun ⟨z, e⟩ => (h z e).elim
  refine leaves_ite (fun _ => bad _ fun _ e => by cases e) fun _ => leaves_ite (fun _ => bad _ fun _ e => by cases e) fun hs =>
    leaves_ite (fun _ => bad _ fun _ e => by cases e) fun _ => leaves_ite (fun _ => bad _ fun _ e => by cases e) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => fun _ => (not_not.1 hs).1

variable (P I) in
/-- What a target's Open does after the request passed the game's code. -/
def openRest (d : Desk P I U) (ℓ : ℕ) (S : List ℕ) (ds : List Dig) (sum : Vec 8 Fq) (r : Run I.PK P.b)
    (y : Result I.PK P.b Seed × Box P U) : Low P I (Except Abort Seed × Desk P I U) :=
  match y.1.1, y.1.2.opened with
  | .ok _, some o => do
    let b ← (·.2) <$> boxed P I U ∅ (notes P I U (.share r.h) S ds) y.2
    let g := turn o.r (r.place S)
    let off := sum - (← othersShare P I b r.h S ds o.r (r.place S)) - rot g (shareBody b ℓ)
    let t ← many P I (.signer ℓ (.key g off))
    let z ← showAs P I b ℓ 0 (.share r.h r.i) r.cm (shareBody b ℓ - rot (-g) (t.getD 0 - off))
    pure (.ok z.1, Desk.after { d with keys := update d.keys ℓ t } (d.s.put ℓ { y.1.2 with op := z.1 }) z.2)
  | e, _ => pure (e, d.after (d.s.put ℓ y.1.2) y.2)
theorem secret_shown (t : Box P U) {ℓ k : ℕ} (hk : handle P U ℓ k ≠ some a) (x : Label) (d : Dig) (pad : x.Pd P.b) (n : Seed) :
    (shownBox t ℓ k x d pad n).secret a = t.secret a := by
  have hm : (shownBox t ℓ k x d pad n).made a = t.made a := by
    unfold shownBox
    cases e : handle P U ℓ k with
    | none => rfl
    | some h => exact update_of_ne (fun c : a = h => hk (by rw [e, c])) ..
  simp only [Veiled.Late.secret, hm]
/-- The last step of a target's Open or Reveal. -/
theorem close_shown {β : Type} {F F' : (β × Desk P I U) × Signers P → ℝ≥0∞} (F0 : ZeroLost F) (dd : Desk P I U) (s' : Held P I)
    {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) {ℓ k : ℕ} (hk : handle P U ℓ k ≠ some a) (x : Label) (d : Dig)
    (pad : x.Pd P.b) (n : Seed) (rep : β) (m : Signers P)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs X a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (t.secret a) (fun o => F ((rep, dd.after s' ((shownBox t ℓ k x d pad n).back a o (⟨x, d, pad⟩ :: K o) (L o))), m)) ≤
      F' ((rep, dd.after s' (shownBox t ℓ k x d pad n)), m) := by
  have hB := backs_shown hb hk x d pad n
  have k := H rep (dd.after s' (shownBox t ℓ k x d pad n)) m _ _ (by rw [after_box]; exact hB)
  rw [after_box, secret_shown t hk] at k
  exact (mean_mono _ fun o _ => after_back F0 dd s' _ hB rep m o).trans k
/-- The last step of a target's Reveal, which also raises the flag if the signer refused. -/
theorem close_shown_raise {β : Type} {F F' : (β × Desk P I U) × Signers P → ℝ≥0∞} (F0 : ZeroLost F) (dd : Desk P I U)
    (s' : Held P I) {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) {ℓ k : ℕ} (hk : handle P U ℓ k ≠ some a) (x : Label)
    (d : Dig) (pad : x.Pd P.b) (n : Seed) (c : Prop) (rep : β) (m : Signers P)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs X a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (t.secret a) (fun o =>
      F ((rep, (dd.after s' ((shownBox t ℓ k x d pad n).back a o (⟨x, d, pad⟩ :: K o) (L o))).raise c .lost), m)) ≤
      F' ((rep, (dd.after s' (shownBox t ℓ k x d pad n)).raise c .lost), m) := by
  have hB := backs_shown hb hk x d pad n
  have k := H rep ((dd.after s' (shownBox t ℓ k x d pad n)).raise c .lost) m _ _ (by rw [raise_box, after_box]; exact hB)
  rw [raise_box, after_box, secret_shown t hk] at k
  exact (mean_mono _ fun o _ => after_raise_back F0 dd s' _ hB c .lost rep m o).trans k
variable (P I) in
/-- A request for a signer's key, with its reply's type written out. -/
def keyCall (ℓ : ℕ) (g : ZMod 512) (v : Vec 8 Fq) : Low P I (Option (Vec 8 Fq)) := many P I (.signer ℓ (.key g v))
variable (P I) in
/-- The rest of a target's Open once the digests are noted. -/
def openCont (d : Desk P I U) (ℓ : ℕ) (S : List ℕ) (ds : List Dig) (sum : Vec 8 Fq) (r : Run I.PK P.b) (q : Seed → Run I.PK P.b)
    (o : Opened)
    (b : Box P U) : Low P I (Except Abort Seed × Desk P I U) := do
  let g := turn o.r (r.place S)
  let off := sum - (← othersShare P I b r.h S ds o.r (r.place S)) - rot g (shareBody b ℓ)
  let t ← keyCall P I ℓ g off
  let z ← showAs P I b ℓ 0 (.share r.h r.i) r.cm (shareBody b ℓ - rot (-g) (t.getD 0 - off))
  pure (.ok z.1, Desk.after { d with keys := update d.keys ℓ t } (d.s.put ℓ (q z.1)) z.2)
theorem openTarget_eq (d : Desk P I U) (X : Box P U) (ℓ S ds salt sum terms r) :
    openTarget P I ℓ S ds salt sum terms r { d with b := X } =
      boxed P I U ∅ ((«open» P S ds salt sum terms r).via (routeOwn P I U)) X >>= openRest P I d ℓ S ds sum r := rfl
/-- **A target's Open**, for a target other than run `a`'s, whose other places' labels lie outside `X`. -/
theorem dsim_openTarget {ℓ : ℕ} {S : List ℕ} {ds : List Dig} {salt : Salt} {sum : Vec 8 Fq} {terms : Terms} {r : Run I.PK P.b}
    (d : Desk P I U) (hℓ : ∀ k, handle P U ℓ k ≠ some a) (safe : ∀ i', i' ≠ r.i → Label.share r.h i' ∉ X) (m : Signers P)
    (F F' : (Except Abort Seed × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L} (hb : Veiled.Backs X a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs X a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (openTarget P I ℓ S ds salt sum terms r
      { d with b := d.b.back a o (K o) (L o) }) m) F) ≤ mean (ran U W γ s (openTarget P I ℓ S ds salt sum terms r d) m) F' := by
  rw [openTarget_eq]
  simp only [openTarget_eq, ran_bind, mean_bind]
  refine bsim_boxedQ (fun _ _ => Iff.rfl) _ (leaves_via (open_signers S ds salt sum terms r) _) (quiet_own _).commitsOk
    d.b K L m _ _ hb fun y t' K' L' m' sig hb' => ?_
  obtain ⟨res, q⟩ := y
  have err : ∀ (e : Except Abort Seed), mean (t'.secret a) (fun o => mean (ran U W γ s (pure (e, d.after (d.s.put ℓ q)
      (t'.back a o (K' o) (L' o)))) m') F) ≤ mean (ran U W γ s (pure (e, d.after (d.s.put ℓ q) t')) m') F' := fun e => by
    simp only [ran_pure, mean_pure]
    have k := H e (d.after (d.s.put ℓ q) t') m' K' L' (by rw [after_box]; exact hb')
    rw [after_box] at k
    exact (mean_mono _ fun o _ => after_back F0 d _ t' hb' _ m' o).trans k
  unfold openRest
  dsimp only
  cases res with
  | error e => exact err (.error e)
  | ok z =>
  cases ho : q.opened with
  | none => exact err (.ok z)
  | some o =>
    simp only
    show mean _ (fun o' => mean (ran U W γ s ((fun x => x.2) <$> boxed P I U ∅ (notes P I U (.share r.h) S ds)
      (t'.back a o' (K' o') (L' o')) >>= openCont P I d ℓ S ds sum r (fun op => { q with op := op, opened := some o }) o) m') F) ≤
      mean (ran U W γ s ((fun x => x.2) <$> boxed P I U ∅ (notes P I U (.share r.h) S ds) t' >>=
        openCont P I d ℓ S ds sum r (fun op => { q with op := op, opened := some o }) o) m') F'
    simp only [ran_bind, ran_map, mean_bind, mean_map]
    refine bsim_boxed (fun _ _ => Iff.rfl) _ (quiet_notes _ _ _).commitsOk t' K' L' m'
      (fun z => mean (ran U W γ s (openCont P I d ℓ S ds sum r (fun op => { q with op := op, opened := some o }) o z.1.2) z.2) F)
      (fun z => mean (ran U W γ s (openCont P I d ℓ S ds sum r (fun op => { q with op := op, opened := some o }) o z.1.2) z.2) F')
      hb' fun u t'' K'' L'' m'' hb'' => ?_
    have nd : S.Nodup := (sig ⟨z, rfl⟩).2.1.nodup
    have sh : ∀ o', othersShare P I (t''.back a o' (K'' o') (L'' o')) r.h S ds o.r (r.place S) =
        othersShare P I t'' r.h S ds o.r (r.place S) := fun o' =>
      othersShare_back hb'' _ _ _ _ _ (fun y hy ne => safe _ (zipIdx_place nd hy ne)) o'
    have eb : ∀ o', shareBody (t''.back a o' (K'' o') (L'' o')) ℓ = shareBody t'' ℓ := fun o' => shareBody_back t'' (hℓ 0) K'' L'' o'
    dsimp only
    unfold openCont
    simp only [sh, eb]
    simp only [showAs_eq, ran_bind, ran_map, ran_sample, mean_bind, mean_map, ran_pure, mean_pure]
    rw [mean_comm (t''.secret a)]
    refine mean_mono _ fun w _ => ?_
    rw [mean_comm (t''.secret a)]
    refine mean_mono _ fun w' _ => ?_
    rw [mean_comm (t''.secret a)]
    refine mean_mono _ fun n _ => ?_
    simp only [shownBox_back t'' (hℓ 0)]
    exact close_shown F0 _ _ hb'' (hℓ 0) _ _ _ n _ _ H

theorem reveal_same (a' : Rho × Mat) (n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r : Run I.PK P.b) :
    Leaves (fun y : Result I.PK P.b Seed => y.2.opened = r.opened ∧ y.2.i = r.i) (reveal P a' n salt ds sum ctx M r) := by
  unfold reveal
  split
  · exact leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ =>
      leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
variable (P I) in
/-- A request for a session's value, with its reply's type written out. -/
def openCall (ℓ k : ℕ) (msg : Bytes) (g : ZMod 512) (A : Mat) (off : Pad P.b) : Low P I (Option (Pad P.b)) :=
  many P I (.signer ℓ (ShortLived.Move.«open» k msg g (A, off)))
variable (P I) in
/-- The rest of a target's Reveal once the digests are noted. -/
def revealCont (d : Desk P I U) (ℓ n : ℕ) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r q : Run I.PK P.b) (o : Opened)
    (w : Pair) (cm : Dig) (β : Binding P.b) (b : Box P U) : Low P I (Except Abort Seed × Desk P I U) := do
  let g := turn β.g (r.place o.S)
  let off := sum - (← othersNonce P I b o.kid o.S ds β.g (r.place o.S)) - rot g (nonceBody b ℓ n)
  let x ← openCall P I ℓ r.count (formatted ctx M) g d.s.1.1.2 off
  let z ← showAs P I b ℓ (n + 1) (.nonce o.kid r.i) cm (nonceBody b ℓ n - rot (-g) (x.getD 0))
  let log := match q.vouch d.s.1.1 with
    | some v => (r.p, v, formatted ctx M) :: d.s.2.log
    | none => d.s.2.log
  let r' : Run I.PK P.b := { q with nonces := update q.nonces n (some ⟨w, z.1, cm, some β⟩) }
  pure (.ok z.1, (d.after (Held.put (d.s.1, { d.s.2 with log := log }) ℓ r') z.2).raise (x = none) .lost)
variable (P I) in
def revealRest (d : Desk P I U) (ℓ n : ℕ) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (r : Run I.PK P.b)
    (y : Result I.PK P.b Seed × Box P U) : Low P I (Except Abort Seed × Desk P I U) :=
  match y.1.1, y.1.2.opened, y.1.2.nonces n with
  | .ok _, some o, some ⟨w, _, cm, some β⟩ =>
    (·.2) <$> boxed P I U ∅ (notes P I U (.nonce o.kid) o.S ds) y.2 >>= revealCont P I d ℓ n ds sum ctx M r y.1.2 o w cm β
  | e, _, _ => pure (e, d.after (d.s.put ℓ y.1.2) y.2)
theorem revealTarget_eq (d : Desk P I U) (X : Box P U) (ℓ n salt ds sum ctx M r) :
    revealTarget P I ℓ n salt ds sum ctx M r { d with b := X } =
      boxed P I U ∅ ((reveal P d.s.1.1 n salt ds sum ctx M r).via (routeOwn P I U)) X >>= revealRest P I d ℓ n ds sum ctx M r := rfl
/-- **A target's Reveal**, for a target other than run `a`'s, whose other places' labels lie outside `X`. -/
theorem dsim_revealTarget {ℓ n : ℕ} {salt : Salt} {ds : List Dig} {sum : Pad P.b} {ctx M : Bytes} {r : Run I.PK P.b}
    (d : Desk P I U) (hℓ : ∀ k, handle P U ℓ k ≠ some a) (Gr : r.Good P)
    (safe : ∀ o, r.opened = some o → ∀ i', i' ≠ r.i → Label.nonce o.kid i' ∉ X) (m : Signers P)
    (F F' : (Except Abort Seed × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L} (hb : Veiled.Backs X a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs X a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (revealTarget P I ℓ n salt ds sum ctx M r
      { d with b := d.b.back a o (K o) (L o) }) m) F) ≤ mean (ran U W γ s (revealTarget P I ℓ n salt ds sum ctx M r d) m) F' := by
  rw [revealTarget_eq]
  simp only [revealTarget_eq, ran_bind, mean_bind]
  refine bsim_boxedQ (fun _ _ => Iff.rfl) _ (leaves_via (reveal_same d.s.1.1 n salt ds sum ctx M r) _) (quiet_own _).commitsOk
    d.b K L m _ _ hb fun y t' K' L' m' sig hb' => ?_
  obtain ⟨res, q⟩ := y
  have err : ∀ (e : Except Abort Seed), mean (t'.secret a) (fun o => mean (ran U W γ s (pure (e, d.after (d.s.put ℓ q)
      (t'.back a o (K' o) (L' o)))) m') F) ≤ mean (ran U W γ s (pure (e, d.after (d.s.put ℓ q) t')) m') F' := fun e => by
    simp only [ran_pure, mean_pure]
    have k := H e (d.after (d.s.put ℓ q) t') m' K' L' (by rw [after_box]; exact hb')
    rw [after_box] at k
    exact (mean_mono _ fun o _ => after_back F0 d _ t' hb' _ m' o).trans k
  unfold revealRest
  dsimp only
  obtain ⟨qp, qL, qh, qi, qs, qop, qcm, qo, qkey, qn, qmade, qcount, qans, qled, qspent⟩ := q
  cases res with
  | error e => exact err (.error e)
  | ok z =>
  cases qo with
  | none => exact err (.ok z)
  | some o =>
  cases hn : qn n with
  | none => simp only [hn]; exact err (.ok z)
  | some e =>
  obtain ⟨w, eop, cm, bd⟩ := e
  cases bd with
  | none => simp only [hn]; exact err (.ok z)
  | some β =>
  simp only [hn]
  have ho : r.opened = some o := sig.1.symm
  have nd : o.S.Nodup := ((Gr.2.2 o ho).1).2.1.nodup
  simp only [ran_bind, ran_map, mean_bind, mean_map]
  refine bsim_boxed (fun _ _ => Iff.rfl) _ (quiet_notes _ _ _).commitsOk t' K' L' m'
    (fun z => mean (ran U W γ s (revealCont P I d ℓ n ds sum ctx M r _ o w cm β z.1.2) z.2) F)
    (fun z => mean (ran U W γ s (revealCont P I d ℓ n ds sum ctx M r _ o w cm β z.1.2) z.2) F') hb' fun u t'' K'' L'' m'' hb'' => ?_
  have sh : ∀ o', othersNonce P I (t''.back a o' (K'' o') (L'' o')) o.kid o.S ds β.g (r.place o.S) =
      othersNonce P I t'' o.kid o.S ds β.g (r.place o.S) := fun o' =>
    othersNonce_back hb'' _ _ _ _ _ (fun y hy ne => safe o ho _ (zipIdx_place nd hy ne)) o'
  have eb : ∀ o', nonceBody (t''.back a o' (K'' o') (L'' o')) ℓ n = nonceBody t'' ℓ n := fun o' =>
    nonceBody_back t'' (hℓ (n + 1)) K'' L'' o'
  dsimp only
  unfold revealCont
  simp only [sh, eb]
  simp only [showAs_eq, ran_bind, ran_map, ran_sample, mean_bind, mean_map, ran_pure, mean_pure]
  rw [mean_comm (t''.secret a)]
  refine mean_mono _ fun w1 _ => ?_
  rw [mean_comm (t''.secret a)]
  refine mean_mono _ fun w2 _ => ?_
  rw [mean_comm (t''.secret a)]
  refine mean_mono _ fun n' _ => ?_
  simp only [shownBox_back t'' (hℓ (n + 1))]
  exact close_shown_raise F0 _ _ hb'' (hℓ (n + 1)) _ _ _ n' _ _ _ H

/-! ## A target's other places never hold run `u`'s labels -/
theorem same_place {g : State P I} (hk : KeyOk g) (nt : ¬ Twins g) {u ℓ : ℕ} {ru r : Run I.PK P.b} (eu : g.runs u = some ru)
    (eℓ : g.runs ℓ = some r) (gp : ru.p = r.p) (gr : rank ru.L ru.i = rank r.L r.i) (hh : ru.h = r.h) : ru.i = r.i := by
  have hL : ru.L = r.L := by
    by_contra c; exact nt ⟨u, ℓ, ru, r, eu, eℓ, .inl ⟨hh, c⟩⟩
  obtain ⟨k1, e1, l1⟩ := hk u ru eu
  obtain ⟨k2, e2, l2⟩ := hk ℓ r eℓ
  rw [gp, e2] at e1
  obtain rfl := Option.some.inj e1
  rw [hL] at l1 gr
  exact rank_inj (l1.trans l2.symm) gr
theorem target_safe {g : State P I} (hk : KeyOk g) (nt : ¬ Twins g) {u ℓ : ℕ} {ru r : Run I.PK P.b} (eu : g.runs u = some ru)
    (eℓ : g.runs ℓ = some r) (gp : ru.p = r.p) (gr : rank ru.L ru.i = rank r.L r.i) :
    (∀ i', i' ≠ r.i → ∀ k, labelOf ru k ≠ some (.share r.h i')) ∧
      ∀ o, r.opened = some o → ∀ i', i' ≠ r.i → ∀ k, labelOf ru k ≠ some (.nonce o.kid i') := by
  refine ⟨fun i' ne k e => ?_, fun o ho i' ne k e => ?_⟩
  · unfold labelOf at e
    split_ifs at e with c
    · obtain ⟨hh, hi⟩ := Label.share.inj (Option.some.inj e)
      exact ne (hi ▸ same_place hk nt eu eℓ gp gr hh)
    · cases h : ru.opened with
      | none => rw [h] at e; cases e
      | some ou => rw [h] at e; cases e
  · unfold labelOf at e
    split_ifs at e with c
    · cases e
    · cases h : ru.opened with
      | none => rw [h] at e; cases e
      | some ou =>
        rw [h] at e
        obtain ⟨hkid, hi⟩ := Label.nonce.inj (Option.some.inj e)
        have hh : ru.h = r.h := by
          by_contra c'; exact nt ⟨u, ℓ, ru, r, eu, eℓ, .inr ⟨ou, o, h, ho, hkid, c'⟩⟩
        exact ne (hi ▸ same_place hk nt eu eℓ gp gr hh)
end Nilas.U
