import Ml87.Nilas.Proof.UDefersFacts
import Ml87.ShortLived.Proof.VeiledBacks
import Ml87.ShortLived.Proof.VeiledFlag
-- A copy of `Nilas.Proof.UDefersSim` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One handle's secret drawn early or late, through the layer's code on the box -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} (W : Widths) (γ : (z : All P I) → All.Ans P I z) (s : ℕ)
variable (a : Handle P U) (X : Set Label)

/-- Code on the box, in which the early world's box is that of the late world with the secret of `a` drawn. -/
def BSim {α : Type} (pL pR : Box P U → Low P I (α × Box P U)) : Prop :=
  ∀ (t : Box P U) K L (m : Signers P) (F F' : (α × Box P U) × Signers P → ℝ≥0∞), Veiled.Backs X a t K L →
    (∀ r (t' : Box P U) K' L' m', Veiled.Backs X a t' K' L' →
      mean (t'.secret a) (fun o => F ((r, t'.back a o (K' o) (L' o)), m')) ≤ F' ((r, t'), m')) →
    mean (t.secret a) (fun o => mean (ran U W γ s (pL (t.back a o (K o) (L o))) m) F) ≤ mean (ran U W γ s (pR t) m) F'
variable {W γ s a X}
theorem bsim_pure {α : Type} (x : α) : BSim W γ s a X (fun b => pure (x, b)) (fun b => pure (x, b)) :=
  fun t K L m F F' hb H => by simp only [ran_pure, mean_pure]; exact H x t K L m hb
theorem bsim_bind {α β : Type} {pL pR : Box P U → Low P I (α × Box P U)} {qL qR : α → Box P U → Low P I (β × Box P U)}
    (hp : BSim W γ s a X pL pR) (hq : ∀ y, BSim W γ s a X (qL y) (qR y)) :
    BSim W γ s a X (fun b => pL b >>= fun z => qL z.1 z.2) (fun b => pR b >>= fun z => qR z.1 z.2) := fun t K L m F F' hb H => by
  simp only [ran_bind, mean_bind]
  exact hp t K L m _ _ hb fun r t' K' L' m' hb' => hq r t' K' L' m' F F' hb' H
theorem bsim_free {α : Type} (q : Low P I α) : BSim W γ s a X (fun b => (·, b) <$> q) (fun b => (·, b) <$> q) :=
  fun t K L m F F' hb H => by
  simp only [ran_map, mean_map]
  rw [mean_comm]
  exact mean_mono _ fun z _ => H z.1 t K L z.2 hb
theorem ran_via {α} (p : Prog (Label × Seed ⊕ Label × Dig) (Veiled.Cell Seed Dig (Label.Pd P.b)) α) (t : Signers P) :
    ran U W γ s (p.via fun z => side P I (.inr z)) t = (fixed (fun z => γ (.inl (.inr z))) p).map (·, t) := by
  induction p with
  | ret x =>
    show ran U W γ s (pure x) t = _
    rw [ran_pure]
    exact (PMF.pure_map (fun y : α => (y, t)) x).symm
  | draw q k ih =>
    show ran U W γ s ((sample q : Low P I _) >>= fun b => (k b).via _) t = _
    rw [ran_bind, ran_sample, PMF.bind_map]
    refine (congrArg q.bind (funext fun b => ih b)).trans ?_
    show _ = PMF.map _ (q.bind fun b => fixed _ (k b))
    rw [PMF.map_bind]
  | ask z k ih =>
    show ran U W γ s (side P I (.inr z) >>= fun r => (k r).via _) t = _
    rw [ran_bind, ran_side, PMF.pure_bind, ih]
    rfl
theorem bsim_call (J J' : Set (Handle P U)) (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') (c : BoxCall P U)
    (here : ∀ x p f, c = .commit a x p f → a ∉ J ∧ a ∈ J' ∧ x ∈ X) :
    BSim W γ s a X (fun b => (Veiled.lateHost J c b).via fun z => side P I (.inr z))
      (fun b => (Veiled.lateHost J' c b).via fun z => side P I (.inr z)) := fun t K L m F F' hb H => by
  simp only [ran_via, mean_map, Veiled.lateHost_eq]
  exact Veiled.backs_step (fun z => γ (.inl (.inr z))) _ same c here (fun y => F (y, m)) (fun y => F' (y, m))
    (fun r t' K' L' hb' => H r t' K' L' m hb') t K L hb
theorem BSim.congr {α : Type} {pL pR pL' pR' : Box P U → Low P I (α × Box P U)} (h : BSim W γ s a X pL pR)
    (eL : ∀ b, pL' b = pL b) (eR : ∀ b, pR' b = pR b) : BSim W γ s a X pL' pR' := by
  have e1 : pL' = pL := funext eL
  have e2 : pR' = pR := funext eR
  subst e1 e2; exact h
variable (a X) in
/-- Each commitment under `a` in the code is early in one world and late in the other, under a label in `X`. -/
def CommitsOk (J J' : Set (Handle P U)) {α : Type} : Steps.Boxed P I U α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, CommitsOk J J' (k b)
  | .ask (.inl c) k => (∀ x p f, c = .commit a x p f → a ∉ J ∧ a ∈ J' ∧ x ∈ X) ∧ ∀ r, CommitsOk J J' (k r)
  | .ask (.inr _) k => ∀ r, CommitsOk J J' (k r)
/-- **The code of the game on the box**, with `a` early on the left and late on the right. -/
theorem bsim_boxed {J J' : Set (Handle P U)} (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') {α : Type} (p : Steps.Boxed P I U α)
    (hp : CommitsOk a X J J' p) : BSim W γ s a X (boxed P I U J p) (boxed P I U J' p) := by
  induction p with
  | ret x => exact bsim_pure x
  | draw q k ih =>
    exact (bsim_bind (bsim_free (sample q)) fun z => ih z (hp z)).congr (fun b => rfl) fun b => rfl
  | ask x k ih =>
    rcases x with c | x
    · exact (bsim_bind (bsim_call J J' same c hp.1) fun z => ih z (hp.2 z)).congr (fun b => rfl) fun b => rfl
    · exact (bsim_bind (bsim_free (point P I x)) fun z => ih z (hp z)).congr (fun b => rfl) fun b => rfl

/-! ## The desk -/
/-- With the flag lost the verdict is lost, and stays so. -/
def ZeroLost {β : Type} (F : (β × Desk P I U) × Signers P → ℝ≥0∞) : Prop := ∀ y, y.1.2.flag = .lost → F y = 0
theorem flag_le {β : Type} {F : (β × Desk P I U) × Signers P → ℝ≥0∞} (F0 : ZeroLost F) {d d' : Desk P I U} (r : β) (m' : Signers P)
    (e : { d with flag := d'.flag } = d') (fl : d.flag = .lost ∨ d.flag = d'.flag) : F ((r, d), m') ≤ F ((r, d'), m') := by
  rcases fl with l | l
  · rw [F0 _ l]; exact zero_le
  · rw [← e, ← l]
theorem after_box (d : Desk P I U) (s' : Held P I) (t : Box P U) : (d.after s' t).b = t := by
  unfold Desk.after; rw [raise_box]
theorem flag_after (d : Desk P I U) (s' : Held P I) (t' : Box P U) {K' L'} (hb : Veiled.Backs X a t' K' L') (o : Option Pair) :
    (d.after s' (t'.back a o (K' o) (L' o))).flag = .lost ∨ (d.after s' (t'.back a o (K' o) (L' o))).flag = (d.after s' t').flag := by
  have hl : t'.lost → L' o := hb.2.2.1 o
  unfold Desk.after
  rw [raise_flag_eq, raise_flag_eq]
  split_ifs with h1 h2 h2
  · left; rfl
  · left; rfl
  · exact absurd ⟨h2.1, h2.2.imp_left hl⟩ h1
  · right; rfl
theorem after_back {β : Type} {F : (β × Desk P I U) × Signers P → ℝ≥0∞} (F0 : ZeroLost F) (d : Desk P I U) (s' : Held P I)
    (t' : Box P U) {K' L'} (hb : Veiled.Backs X a t' K' L') (r : β) (m' : Signers P) (o : Option Pair) :
    F ((r, d.after s' (t'.back a o (K' o) (L' o))), m') ≤ F ((r, { d.after s' t' with b := t'.back a o (K' o) (L' o) }), m') := by
  refine flag_le F0 r m' ?_ (flag_after d s' t' hb o)
  unfold Desk.after Desk.raise; split_ifs <;> rfl
theorem flag_raised {d₁ d₂ : Desk P I U} (h : d₁.flag = .lost ∨ d₁.flag = d₂.flag) (c : Prop) (f : Flag) :
    (d₁.raise c f).flag = .lost ∨ (d₁.raise c f).flag = (d₂.raise c f).flag := by
  rcases h with h | h
  · left; rw [raise_flag _ _ _ (by rw [h]; exact nofun), h]
  · right; rw [raise_flag_eq, raise_flag_eq, h]
theorem after_raise_back {β : Type} {F : (β × Desk P I U) × Signers P → ℝ≥0∞} (F0 : ZeroLost F) (d : Desk P I U) (s' : Held P I)
    (t' : Box P U) {K' L'} (hb : Veiled.Backs X a t' K' L') (c : Prop) (f : Flag) (r : β) (m' : Signers P) (o : Option Pair) :
    F ((r, (d.after s' (t'.back a o (K' o) (L' o))).raise c f), m') ≤
      F ((r, { (d.after s' t').raise c f with b := t'.back a o (K' o) (L' o) }), m') := by
  refine flag_le F0 r m' ?_ ?_
  · unfold Desk.after Desk.raise; split_ifs <;> rfl
  · exact flag_raised (flag_after d s' t' hb o) c f
/-- **The game's own code for a move.** -/
theorem dsim_plain {J J' : Set (Handle P U)} (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') (x : Move P I) (d : Desk P I U)
    (hc : CommitsOk a X J J' (Steps.boxHost P I U x d.s)) (m : Signers P) (F F' : (x.Reply × Desk P I U) × Signers P → ℝ≥0∞)
    (F0 : ZeroLost F) {K L} (hb : Veiled.Backs X a d.b K L)
    (H : ∀ r s' t' m' K' L', Veiled.Backs X a t' K' L' →
      mean (t'.secret a) (fun o => F ((r, { d.after s' t' with b := t'.back a o (K' o) (L' o) }), m')) ≤ F' ((r, d.after s' t'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (plain P I J x { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (plain P I J' x d) m) F' := by
  simp only [plain, ran_map, mean_map]
  refine bsim_boxed same _ hc d.b K L m (fun z => F ((z.1.1.1, d.after z.1.1.2 z.1.2), z.2))
    (fun z => F' ((z.1.1.1, d.after z.1.1.2 z.1.2), z.2)) hb fun r t' K' L' m' hb' => ?_
  exact (mean_mono _ fun o _ => after_back F0 d r.2 t' hb' r.1 m' o).trans (H r.1 r.2 t' m' K' L' hb')

/-! ## What a target reads -/
theorem known_back {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) {x : Label} (hx : x ∉ X) (d : Dig) (o : Option Pair)
    (pad : x.Pd P.b) : (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ (t.back a o (K o) (L o)).known ↔ ⟨x, d, pad⟩ ∈ t.known := by
  show _ ∈ K o ↔ _
  refine ⟨fun m => (hb.2.1 o _ m).resolve_right ?_, fun m => hb.1 o _ m⟩
  rintro ⟨x', d', body, p, f, w, hm, -, e⟩
  have ex : x = x' := congrArg Sigma.fst e
  exact hx (ex ▸ hb.2.2.2.2 _ hm)
theorem choose_of_eq {α : Type} {p q : α → Prop} (e : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) : hp.choose = hq.choose := by
  subst e; rfl
theorem padOf_eq {b b' : Box P U} {x : Label} {d : Dig}
    (h : ∀ pad, (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b.known ↔ ⟨x, d, pad⟩ ∈ b'.known) :
    padOf P I b x d = padOf P I b' x d := by
  have e : (fun pad : x.Pd P.b => (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b.known) =
      fun pad => ⟨x, d, pad⟩ ∈ b'.known := funext fun pad => propext (h pad)
  unfold padOf
  by_cases c : ∃ pad, (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b.known
  · have c' : ∃ pad, (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b'.known := e ▸ c
    rw [dif_pos c, dif_pos c', choose_of_eq e c c']
  · have c' : ¬ ∃ pad, (⟨x, d, pad⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b'.known := e ▸ c
    rw [dif_neg c, dif_neg c']
theorem padOf_back {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) {x : Label} (hx : x ∉ X) (d : Dig) (o : Option Pair) :
    padOf P I (t.back a o (K o) (L o)) x d = padOf P I t x d :=
  padOf_eq fun pad => known_back hb hx d o pad
theorem mapM_congr_mem {β γ : Type} {l : List β} {f g : β → Low P I γ} (h : ∀ y ∈ l, f y = g y) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mapM_cons]
    rw [h y List.mem_cons_self, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
theorem othersShare_back {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) (h : Dig) (S : List ℕ) (ds : List Dig)
    (g : Fin 128 → ZMod 512) (place : ℕ) (hx : ∀ y ∈ (S.zip ds).zipIdx, y.2 ≠ place → Label.share h y.1.1 ∉ X) (o : Option Pair) :
    othersShare P I (t.back a o (K o) (L o)) h S ds g place = othersShare P I t h S ds g place := by
  unfold othersShare
  congr 1
  refine mapM_congr_mem fun y hy => ?_
  split_ifs with c
  · rfl
  · rw [padOf_back hb (hx y hy c)]
theorem othersNonce_back {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) (kid : Dig) (S : List ℕ) (ds : List Dig)
    (g : Fin 128 → ZMod 512) (place : ℕ) (hx : ∀ y ∈ (S.zip ds).zipIdx, y.2 ≠ place → Label.nonce kid y.1.1 ∉ X) (o : Option Pair) :
    othersNonce P I (t.back a o (K o) (L o)) kid S ds g place = othersNonce P I t kid S ds g place := by
  unfold othersNonce
  congr 1
  refine mapM_congr_mem fun y hy => ?_
  split_ifs with c
  · rfl
  · rw [padOf_back hb (hx y hy c)]
/-- At another place than `i`, in a list without repeats, stands another number than `i`. -/
theorem zipIdx_place {S : List ℕ} {ds : List Dig} (nd : S.Nodup) {i : ℕ} {y : (ℕ × Dig) × ℕ} (hy : y ∈ (S.zip ds).zipIdx)
    (ne : y.2 ≠ S.idxOf i) : y.1.1 ≠ i := by
  intro e
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
  rw [List.getElem?_zipIdx] at hm
  rcases hz : (S.zip ds)[m]? with _ | z
  · rw [hz] at hm; cases hm
  rw [hz] at hm
  obtain rfl := (Option.some.inj hm)
  rw [List.getElem?_zip_eq_some] at hz
  apply ne
  rw [← e]
  show 0 + m = S.idxOf z.1
  rw [zero_add]
  exact ((List.Nodup.idxOf_getElem nd _ (List.getElem?_eq_some_iff.1 hz.1).1)).symm.trans (by
    rw [(List.getElem?_eq_some_iff.1 hz.1).2])

/-! ## With the code's outputs known -/
variable (W γ s a X) in
/-- `BSim` for the outputs of the right side that `Q` holds of. -/
def BSimQ {α : Type} (Q : α → Prop) (pL pR : Box P U → Low P I (α × Box P U)) : Prop :=
  ∀ (t : Box P U) K L (m : Signers P) (F F' : (α × Box P U) × Signers P → ℝ≥0∞), Veiled.Backs X a t K L →
    (∀ r (t' : Box P U) K' L' m', Q r → Veiled.Backs X a t' K' L' →
      mean (t'.secret a) (fun o => F ((r, t'.back a o (K' o) (L' o)), m')) ≤ F' ((r, t'), m')) →
    mean (t.secret a) (fun o => mean (ran U W γ s (pL (t.back a o (K o) (L o))) m) F) ≤ mean (ran U W γ s (pR t) m) F'
theorem bsimQ_bind {α β : Type} {Q : β → Prop} {pL pR : Box P U → Low P I (α × Box P U)} {qL qR : α → Box P U → Low P I (β × Box P U)}
    (hp : BSim W γ s a X pL pR) (hq : ∀ y, BSimQ W γ s a X Q (qL y) (qR y)) :
    BSimQ W γ s a X Q (fun b => pL b >>= fun z => qL z.1 z.2) (fun b => pR b >>= fun z => qR z.1 z.2) := fun t K L m F F' hb H => by
  simp only [ran_bind, mean_bind]
  exact hp t K L m _ _ hb fun r t' K' L' m' hb' => hq r t' K' L' m' F F' hb' H
theorem BSimQ.congr {α : Type} {Q : α → Prop} {pL pR pL' pR' : Box P U → Low P I (α × Box P U)} (h : BSimQ W γ s a X Q pL pR)
    (eL : ∀ b, pL' b = pL b) (eR : ∀ b, pR' b = pR b) : BSimQ W γ s a X Q pL' pR' := by
  have e1 : pL' = pL := funext eL
  have e2 : pR' = pR := funext eR
  subst e1 e2; exact h
theorem bsim_boxedQ {J J' : Set (Handle P U)} (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') {α : Type} {Q : α → Prop} (p : Steps.Boxed P I U α)
    (hq : Leaves Q p) (hp : CommitsOk a X J J' p) : BSimQ W γ s a X Q (boxed P I U J p) (boxed P I U J' p) := by
  induction p with
  | ret x =>
    intro t K L m F F' hb H
    show mean _ (fun o => mean (ran U W γ s (pure (x, t.back a o (K o) (L o))) m) F) ≤ mean (ran U W γ s (pure (x, t)) m) F'
    simp only [ran_pure, mean_pure]; exact H x t K L m hq hb
  | draw q k ih =>
    exact (bsimQ_bind (bsim_free (sample q)) fun z => ih z (hq z) (hp z)).congr (fun b => rfl) fun b => rfl
  | ask x k ih =>
    rcases x with c | x
    · exact (bsimQ_bind (bsim_call J J' same c hp.1) fun z => ih z (hq z) (hp.2 z)).congr (fun b => rfl) fun b => rfl
    · exact (bsimQ_bind (bsim_free (point P I x)) fun z => ih z (hq z) (hp z)).congr (fun b => rfl) fun b => rfl
theorem Mute.commitsOk {J J' : Set (Handle P U)} {α : Type} {p : Steps.Boxed P I U α} (hp : Mute p) : CommitsOk a X J J' p := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | x
    · refine ⟨fun x' p' f' e => ?_, fun r => ih r (hp.2 r)⟩
      have := hp.1; subst e; exact this.elim
    · exact fun r => ih r (hp r)
/-- The box after a target shows commitment `k` of run `ℓ` with opening `n`. -/
def shownBox (b : Box P U) (ℓ k : ℕ) (x : Label) (d : Dig) (pad : x.Pd P.b) (n : Seed) : Box P U :=
  ⟨b.used, (handle P U ℓ k).elim b.made fun h => update b.made h none, ⟨x, d, pad⟩ :: b.known, b.noted,
    update b.cells (x, n) (some (d, pad)), b.lost⟩
theorem showAs_eq (b : Box P U) (ℓ k : ℕ) (x : Label) (d : Dig) (pad : x.Pd P.b) :
    showAs P I b ℓ k x d pad = (fun n => (n, shownBox b ℓ k x d pad n)) <$> (sample (unif Seed) : Low P I Seed) := rfl
theorem shownBox_back (t : Box P U) {ℓ k : ℕ} (hk : handle P U ℓ k ≠ some a) (x : Label) (d : Dig) (pad : x.Pd P.b)
    (K : Option Pair → _) (L : Option Pair → Prop) (o : Option Pair) (n : Seed) :
    shownBox (t.back a o (K o) (L o)) ℓ k x d pad n = (shownBox t ℓ k x d pad n).back a o (⟨x, d, pad⟩ :: K o) (L o) := by
  unfold shownBox Veiled.Late.back
  congr 1
  cases e : handle P U ℓ k with
  | none => rfl
  | some h =>
    have ne : h ≠ a := fun c => hk (c ▸ e)
    simp only [Option.elim, update_of_ne (Ne.symm ne)]
    funext z
    by_cases h1 : z = a <;> by_cases h2 : z = h <;> simp [Function.update, h1, h2]
    all_goals first | exact fun c => (ne c.symm).elim | exact fun c => (ne c).elim
theorem backs_shown {t : Box P U} {K L} (hb : Veiled.Backs X a t K L) {ℓ k : ℕ} (hk : handle P U ℓ k ≠ some a) (x : Label)
    (d : Dig) (pad : x.Pd P.b) (n : Seed) : Veiled.Backs X a (shownBox t ℓ k x d pad n) (fun o => ⟨x, d, pad⟩ :: K o) L := by
  have hm : (shownBox t ℓ k x d pad n).made a = t.made a := by
    unfold shownBox
    cases e : handle P U ℓ k with
    | none => rfl
    | some h => exact update_of_ne (fun c : a = h => hk (by rw [e, c])) ..
  obtain ⟨hK, hX, hL, hU, hM⟩ := hb
  refine ⟨fun o y hy => ?_, fun o y hy => ?_, hL, fun c => hU (hm ▸ c), fun m e => hM m (hm ▸ e)⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hK o y hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact .inl List.mem_cons_self
    · rw [hm]; exact (hX o y hy).imp_left (List.mem_cons_of_mem _)
end Nilas.U
