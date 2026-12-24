import OutsideTables.Proof.Wire.Ends.Inv
import OutsideTables.Proof.Wire.Ends.Real.Tools
import OutsideTables.Proof.Wire.Grid

/-! # Messages and tests under fixed tables -/
noncomputable section
namespace OutsideTables.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Fp Row)
variable {p : Profile} {R : Rings p} {α β : Type}

section Fixed
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z)
theorem fixed_via {h : (x : Z') → Prog Z V (V' x)} {f : (x : Z') → V' x} (e : ∀ x, fixed g (h x) = .pure (f x)) (c : Prog Z' V' α) :
    fixed g (c.via h) = fixed f c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (fixed_bind ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each, fixed_bind, Ladder.each_succ']; simp only [fixed_bind, ih, fixed_pure]; rfl
theorem each_pure {n : ℕ} (v : Fin n → α) : each n (fun i => PMF.pure (v i)) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => rw [Ladder.each_succ', PMF.pure_bind, ih fun i => v i.succ, PMF.pure_map]; exact congrArg _ (Fin.cons_self_tail v)
theorem fixed_ite (c : Prop) [Decidable c] (a b : Prog Z V α) : fixed g (if c then a else b) = if c then fixed g a else fixed g b := apply_ite ..
theorem pure_ite (c : Prop) [Decidable c] (a b : α) : (if c then PMF.pure a else PMF.pure b) = PMF.pure (if c then a else b) := (apply_ite ..).symm
end Fixed

abbrev Tables (R : Rings p) := (z : Table R) → z.Val
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type}
/-- Fixed answers beside the tables `t`. -/
def beside' (f : (x : Q) → A x) (t : Tables R) : (x : Q ⊕ Table R) → Two A Table.Val x | .inl x => f x | .inr z => t z
variable (g : (z : U R) → UV R z)
/-- The tables among the fixed oracles. -/
def tv : Tables R
  | .oracle z => g (.inr (.inr (.oracle z))) | .mac b a j s => g (.inr (.inr (.mac b a j s))) | .rows z => g (.inr (.inl (.inr (.rows z))))
  | .parts a => g (.inr (.inl (.inr (.parts a)))) | .seeds n => g (.inr (.inl (.inr (.seeds n)))) | .makers a => g (.inr (.inl (.inr (.makers a))))
  | .pads l => g (.inr (.inl (.inr (.pads l)))) | .locks => g (.inr (.inl (.inr .locks))) | .guards κ => g (.inr (.inl (.inr (.guards κ))))
theorem fixed_tables (c : With R Bytes (fun _ => Out) α) : fixed g (tables c) = fixed (beside' (hashOf g) (tv g)) c :=
  fixed_via g (by rintro (z | z); exacts [rfl, by cases z <;> rfl]) c
theorem fixed_cells (c : Work R α) : fixed g (cells c) = fixed (fun z => g (.inr z)) c := fixed_via g (fun _ => rfl) c
theorem fixed_lift (c : With R Empty (fun _ => Unit) α) : fixed (fun z => g (.inr z)) (lift c) = fixed (beside' (fun _ => ()) (tv g)) c :=
  fixed_via _ (by rintro (z | z); exacts [z.elim, by cases z <;> rfl]) c

variable (f : (x : Q) → A x) (t : Tables R) (C C' : Finset p.Helper) (Cs : Finset p.Holder)
theorem fixed_look (z : Table R) : fixed (beside' f t) (look z) = .pure (t z) := .trans rfl rfl
/-- The message of a signer. -/
def sendOf (j : p.Holder) (l : Label R) : PMF l.Msg := fixed (beside' (fun _ : Empty => ()) t) (send C Cs j l)
theorem fixed_send (j l) : fixed (beside' f t) (send C Cs j l) = sendOf t C Cs j l := by
  simp only [sendOf, send, fixed_bind, fixed_each, fixed_pure]; rfl
def giftOf (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper) (S : Finset p.Holder) (n : Name) (y : Pair) : PMF (Gift R × (Bool → Word)) := fixed (beside' (fun _ : Empty => ()) t) (gift C Cs m ν M a S n y)
theorem fixed_gift (m : Mine R) (ν M a S n y) : fixed (beside' f t) (gift C Cs m ν M a S n y) = giftOf t C Cs m ν M a S n y := by
  simp only [giftOf, gift, fixed_bind, fixed_ite, fixed_pure]; rfl
/-- The hand-off beyond the values for attempts. -/
def restOf (m : Mine R) (ν : Named R) (a : p.Helper) (b : Name) (x : Order p) (v : Fin p.most → Gift R × (Bool → Word)) : PMF (Handed R) :=
  (each p.most fun i => if R.κ * i < x.kits then (PMF.pure (t (.rows (.kits b i)))).map (m.rows x.kits (.kits b i) a (x.signers \ Cs)) else .pure 0).bind fun k =>
    (each p.most fun i => if i < x.coins then fixed (beside' (fun _ : Empty => ()) t) (sealing Cs ν a x.signers (nameOf b i)) else .pure 0).bind fun c =>
      let s := own (fun i _ => beyond (v · |>.2) i, fun i _ => beyond c i) b x a
      (each p.N fun j => if j ∈ x.signers \ Cs then PMF.pure (t (.mac b a j s)) else PMF.pure 0).bind fun macs : p.Holder → Word => .pure ⟨(v · |>.1), k, s, macs⟩
def handOf (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper) (b : Name) (x : Order p) (noise : Name → PMF Pair) : PMF (Handed R) :=
  (each p.most fun i => if i < x.attempts then (noise (nameOf b i)).bind (giftOf t C Cs m ν M a x.signers (nameOf b i)) else .pure 0).bind
    (restOf t Cs m ν a b x)
theorem fixed_hand (m : Mine R) (ν M a noise b x) : fixed (beside' f t) (hand C Cs m ν M a noise b x) = handOf t C Cs m ν M a b x noise := by
  unfold handOf restOf
  simp only [hand, sealing, fixed_bind, fixed_each, fixed_ite, fixed_pure, fixed_map, fixed_sample, fixed_gift]
  rfl
/-- The points of a helper, from the values. -/
def pointsOf (v : R.L × R.K → (Name → GuardP R × Guard2 R) → Mine R) (ν : Named R) (b : Name) (a : p.Helper) : Mine R :=
  (v (t .locks) fun n => beyond (fun i : Fin p.most => t (.guards (nameOf b i))) n.unpair.2).fill C' ν.slot ν.points a
theorem fixed_points (key V ν b a) : fixed (beside' f t) (points C' key V ν b a) = .pure (pointsOf t C' (truth key V) ν b a) := by
  simp only [points, fixed_bind, fixed_each, fixed_pure]
  exact (PMF.pure_bind ..).trans ((congrArg (PMF.bind · _) (each_pure fun i : Fin p.most => t (.guards (nameOf b i)))).trans (PMF.pure_bind ..))
theorem fixed_board_points (B : Board R) (b a) :
    fixed (fun z => g (.inr z)) (B.points C' b a) = .pure (pointsOf (tv g) C' (B.values b) (B.desk.naming b) b a) := by
  have e (z : Table R) (h : tv g z = g (.inr (.inl (.inr z)))) : fixed (fun z => g (.inr z)) (tab z) = .pure (tv g z) := by rw [h]; rfl
  simp only [Board.points, fixed_bind, fixed_each, e .locks rfl, fun κ => e (.guards κ) rfl, fixed_pure, each_pure, PMF.pure_bind]; rfl
theorem fixed_enrol (m : Mine R) (a S) : fixed (beside' f t) (enrol Cs m a S) = .pure (m.rows 0 (.enrol S) a (S \ Cs) (t (.rows (.enrol S)))) := by
  rw [enrol, fixed_map]; exact PMF.pure_map ..

/-! ## What the rows read -/
variable {t C C' Cs} {m m' : Mine R}
theorem rows_congr {kits z} (k : m.toKeyPart = m'.toKeyPart) (u : ∀ n, z = .attempt n → m.second n = m'.second n)
    (w : ∀ b i s, z = .kits b i → s < kits → m.wiresP (nameOf b s) = m'.wiresP (nameOf b s) ∧ m.wires2 (nameOf b s) = m'.wires2 (nameOf b s) ∧
      m.bit (nameOf b s) = m'.bit (nameOf b s)) : m.rows kits z = m'.rows kits z := by
  have : m.vectors kits z = m'.vectors kits z := by
    have k₁ : m.s₁ = m'.s₁ := congrArg KeyPart.s₁ k
    have k₂ : m.gram = m'.gram := congrArg KeyPart.gram k
    have k₃ : m.lock = m'.lock := congrArg KeyPart.lock k
    funext c s
    cases z with
    | enrol S => simp only [Mine.vectors, k₁, k₂, k₃]
    | attempt n => simp only [Mine.vectors, k₁, k₂, k₃, u n rfl]
    | kits b i =>
      by_cases h : R.κ * i + s < kits
      · obtain ⟨w₁, w₂, w₃⟩ := w b i _ rfl h
        simp only [Mine.vectors, k₁, k₂, k₃, w₁, w₂, w₃]
      · simp only [Mine.vectors, k₁, k₂, k₃, if_neg h]
  funext a S r c
  simp only [Mine.rows, Mine.packed, this]
theorem hand_congr {ν M a b} {x : Order p} {noise noise'} (k : m.toKeyPart = m'.toKeyPart) (u : ∀ i < x.attempts, m.second (nameOf b i) = m'.second (nameOf b i))
    (w : ∀ s < x.kits, m.wiresP (nameOf b s) = m'.wiresP (nameOf b s) ∧ m.wires2 (nameOf b s) = m'.wires2 (nameOf b s) ∧
      m.bit (nameOf b s) = m'.bit (nameOf b s)) (y : ∀ i < x.attempts, noise (nameOf b i) = noise' (nameOf b i)) :
    handOf t C Cs m ν M a b x noise = handOf t C Cs m' ν M a b x noise' := by
  unfold handOf
  congr 1
  · refine congrArg _ (funext fun i => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
    rw [y i h]
    refine congrArg _ (funext fun v => ?_)
    simp only [giftOf, gift, rows_congr (kits := 0) (z := .attempt (nameOf b i)) k (by rintro _ ⟨⟩; exact u i h) nofun]
  · funext v
    simp only [restOf, fun i : ℕ => rows_congr (kits := x.kits) (z := .kits b i) k nofun (by rintro _ _ s ⟨⟩ h; exact w s h)]
/-- The noise of one attempt may be drawn first. -/
theorem hand_first {ν M a b} {x : Order p} (fit : x.attempts ≤ p.most) (noise) {i} (h : i < x.attempts) :
    handOf t C Cs m ν M a b x noise = (noise (nameOf b i)).bind fun z => handOf t C Cs m ν M a b x (update noise (nameOf b i) (pure z)) := by
  unfold handOf
  rw [each_first _ ⟨i, h.trans_le fit⟩ _ _ (if_pos h), PMF.bind_bind]
  refine congrArg _ (funext fun z => congrArg (PMF.bind · _) (congrArg _ (funext fun k => ?_)))
  by_cases e : k = ⟨i, h.trans_le fit⟩
  · subst e; rw [update_self, if_pos h, update_self]; exact (PMF.pure_bind ..).symm
  · rw [update_of_ne e, update_of_ne fun u => e (Fin.ext (Nat.pair_eq_pair.1 u).2)]

/-! ## Shares and noise -/
theorem share_eq {H σ F W : Type} [CommRing F] [CommRing W] {n : ℕ} (G : Grid H σ F) (pr : F →+ W) (s : σ) (B : Finset H) (w : F) (k : ℕ)
    (x : Fin n → ℤ) (y : H → Fin n → F) (a : H) (i : Fin n) : pr (w * G.pts.phi (G.slots.x s) B (G.pts.x a)) * k * x i + pr (w * k * G.fill s B 0 y a i) =
      pr (w * k * G.fill s B (fun i => (x i : F)) y a i) := by
  have : w * k * G.fill s B (fun i => (x i : F)) y a i = ((k : ℤ) * x i) • (w * G.pts.phi (G.slots.x s) B (G.pts.x a)) + w * k * G.fill s B 0 y a i := by
    simp only [Grid.fill, Points.fill, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zsmul_eq_mul]
    push_cast; ring
  rw [this, map_add, map_zsmul, zsmul_eq_mul]; push_cast; ring
theorem noise_eq (key V lock gs) (ν : Named R) (n a) :
    ((truth key V lock gs).fill C' ν.slot ν.points a).noise ν n a = (ν.split C' n).noise n (V.items.nonces n).x a := by
  simp only [Mine.noise, MoulinTables.Split.noise, Named.split, Mine.share₁, Mine.share₂, Mine.fill, truth]
  congr 1 <;> funext i
  · rw [← share_eq R.grid₁ R.pr₁]; rfl
  · rw [← share_eq R.grid₂ R.pr₂]; rfl

end OutsideTables.Wire.Ends.Real
