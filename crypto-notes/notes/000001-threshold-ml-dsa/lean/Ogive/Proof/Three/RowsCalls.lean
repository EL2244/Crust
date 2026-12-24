import Ogive.Proof.Three.BaseLaw
/-! # Only the tables of a Score read the stage streams of hidden groups -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type}

/-- The cells of stage streams. -/
def StageCell : Cell Γ → Prop | .str _ _ (.stage _) => True | _ => False
/-- The call is not at the stage stream of a hidden group. -/
def Unstaged : Ora .three Γ → Prop | .inr (.inl (.stream _ _ G (.stage _))) => Γ.u ∈ G | _ => True
def Calm : Sec Γ → Prop | .look z => Unstaged z | .cell _ => False | _ => True
theorem calm_run {p : Three.Code Γ α} (h : Only Unstaged p) : Within Calm (run p) := within_via h.within fun _ u => within_call u
theorem calm_open (p : Three.Code Γ α) : Within Calm (open' p) := within_via (within_all p fun _ => trivial) fun _ _ => within_call trivial
theorem un_nonce {pid S g t j} : Streams (Γ := Γ) Unstaged pid S g (.nonce t j) := ⟨trivial, fun _ => trivial⟩
theorem un_noise {pid S g t j} : Streams (Γ := Γ) Unstaged pid S g (.noise t j) := ⟨trivial, fun _ => trivial⟩
theorem un_half {pid S g d i} : Streams (Γ := Γ) Unstaged pid S g (.half d i) := ⟨trivial, fun _ => trivial⟩
theorem un_cover {pid S g d} : Streams (Γ := Γ) Unstaged pid S g (.cover d) := ⟨trivial, fun _ => trivial⟩
theorem un_veil {pid S g d a b} : Streams (Γ := Γ) Unstaged pid S g (.veil d a b) := ⟨trivial, fun _ => trivial⟩
theorem un_stage {pid S g d} (h : ¬ Hidden S g) : Streams (Γ := Γ) Unstaged pid S g (.stage d) := ⟨trivial, fun _ => not_not.1 h⟩
theorem un_kits {pid} : Kitted (Γ := Γ) Unstaged pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
def isScore : Op Γ → Prop | .score .. => True | _ => False
section
variable {v : Way} (hd : v.direct = false) {A : Mat} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {pid : Hash}
include hd
theorem calm_drawnOf {S t j g} : Within Calm (drawnOf (Γ := Γ) v A S pid t j g) := by
  rw [drawnOf, if_neg (by simp [hd])]; exact calm_run (only_drawn un_nonce un_noise)
theorem calm_nonceOf {S t j g} : Within Calm (nonceOf (Γ := Γ) v A S pid t j g) := by
  rw [nonceOf, if_neg (by simp [hd])]; exact within_map _ (calm_run (only_nonce un_nonce))
theorem calm_commit {a K} : Within Calm (commit v A β e i P pid a K) :=
  have k (x : Hash × Pads Γ) := within_elim (U := Calm) (o := padsOf K x.2) (within_pure _) fun _ _ => within_bind (within_each fun _ => within_each fun _ =>
    within_ite (fun _ => calm_drawnOf hd) fun _ => within_pure _) fun _ => within_pure _
  within_ite (fun _ => within_bind (within_sample _) k) fun _ => within_bind (within_call trivial) k
theorem calm_list {s t pk r places} : Within Calm (list v A β e i P s t pk r places) := by
  simp only [list, hd, Bool.false_eq_true, if_false]
  refine within_bind (calm_open _) fun _ => within_ite (fun _ => within_ite (fun _ => within_bind (within_call trivial) fun _ => ?_) fun _ => ?_) fun _ => within_pure _
  all_goals exact within_map _ (calm_run (only_own fun _ _ => only_halfOf un_half))
theorem calm_lastRelease {r x₀ d₁ x c pb lb noted y} : Within Calm (lastRelease v A β i P pid r x₀ d₁ x c pb lb noted y) :=
  within_bind (calm_run (only_lastKeys fun _ => trivial)) fun _ => within_bind (calm_run (only_seals (fun _ => trivial) fun _ _ _ => un_cover)) fun _ =>
    within_bind (within_each fun _ => within_ite (fun _ => calm_nonceOf hd) fun _ => within_pure _) fun _ => within_bind (within_bind
      (within_each fun _ => within_ite (fun _ => within_pure _) fun _ => calm_run (only_map _ (only_nonce un_nonce))) fun _ => within_ite
        (fun _ => within_bind (calm_run (only_bind (only_F trivial) fun _ => only_H trivial)) fun _ => within_pure _) fun _ => within_bind (within_sample _) fun _ => within_pure _)
      fun _ => within_bind (calm_run (only_H trivial)) fun _ => within_bind (within_call trivial) fun _ => within_pure _
theorem calm_release (hn : v.named = false) (hk : v.keys = true) {r x₀ d₁ l n told} : Within Calm (release v A β e i P r x₀ d₁ l n told) := by
  refine within_bind (calm_run (only_H trivial)) fun _ => within_ite (fun h => by simp [hn] at h) fun _ => within_elim (within_pure _) fun _ _ =>
    within_bind (calm_run (only_toldOf un_kits)) fun _ => within_bind (calm_run (only_bind (only_H trivial) fun _ => only_H trivial)) fun _ =>
      within_ite (fun _ => within_map _ (within_ite (fun _ => ?_) fun h => (h hk).elim)) fun _ => within_pure _
  exact within_bind (within_sample _) fun _ => @within_ite _ _ _ _ _ (_) _ _ (fun _ => calm_lastRelease hd) fun _ => within_pure _
omit hd in
theorem calm_open' (hs : v.strings = false) {a K cm sum} : Within Calm («open» v A β e i P pid a K cm sum) :=
  within_ite (fun _ => within_bind (within_map _ (within_each fun _ => within_call trivial)) fun _ => within_bind (calm_run (only_H trivial)) fun _ =>
    within_ite (fun _ => within_bind (within_call trivial) fun _ => within_ite (fun _ => within_map _ (within_ite (fun h => by simp [hs] at h) fun _ =>
      within_bind (within_call trivial) fun _ => within_pure _)) fun _ => within_pure _) fun _ => within_pure _) fun _ => within_pure _
set_option maxRecDepth 4000 in
theorem calm_step (hs : v.strings = false) (hn : v.named = false) (hk : v.keys = true) (a x₀) (x : Op Γ) (β e) (hx : ¬ isScore x) :
    Within Calm (step v a x₀ x β e) := by
  cases x with
  | ora z => exact within_map _ (calm_open _)
  | deal => trivial
  | toss => exact within_map _ (within_call trivial)
  | commit => exact within_elim trivial fun _ _ => calm_commit hd
  | «open» => exact within_elim trivial fun _ _ => calm_open' hs
  | take =>
    simp only [step]; split
    · unfold take
      exact within_bind (within_each fun _ => calm_open _) fun _ => within_elim (within_pure _) fun _ _ => within_ite (fun _ => within_pure _) fun _ => within_pure _
    · trivial
  | name => exact within_map _ (within_elim trivial fun _ _ => calm_open _)
  | list => simp only [step]; split; exacts [calm_list hd, trivial]
  | coin => exact within_elim trivial fun _ _ => within_ite (fun _ => within_map _ (calm_run (only_own fun _ _ => only_halves fun _ => un_half))) fun _ =>
      within_bind (within_call trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
  | score => exact (hx trivial).elim
  | release => simp only [step]; split; exacts [calm_release hd hn hk, trivial]
  | shows => exact within_elim trivial fun _ _ => within_ite (fun _ => trivial) fun _ => within_bind (within_call trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
end
theorem calm_verdict (v : Way) (a x₀ o) (β : Books Γ) (e) : Within Calm (verdict v a x₀ o β e) :=
  within_ite (fun _ => trivial) fun _ => within_ite (fun _ => trivial) fun _ => within_elim trivial fun _ _ => calm_open _
variable {A : Mat} {w : Written Γ}
theorem off_pub (z : Ora .three Γ) : Only (¬ StageCell ·) (pub w z) := by
  rcases z with y | x | x
  exacts [only_call id, only_elim (only_call id) fun _ _ => trivial, only_call id]
theorem off_look {z : Ora .three Γ} (h : Unstaged z) : Only (¬ StageCell ·) (look .late A w z) := by
  unfold look; split
  · rename_i x
    exact only_ite (fun _ => off_pub _) fun n => by rw [hidden_late]; exact only_call (by cases x <;> first | exact id | exact fun _ => n h)
  · exact only_ite (fun _ => only_call id) fun _ => trivial
  · exact off_pub _
theorem off_low {p : Three.Code Γ α} (h : Only Unstaged p) : Only (¬ StageCell ·) (low .late A w p) := only_via h fun _ => off_look
theorem off_sec (c : Sec Γ) (w) (h : Calm c) : Within (¬ StageCell ·) (serveSec .late A c w) := by
  have free {z : Cell Γ} (a : ¬ StageCell z) : Only (¬ StageCell ·) (cell z) := only_call a
  have wr {l : L Γ (Entries Γ)} (o : Only (¬ StageCell ·) l) : Only (¬ StageCell ·) (writes .late w l) := only_ite (fun _ => trivial) fun _ => only_map _ o
  have ga {n} {l : Fin n → L Γ (Entries Γ)} (o : ∀ i, Only (¬ StageCell ·) (l i)) : Only (¬ StageCell ·) (gather l) := only_map _ (only_each o)
  refine Only.within ?_
  cases c with
  | look z => exact only_map _ (off_look h)
  | pub z => exact only_map _ (off_pub _)
  | toss => exact only_bind (free id) fun _ => only_map _ (wr (ga fun _ => ga fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (free id) fun _ => only_bind (free id) fun _ => only_bind (free id) fun _ => trivial))
  | cmt => exact only_map _ (only_ite (fun e => by cases e) fun _ => free id)
  | gated => exact only_map _ (off_low (only_gated trivial (fun _ => trivial) fun _ _ => trivial))
  | reveal => exact only_map _ (wr (ga fun _ => only_ite (fun _ => trivial) fun _ => only_bind (off_low (only_sdOf trivial fun _ => trivial)) fun _ =>
      only_bind (free id) fun _ => trivial))
  | opening => exact only_map _ (wr (only_bind (off_low (only_each fun _ => only_halves fun _ => un_half)) fun _ => ga fun _ => only_bind (free id) fun _ => trivial))
  | coin => exact only_map _ (only_ite (fun e => by cases e) fun _ => trivial)
  | mask => exact only_map _ (only_ite (fun e => by cases e) fun _ => free id)
  | unmask => exact only_bind (off_low (only_each fun _ => only_sealOf fun _ => trivial)) fun _ => only_map _ (wr (only_mapM fun _ _ => only_bind (free id) fun _ => trivial))
  | blind => exact only_map _ (only_ite (fun e => by cases e) fun _ => free id)
  | guess => exact only_map _ (only_ite (fun e => by cases e) fun _ => trivial)
  | note => trivial
  | cell z => exact h.elim
  | write => trivial

/-! ## The stage streams of one digest, as one cell -/
/-- The stage streams of all groups. -/
abbrev Bundle (Γ : Setting) := Finset Γ.Party → Masks Γ
instance : Fintype (Masks Γ) := inferInstance
instance : Fintype (Bundle Γ) := @Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _
/-- The table g, with the stage streams from x. -/
def mixed (g : Table Γ) (x : Hash × Hash → Bundle Γ) : Table Γ | .str pid G (.stage d) => x (pid, d) G | z => g z
theorem mixed_off (g : Table Γ) (x) {z : Cell Γ} (h : ¬ StageCell z) : mixed g x z = g z := by
  unfold mixed; split; exacts [(h trivial).elim, rfl]
theorem seen_mixed (g : Table Γ) (x) {p : Three.Code Γ α} (h : Only Unstaged p) : Hop.eval (seen .late A (mixed g x) w) p = Hop.eval (seen .late A g w) p :=
  h.eval_congr fun _ u => (off_look u).eval_congr fun _ => mixed_off g x
theorem seenPub_mixed (g : Table Γ) (x) : seenPub (mixed g x) w = seenPub g w := funext fun z => (off_pub z).eval_congr fun _ => mixed_off g x
theorem host_off (x : Op Γ) (s : All Γ) (hx : ¬ isScore x) : Within (¬ StageCell ·) (host keyed x s) :=
  within_map _ (within_serve (U := Calm) (within_ite (fun _ => within_pure _) fun _ => within_ite (fun _ => calm_step rfl rfl rfl rfl _ _ x _ _ hx) fun _ => within_pure _)
    (fun c w h => off_sec c w h) _)
theorem final_off (o) (s : All Γ) : Within (¬ StageCell ·) (final keyed o s) := within_map _ (within_serve (calm_verdict ..) (fun c w h => off_sec c w h) _)
theorem step_same (v : Way) (hn : v.named = false) (a x₀) (x : Op Γ) (β e) (hx : ¬ isScore x) : step { v with tables := true } a x₀ x β e = step v a x₀ x β e := by
  cases x with
  | score => exact (hx trivial).elim
  | release => simp only [step, release, hn, Bool.false_eq_true, if_false, releaseByDigest, onLabel, lastRelease, nonceOf]
  | list =>
    have e {A P pid s t d mu} : ∀ l k b, verdicts (Γ := Γ) { v with tables := true } A P pid s t d mu l k b = verdicts v A P pid s t d mu l k b := by
      intro l; induction l with
      | nil => intros; rfl
      | cons x l ih => intro k b; simp only [verdicts, ih]; rfl
    simp only [step, list, e]
  | commit => simp only [step, commit, drawnOf]
  | «open» =>
    have e {A β P pid a K cm sum} : complete (Γ := Γ) { v with tables := true } A β P pid a K cm sum = complete v A β P pid a K cm sum := rfl
    simp only [step, «open», e]
  | _ => rfl
theorem host_same (x : Op Γ) (s : All Γ) (hx : ¬ isScore x) : host tabled x s = host keyed x s := by
  unfold host answer; rw [tabled, step_same keyed rfl _ _ x _ _ hx]
abbrev Dug := Empty ⊕ Hash × Hash
abbrev Dug.Ans (Γ : Setting) : Dug → Type := Two Nothing fun _ => Bundle Γ
/-- Stage streams read the cell of their digest, and all other cells read g. -/
def route (g : Table Γ) : (z : Cell Γ) → Prog Dug (Dug.Ans Γ) z.Ans
  | .str pid G (.stage d) => .ask (.inr (pid, d)) fun x => .ret (x G)
  | z => pure (g z)
theorem fixed_route (g : Table Γ) (G : (z : Dug) → Dug.Ans Γ z) (p : L Γ α) : fixed G (p.via (route g)) = fixed (mixed g fun y => G (.inr y)) p := by
  rw [fixed_via G (r := route g) fun z => by unfold route; split; exacts [fun _ => trivial, trivial]]
  congr 1; funext z; unfold route mixed; split <;> rfl
def evenly (Γ : Setting) : (z : Dug) → PMF (Dug.Ans Γ z) := Common.laws (fun e : Empty => e.elim) fun _ => unif _
set_option maxRecDepth 4000 in
theorem lazy_route (g : Table Γ) (p : L Γ α) : lazy (Cell.law true) (p.via (fixOff StageCell g)) (fun _ => none) = lazy (evenly Γ) (p.via (route g)) fun _ => none := by
  let Y : Empty ⊕ (_ : Hash × Hash) × Finset Γ.Party → Type := Two Nothing fun _ => Masks Γ
  let r : (z : Cell Γ) → Prog _ Y z.Ans | .str pid G (.stage d) => call (R := Y) (.inr ⟨(pid, d), G⟩) | z => pure (g z)
  let e : Empty ⊕ (_ : Hash × Hash) × Finset Γ.Party → Cell Γ | .inl e => e.elim | .inr c => .str c.1.1 c.2 (.stage c.1.2)
  let m : (z : _) → (e z).Ans → Y z | .inl e => e.elim | .inr _ => id
  have one := Hop.tables.1 _ _ α Y Cell.Ans (Common.laws (fun e : Empty => e.elim) fun _ => unif _) (Cell.law true) e m (p.via r)
    (by rintro (a | ⟨⟨a, b⟩, c⟩) (a' | ⟨⟨a', b'⟩, c'⟩) h; exacts [a.elim, a.elim, a'.elim, by cases h; rfl]) (by rintro (a | c); exacts [a.elim, PMF.map_id _])
  have two := Hop.tables.2.1 Empty (Hash × Hash) α Nothing (fun e => e.elim) (fun _ => Finset Γ.Party) (fun _ _ => Masks Γ) (p.via r)
  rw [Common.via_via] at one two
  refine Eq.trans (congrArg (fun k => lazy _ (p.via k) _) (funext fun z => ?_))
    (one.trans (two.symm.trans (congrArg (fun k => lazy (evenly Γ) (p.via k) _) (funext fun z => ?_))))
  · unfold fixOff r; split
    · rename_i h; cases z <;> first | exact h.elim | (rename_i x; cases x <;> first | exact h.elim | rfl)
    · rename_i h; cases z <;> first | rfl | (rename_i x; cases x <;> first | rfl | exact (h trivial).elim)
  · cases z <;> first | rfl | (rename_i x; cases x <;> rfl)
end Ogive.Three.Proof.RowsStep
