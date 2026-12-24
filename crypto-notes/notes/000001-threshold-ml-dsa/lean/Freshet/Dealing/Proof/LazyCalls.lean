import Freshet.Dealing.Proof.Salt
/-! # Calls that the lazy game makes at one point

`SaltFree`: the traced lazy run never calls the salt of a link between two honest parties. The lazy game reads salts only
toward a corrupt receiver (an honest dealer's roots at the deal) or from a corrupt dealer (a party's check of its
submission), and the host refuses the adversary's calls at honest links. The proof follows each step of the lazy game:
first the honest process's steps of the preparation's game (`act_c0`), then the lazy game's own draws, then its host. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
variable {G : Setting}

/-- The mark of one point. -/
abbrev at1 (z : Point G) : Point G → Bool := fun y => decide (y = z)

theorem c0_read {z y : Point G} (h : y ≠ z) : (read y).Calls (at1 z) 0 := Prog.Calls.call_zero (by simp [at1, h]) 0
theorem c0_bind {z : Point G} {α β : Type} {p : O G α} {f : α → O G β} (hp : p.Calls (at1 z) 0)
    (hf : ∀ a, (f a).Calls (at1 z) 0) : (p >>= f).Calls (at1 z) 0 := Prog.Calls.bind_le hp hf le_rfl
theorem c0_each {z : Point G} {α : Type} {n : ℕ} {f : Fin n → O G α} (hf : ∀ i, (f i).Calls (at1 z) 0) :
    (Common.each n f).Calls (at1 z) 0 := (Prog.Calls.each hf).mono (by simp)
theorem c0_digest {z : Point G} (hz : ∀ x, Point.h x ≠ z) (pk : PK) (m : Bytes) :
    (Common.digest (fun x => read (Point.h x)) pk m).Calls (at1 z) 0 :=
  (Prog.Calls.digest (k := 0) (fun x => c0_read (hz x)) pk m).mono (by simp)
theorem c0_challengeOf {z : Point G} (hz : ∀ x, Point.h x ≠ z) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (Common.challengeOf (fun x => read (Point.h x)) mu w1).Calls (at1 z) 0 :=
  (Prog.Calls.challengeOf (k := 0) (fun x => c0_read (hz x)) mu w1).mono (by simp)

set_option maxRecDepth 20000 in
theorem act_c0 (κ0 : Fin G.U) (i0 l0 : Party G) (hi0 : i0 ∉ G.C) (s : State G) (κ : Fin G.U) (l : Party G)
    (a : Rho × Mat) (x : Ask G) (hx1 : x ≠ .deal) (hx2 : x ≠ .spares) (hx3 : ∀ i, x = .take i → i ∈ G.C) :
    (act s κ l a x).Calls (at1 (Point.salt κ0 i0 l0)) 0 := by
  cases x with
  | deal => exact absurd rfl hx1
  | spares => exact absurd rfl hx2
  | take i =>
    have hi := hx3 i rfl
    simp only [act]
    split
    · rename_i h; exact absurd hi h.1
    · exact Prog.Calls.pure _ _
  | give i =>
    simp only [act]
    split
    · split
      · rename_i sub _ hc
        refine c0_bind (c0_read (by intro h; cases h)) fun hd => ?_
        refine c0_bind (c0_read (by intro h; cases h)) fun w => ?_
        simp only [rootOf]
        refine c0_bind (c0_bind (c0_read ?_) fun salt => c0_read (by intro h; cases h)) fun rt => ?_
        · intro h; cases h; exact hi0 hc.1
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | echoDeal d =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | echoPlan π =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | openKeys =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | key k ops =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | openMasters =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | table entries =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | vouch k =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | columns j =>
    simp only [act]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | decode senders vals =>
    simp only [act]
    split
    · exact Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.pure _ _)
    · exact Prog.Calls.pure _ _
  | notarize v M =>
    simp only [act, ownRow]
    (repeat' (first | exact Prog.Calls.pure _ _ | (apply Prog.Calls.sample_bind; intro _) | (apply c0_read; intro h; cases h) | (apply c0_digest; intro x h; cases h) | (apply c0_challengeOf; intro x h; cases h) | (refine c0_bind ?_ (fun _ => ?_)) | (refine Prog.Calls.map ?_) | (refine c0_each (fun _ => ?_)) | split))
  | finalize v M φ listed chks =>
    simp only [act, ownRow]
    split
    · split
      · exact Prog.Calls.pure _ _
      · split
        · refine c0_bind (c0_read (by intro h; cases h)) fun dig => ?_
          refine c0_bind (c0_each fun j => c0_bind (c0_read (by intro h; cases h)) fun _ => Prog.Calls.pure _ _) fun ok => ?_
          split
          · refine c0_bind ?_ fun row => ?_
            · split
              · exact Prog.Calls.map (c0_read (by intro h; cases h))
              · exact Prog.Calls.pure _ _
            · split
              · refine c0_bind (c0_read (by intro h; cases h)) fun salt => ?_
                refine c0_bind (c0_digest (fun x h => by cases h) _ _) fun mu => ?_
                refine c0_bind (c0_challengeOf (fun x h => by cases h) _ _) fun cc => ?_
                refine c0_bind (c0_each fun j => c0_read (by intro h; cases h)) fun tags => ?_
                refine c0_bind (c0_read (by intro h; cases h)) fun check => ?_
                refine c0_bind (c0_read (by intro h; cases h)) fun pad => ?_
                exact Prog.Calls.pure _ _
              · exact Prog.Calls.pure _ _
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _


/-! ## Programs of the lazy game -/
/-- A program of the lazy game that makes no call at `z`, from any state. -/
def NZ (z : Point G) {α : Type} (m : LM G α) : Prop := ∀ st, (m.run st).Calls (at1 z) 0

section NZ
variable {z : Point G} {α β γ : Type}
theorem nz_pure (a : α) : NZ z (pure a : LM G α) := fun _ => Prog.Calls.pure _ _
theorem nz_bind {m : LM G α} {f : α → LM G β} (hm : NZ z m) (hf : ∀ a, NZ z (f a)) : NZ z (m >>= f) := fun st => by
  rw [StateT.run_bind]
  exact Prog.Calls.bind_le (hm st) (fun r => hf r.1 r.2) (le_refl _)
theorem nz_get : NZ z (get : LM G (LState G)) := fun _ => Prog.Calls.pure _ _
theorem nz_modify (f : LState G → LState G) : NZ z (modify f : LM G Unit) := fun _ => Prog.Calls.pure _ _
theorem nz_lift_sample (p : PMF α) : NZ z (StateT.lift (sample p) : LM G α) := fun st => by
  simp only [StateT.run_lift]; exact Prog.Calls.bind_le (b := 0) (Prog.Calls.sample _ 0) (fun _ => Prog.Calls.pure _ _) le_rfl
theorem nz_lWrite (y : Point G) (v : y.Ans) : NZ z (lWrite y v) := nz_modify _
theorem nz_ite {c : Prop} [Decidable c] {p q : LM G α} (hp : NZ z p) (hq : NZ z q) : NZ z (if c then p else q) := by
  split <;> assumption
theorem nz_forM (l : List γ) (f : γ → LM G PUnit) (hf : ∀ x, NZ z (f x)) : NZ z (l.forM f) := by
  induction l with
  | nil => exact nz_pure _
  | cons x l ih => exact nz_bind (hf x) fun _ => ih
theorem nz_foldlM (l : List γ) (f : β → γ → LM G β) (hf : ∀ b x, NZ z (f b x)) (init : β) :
    NZ z (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact nz_pure _
  | cons x l ih => exact nz_bind (hf init x) fun b => ih b
theorem nz_lRead {y : Point G} (hy : y ≠ z) : NZ z (lRead y) := fun st => by
  show (lRead y st).Calls _ 0
  unfold lRead
  split
  · split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.bind_le (b := 0) (Prog.Calls.sample _ 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  · exact Prog.Calls.map (c0_read hy)
end NZ

/-! ## The lazy game's own draws make no call at an honest link's salt -/
section Draws
variable (κ0 : Fin G.U) (i0 l0 : Party G) (hi0 : i0 ∉ G.C) (hl0 : l0 ∉ G.C)
include hi0 hl0
local notation "ẑ" => Point.salt κ0 i0 l0

omit hl0 in
theorem nz_dite {α : Type} {c : Prop} [Decidable c] {p : c → LM G α} {q : ¬ c → LM G α}
    (hp : ∀ h, NZ ẑ (p h)) (hq : ∀ h, NZ ẑ (q h)) : NZ ẑ (if h : c then p h else q h) := by
  split
  · exact hp _
  · exact hq _

theorem nz_hid (i : HidIdx G) : NZ ẑ (hid i) := fun st => by
  show (hid i st).Calls _ 0
  unfold hid
  split
  · exact Prog.Calls.pure _ _
  · refine Prog.Calls.map ?_
    cases i with
    | lot κ j a => exact c0_read (by intro h; cases h)
    | seed κ j a => exact c0_read (by intro h; cases h)
    | master κ j =>
      simp only [hidRead]; split
      · exact c0_read (by intro h; cases h)
      · exact Prog.Calls.pure _ _
    | rows κ j => exact c0_bind (c0_read (by intro h; cases h)) fun _ => Prog.Calls.pure _ _

theorem nz_ensureLot (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : NZ ẑ (ensureLot κ A i a) := by
  unfold ensureLot
  refine nz_bind nz_get fun st => ?_
  split
  · exact nz_bind (nz_hid κ0 i0 l0 hi0 hl0 _) fun y => nz_bind (nz_modify _) fun _ => nz_lWrite _ _
  · exact nz_pure _

theorem nz_ensureMaster (κ : Fin G.U) (A : Mat) (i : Party G) : NZ ẑ (ensureMaster κ A i) := by
  unfold ensureMaster
  refine nz_bind nz_get fun st => ?_
  split
  · refine nz_bind (nz_hid κ0 i0 l0 hi0 hl0 _) fun m => nz_bind (nz_modify _) fun _ => ?_
    refine nz_forM _ _ fun a => nz_ite (nz_pure _) ?_
    refine nz_bind (nz_ensureLot κ0 i0 l0 hi0 hl0 _ _ _ _) fun _ => nz_bind nz_get fun st => ?_
    split
    · exact nz_lWrite _ _
    · exact nz_pure _
  · exact nz_pure _

theorem nz_ensureRows (κ : Fin G.U) (i : Party G) : NZ ẑ (ensureRows κ i) := by
  unfold ensureRows
  refine nz_bind nz_get fun st => ?_
  split
  · exact nz_bind (nz_hid κ0 i0 l0 hi0 hl0 _) fun _ => nz_modify _
  · exact nz_pure _

theorem nz_ensureAllRows (κ : Fin G.U) : NZ ẑ (ensureAllRows κ) := by
  unfold ensureAllRows
  exact nz_forM _ _ fun i => nz_ite (nz_pure _) (nz_ensureRows κ0 i0 l0 hi0 hl0 _ _)

theorem nz_ensurePlaces (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    NZ ẑ (ensurePlaces κ a π w) := by
  unfold ensurePlaces
  exact nz_forM _ _ fun i => nz_ite (nz_pure _) (nz_ensureLot κ0 i0 l0 hi0 hl0 _ _ _ _)

theorem nz_ensureWhole (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    NZ ẑ (ensureWhole κ a π w) := by
  unfold ensureWhole
  dsimp only
  split
  · exact nz_bind (nz_ensureLot κ0 i0 l0 hi0 hl0 _ _ _ _) fun _ => nz_ensurePlaces κ0 i0 l0 hi0 hl0 _ _ _ _
  · exact nz_ensurePlaces κ0 i0 l0 hi0 hl0 _ _ _ _

theorem nz_ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) : NZ ẑ (ensureKeysAll κ a) := by
  unfold ensureKeysAll
  refine nz_bind nz_get fun st => ?_
  split
  · exact nz_forM _ _ fun k => nz_ensureWhole κ0 i0 l0 hi0 hl0 _ _ _ _
  · exact nz_pure _

theorem nz_ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) : NZ ẑ (ensureNoncesAll κ a) := by
  unfold ensureNoncesAll
  refine nz_bind nz_get fun st => ?_
  split
  · refine nz_bind (nz_forM _ _ fun v => nz_ite ?_ (nz_pure _)) fun _ =>
      nz_forM _ _ fun v => nz_ite (nz_ensurePlaces κ0 i0 l0 hi0 hl0 _ _ _ _) (nz_pure _)
    split
    · exact nz_ensureLot κ0 i0 l0 hi0 hl0 _ _ _ _
    · exact nz_pure _
  · exact nz_pure _

theorem nz_ensureSession (κ : Fin G.U) : NZ ẑ (ensureSession κ) := by
  unfold ensureSession
  exact nz_bind nz_get fun st => nz_ite (nz_ensureAllRows κ0 i0 l0 hi0 hl0 _) (nz_pure _)

theorem nz_showSpare (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : NZ ẑ (showSpare κ a i b acc) := by
  unfold showSpare
  refine nz_bind (nz_ensureLot κ0 i0 l0 hi0 hl0 _ _ _ _) fun _ => nz_bind nz_get fun st => ?_
  split
  · dsimp only
    split
    · exact nz_bind (nz_pure _) fun σ => nz_pure _
    · exact nz_bind (nz_hid κ0 i0 l0 hi0 hl0 _) fun σ => nz_bind (nz_modify _) fun _ =>
        nz_bind (nz_lWrite _ _) fun _ => nz_bind (nz_pure _) fun σ => nz_pure _
  · exact nz_pure _

theorem nz_drawHolding : NZ ẑ (drawHolding (G := G)) := by
  unfold drawHolding
  exact nz_bind (nz_lift_sample _) fun _ => nz_pure _

theorem nz_drawSent (κ : Fin G.U) (l : Party G) : NZ ẑ (drawSent κ l) := by
  unfold drawSent
  refine nz_bind (nz_lift_sample _) fun cm => nz_bind (nz_lift_sample _) fun bodies =>
    nz_bind (nz_lift_sample _) fun listed0 => ?_
  refine nz_bind (nz_foldlM _ _ (fun acc j => nz_dite κ0 i0 l0 hi0 (fun h =>
    nz_bind (nz_drawHolding κ0 i0 l0 hi0 hl0) fun x => nz_pure _) fun h => nz_pure _) _) fun held => ?_
  refine nz_bind (nz_lift_sample _) fun masks => nz_bind (nz_lift_sample _) fun hroots => ?_
  refine nz_bind (nz_foldlM _ _ (fun acc j => nz_dite κ0 i0 l0 hi0 (fun h =>
    nz_bind (nz_lRead ?_) fun salt => nz_bind (nz_lRead (by intro e; cases e)) fun r => nz_pure _) fun h => nz_pure _) _)
    fun roots => ?_
  · intro e; cases e; exact hl0 h
  refine nz_bind (nz_lRead (by intro e; cases e)) fun hd => nz_bind (nz_lRead (by intro e; cases e)) fun w => ?_
  exact nz_bind (nz_lift_sample _) fun u0 => nz_pure _
end Draws

/-! ## The lazy game's steps and host -/
section Steps
variable (κ0 : Fin G.U) (i0 l0 : Party G) (hi0 : i0 ∉ G.C) (hl0 : l0 ∉ G.C)
include hi0 hl0
local notation "ẑ" => Point.salt κ0 i0 l0

omit hi0 hl0 in
theorem lRead_calls1 (o : Point G → Bool) (x : Point G) (s : LState G) : ((lRead x).run s).Calls o 1 := by
  show (lRead x s).Calls o 1
  unfold lRead
  split
  · split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.bind_le (b := 0) (Prog.Calls.sample _ 0) (fun _ => Prog.Calls.pure _ _) (by omega)
  · exact Prog.Calls.map (Prog.Calls.call_one _)

theorem nz_lRun {α : Type} (p : O G α) (hp : p.Calls (at1 ẑ) 0) : NZ ẑ (lRun p) := fun st => by
  show (lRun p st).Calls _ 0
  unfold lRun
  refine (Prog.Calls.serve (o := at1 ẑ) (k := 1) (m := 0) ?_ hp st).mono (by simp)
  intro x s
  split
  · exact Prog.Calls.pure _ _
  · by_cases e : x = ẑ
    · simpa [at1, e] using lRead_calls1 (at1 ẑ) x s
    · simpa [at1, e] using nz_lRead e s

theorem nz_lAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (hx1 : x ≠ .deal) (hx2 : x ≠ .spares)
    (hx3 : ∀ i, x = .take i → i ∈ G.C) : NZ ẑ (lAct κ a l x) := by
  unfold lAct sync
  exact nz_bind (nz_modify _) fun _ => nz_bind nz_get fun st =>
    nz_bind (nz_lRun κ0 i0 l0 hi0 hl0 _ (act_c0 κ0 i0 l0 hi0 st.s κ l a x hx1 hx2 hx3)) fun r =>
      nz_bind (nz_modify _) fun _ => nz_pure _

theorem nz_lazyAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) : NZ ẑ (lazyAct κ a l x) := by
  have lact := fun x hx1 hx2 hx3 => nz_lAct κ0 i0 l0 hi0 hl0 κ a l x hx1 hx2 hx3
  have es := nz_ensureSession κ0 i0 l0 hi0 hl0 κ
  have ek := nz_ensureKeysAll κ0 i0 l0 hi0 hl0 κ a
  have en := nz_ensureNoncesAll κ0 i0 l0 hi0 hl0 κ a
  cases x with
  | deal =>
    simp only [lazyAct]
    exact nz_bind nz_get fun st => nz_ite (nz_pure _)
      (nz_bind (nz_drawSent κ0 i0 l0 hi0 hl0 _ _) fun _ => nz_bind (nz_modify _) fun _ => nz_pure _)
  | take i =>
    simp only [lazyAct]
    refine nz_bind nz_get fun st => ?_
    by_cases hi : i ∈ G.C
    · rw [if_pos hi]; exact lact _ (by intro h; cases h) (by intro h; cases h) fun j e => by cases e; exact hi
    · rw [if_neg hi]
      split
      · exact nz_ite (nz_bind (nz_modify _) fun _ => nz_pure _) (nz_pure _)
      · exact nz_pure _
  | spares =>
    simp only [lazyAct]
    refine nz_bind es fun _ => nz_bind nz_get fun st => ?_
    split
    · refine nz_ite ?_ (nz_pure _)
      exact nz_bind (nz_foldlM _ _ (fun acc i => nz_foldlM _ _ (fun acc b =>
        nz_ite (nz_showSpare κ0 i0 l0 hi0 hl0 _ _ _ _ _) (nz_pure _)) _) _) fun v => nz_pure _
    · exact nz_pure _
  | openKeys =>
    simp only [lazyAct]
    exact nz_bind es fun _ => nz_bind ek fun _ => lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | key k ops =>
    simp only [lazyAct]
    exact nz_bind es fun _ => nz_bind ek fun _ => lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | openMasters =>
    simp only [lazyAct]
    refine nz_bind es fun _ => nz_bind ek fun _ => nz_bind en fun _ => nz_bind nz_get fun st => ?_
    split
    · refine nz_ite ?_ (lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h))
      refine nz_bind (nz_forM _ _ fun i => ?_) fun _ => lact _ (by intro h; cases h) (by intro h; cases h)
        (by intro _ h; cases h)
      split
      · exact nz_ensureMaster κ0 i0 l0 hi0 hl0 _ _ _
      · exact nz_pure _
    · exact lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | table entries =>
    simp only [lazyAct]
    exact nz_bind es fun _ => nz_bind ek fun _ => nz_bind en fun _ =>
      lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | columns j =>
    simp only [lazyAct]
    exact nz_bind es fun _ => lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | decode senders vals =>
    simp only [lazyAct]
    exact nz_bind es fun _ => lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | notarize v M =>
    simp only [lazyAct]
    exact nz_bind es fun _ => lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | finalize v M φ listed chks =>
    simp only [lazyAct]
    exact nz_bind es fun _ => nz_bind ek fun _ => nz_bind en fun _ =>
      lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | give i =>
    simp only [lazyAct]; exact lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | echoDeal d =>
    simp only [lazyAct]; exact lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | echoPlan π =>
    simp only [lazyAct]; exact lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
  | vouch k =>
    simp only [lazyAct]; exact lact _ (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h)
end Steps

/-! ## The host and the run -/
section Run
variable (κ0 : Fin G.U) (i0 l0 : Party G) (hi0 : i0 ∉ G.C) (hl0 : l0 ∉ G.C)
include hi0 hl0
local notation "ẑ" => Point.salt κ0 i0 l0

theorem c0_lHost (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G) :
    (lHost a sk x st).Calls (at1 ẑ) 0 := by
  cases x with
  | call z =>
    simp only [lHost]
    split
    · exact Prog.Calls.pure _ _
    · rename_i κ i l
      split
      · rename_i h
        refine Prog.Calls.map (nz_lRead ?_ st)
        intro e; cases e
        rcases h with h | h
        · exact hi0 h
        · exact hl0 h
      · exact Prog.Calls.pure _ _
    · rename_i z h1 h2
      refine Prog.Calls.map (nz_lRead ?_ st)
      intro e; subst e; exact h2 κ0 i0 l0 rfl
  | submit κ i sub => simp only [lHost]; exact Prog.Calls.pure _ _
  | ask κ l y =>
    simp only [lHost]
    split
    · exact Prog.Calls.pure _ _
    · exact nz_lazyAct κ0 i0 l0 hi0 hl0 κ a l y st
  | sign i m =>
    simp only [lHost]
    split
    · refine Prog.Calls.map ?_
      have := Prog.Calls.via (o := fun _ => false) (o' := at1 ẑ) (k := 0) (m := 0)
        (g := fun x => read (Point.h x)) (fun x => by simpa using c0_read (by intro h; cases h))
        (Prog.Calls.none (G.Γ.sign (sk i) m) 0)
      simpa using this
    · exact Prog.Calls.pure _ _

theorem c0_serve {α : Type} (a : Rho × Mat) (sk : Party G → G.Γ.SK) (p : Prog (Move G) Move.Reply α)
    (s : LState G × Trace G) : (p.serve (lHostT a sk) s).Calls (at1 ẑ) 0 := by
  have := Prog.Calls.serve (o := fun _ => false) (o' := at1 ẑ) (k := 0) (m := 0) (h := lHostT a sk)
    (fun x s => by simpa [lHostT] using Prog.Calls.map (c0_lHost κ0 i0 l0 hi0 hl0 a sk x s.1)) (Prog.Calls.none p 0) s
  simpa using this

theorem c0_lPlayT (a : Rho × Mat) (𝒜 : Adversary G) : (lPlayT a 𝒜).Calls (at1 ẑ) 0 := by
  unfold lPlayT
  have hv : ∀ {β : Type} (q : Prog Bytes (fun _ => Out) β), (q.via fun x => read (Point.h x)).Calls (at1 ẑ) 0 :=
    fun q => by
      have := Prog.Calls.via (o := fun _ => false) (o' := at1 ẑ) (k := 0) (m := 0)
        (g := fun x => read (Point.h x)) (fun x => by simpa using c0_read (by intro h; cases h)) (Prog.Calls.none q 0)
      simpa using this
  refine c0_bind (c0_each fun _ => hv _) fun k => ?_
  refine c0_bind (c0_serve κ0 i0 l0 hi0 hl0 a _ _ _) fun r => ?_
  refine c0_bind ?_ fun ok => Prog.Calls.pure _ _
  unfold passes
  refine c0_bind (c0_each fun _ => hv _) fun card => ?_
  refine c0_bind ?_ fun ok => Prog.Calls.pure _ _
  exact (Prog.Calls.accepts (k := 0) (fun x => c0_read (by intro h; cases h)) _ _ _ _).mono (by simp)

theorem c0_lRunT (𝒜 : Adversary G) : (lRunT 𝒜).Calls (at1 ẑ) 0 := by
  unfold lRunT
  exact Prog.Calls.sample_bind fun a => c0_lPlayT κ0 i0 l0 hi0 hl0 a 𝒜
end Run

/-- **The lazy run never calls an honest link's salt.** -/
theorem saltFree : SaltFree := fun G 𝒜 κ i l hi hl => c0_lRunT κ i l hi hl 𝒜

/-- **SaltRare.** -/
theorem saltRare : SaltRare := saltRare_of saltFree
end Freshet.Dealing
