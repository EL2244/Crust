import Ogive.Proof.Three.HalvesBase
import Ogive.Proof.Three.BaseLaw
/-! # Only Release reads shut masks, hidden common masks, seals of honest pairs and hidden covers -/
noncomputable section
namespace Ogive.Three.Proof.HalvesStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type}

def Loud : Cell Γ → Prop
  | .msk .. | .bld .. | .str _ _ (.cover _) => True
  | .ora (.inr (.inr (.seal l m _))) => l ≠ Γ.u ∧ m ≠ Γ.u
  | _ => False
/-- Points at which public calls, and calls of honest code, read no such cell. -/
def SoftPub : Ora .three Γ → Prop | .inr (.inr (.seal l m _)) => l = Γ.u ∨ m = Γ.u | _ => True
def Soft : Ora .three Γ → Prop | .inr (.inl (.stream _ _ G (.cover _))) => Γ.u ∈ G | z => SoftPub z
def Calm : Sec Γ → Prop
  | .look z => Soft z | .pub z => SoftPub z | .mask .. | .unmask .. | .blind .. => False | .cell z => ¬ Loud z | _ => True
variable {A : Mat} {w : Written Γ}
theorem quiet_ora {z : Ora .three Γ} (h : SoftPub z) : ¬ Loud (.ora z) := by
  rcases z with y | x | x
  · exact id
  · exact id
  · cases x <;> first | exact id | exact fun l => h.elim l.1 l.2
theorem only_pub {z : Ora .three Γ} (h : SoftPub z) : Only (¬ Loud ·) (pub w z) := by
  rcases z with y | x | x
  exacts [only_call (quiet_ora h), only_elim (only_call (quiet_ora h)) fun _ _ => trivial, only_call (quiet_ora h)]
theorem only_look {z : Ora .three Γ} (h : Soft z) : Only (¬ Loud ·) (look .late A w z) := by
  by_cases c : ∃ k pid G x, z = pt (.stream k pid G x)
  · obtain ⟨k, pid, G, x, rfl⟩ := c
    rw [look_stream, hidden_late]
    exact only_ite (fun _ => only_pub trivial) fun n => only_call (by cases x <;> first | exact id | exact fun _ => n h)
  by_cases c' : ∃ G pid, z = ky (.pool G pid)
  · obtain ⟨G, pid, rfl⟩ := c'; exact only_ite (fun _ => only_call id) fun _ => trivial
  rw [look_pub _ A w (fun k pid G x e => c ⟨k, pid, G, x, e⟩) fun G pid e => c' ⟨G, pid, e⟩]
  refine only_pub ?_
  rcases z with y | x | x
  exacts [trivial, trivial, h]
theorem only_low {p : Three.Code Γ α} (h : Only Soft p) : Only (¬ Loud ·) (low .late A w p) := only_via h fun _ => only_look
theorem soft_streams {pid} {S : Seats Γ} {g x} (h : ∀ lb, x ≠ .cover lb) : Streams Soft pid S g x :=
  ⟨trivial, fun _ => by cases x <;> first | trivial | exact absurd rfl (h _)⟩
theorem soft_halves {pid d} {S : Seats Γ} (g : Fin 3) : Only Soft (halves pid S d g) := only_halves fun _ => soft_streams nofun
theorem calm_serve {c : Sec Γ} (h : Calm c) (w : Written Γ) : Within (¬ Loud ·) (serveSec .late A c w) := by
  have wr {l : L Γ (Entries Γ)} (h : Only (¬ Loud ·) l) : Only (¬ Loud ·) (writes .late w l) := only_ite (fun _ => trivial) fun _ => only_map _ h
  have ga {n} {l : Fin n → L Γ (Entries Γ)} (h : ∀ i, Only (¬ Loud ·) (l i)) : Only (¬ Loud ·) (gather l) := only_map _ (only_each h)
  refine Only.within ?_
  cases c with
  | look z => exact only_map _ (only_look h)
  | pub z => exact only_map _ (only_pub h)
  | toss => exact only_bind (only_call id) fun _ => only_map _ (wr (ga fun _ => ga fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (only_call id) fun _ => only_bind (only_call id) fun _ => only_bind (only_call id) fun _ => trivial))
  | cmt => exact only_map _ (only_ite (fun e => nomatch e) fun _ => only_call id)
  | gated => exact only_map _ (only_low (only_gated trivial (fun _ => trivial) fun _ _ => trivial))
  | reveal => exact only_map _ (wr (ga fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (only_low (only_sdOf trivial fun _ => trivial)) fun _ => only_bind (only_call id) fun _ => trivial))
  | opening => exact only_map _ (wr (only_bind (only_low (only_each soft_halves)) fun _ => ga fun _ => only_bind (only_call id) fun _ => trivial))
  | coin | guess => exact only_map _ (only_ite (fun e => nomatch e) fun _ => trivial)
  | mask | unmask | blind => exact h.elim
  | note | write => trivial
  | cell z => exact only_map _ (only_call h)
theorem calm_under {p : C Γ α} (h : Within Calm p) : Within (¬ Loud ·) (under .late A w p) := within_serve h (fun _ s c => calm_serve c s) w
theorem calm_run {p : Three.Code Γ α} (h : Only Soft p) : Within Calm (run p) := (only_via (W := Calm) h fun z u => only_call (z := Sec.look z) u).within
theorem calm_open {p : Three.Code Γ α} (h : Only SoftPub p) : Within Calm (open' p) := (only_via (W := Calm) h fun z u => only_call (z := Sec.pub z) u).within
theorem calm_sec {c : Sec Γ} (h : Calm c) : Within Calm (sec c) := within_call h
theorem soft_answer (z : Ora .three Γ) : Only SoftPub z.answer := by
  rcases z with y | x | x
  exacts [only_fips trivial, only_H trivial, only_ite (fun k => only_map _ (only_F (by cases x <;> trivial))) fun _ => trivial]
theorem soft_kitted {pid} : Kitted (Γ := Γ) Soft pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
/-- The ways between uniform masks and uniform keys. -/
structure Middle (v : Way) : Prop where (mode : v.mode = .late) (tables : v.tables = false) (named : v.named = false) (strings : v.strings = false) (direct : v.direct = false)
variable {v : Way} (m : Middle v) {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ}
include m
theorem calm_score {i P r t d₁ l rq} : Within Calm (score v A β e i P r x₀ t d₁ l rq) := by
  have dr {S : Seats Γ} {places g} : Draws' Soft S places g := fun _ _ => ⟨soft_streams nofun, soft_streams nofun⟩
  have vl {pid d₂ places kit g} : Within Calm (run (veils pid P d₂ places kit g)) := calm_run (only_veils fun _ _ => soft_streams nofun)
  simp only [score, m.named, Bool.false_eq_true, if_false]
  refine within_bind (calm_run (only_begin fun _ => trivial)) fun _ => within_bind (calm_run (only_H trivial)) fun _ =>
    within_bind (calm_open (only_picks (fun _ => trivial) fun _ => trivial)) fun _ => within_bind ?_ fun _ =>
      within_elim trivial fun _ _ => within_bind vl fun _ => within_bind vl fun _ => trivial
  simp only [scoreByDigest, m.tables, Bool.false_eq_true, if_false]
  refine within_bind ?_ fun _ => within_bind (calm_run (only_H trivial)) fun _ => within_ite (fun _ => within_bind
    (calm_run (only_own fun _ _ => only_realO (fun _ _ => trivial) dr)) fun _ => within_bind (calm_run (only_bind (only_pieces soft_kitted) fun _ =>
      only_bind (only_own fun _ _ => only_stream (soft_streams nofun)) fun _ => trivial)) fun _ => trivial) fun _ => trivial
  split
  · exact calm_run (only_bind (only_toldOf soft_kitted) fun _ => only_bind (only_H trivial) fun _ => trivial)
  · trivial
theorem calm_step {x : Op Γ} (h : ¬ isRelease x) : Within Calm (step v a x₀ x β e) := by
  have dw {pid S toss j g} : Within Calm (drawnOf v a.2 S pid toss j g : C Γ _) := by
    simp only [drawnOf, m.direct, Bool.false_eq_true, false_and, if_false]; exact calm_run (only_drawn (soft_streams nofun) (soft_streams nofun))
  have nm {pk r l} : Within Calm (open' (naming (Γ := Γ) pk r l)) := calm_open (only_naming (fun _ => trivial) fun _ _ => trivial)
  cases x with
  | ora z => exact within_map _ (calm_open (soft_answer z))
  | deal => trivial
  | toss => exact within_map _ (calm_sec trivial)
  | commit =>
    refine within_elim trivial fun P _ => ?_
    simp only [commit, m.strings, Bool.false_eq_true, if_false]
    exact within_bind (calm_sec trivial) fun _ => within_elim trivial fun _ _ => within_bind
      (within_each fun _ => within_each fun _ => within_ite (fun _ => dw) fun _ => trivial) fun _ => trivial
  | «open» =>
    refine within_elim trivial fun P _ => within_ite (fun _ => within_bind (within_map _ (within_each fun _ => calm_sec trivial)) fun _ =>
      within_bind (calm_run (only_H trivial)) fun _ => within_ite (fun _ => within_bind (calm_sec trivial) fun _ =>
        within_ite (fun _ => within_map _ ?_) fun _ => trivial) fun _ => trivial) fun _ => trivial
    simp only [complete, m.strings, Bool.false_eq_true, if_false]
    exact within_bind (calm_sec trivial) fun _ => trivial
  | take =>
    simp only [step]; split
    · unfold Proof.take
      refine within_bind (within_each fun _ => calm_open (only_H trivial)) fun x => ?_
      dsimp only
      generalize sums _ _ _ x = y
      cases y
      exacts [trivial, within_ite (fun _ => trivial) fun _ => trivial]
    · trivial
  | name => exact within_map _ (within_elim trivial fun _ _ => nm)
  | list =>
    simp only [step]; split
    · simp only [list, m.direct, Bool.false_eq_true, if_false]
      have hv {pid S p d} : Within Calm (run (own p fun g => halfOf (Γ := Γ) pid S d g p)) := calm_run (only_own fun _ _ => only_halfOf (soft_streams nofun))
      exact within_bind nm fun _ => within_ite (fun _ => within_ite (fun _ => within_bind (calm_sec trivial) fun _ => within_map _ hv)
        fun _ => within_map _ hv) fun _ => trivial
    · trivial
  | coin => exact within_elim trivial fun _ _ => within_ite (fun _ => within_map _ (calm_run (only_own fun _ _ => soft_halves _))) fun _ =>
      within_bind (calm_sec trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
  | score =>
    simp only [step]; split
    exacts [calm_score m, trivial]
  | release => exact (h trivial).elim
  | shows => exact within_elim trivial fun _ _ => within_ite (fun _ => trivial) fun _ => within_bind (calm_sec trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
theorem quiet_host {x : Op Γ} (h : ¬ isRelease x) (s : All Γ) : Within (¬ Loud ·) (host v x s) := by
  rw [host_eq, m.mode]
  exact within_map _ (calm_under (within_ite (fun _ => trivial) fun _ => within_ite (fun _ => calm_step m h) fun _ => trivial))
theorem quiet_final (o : Forgery) (s : All Γ) : Within (¬ Loud ·) (final v o s) := by
  rw [final_eq, m.mode]
  exact within_map _ (calm_under (within_ite (fun _ => trivial) fun _ => within_ite (fun _ => trivial) fun _ => within_elim trivial fun _ _ =>
    calm_open (only_bind (only_accepts (fun _ => trivial) ..) fun _ => only_bind (only_digest (fun _ => trivial) ..) fun _ => trivial)))
end Ogive.Three.Proof.HalvesStep
