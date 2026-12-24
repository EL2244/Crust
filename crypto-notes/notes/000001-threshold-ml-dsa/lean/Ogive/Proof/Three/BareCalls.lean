import Ogive.Proof.Three.BaseReads
import Ogive.Proof.Three.StringsLaw
/-! # Which calls read the cells of kits, and the cells of Commits -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type}

/-- Masks and numbers of kits. -/
def KitAt : Ora .three Γ → Prop | .inr (.inr (.mask ..)) | .inr (.inr (.number ..)) => True | _ => False
def KitCell : Cell Γ → Prop | .ora z => KitAt z | .num .. => True | _ => False
def CmtCell : Cell Γ → Prop | .cmt .. => True | _ => False
/-- The call reads cells of kits only if kit holds, and cells of Commits only if cmt holds. -/
def Mild (kit cmt : Prop) : Sec Γ → Prop
  | .look z | .pub z => kit ∨ ¬ KitAt z
  | .cell z => kit ∧ ¬ CmtCell z
  | .cmt .. | .reveal .. => cmt
  | _ => True
variable {kit cmt : Prop}
theorem mild_run {p : Three.Code Γ α} (h : Only (fun z => kit ∨ ¬ KitAt z) p) : Within (Mild kit cmt) (run p) := within_via h.within fun _ u => within_call u
theorem mild_open {p : Three.Code Γ α} (h : Only (fun z => kit ∨ ¬ KitAt z) p) : Within (Mild kit cmt) (open' p) := within_via h.within fun _ u => within_call u
theorem mild_sec {c : Sec Γ} (h : Mild kit cmt c) : Within (Mild kit cmt) (sec c) := within_call h
theorem mild_streams {pid S g x} : Streams (Γ := Γ) (fun z => kit ∨ ¬ KitAt z) pid S g x := ⟨.inr id, fun _ => Or.inr not_false⟩
theorem only_answer' (z : Ora .three Γ) : Only (fun z => kit ∨ ¬ KitAt z) z.answer := by
  rcases z with y | x | x
  exacts [only_fips (Or.inr not_false), only_H (Or.inr not_false), only_ite (fun k => only_map _ (only_F (.inr (by cases x <;> first | exact id | exact fun _ => k)))) fun _ => trivial]
section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {v : Way} (hv : v.direct = false) {A : Mat} {S : Seats Γ} {pid toss : Hash} {j : ℕ} {g : Fin 3}
include hv
theorem nonceOf_eq : nonceOf v A S pid toss j g = (·.getD 0) <$> run (nonce A pid S toss j g) := if_neg (by simp [hv])
theorem drawnOf_eq : drawnOf v A S pid toss j g = run (drawn A pid S toss j g).run := if_neg (by simp [hv])
theorem valueOf_eq : valueOf v A S pid toss j g = (·.getD 0) <$> run (drawn A pid S toss j g).run := if_neg (by simp [hv])
theorem countOf_eq {s x c} : countOf v A s S x c g = run (count A s S x c g) := if_neg (by simp [hv])
variable {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {r x₀ d₁}
theorem mild_nonceOf : Within (Mild kit cmt) (nonceOf v A S pid toss j g) := by rw [nonceOf_eq hv]; exact within_map _ (mild_run (only_nonce mild_streams))
theorem mild_drawnOf : Within (Mild kit cmt) (drawnOf v A S pid toss j g) := by rw [drawnOf_eq hv]; exact mild_run (only_drawn mild_streams mild_streams)
theorem mild_valueOf : Within (Mild kit cmt) (valueOf v A S pid toss j g) := by rw [valueOf_eq hv]; exact within_map _ (mild_run (only_drawn mild_streams mild_streams))
theorem mild_countOf {s x c} : Within (Mild kit cmt) (countOf v A s S x c g) := by rw [countOf_eq hv]; exact mild_run (only_count mild_streams mild_streams)
theorem mild_lastRelease {x c pb lb noted y} : Within (Mild kit cmt) (lastRelease v A β i P pid r x₀ d₁ x c pb lb noted y) := by
  have bl : Only (fun z => kit ∨ ¬ KitAt z) (do H (.blind (← F (.common (univ.image P.S) pid)) lb) : Three.Code Γ _) :=
    only_bind (only_F (.inr id)) fun _ => only_H (.inr id)
  have nn {γ : Type} {f : Option Pair → γ} {g} : Only (fun z => kit ∨ ¬ KitAt z) (f <$> nonce A x.pid P.S x.toss x.j g) := only_map _ (only_nonce mild_streams)
  simp only [lastRelease, trueHalves]
  repeat' first
    | ((with_reducible refine mild_sec ?_); exact trivial) | with_reducible exact mild_nonceOf hv | with_reducible exact mild_run bl | with_reducible exact mild_run nn
    | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
    | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
    | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
  all_goals (first | with_reducible apply only_H | with_reducible apply only_lastKeys | with_reducible apply only_seals) <;> intros <;>
    first | exact Or.inr not_false | exact mild_streams | exact ⟨mild_streams, mild_streams⟩ | exact Or.inl trivial
theorem mild_score (named : v.named) {t l rq} : Within (Mild True cmt) (score v A β e i P r x₀ t d₁ l rq) := by
  have cl {β n d₂ st first T pid} : Only (fun z => True ∨ ¬ KitAt z) (close β P pid d₁ n d₂ st first T) :=
    only_bind (only_elim trivial fun _ _ => only_H (.inr id)) fun _ => only_bind (only_H (.inr id)) fun _ => only_bind (only_each fun _ => only_ite (fun _ =>
      only_bind (only_pieces fun _ => ⟨.inl trivial, fun _ => ⟨.inl trivial, .inl trivial⟩⟩) fun _ => only_bind (only_own fun _ _ => only_stream mild_streams) fun _ => trivial)
      fun _ => trivial) fun _ => trivial
  simp only [score, named, if_true, scoreByName, stagedC, verdictOf, oddly]
  repeat' first
    | ((with_reducible refine mild_sec ?_); exact ⟨trivial, id⟩) | with_reducible exact mild_countOf hv | with_reducible exact mild_run cl
    | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
    | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
    | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
  all_goals (first | with_reducible apply only_H | with_reducible apply only_F | with_reducible apply only_begin | with_reducible apply only_picks | with_reducible apply only_veils | with_reducible apply only_counts) <;> intros <;>
    first | exact Or.inl trivial | exact mild_streams | exact fun _ _ => ⟨mild_streams, mild_streams⟩
theorem mild_commit {a K} : Within (Mild kit True) (commit v A β e i P pid a K) := by
  unfold commit
  repeat' first
    | ((with_reducible refine mild_sec ?_); exact trivial) | with_reducible exact mild_drawnOf hv
    | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
    | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
    | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
theorem mild_open' {a K cm sum} : Within (Mild kit True) («open» v A β e i P pid a K cm sum) := by
  have nt : Within (Mild kit True) (discard (each 3 fun l => sec (Γ := Γ) (.note (cm l)))) := within_map _ (within_each fun _ => within_call trivial)
  simp only [«open», complete, oddly]
  repeat' first
    | ((with_reducible refine mild_sec ?_); exact trivial) | with_reducible exact mild_valueOf hv | with_reducible exact nt
    | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
    | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
    | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
  all_goals (first | with_reducible apply only_H | with_reducible apply only_sdOf) <;> intros <;>
    first | exact Or.inr not_false | exact mild_streams | exact ⟨mild_streams, mild_streams⟩ | exact Or.inl trivial
end
def isScore : Op Γ → Prop | .score .. => True | _ => False
def isBlock : Op Γ → Prop | .commit .. | .open .. => True | _ => False
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem mild_step {v : Way} (hv : v.direct = false) (named : v.named) (a x₀) (x : Op Γ) (β e) : Within (Mild (isScore x) (isBlock x)) (step v a x₀ x β e) := by
  cases x with
  | ora z => exact within_map _ (mild_open (only_answer' z))
  | deal => trivial
  | toss => exact within_map _ (within_call trivial)
  | commit => exact within_elim trivial fun _ _ => mild_commit hv
  | «open» => exact within_elim trivial fun _ _ => mild_open' hv
  | take =>
    simp only [step]; split
    · simp only [take, oddly]
      repeat' first
        | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
        | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
        | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
      exact only_H (.inr id)
    · trivial
  | name => exact within_map _ (within_elim trivial fun _ _ => mild_open (only_naming (fun _ => Or.inr not_false) fun _ _ => Or.inr not_false))
  | list =>
    simp only [step]; split
    · simp only [list, hv, Bool.false_eq_true, if_false, oddly]
      repeat' first
        | ((with_reducible refine mild_sec ?_); exact trivial)
        | with_reducible refine within_bind ?_ fun _ => ?_ | with_reducible refine within_map _ ?_ | with_reducible refine within_each fun _ => ?_
        | with_reducible refine within_ite (fun _ => ?_) fun _ => ?_ | with_reducible refine within_elim ?_ fun _ _ => ?_
        | with_reducible exact within_pure _ | with_reducible exact within_sample _ | with_reducible refine mild_run ?_ | with_reducible refine mild_open ?_
      · exact only_naming (fun _ => .inr id) fun _ _ => .inr id
      all_goals exact only_own fun _ _ => only_halfOf mild_streams
    · trivial
  | coin => exact within_elim trivial fun _ _ => within_ite (fun _ => within_map _ (mild_run (only_own fun _ _ => only_halves fun _ => mild_streams))) fun _ =>
      within_bind (within_call trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
  | score =>
    simp only [step]; split
    · exact mild_score hv named
    · trivial
  | release =>
    simp only [step]; split
    · refine within_bind (mild_run (only_H (Or.inr not_false))) fun _ => ?_
      simp only [named, if_true]
      exact within_bind (within_sample _) fun _ => within_elim trivial fun _ _ =>
        within_bind (mild_run (only_bind (only_H (Or.inr not_false)) fun _ => only_H (Or.inr not_false))) fun _ => within_map _ (mild_lastRelease hv)
    · trivial
  | shows => exact within_elim trivial fun _ _ => within_ite (fun _ => trivial) fun _ => within_bind (within_call trivial) fun _ => within_ite (fun _ => trivial) fun _ => trivial
theorem mild_answer {v : Way} (hv : v.direct = false) (named : v.named) (a x₀) (x : Op Γ) (β e) : Within (Mild (isScore x) (isBlock x)) (answer v a x₀ x β e) :=
  within_ite (fun _ => trivial) fun _ => within_ite (fun _ => mild_step hv named ..) fun _ => trivial
theorem mild_verdict (v : Way) (a x₀ o) (β : Books Γ) (e) : Within (Mild False False) (verdict v a x₀ o β e) :=
  within_ite (fun _ => trivial) fun _ => within_ite (fun _ => trivial) fun _ => within_elim trivial fun _ _ => mild_open
    (only_bind (only_accepts (fun _ => Or.inr not_false) ..) fun _ => only_bind (only_digest (fun _ => Or.inr not_false) ..) fun _ => trivial)

/-! ## Below Sec, in the late mode -/
section
variable {U : Cell Γ → Prop} {W : Ora .three Γ → Prop} {A : Mat} {w : Written Γ}
theorem within_pub {z : Ora .three Γ} (h : U (.ora z)) : Only U (pub w z) := by
  rcases z with y | x | x
  exacts [only_call h, only_elim (only_call h) fun _ _ => trivial, only_call h]
theorem within_look {z : Ora .three Γ} (h : U (.ora z)) (s : ∀ pid G x, U (.str pid G x)) : Only U (look .late A w z) := by
  unfold look; split
  · exact only_ite (fun _ => within_pub h) fun _ => by rename_i x _ _; cases x; all_goals exact only_call (s ..)
  · exact only_ite (fun _ => only_call h) fun _ => trivial
  · exact within_pub h
theorem only_low' {p : Three.Code Γ α} (h : Only W p) (o : ∀ z, W z → U (.ora z)) (s : ∀ pid G x, U (.str pid G x)) : Only U (low .late A w p) :=
  only_via h fun z hz => within_look (o z hz) s
end
/-- The cells that a mild call leaves out. -/
def Spared (kit cmt : Prop) (z : Cell Γ) : Prop := (kit ∨ ¬ KitCell z) ∧ (cmt ∨ ¬ CmtCell z)
theorem spared_low {A w} {p : Three.Code Γ α} (h : Only (fun z => kit ∨ ¬ KitAt z) p) : Only (Spared kit cmt) (low .late A w p) :=
  only_low' h (fun _ u => ⟨u, .inr id⟩) fun _ _ _ => ⟨.inr id, .inr id⟩
theorem spared_sec {A : Mat} (c : Sec Γ) (w) (h : Mild kit cmt c) : Within (Spared kit cmt) (serveSec .late A c w) := by
  have free {z : Cell Γ} (a : ¬ KitCell z) (b : ¬ CmtCell z) : Only (Spared kit cmt) (cell z) := only_call ⟨.inr a, .inr b⟩
  have wr {l : L Γ (Entries Γ)} (o : Only (Spared kit cmt) l) : Only (Spared kit cmt) (writes .late w l) := only_ite (fun _ => trivial) fun _ => only_map _ o
  have ga {n} {l : Fin n → L Γ (Entries Γ)} (o : ∀ i, Only (Spared kit cmt) (l i)) : Only (Spared kit cmt) (gather l) := only_map _ (only_each o)
  refine Only.within ?_
  cases c with
  | look z => exact only_map _ (within_look ⟨h, .inr id⟩ fun _ _ _ => ⟨.inr id, .inr id⟩)
  | pub z => exact only_map _ (within_pub ⟨h, .inr id⟩)
  | toss => exact only_bind (free id id) fun _ => only_map _ (wr (ga fun _ => ga fun _ => only_ite (fun _ => trivial) fun _ =>
      only_bind (free id id) fun _ => only_bind (free id id) fun _ => only_bind (free id id) fun _ => trivial))
  | cmt => exact only_map _ (only_ite (fun e => by cases e) fun _ => only_call ⟨.inr id, .inl h⟩)
  | gated => exact only_map _ (spared_low (only_gated (Or.inr not_false) (fun _ => Or.inr not_false) fun _ _ => Or.inr not_false))
  | reveal => exact only_map _ (wr (ga fun _ => only_ite (fun _ => trivial) fun _ => only_bind (spared_low (only_sdOf (Or.inr not_false) fun _ => Or.inr not_false)) fun _ =>
      only_bind (only_call ⟨.inr id, .inl h⟩) fun _ => trivial))
  | opening => exact only_map _ (wr (only_bind (spared_low (only_each fun _ => only_halves fun _ => mild_streams)) fun _ => ga fun _ => only_bind (free id id) fun _ => trivial))
  | coin => exact only_map _ (only_ite (fun e => by cases e) fun _ => trivial)
  | mask => exact only_map _ (only_ite (fun e => by cases e) fun _ => free id id)
  | unmask => exact only_bind (spared_low (only_each fun _ => only_sealOf fun _ => Or.inr not_false)) fun _ => only_map _ (wr (only_mapM fun _ _ => only_bind (free id id) fun _ => trivial))
  | blind => exact only_map _ (only_ite (fun e => by cases e) fun _ => free id id)
  | guess => exact only_map _ (only_ite (fun e => by cases e) fun _ => trivial)
  | note => trivial
  | cell z => exact only_map _ (only_call ⟨.inl h.1, .inr h.2⟩)
  | write => trivial
theorem spared_host {v : Way} (m : v.mode = .late) (hv : v.direct = false) (named : v.named) (x : Op Γ) (s : All Γ) :
    Within (Spared (isScore x) (isBlock x)) (host v x s) := by
  unfold host; rw [m]; exact within_map _ (within_serve (mild_answer hv named ..) (fun c w h => spared_sec c w h) _)
theorem spared_final {v : Way} (m : v.mode = .late) (o) (s : All Γ) : Within (Spared False False) (final v o s) := by
  unfold final; rw [m]; exact within_map _ (within_serve (mild_verdict ..) (fun c w h => spared_sec c w h) _)
end Ogive.Three.Proof.BareStep
