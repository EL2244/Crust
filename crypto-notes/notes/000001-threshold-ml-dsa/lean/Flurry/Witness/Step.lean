import Flurry.Witness.At
import Flurry.Proof.BaseStep
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Prog
/-! # Each step of the parties' code at a fixed oracle, when its tests pass -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
variable {G : Setting} {g : (z : Bytes ⊕ GIn G) → Low G z} {m : Mem G} {s : Secrets G} {rho : Rho} {A : Mat}

theorem does_step {c : Code G (Secrets G) (Low G)} {x : Call G} {P : x.Value → Mem G × Secrets G → Prop}
    (h : Does g (inner c rho A m x) s fun a t => P a.1 (a.2, t)) : Does g (step c rho A x) (m, s) P := by
  rw [Does, step_run, at_map]
  exact At.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact ⟨a.1, rfl, h⟩)
abbrev En (G : Setting) := Mem G → ℕ → Key G → Vouch G → (Party G → ZMod 512) → Share → Tag → Act (Secrets G) (Low G) Dig
abbrev Tk (G : Setting) := Mem G → Key G → Party G → Note → Tag → Act (Secrets G) (Low G) Prop
/-- The parties' code with other parts for Enter and for the test of tags. -/
def code (A : Mat) (en : En G) (tk : Tk G) : Code G (Secrets G) (Low G) := { real A with enter := en, take := tk }
variable (g) in
def hv (x : GIn G) : x.Ans := g (.inr x)
variable (g) in
def fv (y : Bytes) : Out := g (.inl y)
variable {en : En G} {tk : Tk G}
theorem does_H {x : GIn G} {P : x.Ans → Secrets G → Prop} (h : P (hv g x) s) : Does g ((code A en tk).callG x) s P := by
  have : ∀ o : Option Dig, o.elim s ((code A en tk).note (.inl x) · s) = s := fun o => by cases o <;> rfl
  refine ⟨_, rfl, ?_⟩
  show P _ ((mark x (hv g x)).elim s _)
  rw [this]; exact h
theorem does_fips {y : Bytes} {P : Out → Secrets G → Prop} (h : P (fv g y) s) :
    Does g (liftM ((code A en tk).callH y)) s P := (does_lift _).2 h
theorem does_paired {i j : Party G} {x : Paired G} {P : x.Ans → Secrets G → Prop} (h : P (hv g (.pair (s.pair m i j) x)) s) :
    Does g (paired m i j x) s P := by
  rw [paired, does_bind, does_get, does_up]; exact h
def padsAt (g : (z : Bytes ⊕ GIn G) → Low G z) (S : Finset (Party G)) (st : Party G → Label G) (sd : Party G → Seed)
    (j : Party G) : Cover := if j ∈ S then (hv g (.commit (st j) (sd j))).2 else 0
theorem does_pads {S st sd d} {P : (Party G → Cover) → Secrets G → Prop} (h : ∀ j ∈ S, (hv g (.commit (st j) (sd j))).1 = d j)
    (hp : P (padsAt g S st sd) s) : Does g ((code A en tk).pads S st sd d) s P := by
  refine does_each _ (fun j => ?_) hp
  by_cases hj : j ∈ S
  · simp only [hj, if_true, does_bind, does_test, does_pure, padsAt]; exact does_H ⟨h j hj, rfl, rfl⟩
  · simp only [hj, if_false, does_pure, padsAt, and_self]
/-- The tag for a restart, from the keys that party i holds. -/
def tagAt (g : (z : Bytes ⊕ GIn G) → Low G z) (key : Party G → PairKey) (i : Party G) (grp : Bytes) (D : Finset (Party G))
    (ds : Party G → Dig) (r : Vouch G) (w : Party G → ZMod 512) (sum : Share) : Tag :=
  hv g (.pair (key i) (.keep i grp r ds (sum + ∑ j ∈ D, rot (w j) (if j ∈ D then hv g (.pair (key j) (.deal grp j i (ds j))) else 0))))
theorem does_share {κ k r w sum} {P : Tag → Secrets G → Prop}
    (h : ∀ F, P (tagAt g (s.pair m k.i) k.i k.grp k.D k.ds r w sum) { s with F := F }) : Does g (share m κ k r w sum) s P := by
  rw [share, does_bind]
  refine does_each (fun j => if j ∈ k.D then hv g (.pair (s.pair m k.i j) (.deal k.grp j k.i (k.ds j))) else 0) (fun j => ?_) ?_
  · by_cases hj : j ∈ k.D <;> simp only [hj, if_true, if_false, does_pure, and_self]
    exact does_paired ⟨rfl, rfl⟩
  · simp only [does_bind, does_modify]; exact does_paired (h _)
theorem does_close {st v} {P : Dig × Cover → Secrets G → Prop}
    (h : ∀ sd w, P ((hv g (.commit st sd)).1, w) { s with seed := update s.seed m.next sd }) : Does g (close m st v) s P := by
  simp only [close, does_bind, does_up, at_sample, at_call, does_modify, does_pure]
  exact fun sd => h sd _

theorem do_h {x P} (h : P (hv g x) (m, s)) : Does g (step (code A en tk) rho A (.g x)) (m, s) P := ⟨_, rfl, h⟩
theorem do_peek {P} (h : P m (m, s)) : Does g (step (code A en tk) rho A .peek) (m, s) P := ⟨_, rfl, h⟩
theorem do_offer {grp i P} (hi : i ∉ G.C) (h : ∀ sd w u, P (((hv g (.commit (.piece grp i) sd)).1, w), u)
    (m.afterOffer grp i ((hv g (.commit (.piece grp i) sd)).1, w), { s with seed := update s.seed m.next sd })) :
    Does g (step (code A en tk) rho A (.offer grp i)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_test, does_pure, code, real, does_up, at_sample]
  refine ⟨hi, fun x => does_close fun sd w => does_each (fun j => hv g (.pair (s.pair m i j) (.deal grp i j _)))
    (fun j => does_paired ⟨rfl, rfl⟩) (h _ _ _)⟩
theorem do_open {o e sum a P} (ha : m.offers o = some a) (ok : OpenOk m a e)
    (h : P (s.seed o) (m.afterOpen o (newKey e a sum (hv g (.key e))), s)) :
    Does g (step (code A en tk) rho A (.open o e sum)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_test, does_need]
  refine ⟨a, ha, ok, does_H ?_⟩
  simp only [code, real, does_bind, does_get, does_pure]; exact h
theorem do_agree {κ j k P} (hk : m.keys κ = some k) (ok : k.made)
    (h : P (hv g (.pair (s.pair m k.i j) (.tag k.kid k.i j (.agree k.sum)))) (m.afterAgree k j, s)) :
    Does g (step (code A en tk) rho A (.agree κ j)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_test, does_pure]
  exact ⟨k, hk, ok, does_paired h⟩
def pkAt (g : (z : Bytes ⊕ GIn G) → Low G z) (rho : Rho) (A : Mat) (e : Opening G) (kid : Dig) (sum : Cover)
    (sp : Party G → Seed) : Bytes := PK.encode ⟨rho, A,
  high (plain (sum - ∑ j ∈ e.D, rot (byPlace e.D (hv g (.turn kid)) j) (padsAt g e.D (.piece e.grp) sp j)))⟩
theorem do_finish {κ sp sum k P} (hk : m.keys κ = some k) (hd : k.done = none)
    (ok : ∀ j ∈ k.D, (hv g (.commit (.piece k.grp j) (sp j))).1 = k.ds j)
    (h : ∀ pk v F, pk = pkAt g rho A k.toOpening k.kid k.sum sp →
      v = tagAt g (s.pair m k.i) k.i k.grp k.D k.ds (k.vouch pk) (byPlace k.D (hv g (.turn k.kid))) sum →
      P v (m.afterFinish κ k pk v, { s with F := F })) : Does g (step (code A en tk) rho A (.finish κ sp sum)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need]
  refine ⟨k, hk, ?_⟩
  rw [hd, Option.elim_none, does_bind]
  refine does_pads ok ?_
  simp only [does_bind, Code.turns, does_map, does_pure]
  exact does_H (does_share fun F => h _ _ F rfl rfl)
theorem do_vouch {κ k d P} (hk : m.keys κ = some k) (hd : k.done = some d) (ok : k.made ∧ k.checked)
    (h : P () (m.afterVouch k d.1, s)) : Does g (step (code A en tk) rho A (.vouch κ)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_test, does_pure]; exact ⟨k, hk, d, hd, ok, h⟩
theorem do_check {κ tag k d P} (hk : m.keys κ = some k) (hd : k.done = some d) (hm : k.made)
    (ok : ∀ j ∈ k.D.erase k.i, Does g (tk m k j (.agree k.sum) (tag j)) s fun a t => a ∧ t = s)
    (h : P () (m.afterCheck κ k, s)) : Does g (step (code A en tk) rho A (.check κ tag)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_test, does_pure]
  refine ⟨k, hk, d, hd, hm, does_each (fun _ => True) (fun j => ?_) ⟨fun _ => trivial, h⟩⟩
  by_cases hj : j ∈ k.D.erase k.i
  · rw [if_pos hj]; exact (ok j hj).mono fun a t h => ⟨eq_true h.1, h.2⟩
  · rw [if_neg hj, does_pure]; exact ⟨rfl, rfl⟩
/-- A true tag passes the parties' own test. -/
theorem does_take {k j x tag} (ok : hv g (.pair (s.pair m k.i j) (.tag k.kid j k.i x)) = tag) :
    Does g ((real A).take m k j x tag) s fun a t => a ∧ t = s :=
  (does_bind _ _).2 (does_paired ((does_pure _).2 ⟨ok, rfl⟩))
theorem do_commit {κ k P} (hk : m.keys κ = some k) (h : ∀ sd w y, P ((hv g (.commit (k.token k.i) sd)).1, w)
    (m.afterCommit κ ((hv g (.commit (k.token k.i) sd)).1, w), { s with y := y, seed := update s.seed m.next sd })) :
    Does g (step (code A en tk) rho A (.commit κ)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_pure, code, real, does_up, at_sample, does_modify]
  exact ⟨k, hk, fun x => does_close fun sd w => h _ _ _⟩
def muAt (g : (z : Bytes ⊕ GIn G) → Low G z) (pk msg : Bytes) : Bytes := take 64 (fv g (take 64 (fv g pk) ++ msg))
theorem at_mu {pk msg} {P : Bytes × Secrets G → Prop} (h : P (muAt g pk msg, s)) :
    At g P (muOf (code A en tk).callH pk msg s) := h
theorem do_reveal {κ τ salt S L sum msg k d a P} (hk : m.keys κ = some k) (hd : k.done = some d) (ha : m.tokens τ = some a)
    (ok : RevealOk κ k a S L)
    (h : P (s.seed τ) (m.afterReveal κ τ k d.1 a msg ⟨k.kid, muAt g d.1 msg, salt, S, L, sum⟩, s)) :
    Does g (step (code A en tk) rho A (.reveal κ τ salt S L sum msg)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_test, does_lift]
  refine ⟨k, hk, d, hd, a, ha, ok, ?_⟩
  refine at_mu ?_
  simp only [code, real, does_bind, does_get, does_pure]; exact h
theorem do_answer {τ sd a ct k P} (ha : m.tokens τ = some a) (hb : a.bound = some ct) (hk : m.keys a.key = some k)
    (ok : ∀ j ∈ ct.S, (hv g (.commit (k.token j) (sd j))).1 = ct.L j) (h : ∀ z e, P z (m.afterAnswer τ a.key k ct e, s)) :
    Does g (step (code A en tk) rho A (.answer τ sd)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need]
  refine ⟨a, ha, ct, hb, k, hk, does_pads ok ?_⟩
  simp only [Code.spins, does_map]
  refine does_H (does_fips (does_fips (does_H ?_)))
  generalize hv g (.bind ..) = β
  simp only [code, real, does_bind, does_get, does_pure]
  refine does_each (fun j => if j ∈ ct.S.erase k.i then
    hv g (.pair (s.pair m k.i j) (.mask k.kid β (min k.i j) (max k.i j))) else 0) (fun j => ?_) (h _ _)
  by_cases hj : j ∈ ct.S.erase k.i <;> simp only [hj, if_true, if_false, does_pure, and_self]
  exact does_paired ⟨rfl, rfl⟩
theorem do_enter {grp i r ds sum v P} (ok : i ∉ G.C ∧ i ∈ r.D ∧ G.T ≤ #r.D)
    (h : Does g (en m m.next (Flurry.entered grp i r ds v) r (byPlace r.D (hv g (.turn r.kid))) sum v) s fun nu t =>
      P nu (m.afterEnter (Flurry.entered grp i r ds v) nu, t)) : Does g (step (code A en tk) rho A (.enter grp i r ds sum v)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_test, Code.turns, does_map, does_pure]
  exact ⟨ok, does_H h⟩
theorem does_enter {κ k r w sum v} {P : Dig → Secrets G → Prop} (ok : v = tagAt g (s.pair m k.i) k.i k.grp k.D k.ds r w sum)
    (h : ∀ nu F, P nu { s with F := F }) : Does g ((real A).enter m κ k r w sum v) s P := by
  simp only [real, does_bind, does_test, does_up, at_sample]
  exact does_share fun F => ⟨ok.symm, fun nu => h nu F⟩
theorem do_give {κ j nu γ k P} (hk : m.keys κ = some k) (ok : k.checked ∧ ∀ l, γ ≤ k.budget l)
    (h : P (hv g (.pair (s.pair m k.i j) (.tag k.kid k.i j (.gift nu γ)))) (m.afterGive κ k j nu γ, s)) :
    Does g (step (code A en tk) rho A (.give κ j nu γ)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_test, does_pure]
  exact ⟨k, hk, ok, does_paired h⟩
/-- Take on entries that all pass. -/
theorem do_take {κ J γ tag k nu P} (hk : m.keys κ = some k) (hn : k.nu = some nu)
    (ok : ∀ j ∈ J, Does g (tk m k j (.gift nu (γ j)) (tag j)) s fun a t => a ∧ t = s)
    (h : P (fun l => k.budget l + gain G.T k.i J γ) (m.afterTake κ k fun l => k.budget l + gain G.T k.i J γ, s)) :
    Does g (step (code A en tk) rho A (.take κ J γ tag)) (m, s) P := by
  refine does_step ?_
  simp only [inner, does_bind, does_need, does_pure]
  refine ⟨k, hk, nu, hn, does_each (fun j => j ∈ J) (fun j => ?_) ?_⟩
  · by_cases hj : j ∈ J
    · rw [if_pos hj]; exact (ok j hj).mono fun a t h => ⟨by simp [h.1, hj], h.2⟩
    · rw [if_neg hj, does_pure]; simp [hj]
  · have : roomAfter k γ (fun j => j ∈ J) = fun l => k.budget l + gain G.T k.i J γ := by
      funext l; simp [roomAfter]
    rw [this]; exact h
end Flurry.Wit
