import Ogive.Witness.Runs.Base
import Ogive.Proof.Adaptive.ThreeSteps
/-! # The steps of u call no keyed cell that the game refuses -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function Three
open Finset hiding image
open Rime.Live.Sign (ev ev_map ev_ite)
open Ogive.Adaptive (Avoids)
variable {f : Form} {Γ : Setting} {α β X Y : Type}

abbrev Own (p : Ogive.Code f Γ α) : Prop := Avoids {z | ∃ x, z = .inr (.inr x) ∧ ¬ x.Known} p
theorem gets_known {π : Plan} {Q σ : Type} {R : Q → Type} {h : Rel (Two (Ora.Reply (f := f) (Γ := π.Γ)) R) σ} {s : σ}
    (e : ∀ z, h (.inl z) s (ev zeros z.answer, s)) {p : Ogive.Code f π.Γ α} (o : Own p) : Gets h (within known p ()) s (ev zeros p) s := by
  induction p with
  | ret a => exact .pure
  | draw q k ih => exact .bind (.lift ⟨_, Rime.Live.Sign.any_mem q, rfl⟩) (ih _ (o _))
  | ask z k ih =>
    refine .bind (a := (zeros z, ())) ?_ (ih _ (o.2 _))
    rcases z with y | x | x
    · exact .map _ (gets_hashes e _)
    · exact .map _ (gets_hashes e _)
    · have := e (.inr (.inr x))
      rw [Ora.answer, if_pos (not_not.1 fun c => o.1 ⟨x, rfl, c⟩)] at this
      exact .map _ (.mk (.call this))
theorem own_H (x : Point f Γ) : Own (H x) := ⟨(by rintro ⟨_, ⟨⟩, -⟩), fun _ => trivial⟩
theorem own_fips (y : Bytes) : Own (fips y : Ogive.Code f Γ _) := ⟨(by rintro ⟨_, ⟨⟩, -⟩), fun _ => trivial⟩
theorem own_F {x : Keyed Γ} (h : x.Known) : Own (F x : Ogive.Code f Γ _) := ⟨(by rintro ⟨_, ⟨⟩, c⟩; exact c h), fun _ => trivial⟩
theorem own_stream (pid) {S : Seats f Γ} {g} (m : Γ.u ∈ S.group g) (x : Use Γ) : Own (stream pid S g x) := (own_F (x := .pool _ _) m).bind fun _ => own_H _
theorem own_sd (pid a K) : Own (sdOf Γ.u pid a K : Ogive.Code f Γ _) := (own_H _).bind fun _ => own_F (x := .tag ..) rfl
theorem own_picks (A t d₁) (l : Listed Y) (coin a n) : Own (picks (f := f) (Γ := Γ) A t d₁ l coin a n) :=
  (av_mapM (fun _ => Avoids.map _ (av_need fun _ _ => av_bind (own_H _) fun _ => av_bind
    ((av_each fun _ => own_fips _).bind fun _ => (av_each fun _ => (own_fips _).map _).bind fun _ => by trivial) fun _ => by trivial)) _).map _

/-- Each pool of the keeper has the set S and the place p. -/
def Sits (S : Seats f Γ) (p : Fin f.places) (k : Ogive.Keeper f Γ X Y) : Prop := ∀ pid P, k.pools pid = some P → P.S = S ∧ P.p = p
variable {S : Three.Seats Γ} {p : Fin 3} (hS : Seated .three S) (e : S p = Γ.u)
theorem own_own [Zero α] {x : Fin 3 → Three.Code Γ α} (h : ∀ c ≠ p + 1, Own (x c)) : Own (own p x) := av_each fun c => av_ite (fun _ => by trivial) (h c)
theorem own_staged [Zero α] {l : List β} {x : Fin 64 → β → Three.Code Γ α} (h : ∀ m y, Own (x m y)) : Own (staged l x) :=
  av_each fun m => av_elim trivial fun y _ => h m y
include hS e
theorem mine {c : Fin 3} (m : c ≠ p + 1) : Γ.u ∈ S.group c := (Adaptive.own_iff hS e c).2 m
theorem own_pieces (pid) {P : Three.Pool Γ} (h : P.S = S ∧ P.p = p) (st) : Own (pieces pid P st) := by
  obtain ⟨rfl, rfl⟩ := h
  refine own_own fun c m => own_staged fun _ _ => ?_
  rw [piece, Adaptive.last_eq hS e, if_neg m, loose, if_neg (show ¬ Hidden _ _ from not_not.2 (mine hS e m))]; trivial
theorem own_claim (pid) {P : Three.Pool Γ} (h : P.S = S ∧ P.p = p) (d st told claimed n) : Own (claim pid P d st told claimed n).run :=
  av_test fun _ => av_bind (av_lift (own_pieces hS e pid h st)) fun _ => av_lift (own_H _)
variable {k : Three.Keeper Γ} (hk : Sits S p k)
include hk
theorem own_commit (A pid a K) : Own (commit A Γ.u k pid a K) := by
  refine av_elim trivial fun P c => (own_sd ..).bind fun _ => (own_H _).bind fun _ => av_elim trivial fun _ _ => Avoids.bind ?_ fun _ => by trivial
  obtain ⟨rfl, rfl⟩ := hk _ _ (Option.filter_eq_some_iff.1 c).1
  refine av_oEach fun t => av_oEach fun g => ?_
  split_ifs with c
  · have m : Γ.u ∈ P.S.group g := e ▸ Ogive.Adaptive.mem_group c.2
    refine av_bind ((own_stream _ m _).map _) fun _ => ?_
    rw [if_pos rfl]
    exact av_bind (Avoids.bind (own_stream _ m (.noise _ _)) fun o => by cases o <;> trivial) fun _ => by trivial
  · trivial
theorem own_score (A t s d₁ r) : Own (score A t s k d₁ r) := by
  refine av_orElse (av_need fun l _ => av_need fun P c => av_bind ?_ ?_)
  · obtain ⟨pid, mu, places, pb, ph⟩ := l
    cases r <;> cases ph <;> try trivial
    · obtain ⟨rfl, rfl⟩ := hk _ _ c
      exact av_bind (av_lift (own_own fun g m => Avoids.map _ (av_each fun _ => av_ite (fun _ => own_stream _ (mine hS e m) _) fun _ => by trivial)))
        fun _ => av_test fun _ => av_bind (av_lift (own_H _)) fun _ => by trivial
    · exact av_bind (own_claim hS e _ (hk _ _ c) ..) fun _ => by trivial
  rintro ⟨n, kit, coin, d₂, d, done⟩
  have pc := own_pieces hS e l.pid (hk _ _ c)
  obtain ⟨rfl, rfl⟩ := hk _ _ c
  have k₀ : ∀ p : Fin 3, p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by decide
  have pv (d₂ l' kit) {g} (m : g ≠ P.p + 1) : Own (veils l.pid P d₂ l' kit g) := own_staged fun _ _ => own_stream _ (mine hS e m) _
  refine av_test fun _ => av_lift ((own_H _).bind fun _ => (own_picks ..).bind fun _ => (own_H _).bind fun _ =>
    (own_own fun g m => own_staged fun _ _ => Avoids.bind ?_ fun _ => Avoids.bind
      (((own_stream _ (mine hS e m) _).map _).bind fun _ => (own_stream _ (mine hS e m) _).bind fun _ => by trivial) fun _ => by trivial).bind fun _ =>
    (own_own fun g m => own_stream _ (mine hS e m) _).bind fun _ => (pv _ _ _ (k₀ _).1).bind fun _ => (pv _ _ _ (k₀ _).2).bind fun _ =>
    (pc _).bind fun _ => by trivial)
  rw [mask, if_neg (show ¬ Hidden _ _ from not_not.2 (mine hS e m))]; trivial
theorem own_release (A s d₁ n told) : Own (release A s Γ.u k d₁ n told) := by
  refine av_orElse (av_need fun l _ => av_need fun P c => ?_)
  obtain ⟨pid, mu, places, pb, _ | _ | _⟩ := l <;> try trivial
  refine av_test fun _ => av_need ?_
  rintro ⟨called, x, pk⟩ -
  refine av_bind (own_claim hS e _ (hk _ _ c) ..) fun _ => av_lift ?_
  obtain ⟨rfl, rfl⟩ := hk _ _ c
  have k₀ : ∀ l p : Fin 3, l ≠ p → l + 1 ≠ p + 1 := by decide
  exact (own_H _).bind fun _ => (own_H _).bind fun _ =>
    ((own_F (x := .seal ..) (.inl e)).bind fun _ => (own_F (x := .seal ..) (.inl e)).bind fun _ => by trivial).bind fun _ =>
    (own_own fun g m => ((own_stream _ (mine hS e m) _).map _).map _).bind fun _ =>
    (own_F (x := .common ..) (mem_image.2 ⟨_, mem_univ _, e⟩)).bind fun _ => (own_H _).bind fun _ => (own_H _).bind fun _ =>
    (av_each fun l => av_ite (fun _ => by trivial) fun m => (own_F (x := .seal ..) (.inr e)).bind fun _ =>
      (own_stream _ (mine hS e (k₀ _ _ m)) _).bind fun _ => by trivial).bind fun _ => by trivial
theorem own_list (pk r) : Own (Three.list k pk r).run := by
  unfold Three.list Ogive.list
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine av_need fun P c => av_test fun _ => av_need fun _ _ => av_test fun _ => av_bind (av_lift ?_) fun _ =>
    av_bind (av_lift (own_H _)) fun _ => av_test fun _ => av_bind (av_lift ?_) fun _ => by trivial
  · exact (own_fips _).bind fun _ => (own_fips _).bind fun _ => trivial
  obtain ⟨rfl, rfl⟩ := hk _ _ c
  exact own_own fun g m => own_stream _ (mine hS e m) _
/-- The moves that address a party and read its keeper. -/
def Asks : Move Γ → Prop | .deal _ | .pool .. | .toss .. | .keep .. => False | _ => True
theorem own_alone (a s) {m : Move Γ} (hm : Asks m) (i : Adaptive.party m = Γ.u) : Own (Adaptive.alone a (some s) k m) := by
  refine Avoids.map _ ?_
  cases m with
  | commit j => obtain rfl : j = _ := i; exact (own_commit hS e hk ..).map _
  | «open» j =>
    obtain rfl : j = _ := i
    refine (av_orElse (av_need fun _ _ => av_bind (av_lift (own_sd ..)) fun _ => av_bind (av_lift (own_H _)) fun _ => av_test fun _ =>
      av_bind (av_lift (own_H _)) fun _ => av_bind (av_lift (av_each fun _ => ?_)) fun _ => av_bind (av_lift (av_each fun _ => ?_)) fun _ => by trivial)).map _
    · exact av_ite (fun _ => own_F (x := .gate ..) (.inr rfl)) fun _ => trivial
    · exact av_ite (fun _ => own_F (x := .gate ..) (.inl rfl)) fun _ => trivial
  | take j pid b =>
    refine (av_orElse (av_need fun _ _ => ?_)).map _
    rcases k.blocks (pid, b) with _ | _ | _ <;> try trivial
    exact av_test fun _ => av_bind (av_oEach fun _ => av_bind (av_lift (own_H _)) fun _ => av_test fun _ => by trivial) fun _ => by trivial
  | list => exact av_orElse (av_need fun _ _ => av_bind (own_list hS e hk ..) fun _ => by trivial)
  | score => exact (own_score hS e hk ..).map _
  | release j => obtain rfl : j = _ := i; exact (own_release hS e hk ..).map _
  | reclaim => trivial
  | _ => exact hm.elim
end Ogive.Witness.Runs
