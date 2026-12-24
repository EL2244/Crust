import Refine.Seed.Witness.Play
import Refine.Seed.Proof.SessionRound

/-! # The game on the public calls can be played to a final root and a tested seed

The adversary of Refine.Seed.Witness.Play draws no complaint, so the wrapper keeps nothing back from it. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Play

open Aeneas Aeneas.Std varve Classical Finset Common Refine.Seed.Session Refine.Seed.Session.Proof
open Refine.Seed.SessionTop Refine.Seed.SessionRound
open Refine.Seed.SessionTop.Proof.Wrap (ev ev_bind ev_call ev_pure ev_map Plain law_ev)
open Refine.Seed.SessionTop.Proof.Machine (Kept)
open Refine.Seed.SessionTop.Proof.Cells (qz)
attribute [local irreducible] rising

variable {Pr α β : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {ρ : F → Pr} (y : CDraws st G) (real : Bool)

/-- No round on the path of the program gives a thin statement. -/
def Clear : Adversary st G α → List (CCall st G) → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask c k, cs => (∀ π b, c = .round π b → ¬ Kept st ((worldOf y cs).reply real (.round π b))) ∧
      Clear (k ((worldOf y cs).reply real c)) (c :: cs)

variable {y real}
theorem clear_bind {p : Adversary st G α} {f : α → Adversary st G β} {cs} (h : Clear y real p cs)
    (hf : Clear y real (f (ev (host y real) p cs).1) (ev (host y real) p cs).2) : Clear y real (p >>= f) cs := by
  induction p generalizing cs with
  | ret => exact hf
  | draw => exact h.elim
  | ask c k ih => exact ⟨h.1, ih _ h.2 hf⟩

theorem ev_screen {p : Adversary st G α} {cs} (h : Clear y real p cs) :
    ev (host y real) (p.serve screen ∅) cs = (((ev (host y real) p cs).1, ∅), (ev (host y real) p cs).2) := by
  induction p generalizing cs with
  | ret => rfl
  | draw => exact h.elim
  | ask c k ih =>
    have : ev (host y real) (screen c ∅) cs = (((worldOf y cs).reply real c, ∅), c :: cs) := by
      cases c <;> first | rfl | skip
      unfold screen
      dsimp only
      rw [if_neg (notMem_empty _), ev_map, ev_call]
      exact congrArg (·, _) (if_neg (h.1 _ _ rfl))
    show ev _ (screen c ∅ >>= _) cs = _
    rw [ev_bind, this]
    exact ih _ h.2

theorem plain_serve {p : Adversary st G α} (h : Plain p) (s) : Plain (p.serve screen s) := by
  induction p generalizing s with
  | ret => trivial
  | draw => exact h.elim
  | ask c k ih => exact (SessionRound.Proof.plain_screen c s).bind fun r => ih _ (h _) _

theorem play_draws {𝒜 : Adversary st G α} {ℬ : Adversary st G β} (h : Plain 𝒜) (h' : Plain ℬ) (P : CDraws st G → Prop) :
    cPlay real 𝒜 (fun _ y _ => P y) = cPlay real ℬ fun _ y _ => P y := by
  have l : ∀ {γ : Type} {p : Adversary st G γ}, Plain p → ∀ y : CDraws st G,
      lawWith (fun c cs => PMF.pure ((worldOf y cs).reply real c, c :: cs)) p [] =
      PMF.pure (ev (host y real) p []) := fun h y => law_ev (host y real) h []
  simp only [cPlay, _root_.Seed.chance, l h, l h', PMF.pure_map]

theorem finish_clear (u : ViewN) (bs cs) : Clear y real (finish ρ u bs) cs := by
  refine clear_bind (p := call _) ⟨nofun, trivial⟩ (clear_bind (p := call _) ⟨nofun, trivial⟩ ?_)
  generalize ev _ _ _ = m
  dsimp only
  split
  · trivial
  · exact clear_bind (p := call _) ⟨nofun, trivial⟩ (clear_bind (p := call _) ⟨nofun, trivial⟩ trivial)

theorem ev_shield {p : Adversary st G α} (h : Clear y real p []) : ev (host y real) (shield p) [] = ev (host y real) p [] := by
  rw [shield, ev_map, ev_screen h]

variable (ρ) in
/-- Each party gave a last reply and the test of the seed was answered; a table is final with at most f parties corrupt,
and it is the table of each party's state. -/
def Through (a : Option Key) (y : CDraws st G) (g : Ghost y.1.1) : Prop :=
  a.isSome ∧ ∃ t, (t, true) ∈ g.σ.fixed ∧ ∀ j ∈ party st, (g.σ.mem (ρ j)).table = some t

variable (ok : Ok st G)
include ok

theorem no_complaint {k : ℕ} (hk : k < 8) (j : F) (h : (reply ρ y k j).getD 4 0 = 3) : ¬ Thin st (reply ρ y k j) := by
  obtain rfl : k = 2 := by
    have : number (state ρ y (k + 1) j).last = 3 := h
    rw [number_at] at this
    split at this <;> omega
  obtain ⟨id, e⟩ : ∃ id : F → Dig, body ρ y 2 j = (rising (party st)).flatMap fun i => 1 :: Log.bytesOf (id i) := by
    refine ⟨fun i => (qz y.1.2 y.1.1).id (Honest.run (qz y.1.2 y.1.1) (envs ρ y)) i (Honest.deal (qz y.1.2 y.1.1) (envs ρ y) i), ?_⟩
    show List.flatMap _ _ = _
    rw [SessionTop.Proof.Cells.Back.members_down, dom_joins (by omega)]
    refine List.flatMap_congr fun i hi => ?_
    rw [Honest.all_pos _ (mem_rising.1 hi)]
    rfl
  refine fun t => t.1 (List.countP_eq_zero.2 fun m hm c => ?_)
  have := Guard.block_getD (rising (party st)) (fun i => 1 :: Log.bytesOf (id i)) 49 (fun _ _ => by simp [Log.bytesOf]) m
    (by rw [rising_length, (sizes ok.2.1).1]; exact List.mem_range.1 hm) 0 (by omega)
    (Log.frame ((signature ρ y 2 j).getD []))
  have c := (of_decide_eq_true c).2
  rw [show reply ρ y 2 j = (Log.frame (head ρ y 2 j)).take 6 ++ (body ρ y 2 j ++ Log.frame ((signature ρ y 2 j).getD [])) from by
    show Log.frame ([_, _] ++ [] ++ body ρ y 2 j) ++ _ ++ [] = List.take 6 (Log.frame ([_, _] ++ [] ++ body ρ y 2 j)) ++ _
    simp [Log.frame], List.getD_append_right _ _ _ _ (by simp), e] at c
  have l : ((Log.frame (head ρ y 2 j)).take 6).length = 6 := by
    show (List.take 6 (Log.frame ([_, _] ++ [] ++ body ρ y 2 j))).length = _
    simp [Log.frame]
  rw [l, Nat.add_sub_cancel_left, ← Nat.add_zero (49 * m), this] at c
  cases c

variable (hρ : ∀ j ∈ party st, G.point (ρ j) = j) (hS : Sound G)
include hρ hS

section Draw
variable (hL : Lucky ρ y) (ap : SessionTop.Apart st G (keysOf G y.2.1))
include hL ap

theorem turn_clear {k : ℕ} (hk : k < 8) {bs} (hb : Last ρ y k bs) : ∀ (l : List F), l.Nodup → ∀ (A : F → Prop) cs,
    (∀ j ∈ l, j ∈ party st ∧ ¬ A j) → Mid ρ y k A (worldOf y cs) →
    ¬ (worldOf y (ev (host y real) (turn ρ bs l) cs).2).ghost.met → Clear y real (turn ρ bs l) cs
  | [], _, _, _, _, _, _ => trivial
  | j :: l, nd, A, cs, hl, h, nm => by
    rw [turn, ev_bind, ev_call, ev_bind, ev_pure] at nm
    dsimp only [host] at nm
    obtain ⟨a, b⟩ := one (real := real) ok hρ hS hL ap hk (hl j (by simp)).1 (hl j (by simp)).2 hb h fun c => nm (met_ev _ _ c)
    refine ⟨fun π d e ⟨x, c, s, t⟩ => ?_, clear_bind (p := turn ρ bs l) (f := fun r => pure (clean _ :: r)) (turn_clear hk hb l (List.nodup_cons.1 nd).2 (fun i => A i ∨ i = j) _
      (fun i hi => ⟨(hl i (by simp [hi])).1, not_or.2 ⟨(hl i (by simp [hi])).2, fun e => (List.nodup_cons.1 nd).1 (e ▸ hi)⟩⟩) b nm) trivial⟩
    cases e
    rw [c] at a
    obtain rfl : x = _ := a
    exact no_complaint ok hk j s t

theorem turns_clear : ∀ k ≤ 8, ¬ (worldOf y (ev (host y real) (turns ρ k) []).2).ghost.met → Clear y real (turns ρ k) []
  | 0, _, _ => trivial
  | k + 1, hk, nm => by
    have hn := ok.2.1.2.1
    rw [turns, ev_bind] at nm
    have n := fun c => nm (met_ev _ _ c)
    obtain ⟨a, b⟩ := turns_ev ok hρ hS hL ap k (by omega) n
    exact clear_bind (turns_clear k (by omega) n) (turn_clear ok hρ hS hL ap (by omega) a (parties st) (parties_rises hn).nodup _ _
      (fun j hj => ⟨(mem_parties hn).1 hj, id⟩) b nm)

theorem deliverer_clear (u : ViewN) (nm : ¬ (worldOf y (ev (host y real) (deliverer ρ u) []).2).ghost.met) :
    Clear y real (deliverer ρ u) [] := by
  rw [deliverer, ev_bind] at nm
  refine clear_bind (turns_clear ok hρ hS hL ap 8 le_rfl fun c => nm (met_ev _ _ c)) (finish_clear u _ _)
end Draw

omit ok in
open _root_.Seed.Tree _root_.Seed.Session.Real in
/-- On the public calls the adversary gets through, but for the chance that a call fails and twice the term apart. -/
theorem public_reaches {secret} (fit : Fit st G secret) (real : Bool) (u : ViewN) :
    1 - cPlay real (deliverer (st := st) (G := G) ρ u) (fun _ y _ => ¬ Lucky ρ y) -
      2 * apart Pr st G (8 * st.n.val + 4) (8 * st.n.val) st.n.val ≤
      oPlay secret real (deliverer (st := st) (G := G) ρ u) fun a y O => Through ρ a y O.W.ghost := by
  have ok := fit.1
  have pl : Plain (shield (deliverer (st := st) (G := G) ρ u)) := (plain_serve (plain u) _).map
  have C := (abs_sub_le_iff.1 ((SessionRound.Proof.carries Pr _ st G _).2 secret fit real _ _ _ (counted (ρ := ρ) ok u) (Through ρ))).2
  have T := SessionTop.Proof.tied Pr _ st G ok real _ _ _ _ (counted (ρ := ρ) ok u)
  have N := play_ev (real := real) pl fun a y W => ¬ Through ρ a y W.ghost
  have got : ∀ y : CDraws st G, Lucky ρ y → SessionTop.Apart st G (keysOf G y.2.1) →
      ¬ (worldOf y (ev (host y real) (deliverer ρ u) []).2).ghost.met →
      Through ρ (ev (host y real) (shield (deliverer ρ u)) []).1 y
        (worldOf y (ev (host y real) (shield (deliverer ρ u)) []).2).ghost := fun y a b c => by
    obtain ⟨r1, t, r2, r3⟩ := reaches ok hρ hS a b u c
    rw [ev_shield (deliverer_clear ok hρ hS a b u c)]
    exact ⟨r1, t, r2, fun j hj => (r3 j hj).1⟩
  rw [play_ev (plain u), play_draws (plain u) pl] at T
  rw [play_draws (plain u) pl]
  generalize shield (deliverer (st := st) (G := G) ρ u) = ℬ at *
  set rep := fun (y : CDraws st G) cs c => (worldOf y cs).reply real c
  have play : ∀ E : Option Key → (y : CDraws st G) → World y → Prop, cPlay real ℬ E =
      (prob rep ℬ fun a y cs => E a y (worldOf y cs)).toReal := fun E => chance_list _ _ _
  simp only [play] at T N C ⊢
  rw [toReal_not] at N
  have := (ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono rep ℬ (E' := fun _ y _ => ¬ Lucky ρ y ∨
    ((worldOf y (ev (host y real) (deliverer ρ u) []).2).ghost.met ∨ ¬ SessionTop.Apart st G (keysOf G y.2.1)))
      fun a y cs (h : ¬ Through ρ _ y _) => by
        by_contra n
        simp only [not_or, not_not] at n
        exact h (got y n.1 n.2.2 n.2.1))).trans (toReal_or ..)
  unfold apart at C ⊢
  linarith

end Refine.Seed.Witness.Play
