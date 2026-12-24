import MoulinUnaided.Carries.Proof.Honest.Pad
import MoulinUnaided.Carries.Proof.Honest.SmallReach
import MoulinUnaided.Carries.Proof.Played.Engine
import MoulinUnaided.Proof.Played.EngineRelayed
/-! # A key generation and a resharing pass on the whole network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
open Witness (takes)
variable {G : Setup} {Γ : Suite G}

attribute [local irreducible] cell uncell evened padOf honestRunC Calm.keptOfC Calm.openedC Tape.replayC Tape.GoesC Engine.Witness.ran in
theorem ends_flatC {t : Task G} {ρ : Rules G} {n} (hG : G.Ok) (ht : t.Ok) (hL : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) {z}
    (hz : ∀ (D : Scene G) g x, Start D → D.t = t → D.L = ρ.lay t → fresh D x = z → ¬ Halts D g x) :
    EndsC (scene ρ (lone fun k => uncell fun c => z (k, c)) t) fun _ _ => True := fun v hv => by
  obtain ⟨i, hi⟩ := Small.old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => z (k, c)
  have mem (j : Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  let D := scene ρ (lone y) t
  let τ (j : Party G) : Tape G := plainTape (if j = i then 1 else 0) 0
  have hτ (j) := (nulls G j 0 rfl _ (mem j)).1
  have hD : Start D := ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz D 0 (fun j => (τ j).x) hD rfl rfl (funext fun x => by
    refine (sum_congr rfl (g := fun j => if j = i then z x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos (show i ∈ D.t.old from hi)])
    refine (congrArg (cell · x.2) (phase_plain D (y := y) rfl (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    exacts [cell_uncell _ _, cell_zero _]))
  obtain ⟨b, hb⟩ : ∃ b, Calm.openedC D (fun j => (τ j).x) = b := ⟨_, rfl⟩
  let X : Crew G := ⟨fun j => { τ j with pad := evened t.old (fun j => padOf (v j b)) j }, fun _ _ => (0, 0, 1, 0), 0⟩
  have h : Calm.EvenC X D := ⟨ownRC, sums_hold, hD, fun j _ => (rangedOf G j _ (hτ j)).toSized.padded _, sum_evened ⟨i, hi⟩ _⟩
  have e := h.named_eq (skip := ∅) (v := v) (fun j _ => by
    rw [show Calm.openedC D (fun j => (X.τ j).x) = b from hb]; exact cong_evened (hv b) j) (by simp) (by simp)
  have c0 := coins_plain X D rfl
  rw [Calm.outcomeC, show (X.ran D).1 = some out from ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goesC
    ((goes_padC (τ j) _ j _ _).2 (goes_plainC _ j (by rw [late_c1C, c0]) (late_laneC _ _ c0) (mem j) _ _))] at e
  refine ⟨Calm.keptOfC X D out, out, ?_, fun j hj => by unfold Calm.keptOfC; rw [if_pos hj], trivial⟩
  rw [lifts_namedC, PMF.mem_support_bind_iff]
  refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨X.c, PMF.mem_support_uniformOfFintype _, (congrArg (_ ∈ PMF.support ·) (Eq.trans ?_ e)).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
  simp only [X, D, y, replay_padC]
attribute [local irreducible] crs matrix Common.each in
theorem winsC {ρ : Rules G} {L : Limits} (Φ : Wider Γ) (y) {A : Crs G → Player (takes G).face Γ Bool} {w log}
    (p : Walk (top (F := (takes G).face) (fun y => Φ.F default y.2) (fun _ => True) ()) ((A (lone y)).serve (linesC Φ ρ L (lone y)) .init) [] (true, w) log) :
    0 < wholeChanceC Φ ρ L ((takes G).after ρ.lay) fun x => A x.2 := by
  have hs := lone_mem (G := G) y
  have hW : (lone (G := G) y).W = 0 := rfl
  generalize lone (G := G) y = s at p hs hW
  let K := (takes G).after ρ.lay
  let h : Host (Two K.V fun _ : Handle G × (Input G Piece Piece ⊕ PadInput G) => (Γ.Tag × Dealt) × Pad) Unit :=
    still (flatly (fun z => z.elim) Φ.F)
  obtain ⟨u, m, -⟩ := p.unserve.sim (h' := MoulinUnaided.Played.atop h fun x (t : Whole Γ × K.σ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (linesC Φ ρ L s x t.1).serve (EngineWire.atop K) t.2) (I := fun w u => u.1.1 = w.1)
    (fun x w r w₁ u i m => by
      obtain ⟨k, m, -⟩ := Walk.sim (h' := MoulinUnaided.Played.atop h (EngineWire.atop K)) (I := fun _ _ => True) (fun x _ r _ k _ m => by
        rcases x with (x | ⟨ex, l⟩ | ⟨v, e⟩) | y
        · exact m.elim
        · exact ⟨k, .draw r m.1 (.ret _ _), trivial⟩
        · obtain ⟨⟨⟨⟩, c⟩, _⟩ := k
          have e' (o) : (takes G).handOver v o ((), c) = pure (some (), (), c) := if_pos trivial
          refine ⟨(((), c), ()), ?_, trivial⟩
          show Walk h (Prog.via _ ((takes G).handOver v e ((), c))) _ _ _
          rw [e', m.1]; exact .ret _ _
        · exact ⟨k, .ask _ () rfl (m.2.1 ▸ .ret _ _), trivial⟩) m (u.1.2, ()) trivial
      exact ⟨((w₁.1, k.1), ()), by rw [MoulinUnaided.Played.atop, i]; exact m.serve.map _, rfl⟩) ((.init, (), []), ()) rfl
  refine Walk.pos (g := fun x => x.elim) (fun x => x.elim) (keyed ?_)
  refine Walk.bind (a := s) (s' := ()) (Walk.bind (a := s) (s' := ()) ?_ (Walk.bind (.sample Witness.matrices_zero ()) ?_))
    (Walk.bind (a := ((), (), [])) (.ret _ ()) ?_)
  · exact walk_of_path (Witness.path_draws _ s (by rwa [lawM_string]))
  · rw [show (fun j => nth (0 : Matrices) (G.point j - 1)) = s.W by rw [hW]; funext j; unfold nth; split_ifs <;> rfl]; exact .ret _ _
  · exact Walk.bind m.serve ((congrArg (fun a => Walk h (.ret (true = true)) () a ()) (eq_self true)).mp (.ret _ _))
theorem ends_laidC {Z : Joined.Members} {C R} (n) (ok : Z.Ok C) {t : Task (Z.setup C R)} (ht : t.Ok) :
    EndsC (scene (Joined.rules n) (lone fun _ => uncell fun _ => -1) t) fun _ _ => True :=
  ends_flatC (ρ := Joined.rules n) (z := fun _ => -1) (Joined.setup_ok ok) ht (Joined.rules_ok n _ ht) (Joined.Witness.programs ht).1
    (Moulin.Proof.Wit.lives_minus ht (Proof.Placing.placingOk _ (by
      obtain ⟨_ | ⟨S, ρ, no, K⟩ | _⟩ := t
      · trivial
      · have := ht.2
        exact ⟨by omega, by omega⟩
      · trivial)) _)
theorem relayedC : RelayedC := fun Z C R n ρ Γ Φ L ok hR hn ht e hL => by
  obtain ⟨Idle, i₀, go⟩ := playsC _ (takes _).face Γ Φ (Joined.rules n) L (lone fun _ => uncell fun _ => -1)
  obtain ⟨a, out, e, w', d, _, -, -, -, -, -, -, -, p⟩ := go (fun y => Φ.F default y.2) (fun _ => True) _ _ _ _ 14 _ (Joined.setup_ok ok) ht i₀ id
    (fun _ => ⟨hR, hL⟩) ((Nat.zero_add _).trans_le (((card_le_univ _).trans_eq (Fintype.card_fin _)).trans hn)) (if_pos e.symm)
    (Joined.rules_ok n _ ht) (Joined.Witness.programs ht).1 (fun _ _ _ _ _ => trivial) (ends_laidC n ok ht)
  exact winsC Φ _ (A := fun s => sessionC Φ ⟨.make ρ⟩ 0 s (Joined.rules n) 21 (fun _ => ()) >>= fun a => pure a.1.isSome) (by
    rw [serve_seq]
    exact (p (fun _ => ()) () []).bind (.ret _ _))
theorem rehandedC : RehandedC := fun Z C R n ρ ρ' S no Γ Φ L ok hR hn ht ht' e hL hno => by
  have few (T : Finset (Fin Z.n)) : #T ≤ Z.n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨Idle, i₀, go⟩ := playsC _ (takes _).face Γ Φ (Joined.rules n) L (lone fun _ => uncell fun _ => -1)
  obtain ⟨a, out, e₁, w, d, _, -, -, -, -, i₁, len, seed, p⟩ := go (fun y => Φ.F default y.2) (fun _ => True) _ _ _ _ 14 _ (Joined.setup_ok ok) ht i₀ id
    (fun _ => ⟨one_pos.trans hR, one_pos.trans hL⟩) ((Nat.zero_add _).trans_le ((few _).trans (by show _ ≤ n; omega))) (if_pos e.symm)
    (Joined.rules_ok n _ ht) (Joined.Witness.programs ht).1 (fun _ _ _ _ _ => trivial) (ends_laidC n ok ht)
  replace len := len.trans ((Nat.zero_add _).trans crowd_length.symm)
  obtain ⟨a', out', e₂, w', d', _, -, -, -, -, -, -, -, p'⟩ := go (fun y => Φ.F default y.2) (fun _ => True) w _ _ ⟨.hand S ρ no ρ'⟩ 2 _
    (Joined.setup_ok ok) ht' i₁ (by rintro (c | c) <;> cases c) (fun _ => ⟨hR, hL⟩)
    ((add_le_add (len.trans_le (crowd_length.trans_le (few _))) (few _)).trans (by show _ ≤ n; omega))
    (by
      simp only [Desk.matrices, hno, seed ρ rfl, Option.map_some]
      exact congrArg some (funext fun j => by unfold nth; split_ifs <;> rfl))
    (Joined.rules_ok n _ ht') (Joined.Witness.programs ht').1 (fun _ _ _ _ _ => trivial) (ends_laidC n ok ht')
  rw [len] at p'
  refine winsC Φ _ (A := fun s => sessionC Φ ⟨.make ρ⟩ 0 s (Joined.rules n) 21 (fun _ => ()) >>= fun a =>
    sessionC Φ ⟨.hand S ρ no ρ'⟩ (crowd ⟨.make ρ⟩).length s (Joined.rules n) 9 (fun _ => ()) >>= fun b => pure (a.1.isSome && b.1.isSome)) (by
      rw [serve_seq]
      exact (p (fun _ => ()) () []).bind (by rw [serve_seq]; exact (p' (fun _ => ()) () _).bind (.ret _ _)))
end MoulinUnaided.EngineWire.Played
