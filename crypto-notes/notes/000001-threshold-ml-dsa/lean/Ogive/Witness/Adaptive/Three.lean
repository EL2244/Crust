import Ogive.Witness.Adaptive.Base
import Ogive.Witness.ThreeRun
/-! # Three signers sign with nobody corrupt -/
noncomputable section
namespace Ogive.Three.Adaptive
open Classical Function Common Common.Hop Ogive.Adaptive Witness Witness.Adaptive
variable {Γ : Setting}
attribute [local irreducible] Common.each

/-- The calls that leave the party u alone and name the pieces zero. -/
def Away : Ora .three Γ ⊕ Move Γ → Prop
  | .inl (.inr (.inr _)) => False | .inl _ => True
  | .inr (.deal rest) => rest = 0 | .inr (.pool S ..) => ∀ p, S p ≠ Γ.u | .inr (.toss ..) => True | .inr m => party m ≠ Γ.u
def Apart (σ : State Γ) : Prop := ∀ pid, ∀ P ∈ σ.making pid, ∀ p, P.S p ≠ Γ.u
def Calm (g : Table .three Γ) (w : Ground Γ) (w' : World Γ) : Prop := ∃ τ, w = (w'.1, some 0, τ) ∧ w'.2.1 = (fun _ => some 0) ∧ w'.2.2.bad = none ∧
  Link (u := Γ.u) g w'.2.2 τ ∧ τ.log = w'.2.2.log.map (Entry.recast Γ.u) ∧ Apart w'.2.2
theorem cellKits_away {S : Seats Γ} (h : ∀ p, S p ≠ Γ.u) (pid) (x y : Named Γ) : cellKits Γ.u Γ.u pid S x = cellKits Γ.u Γ.u pid S y := by
  have no (c : Fin 3) : Γ.u ∉ S.group c := fun m => by obtain ⟨p, -, e⟩ := Finset.mem_image.1 m; exact h p e
  simp only [cellKits, kitOf, no, not_false_eq_true, if_true]
theorem apart_update {σ σ' : State Γ} (h : Apart σ) {pid P} (e : σ'.making = update σ.making pid P) (n : ∀ y ∈ P, ∀ p, y.S p ≠ Γ.u) : Apart σ' := fun pid' y hy => by
  rw [e] at hy
  by_cases c : pid' = pid
  · subst c; rw [update_self] at hy; exact n y hy
  · rw [update_of_ne c] at hy; exact h _ y hy
theorem calm_step {g : Table .three Γ} {a} {σ : State Γ} {τ : Three.State Γ} (b : σ.bad = none) (h : Link (u := Γ.u) g σ τ)
    (l : τ.log = σ.log.map (Entry.recast Γ.u)) (far : Apart σ) (c) (hc : Away c) :
    Both (fun (r' : Three.Reply Γ c × World Γ) (r : Three.Reply Γ c × Ground Γ) => r.1 = r'.1 ∧ Calm g r.2 r'.2)
      (fixed g ((lift c).serve (cellHost Γ.u) (a, fun _ => some 0, σ))) (fixed g (ground c (a, some 0, τ))) := by
  have stay {σ' τ'} (h' : Link (u := Γ.u) g σ' τ') (s : Stays σ σ' τ τ') (far' : Apart σ') : Calm g (a, some 0, τ') (a, fun _ => some 0, σ') := by
    obtain ⟨n, e₁, e₂⟩ := s.log
    exact ⟨τ', rfl, rfl, s.bad.trans b, h', by dsimp only; rw [e₁, e₂, l, List.map_append], far'⟩
  have same : Stays σ σ τ τ := ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩
  have kept {σ' : State Γ} (e : σ'.making = σ.making) : Apart σ' := fun pid => e ▸ far pid
  rcases c with z | mv
  · simp only [lift, serve_call, cellHost, host, ground]
    refine both_recast Γ.u g (Both.evals (noDraw_map _ (noDraw_shown _ _)) (noDraw_map _ (noDraw_answer _)) ?_)
    rw [eval_map, eval_map, pull_self]
    rcases z with y | y | y
    exacts [⟨rfl, stay h same far⟩, ⟨rfl, stay h same far⟩, hc.elim]
  by_cases hm : Asks mv
  · have ne : party mv ≠ Γ.u := by cases mv <;> first | exact False.elim hm | exact hc
    have := (both_request h a (fun _ => some 0) (some 0) hm rfl fun e => (ne e).elim).map (k := fun r => (r.1, a, fun _ => some 0, r.2))
      (k' := fun r => (mv.back Γ.u r.1, a, some 0, r.2)) (Rel' := fun r' r => r.1 = r'.1 ∧ Calm g r.2 r'.2) fun r r' y => ⟨y.1.symm, stay y.2.1 y.2.2.1 (kept y.2.2.2)⟩
    rw [← fixed_recast] at this
    cases mv <;> (try cases ‹Request Γ›) <;> first | exact False.elim hm | (simp only [lift, serve_call]; exact this)
  cases mv with
  | deal rest =>
    obtain rfl : rest = 0 := hc
    simp only [lift, serve_map, serve_call, cellHost, host, ground, answer, Three.answer, h.dealt]
    refine Both.pure ?_
    by_cases d : σ.dealt
    · simp only [if_pos d]; exact ⟨rfl, stay h same far⟩
    simp only [if_neg d, b, Option.not_mem_none, false_imp_iff, implies_true, if_true, Option.isSome_some, Option.getD_some, Option.map_some]
    refine ⟨trivial, _, rfl, rfl, rfl, ⟨nofun, rfl, ?_, h.attempts, h.making, fun i e => h.keepers i (b ▸ e), fun _ => h.empty b⟩, l, far⟩
    exact congrArg (fun s => Option.filter (Checked ·) (some s)) (update_eq_self Γ.u (0 : Γ.Party → Pair))
  | pool S J J' =>
    simp only [lift, serve_call, cellHost, host, ground]
    refine both_recast Γ.u g ((both_pool h a _ _ S J J').map ?_)
    rintro ⟨_ | pid, σ'⟩ r' y
    · exact ⟨y.1.symm, stay y.2.1 y.2.2.1 (kept y.2.2.2)⟩
    have up := y.2.2.2
    dsimp only [Option.elim] at up
    refine ⟨y.1.symm, stay y.2.1 y.2.2.1 (apart_update far up fun P e => ?_)⟩
    cases m : σ.making pid with
    | none => rw [m] at e; cases e; exact hc
    | some P' => rw [m] at e; cases e; exact far pid _ m
  | toss pid named =>
    have := (both_toss h a (some 0) pid named).map (k := fun r => (r.1, a, fun _ => some (0 : Pair), r.2)) (k' := fun r => (r.1, a, some 0, r.2))
      (Rel' := fun r' r => r.1 = r'.1 ∧ Calm g r.2 r'.2) fun r r' y => ⟨y.1.symm, stay y.2.1 y.2.2.1 (by
        rcases y.2.2.2 with e | ⟨toss, P, -, m, e⟩
        exacts [kept e.2, apart_update far e fun _ c => by cases c; exact far pid P m])⟩
    simp only [lift, serve_call, cellHost, ground]
    have sub (P) (e : (σ.making pid).filter (fun P => P.tossed.isNone ∧ σ.attempts + P.J ≤ Γ.Qa) = some P) : ∀ p, P.S p ≠ Γ.u :=
      far pid P (Option.filter_eq_some_iff.1 e).1
    generalize (σ.making pid).filter _ = o at this sub ⊢
    cases o <;> simp -implicitDefEqProofs only [b, Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none, Option.elim_none, Option.elim_some, _root_.map_bind, map_pure,
      bind_map_left] at this ⊢
    · exact this
    · exact Both.skipLeft _ fun z => cellKits_away (sub _ rfl) pid named (listed z) ▸ this
  | keep i pid =>
    simp only [lift, serve_call, cellHost, host, ground]
    refine both_recast Γ.u g ((both_keep h a _ _ pid fun e => (hc e).elim).map fun r r' y => ?_)
    exact ⟨trivial, stay y.1 y.2.1 (kept y.2.2)⟩
  | _ => exact (hm trivial).elim
/-- If each piece is zero, an adversary that leaves u alone has at least its static chance with nobody corrupt. -/
theorem calm (sure : Γ.D.piece = pure (some 0)) (B : Three.Adversary Γ) (hB : ∀ a, Avoids {c | ¬ Away c} (B a)) (new : Goal .three Γ) :
    (Three.game new).chance B ≤ (game fun bad log msg => bad = none ∧ new log msg).chance fun a => (B a).via lift := by
  rw [moves Γ Γ.u, cells, celled, static_eq, on_lift]
  refine on_le_avoids Ora.law Calm ?_ ?_ ?_ hB
  · intro g F F' e
    simp only [first, opening, avg_fixed_bind, avg_fixed_sample, avg_fixed_pure, sure, each_sure]
    refine avg_le_avg fun a _ => ?_
    rw [avg_eq_mean, avg_eq_mean, mean_pure', mean_pure']
    exact e _ _ _ ⟨.start, rfl, rfl, rfl, start_link g, rfl, nofun⟩
  · rintro g c hc _ ⟨a, _, σ⟩ ⟨τ, rfl, rfl, b, h, l, far⟩
    exact calm_step b h l far c (not_not.1 hc)
  · rintro g o _ ⟨a, _, σ⟩ ⟨τ, rfl, rfl, b, h, l, far⟩
    dsimp only at b h l
    have hk : τ.key = σ.key := h.key
    simp only [verdict, closing, hk]
    rcases σ.key with _ | s
    · exact le_rfl
    · simp only [Option.elim_some]
      exact wins_ge_wins (new := new) (new' := fun log msg => σ.bad = none ∧ new log msg) Γ.u g (.of a (vector a.2 s)) τ.log σ.log o
        fun f => ⟨b, by rw [l, show Entry.recast Γ.u = id from rfl, List.map_id] at f; exact f⟩
attribute [local irreducible] Avoids in
theorem away_three {S : Seats Γ} (h : ∀ p, S p ≠ Γ.u) (K n a) : Avoids {c | ¬ Away c} (three S K n a) := by
  have s {m : Move Γ} (e : Away (.inr m)) : Avoids {c | ¬ Away c} (send (f := .three) (R := Move.Reply) m) := avoids_send (not_not.2 e)
  have o {α : Type} (p : Code Γ α) : Avoids {c | ¬ Away c} (open' (R := Move.Reply) p) := avoids_open (fun _ => not_not.2 trivial) (fun _ => not_not.2 trivial) p
  unfold three
  refine .bind (s rfl) fun _ => .bind (s h) fun _ => .bind (s trivial) fun _ => .bind (.each fun p => s (h p)) fun _ =>
    .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (o _) ?_
  rintro ⟨d₁, l⟩
  refine .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (o _) fun _ =>
    .elim (.ret _) fun _ => .bind (.each fun p => s (h p)) fun _ => .bind (.each fun _ => o _) fun _ =>
    .bind (.each fun p => s (h p)) fun _ => .bind (.each fun p => s (h p)) fun _ => ?_
  split_ifs; exacts [o _, .ret _]
end Ogive.Three.Adaptive
