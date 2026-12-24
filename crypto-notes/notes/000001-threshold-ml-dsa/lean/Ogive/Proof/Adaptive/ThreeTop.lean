import Ogive.Proof.Adaptive.ThreeFollows
/-! # Three signers: the guess follows the adaptive game, and the adaptive game covers the static one -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
theorem Adaptive.on_early {I Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q') → σ → Prog Z V (R' x × σ)) (l : α → σ → Prog Z V Bool) (c : Q') (r : (x : Q) → Prog Q' R' (R x)) (B : I → Prog Q R α) :
    (Game.on ν f h l).chance (fun a => call c >>= fun _ => (B a).via r) =
    (Game.on ν (f >>= fun y => (fun z => (y.1, z.2)) <$> h c y.2) (fun x s => (r x).serve h s) l).chance B := by
  rw [chance_on, chance_on]
  congr 3
  simp only [play, LawfulMonad.bind_assoc, serve_seq, serve_call, serve_via, bind_map_left]
theorem Adaptive.both_recast {f : Form} {Γ : Setting} {α β : Type} (u : Γ.Party) (g : Table f (Γ.beside u)) {R : α → β → Prop} {p : Code f Γ α} {q : PMF β}
    (h : Adaptive.Both R (fixed (Adaptive.pull u g) p) q) : Adaptive.Both R (fixed g (recast u p)) q := by rwa [Adaptive.fixed_recast]
namespace Three.Adaptive
open Ogive.Adaptive
variable {Γ : Setting} {u : Γ.Party}
attribute [local irreducible] Common.each

/-- A corruption and a Deal are final. -/
def Fixed (σ σ' : State Γ) : Prop := (σ.bad.isSome → σ'.bad = σ.bad) ∧ (σ.dealt → σ'.dealt ∧ σ'.key = σ.key)
theorem fixed_answer (a x) (c : Act Γ) (σ : State Γ) : Leaves (fun r => Fixed σ r.2) (answer a x c σ) := by
  have same : Fixed σ σ := ⟨fun _ => rfl, fun d => ⟨d, rfl⟩⟩
  rcases c with rest | mv | i
  · show Fixed σ (ite _ _ _ : _ × State Γ).2
    split_ifs with d; exacts [same, ⟨fun _ => rfl, fun e => (d e).elim⟩]
  · by_cases hm : Asks mv
    · rw [answer_asks a x hm rfl]; exact leaves_map _ fun _ => same
    cases mv with
    | deal => exact same
    | pool S J J' => simp only [answer]; split_ifs; exacts [leaves_map _ fun _ => by unfold Fixed; dsimp only; exact same, same]
    | toss pid named => simp only [answer]; cases (σ.making pid).filter _; exacts [same, fun _ _ => by show Fixed _ _; unfold Fixed; dsimp only; exact same]
    | keep i pid => show Fixed σ (ite _ _ _); split_ifs <;> exact same
    | _ => exact (hm trivial).elim
  · show Fixed σ (ite _ _ _ : _ × State Γ).2
    split_ifs with b; exacts [same, ⟨fun e => (b e).elim, same.2⟩]
theorem fixed_cellHost (c) (w : World Γ) : Leaves (fun r => Fixed w.2.2 r.2.2.2) (cellHost u c w) := by
  have same : Fixed w.2.2 w.2.2 := ⟨fun _ => rfl, fun d => ⟨d, rfl⟩⟩
  have plain (c) : Leaves (fun r => Fixed w.2.2 r.2.2.2) (recast u (host c w)) := leaves_via (by
    rcases c with z | c
    exacts [leaves_map _ fun _ => same, leaves_bind (fixed_answer _ _ c _) fun _ e => e]) _
  unfold cellHost
  split
  · dsimp only
    cases (State.making _ _).filter _
    · exact same
    · simp only [Option.elim_some]
      split_ifs <;> refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_ <;>
        (show Fixed _ _; unfold Fixed; dsimp only; exact same)
  · exact plain _
theorem start_link (g : Table .three (Γ.beside u)) : Link g .start .start :=
  ⟨nofun, rfl, rfl, rfl, fun _ => .none, fun _ _ => sim_empty, fun _ => rfl⟩

theorem follows : Follows := fun Γ u 𝒜 new falls => by
  rw [static_eq, guess_eq, on_serve]
  refine on_le_lost Ora.law Rel (Lost u) (fun c w l => leaves_weaken (fixed_cellHost c w) fun r e => ?_) ?_ ?_ ?_ ?_ 𝒜
  · rcases l with ⟨v, b, c⟩ | ⟨d, k⟩
    exacts [.inl ⟨v, e.1 (by rw [b]; rfl) ▸ b, c⟩, .inr ⟨(e.2 d).1, (e.2 d).2.trans k⟩]
  · rintro g o ⟨a, x, σ⟩ l
    unfold verdict
    cases e : σ.key with
    | none => exact PMF.pure_apply_of_ne _ _ nofun
    | some s =>
      rcases l with ⟨v, b, c⟩ | ⟨-, k⟩
      exacts [wins_zero u g _ _ _ fun f => c (f.1 v b), nomatch e.symm.trans k]
  · intro g F F' e
    simp only [first, opening, avg_fixed_bind, avg_fixed_sample, avg_fixed_pure]
    refine avg_le_avg fun a _ => (mean_each_update _ u _).trans_le (avg_le_avg fun y _ => avg_le_avg fun x _ => e _ _ _ ?_)
    exact ⟨x, ⟨false, none, fun _ => none, .empty⟩, .start, by dsimp only; rw [update_self], fun v c => (update_of_ne c ..).symm, start_link g, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, nofun⟩
  · rintro g c ⟨a, x, σ⟩ _ F F' ⟨x', k, τ, rfl, hx, h, m⟩
    exact (step hx h m c).below F F'
  · rintro g o ⟨a, x, σ⟩ _ ⟨x', k, τ, rfl, hx, h, m⟩
    simp only [verdict, closing, h.key]
    cases σ.key
    · exact le_rfl
    · exact wins_le_wins u g _ _ _ _ fun f => falls _ _ _ m.log f.2

/-- The adaptive game after the corruption of u, beside the static game. -/
def After' (g : Table .three Γ) (w : Ground Γ) (w' : World Γ) : Prop := ∃ τ, w = (w'.1, w'.2.1 Γ.u, τ) ∧ w'.2.2.bad = some Γ.u ∧
  Link (u := Γ.u) g w'.2.2 τ ∧ τ.log = w'.2.2.log.map (Entry.recast Γ.u)
theorem seen_self (g : Table .three Γ) (z : Ora .three Γ) : z.seen Γ.u (eval g (z.recast Γ.u).answer) = eval g z.answer := by
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use Γ›) <;> (try cases ‹Request Γ›) <;> rfl
theorem leads_step {g : Table .three Γ} {a x} {σ : State Γ} {τ : Three.State Γ} (b : σ.bad = some Γ.u) (h : Link (u := Γ.u) g σ τ)
    (l : τ.log = σ.log.map (Entry.recast Γ.u)) (c) :
    Both (fun (r' : Three.Reply Γ c × World Γ) (r : Three.Reply Γ c × Ground Γ) => r.1 = r'.1 ∧ After' g r.2 r'.2)
      (fixed g ((lift c).serve (cellHost Γ.u) (a, x, σ))) (fixed g (ground c (a, x Γ.u, τ))) := by
  have stay {σ' τ'} (h' : Link (u := Γ.u) g σ' τ') (s : Stays σ σ' τ τ') : After' g (a, x Γ.u, τ') (a, x, σ') := by
    obtain ⟨n, e₁, e₂⟩ := s.log
    exact ⟨τ', rfl, s.bad.trans b, h', by dsimp only; rw [e₁, e₂, l, List.map_append]⟩
  have same : Stays σ σ τ τ := ⟨rfl, rfl, rfl, fun _ => rfl, [], rfl, rfl⟩
  rcases c with z | mv
  · simp only [lift, serve_call, cellHost, host, ground, b]
    refine both_recast Γ.u g (Both.evals (noDraw_map _ (noDraw_shown _ _)) (noDraw_map _ (noDraw_answer _)) ?_)
    rw [eval_map, eval_map, eval_shown, seen_self]; exact ⟨rfl, stay h same⟩
  by_cases hm : Asks mv
  · have := (both_request h a x (x Γ.u) hm rfl fun _ => b).map (k := fun r => (r.1, a, x, r.2)) (k' := fun r => (mv.back Γ.u r.1, a, x Γ.u, r.2))
      (Rel' := fun r' r => r.1 = r'.1 ∧ After' g r.2 r'.2) fun r r' y => ⟨y.1.symm, stay y.2.1 y.2.2.1⟩
    rw [← fixed_recast] at this
    cases mv <;> (try cases ‹Request Γ›) <;> first | exact False.elim hm | (simp only [lift, serve_call]; exact this)
  cases mv with
  | deal rest =>
    simp only [lift, serve_map, serve_call, cellHost, host, ground, answer, Three.answer, h.dealt]
    refine Both.pure ?_
    by_cases d : σ.dealt
    · simp only [if_pos d]; exact ⟨rfl, stay h same⟩
    simp only [if_neg d, b, Option.mem_def, Option.some.injEq, forall_eq']
    have key : (if ∀ v, (if Γ.u = v then x v else some (rest v)).isSome then some fun v => (if Γ.u = v then x v else some (rest v)).getD 0 else none) =
        (x Γ.u).map (update rest Γ.u) := by
      cases e : x Γ.u with
      | none => exact if_neg fun all => by simpa [e] using all Γ.u
      | some y =>
        rw [if_pos fun v => by split_ifs with c; exacts [c ▸ e ▸ rfl, rfl]]
        refine congrArg some (funext fun v => ?_)
        split_ifs with c
        · rw [← c, e, update_self]; rfl
        · rw [update_of_ne (Ne.symm c)]; rfl
    rw [key]
    refine ⟨by cases x Γ.u <;> simp, _, rfl, rfl, ⟨fun _ c => (Option.some.inj c).symm, rfl, rfl, h.attempts, h.making, fun i _ => h.keepers i fun _ => b, nofun⟩, l⟩
  | pool S J J' =>
    simp only [lift, serve_call, cellHost, host, ground]
    refine both_recast Γ.u g ((both_pool h a x _ S J J').map fun r r' y => ?_)
    exact ⟨y.1.symm, stay y.2.1 y.2.2.1⟩
  | toss pid named =>
    have := (both_toss h a (x Γ.u) pid named).map (k := fun r => (r.1, a, x, r.2)) (k' := fun r => (r.1, a, x Γ.u, r.2))
      (Rel' := fun r' r => r.1 = r'.1 ∧ After' g r.2 r'.2) fun r r' y => ⟨y.1.symm, stay y.2.1 y.2.2.1⟩
    simp only [lift, serve_call, cellHost, ground]
    generalize (σ.making pid).filter _ = o at this ⊢
    cases o <;> simp only [b, Option.isSome_some, if_true, Option.getD_some, Option.elim_none, Option.elim_some, _root_.map_bind, map_pure,
      LawfulMonad.pure_bind] at this ⊢ <;> exact this
  | keep i pid =>
    simp only [lift, serve_call, cellHost, host, ground]
    refine both_recast Γ.u g ((both_keep h a x _ pid fun _ => b).map fun r r' y => ?_)
    exact ⟨trivial, stay y.1 y.2.1⟩
  | _ => exact (hm trivial).elim
theorem leads : Leads := fun Γ B new => by
  rw [show early B = fun a => call (R := Reply Γ) (.inr (.corrupt Γ.u)) >>= fun _ => (B a).via lift from rfl, celled, static_eq, on_early]
  refine on_le Ora.law After' ?_ ?_ ?_ B
  · intro g F F' e
    simp only [first, opening, cellHost, host, answer, map_pure, recast, Hop.via_pure, avg_fixed_bind, avg_fixed_map, avg_fixed_sample, avg_fixed_pure]
    refine avg_le_avg fun a _ => le_of_le_of_eq ?_ (mean_each_update _ Γ.u _).symm
    refine avg_le_avg fun y _ => (avg_const _ _).symm.trans_le (avg_le_avg fun x _ => e _ _ _ ?_)
    refine ⟨.start, by dsimp only; rw [update_self], rfl, ⟨fun _ b => (Option.some.inj b).symm, rfl, rfl, rfl, fun _ => .none, fun i _ => ?_, nofun⟩, rfl⟩
    show Alike (Γ := Γ.beside i) g (update (State.start (Γ := Γ)).keepers Γ.u ((State.start (Γ := Γ)).keepers Γ.u) i) .empty
    rw [update_eq_self]; exact sim_empty
  · rintro g c _ ⟨a, x, σ⟩ F F' ⟨τ, rfl, b, h, l⟩ e
    exact (leads_step b h l c).2 F' F fun r' r y => (e r.1 r.2 r'.2 y.2).trans_eq (by rw [y.1])
  · rintro g o _ ⟨a, x, σ⟩ ⟨τ, rfl, b, h, l⟩
    dsimp only at b h l
    have hk : τ.key = σ.key := h.key
    simp only [verdict, closing, hk]
    rcases σ.key with _ | s
    · exact le_rfl
    · simp only [Option.elim_some]
      exact wins_ge_wins (new := new) (new' := fun log msg => σ.bad = some Γ.u ∧ fits Γ.u new σ.bad log msg) Γ.u g (.of a (vector a.2 s)) τ.log σ.log o
        fun f => ⟨b, h.fits, by rw [l] at f; exact f⟩
end Three.Adaptive
end Ogive
