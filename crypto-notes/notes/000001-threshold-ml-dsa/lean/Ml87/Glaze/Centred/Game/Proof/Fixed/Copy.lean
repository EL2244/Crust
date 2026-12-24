import Ml87.Glaze.Centred.Game.Statement.Fixed
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Copy` at the constants of ML-DSA-87.
/-! # With exact draws the copy runs as the protocol itself -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
namespace Copy
variable {Γ : Setting}

section Logs
variable (D : Draws Γ.Δ Γ.R) (Qa Qs Qr : ℕ) (w : Log D.scheme)
theorem started_eq : w.Started = (D.log w).Started := by
  funext i n t
  simp only [Log.Started, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (D.log w).Corrupt := by
  funext i
  simp only [Log.Corrupt, Draws.log, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (D.log w).Noted := by
  funext i n y
  simp only [Log.Noted, Draws.log, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (D.log w).Party := rfl
theorem honest_eq : (D.model Qa Qs Qr).Honest w = (model₃ Γ Qa Qs Qr).Honest (D.log w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq]; rfl
theorem enough_eq : (D.model Qa Qs Qr).Enough w = (model₃ Γ Qa Qs Qr).Enough (D.log w) := by
  funext h p; simp only [Model.Enough, honest_eq]
theorem agreed_eq : (D.model Qa Qs Qr).Agreed w = (model₃ Γ Qa Qs Qr).Agreed (D.log w) := by
  funext s h n; simp only [Model.Agreed, enough_eq, party_eq, started_eq]
theorem reach_eq : (D.model Qa Qs Qr).Reach w = (model₃ Γ Qa Qs Qr).Reach (D.log w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a)
theorem line_eq : (D.model Qa Qs Qr).Line w = (model₃ Γ Qa Qs Qr).Line (D.log w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq D Qa Qs Qr w ▸ a) c (started_eq D w ▸ noted_eq D w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq D Qa Qs Qr w).symm ▸ a) c ((started_eq D w).symm ▸ (noted_eq D w).symm ▸ b)
theorem protects_eq : (D.model Qa Qs Qr).Protects w = (model₃ Γ Qa Qs Qr).Protects (D.log w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem approved_eq : w.Approved = (D.log w).Approved := by funext c r; simp only [Log.Approved, party_eq, started_eq]
theorem answered_eq : w.Answered = (D.log w).Answered := by
  funext c r; simp only [Log.Answered, Log.Released, party_eq, started_eq, noted_eq]
theorem echoed_eq : w.Echoed = (D.log w).Echoed := by funext c r; simp only [Log.Echoed, party_eq, noted_eq]
theorem new_eq : (D.model Qa Qs Qr).New w = (model₃ Γ Qa Qs Qr).New (D.log w) := by
  funext did x level f; simp only [Model.New, Model.Trivial, enough_eq, honest_eq, echoed_eq, answered_eq, line_eq]
/-- The verdict reads the log alone. -/
theorem goal_eq (l f) (g : Config D.scheme) (st) :
    (D.model Qa Qs Qr).unapproved l f g = (model₃ Γ Qa Qs Qr).unapproved l f ⟨D.log g.log, st, g.shared⟩ := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq, new_eq, approved_eq]
end Logs

/-! ## The drawn values go back to the vault -/
abbrev Stored (Γ : Setting) := (Draws.exact Γ.Δ Γ.R).Store
def back (s : Vault Γ × Stored Γ) : Vault Γ := { s.1 with listed := s.2.listed, drawn := s.2.drawn }
def back₂ (s : State₂ Γ) (t : Stored Γ) : State₂ Γ := ((s.1.1, s.1.2.1, back (s.1.2.2, t)), s.2)
def back₃ (s : (Draws.exact Γ.Δ Γ.R).scheme.State) : (scheme₃ Γ).State := (back₂ s.1.1 s.2, s.1.2)

theorem operate_back (k i) (x : Op Γ) (s : Vault Γ × Stored Γ) :
    (fun r => (r.1, back r.2)) <$> (Draws.exact Γ.Δ Γ.R).operate k i x s = operate k i x (back s) := by
  obtain ⟨s, t⟩ := s
  cases x
  case join id S B =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun ok => ?_
    split
    · rw [map_bind]
      refine bind_congr fun d => ?_
      split
      · next h => exact .trans rfl (if_pos h).symm
      · next h => exact .trans rfl (if_neg h).symm
    · rfl
  case commit id S B b =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun sd => bind_congr fun cm => congrArg (· >>= _) (congrArg _ (funext fun n => bind_congr fun w => ?_))
    simp only [back]
    rcases w with _ | w <;> rcases t.listed (id, B.number b n) with _ | p <;> rfl
  case score id S B n c =>
    simp only [Draws.operate, operate, map_bind]
    refine bind_congr fun E => ?_
    simp only [back]
    rcases E with _ | E <;> rcases t.listed (id, n) with _ | p <;> rcases t.drawn (id, n) with _ | d <;> rfl
  case respond id S n ct c os =>
    simp only [Draws.operate, operate, map_bind]
    rfl
  all_goals rfl

theorem inner_back (i run) (sent x) (s : State₂ Γ) (t) :
    (fun r => (r.1.1, back₂ r.1.2 r.2)) <$> (Draws.exact Γ.Δ Γ.R).inner i run (sent, x, s) t = inner i run sent x (back₂ s t) := by
  simp only [Draws.inner, inner, back₂, ← serve_abs back (operate_back s.1.1 i), serve_map, Functor.map_map]
  rfl

/-- A step of a pool, which reads no drawn value. -/
def poolStep (i : Party Γ.ρ) (s : State₂ Γ) (id : B32) (x : In₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let a ← call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next (take 64 a) s.1.2.2.pair i x
theorem poolStep_back (i) (s : State₂ Γ) (t id x) :
    poolStep i (back₂ s t) id x = (fun a => (a.1, back₂ a.2 t)) <$> poolStep i s id x := by
  rw [poolStep, poolStep, show (back₂ s t).2 id = s.2 id from rfl]
  rcases s.2 id with _ | p
  · rfl
  simp only [Option.elim_some, map_bind, Functor.map_map]
  exact bind_congr fun a => congrArg (· <$> _) (funext fun o => by cases o <;> rfl)

theorem step₂_back (i run x) (s : State₂ Γ) (t) :
    (fun r => (r.1.1, back₂ r.1.2 r.2)) <$> (Draws.exact Γ.Δ Γ.R).step₂ i run x s t = step₂ i run x (back₂ s t) := by
  have still {α : Type} (p : Calls₂ Γ α) (t : Stored Γ) : p.serve (fun y t => (·, t) <$> call y) t = (·, t) <$> p := by
    rw [serve_still, via_self]
  have pool := poolStep_back i s t
  simp only [poolStep] at pool
  rcases x with x | x
  · simp only [Draws.step₂, step₂, outer, serve_map, serve_call, via_map, via_call, ← inner_back, Functor.map_map]
  cases x
  all_goals simp only [Draws.step₂, step₂, outer, serve_map, serve_call, via_map, via_call, ← inner_back, Functor.map_map, serve_via, via_via,
    still, via_self, serve_seq, via_bind, map_bind, bind_map_left, pool]
  all_goals rfl

theorem step_back (i run x) (s : (Draws.exact Γ.Δ Γ.R).scheme.State) :
    (fun r => (r.1, back₃ r.2)) <$> (Draws.exact Γ.Δ Γ.R).scheme.step i run x () s = (scheme₃ Γ).step i run x () (back₃ s) := by
  by_cases e : Empty₃ x
  · simp only [if_pos e]; rfl
  · simp only [if_neg e, back₃, ← step₂_back, serve_map, Functor.map_map]

/-- The move of the recast adversary. -/
def moved (D : Draws Γ.Δ Γ.R) : (x : Move D.scheme) → Prog (Move (scheme₃ Γ)) Move.Reply x.Reply
  | .oracle x => call (Q := Move (scheme₃ Γ)) (.oracle x) | .step i run x => call (Q := Move (scheme₃ Γ)) (.step i run x)
  | .ideal c x => call (Q := Move (scheme₃ Γ)) (.ideal c x) | .corrupt _ => pure none
def backAll (g : Config (Draws.exact Γ.Δ Γ.R).scheme) : Config (scheme₃ Γ) :=
  ⟨Draws.log _ g.log, fun i => back₃ (g.state i), g.shared⟩

theorem answer_back (Qa Qs Qr) (x : Move (Draws.exact Γ.Δ Γ.R).scheme) (g : Config (Draws.exact Γ.Δ Γ.R).scheme) :
    (fun r => (r.1, backAll r.2)) <$> ((Draws.exact Γ.Δ Γ.R).model Qa Qs Qr).answer x g =
      (moved _ x).serve (model₃ Γ Qa Qs Qr).answer (backAll g) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq, started_eq]
    split
    · next h =>
      refine .trans ?_ (if_pos h).symm
      have link (bad) : (Draws.exact Γ.Δ Γ.R).scheme.link bad i = (scheme₃ Γ).link bad i := by funext y; cases y <;> rfl
      have e := step_back i run x (g.state i)
      simp only [map_bind, backAll, link] at e ⊢
      simp only [← e, serve_map, bind_map_left, map_pure]
      refine bind_congr fun c => bind_congr fun r => ?_
      refine congrArg (fun s => Prog.ret (some r.1.1, Config.mk (S := scheme₃ Γ) _ s r.2)) (funext fun j => ?_)
      by_cases e : j = i <;> simp [update, e]
    · next h => exact .trans rfl (if_neg h).symm
  · simp only [Model.answer, moved, Draws.model, Model.static, false_and, if_false]; rfl
  · simp only [Model.answer, moved, serve_call, corrupt_eq]
    split
    · next h => refine .trans ?_ (if_pos h).symm; rfl
    · next h => exact .trans rfl (if_neg h).symm

theorem run_back (Qa Qs Qr) (p : Prog (Move (Draws.exact Γ.Δ Γ.R).scheme) Move.Reply (Forgery (types Γ))) (g) :
    (p.serve ((Draws.exact Γ.Δ Γ.R).model Qa Qs Qr).answer g >>= fun r => ((Draws.exact Γ.Δ Γ.R).model Qa Qs Qr).unapproved 0 r.1 r.2) =
      (p.via (moved _)).serve (model₃ Γ Qa Qs Qr).answer (backAll g) >>= fun r => (model₃ Γ Qa Qs Qr).unapproved 0 r.1 r.2 := by
  rw [serve_via, ← serve_abs backAll (answer_back Qa Qs Qr), bind_map_left]
  exact bind_congr fun r => goal_eq ..
end Copy

open Copy in
theorem copies : Copies := by
  intro Γ C n Qr A
  refine congrArg (world₃ Γ).env.Pr ?_
  simp only [Model.game, Model.play, bind_assoc, bind_map_left, pure_bind, run_back]
  refine bind_congr fun a => bind_congr fun d => bind_congr fun K => congrArg (· >>= _) (congrArg₂ _ ?_ ?_)
  · refine congrArg (Prog.via (moved _)) (congrArg (fun st => A (_, st)) (funext fun i => ?_))
    dsimp only
    split <;> rfl
  · simp only [backAll, Draws.log, List.map_map]; rfl

end Glaze.Game.Fixed
