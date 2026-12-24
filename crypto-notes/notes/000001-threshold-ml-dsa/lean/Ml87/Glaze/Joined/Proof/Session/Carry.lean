import Ml87.Glaze.JointTest.Proof.NearTools
import Ml87.Glaze.Joined.Statement.Core
-- A copy of `Glaze.Joined.Proof.Session.Carry` at the constants of ML-DSA-87.
/-! # Failure at the pick does not read the tilted draw -/
noncomputable section
namespace Glaze.Game.Joined.Over
open Common Common.KeyOnly Function Classical JointTest JointTest.Proof
variable {T : Test} (t : (A : T.Team) → T.Entries → (Fin (T.size A) → Option Chal) → PMF (T.Toss × (Fin (T.size A) → ℤ)))

variable (T) in
/-- The same design with another tilted draw. -/
abbrev retilt : Test := { T with tilted := t }
def act : T.Act → (retilt T t).Act
  | .draw i tw => .draw i tw | .last i tw msg shift => .last i tw msg shift | .score i c => .score i c | .release π => .release π
def ans : (x : T.Act) → Option (act t x).Ans → Option x.Ans | .draw .., r | .last .., r | .score .., r | .release _, r => r
def slot (z : T.Slot) : (retilt T t).Slot := ⟨⟨z.images, z.closed, z.scored, z.shown⟩, z.drawn, z.scores, z.plain⟩
def head (p : T.Head) : (retilt T t).Head := ⟨p.team, p.entries, p.tossed, p.released⟩
def block (x : T.Head × (ℕ → T.Slot)) : (retilt T t).Head × (ℕ → (retilt T t).Slot) := (head t x.1, fun n => slot t (x.2 n))
def desk (s : T.Desk T.Slot) : (retilt T t).Desk (retilt T t).Slot := ⟨fun b => (s.blocks b).map (block t), s.attempts, s.releases⟩
def ask : T.Call → (retilt T t).Call | .key => .key | .start b A e => .start b A e | .act b n x => .act b n (act t x)
def reply : (x : T.Call) → (ask t x).Reply → x.Reply | .key, r | .start .., r => r | .act _ _ x, r => ans t x r
/-- Each call goes to the other game. -/
def carry : (x : Bytes ⊕ T.Call) → Prog (Bytes ⊕ (retilt T t).Call) (Two (fun _ => Out) Test.Call.Reply) (Two (fun _ => Out) Test.Call.Reply x)
  | .inl x => call (R := Two (fun _ => Out) Test.Call.Reply) (.inl x)
  | .inr x => reply t x <$> call (R := Two (fun _ => Out) Test.Call.Reply) (.inr (ask t x))
def player {α : Type} (A : T.Player α) : (retilt T t).Player α := fun o => (A o).via (carry t)

theorem calls_over {α : Type} {A : T.Player α} {q m : ℕ} (h : A.Calls q m) : (player t A).Calls q m := by
  have key (o : Bytes ⊕ T.Call → Bool) (o' : Bytes ⊕ (retilt T t).Call → Bool) (e1 : ∀ x, o' (.inl x) = o (.inl x))
      (e2 : ∀ x y, o' (.inr x) = o (.inr y)) (p : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) Test.Call.Reply) α) :
      ∀ n, Law.Calls o p n → Law.Calls o' (p.via (carry t)) n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw l k ih => exact fun n c b hb => ih b n (c b hb)
    | ask x k ih =>
      intro n c
      rcases x with x | x
      · exact ⟨(e1 x).symm ▸ c.1, fun r => ih r _ ((e1 x).symm ▸ c.2 r)⟩
      · exact ⟨(e2 _ x).symm ▸ c.1, fun r => ih _ _ ((e2 _ x).symm ▸ c.2 _)⟩
  exact fun o => ⟨key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).1, key _ _ (fun _ => rfl) (fun _ _ => rfl) _ _ (h o).2⟩
theorem act_over (κ : T.Known) (k : Key) (A : T.Team) (x : T.Act) (z : T.Slot) : (fun r => (r.1, slot t r.2)) <$> T.act κ k A x z =
    (fun r => (ans t x r.1, r.2)) <$> (retilt T t).act κ k A (act t x) (slot t z) := by
  cases x with
  | last i tw msg shift =>
    simp only [Test.act, act]
    refine map_seq_eq _ fun r => ?_
    rcases r with _ | ⟨o, d⟩
    · rfl
    · exact map_seq_eq _ fun _ => rfl
  | score i c =>
    rcases e : z.drawn i with _ | d
    · simp only [Test.act, act, slot, e]; rfl
    · simp only [Test.act, act, slot, e]
      exact map_seq_eq _ fun n => map_ite_eq .rfl rfl rfl
  | _ => rfl
theorem map_update {α β γ : Type} [DecidableEq α] (f : β → γ) (s : α → β) (a : α) (z : β) : (fun b => f (update s a z b)) = update (fun b => f (s b)) a (f z) :=
  comp_update f s a z
theorem step_over (κ : T.Known) (N : Test.Counts) (k : Key) (x : T.Call) (s : T.Desk T.Slot) :
    (fun r => (r.1, desk t r.2)) <$> (T.signer κ (T.seen κ) N (pure k)).step k x s =
    (fun r => (reply t x r.1, r.2)) <$> ((retilt T t).signer κ (T.seen κ) N (pure k)).step k (ask t x) (desk t s) := by
  rcases x with _ | ⟨b, A, e⟩ | ⟨b, n, x⟩
  · rfl
  · simp only [Test.route, ask]
    refine map_ite_eq (and_congr_left' Option.map_eq_none_iff.symm) ?_ rfl
    simp only [Functor.map_map, desk, map_update (Option.map (block t))]
    rfl
  · rcases e : s.blocks b with _ | ⟨p, z⟩
    · simp only [Test.route, ask, desk, e, Option.map_none]
      cases x <;> rfl
    · simp only [Test.route, ask, desk, e, Option.map_some, block]
      refine map_ite_eq (by cases x <;> exact Iff.rfl) ?_ (by cases x <;> rfl)
      have := congrArg (fun u => (fun r => (r.1, (⟨update (desk t s).blocks b (some ({ head t p with released := p.released ∨ x.isRelease },
        update (fun n => slot t (z n)) n r.2)), s.attempts, s.releases + x.isRelease.toNat⟩ : (retilt T t).Desk (retilt T t).Slot))) <$> u) (act_over t κ k p.team x (z n))
      simp only [Functor.map_map] at this ⊢
      simp only [map_update (Option.map (block t)), Option.map_some, block, map_update (slot t)]
      cases x <;> exact this
theorem serve_tied {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {H' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (f : σ → τ) (step : ∀ x s, (fun r => (r.1, f r.2)) <$> H x s = H' x (f s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, f r.2)) <$> p.serve H s = p.serve H' (f s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, map_bind, bind_map_left, ih]
  | hc x k ih => simp only [serve_seq, serve_call, map_bind, ← step, bind_map_left, ih]
theorem reaches_over {α : Type} (N : Test.Counts) (deal : PMF (T.Known × Pair)) (A : T.Player α) :
    T.reaches N deal T.FailedAtPick A = (retilt T t).reaches N deal (retilt T t).FailedAtPick (player t A) := by
  have run (κ : T.Known) (k : Key) (C : Caps) := serve_tied (H := hostAll (T.signer κ (T.seen κ) N (pure k)) C k)
    (H' := fun x s => (carry t x).serve (hostAll ((retilt T t).signer κ (T.seen κ) N (pure k)) C k) s) (fun s => (desk t s.1, s.2)) (fun x s => by
      rcases x with x | x
      · rw [carry, serve_call]; rfl
      · have := congrArg (fun p => (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (answerAll C k.pub.pk) s.2) (step_over t κ N k x s.1)
        rw [carry, serve_map, serve_call]
        simp only [serve_map, hostAll, Functor.map_map] at this ⊢
        exact this) (A (T.seen κ)) ({}, [])
  unfold Test.reaches
  simp only [Test.play, bind_assoc, pure_bind]
  refine congrArg Pr (congrArg _ (funext fun a => congrArg _ (funext fun d => ?_)))
  have := congrArg (· >>= fun r => (pure (∃ b p z n, r.2.1.blocks b = some (p, z) ∧ (retilt T t).FailedAtPick p n (z n)) : P Prop)) (run d.1 (a, d.2) ⟨N.a, 1024, 0⟩)
  simp only [bind_map_left, ← serve_via] at this
  refine Eq.trans (congrArg _ (funext fun r => congrArg _ (propext ?_))) this
  simp only [desk, Option.map_eq_some_iff]
  exact ⟨fun ⟨b, p, z, n, e, h⟩ => ⟨b, _, _, n, ⟨(p, z), e, rfl⟩, h⟩, fun ⟨b, _, _, n, ⟨⟨p, z⟩, e, c⟩, h⟩ => ⟨b, p, z, n, e, by cases c; exact h⟩⟩

end Glaze.Game.Joined.Over
