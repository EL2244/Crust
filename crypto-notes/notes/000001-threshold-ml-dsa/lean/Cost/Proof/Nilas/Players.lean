import Cost.Proof.Nilas.Base
import Cost.Proof.Gyre.Gap
import Nilas.Proof.Steps.All
import Nilas.Proof.Numbered
import Nilas.Proof.SingleUse
import Common.Tools.Prog
/-! # Each adversary of the game has a player -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open _root_.Nilas.Plan (via_leaves lmono)
variable {P : Params} {L : ℕ} {IK α β : Type} {b : ℕ}

theorem unview_view {r : _root_.Nilas.Run IK b} (t : r.Tidy) : unview (view r) = r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, f, m, _, _, _, _⟩ := r
  have e : (fun k => ((List.range m).map f).getD k none) = f := funext fun k => by
    rcases lt_or_ge k m with h | h
    · simp [List.getD_eq_getElem?_getD, h]
    · rw [List.getD_eq_default _ _ (by simpa using h)]; exact (t k h).symm
  simp only [unview, view, e]
/-- All runs of the state are tidy. -/
def Neat (g : State P (stock L)) : Prop := ∀ ℓ r, g.runs ℓ = some r → r.Tidy
theorem neat_put {g : State P (stock L)} (h : Neat g) {r} (t : r.Tidy) (ℓ : ℕ) : ∀ j x, update g.runs ℓ (some r) j = some x → x.Tidy := fun j x e => by
  by_cases u : j = ℓ
  · subst u; rw [update_self] at e; cases e; exact t
  · exact h j x (by rwa [update_of_ne u] at e)
theorem leaves_unmap {Q : Type} {R : Q → Type} {F : β → Prop} {f : α → β} : ∀ {p : Prog Q R α}, Leaves F (f <$> p) → Leaves (fun a => F (f a)) p
  | .ret _, h => h
  | .draw _ _, h => fun b => leaves_unmap (h b)
  | .ask _ _, h => fun r => leaves_unmap (h r)
theorem neat_onRun {a} (ℓ : ℕ) {g : State P (stock L)} (h : Neat g) (f : _root_.Nilas.Run (stock L).PK P.b → _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b α))
    (hf : ∀ r, Next P a r ((·.2) <$> f r)) : Leaves (fun y => Neat y.2) (onRun P (stock L) ℓ g f) := by
  unfold onRun
  split
  · rename_i r hr
    split_ifs
    · exact h
    · exact Hop.leaves_bind (via_leaves _ _ (leaves_unmap ((((Once.singleUse _ P a).2 r).1 _ (hf r)).1 (h ℓ r hr)))) fun x t => neat_put h t ℓ
  · exact h
theorem neat_host (a) (x : Move P (stock L)) {g : State P (stock L)} (h : Neat g) :
    Leaves (fun y => Neat y.2 ∧ unseen x (seen x y.1) = y.1) (host P (stock L) a x g) := by
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => ⟨h, rfl⟩
  | offer p C i =>
    simp only [host]
    split
    · split_ifs
      · exact Hop.leaves_bind (Hop.leaves_true _) fun s _ => Hop.leaves_bind (Hop.leaves_true _) fun op _ =>
          Hop.leaves_bind (via_leaves _ _ ((Once.singleUse _ P a).1 p C i s op)) fun y t => ⟨neat_put h t _, rfl⟩
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
  | «open» ℓ S ds salt sum terms => exact lmono (neat_onRun (a := a) ℓ h _ fun _ => .open ..) fun _ u => ⟨u, rfl⟩
  | commit ℓ =>
    exact Hop.leaves_bind (Hop.leaves_true _) fun y _ => Hop.leaves_bind (Hop.leaves_true _) fun op _ =>
      lmono (neat_onRun ℓ h _ fun _ => .commit ..) fun _ u => ⟨u, rfl⟩
  | finish ℓ ops =>
    refine Hop.leaves_bind (neat_onRun ℓ h _ fun _ => .finish _) fun x u => ?_
    split
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨u, rfl⟩
    · exact ⟨u, rfl⟩
  | reveal ℓ n salt ds sum ctx M =>
    refine Hop.leaves_bind (neat_onRun ℓ h _ fun _ => .reveal ..) fun x u => ⟨?_, rfl⟩
    show Neat _
    split <;> exact u
  | answer ℓ n ops => exact lmono (neat_onRun (a := a) ℓ h _ fun _ => .answer ..) fun _ u => ⟨u, rfl⟩
  | other p ctx M =>
    simp only [host]
    split
    · split_ifs
      · exact Hop.leaves_map _ fun _ => ⟨h, rfl⟩
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
  | corrupt p =>
    simp only [host]
    split
    · refine ⟨h, congrArg (fun l => some (_, l)) ?_⟩
      rw [List.map_map]
      refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
      obtain ⟨ℓ, -, e⟩ := List.mem_filterMap.1 hr
      exact unview_view (h ℓ r (Option.filter_eq_some_iff.1 e).1)
    · exact ⟨h, rfl⟩
theorem bind_where {Q : Type} {R : Q → Type} {F : α → Prop} {f f' : α → Prog Q R β} (h : ∀ a, F a → f a = f' a) : ∀ {p : Prog Q R α}, Leaves F p → p.bind f = p.bind f'
  | .ret a, u => h a u
  | .draw l _, u => congrArg (Prog.draw l) (funext fun b => bind_where h (u b))
  | .ask x _, u => congrArg (Prog.ask x) (funext fun b => bind_where h (u b))
/-- The program of the game, on the replies that a player sees. -/
abbrev asPlayer (p : Prog (Move P (stock L)) Move.Reply α) : Prog (Move P (stock L)) Seen α := p.via fun x => unseen x <$> call x
theorem serve_asPlayer (a) : ∀ (p : Prog (Move P (stock L)) Move.Reply α) (g : State P (stock L)), Neat g →
    ((asPlayer p).via fun x => seen x <$> call x).serve (host P (stock L) a) g = p.serve (host P (stock L) a) g
  | .ret _, _, _ => rfl
  | .draw _ f, g, h => congrArg _ (funext fun b => serve_asPlayer a (f b) g h)
  | .ask x f, g, h => bind_where (fun y u => (serve_asPlayer a (f (unseen x (seen x y.1))) y.2 u.1).trans (by rw [u.2])) (neat_host a x h)
theorem calls_asPlayer {o : Move P (stock L) → Bool} : ∀ {p : Prog (Move P (stock L)) Move.Reply α} {n}, p.Calls o n → (asPlayer p).Calls o n
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b => calls_asPlayer (h b)
  | .ask _ _, _, h => ⟨h.1, fun r => calls_asPlayer (h.2 _)⟩
theorem law_asPlayer {o : Move P (stock L) → Bool} : ∀ {p : Prog (Move P (stock L)) Move.Reply α} {n}, Law.Calls o p n → Law.Calls o (asPlayer p) n
  | .ret _, _, h => h
  | .draw _ _, _, h => fun b hb => law_asPlayer (h b hb)
  | .ask _ _, _, h => ⟨h.1, fun r => law_asPlayer (h.2 _)⟩
theorem bounds_asPlayer {A : Adversary P (stock L)} {v : Rules} (h : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle fun i => asPlayer (A i) := by
  let up (x : Move P (stock L)) := Gyre.up' (Seen (P := P) (L := L)) x
  let Λ := Gyre.hosted (R := Move.Reply (P := P) (I := stock L)) (R' := Seen) (fun i : (Rho × Mat) × List (stock L).PK => pure (i, ()))
    (fun x s => (fun r => (unseen x r, s)) <$> call x) fun (o : Output (stock L)) _ => pure o
  have e : Λ.run A = fun i => asPlayer (A i) := funext fun i => (Gyre.run_hosted ..).trans (by
    change ((A i).serve _ ()).bind _ = (A i).via _
    induction A i with
    | ret a => rfl
    | draw l f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg _ (funext fun r => ih _))
  have u : v.under id 0 = v := by simp only [Rules.under, Gains.under, id, mul_zero, add_zero]
  rw [← e, ← u]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ Λ _ _ _ (fun x s hx => ⟨unseen x <$> up x, rfl, fun k => ⟨hx, le_rfl, fun _ => trivial⟩⟩) ⟨()⟩ A v 0 (fun i => ?_) h
  change Λ.Mine _ _ (A i) () 0
  induction A i with
  | ret a => trivial
  | draw l f ih => exact fun b _ => ih b
  | ask x f ih =>
    change ite _ _ _
    split_ifs with hx
    · exact ih
    · have e : onBelow (Z := Empty) Move.isOracle (.inl x) = false := Bool.eq_false_iff.2 hx
      exact ⟨(congrArg Bool.toNat e).le, fun r => by rw [Nat.zero_sub]; exact ih _⟩
theorem players_claim : Players := fun P L n 𝒜 => by
  refine ⟨?_, fun _ _ _ => calls_asPlayer, fun _ _ _ => law_asPlayer, fun _ _ h => via_leaves _ _ h, fun _ => bounds_asPlayer⟩
  have e : game P (stock L) n (rival fun i => asPlayer (𝒜 i)) = game P (stock L) n 𝒜 := by
    refine congrArg (Prog.bind _) (funext fun a => congrArg (Prog.bind _) (funext fun f => congrArg (fun p => Prog.bind (Prog.via _ p) _) ?_))
    exact serve_asPlayer a _ _ fun _ _ h => by cases h
  change chance P (stock L) n (rival fun i => asPlayer (𝒜 i)) = _
  rw [chance, e, chance]
end Cost.Nilas
