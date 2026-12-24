import Ml87.Glaze.MoulinUnaided.Bytes.Statement
import Ml87.Glaze.Common.Tools.Law
-- A copy of `MoulinUnaided.Bytes.Paths`, cut to what is used here, with no constant changed.
/-! # What each path of the channel code asks and leaves -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}
/-- Each call meets P and each result meets S. -/
def Safe (P : Q → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, S => S a
  | .draw _ k, S => ∀ b, Safe P (k b) S
  | .ask x k, S => P x ∧ ∀ r, Safe P (k r) S
theorem safe_bind {p : Prog Q R α} {f : α → Prog Q R β} {S} : Safe P (p.bind f) S ↔ Safe P p fun a => Safe P (f a) S := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact forall_congr' ih
  | ask x k ih => exact and_congr_right fun _ => forall_congr' ih
theorem safe_map {p : Prog Q R α} {f : α → β} {S} : Safe P (f <$> p) S ↔ Safe P p fun a => S (f a) := safe_bind
theorem Safe.mono {p : Prog Q R α} {S S'} (h : Safe P p S) (i : ∀ a, S a → S' a) : Safe P p S' := by
  induction p with
  | ret a => exact i a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem safe_true (p : Prog Q R α) : Safe (fun _ => True) p fun _ => True := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem Safe.via {p : Prog Q R α} {S} (h : Safe P p S) {g : (x : Q) → Prog Q' R' (R x)} (i : ∀ x, P x → Safe P' (g x) fun _ => True) :
    Safe P' (p.via g) S := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact safe_bind.2 ((i x h.1).mono fun r _ => ih r (h.2 r))
theorem Safe.serve {p : Prog Q R α} {S} (h : Safe P p S) {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (i : ∀ x s, P x → I s → Safe P' (g x s) fun r => I r.2) {s} (hs : I s) : Safe P' (p.serve g s) fun r => S r.1 ∧ I r.2 := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw d k ih => exact fun b => ih b (h b) hs
  | ask x k ih => exact safe_bind.2 ((i x s h.1 hs).mono fun r e => ih r.1 (h.2 r.1) e)
theorem Safe.mapM {ι : Type} {f : ι → Prog Q R β} : ∀ l : List ι, (∀ x ∈ l, Safe P (f x) fun _ => True) → Safe P (l.mapM f) fun _ => True
  | [], _ => trivial
  | x :: l, h => by
    rw [List.mapM_cons]
    exact safe_bind.2 ((h x (by simp)).mono fun _ _ => safe_bind.2 ((Safe.mapM l fun y m => h y (by simp [m])).mono fun _ _ => trivial))
theorem Safe.lawWith {p : Prog Q R α} {S} (h : Safe P p S) (g : (x : Q) → σ → PMF (R x × σ)) (s) : ∀ r ∈ (lawWith g p s).support, S r.1 := by
  induction p generalizing s with
  | ret a => intro r m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw d k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) s r m
  | ask x k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b.1 (h.2 b.1) b.2 r m
theorem Safe.law {p : Prog Q R α} {S} (h : Safe P p S) (E : Env Q R) : ∀ a ∈ (E.law p).support, S a := by
  intro a m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, m', e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact e ▸ h.lawWith _ s r m'
/-- Each result meets S. -/
def All : Coin.Prog Q R α → (α → Prop) → Prop
  | .ret a, S => S a
  | .coin _ k, S => ∀ b, All (k b) S
  | .ask _ k, S => ∀ r, All (k r) S
theorem all_bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {S} : All (p.bind f) S ↔ All p fun a => All (f a) S := by
  induction p with
  | ret a => rfl
  | coin d k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem all_of (p : Coin.Prog Q R α) {S : α → Prop} (h : ∀ a, S a) : All p S := by
  induction p with
  | ret a => exact h a
  | coin d k ih => exact ih
  | ask x k ih => exact ih
theorem All.mono {p : Coin.Prog Q R α} {S S'} (h : All p S) (i : ∀ a, S a → S' a) : All p S' := by
  induction p with
  | ret a => exact i a h
  | coin d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem All.safe {p : Coin.Prog Q R α} {S} (h : All p S) : Safe (fun _ => True) (ofCoins p) S := by
  induction p with
  | ret a => exact h
  | coin d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem chosen {X : Type} {p : X → Prop} (d : X) (h : ∃ x, p x) : p (if h : ∃ x, p x then h.choose else d) := by
  rw [dif_pos h]; exact h.choose_spec
theorem found {X : Type} {p : X × X → Prop} {d : X} (h : (if h : ∃ x, p x then h.choose else (d, d)).1 ≠ (if h : ∃ x, p x then h.choose else (d, d)).2) : ∃ x, p x :=
  by_contra fun c => h (by rw [dif_neg c])
theorem collision_bind {X Y : Type} (E : Env Q R) (h : X → Y) (p : Prog Q R α) (f : α → X × X) : collision E (fun y => pure (h y)) (p >>= fun r => pure (f r)) =
    E.Pr ((fun r => (f r).1 ≠ (f r).2 ∧ h (f r).1 = h (f r).2) <$> p) := by
  rw [collision, bind_assoc]; rfl
/-- A table holds only calls that were made. -/
theorem Safe.keeps {V : Q → Type} {V' : Q' → Type} {P : Q ⊕ Q' → Prop} {p : Prog (Q ⊕ Q') (Two V V') α} {S} (h : Safe P p S) (ν) :
    Safe (fun _ => True) (p.serve (keeps ν) fun _ => none) fun r => ∀ x, r.2 x ≠ none → P (.inr x) := by
  refine (h.serve (I := fun T => ∀ x, T x ≠ none → P (.inr x)) (fun x T a b => ?_) fun _ e => absurd rfl e).mono fun _ e => e.2
  rcases x with x | x
  · exact ⟨trivial, fun _ => b⟩
  · rw [Common.keeps]
    split
    · exact b
    · intro v y e
      by_cases c : y = x
      · exact c ▸ a
      · exact b y (by simpa only [update_of_ne c] using e)
end

variable {G : Setup} {F : Face G} {Γ : Suite G} {α β : Type} {ρ : Rules G} {s : Crs G}
/-- What a call of the parties' code does to the parties and views of the runs. -/
def Step : (x : Op F) → List (Run G) → x.Ans → List (Run G) → Prop
  | .base _, l, _, l' => l' = l
  | .pass .., l, _, l' => l' = l
  | .look, l, y, l' => y = l.map (fun a => (a.party, a.dg, a.wait.bind (·.1))) ∧ l' = l
  | .start j t _, l, y, l' => y = none ∧ l' = l ∨ y ≠ none ∧ j ∈ t.old ∪ t.new ∧ ∃ a : Run G, a.party = j ∧ a.dg = (t, []) ∧ l' = l ++ [a]
  | .step c r .., l, y, l' => y = none ∧ l' = l ∨ ∃ a a' : Run G, l[c]? = some a ∧ a.wait ≠ none ∧ a'.party = a.party ∧ a'.dg = (a.dg.1, r :: a.dg.2) ∧
      (y = none → a'.wait = none) ∧ l' = l.set c a'
theorem all_settle (w : World G) (μ : Mode F) (c a) (p : Steps G (Kept G)) : All (w.settle μ c a p) fun r => ∃ a' : Run G, a'.party = a.party ∧ a'.dg = a.dg ∧
    (r.1 = none → a'.wait = none) ∧ r.2.runs = w.runs.set c a' ∧ ((∃ m k, p.run = .ask (.send m) k) → r.1 ≠ none) := by
  unfold World.settle
  refine all_bind.2 (All.mono (S := fun y => (∃ m k, p.run = .ask (.send m) k) → y.isRight) ?_ fun y hy => ?_)
  · by_cases e : ∃ m k, p.run = .ask (.send m) k
    · obtain ⟨m, k, e⟩ := e
      rw [e]; exact fun _ => rfl
    · exact all_of _ fun _ c => absurd c e
  · rcases y with (_ | kept) | ⟨m, k⟩
    · exact ⟨{ a with wait := none }, rfl, rfl, fun _ => rfl, rfl, fun c => nomatch hy c⟩
    · dsimp only
      split_ifs
      · exact ⟨{ a with wait := none }, rfl, rfl, fun _ => rfl, rfl, fun c => nomatch hy c⟩
      · exact ⟨{ a with wait := none, kept := kept }, rfl, rfl, fun _ => rfl, rfl, fun c => nomatch hy c⟩
    · exact ⟨{ a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }, rfl, rfl, nofun, rfl, fun _ => nofun⟩
theorem sends_first (D : Scene G) (j x) : ∃ m k, (D.party j x).run = .ask (.send m) k := ⟨_, _, rfl⟩
theorem newcomer_sends (j : Party G) (n) : ∃ m k, (newcomer j n).run = .ask (.send m) k := ⟨_, _, rfl⟩
theorem all_parties (x : Op F) (h : Parties G) : All (parties ρ s x h) fun r => Step x h.runs r.1 r.2.runs := by
  cases x with
  | base x => exact all_bind.2 (all_of _ fun _ => rfl)
  | look => exact ⟨rfl, rfl⟩
  | start j t W =>
    refine all_bind.2 ?_
    rw [answer]
    refine iteInduction (motive := fun p => All p _) (fun ok => all_bind.2 (all_of _ fun y => ?_)) fun _ => .inl ⟨rfl, rfl⟩
    rcases y with x | _
    swap; · exact .inl ⟨rfl, rfl⟩
    refine (all_settle ..).mono fun r ⟨a', h1, h2, _, h4, h5⟩ => .inr ⟨fun c => h5 ?_ (Option.map_eq_none_iff.1 c), (Finset.mem_sdiff.1 ok.2.1).1, a', h1, h2, ?_⟩
    · split_ifs
      exacts [sends_first .., sends_first .., newcomer_sends ..]
    · exact h4.trans (by simp)
  | step c r held v y =>
    rw [parties]
    rcases ha : h.runs[c]? with _ | a
    · exact .inl ⟨rfl, rfl⟩
    dsimp only
    rcases hw : a.wait with _ | ⟨e, k⟩
    · exact .inl ⟨rfl, rfl⟩
    refine all_bind.2 ((all_settle ..).mono fun r ⟨a', h1, h2, h3, h4, _⟩ => .inr ⟨a, a', ha, by simp [hw], h1, h2, fun c => h3 ?_, h4⟩)
    exact Option.map_eq_none_iff.1 c
  | pass c v =>
    rw [parties]
    rcases h.runs[c]? with _ | a
    · rfl
    dsimp only
    split_ifs
    · exact all_bind.2 (all_of _ fun r => by show (ite _ _ _ : Parties G).runs = _; split_ifs <;> rfl)
    · rfl
end MoulinUnaided.EngineWire.Bytes
