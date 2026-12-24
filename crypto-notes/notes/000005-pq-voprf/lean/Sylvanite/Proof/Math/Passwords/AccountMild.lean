import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.Lands
/-! `mild` is `more` against an adversary that mends its calls. -/
namespace Sylvanite.Pw
open Final Final.Model Harden
open Sylvanite.Comp hiding pure

theorem Lands.bind_congr {Q α β} {R : Q → Type} {P : α → Prop} {f g : α → Comp Q R β} {c : Comp Q R α} (h : Lands P c)
    (e : ∀ a, P a → f a = g a) : c >>= f = c >>= g := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact congrArg (Comp.query q) (funext fun r => ih r (h r).2)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h b))

theorem Lands.sim {Q Q' α σ} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {c : Comp Q R α} (h : Lands P c)
    (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : Lands (fun o => P o.1) (c.sim k s) := by
  induction c generalizing s with
  | pure a => exact h
  | query q _ ih => exact (Lands.all (P := fun _ => True) (fun _ => trivial) (k q s)).bind fun o m _ =>
      ((ih o.1 (h o.1).2 o.2).more (Nat.zero_le m)).mono fun _ _ ⟨_, _, x⟩ => x
  | sample p _ ih => exact fun b => ih b (h b) s

theorem Lands.subst {Q Q' α} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {c : Comp Q R α} (h : Lands P c)
    (k : ∀ q, Comp Q' R' (R q)) : Lands P (c.subst k) := by
  induction c with
  | pure a => exact h
  | query q _ ih => exact (Lands.all (P := fun _ => True) (fun _ => trivial) (k q)).bind fun o m _ =>
      ((ih o (h o).2).more (Nat.zero_le m)).mono fun _ _ ⟨_, _, x⟩ => x
  | sample p _ ih => exact fun b => ih b (h b)

theorem sim_state_inv {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    {h' : ∀ q, τ → Comp Q' R' (R q × τ)} (e : σ → τ) (I : σ → Prop) (hI : ∀ q s, I s → Lands (I ·.2) (h q s))
    (he : ∀ q s, I s → h' q (e s) = Prod.map id e <$> h q s) (A : Comp Q R α) {s} (i : I s) :
    A.sim h' (e s) = Prod.map id e <$> A.sim h s := by
  induction A generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b i)
  | query q k ih =>
    simp only [sim_query, map_bind, he q s i, bind_map_left, Prod.map, id]
    exact (hI q s i).bind_congr fun o x => ih _ x

/-- Games whose steps agree under the map `e` on the states that have `I` play alike. -/
theorem Game.play_inv {G RG α Leak} {M : Model Bytes H} {g g' : Game G RG α} (e : ∀ {K St SK}, g.σ K St SK → g'.σ K St SK)
    (I : ∀ {K St SK}, g.σ K St SK → Prop) {s₀ : ∀ {K St SK}, g.σ K St SK} (i₀ : ∀ {K St SK}, I (s₀ : g.σ K St SK))
    (h₀ : ∀ {K St SK}, g.init = pure (s₀ : g.σ K St SK) ∧ g'.init = pure (e (s₀ : g.σ K St SK)))
    (hI : ∀ {K St SK} q (s : g.σ K St SK), I s → Lands (I ·.2) (g.step q s))
    (h₁ : ∀ {K St SK} q (s : g.σ K St SK), I s → g'.step q (e s) = Prod.map id e <$> g.step q s)
    (h₂ : ∀ {K St SK} n (s : g.σ K St SK), g.tick n s = s ∧ g'.tick n (e s) = e s)
    (h₃ : ∀ {K St SK} a (s : g.σ K St SK), g'.judge a (e s) = g.judge a s)
    (S : Scheme Bytes H Leak) (hard) (A : Adv M Leak G RG α) : g.play S hard A = g'.play S hard A := by
  simp only [Game.play, h₀.1, h₀.2, hon, Comp.pure_def, sim_pure, subst_pure, Comp.pure_bind']
  congr 1
  refine Eq.symm ((congrArg _ (sim_state_inv (Prod.map e id) (I ·.1) ?_ ?_ A (s := (s₀, [])) i₀)).trans
    ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun _ => h₃ ..))))
  · rintro (q | q | q) s i
    · exact Spends.map (Lands.all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => by rw [(h₂ ..).1]; exact i
    · have := ((hI q s.1 i).sim (world S hard) s.2)
      refine Lands.subst (Spends.map this ?_) _
      exact fun _ _ x => x
    · exact i
  · rintro (q | q | q) s i
    · simp only [Functor.map_map, Prod.map, (h₂ _ _).1, (h₂ _ _).2, id]
    · simp only [Prod.map, h₁ q s.1 i, sim_map, subst_map, Functor.map_map, id]
    · rfl

namespace Account
variable {K St SK : Type} (shape : Bytes → Option Shape) (b : Bool)

def Rear.sided (s : Rear K St) : Sided :=
  ⟨s.back.jobs, s.back.stored.map (·.2), s.back.unknown, s.hushed, s.got.map (·.1)⟩
/-- Only checks are hushed, and `got` finds the sides of its check. -/
def Rear.Hush (s : Rear K St) : Prop := (∀ j ∈ s.hushed, ∃ v, s.back.jobs[j]? = some (v, false)) ∧
  ∀ x ∈ s.got, ∃ v, s.back.jobs[x.1]? = some (v, false) ∧ s.back.opened[x.2]? = some v

theorem more_sided (q) (s : Rear K St) (h : s.Hush) :
    Lands (fun o => o.2.sided = s.sided.next q o.1 ∧ o.2.Hush) ((more shape b).step (SK := SK) q s) := by
  have any {α} (c : Hon K St SK α) : Lands (fun _ => True) c := Lands.all (fun _ => trivial) c
  have app {β} {l : List β} {j : ℕ} {y} (x) (e : l[j]? = some y) : (l ++ x)[j]? = some y := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  have grow {s : Rear K St} (h : s.Hush) (x) : (∀ j ∈ s.hushed, ∃ v, (s.back.jobs ++ [x])[j]? = some (v, false)) ∧
      ∀ y ∈ s.got, ∃ v, (s.back.jobs ++ [x])[y.1]? = some (v, false) ∧ s.back.opened[y.2]? = some v :=
    ⟨fun j m => (h.1 j m).imp fun _ => app _, fun j m => (h.2 j m).imp fun _ => .imp_left (app _)⟩
  have d : Lands (fun t => t.sided = s.sided ∧ t.Hush) (s.draw (SK := SK)) := by
    unfold Rear.draw; split
    · exact ⟨rfl, h⟩
    · exact Spends.map (any _) fun _ _ _ => ⟨rfl, h⟩
  refine Spends.bind d fun t m ⟨e, h⟩ => (Spends.more (n := 0) (Φ := fun o _ => o.2.sided = s.sided.next q o.1 ∧ o.2.Hush) ?_
    (Nat.zero_le m)).mono fun _ _ ⟨_, _, x⟩ => x
  rw [← e]
  clear e d
  rcases q with _ | (_ | _ | ⟨c, i | a, pw⟩ | _ | ⟨j, r⟩) | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, j⟩ <;>
    simp only [Rear.act, Back.step, Back.begin, Sided.next]
  · exact ⟨rfl, h⟩
  · exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, h⟩) fun _ _ => id
  · split
    · exact ⟨rfl, h⟩
    · exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, grow h _⟩) fun _ _ => id
  · simp only [Rear.sided, List.getElem?_map]
    rcases t.back.stored[i]? with _ | ⟨r, a, e⟩
    · exact ⟨rfl, h⟩
    · simp only [Option.map_some, Option.elim_some]
      split
      · exact ⟨rfl, h⟩
      · exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, grow h _⟩) fun _ _ => id
  · by_cases x : ∃ u ∈ t.back.unknown, (u.1 = a.1) ≠ (u.2 = a.2)
    · rw [if_pos x, if_pos (show ∃ u ∈ t.sided.unknown, _ from x)]; exact ⟨rfl, h⟩
    · rw [if_neg x, if_neg (show ¬ ∃ u ∈ t.sided.unknown, _ from x)]
      exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, grow h _⟩) fun _ _ => id
  · exact ⟨rfl, h⟩
  · refine Spends.map (Spends.map (Φ := fun _ _ => True) (any _) fun ⟨r, x⟩ _ _ => ?_) fun _ _ => id
    have more (v) : ∀ y ∈ t.got, ∃ u, t.back.jobs[y.1]? = some (u, false) ∧ (t.back.opened ++ [v])[y.2]? = some u :=
      fun y m => (h.2 y m).imp fun _ => .imp_right (app _)
    by_cases m : j ∈ t.hushed
    · obtain ⟨v, e⟩ := h.1 j m
      rcases r with y | _ <;> simp only [e, m, Rear.sided, not_true, false_and, if_false, true_and, Except.map]
      · refine ⟨?_, h⟩
        by_cases c : (Except.error y : Except Err Unit) = .error .denied <;> simp only [c, if_true, if_false]
      · exact ⟨by simp only [reduceCtorEq, if_false, if_true], h.1, more _⟩
    · rcases r with _ | _ <;> rcases e : t.back.jobs[j]? with _ | ⟨v, _ | _⟩ <;>
        simp only [e, m, false_and, if_false, Rear.sided, Except.map, List.map_append, List.map_cons, List.map_nil,
          lt_irrefl, and_false, not_false_iff, true_and, List.length_append, List.length_singleton, Nat.lt_add_one, if_true]
      any_goals exact h
      refine ⟨h.1, fun y o => ?_⟩
      rcases List.mem_cons.1 o with rfl | o
      exacts [⟨v, e, List.getElem?_concat_length⟩, more _ y o]
  · simp only [Rear.sided, List.getElem?_map]
    rcases t.back.stored[i]? with _ | x
    · exact ⟨rfl, h⟩
    · exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, grow h _⟩) fun _ _ => id
  · simp only [Rear.sided, List.getElem?_map]
    rcases t.back.stored[i]? with _ | x
    · exact ⟨rfl, h⟩
    · refine Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, fun j m => ?_, (grow h _).2⟩) fun _ _ => id
      rcases List.mem_cons.1 m with rfl | m
      exacts [⟨_, List.getElem?_concat_length⟩, (grow h _).1 j m]
  · rcases e : t.got.lookup j with _ | i
    · have : j ∉ t.sided.got := fun m => by
        obtain ⟨y, o, rfl⟩ := List.mem_map.1 m
        simpa using List.lookup_eq_none_iff.1 e y o
      rw [if_neg this]; exact ⟨rfl, h⟩
    · have o : (j, i) ∈ t.got := by
        obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 e
        simp [e]
      obtain ⟨v, e₁, e₂⟩ := h.2 _ o
      rw [if_pos (show j ∈ t.sided.got from List.mem_map.2 ⟨_, o, rfl⟩), show t.sided.jobs[j]? = _ from e₁]
      simp only [Option.elim_some, show t.back.opened[i]? = _ from e₂]
      exact Spends.map (Spends.map (any _) fun _ _ _ => ⟨rfl, grow h _⟩) fun _ _ => id

theorem mild_hush (q) (s : Rear K St) (h : s.Hush) : Lands (·.2.Hush) ((mild shape b).step (SK := SK) q s) :=
  Spends.map (more_sided shape b _ s h) fun _ _ x => x.2

private theorem one (q) (s : Rear K St) (h : s.Hush) :
    ((more shape b).through safe).step q (s.sided, s) =
      Prod.map id (fun s : Rear K St => (s.sided, s)) <$> (mild shape b).step (SK := SK) q s := by
  simp only [Game.through, safe, mild]
  erw [sim_map, sim_ask, Functor.map_map, Functor.map_map]
  exact Lands.congr ((more_sided shape b _ s h).mono fun o _ e => by simp only [Prod.map, id, e.1]; rfl)

variable {Leak α : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard) (A : Adv M Leak More More.Ans Bool)

theorem mild_play : (mild shape b).play S hard A = (more shape b).play S hard (safe.adv A) := by
  rw [← play_through]
  exact Game.play_inv (g := mild shape b) (g' := (more shape b).through safe) (fun s => (s.sided, s)) Rear.Hush (s₀ := {})
    ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (mild_hush shape b) (one shape b) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ..

theorem mildSlip_play : (mildSlip shape b).play S hard A = (slip shape b).play S hard (safe.adv A) := by
  rw [← play_through]
  exact Game.play_inv (g := mildSlip shape b) (g' := (slip shape b).through safe) (fun s => (s.sided, s)) Rear.Hush (s₀ := {})
    ⟨nofun, nofun⟩ ⟨rfl, rfl⟩ (mild_hush shape b) (one shape b) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) ..

theorem safe_light : safe.Light More.weights More.weights :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩⟩

theorem safe_bounds {A : Adv M Leak More More.Ans α} {b} (h : More.weights.Bounds A b) : More.weights.Bounds (safe.adv A) b :=
  (safe.bounds safe_light h).1

end Account
end Sylvanite.Pw
