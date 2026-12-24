import MoulinCores.Proof.Engine.Runs.Entries
import Common.Tools.Same

/-! # Programs in which each entry follows a call that hands in its value -/
noncomputable section
namespace MoulinCores.Run.Enters
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
variable {G : Setting} [G.Chosen] {α β σ : Type}

/-- The run whose value was handed in last and is still unread. -/
def next : G.Both → Option (G.H × ℕ) → Option (G.H × ℕ) | .inl (.give i n _), _ => some (i, n) | .inr (.enter ..), _ => none | _, e => e
/-- On each path each entry is for this run. -/
def Primed : Prog G.Both (Both.Ans G) α → Option (G.H × ℕ) → Prop
  | .ret _, _ => True
  | .draw _ k, e => ∀ b, Primed (k b) e
  | .ask c k, e => (∀ i n a b, c = .inr (.enter i n a b) → e = some (i, n)) ∧ ∀ r, Primed (k r) (next c e)
/-- Values are not handed in. -/
def drop : (c : G.Both) → Prog G.Both (Both.Ans G) (Both.Ans G c) | .inl (.give ..) => pure () | c => call c

omit [G.Chosen] in
theorem touch_cases (c : G.Both) : touches c = false ∨ (∃ i n y, c = .inl (.give i n y)) ∨ ∃ i n a b, c = .inr (.enter i n a b) := by
  rcases c with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
    first | exact .inl rfl | exact .inr (.inl ⟨_, _, _, rfl⟩) | exact .inr (.inr ⟨_, _, _, _, rfl⟩)
omit [G.Chosen] in
theorem next_quiet {c : G.Both} (h : touches c = false) (e) : next c e = e := by
  rcases c with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | cases h
omit [G.Chosen] in
theorem drop_quiet {c : G.Both} (h : ∀ i n y, c ≠ .inl (.give i n y)) : drop c = call c := by
  rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact absurd rfl (h _ _ _)

namespace Primed
omit [G.Chosen]
variable {p : Prog G.Both (Both.Ans G) α} {f : α → Prog G.Both (Both.Ans G) β} {e e' : Option (G.H × ℕ)}
theorem mono (h : Primed p e) (l : e = none ∨ e = e') : Primed p e' := by
  induction p generalizing e e' with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h b) l
  | ask c k ih =>
    refine ⟨fun i n a b x => l.elim (fun z => nomatch z.symm.trans (h.1 i n a b x)) fun z => z ▸ h.1 i n a b x, fun r => ih r (h.2 r) ?_⟩
    rcases touch_cases c with q | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    exacts [by rwa [next_quiet q, next_quiet q], .inr rfl, .inl rfl]
theorem bind (h : Primed p e) (hf : ∀ a, Primed (f a) none) : Primed (p >>= f) e := by
  induction p generalizing e with
  | ret a => exact (hf a).mono (.inl rfl)
  | draw _ k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map (g : α → β) (h : Primed p e) : Primed (g <$> p) e := h.bind (f := fun a => pure (g a)) fun _ => trivial
theorem quiet_bind (h : p.Calls touches 0) (hf : ∀ a, Primed (f a) e) : Primed (p >>= f) e := by
  induction p with
  | ret a => exact hf a
  | draw _ k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    have q : touches c = false := by simpa using h.1
    exact ⟨fun i n a b x => (by subst x; exact nomatch q), fun r => (next_quiet q e).symm ▸ ih r (by simpa using h.2 r)⟩
theorem quiet (h : p.Calls touches 0) (e) : Primed p e := bind_pure p ▸ quiet_bind (f := pure) h fun _ => trivial
theorem serve {Q : Type} {A : Q → Type} {h : (c : Q) → σ → Prog G.Both (Both.Ans G) (A c × σ)} (hh : ∀ c s, Primed (h c s) none)
    (x : Prog Q A α) (s : σ) : Primed (x.serve h s) none := by
  induction x generalizing s with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b s
  | ask c k ih => exact (hh c s).bind fun r => ih r.1 r.2
/-- A host that hands values and entries on, and makes no such call of its own. -/
theorem below {h : (c : G.Both) → σ → Prog G.Both (Both.Ans G) (Both.Ans G c × σ)} (hit : ∀ c s, touches c → h c s = (·, s) <$> call c)
    (off : ∀ c s, touches c = false → (h c s).Calls touches 0) (hp : Primed p e) (s : σ) : Primed (p.serve h s) e := by
  induction p generalizing e s with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (hp b) s
  | ask c k ih =>
    show Primed (h c s >>= fun r => (k r.1).serve h r.2) e
    by_cases q : touches c
    · rw [hit c s q]; exact ⟨hp.1, fun r => ih r (hp.2 r) s⟩
    · have q : touches c = false := by simpa using q
      exact quiet_bind (off c s q) fun r => ih r.1 (next_quiet q e ▸ hp.2 r.1) r.2
end Primed

omit [G.Chosen] in
theorem calls_acts {o : G.Adv → Bool} {o' : G.Both → Bool} (h : ∀ z, o' (.inr z) = o z) {p : G.Acts α} {k} (hp : p.Calls o k) : (acts p).Calls o' k :=
  Nat.one_mul k ▸ Calls.via (k := 1) (fun z => (Calls.call _).mono (by rw [h, Nat.one_mul])) hp
omit [G.Chosen] in
theorem touches_adv (z : G.Adv) : touches (.inr z : G.Both) = isEnter z := by cases z <;> rfl
omit [G.Chosen] in
theorem primed_acts {p : G.Acts α} {i n} (h₁ : p.Calls isEnter 1) (h₂ : p.Calls (elsewhere i n) 0) : Primed (acts p) (some (i, n)) := by
  induction p with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask z k ih =>
    by_cases e : isEnter z = false
    · have t : touches (.inr z : G.Both) = false := (touches_adv z).trans e
      exact ⟨fun _ _ _ _ x => (by cases x; exact nomatch e), fun r => (next_quiet t _).symm ▸ ih r (by simpa [e] using h₁.2 r) (by simpa using h₂.2 r)⟩
    · obtain ⟨j, m, a, b, rfl⟩ : ∃ j m a b, z = .enter j m a b := by cases z <;> first | exact ⟨_, _, _, _, rfl⟩ | simp [isEnter] at e
      obtain ⟨rfl, rfl⟩ : j = i ∧ m = n := by simpa [elsewhere] using h₂.1
      exact ⟨fun _ _ _ _ x => (by cases x; rfl), fun r => .quiet (calls_acts touches_adv (h₁.2 r)) _⟩

variable (X : G.Profile) (M : G.Program → G.Matching)
theorem primed_front (c : G.Call) (s : G.Sim) : Primed (front X M c s) none := by
  have q {γ : Type} {x : G.Acts γ} (h : x.Calls isEnter 0) : Primed (acts x) none := .quiet (calls_acts touches_adv h) _
  cases c with
  | hash | store | draw | result | peek => exact .quiet (Calls.call_zero rfl 0).map _
  | fix k => exact q (fix_calls only_enter ..)
  | aside i n => exact q (aside_calls only_enter ..)
  | verdict i n => exact q (verdict_calls only_enter ..)
  | join i n => exact ⟨nofun, fun _ => primed_acts (join_calls only_enter (fun _ _ => le_rfl) ..) (join_calls (only_elsewhere i n) (by simp [elsewhere]) ..)⟩
  | reply i n => exact ⟨nofun, fun _ => primed_acts (reply_calls only_enter (fun _ _ => le_rfl) ..) (reply_calls (only_elsewhere i n) (by simp [elsewhere]) ..)⟩
  | start i x priv =>
    refine ⟨nofun, fun a => ?_⟩
    obtain _ | ⟨rid, n⟩ := a
    exacts [trivial, (q (started_calls ..)).map _]

variable (y₀ : G.Read → G.Entry) [Subsingleton (G.Read → G.Entry)]
theorem primed_star {p : Prog G.Both (Both.Ans G) α} {e} (h : Primed p e) (u : G.Func × G.oracle.σ) (hu : ∀ i n, e = some (i, n) → u.1.entry i n = some y₀) :
    (lawWith (host X M) p u).map (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) p (wipe u) := by
  induction p generalizing e u with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih =>
    show PMF.map _ (l.bind _) = l.bind _
    rw [PMF.map_bind]
    exact congrArg l.bind (funext fun b => ih b (h b) u hu)
  | ask c k ih =>
    show PMF.map _ (((host X M) c u).bind fun r => lawWith _ (k r.1) r.2) = (star X M y₀ c (wipe u)).bind fun r => lawWith _ (k r.1) r.2
    rw [PMF.map_bind]
    rcases touch_cases c with t | ⟨i, n, y, rfl⟩ | ⟨i, n, a, b, rfl⟩
    · rw [← star_quiet X M y₀ t, PMF.bind_map]
      refine bind_congr_support _ fun r hr => ih r.1 (h.2 r.1) r.2 fun i n z => ?_
      rw [answer_quiet X M t] at hr
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact hu i n (next_quiet t e ▸ z)
    · rw [give_eq, star_give, PMF.pure_bind, PMF.pure_bind]
      exact ih () (h.2 ()) _ (by rintro _ _ ⟨⟩; simp [refill, put, Subsingleton.elim y y₀])
    · rw [← answer_enter X M y₀ (hu i n (h.1 i n a b rfl)), PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2 nofun)
omit [Subsingleton (G.Read → G.Entry)] in
theorem star_drop (p : Prog G.Both (Both.Ans G) α) (u : G.Func × G.oracle.σ) :
    lawWith (star X M y₀) (p.via drop) (wipe u) = lawWith (star X M y₀) p (wipe u) := by
  have same (c u) : (star X M y₀ c u).map (fun r => (r.1, wipe r.2)) = star X M y₀ c (wipe u) := by
    rw [← passing_star, star, PMF.map_comp]; rfl
  rw [lawWith_via, ← lawWith_abs wipe same p u]
  refine (lawWith_abs (h := star X M y₀) wipe (fun c u => ?_) p u).symm
  by_cases g : ∃ i n y, c = .inl (.give i n y)
  · obtain ⟨i, n, y, rfl⟩ := g
    rw [star_give, PMF.pure_map]; rfl
  · rw [drop_quiet fun i n y z => g ⟨i, n, y, z⟩, lawWith_call, same]
/-- **The values may be handed in at the entries themselves.** -/
theorem primed_law {p : Prog G.Both (Both.Ans G) α} (h : Primed p none) : (func X M).law p = (func X M).law ((p.via drop).via (passing y₀)) := by
  rw [passing_law, Env.law, answer_eq]
  refine congrArg _ (funext fun u : G.Func × G.oracle.σ => ?_)
  rw [star_drop, ← primed_star X M y₀ h u nofun, PMF.map_comp]; rfl

end MoulinCores.Run.Enters
