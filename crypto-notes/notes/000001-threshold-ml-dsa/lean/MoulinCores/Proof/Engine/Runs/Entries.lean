import MoulinCores.Proof.Engine.Runs.Enters
import Common.Tools.Law

/-! # Empty entries may be handed in at the entry itself

If all entries are equal, the functionality may get its entry just before each call that reads it. -/
noncomputable section
namespace MoulinCores.Run.Enters
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
variable {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (y₀ : G.Read → G.Entry)

/-- The state with other entries. -/
def refill (s : G.Func) (y : G.H → ℕ → Option (G.Read → G.Entry)) : G.Func := { s with entry := y }
/-- The state with no entry. -/
def wipe (u : G.Func × G.oracle.σ) : G.Func × G.oracle.σ := (refill u.1 fun _ _ => none, u.2)
/-- The code of both sides. -/
def both : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func) | .inl c => user X c | .inr c => adversary M c
/-- The functionality over its oracle. -/
def host := under G.oracle.answer (both X M)
theorem answer_eq : (func X M).answer = host X M := by
  show under _ _ = under _ _; congr
/-- The call reads or writes an entry. -/
def touches : G.Both → Bool | .inl (.give ..) | .inr (.enter ..) => true | _ => false

theorem both_refill {c : G.Both} (h : touches c = false) (s : G.Func) (y) :
    both X M c (refill s y) = (fun r => (r.1, refill r.2 y)) <$> both X M c s := by
  rcases c with (_ | _ | ⟨i, x, priv⟩ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | ⟨i, n, o⟩) <;> simp only [touches, reduceCtorEq] at h
  · rfl
  · simp only [both, user]
    rw [apply_ite (Functor.map _)]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · simp only [both, user]
    split
    · rfl
    · rw [apply_ite (Functor.map _), map_bind]
      refine ite_congr rfl (fun _ => congrArg _ (funext fun rid => ?_)) fun _ => rfl
      rw [map_pure, apply_ite (fun r : _ × G.Func => (r.1, refill r.2 y))]
      exact congrArg _ (ite_congr rfl (fun _ => rfl) fun _ => rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  all_goals simp only [both, adversary, map_pure, show (refill s y).stand = s.stand from rfl, show (refill s y).records = s.records from rfl]
  all_goals congr 2
  all_goals repeat' first | rfl | contradiction | split

theorem both_enter {i n e o} {s : G.Func} (h : s.entry i n = some y₀) :
    (fun r => (r.1, refill r.2 fun _ _ => none)) <$> both X M (.inr (.enter i n e o)) s =
      (fun r => (r.1, refill r.2 fun _ _ => none)) <$> both X M (.inr (.enter i n e o)) (refill s (put (fun _ _ => none) i n (some y₀))) := by
  have e' : put (G := G) (fun _ _ => none) i n (some y₀) i n = some y₀ := by simp [put]
  simp only [both, adversary, refill, h, e', Func.streams, Func.note]
  repeat' first | rfl | split

/-- Each entry comes with its value. -/
def passing : (c : G.Both) → Prog G.Both (Both.Ans G) (Both.Ans G c)
  | .inr (.enter j n e o) => (call (Sum.inl (User.give j n y₀)) : Prog G.Both (Both.Ans G) _) >>= fun _ => call (Sum.inr (Adv.enter j n e o))
  | c => call c
/-- The functionality on states with no entry. -/
def star (c : G.Both) (u : G.Func × G.oracle.σ) : PMF (Both.Ans G c × G.Func × G.oracle.σ) :=
  (lawWith (host X M) (passing y₀ c) u).map fun r => (r.1, wipe r.2)

theorem give_eq (i n y) (u : G.Func × G.oracle.σ) :
    (host X M) (.inl (.give i n y)) u = .pure ((), refill u.1 (put u.1.entry i n (some y)), u.2) := PMF.pure_map _ _
theorem answer_quiet {c : G.Both} (h : touches c = false) (u : G.Func × G.oracle.σ) :
    (host X M) c u = ((host X M) c (wipe u)).map fun r => (r.1, refill r.2.1 u.1.entry, r.2.2) := by
  rw [host, under, under, show both X M c u.1 = both X M c (refill (wipe u).1 u.1.entry) from rfl, both_refill X M h, lawWith_map,
    PMF.map_comp, PMF.map_comp]
  rfl
theorem answer_enter {i n e o} {u : G.Func × G.oracle.σ} (h : u.1.entry i n = some y₀) :
    ((host X M) (.inr (.enter i n e o)) u).map (fun r => (r.1, wipe r.2)) = star X M y₀ (.inr (.enter i n e o)) (wipe u) := by
  have k (s : G.Func) : ((host X M) (.inr (.enter i n e o)) (s, u.2)).map (fun r => (r.1, wipe r.2)) =
      (lawWith G.oracle.answer ((fun r => (r.1, refill r.2 fun _ _ => none)) <$> both X M (.inr (.enter i n e o)) s) u.2).map
        fun r => (r.1.1, r.1.2, r.2) := by
    rw [host, under, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
  rw [star, passing, lawWith_call_seq, give_eq, PMF.pure_bind, lawWith_call]
  exact (k u.1).trans ((congrArg _ (congrArg (lawWith _ · _) (both_enter X M y₀ h))).trans (k _).symm)
theorem star_quiet {c : G.Both} (h : touches c = false) (u : G.Func × G.oracle.σ) :
    ((host X M) c u).map (fun r => (r.1, wipe r.2)) = star X M y₀ c (wipe u) := by
  have : passing y₀ c = call c := by
    rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | simp [touches] at h
  rw [star, this, lawWith_call, answer_quiet X M h u, PMF.map_comp]
  rfl
theorem star_give (i n y) (u : G.Func × G.oracle.σ) : star X M y₀ (.inl (.give i n y)) u = .pure ((), wipe u) := by
  rw [star, passing, lawWith_call, give_eq, PMF.pure_map]; rfl
  · nofun
/-- With its entry before each entry, the functionality is `star`. -/
theorem passing_star (c : G.Both) (u : G.Func × G.oracle.σ) :
    (lawWith (host X M) (passing y₀ c) u).map (fun r => (r.1, wipe r.2)) = star X M y₀ c (wipe u) := by
  by_cases h : touches c = false
  · rw [← star_quiet X M y₀ h]
    have : passing y₀ c = call c := by
      rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | simp [touches] at h
    rw [this, lawWith_call]
  · rcases c with (_ | _ | _ | ⟨i, n, y⟩ | _ | _) | (_ | _ | _ | _ | _ | _ | ⟨i, n, e, o⟩ | _ | _) <;> simp only [touches, not_true] at h
    · exact (star_give X M y₀ i n y u).trans (star_give X M y₀ i n y (wipe u)).symm
    · rw [passing, lawWith_call_seq, give_eq, PMF.pure_bind, lawWith_call]
      exact answer_enter X M y₀ (u := (refill u.1 (put u.1.entry i n (some y₀)), u.2)) (by simp [refill, put])

/-- An entry for another run than `n` of `i`. -/
def elsewhere (i : G.H) (n : ℕ) : G.Adv → Bool | .enter j m .. => decide (¬ (j = i ∧ m = n)) | _ => false
theorem only_enter : Only (G := G) isEnter := fun _ h => h
theorem only_elsewhere (i : G.H) (n : ℕ) : Only (elsewhere i n) := fun z h => by cases z <;> first | rfl | simp [isEnter] at h

theorem acts_star {α : Type} (p : G.Acts α) (u : G.Func × G.oracle.σ)
    (h : p.Calls isEnter 0 ∨ ∃ i n, p.Calls isEnter 1 ∧ p.Calls (elsewhere i n) 0 ∧ u.1.entry i n = some y₀) :
    (lawWith (host X M) (acts p) u).map (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) (acts p) (wipe u) := by
  induction p generalizing u with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih =>
    show PMF.map _ (l.bind _) = l.bind _
    rw [PMF.map_bind]
    exact congrArg l.bind (funext fun b => ih b u (h.imp (· b) fun ⟨i, n, h⟩ => ⟨i, n, h.1 b, h.2.1 b, h.2.2⟩))
  | ask z k ih =>
    show PMF.map _ (((host X M) (.inr z) u).bind fun r => lawWith _ (acts (k r.1)) r.2) =
      (star X M y₀ (.inr z) (wipe u)).bind fun r => lawWith _ (acts (k r.1)) r.2
    rw [PMF.map_bind]
    by_cases e : isEnter z = false
    · have t : touches (.inr z : G.Both) = false := by cases z <;> first | rfl | simp [isEnter] at e
      rw [← star_quiet X M y₀ t, PMF.bind_map]
      refine bind_congr_support _ fun r hr => ih r.1 r.2 (h.imp (fun h => by simpa using h.2 r.1) fun ⟨i, n, h⟩ => ⟨i, n, ?_, ?_, ?_⟩)
      · simpa [e] using h.1.2 r.1
      · simpa using h.2.1.2 r.1
      · rw [answer_quiet X M t] at hr
        obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact h.2.2
    · obtain ⟨j, m, a, b, rfl⟩ : ∃ j m a b, z = .enter j m a b := by cases z <;> first | exact ⟨_, _, _, _, rfl⟩ | simp [isEnter] at e
      rcases h with h | ⟨i, n, h₁, h₂, h₃⟩
      · exact absurd h.1 (by simp [isEnter])
      · obtain ⟨rfl, rfl⟩ : j = i ∧ m = n := by simpa [elsewhere] using h₂.1
        rw [← answer_enter X M y₀ h₃, PMF.bind_map]
        exact congrArg _ (funext fun r => ih r.1 r.2 (.inl (h₁.2 r.1)))

/-- The ideal world's answer to a call, with no entry handed in. -/
def bare : (c : G.Call) → G.Sim → Prog G.Both (Both.Ans G) (Call.Ans G c × G.Sim)
  | .join i n y _, s => acts (simulator X M (.join i n y) s)
  | .reply i n e _, s => acts (simulator X M (.reply i n e) s)
  | c, s => front X M c s

theorem front_star [Subsingleton (G.Read → G.Entry)] (c : G.Call) (s : G.Sim) (u : G.Func × G.oracle.σ) :
    (lawWith (host X M) (front X M c s) u).map (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) (bare X M c s) (wipe u) := by
  have one {c : G.Both} (h : touches c = false) {β : Type} (f : Both.Ans G c → β) :
      (lawWith (host X M) (f <$> call c) u).map (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) (f <$> call c) (wipe u) := by
    rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call, ← star_quiet X M y₀ h, PMF.map_comp, PMF.map_comp]; rfl
  have given {α : Type} (i n y) (p : G.Acts α) (h₁ : p.Calls isEnter 1) (h₂ : p.Calls (elsewhere i n) 0) :
      (lawWith (host X M) ((call (Sum.inl (User.give i n y)) : Prog G.Both (Both.Ans G) _) >>= fun _ => acts p) u).map
        (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) (acts p) (wipe u) := by
    rw [lawWith_call_seq, give_eq, PMF.pure_bind]
    exact acts_star X M y₀ p _ (.inr ⟨i, n, h₁, h₂, by simp [refill, put, Subsingleton.elim y y₀]⟩)
  cases c with
  | hash | store | draw | result | peek => exact one rfl _
  | fix k => exact acts_star X M y₀ _ u (.inl (fix_calls only_enter ..))
  | aside i n => exact acts_star X M y₀ _ u (.inl (aside_calls only_enter ..))
  | verdict i n => exact acts_star X M y₀ _ u (.inl (verdict_calls only_enter ..))
  | join i n => exact given i n _ _ (join_calls only_enter (fun _ _ => le_rfl) ..) (join_calls (only_elsewhere i n) (by simp [elsewhere]) ..)
  | reply i n => exact given i n _ _ (reply_calls only_enter (fun _ _ => le_rfl) ..) (reply_calls (only_elsewhere i n) (by simp [elsewhere]) ..)
  | start i x priv =>
    simp only [bare, front]
    rw [lawWith_call_seq, lawWith_call_seq, PMF.map_bind, ← star_quiet X M y₀ rfl, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨_ | ⟨rid, n⟩, v⟩ := r
    · exact PMF.pure_map _ _
    · simp only [Function.comp, lawWith_map]
      rw [← acts_star X M y₀ _ v (.inl (started_calls ..)), PMF.map_comp, PMF.map_comp]; rfl

/-- **The ideal world is the functionality with no entries, below the simulator.** -/
theorem ideal_law [Subsingleton (G.Read → G.Entry)] {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (ideal X M).law A = (func X M).start.bind fun u => (lawWith (star X M y₀) (Prod.fst <$> A.serve (bare X M)
      ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩) (wipe u)).map Prod.fst := by
  rw [ideal, Env.law, Env.served, PMF.bind_map, answer_eq]
  refine congrArg _ (funext fun u => ?_)
  have := lawWith_abs (h := under (host X M) (front X M)) (h' := under (star X M y₀) (bare X M)) (fun v => (v.1, wipe v.2))
    (fun c v => by rw [under, under, ← front_star, PMF.map_comp, PMF.map_comp]; rfl) A
    (⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, u)
  rw [lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp]
  exact ((congrArg (PMF.map Prod.fst) this).symm.trans (PMF.map_comp ..)).symm
/-- The functionality with each entry handed in at the call is the same. -/
theorem passing_law {α : Type} (A : Prog G.Both (Both.Ans G) α) :
    (func X M).law (A.via (passing y₀)) = (func X M).start.bind fun u => (lawWith (star X M y₀) A (wipe u)).map Prod.fst := by
  rw [Env.law, answer_eq]
  refine congrArg _ (funext fun u : G.Func × G.oracle.σ => ?_)
  show (lawWith (host X M) (A.via (passing y₀)) u).map Prod.fst = _
  rw [lawWith_via, ← lawWith_abs wipe (passing_star X M y₀) A u, PMF.map_comp]; rfl

end MoulinCores.Run.Enters
