import Sylvanite.Proof.Math.Ind.Marks
import Sylvanite.Witness.Ind
import Sylvanite.Witness.IndHolder
/-!
A client that keeps an id passes the games of Spec/Ind/Machine.lean with one class for each bit. If visits can write
and read its bits, it loses the exchange or `marked`. An instance can still escape by what it declares `known`, or by
an empty `ahead`; these must be read. A client that shows only what its user set meets the bounds at one kind.
-/
open ENNReal
namespace Sylvanite.Ind.Marks
open Final Final.Model Tok Function
variable {Q : Type} {R : Q → Type} {M : Model Q R} {α : Type}

abbrev face : Face := ⟨ℕ × Option Bool, Bool, Empty, Empty, Empty⟩
/-- Keeps an id of any length, written and shown bit by bit. -/
abbrev bits (M : Model Q R) : Machine M Empty Empty.elim face where
  St := ℕ → Bool
  Sh := Unit
  blank := fun _ => false
  init := ()
  step i s h := pure (s i.1, update s i.1 (i.2.getD (s i.1)), h)
  tell u := u.elim
  ask x := x.elim
abbrev lk : Leakage face := ⟨ℕ, fun _ => Bool, fun m i _ => m = i.1, fun i => ⟨i.1, fun _ => rfl⟩,
  fun _ => False, fun _ => True, fun w m => w ≠ m⟩
def ab : Abstract lk where
  A := ℕ → Bool
  blank := fun _ => false
  tell u := u.elim
  get m a := a m
  Upd _ := Bool
  Rest _ := ℕ → Bool
  put m u a := update a m u
  rest m a := update a m false
  ext m _ a a' e r := by
    funext k; by_cases h : k = m
    · exact h ▸ e
    · simpa [update_of_ne h] using congrFun r k
  get_put m _ u a a' _ := by simp
  rest_put m _ u a := by simp
  apart_get w m a a' p r := by
    have : m ≠ w := fun e => p e.symm
    simpa [update_of_ne this] using congrFun r m
  apart_put w m u a a' p := by
    refine ⟨update_of_ne p _ _, fun r => ?_⟩
    funext k; have := congrFun r k
    by_cases h : k = w <;> by_cases h' : k = m <;> simp_all [update_apply]
def sim (M : Model Q R) : Simulator M Empty Empty.elim ab where
  σ := Unit
  init := ()
  step _ i l s := pure (⟨l, fun _ => id⟩, i.2.getD l, s)
  ask x := x.elim
def leak : ∀ m : lk.Mode, (bits M).Sh → (bits M).St → lk.L m := fun m _ s => s m

theorem obs_zero (A : M.Adv _ _ α) : (bits M).play (Λ := lk) leak A = (sim M).play A := by
  have : (bits M).real (Λ := lk) leak = (sim M).ideal := by
    funext q x
    rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
    · obtain ⟨s, h⟩ := x
      by_cases e : m = i.1
      · subst e; simp [Machine.real, Simulator.ideal, bits, sim, ab, leak]; rfl
      · simp [Machine.real, Simulator.ideal, e]; rfl
    · exact u.elim
    · exact x.elim
    · rfl
  simp only [Machine.play, Simulator.play, this]; rfl

theorem swap_zero (A : M.Adv (Swap lk) Swap.Ans α) :
    (bits M).play (Λ := lk) leak (swapped false A) = (bits M).play (Λ := lk) leak (swapped true A) := by
  rw [obs_zero, obs_zero, Simulator.play_swapped]

theorem split_zero (A) : split (M := M) (Λ := lk) (fun _ _ _ => True) (fun _ _ => True) (fun _ => 2) A =
    (fun _ => false) <$> split (fun _ _ _ => True) (fun _ _ => True) (fun _ => 2) A :=
  split_small _ _ (fun _ s => by have := s.card_le_univ; simp at this; exact_mod_cast this) A

def put (n i : ℕ) (b : Option Bool) : M.Adv (Obs lk) (Obs.Ans lk) (Option Bool) := call (RG := Obs.Ans lk) (.step n i (i, b))
/-- Four clients get two bits each and show four different ids. -/
theorem ids : (bits M).play (Λ := lk) leak (do
    let _ ← put 1 0 (some true); let _ ← put 2 1 (some true); let _ ← put 3 0 (some true); let _ ← put 3 1 (some true)
    [0, 1, 2, 3].mapM fun n => do let a ← put n 0 none; let b ← put n 1 none; pure (a, b)) =
    pure [(some false, some false), (some true, some false), (some false, some true), (some true, some true)] := by
  simp [put, Machine.play, Machine.real, wrap_bind, wrap_map, wrap_call, wrap_pure, bits, leak, update_apply]
  all_goals rfl

/-! ### With visits it loses -/

section
variable {Λ : Leakage face} (W : Visits Λ) (D : Diary W) (f : ∀ m, (bits M).Sh → (bits M).St → Λ.L m) (v : W.V)

/-- A class that admits the input. -/
noncomputable def some_class (i : face.In) : Λ.Mode := (Λ.total i).choose
theorem takes (i l) : Λ.admits (some_class i) i l := (Λ.total i).choose_spec l

/-- Client `n` gets bit `n`. -/
noncomputable def marks : List ℕ → M.Adv (Obs Λ) (Obs.Ans Λ) Unit
  | [] => pure ()
  | n :: ns => do let _ ← call (RG := Obs.Ans Λ) (.step n (some_class (n, some true)) (n, some true)); marks ns

theorem run_marks (ns : List ℕ) (d : ns.Nodup) (g) (s : ℕ → ℕ → Bool) :
    wrap ((bits M).real f) (wrap D.kept (marks ns) g) (s, ()) =
      pure (((), fun n => if n ∈ ns then D.after (n, some true) (s n n) (g n) else g n),
        fun n => if n ∈ ns then update (s n) n true else s n, ()) := by
  induction ns generalizing s g with
  | nil => simp [marks]
  | cons n ns ih =>
    rw [marks]
    simp only [wrap_bind, wrap_call, Diary.kept_eq, Diary.next, wrap_map, Machine.real, takes, if_true, map_pure, pure_bind,
      Option.elim, Option.getD_some]
    obtain ⟨x, y⟩ := List.nodup_cons.1 d
    refine (ih y _ _).trans ?_
    congr 3
    · congr 1; funext k
      by_cases e : k = n <;> by_cases e' : k ∈ ns <;> simp_all
    · funext k
      by_cases e : k = n <;> by_cases e' : k ∈ ns <;> simp_all

abbrev one (n : ℕ) : ℕ → Bool := update (fun _ => false) n true

/-- Gives clients 0 and 1 the bits `n` and `n'`, hides them for the visit, and reads bit `n'` of the first. -/
noncomputable def reads (n n' : ℕ) : M.Adv (Swap Λ) Swap.Ans Bool := do
  let _ ← call (RG := Swap.Ans) (.obs (.step 0 (some_class (n, some true)) (n, some true)))
  let _ ← call (RG := Swap.Ans) (.obs (.step 1 (some_class (n', some true)) (n', some true)))
  let _ ← call (RG := Swap.Ans) (.hide (W.visit v) [0, 1] (Equiv.swap 0 1))
  (fun o => (o.bind (·.1)).getD false) <$> call (RG := Swap.Ans) (.obs (.step 0 (W.visit v) (n', none)))

private theorem fixes : ∀ n : ℕ, ¬ n = 0 → ¬ n = 1 → Equiv.swap 0 1 n = n := fun _ => Equiv.swap_apply_of_ne_of_ne

theorem reads_wins (read : ∀ i, ∃ a, W.on v a = (i, none)) {n n'} (ne : n ≠ n')
    (e : f (W.visit v) () (one n) = f (W.visit v) () (one n')) (b) :
    (bits M).play f (swapped b (reads W v n n')) = pure b := by
  have an : Λ.anon (W.visit v) := (W.anon _).2 (.inr ⟨v, rfl⟩)
  have ad : ∀ l, Λ.admits (W.visit v) (n', none) l := fun l => by
    obtain ⟨a, x⟩ := read n'; exact x ▸ (W.admits v a).2.2 l
  cases b <;> simp [Machine.play, swapped, reads, hidden, route, level, Machine.real, bits, takes, an, ad, e, eq_true fixes,
    ne.symm] <;> rfl

/-- Whatever leakage and diary are declared, if visit `w` can write each bit and visit `v` can read it, then the
adversary finds the hidden bit, or it splits clients with equal diaries into any number of kinds for `v`. -/
theorem ids_lose (w : W.V) (write : ∀ i, ∃ a, W.on w a = (i, some true)) (read : ∀ i, ∃ a, W.on v a = (i, none)) :
    (∃ A, ∀ b, (bits M).play f (swapped b A) = pure b) ∨ ∀ k, ∃ A,
      (bits M).play f (marked D ([W.visit ·]) id (fun _ _ => True) k A) = pure true := by
  classical
  by_cases inj : Injective fun n => f (W.visit v) () (one n)
  · refine .inr fun k => ⟨(fun _ => (v, List.range (k + 1))) <$> marks (List.range (k + 1)), ?_⟩
    simp only [Machine.play, marked, wrap_bind, wrap_map, bind_map_left]
    erw [run_marks W D f _ List.nodup_range]
    simp only [map_pure, pure_bind]
    erw [wrap_reads (l := fun t m n => f m t.2 (t.1 n)) fun _ _ _ => rfl]
    simp only [pure_bind, wrap_pure, map_pure]
    change Comp.pure _ = Comp.pure _
    congr 1
    refine (@decide_eq_true_eq _ (_)).mpr ?_
    refine ⟨⟨D.after (0, some true) false [], fun n m => ⟨?_, trivial⟩⟩, ?_⟩
    · obtain ⟨a, x⟩ := write n
      obtain ⟨a', x'⟩ := write 0
      simp only [m, if_true, id, Diary.after, ← x, ← x', (D.blind w a a').1, (D.blind w a a').2, (D.blind w a' a).1]
    rw [List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on List.nodup_range).2 fun x hx y hy e => ?_)]
    · simp
    · simp only [hx, hy, if_true, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      exact inj (eq_of_heq (Sigma.mk.inj e).2)
  · obtain ⟨n, n', e, ne⟩ := by simpa [Injective] using inj
    exact .inl ⟨_, reads_wins W f v read ne e⟩
end

/-! ### An id on a tape, whose head the user moves -/
namespace Tape

abbrev face : Face := ⟨Option Bool, Bool, ℕ, Empty, Empty⟩
def tape (M : Model Q R) : Machine M Empty Empty.elim face where
  St := ℕ × (ℕ → Bool)
  Sh := Unit
  blank := (0, fun _ => false)
  init := ()
  step i s h := pure (s.2 s.1, (s.1, update s.2 s.1 (i.getD (s.2 s.1))), h)
  tell u s := (u, s.2)
  ask x := x.elim
abbrev lk : Leakage face := ⟨Unit, fun _ => Bool, fun _ _ _ => True, fun _ => ⟨(), fun _ => trivial⟩,
  fun _ => False, fun _ => True, fun _ _ => False⟩
def ab : Abstract lk where
  A := ℕ × (ℕ → Bool)
  blank := (0, fun _ => false)
  tell u s := (u, s.2)
  get _ a := a.2 a.1
  Upd _ := Bool
  Rest _ := ℕ × (ℕ → Bool)
  put _ u a := (a.1, update a.2 a.1 u)
  rest _ a := (a.1, update a.2 a.1 false)
  ext m _ a a' e r := by
    obtain ⟨n, f⟩ := a; obtain ⟨n', f'⟩ := a'
    simp only [Prod.mk.injEq] at r e ⊢
    obtain ⟨rfl, r⟩ := r
    refine ⟨rfl, funext fun k => ?_⟩
    by_cases h : k = n
    · exact h ▸ e
    · simpa [update_of_ne h] using congrFun r k
  get_put m _ u a a' _ := by simp
  rest_put m _ u a := by simp
  apart_get w m a a' p := p.elim
  apart_put w m u a a' p := p.elim
def sim (M : Model Q R) : Simulator M Empty Empty.elim ab where
  σ := Unit
  init := ()
  step _ i l s := pure (⟨l, fun _ => id⟩, i.getD l, s)
  ask x := x.elim
def leak : ∀ m : lk.Mode, (tape M).Sh → (tape M).St → lk.L m := fun _ _ s => s.2 s.1
theorem obs_zero (A : M.Adv _ _ α) : (tape M).play (Λ := lk) leak A = (sim M).play A := by
  have : (tape M).real (Λ := lk) leak = (sim M).ideal := by
    funext q x
    rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
    · obtain ⟨s, h⟩ := x
      simp [Machine.real, Simulator.ideal, tape, sim, ab, leak]; rfl
    · rfl
    · exact x.elim
    · rfl
  simp only [Machine.play, Simulator.play, this]; rfl
theorem swap_zero (A : M.Adv (Swap lk) Swap.Ans α) :
    (tape M).play (Λ := lk) leak (swapped false A) = (tape M).play (Λ := lk) leak (swapped true A) := by
  rw [obs_zero, obs_zero, Simulator.play_swapped]

/-- The games of Machine.lean are not won, but for this leakage and simulator no diary is closed. -/
theorem not_closed (W : Visits lk) (D : Diary W) (calm) : ¬ D.Closed (sim M) calm := fun c => by
  simpa [ab] using c.tell 1 1 (0, fun _ => false) (0, fun n => n = 1) rfl (by simp [ab])
end Tape

/-! ### The same, with the head moved by an input -/
namespace Moved

abbrev face : Face := ⟨Option Bool ⊕ ℕ, Bool, Empty, Empty, Empty⟩
def tape (M : Model Q R) : Machine M Empty Empty.elim face where
  St := ℕ × (ℕ → Bool)
  Sh := Unit
  blank := (0, fun _ => false)
  init := ()
  step i s h := match i with
    | .inl i => pure (s.2 s.1, (s.1, update s.2 s.1 (i.getD (s.2 s.1))), h)
    | .inr k => pure (false, (k, s.2), h)
  tell u := u.elim
  ask x := x.elim
abbrev LL : Bool → Type | true => Bool | false => ℕ
abbrev lk : Leakage face := ⟨Bool, LL, fun m i _ => m = i.isLeft, fun i => ⟨i.isLeft, fun _ => rfl⟩,
  fun _ => False, fun m => m = true, fun _ _ => False⟩
abbrev RR : Bool → Type | true => ℕ × (ℕ → Bool) | false => ℕ → Bool
def ab : Abstract lk where
  A := ℕ × (ℕ → Bool)
  blank := (0, fun _ => false)
  tell u := u.elim
  get m a := match m with | true => a.2 a.1 | false => a.1
  Upd := LL
  Rest := RR
  put m u a := match m, u with | true, u => (a.1, update a.2 a.1 u) | false, u => (u, a.2)
  rest m a := match m with | true => (a.1, update a.2 a.1 false) | false => a.2
  ext m _ a a' e r := by
    obtain ⟨n, f⟩ := a; obtain ⟨n', f'⟩ := a'
    cases m
    · simp_all
    simp only [Prod.mk.injEq] at r e ⊢
    obtain ⟨rfl, r⟩ := r
    refine ⟨rfl, funext fun k => ?_⟩
    by_cases h : k = n
    · exact h ▸ e
    · simpa [update_of_ne h] using congrFun r k
  get_put m _ u a a' _ := by cases m <;> simp
  rest_put m _ u a := by cases m <;> simp
  apart_get w m a a' p := p.elim
  apart_put w m u a a' p := p.elim
def sim (M : Model Q R) : Simulator M Empty Empty.elim ab where
  σ := Unit
  init := ()
  step m i l s := match m, l with
    | true, l => pure (⟨l, fun _ => id⟩, (i.getLeft?.join).getD l, s)
    | false, _ => pure (⟨false, fun _ => id⟩, i.getRight?.getD 0, s)
  ask x := x.elim
def leak : ∀ m : lk.Mode, (tape M).Sh → (tape M).St → lk.L m := fun m _ s => ab.get m s
theorem obs_zero (A : M.Adv _ _ α) : (tape M).play (Λ := lk) leak A = (sim M).play A := by
  have : (tape M).real (Λ := lk) leak = (sim M).ideal := by
    funext q x
    rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
    · obtain ⟨s, h⟩ := x
      cases m <;> cases i <;> simp [Machine.real, Simulator.ideal, tape, sim, ab, leak] <;> rfl
    · exact u.elim
    · exact x.elim
    · rfl
  simp only [Machine.play, Simulator.play, this]; rfl
theorem swap_zero (A : M.Adv (Swap lk) Swap.Ans α) :
    (tape M).play (Λ := lk) leak (swapped false A) = (tape M).play (Λ := lk) leak (swapped true A) := by
  rw [obs_zero, obs_zero, Simulator.play_swapped]

/-- For this leakage and simulator, a closed diary must declare every move of the head `known`. -/
theorem known_of_closed (W : Visits lk) (D : Diary W) (calm) (c : D.Closed (sim M) calm) (k) : W.known (.inr k) := by
  have e : W.linked = true := (W.anon _).2 (.inl rfl)
  by_contra n
  by_cases m : W.mine (.inr k)
  · have := c.mine false (.inr k) (k + 1, fun _ => false) (k + 1, fun j => j = k) () () _ _ m (by rw [e]; simp [ab])
      (.pure _) (.pure _) rfl
    rw [e] at this
    simp [ab] at this
  · have l : lk.L W.linked := e ▸ true
    simpa [e] using W.all (.inr k) l n m
end Moved

/-! ### A client that other parties cannot mark -/

/-- The user sets a number, and every input on a visit (`some v`) is answered with it. -/
abbrev plain : Face := ⟨Option ℕ × ℕ, ℕ, ℕ, Empty, Empty⟩

abbrev steady (M : Model Q R) : Machine M Empty Empty.elim plain where
  St := ℕ
  Sh := Unit
  blank := 0
  init := ()
  step _ s h := pure (s, s, h)
  tell u _ := u
  ask x := x.elim

/-- `none` admits every input, `some none` those of all visits, and `some (some v)` those of visit `v`. -/
abbrev plainL : Leakage plain where
  Mode := Option (Option ℕ)
  L _ := ℕ
  admits m i _ := m = none ∨ i.1.isSome ∧ (m = some none ∨ m = some i.1)
  total _ := ⟨none, fun _ => .inl rfl⟩
  named _ := False
  anon m := m.isSome
  apart _ _ := False

abbrev visits : Visits plainL :=
  ⟨ℕ, ℕ, fun v a => (some v, a), fun v => some (some v), some none, fun _ => False, (·.1 = none), by simp,
    by rintro ⟨_ | v, a⟩ <;> simp, by rintro (_ | _ | v) <;> simp⟩

abbrev diary : Diary visits := ⟨Option ℕ, Unit, Empty, some, fun i => i.1.elim (some none) fun _ => none,
  fun _ => (), fun _ => none, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The number set last. -/
def setting (l : List (Option ℕ)) : ℕ := (l.filterMap id).headD 0

def same : Abstract plainL where
  A := ℕ
  blank := 0
  tell u _ := u
  get _ a := a
  Upd _ := Unit
  Rest _ := Unit
  put _ _ a := a
  rest _ _ := ()
  ext _ _ _ _ e _ := e
  get_put _ _ _ _ _ e := e
  rest_put _ _ _ _ := rfl
  apart_get _ _ _ _ := False.elim
  apart_put _ _ _ _ _ := False.elim

def sameSim (M : Model Q R) : Simulator M Empty Empty.elim same where
  σ := Unit
  init := ()
  step _ _ l s := pure (⟨l, fun _ => id⟩, (), s)
  ask x := x.elim

theorem steady_obs (A : M.Adv _ _ α) : (steady M).play (Λ := plainL) (fun _ _ s => s) A = (sameSim M).play A := by
  refine congrArg (Prod.fst <$> wrap · A _) (funext fun q => funext fun ⟨s, h⟩ => ?_)
  rcases q with ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩
  · simp only [Machine.real, Simulator.ideal, sameSim, same]
    split_ifs <;> rfl
  exacts [rfl, x.elim, rfl]

theorem steady_capacity : Capacity (M := M) (ι := Unit) diary (steady M) (fun _ _ s => s) (sameSim M) setting
    (fun _ _ => True) (fun _ => True) 1 1 1 Toy.chance Toy.chance (fun _ _ => True) fun _ => 0 := by
  have k : Lasts diary (sameSim M) _ := .each (D := diary) (Y := sameSim M)
    (fun (g : List (Option ℕ ⊕ Unit × Empty)) (a : ℕ) => a = setting (g.filterMap Sum.getLeft?)) rfl
    (by rintro _ ⟨_ | _, _⟩ _ _ _ j _ <;> exact .pure j) fun _ _ _ _ => rfl
  have f : ∀ {X} (m : X → List plainL.Mode) (c) (g : ℕ → diary.Pages) (x : ℕ → ℕ),
      (∀ n, x n = setting ((g n).filterMap Sum.getLeft?)) →
      Few diary m (fun g => setting (g.filterMap Sum.getLeft?)) c 1 g fun m n => same.get m (x n) :=
    fun m _ _ _ j v p => ⟨{(m v).map fun w => ⟨w, p⟩}, by simp, fun n y _ => by
      simp only [Finset.mem_singleton, same, j n, y]⟩
  exact k.capacity ⟨fun _ _ _ e => e, fun _ _ _ _ e _ => Option.some.inj e, fun _ _ _ _ _ _ _ _ _ e _ _ _ => e,
      (none, 0), none, id, rfl, fun _ _ => trivial⟩
    (fun A _ _ => by simp [steady_obs, gap]) (fun _ => by simp [Toy.chance])
    (fun g x _ => f _ _ g x) (fun g x _ => f _ _ g x) (fun g x _ => f _ _ g x) fun g x _ j => (f _ _ g x j).id

/-- The game on a visit can be won: at no kinds, and without the setting at one. -/
theorem steady_tight :
    (steady M).play (Λ := plainL) (fun _ _ s => s)
      (marked diary ([visits.visit ·]) id (fun _ _ => True) 0 (pure (0, [0]))) = pure true ∧
    (steady M).play (Λ := plainL) (fun _ _ s => s) (marked diary ([visits.visit ·]) (fun _ => ()) (fun _ _ => True) 1
      ((fun _ => (0, [0, 1])) <$> call (RG := Obs.Ans plainL) (.tell 1 1))) = pure true := by
  constructor <;> simp [Machine.play, marked, Diary.kept, Machine.real] <;> rfl

/-! ### The holder -/

open Holder in
/-- Clients with a reference each: in a class that levels two of them no request is sent. -/
theorem own_keys (lim sh) (a a' : Holder.A) (r r' : Bytes) (ne : r ≠ r')
    (h : ∀ x, (a.2.keys x).isSome ↔ x = r) (h' : ∀ x, (a'.2.keys x).isSome ↔ x = r') :
    (∀ c x, Holder.get lim sh (.job c x) a = Holder.get lim sh (.job c x) a' → (Holder.get lim sh (.job c x) a).ready = false) ∧
    Holder.get lim sh .wire a ≠ Holder.get lim sh .wire a' := by
  refine ⟨fun c x e => ?_, fun e => ?_⟩
  · have e' := congrArg Job.ready e
    obtain ⟨x1, s⟩ := a; obtain ⟨x2, s'⟩ := a'
    simp only [Holder.get] at e' ⊢
    by_contra t
    simp only [Bool.not_eq_false] at t
    have t' := e' ▸ t
    simp only [Bool.and_eq_true] at t t'
    exact ne (((h x).1 t.1).symm.trans ((h' x).1 t'.1))
  · obtain ⟨x1, s⟩ := a; obtain ⟨x2, s'⟩ := a'
    have : s = s' := congrArg Prod.snd e
    subst this
    exact ne ((h' r).1 ((h r).2 rfl))

open Holder in
/-- A window on one job refuses the key, the outputs and other jobs. -/
theorem window_job (b) (s : Windows (Holder.leakage Unit)) (n c r ns π) (e : s n = some (Mode.job c r, ns, π)) :
    route b s n (Mode.key r) = none ∧ route b s n Mode.wire = none ∧ route b s n (Mode.own c) = none ∧
    ∀ c' r', c' ≠ c → route b s n (Mode.job c' r') = none := by
  refine ⟨?_, ?_, ?_, fun c' r' ne => ?_⟩ <;> simp [route, e, Holder.leakage, Mode.apart, *]

open Holder Holder.Runs Scheme in
noncomputable def leaky (Q : Type) (R : Q → Type) : Scheme Q R Unit :=
  { toy Q R false with blind := fun _ _ xs => pure ((), some (xs.flatten, some xs)) }
private theorem job_eq {p c r a b d e a' b' d' e'} : @Eq ((Holder.Runs.classes p).L (.job c r)) ⟨a, b, d, e⟩ ⟨a', b', d', e'⟩ =
    (a = a' ∧ b = b' ∧ d = d' ∧ e = e') := Holder.Job.mk.injEq ..
open Holder Holder.Runs Scheme in
/-- A request that shows its input loses the interactive game. -/
theorem input_tells (b) : (Prod.fst <$> serve ((leaky Q R).clients ⊤)
    ((machine (M := M) 1 true).play (Λ := Runs.classes False) (blurred 1 true id id) (swapped b ((·.getLast?) <$> script
      [give 0 [5], give 1 [7], valid 0, valid 1, Runs.hide, start 0 0]))) {} : M.Prog _) = pure (some (some [[if b then 7 else 5]])) := by
  cases b <;> simp [Machine.play, swapped, script, seen, hidden, route, level, Machine.real, machine, Holder.step, Holder.tell,
    blurred, Holder.leak, Holder.get, Held.forget, Phase.forget, Held.room, Held.job, Held.key, Holder.leakage, Mode.admits, Mode.apart,
    Scheme.clients, leaky, toy, eq_true fixes, job_eq, Function.update_apply] <;> rfl

end Sylvanite.Ind.Marks
