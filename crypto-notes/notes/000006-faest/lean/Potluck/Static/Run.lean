import Potluck.Static.Defs
/-! Expectations of programs run against a handler, and lazily sampled tables. -/
namespace Faest.Static.Run
open Prog hiding pure bind
open Thr (ex val Samples ex_bind ex_pure)
open Group (lazily)
variable {m : Nat} {S : Sig} {α β σ κ : Type} (H : Query → BitVec m) (h : Handler S (RO m) σ)

def X (p : Prog S α) (s : σ) (F : α → σ → Rat) : Rat := ex H (p.simulate h s) fun r => F r.1 r.2

theorem X_pure (a : α) (s F) : X H h (.pure a) s F = F a s := rfl
theorem X_bind (p : Prog S α) (g : α → Prog S β) (s F) : X H h (p.bind g) s F = X H h p s fun a s => X H h (g a) s F := by
  simp only [X, simulate_bind, ex_bind]
theorem X_unif (n) (k : Fin (n + 1) → Prog S α) (s F) : X H h (.unif n k) s F = avg fun i => X H h (k i) s F := by
  simp only [X, simulate_unif, Thr.ex_unif]
theorem X_query (q) (k : S.R q → Prog S α) (s F) : X H h (.query q k) s F = ex H (h q s) fun r => X H h (k r.1) r.2 F := by
  simp only [X, simulate_query, ex_bind]
theorem X_ite (c : Prop) [Decidable c] (p q : Prog S α) (s F) :
    X H h (if c then p else q) s F = if c then X H h p s F else X H h q s F := by split <;> rfl
theorem X_samples [Enum α] {p : (S : Sig) → Prog S α} (hp : Samples p) (s F) : X H h (p S) s F = avg (F · s) := by
  simp only [X, hp.simulate, ex_bind, ex_pure, hp.ex]
theorem X_lift {g : (q : Query) → Prog S (BitVec m)} (hg : ∀ q s F, X H h (g q) s F = F (H q) s) (p : Prog (RO m) α) (s F) :
    X H h (p.lift (S := RO m) g) s F = ex H p (F · s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, X_unif, Thr.ex_unif, ih]
  | query q k ih => rw [lift_query, X_bind, hg]; exact ih _

theorem X_hashing {G : Group} (H : Query → G.C.Ans) (p : Prog G.C.O α) (s F) :
    X (S := PrfSig G) H idealPrf (hashing p) s F = ex H p (F · s) := 
  X_lift (S := PrfSig G) (σ := Outputs G) H idealPrf (g := fun q => ask (S := PrfSig G) (.ro q)) (fun _ _ _ => rfl) p s F
theorem ex_withRandom {G : Group} (H : Query → G.C.Ans) (p : Prog (PrfSig G) α) (F) :
    ex H (withRandom p) F = X (S := PrfSig G) H idealPrf p ([], []) fun a _ => F a := by
  simp only [withRandom, bind_eq, pure_eq, ex_bind, ex_pure, X]

variable [BEq κ] [Enum β]

def once (x : κ) (T : List (κ × β)) (F : β → List (κ × β) → Rat) : Rat :=
  match T.lookup x with
  | some b => F b T
  | none => avg fun b => F b ((x, b) :: T)

theorem ex_lazily {p : (S : Sig) → Prog S β} (hp : Samples p) (x : κ) (T F) :
    ex H (lazily (p (RO m)) x T) F = once x T fun b T => F (b, T) := by
  unfold lazily once
  cases T.lookup x <;> simp only [bind_eq, pure_eq, ex_bind, ex_pure, hp.ex]

def many : List κ → List (κ × β) → (List β → List (κ × β) → Rat) → Rat
  | [], T, F => F [] T
  | x :: xs, T, F => once x T fun b T => many xs T fun bs => F (b :: bs)

variable [LawfulBEq κ]

omit [Enum β] in
theorem lookup_cons [DecidableEq κ] (x y : κ) (b : β) (T) : ((x, b) :: T).lookup y = if y = x then some b else T.lookup y := by
  rw [List.lookup_cons]; grind

/-- `T'` is `T` with the points `xs` defined. -/
structure Grow (xs : List κ) (T T' : List (κ × β)) : Prop where
  keep : ∀ x, (T.lookup x).isSome → T'.lookup x = T.lookup x
  dom : ∀ x, (T'.lookup x).isSome ↔ (T.lookup x).isSome ∨ x ∈ xs

theorem many_mono (d : β) (xs : List κ) (T) {F F' : List β → List (κ × β) → Rat}
    (hF : ∀ T', Grow xs T T' → F (xs.map fun x => (T'.lookup x).getD d) T' ≤ F' (xs.map fun x => (T'.lookup x).getD d) T') :
    many xs T F ≤ many xs T F' := by
  classical
  induction xs generalizing T F F' with
  | nil => exact hF T ⟨fun _ _ => rfl, by simp⟩
  | cons x xs ih =>
    simp only [many, once]
    cases e : T.lookup x with
    | some b =>
      refine ih _ fun T' g => ?_
      have := hF T' ⟨g.keep, fun y => by rw [g.dom, List.mem_cons]; clear ih hF; grind⟩
      rwa [List.map_cons, g.keep x (by rw [e]; rfl), e] at this
    | none =>
      refine avg_mono fun b => ih _ fun T' g => ?_
      have k := g.keep; have m := g.dom
      simp only [lookup_cons] at k m
      have := hF T' ⟨fun y => by have := k y; clear ih hF k m; grind, fun y => by rw [m, List.mem_cons]; clear ih hF k m; grind⟩
      rwa [List.map_cons, k x (by simp), ite_eq_left rfl] at this

omit [LawfulBEq κ] in
theorem many_const [Nonempty β] (xs : List κ) (T : List (κ × β)) (c : Rat) : many xs T (fun _ _ => c) = c := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp only [many, once, ih, avg_const]; split <;> rfl

omit [LawfulBEq κ] in
theorem many_old (d : β) (xs : List κ) (T F) (hx : ∀ x ∈ xs, (T.lookup x).isSome) :
    many xs T F = F (xs.map fun x => (T.lookup x).getD d) T := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (hx x List.mem_cons_self)
    simp only [many, once, e, List.map_cons, Option.getD_some]
    exact ih _ fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- A sum with a fresh term is uniform. -/
theorem many_fresh {op : β → β → β} (hl : ∀ a, Reg (op a)) (hr : ∀ a, Reg (op · a)) (b : β) (xs : List κ) (hn : xs.Nodup) (T)
    (hx : ∃ x ∈ xs, T.lookup x = none) (g : β → Rat) : many xs T (fun bs _ => g (bs.foldr op b)) = avg g := by
  classical
  have : Nonempty β := ⟨b⟩
  induction xs generalizing T g with
  | nil => simp at hx
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have same (c) (y) (hy : y ∈ xs) : ((x, c) :: T).lookup y = T.lookup y := by
      rw [lookup_cons, ite_eq_right fun e : y = x => hn.1 (e ▸ hy)]
    simp only [many, once, List.foldr_cons]
    by_cases t : ∃ y ∈ xs, T.lookup y = none
    · cases T.lookup x with
      | some c => exact (ih hn.2 T t fun w => g (op c w)).trans (hl c g)
      | none =>
        refine (avg_congr fun c => ?_).trans (avg_const (α := β) _)
        exact (ih hn.2 _ (t.imp fun y hy => ⟨hy.1, (same c y hy.1).trans hy.2⟩) fun w => g (op c w)).trans (hl c g)
    · obtain ⟨y, hy, e⟩ := hx
      obtain rfl : y = x := (List.mem_cons.1 hy).resolve_right fun m => t ⟨y, m, e⟩
      rw [e]
      refine (avg_congr fun c => ?_).trans (hr ((xs.map fun x => (T.lookup x).getD b).foldr op b) g)
      rw [many_old b _ _ _ fun z hz => by rw [same c z hz]; exact Option.isSome_iff_ne_none.2 fun e => t ⟨z, hz, e⟩,
        List.map_congr_left fun z hz => by rw [same c z hz]]

end Faest.Static.Run
