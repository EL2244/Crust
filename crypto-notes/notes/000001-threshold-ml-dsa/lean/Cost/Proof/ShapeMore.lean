import Cost.Proof.ShapeVec
import Cost.Proof.ShapeSet
/-! # Sums of vectors, injective functions, zip, sums of lists and argmin -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val Finset
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N : ℕ}

/-! ## Sums over Fin n, in any monoid -/
/-- s holds the sum so far. Each term is computed once, and z holds the sum and the term. -/
theorem Ev.sum [AddCommMonoid β] {f : Fin n → β} (s : Rep β) {r : Rep β} [hn : Up E v n N d j] (h₀ : Ev E v (0 : β) s c m)
    (h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c' m')
    (h' : ∀ z : Held (both s r), Ev E z.w (z.a.1 + z.a.2) s c'' m'') :
    Ev E v (∑ i, f i) s (Cost.upToBy d c (.comp c'' (.pair .snd (.comp c' .fst))))
      (N * (1 + (1 + m' + 1) + 1 + m'' + 1 + 2 * N.size + 17) + m + j + 9) :=
  let g (i : ℕ) : β := if e : i < n then f ⟨i, e⟩ else 0
  Ev.upToBy (fun i => s (∑ x ∈ range i, g x)) hn.ev h₀ (fun _ u => by simpa using u)
    (fun i e t u => ((ev_snd u).two (h (index ⟨i, e⟩ hn.ev.most)).inRound).comp fun _ ⟨_, _, e', p, p'⟩ =>
      (h' ⟨(∑ x ∈ range i, g x, f ⟨i, e⟩), _, e' ▸ ⟨p, p'⟩⟩).as fun _ q => by rw [sum_range_succ]; simpa [g, e] using q)
    fun _ u => by simpa [sum_range, g] using u
instance evSumVec [NeZero k] {f : Fin n → Fin a → ZMod k} {r : Rep (ZMod k)} {s : Held (sized (wd N) : Rep (Fin n)) → Rep (ZMod k)}
    [hn : Up E v n N d j] [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (table (s i)) c' m'] [e : Const s r]
    {s' : Held (both (table (sized (wd k)) : Rep (Fin a → ZMod k)) (table r)) → Rep (ZMod k)}
    [h' : ∀ z, Ev E (under v z.w) (z.a.1 + z.a.2) (table (s' z)) c'' m''] [e' : Const s' (sized b)] :
    Ev E v (∑ i, f i) (table (sized (wd k))) (upToBy d (.num 0) (.comp c'' (.pair .snd (.comp c' .fst))))
      (N * (1 + (1 + m' + 1) + 1 + m'' + 1 + 2 * N.size + 17) + 1 + j + 9) := by
  obtain rfl := e.out; obtain rfl := e'.out
  refine Ev.sum _ ⟨_, _, rfl, fun i => ?_, le_rfl⟩ h fun z => (h' z).as fun _ g i => ⟨(g i).1, (g i).1 ▸ Small.out _⟩
  rw [get_zero]; exact ⟨by simp [code], by simp [Val.size, wd_eq]⟩
instance [AddCommMonoid β] {f : Fin n → β} {x : Fin n} {d : ∀ a b : Fin n, PLift (Decidable (a = b))} {r}
    [h : Ev E v (∑ i, if i = x then 0 else f i) r c m] : Ev E v (∑ i ∈ @erase _ (fun a b => (d a b).down) univ x, f i) r c m := by
  rwa [Subsingleton.elim (fun a b => (d a b).down : DecidableEq (Fin n)) inferInstance, show ∑ i ∈ univ.erase x, f i = ∑ i, if i = x then 0 else f i by
    rw [← sum_erase_add univ _ (mem_univ x), if_pos rfl, add_zero]
    exact sum_congr rfl fun i e => (if_neg (ne_of_mem_erase e)).symm]

/-! ## Injective functions -/
/-- The values go into a set one by one, so the cost grows with n and not with its square. -/
instance [Data α] [Inj α] {f : Fin n → α} [h : Ev E v (List.ofFn f) (many (sized b) k) c m] :
    Ev E v (Function.Injective f) (sized 2) (.comp .fst (walk c (.pair (.num 1) (.num 0)) fresh))
      (m + 4 + k * (4 * b + 26 + k.size + 23) + 16 + 1 + 1) := h.nodup.test List.nodup_ofFn

/-! ## zip and argmin -/
variable {l : List α} {r : Rep α}
def zipStep (s : List β × List (α × β)) (x : α) : List β × List (α × β) :=
  s.1.head?.elim s fun y => (s.1.drop 1, (x, y) :: s.2)
theorem zip_fold : ∀ (l : List α) (l' : List β) (t : List (α × β)), (l.foldl zipStep (l', t)).2 = (l.zip l').reverse ++ t
  | [], _, _ => by simp
  | _ :: l, [], t => by simpa [zipStep] using zip_fold l [] t
  | x :: l, y :: l', t => by simpa [zipStep] using zip_fold l l' ((x, y) :: t)
theorem zip_made : Made 70 fun c => ∀ (α β : Type) E (r : Rep α) (s : Rep β) a n
    (z : Held (both (both (many s a) (many (both r s) n)) r)),
    Ev E z.w (zipStep z.a.1 z.a.2) (both (many s a) (many (both r s) (n + 1))) c ((a + 1) * 8 + 70) :=
  ⟨_, fun _ _ _ _ _ _ _ z => Ev.mono (r := both (many _ _) (many _ _)) (by unfold zipStep; infer_instance)
    (fun _ g => ⟨g.1.le (g.1.1.trans (by simp)), g.2.le (g.2.1.trans (by simp))⟩) (by omega), Sized.out.trans (by decide +kernel)⟩
instance {l' : List β} {s : Rep β} [h : Ev E v l (many r k) c m] [h' : Ev E v l' (many s a) c' m'] :
    Ev E v (l.zip l') (many (both r s) k) (walk (.comp .snd (walk c (.pair c' (.num 0))
      (.comp zip_made.code (.pair (.comp .snd .fst) .snd)))) (.num 0) (.pair .snd (.comp .snd .fst)))
      (m + (m' + 1 + 1) + k * (5 + ((a + 1) * 8 + 70) + 1 + k.size + 23) + 16 + 1 + 1 + 1 + k * (5 + k.size + 23) + 16) := by
  have h1 : Ev E v (l.zip l').reverse (many (both r s) k) _ _ :=
    Ev.comp (m' := 1) (c' := .snd) (e := ()) (r := fun _ t => many (both r s) k (l.zip l').reverse t.snd)
      (h.walk (fun d => both (many s a) (many (both r s) d.length) (d.foldl zipStep (l', [])))
        (h'.two (evNil (r := both r s) (k := 0))) (fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩)
        (fun d y _ _ u t p g => Ev.comp (e := ()) (c := .pair (.comp .snd .fst) .snd) (r := fun _ x => x = pair t u)
          ⟨_, 5, rfl, rfl, le_rfl⟩ fun _ e => by
          subst e; exact (zip_made.spec α β E r s a d.length ⟨(_, y), pair t u, g, p⟩).as fun _ q => by simpa using q)
        fun _ g => by have := g.2; rw [zip_fold, List.append_nil] at this; exact this.le (this.1.trans h.long))
      fun _ g => ⟨_, _, rfl, g, le_rfl⟩
  simpa using (inferInstance : Ev E v (l.zip l').reverse.reverse _ _ _)
def leastStep (s : Option (ℕ × α)) (x : ℕ × α) : Option (ℕ × α) := s.elim (some x) fun y => if x.1 < y.1 then some x else some y
theorem argmin_fold (f : α → ℕ) (l : List α) :
    l.argmin f = ((l.map fun x => (f x, x)).foldl leastStep none).map Prod.snd := by
  have key : ∀ (l : List α) (o : Option α), (l.map fun x => (f x, x)).foldl leastStep (o.map fun x => (f x, x)) =
      (l.foldl (List.argAux fun b c => f b < f c) o).map fun x => (f x, x) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro o; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
      cases o <;> simp only [leastStep, List.argAux, Option.map, Option.elim]
      split_ifs <;> rfl
  have := key l none
  rw [Option.map_none] at this
  rw [this, List.argmin, Option.map_map]; simp [Function.comp_def]
theorem least_made : Made 70 fun c => ∀ (α : Type) E (r : Rep α) b v
    (z : Held (both (maybe (both (sized b) r)) (both (sized b : Rep ℕ) r))),
    Ev E (pair v z.w) (leastStep z.a.1 z.a.2) (maybe (both (sized b) r)) c (2 * b + 70) :=
  ⟨_, fun _ _ _ _ _ z => Ev.mono (r := maybe (both (sized _) _)) (by unfold leastStep; infer_instance)
    (fun _ g => by simpa using g) (by omega), Sized.out.trans (by decide +kernel)⟩
/-- Each score is computed once. -/
instance {f : α → ℕ} [h : Ev E v (l.map fun x => (f x, x)) (many (both (sized b) r) k) c m] :
    Ev E v (l.argmin f) (maybe r) (onSome (walk c (.num 0) (.comp least_made.code
      (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))) (.num 0) (.pair (.num 1) (.comp .snd .snd)))
      (m + 1 + k * (9 + (2 * b + 70) + 1 + k.size + 23) + 16 + max 1 6 + 11) := by
  rw [argmin_fold]
  exact Ev.caseOption (Option.map Prod.snd) (h.foldl _ evNone fun z => least_made.spec α E r b v z) evNone
    fun z => ⟨_, _, rfl, holds_some z.ok.2, by simp [Nat.size_one]⟩
end Cost
