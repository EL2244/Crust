import NistP.Small.Across.Like
import NistP.Small.Across.Stand
import NistP.Small.Text.Across
import NistP.Small.Text.Forget
/-! # A function of the program gives way to one outside -/
namespace NistP.Small.Across
open Isa NistP.Edge NistP.Edge.Sym
variable {P : Program} {Y Y' : Outside} {symbol : String} {F : Func} {bad : String → Bool}

theorem avoids_none : ∀ c, avoids (fun _ => false) c := fun c => by induction c <;> simp_all [avoids]
theorem plain_none (v) : Plain (fun _ => false) v := fun _ _ => rfl
theorem clean_none (m) : Clean (fun _ => false) m := fun _ _ _ _ _ => plain_none _

theorem like_outside {P' : Program} {f n a} (e : P.funcs.lookup f = none) (e' : P'.funcs.lookup f = none)
    (h : ∀ m v m', Clean bad m → Y f a m = some (v, m') → Y' f a m = some (v, m') ∧ Plain bad v ∧ Clean bad m') : Like bad (Plain bad) (run P Y (n + 1) f a) (run P' Y' (n + 1) f a) := by
  intro v m s r v' m' s' p q k
  simp only [run_none e, run_none e'] at k ⊢
  rcases z : Y f a m with _ | ⟨w, m1⟩ <;> rw [z] at k <;> cases k
  obtain ⟨a, b, c⟩ := h _ _ _ q z
  exact ⟨b, p, c, fun t => ⟨_, by rw [a]; rfl⟩⟩

/-- A call that ends after some trace ends so after none. -/
theorem ran_of_run {n f a v m s r v' m' s'} (h : run P Y n f a ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩)) : v' = v ∧ ∃ w, r = .ok w ∧ Edge.Ran P Y f a m w m' := by
  have like := Like.run' (bad := fun _ => false) (P := P) (P' := P) (Y := Y) (Y' := Y) (fun f _ => by
    cases e : P.funcs.lookup f
    exacts [.inr fun _ _ _ => like_outside e e fun _ _ _ _ z => ⟨z, plain_none _, clean_none _⟩, .inl ⟨_, rfl, rfl, avoids_none _⟩]) n f a rfl fun _ _ => plain_none _
  obtain ⟨t, e⟩ := (like _ _ _ _ _ _ _ (fun _ _ => plain_none _) (clean_none _) h).2.2.2 []
  refine ⟨(run_vars h).1, ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, r = .ok w := by
    cases n with
    | zero => cases h
    | succ n =>
      cases z : P.funcs.lookup f with
      | none => rw [run_none z] at h; obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩
      | some F =>
        rw [run_some z] at h
        split at h <;> [skip; cases h]
        obtain ⟨⟨x, y⟩, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
        rw [body, tryCatch_run] at b
        split at b
        · cases b
        · cases b; exact ⟨_, rfl⟩
        · rename_i j _ _; cases j <;> cases b; exact ⟨_, rfl⟩
  exact ⟨w, rfl, t, runs_iff.2 ⟨n, (run_vars e).2 #[]⟩⟩

theorem lookup_with {f} : (P.with symbol F).funcs.lookup f = (P.funcs.lookup f).or (if f = symbol then some F else none) := by
  simp only [Program.with, List.lookup_append, List.lookup_cons, List.lookup_nil]
  by_cases h : f = symbol <;> simp [h, beq_eq_false_iff_ne.2]

/-- What ends with the function in the program ends so with Y' in its place, where names that the program and the memory do not hold are left out of account. -/
theorem replace_clean (new : P.funcs.lookup symbol = none) (code : P.funcs.all (avoids bad ·.2.body))
    (same : ∀ a m v m', Clean bad m → Edge.Ran (P.with symbol F) Y symbol a m v m' → Y' symbol a m = some (v, m') ∧ Plain bad v ∧ Clean bad m')
    (others : ∀ f, f ≠ symbol → bad f = false → ∀ a m v m', Clean bad m → Y f a m = some (v, m') → Y' f a m = some (v, m') ∧ Plain bad v ∧ Clean bad m')
    {g a m v m'} (hg : bad g = false) (ha : ∀ x ∈ a, Plain bad x) (hm : Clean bad m) (h : Edge.Ran (P.with symbol F) Y g a m v m') : Edge.Ran P Y' g a m v m' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨n, h⟩ := runs_iff.1 h
  have like := Like.run' (bad := bad) (P := P.with symbol F) (P' := P) (Y := Y) (Y' := Y') (fun f hf => ?_) n g a hg ha
  · obtain ⟨t, e⟩ := (like _ _ _ _ _ _ _ (fun _ z => by simp at z) hm h).2.2.2 []
    exact ⟨t, runs_iff.2 ⟨n, e⟩⟩
  cases e : P.funcs.lookup f with
  | some G =>
    obtain ⟨l, _, z, -⟩ := List.lookup_eq_some_iff.1 e
    exact .inl ⟨G, by rw [lookup_with, e]; rfl, rfl, List.all_eq_true.1 code (f, G) (z ▸ List.mem_append_right _ (.head _))⟩
  | none =>
    refine .inr fun n a _ => ?_
    by_cases c : f = symbol
    · subst c
      intro v m s r v' m' s' p q k
      obtain ⟨rfl, w, rfl, ran⟩ := ran_of_run k
      obtain ⟨x, y, z⟩ := same _ _ _ _ q ran
      exact ⟨y, p, z, fun t => ⟨_, by rw [run_none e, x]; rfl⟩⟩
    · exact like_outside (by rw [lookup_with, e, if_neg c]; rfl) e (others f c hf a)

def beside (symbol : String) (Y' Y : Outside) : Outside := fun h => if h = symbol then Y' h else Y h

theorem replace (new : P.funcs.lookup symbol = none) (same : ∀ a m v m', Edge.Ran (P.with symbol F) Y symbol a m v m' → Y' symbol a m = some (v, m'))
    {g a m v m'} (h : Edge.Ran (P.with symbol F) Y g a m v m') : Edge.Ran P (beside symbol Y' Y) g a m v m' :=
  replace_clean (bad := fun _ => false) new (List.all_eq_true.2 fun _ _ => avoids_none _)
    (fun a m v m' _ k => ⟨by rw [beside, if_pos rfl]; exact same a m v m' k, plain_none _, clean_none _⟩)
    (fun f c _ a m v m' _ k => ⟨by rwa [beside, if_neg c], plain_none _, clean_none _⟩) rfl (fun _ _ => plain_none _) (clean_none _) h

theorem replace_answers {C D X a n} (new : P.funcs.lookup symbol = none) (same : ∀ a m v m', Edge.Ran (P.with symbol F) Y symbol a m v m' → Y' symbol a m = some (v, m'))
    (h : Text.AnswersWith Y C D X (P.with symbol F) a n) : Text.AnswersWith (beside symbol Y' Y) C D X P a n := fun ι d k h' x y r s valid st m args w ld I pw g =>
  let ⟨o, out, ⟨v, m', e, z⟩, rest⟩ := h ι d k h' x y r s valid st m args w ld I pw g
  ⟨o, out, ⟨v, m', replace new same e, z⟩, rest⟩

theorem replace_forgets {u k first but} (new : P.funcs.lookup symbol = none) (same : ∀ a m v m', Edge.Ran (P.with symbol F) Y symbol a m v m' → Y' symbol a m = some (v, m'))
    (h : Text.Forgets (P.with symbol F) Y u k first but) : Text.Forgets P (beside symbol Y' Y) u k first but :=
  let ⟨φ, a, b⟩ := h
  ⟨φ, fun m args x ld I pw => let ⟨v, m', e, z⟩ := a m args x ld I pw; ⟨v, m', replace new same e, z⟩, b⟩

end NistP.Small.Across
