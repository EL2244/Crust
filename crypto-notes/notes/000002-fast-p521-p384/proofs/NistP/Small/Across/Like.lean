import NistP.Edge.Wp
import NistP.Edge.Memory
import Mathlib.Data.List.GetD
import Batteries.Tactic.SeqFocus
import Batteries.Tactic.Init
/-! # Runs that agree but for what they show, and that never hold certain names of functions -/
namespace NistP.Small.Across
open NistP.Edge

/-- The code names no function for which bad holds. -/
def avoids (bad : String → Bool) : Code → Bool
  | .fn f => !bad f
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .load _ a | .probe _ a | .alloca a | .ret a => avoids bad a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .loop a b | .scope _ a _ b | .call a b | .arg a b => avoids bad a && avoids bad b
  | .copy _ a b c | .fill a b c | .ite a b c => avoids bad a && avoids bad b && avoids bad c
  | .apart a b c d => avoids bad a && avoids bad b && avoids bad c && avoids bad d
  | _ => true

/-- The names of the functions that the stand-in calls -/
def own (f : String) : Bool := f == "fastp_control" || f.startsWith "fastp_machine" || f.startsWith "fastp_left"

variable (bad : String → Bool)
def Plain (v : Val) : Prop := ∀ g, v = .fn g → bad g = false
def PlainCell (c : Cell) : Prop := ∀ v i, c = .part v i → Plain bad v
/-- No cell holds the address of such a function. -/
def Clean (m : Mem) : Prop := ∀ b o, PlainCell bad (m.cell b o)
def PlainAll (v : Array Val) : Prop := ∀ x ∈ v, Plain bad x
def PlainJump (j : Jump) : Prop := ∀ v, j = .ret v → Plain bad v
def Ends {α : Type} (Q : α → Prop) : Except Jump α → Prop
  | .ok a => Q a
  | .error j => PlainJump bad j

def Like {α : Type} (Q : α → Prop) (x y : M α) : Prop :=
  ∀ v m s r v' m' s', PlainAll bad v → Clean bad m → x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) →
    Ends bad Q r ∧ PlainAll bad v' ∧ Clean bad m' ∧ ∀ t, ∃ t', y ⟨v, m, t⟩ = some (r, ⟨v', m', t'⟩)

variable {bad}
theorem plain_int (n) : Plain bad (.int n) := nofun
theorem plain_ptr (p) : Plain bad (.ptr p) := nofun
theorem plain_unset : Plain bad .unset := nofun
theorem plain_outlive {b v} (h : Plain bad v) : Plain bad (v.outlive b) := by unfold Val.outlive; split <;> [exact h; exact plain_unset]

theorem clean_write {m : Mem} {p l} (h : Clean bad m) (k : ∀ c ∈ l, PlainCell bad c) : Clean bad (m.write p l) := fun b o => by
  rw [Mem.cell_write]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases e : l[o - p.off]? <;> [exact nofun; exact k _ (List.mem_of_getElem? e)]
  · exact h b o
theorem clean_shrink {m : Mem} (h : Clean bad m) (k) : Clean bad (m.shrink k) := fun b o => by
  have := h b o
  unfold Mem.cell at this ⊢
  by_cases c : b < k
  · rwa [show (Array.shrink m k)[b]? = m[b]? by simp [Array.getElem?_extract, c]; omega]
  · rw [show (Array.shrink m k)[b]? = none by simp; omega]; exact nofun
theorem clean_push {m : Mem} (h : Clean bad m) (n a) : Clean bad (m.push ⟨.replicate n .unset, true, a, none⟩) := fun b o => by
  rw [Mem.cell_push]
  split
  · by_cases c : o < n <;> simp [c] <;> exact nofun
  · exact h b o
theorem plain_decode {l v} (h : ∀ c ∈ l, PlainCell bad c) (e : decode l = some v) : Plain bad v := by
  unfold decode at e
  split at e
  · split at e <;> [skip; cases e]
    cases e; exact h _ (.head _) _ _ rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact plain_int _
theorem plain_encode {n v l} (h : Plain bad v) (e : encode n v = some l) : ∀ c ∈ l, PlainCell bad c := fun c hc => by
  cases v <;> simp only [encode] at e
  case int => cases e; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; exact nofun
  case unset => cases e
  all_goals split at e <;> cases e; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; rintro _ _ ⟨⟩; exact h

namespace Like
variable {α β : Type} {Q : α → Prop} {Q' : β → Prop}

theorem mono {x y : M α} {K : α → Prop} (h : Like bad Q x y) (k : ∀ a, Q a → K a) : Like bad K x y := fun v m s r v' m' s' a b e =>
  let ⟨p, q⟩ := h v m s r v' m' s' a b e
  ⟨by cases r <;> [exact p; exact k _ p], q⟩

theorem pure' {a : α} (h : Q a) : Like bad Q (pure a) (pure a) := fun _ _ _ _ _ _ _ a b e => by
  cases e; exact ⟨h, a, b, fun t => ⟨t, rfl⟩⟩
theorem throw' {j} (h : PlainJump bad j) : Like bad Q (throw j) (throw j) := fun _ _ _ _ _ _ _ a b e => by
  cases e; exact ⟨h, a, b, fun t => ⟨t, rfl⟩⟩
theorem stuck' {y : M α} : Like bad Q stuck y := fun _ _ _ _ _ _ _ _ _ e => by cases e

theorem bind' {x y : M α} {f g : α → M β} (hx : Like bad Q x y) (hf : ∀ a, Q a → Like bad Q' (f a) (g a)) : Like bad Q' (x >>= f) (y >>= g) := by
  intro v m s r v' m' s' a b h
  rw [bind_run] at h
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | z, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨p, q, k, w⟩ := hx _ _ _ _ _ _ _ a b e
    cases h
    exact ⟨p, q, k, fun t => let ⟨t', e⟩ := w t; ⟨t', by rw [bind_run, e]⟩⟩
  · obtain ⟨p, q, k, w⟩ := hx _ _ _ _ _ _ _ a b e
    obtain ⟨p, q, k, w'⟩ := hf z p _ _ _ _ _ _ _ q k h
    exact ⟨p, q, k, fun t => let ⟨t', e⟩ := w t; let ⟨t'', e'⟩ := w' t'; ⟨t'', by rw [bind_run, e]; exact e'⟩⟩

theorem tryCatch' {x y : M α} {f g : Jump → M α} (hx : Like bad Q x y) (hf : ∀ j, PlainJump bad j → Like bad Q (f j) (g j)) : Like bad Q (tryCatch x f) (tryCatch y g) := by
  intro v m s r v' m' s' a b h
  rw [tryCatch_run] at h
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | z, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨p, q, k, w⟩ := hx _ _ _ _ _ _ _ a b e
    obtain ⟨p, q, k, w'⟩ := hf j p _ _ _ _ _ _ _ q k h
    exact ⟨p, q, k, fun t => let ⟨t', e⟩ := w t; let ⟨t'', e'⟩ := w' t'; ⟨t'', by rw [tryCatch_run, e]; exact e'⟩⟩
  · obtain ⟨p, q, k, w⟩ := hx _ _ _ _ _ _ _ a b e
    cases h
    exact ⟨p, q, k, fun t => let ⟨t', e⟩ := w t; ⟨t', by rw [tryCatch_run, e]⟩⟩

/-- A step that neither reads nor writes the trace. -/
theorem act' {f : Array Val → Mem → Option (α × Array Val × Mem)} (h : ∀ v m a v' m', PlainAll bad v → Clean bad m → f v m = some (a, v', m') → Q a ∧ PlainAll bad v' ∧ Clean bad m')
    {g : State → Option (α × State)} (e : ∀ v m s, g ⟨v, m, s⟩ = (f v m).map fun r => (r.1, ⟨r.2.1, r.2.2, s⟩)) : Like bad Q (act g) (act g) := by
  intro v m s r v' m' s' a b k
  simp only [act_run, e] at k ⊢
  rcases z : f v m with _ | ⟨x, v1, m1⟩ <;> rw [z] at k <;> cases k
  obtain ⟨p, q, w⟩ := h _ _ _ _ _ a b z
  exact ⟨p, q, w, fun t => ⟨t, rfl⟩⟩

theorem must' {o : Option α} (h : ∀ a, o = some a → Q a) : Like bad Q (must o) (must o) :=
  act' (f := fun v m => o.map (·, v, m)) (fun _ _ _ _ _ a b e => by cases o <;> cases e; exact ⟨h _ rfl, a, b⟩) fun _ _ _ => by cases o <;> rfl
theorem some' {o : Option α} : Like bad (fun _ => True) (must o) (must o) := must' fun _ _ => trivial
theorem need' {c} : Like bad (fun _ => True) (need c) (need c) :=
  act' (f := fun v m => if c m then some ((), v, m) else none) (fun _ _ _ _ _ a b e => by split at e <;> cases e; exact ⟨trivial, a, b⟩) fun _ m _ => by by_cases h : c m <;> simp [h]
theorem look' {f : Mem → α} (h : ∀ m, Clean bad m → Q (f m)) : Like bad Q (look f) (look f) :=
  act' (f := fun v m => some (f m, v, m)) (fun _ _ _ _ _ a b e => by cases e; exact ⟨h _ b, a, b⟩) fun _ _ _ => rfl
theorem peek' {f : Mem → α} : Like bad (fun _ => True) (look f) (look f) := look' fun _ _ => trivial
theorem see' {l l'} : Like bad (fun _ => True) (see l) (see l') := fun _ _ _ _ _ _ _ a b e => by
  cases e; exact ⟨trivial, a, b, fun _ => ⟨_, rfl⟩⟩
theorem change' {f} (h : ∀ m, Clean bad m → Clean bad (f m)) : Like bad (fun _ => True) (change f) (change f) :=
  act' (f := fun v m => some ((), v, f m)) (fun _ _ _ _ _ a b e => by cases e; exact ⟨trivial, a, h _ b⟩) fun _ _ _ => rfl
theorem assign' {x w} (h : Plain bad w) : Like bad (fun _ => True) (assign x w) (assign x w) :=
  act' (f := fun v m => if x < v.size then some ((), v.setIfInBounds x w, m) else none) (fun _ _ _ _ _ a b e => by
    split at e <;> cases e
    exact ⟨trivial, fun y hy => (Array.mem_or_eq_of_mem_setIfInBounds hy).elim (a y) (· ▸ h), b⟩) fun v _ _ => by by_cases h : x < v.size <;> simp [h]
theorem birth' {n a} : Like bad (Plain bad) (birth n a) (birth n a) :=
  act' (f := fun v m => some (.ptr ⟨m.size, 0, n, 0⟩, v, m.push ⟨.replicate n .unset, true, a, none⟩)) (fun _ _ _ _ _ a b e => by cases e; exact ⟨plain_ptr _, a, clean_push b _ _⟩) fun _ _ _ => rfl
theorem fetch' {p n al} : Like bad (fun l => ∀ c ∈ l, PlainCell bad c) (fetch p n al) (fetch p n al) :=
  bind' need' fun _ _ => bind' see' fun _ _ => look' fun m h c hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; exact h _ _
theorem put' {p l al} (h : ∀ c ∈ l, PlainCell bad c) : Like bad (fun _ => True) (put p l al) (put p l al) :=
  bind' need' fun _ _ => bind' see' fun _ _ => change' fun _ k => clean_write k h

theorem closing' {b w} {x y : M Val} (h : Like bad (Plain bad) x y) (hw : ∀ v, PlainAll bad v → PlainAll bad (w v)) : Like bad (Plain bad) (closing b w x) (closing b w y) := by
  intro v m s r v' m' s' a c e
  simp only [closing] at e ⊢
  rcases ex : x ⟨v, m, s⟩ with _ | ⟨z, ⟨v1, m1, s1⟩⟩ <;> rw [ex] at e <;> cases e
  obtain ⟨p, q, k, u⟩ := h _ _ _ _ _ _ _ a c ex
  refine ⟨?_, hw _ q, clean_shrink k _, fun t => let ⟨t', e⟩ := u t; ⟨t', by rw [e]; rfl⟩⟩
  rcases z with (_ | _ | z) | z
  exacts [p, p, fun _ e => by cases e; exact plain_outlive (p z rfl), plain_outlive p]

theorem turns' {x y : M Val} (h : Like bad (Plain bad) x y) : ∀ n, Like bad (Plain bad) (turns x n) (turns y n)
  | 0 => stuck'
  | n + 1 => by
    simp only [turns]
    refine bind' (Q := fun _ => True) (tryCatch' (bind' h fun _ _ => pure' trivial) fun j hj => ?_) fun go _ => ?_
    · split <;> [exact pure' trivial; exact throw' hj]
    · cases go <;> [exact pure' plain_unset; exact turns' h n]

theorem ite' {p : Prop} [Decidable p] {x y : M α} (h : Like bad Q x y) : Like bad Q (if p then x else stuck) (if p then y else stuck) := by
  split <;> [exact h; exact stuck']

section
variable {c1 c2 : String → List Val → M Val} {n : ℕ} (hc : ∀ f a, bad f = false → (∀ v ∈ a, Plain bad v) → Like bad (Plain bad) (c1 f a) (c2 f a))
include hc
mutual
theorem eval' : ∀ c : Code, avoids bad c → Like bad (Plain bad) (eval c1 n c) (eval c2 n c)
  | .unset, _ => pure' plain_unset
  | .num _, _ => pure' (plain_int _)
  | .fn _, h => pure' fun _ e => by cases e; simpa [avoids] using h
  | .brk, _ | .cont, _ => throw' nofun
  | .nil, _ | .arg .., _ | .stop, _ => stuck'
  | .glob _, _ => bind' peek' fun _ _ => bind' some' fun _ _ => pure' (plain_ptr _)
  | .get x, _ => act' (f := fun v m => (v[x]?.filter (· != .unset)).map (·, v, m)) (fun v _ _ _ _ a b e => by
      obtain ⟨w, z, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact ⟨a _ (Array.mem_of_getElem? (Option.filter_eq_some_iff.1 z).1), a, b⟩) fun v _ _ => by cases (v[x]?.filter (· != .unset)) <;> rfl
  | .set _ a, h => bind' (eval' a h) fun _ k => bind' (assign' k) fun _ _ => pure' k
  | .bin _ _ a b, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b h.2) fun _ _ => bind' some' fun _ _ => bind' some' fun _ _ => bind' see' fun _ _ => pure' (plain_int _)
  | .cast _ _ a, h | .span a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => pure' (plain_int _)
  | .step _ _ a b, h | .narrow a b, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b h.2) fun _ _ => bind' some' fun _ _ => ite' (pure' (plain_ptr _))
  | .toInt a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => bind' peek' fun _ _ => bind' some' fun _ _ => pure' (plain_int _)
  | .toPtr a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => bind' peek' fun _ _ => bind' some' fun _ _ => pure' (plain_ptr _)
  | .load _ a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => bind' fetch' fun _ k => must' fun _ => plain_decode k
  | .store _ a b, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b h.2) fun _ k => bind' (must' fun _ => plain_encode k) fun _ l => bind' (put' l) fun _ _ => pure' k
  | .probe _ a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => bind' fetch' fun _ _ => pure' plain_unset
  | .copy _ a b d, h => have h := Bool.and_eq_true_iff.1 h; have g := Bool.and_eq_true_iff.1 h.1
    bind' (eval' a g.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b g.2) fun _ _ => bind' some' fun _ _ => bind' (eval' d h.2) fun _ _ => bind' some' fun _ _ =>
      ite' (bind' fetch' fun _ k => bind' (put' k) fun _ _ => pure' (plain_ptr _))
  | .fill a b d, h => have h := Bool.and_eq_true_iff.1 h; have g := Bool.and_eq_true_iff.1 h.1
    bind' (eval' a g.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b g.2) fun _ _ => bind' some' fun _ _ => bind' (eval' d h.2) fun _ _ => bind' some' fun _ _ =>
      bind' (put' fun _ hc => List.eq_of_mem_replicate hc ▸ nofun) fun _ _ => pure' (plain_ptr _)
  | .apart a b d e, h => have h := Bool.and_eq_true_iff.1 h; have g := Bool.and_eq_true_iff.1 h.1; have k := Bool.and_eq_true_iff.1 g.1
    bind' (eval' a k.1) fun _ _ => bind' some' fun _ _ => bind' (eval' b k.2) fun _ _ => bind' some' fun _ _ => bind' (eval' d g.2) fun _ _ => bind' some' fun _ _ =>
      bind' (eval' e h.2) fun _ _ => bind' some' fun _ _ => ite' (pure' plain_unset)
  | .alloca a, h => bind' (eval' a h) fun _ _ => bind' some' fun _ _ => bind' see' fun _ _ => birth'
  | .scope _ a _ b, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun _ _ => bind' some' fun _ _ => bind' peek' fun _ _ => bind' see' fun _ _ =>
      closing' (bind' birth' fun _ k => bind' (assign' k) fun _ _ => eval' b h.2) fun v hv x hx => by obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 hx; exact plain_outlive (hv y hy)
  | .seq a b, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun _ _ => eval' b h.2
  | .ite a b d, h => have h := Bool.and_eq_true_iff.1 h; have g := Bool.and_eq_true_iff.1 h.1
    bind' (eval' a g.1) fun _ _ => bind' some' fun c _ => bind' see' fun _ _ => by cases c <;> [exact eval' d h.2; exact eval' b g.2]
  | .loop a b, h => have h := Bool.and_eq_true_iff.1 h
    turns' (bind' (tryCatch' (eval' a h.1) fun j hj => by cases j <;> first | exact throw' hj | exact pure' plain_unset) fun _ _ => eval' b h.2) _
  | .ret a, h => bind' (eval' a h) fun _ k => throw' fun _ e => by cases e; exact k
  | .call f a, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' f h.1) fun v k => by
      cases v <;> first | exact stuck' | exact bind' (evals' a h.2) fun _ l => hc _ _ (k _ rfl) l

theorem evals' : ∀ c : Code, avoids bad c → Like bad (fun l => ∀ v ∈ l, Plain bad v) (evals c1 n c) (evals c2 n c)
  | .arg a r, h => have h := Bool.and_eq_true_iff.1 h
    bind' (eval' a h.1) fun v k => by
      split <;> [exact stuck'; exact bind' (evals' r h.2) fun _ l => pure' (List.forall_mem_cons.2 ⟨k, l⟩)]
  | .nil, _ => pure' nofun
  | .unset, _ | .num _, _ | .fn _, _ | .glob _, _ | .get _, _ | .set .., _ | .bin .., _ | .cast .., _ | .step .., _ | .narrow .., _ | .span _, _ | .toInt _, _
  | .toPtr _, _ | .load .., _ | .store .., _ | .probe .., _ | .copy .., _ | .fill .., _ | .apart .., _ | .alloca _, _ | .scope .., _ | .seq .., _ | .ite .., _
  | .loop .., _ | .brk, _ | .cont, _ | .ret _, _ | .call .., _ | .stop, _ => stuck'
end
end

/-- Functions are the same in both programs, or their calls are alike. -/
theorem run' {P P' : Program} {Y Y' : Outside} (h : ∀ f, bad f = false → (∃ F, P.funcs.lookup f = some F ∧ P'.funcs.lookup f = some F ∧ avoids bad F.body) ∨
    ∀ n a, (∀ v ∈ a, Plain bad v) → Like bad (Plain bad) (run P Y (n + 1) f a) (run P' Y' (n + 1) f a)) :
    ∀ n f a, bad f = false → (∀ v ∈ a, Plain bad v) → Like bad (Plain bad) (run P Y n f a) (run P' Y' n f a)
  | 0, _, _, _, _ => stuck'
  | n + 1, f, a, hf, ha => (h f hf).elim (fun ⟨F, e, e', k⟩ => by
    simp only [run, e, e']
    refine bind' see' fun _ _ => bind' need' fun _ _ => bind' (Q := fun x => PlainAll bad x.2)
      (act' (f := fun v m => some ((m.size, v), a.toArray ++ Array.replicate (F.vars - F.params) .unset, m)) (fun _ _ _ _ _ p q z => ?_) fun _ _ _ => rfl) fun x hx =>
      closing' (tryCatch' (bind' (eval' (run' h n) _ k) fun _ _ => pure' plain_unset) fun j hj => ?_) fun _ _ => hx
    · cases z
      refine ⟨p, fun v hv => (Array.mem_append.1 hv).elim (fun hv => ha v (by simpa using hv)) fun hv => Array.eq_of_mem_replicate hv ▸ plain_unset, q⟩
    · cases j <;> first | exact stuck' | exact pure' (hj _ rfl)) fun k => k n a ha

end Like
end NistP.Small.Across
