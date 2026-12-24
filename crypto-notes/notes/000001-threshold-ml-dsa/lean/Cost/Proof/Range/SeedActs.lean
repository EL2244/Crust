import Cost.Proof.Range.SeedPlan
import Cost.Proof.Range.Through
import Cost.Proof.Range.Tests
/-! # Steps with a state, as code on a desk -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {Q σ α β : Type} {R : Q → Type} (J : Port Q R) (At : ℕ → Rep σ)
/-- On (v, the desk) the code plays `m` in `n` steps and adds at most `j` to the count. -/
def Does (v : Val) (m : StateT σ (Prog Q R) α) (r : Rep α) (c : Code) (n j : ℕ) : Prop := ∀ s w i, At i s w →
  Ex lib 0 J (pair v w) (m s) (fun y z => r y.1 z.fst ∧ At (i + j) y.2 z.snd) c n
class Grows (At : ℕ → Rep σ) : Prop where out : ∀ {i i' s w}, At i s w → i ≤ i' → At i' s w
variable {J At} [hA : Grows At] {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}
theorem Does.mono {m : StateT σ (Prog Q R) α} {r₁ : Rep α} (h : Does J At v m r c n j) (hr : ∀ a w, r a w → r₁ a w) (e : n ≤ n') (e' : j ≤ j') : Does J At v m r₁ c n' j' :=
  fun s w i u => (h s w i u).mono (fun _ _ p => ⟨hr _ _ p.1, hA.out p.2 (by omega)⟩) e
theorem Does.le {m : StateT σ (Prog Q R) α} (h : Does J At v m r c n j) (e : n ≤ n') (e' : j ≤ j') : Does J At v m r c n' j' := h.mono (fun _ _ => id) e e'
omit hA in
theorem does_desk {x : α} (h : ∀ s w i, At i s w → Ev lib (pair v w) x r c n) : Does J At v (pure x) r (.pair c .snd) (n + 2) 0 := fun s w i u =>
  ex_pure (((h s w i u).two (ev_snd (r := fun _ z => z = w) (x := ()) rfl)).as fun _ ⟨_, _, e, p, p'⟩ => by subst e p'; exact ⟨p, u⟩)
omit hA in
theorem does_pure {x : α} (h : Ev lib v x r c n) : Does J At v (pure x) r (.pair (.comp c .fst) .snd) (n + 4) 0 := does_desk fun _ _ _ _ => ev_up h
omit hA in
theorem does_lift {p : Prog Q R α} (h : ∀ s w i, At i s w → Ex lib 0 J (pair v w) p r c n) : Does J At v (StateT.lift p) r (.pair c .snd) (n + 2) 0 := fun s w i u =>
  ⟨((h s w i u).out.maps (·, s) fun y => (pair y.1 w, y.2 + 1 + 1)).mono (by rintro _ _ e ⟨o, z, ⟨a, a'⟩, rfl, rfl⟩; exact ⟨⟨a, u⟩, by simp only; omega⟩)⟩
omit hA in
theorem Does.bind {m : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} (h : Does J At v m r c n j)
    (h' : ∀ z : Held r, Does J At (pair v z.w) (f z.a) r' c' n' j') : Does J At v (m >>= f) r' (onward c c') (n + n' + 16) (j + j') := fun s w i u =>
  (ex_then (f := fun y : α × σ => f y.1 y.2) (h s w i u) fun z => (((h' ⟨_, _, z.ok.1⟩ _ _ _ z.ok.2).after (k := 11) rfl).mono (fun y t p =>
    ⟨p.1, Nat.add_assoc i j j' ▸ p.2⟩) le_rfl)).mono (fun _ _ => id) (by omega)
theorem Does.map {m : StateT σ (Prog Q R) α} {f : α → β} (h : Does J At v m r c n j) (h' : ∀ z : Held r, Ev lib (pair v z.w) (f z.a) r' c' n') :
    Does J At v (f <$> m) r' (onward c (.pair (.comp c' .fst) .snd)) (n + n' + 20) j := by
  rw [← bind_pure_comp]; exact (h.bind (f := fun a => pure (f a)) fun z => does_pure (h' z)).le (by omega) le_rfl
omit hA in
theorem Does.from {x : α} {m : StateT σ (Prog Q R) β} (h : Ev lib v x r c n) (h' : ∀ u, r x u → Does J At u m r' c' n' j) :
    Does J At v m r' (.comp c' (.pair (.comp c .fst) .snd)) (n + n' + 5) j := fun s w i u =>
  (Ex.from ((ev_up h).two (ev_snd (r := fun _ z => z = w) (x := ()) rfl)) fun _ ⟨a, _, e, p, p'⟩ => by subst e p'; exact h' a p s _ i u).mono
    (fun _ _ => id) (by omega)
theorem Does.keep {x : α} {m : StateT σ (Prog Q R) β} (h : Ev lib v x r c n) (h' : ∀ u, r x u → Does J At (pair v u) m r' c' n' j) :
    Does J At v m r' (.comp c' (.pair (.comp (.pair .id c) .fst) .snd)) (n + n' + 7) j :=
  (Does.from ((ev_id (r := fun (_ : Unit) u => u = v) (x := ()) rfl).two h) fun t ⟨_, u, e, a, b⟩ => by rw [e, a]; exact h' u b).le (by omega) le_rfl
omit hA in
theorem Does.up {m : StateT σ (Prog Q R) β} {u : Val} {k : ℕ} (h : Does J At u m r' c' n' j) (c : Code) (e : run lib c v = pure (u, k)) :
    Does J At v m r' (.comp c' (.pair (.comp c .fst) .snd)) (k + n' + 5) j :=
  Does.from (x := ()) (r := fun _ z => z = u) ⟨_, _, e, rfl, le_rfl⟩ fun _ p => p ▸ h
omit hA in
theorem Does.ite {p : Prop} {_ : Decidable p} {m m' : StateT σ (Prog Q R) α} (h : Ev lib v p (sized b) c n) (h' : p → Does J At v m r c' n' j)
    (h'' : ¬ p → Does J At v m' r c'' n' j) : Does J At v (if p then m else m') r (.ite (.comp c .fst) c' c'') (n + n' + 3) j := fun s w i u => by
  rw [show (if p then m else m') s = if p then m s else m' s by split_ifs <;> rfl]
  exact (ex_if (ev_up h) (fun e => h' e s w i u) fun e => h'' e s w i u).mono (fun _ _ => id) (by omega)
theorem range_made (k : ℕ) (hk : k ≤ 8192) : Made 300 fun c => ∀ E v, Ev E v (List.finRange k) (many (sized 15) k) c (k * 300 + 100) := by
  have := sized_num hk
  have s : k.size ≤ 14 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun E v => ?_, ?_⟩
  · have t : Ev E v (fun i : Fin k => i) (table asCode) _ _ := ev_table (le_refl k) fun i => ev_snd rfl
    have := ev_store (le_refl k) t
    refine (this.as fun _ u => ?_).le (by
      have := Nat.mul_le_mul_left k (show 7 * k.size + 47 + (1 + 4 * k.size + 28) ≤ 300 by omega); rw [Nat.mul_add] at this; omega)
    rw [show _ = code (List.finRange k) from u.trans (congrArg (code (α := List (Fin k))) (List.ofFn_id k))]
    exact Nilas.many_bound (by simp) fun x _ => size_nat (k := 14) (by omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev loopCode (k : ℕ) (hk : k ≤ 8192) (c : Code) : Code := foldCode (range_made k hk).code (.pair (.num 0) .snd)
  (.comp (.pair (ap .put (.comp .fst (.comp .snd (.comp .fst .fst))) (.pair (.comp .snd .fst) (.comp .fst .snd))) (.comp .snd .snd))
    (.pair .id (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd (.comp .snd .fst))))))
omit hA in
theorem run_fold {γ : Type} (f : β → γ → StateT σ (Prog Q R) β) : ∀ (l : List γ) (b : β) (s : σ),
    l.foldlM f b s = l.foldlM (fun (y : β × σ) x => f y.1 x y.2) (b, s)
  | [], _, _ => rfl
  | x :: l, b, s => by simp only [List.foldlM_cons]; exact congrArg (Prog.bind (f b x s)) (funext fun y : β × σ => run_fold f l y.1 y.2)
theorem Does.each {k : ℕ} (hk : k ≤ 8192) {f : Fin k → StateT σ (Prog Q R) α} {d : α} (hd : r d (num 0))
    (h : ∀ i : Fin k, Does J At (pair v (code i)) (f i) r c n j) : Does J At v (each k f) (table r) (loopCode k hk c) (k * (n + 420) + 120) (k * j) := fun s w i u => by
  rw [each_fold k f fun _ => d, run_fold]
  have s8 : k.size ≤ 14 := Nat.size_le.2 (by omega)
  refine (Ex.fold (fun a (y : (Fin k → α) × σ) z => table r y.1 z.fst ∧ At (i + (k - a) * j) y.2 z.snd) ((range_made k hk).spec lib (pair v w))
    (c' := .pair (.num 0) .snd) (n' := 3) ⟨_, _, rfl, ⟨fun _ => (get_zero _).symm ▸ hd, by simpa [Val.snd] using u⟩, le_rfl⟩ (n'' := n + 80) fun a ha y z => ?_).mono
    (fun y z p => ⟨p.1, p.2⟩) (by have := Nat.mul_le_mul_left k (show 300 + (n + 80 + k.size + 23) ≤ n + 420 by omega); rw [Nat.mul_add] at this; omega)
  have one := (h z.a y.a.2 y.w.snd _ y.ok.2).after (v := pair (pair (pair v w) y.w) z.w)
    (c' := .pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.comp .snd (.comp .snd .fst))) (k := 13) (by rw [z.ok.1]; rfl)
  rw [List.length_finRange] at ha
  refine (Ex.mapBy (f := fun t => (update y.a.1 z.a t.1, t.2)) (m' := 60) (r' := fun (y : (Fin k → α) × σ) z => table r y.1 z.fst ∧ At (i + (k - a) * j) y.2 z.snd)
    one fun t => ⟨pair (y.w.fst.put z.w.path t.w.fst) t.w.snd, 7 + (3 + 3 + 1) + 1 + 2 * z.w.size + 1 + 3 + 1, rfl,
      ⟨by rw [z.ok.1]; exact Nilas.Core.table_put y.ok.1 t.ok.1, hA.out t.ok.2 (by rw [show k - a = k - (a + 1) + 1 by omega, Nat.succ_mul]; omega)⟩,
      by have := z.ok.2; omega⟩).mono (fun _ _ => id) (by omega)
end Cost.Range.Seeds
