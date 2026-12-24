import MoulinMajority.Counted.Proof.Programs.ByteWord
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {β : Type} {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y N W : ℕ}
attribute [local irreducible] dig blk window bytesAt

theorem ev_let {α : Type} {x : α} {f : α → β} {r r'} (h : Ev E v x r c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' m') :
    Ev E v (f x) r' (.comp c' (.pair .id c)) (1 + m + 1 + m' + 1) := h.keep fun u p => h' ⟨x, u, p⟩
def stacked (r : _root_.Cost.Rep β) (x₀ : β) : _root_.Cost.Rep (List β) := fun l t => ∃ g, t = pair (num l.length) (laid l.length g) ∧ ∀ i < l.length, r (l.getD i x₀) (g i)
abbrev pushed : Code := .pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1))
  (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd .fst)) .snd))
theorem ev_push {r : _root_.Cost.Rep β} {x₀ y : β} {l : List β} {t u : Val} (h : stacked r x₀ l t) (h' : r y u) (e : l.length ≤ N) :
    Ev E (pair (pair v t) u) (l ++ [y]) (stacked r x₀) pushed (3 * N.size + 40) := by
  obtain ⟨g, rfl, p⟩ := h
  have := Nat.size_le_size e
  refine ⟨pair (num (l.length + 1)) ((laid l.length g).put (num l.length).path u), 5 + (Nat.size 1 + 1) + 1 + (l.length.size + Nat.size 1 + 1) + 1 +
    (5 + (5 + 1 + 1) + 1 + 2 * (l.length.size + 1) + 1) + 1, rfl, ⟨Function.update g l.length u, ?_, fun i hi => ?_⟩,
    by rw [Nat.size_one]; omega⟩
  · rw [List.length_append, List.length_singleton, laid_succ, Function.update_self,
      laid_congr (g' := Function.update g l.length u) fun x l => (Function.update_of_ne l.ne u g).symm]
  · by_cases e' : i = l.length
    · subst e'; rw [Function.update_self]; simpa using h'
    · have : i < l.length := by simp at hi; omega
      rw [Function.update_of_ne e', List.getD_append _ _ _ _ this]; exact p i this
theorem ev_kept {g : ℕ → Option β} {r : _root_.Cost.Rep β} {x₀ : β} [t : Narrow' r s] [hk : Bits N k] (z : r x₀ (num 0)) (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), Ev E (pair v i.w) (g i.a) (maybe r) c m) :
    Ev E v (fun i => ((List.range n).filterMap g).getD i x₀) (fits (N * (4 * k + s) + 1) (table r))
      (.comp .snd (upToBy d (.pair (.num 0) (.num 0)) (onSome (.comp c .fst) .snd pushed))) (N * (m + 5 * N.size + 70) + j + 14) := by
  have len (i : ℕ) : ((List.range i).filterMap g).length ≤ i := (List.length_filterMap_le ..).trans (by simp)
  refine ((ev_loop (f := fun i => (List.range i).filterMap g) (stacked r x₀) hn (m' := 3) ⟨_, _, rfl, ⟨fun _ => num 0, rfl, by simp⟩, le_rfl⟩
    (m := m + 3 * N.size + 53) fun i l u p => ?_).comp (m' := 1) (c' := .snd) fun t ⟨f, e, p⟩ => ⟨_, _, rfl, ?_, le_rfl⟩).le
    (by rw [show m + 3 * N.size + 53 + 2 * N.size + 17 = m + 5 * N.size + 70 by omega]; omega)
  · have := Ev.caseOption (fun o => (List.range i.a).filterMap g ++ o.toList) ((h i).inRound (s := u)) (r' := stacked r x₀)
      (ev_snd (by simpa using p)) fun y => ev_push p y.ok ((len _).trans i.ok.2)
    refine (this.as fun _ q => ?_).le (by omega)
    rw [List.range_succ, List.filterMap_append]; cases e : g i.a <;> simpa [e] using q
  · subst e; refine ⟨fun i => ?_, size_laid' hk.out ((len n).trans hn.most) fun i l => t.out _ _ (p i l)⟩
    show r _ ((laid _ f).get (num i).path)
    rw [get_laid]; split_ifs with l
    · exact p i l
    · beta_reduce; rw [List.getD_eq_default _ _ (not_lt.1 l)]; exact z

attribute [local irreducible] List.range
def wordAt (s : Stream) (bits wide start i : ℕ) : ℕ := lo (window s (start + wide * i)) bits
theorem kept_eq (s : Stream) {m : ℕ} (start : ℕ) (h : m.log2 < 64) : s.kept m start = (List.range (2 ^ 22 + 1024)).filterMap fun i =>
    let x := wordAt s (m.log2 + 1) ((m.log2 + 8) / 8) start i; if x < m then some (x, i) else none := by
  have e (i : ℕ) : wordAt s (m.log2 + 1) ((m.log2 + 8) / 8) start i = integer (s.read (start + (m.log2 + 8) / 8 * i) ((m.log2 + 8) / 8)) % 2 ^ (m.log2 + 1) := by
    rw [← bytesAt, ← lo_window _ _ (by omega), wordAt, lo, lo, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
  have key (L : List ℕ) : (L.map fun i => (integer (s.read (start + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1), i)).filter (·.1 < m) =
      L.filterMap fun i => let x := wordAt s (m.log2 + 1) ((m.log2 + 8) / 8) start i; if x < m then some (x, i) else none := by
    simp only [e, ← List.filterMap_eq_filter, List.filterMap_map, add_assoc]
    congr 1; funext i; simp [Option.guard]
  unfold Stream.kept; dsimp only; generalize List.range (2 ^ 22 + 1024) = L; exact key _
def sieve (m x : ℕ) : Option ℕ := if x < m then some x else none
theorem draw_fun : Stream.draw = fun s m k => ((Stream.kept s m 0).getD k 0).1 := rfl
theorem draw_eq (s : Stream) {m : ℕ} (h : m.log2 < 64) (k : ℕ) : s.draw m k = ((List.range (2 ^ 22 + 1024)).filterMap fun i =>
    sieve m (wordAt s (m.log2 + 1) ((m.log2 + 8) / 8) 0 i)).getD k 0 := by
  have := kept_eq s 0 h
  generalize List.range (2 ^ 22 + 1024) = L at this ⊢
  rw [draw_fun]; beta_reduce
  generalize s.kept m 0 = K at this ⊢
  rw [← List.getD_map _ _ Prod.fst, this, List.map_filterMap]
  congr 2; funext i; simp only [sieve]; split_ifs <;> rfl
theorem ev_words (E v) : Ev E v (2 ^ 22 + 1024) (upto 4195328) (.num 4195328) 24 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩
end MoulinMajority.Counted.Programs.Byte
