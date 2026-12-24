import MoulinMajority.Proof.LinkHideEarly
open Common
noncomputable section
namespace MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {M : ℕ}

abbrev ownAt (c : ℕ) (x : Rest) : Cell ⊕ Names := .inl (.own (2, c, x.1, x.2))
theorem Alike.ne_own {z} (h : Alike z) (c x) : z ≠ ownAt c x := by
  rintro rfl; rcases h with (h | h) | ⟨w, y, e, -⟩
  exacts [absurd h (show (2 : Fin 3) ≠ 0 by decide), absurd h.1 (show (2 : Fin 3) ≠ 1 by decide), by cases e]
structure Late (w : ℕ) (T : Tab (BA M)) (T' : Tab LA) : Prop where
  alike : ∀ z, Alike z → T' z = T (.inl z)
  base : ∀ n x, T' (ledAt n x) = T (.inr (.base n x))
  own : ∀ (h : Fin M) x, T' (ownAt h x) = T (.inr (.own (h, false) x))
  wide : ∀ h : Fin M, w ≤ h → ∀ x, T (.inr (.own (h, true) x)) = none
variable {w : ℕ} {T : Tab (BA M)} {T' : Tab LA}
theorem Late.put_alike (j : Late w T T') {z} (h : Alike z) (v) : Late w (update T (.inl z) v) (update T' z v) := by
  refine ⟨fun z' h' => ?_, fun n x => ?_, fun c x => ?_, fun c l x => ?_⟩
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (by simpa using e), j.alike z' h']
  · rw [update_of_ne (h.ne_led n x).symm, update_of_ne (by simp), j.base]
  · rw [update_of_ne (h.ne_own c x).symm, update_of_ne (by simp), j.own]
  · rw [update_of_ne (by simp), j.wide c l]
theorem Late.put_base (j : Late w T T') (n x) (v : Option Stream) :
    Late w (update T (.inr (.base n x)) v) (update T' (ledAt n x) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c y => ?_, fun c l y => ?_⟩
  · rw [update_of_ne (h'.ne_led n x), update_of_ne (by simp), j.alike z' h']
  · by_cases e : n' = n ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne fun u => e (ledAt_inj u), update_of_ne (by simpa using e), j.base]
  · rw [update_of_ne (by simp), update_of_ne (by simp), j.own]
  · rw [update_of_ne (by simp), j.wide c l]
theorem Late.put_own (j : Late w T T') (h : Fin M) (x) (v : Option Stream) :
    Late w (update T (.inr (.own (h, false) x)) v) (update T' (ownAt h x) v) := by
  refine ⟨fun z' h' => ?_, fun n' x' => ?_, fun c y => ?_, fun c l y => ?_⟩
  · rw [update_of_ne (h'.ne_own _ x), update_of_ne (by simp), j.alike z' h']
  · rw [update_of_ne (by simp), update_of_ne (by simp), j.base]
  · by_cases e : c = h ∧ y = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne (by simpa [Fin.val_inj, Prod.ext_iff] using e), update_of_ne (by simpa using e), j.own]
  · rw [update_of_ne (by simp), j.wide c l]
theorem Late.put_wide (j : Late w T T') (h : Fin M) (l : h.val < w) (x) (v) : Late w (update T (.inr (.own (h, true) x)) v) T' :=
  ⟨fun z a => by rw [update_of_ne (by simp), j.alike z a], fun n x => by rw [update_of_ne (by simp), j.base],
    fun c y => by rw [update_of_ne (by simp), j.own],
    fun c u y => by rw [update_of_ne (by simp [Fin.ext_iff]; omega), j.wide c u]⟩
structure Lists (l : List (Hd M × Common.Dig)) (sh : List (ℕ × Bytes)) : Prop where
  long : ∀ p ∈ sh, ∃ n : Common.Dig, p.2 = List.ofFn n
  find : ∀ n : Common.Dig, (sh.find? (·.2 = List.ofFn n)).map (·.1) = (l.find? (·.2 = n)).map (·.1.1.val)
  look : ∀ h : Fin M, sh.lookup h.val = (l.find? (·.1 = (h, false))).map (List.ofFn ·.2)
  named : ∀ p ∈ l, p.1.2 = false
variable {l : List (Hd M × Common.Dig)} {sh : List (ℕ × Bytes)}
theorem Lists.old (j : Lists l sh) {c : ℕ} {x : Bytes} (e : sh.lookup c = some x) : Lists l (sh ++ [(c, x)]) := by
  have m := lookup_mem e
  refine ⟨fun p q => ?_, fun n => ?_, fun h => ?_, j.named⟩
  · rcases List.mem_append.1 q with q | q
    exacts [j.long p q, by rw [List.mem_singleton.1 q]; exact j.long _ m]
  · rw [← j.find, List.find?_append]
    cases f : sh.find? (·.2 = List.ofFn n) with
    | some y => rfl
    | none => rw [Option.none_or, List.find?_singleton, if_neg (List.find?_eq_none.1 f _ m)]
  · rw [← j.look, List.lookup_append]
    cases f : sh.lookup h.val with
    | some y => rfl
    | none => rw [Option.none_or, List.lookup_cons, beq_false_of_ne (lookup_none f _ m).symm]; rfl
theorem Lists.new (j : Lists l sh) (h : Fin M) (n : Common.Dig) : Lists (l ++ [((h, false), n)]) (sh ++ [(h.val, List.ofFn n)]) := by
  refine ⟨fun p q => ?_, fun n' => ?_, fun h' => ?_, fun p q => ?_⟩
  · rcases List.mem_append.1 q with q | q
    exacts [j.long p q, by rw [List.mem_singleton.1 q]; exact ⟨n, rfl⟩]
  · rw [List.find?_append, List.find?_append, Option.map_or, Option.map_or, j.find]
    congr 1
    simp only [List.find?_singleton, List.ofFn_inj, decide_eq_true_eq]; split <;> rfl
  · rw [List.lookup_append, List.find?_append, Option.map_or, j.look]
    congr 1
    by_cases e : h = h'
    · simp [e]
    · have : (h'.val == h.val) = false := beq_false_of_ne fun u => e (Fin.ext u.symm)
      simp [List.lookup_cons, this, e]
  · rcases List.mem_append.1 q with q | q
    exacts [j.named p q, by rw [List.mem_singleton.1 q]]
theorem find_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem Lists.led (j : Lists l sh) {a : Bytes} (ok : a ≠ label "audit") (n : Common.Dig) (y : Bytes) :
    (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: encode [List.ofFn n] ++ y) = sh.find? (·.2 = List.ofFn n) := by
  refine find_congr fun p m => decide_eq_decide.2 ⟨fun ⟨_, t, e⟩ => ?_, fun e => ⟨ok, e ▸ List.prefix_append ..⟩⟩
  obtain ⟨n', e'⟩ := j.long p m
  rw [e'] at e ⊢; rw [(led_inj e).1]
theorem Lists.unled (j : Lists l sh) (a : Bytes) {y : Bytes} (h : ¬ Led y) :
    (sh.find? fun p => a ≠ label "audit" ∧ encode [p.2] <+: y) = none :=
  List.find?_eq_none.2 fun p m u => by
    obtain ⟨n, e⟩ := j.long p m
    exact h ⟨n, e ▸ (of_decide_eq_true u).2⟩
theorem wideAt_inj : Injective wideAt := by
  intro i j h
  have : ∀ i j : Fin 4, (wideAt i).2 = (wideAt j).2 → i = j := by decide +kernel
  exact this i j (congrArg _ h)
end MoulinMajority.Linking.Hide
