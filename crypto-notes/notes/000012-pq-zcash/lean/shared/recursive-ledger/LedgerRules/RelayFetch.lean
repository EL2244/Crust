/-! How a node catches up. Ask: its final length and the n ids that it holds from there on. Reply: the first blocks of the peer's best chain that it lacks. -/
namespace LedgerRules.Relay
variable {β ι : Type}
/-- within r bytes; capped keeps one at least -/
def within (sz : β → Nat) : Nat → List β → List β | _, [] => [] | r, x :: t => if sz x ≤ r then x :: within sz (r - sz x) t else []
def capped (sz : β → Nat) (r : Nat) : List β → List β | [] => [] | x :: t => x :: within sz (r - sz x) t
/-- t: the peer's best chain above the asker's final block -/
def serve (has : β → Bool) (n : Nat) (t : List β) : List β := ((t.take (n + 48)).dropWhile has).take 48
/-- bytes of a block: bodies, evidence, lane (capB, for 4,096 outputs), and 2^18 for header, digests and lengths -/
def maxBlock (body ev : Nat) : Nat := body + ev + 4277248 + 2 ^ 18
theorem lane_max {size ev due ms : Nat} (a : ev ≤ 2000000) (c : (size - ev - 53 * due) / 64 + ev / 256 + 16 * ms ≤ 40000) (d : due ≤ 4096) : size + 64 ≤ 4277248 := by omega
inductive Next | same | archive | stop
/-- after a reply: again if it gave a block; the archive if it gave none that fits -/
def next (got empty : Bool) : Next := if got then .same else if empty then .stop else .archive
variable [DecidableEq ι] (id par : β → ι) (ok : β → Bool) (sz : β → Nat) (r : Nat)
def absorb (H : List ι) (l : List β) : List ι := l.foldl (fun H x => if par x ∈ H ∧ ok x then id x :: H else H) H
def Linked : ι → List β → Prop | _, [] => True | p, x :: t => par x = p ∧ Linked (id x) t
def lack (H : List ι) (t : List β) : Nat := t.countP (id · ∉ H)
def reply (H : List ι) (t : List β) : List β := capped sz r (serve (id · ∈ H) H.length t)
variable {id par ok sz r}
theorem within_le (l : List β) (r) : ((within sz r l).map sz).sum ≤ r := by
  induction l generalizing r with
  | nil => simp [within]
  | cons x t ih => unfold within; split; · have := ih (r - sz x); simp; omega
                   simp
/-- a reply holds r bytes, or one block -/
theorem capped_le (l : List β) {M} (h : ∀ x ∈ l, sz x ≤ M) : ((capped sz r l).map sz).sum ≤ max r M := by
  cases l with
  | nil => simp [capped]
  | cons x t => have := within_le (sz := sz) t (r - sz x); have := h x (.head _); simp [capped]; omega
theorem absorb_sub (l : List β) (H) : H ⊆ absorb id par ok H l := by
  induction l generalizing H with
  | nil => exact fun _ h => h
  | cons x t ih => exact fun _ h => ih _ (by dsimp only; split <;> simp [h])
theorem lack_le {H G : List ι} (s : H ⊆ G) (t : List β) : lack id G t ≤ lack id H t := List.countP_mono_left fun _ _ h => by simpa using fun g => (by simpa using h : _ ∉ G) (s g)
theorem few {l : List ι} (d : l.Nodup) {H} (s : l ⊆ H) : l.length ≤ H.length := by
  induction l generalizing H with
  | nil => simp
  | cons x t ih =>
    have m := s (.head _); have ⟨a, b⟩ := List.nodup_cons.1 d
    have := ih b (H := H.erase x) fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact a hy)).2 (s (.tail _ hy))
    rw [List.length_erase_of_mem m] at this; have := List.length_pos_of_mem m; simp; omega
theorem first {H : List ι} (t : List β) {p} (hp : p ∈ H) (k : Linked id par p t) (z : 0 < lack id H t) : ∃ a x b, t = a ++ x :: b ∧ (∀ y ∈ a, id y ∈ H) ∧ id x ∉ H ∧ par x ∈ H := by
  induction t generalizing p with
  | nil => simp [lack] at z
  | cons y t ih =>
    by_cases h : id y ∈ H
    · obtain ⟨a, x, b, e, f, g⟩ := ih h k.2 (by simpa [lack, h] using z); exact ⟨y :: a, x, b, by simp [e], by simpa [h] using f, g⟩
    · exact ⟨[], y, t, rfl, by simp, h, k.1 ▸ hp⟩
/-- An honest reply on a valid chain that hangs on a held block gives a block that was lacking; G: what is held when it arrives. -/
theorem progress {H G : List ι} {t : List β} {p} (hp : p ∈ H) (k : Linked id par p t) (v : ∀ x ∈ t, ok x) (d : (t.map id).Nodup) (s : H ⊆ G) (z : 0 < lack id H t) :
    lack id (absorb id par ok G (reply id sz r H t)) t < lack id H t := by
  obtain ⟨a, x, b, rfl, f, g, q⟩ := first t hp k z
  have n : a.length ≤ H.length := by simpa using few (l := a.map id) (d.sublist (by simp)) (H := H) (by simpa [List.subset_def] using f)
  have : ∃ u, reply id sz r H (a ++ x :: b) = x :: u := by
    obtain ⟨j, e⟩ : ∃ j, H.length + 48 = a.length + (j + 1) := ⟨H.length + 47 - a.length, by omega⟩
    simp only [reply, serve, e, List.take_length_add_append, List.take_succ_cons]
    rw [List.dropWhile_append_of_pos (by simpa using f), List.dropWhile_cons_of_neg (by simpa using g)]; exact ⟨_, rfl⟩
  obtain ⟨u, e⟩ := this
  have w : id x :: H ⊆ absorb id par ok G (x :: u) := fun y hy => absorb_sub u _ (by simp only [s q, v x (by simp), and_self, ite_true]; exact List.cons_subset_cons _ s hy)
  have c := fun l => lack_le (id := id) (List.subset_cons_self (id x) H) l; have := c a; have := c b; have := lack_le (id := id) w (a ++ x :: b)
  rw [e]; simp [lack, g] at *; omega
/-- Rounds with one honest peer, whatever else the node takes in between (gs): after as many as blocks were lacking it holds the peer's chain. -/
theorem reaches {t : List β} {p} (k : Linked id par p t) (v : ∀ x ∈ t, ok x) (d : (t.map id).Nodup) (gs : List (List ι × List ι)) {H} (hp : p ∈ H) :
    lack id (gs.foldl (fun H g => g.2 ++ absorb id par ok (g.1 ++ H) (reply id sz r H t)) H) t ≤ lack id H t - gs.length := by
  induction gs generalizing H with
  | nil => simp
  | cons g gs ih =>
    have s : H ⊆ absorb id par ok (g.1 ++ H) (reply id sz r H t) := fun _ h => absorb_sub _ _ (by simp [h])
    have a := ih (H := g.2 ++ _) (List.mem_append_right _ (s hp)); have b := lack_le (id := id) (List.subset_append_right g.2 (absorb id par ok (g.1 ++ H) (reply id sz r H t))) t
    have c := lack_le (id := id) s t; have e := progress (sz := sz) (r := r) hp k v d (List.subset_append_right g.1 H)
    simp only [List.foldl_cons, List.length_cons]; omega
#print axioms reaches
end LedgerRules.Relay
