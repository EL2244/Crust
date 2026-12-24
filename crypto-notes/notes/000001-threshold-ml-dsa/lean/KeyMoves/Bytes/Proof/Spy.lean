import KeyMoves.Bytes.Proof.Eager

/-! # A term that is read for the first time rarely hits what was fixed without it -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal

section
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {ε : ℝ≥0∞}
/-- The program asks no place in `S`. -/
def Avoids (S : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids S (k b)
  | .ask z k => ¬ S z ∧ ∀ v, Avoids S (k v)
theorem Avoids.bind {β : Type} {S : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Avoids S p) (hf : ∀ a, Avoids S (f a)) : Avoids S (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Avoids.map {β : Type} {S : Z → Prop} {p : Prog Z V α} (f : α → β) (hp : Avoids S p) : Avoids S (f <$> p) := hp.bind fun _ => trivial
/-- The table with another entry at one place. -/
def reset (ω : (z : Z) → V z) (t : Z) (d : V t) : (z : Z) → V z := update ω t d
theorem reset_self (ω : (z : Z) → V z) (t : Z) (d : V t) : reset ω t d t = d := update_self ..
theorem reset_ne (ω : (z : Z) → V z) {t z : Z} (h : z ≠ t) (d : V t) : reset ω t d z = ω z := update_of_ne h ..
theorem Avoids.solve {p : Prog Z V α} {t : Z} (hp : Avoids (· = t) p) (ω : (z : Z) → V z) (d : V t) : solve (reset ω t d) p = solve ω p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _ (hp _)
  | ask z k ih => simp only [Bytes.solve, reset_ne ω hp.1]; exact ih _ (hp.2 _)
theorem last_le {S : Z → Prop} {p : Prog Z V α} (hp : Avoids S p) (pos : α → Z) (hS : ∀ a, S (pos a)) (W : (a : α) → V (pos a) → Prop)
    (hW : ∀ a, mean (ν (pos a)) (fun v => ind (W a v)) ≤ ε) {B : Common.Tab V} (hB : ∀ z, S z → B z = none) :
    mean (lazy ν (p >>= fun a => W a <$> call (pos a)) B) ind ≤ ε := by
  induction p generalizing B with
  | ret a =>
    show mean (lazy ν (.ask (pos a) fun v => .ret (W a v)) B) ind ≤ ε
    rw [lazy_none (hB _ (hS a)), mean_bind]
    simpa only [lazy, mean_pure] using hW a
  | draw l k ih => exact (mean_bind ..).le.trans (mean_le _ fun b _ => ih b (hp b) hB)
  | ask z k ih =>
    rw [Prog.ask_seq]
    rcases e : B z with _ | v
    · rw [lazy_none e, mean_bind]
      exact mean_le _ fun v _ => ih v (hp.2 v) fun y hy => by rw [update_of_ne (by rintro rfl; exact hp.1 hy)]; exact hB y hy
    · rw [lazy_some e]; exact ih v (hp.2 v) hB
theorem rare_last {S : Z → Prop} {p : Prog Z V α} (hn : NoDraw p) (hp : Avoids S p) (pos : α → Z) (hS : ∀ a, S (pos a)) (W : (a : α) → V (pos a) → Prop)
    (hW : ∀ a, mean (ν (pos a)) (fun v => ind (W a v)) ≤ ε) : Rare ν (fun ω => W (solve ω p) (ω (pos (solve ω p)))) ε :=
  ⟨_, p >>= fun a => W a <$> call (pos a), ind, noDraw_bind hn fun _ _ => trivial,
    fun ω e => by rw [solve_bind, solve_map, solve_call, ind_pos e], last_le hp pos hS W hW fun _ _ => rfl⟩
/-- The program with the answer `d` at the place `t`. -/
def blind (t : Z) (d : V t) : Prog Z V α → Prog Z V α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => blind t d (k b)
  | .ask z k => if h : z = t then blind t d (k (h ▸ d)) else .ask z fun v => blind t d (k v)
theorem blind_avoids (t : Z) (d : V t) (p : Prog Z V α) : Avoids (· = t) (blind t d p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => rw [blind]; split; exacts [ih _, ⟨‹_›, ih⟩]
theorem blind_noDraw (t : Z) (d : V t) {p : Prog Z V α} (hp : NoDraw p) : NoDraw (blind t d p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact hp.elim
  | ask z k ih => rw [blind]; split; exacts [ih _ (hp _), fun v => ih v (hp v)]
theorem solve_blind (ω : (z : Z) → V z) (t : Z) (d : V t) (p : Prog Z V α) : solve ω (blind t d p) = solve (reset ω t d) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask z k ih =>
    rw [blind]; split
    · rename_i h; subst h; simp only [solve, reset_self, ih]
    · rename_i h; simp only [solve, reset_ne ω h, ih]
end

variable {T : Sorts} {F : Frame T} {α β : Type} {ε : ℝ≥0∞}
abbrev Seen (F : Frame T) := List (Term T × Raw F)
def Seen.add : (z : Spot T) → Spot.Val F z → Seen F → Seen F
  | .inl _, _, l => l
  | .inr σ, r, l => if σ ∈ l.map (·.1) then l else (σ, r) :: l
/-- The terms that were read, in the order of their first reads, the newest first. -/
def order (ω : (z : Spot T) → Spot.Val F z) : Deck F α → Seen F → Seen F
  | .ret _, l => l
  | .draw p k, l => order ω (k p.support_nonempty.choose) l
  | .ask z k, l => order ω (k (ω z)) (Seen.add z (ω z) l)
variable {ω : (z : Spot T) → Spot.Val F z}
theorem Seen.suffix_add (z : Spot T) (v) (l : Seen F) : l <:+ Seen.add z v l := by
  cases z <;> simp only [Seen.add]
  · exact List.suffix_rfl
  · split; exacts [List.suffix_rfl, List.suffix_cons _ _]
theorem suffix_order (p : Deck F α) (l : Seen F) : l <:+ order ω p l := by
  induction p generalizing l with
  | ret a => exact List.suffix_rfl
  | draw l k ih => exact ih _ _
  | ask z k ih => exact (Seen.suffix_add ..).trans (ih _ _)
theorem order_bind (p : Deck F α) (f : α → Deck F β) (l : Seen F) : order ω (p >>= f) l = order ω (f (solve ω p)) (order ω p l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw l k ih => exact ih _ _
  | ask z k ih => exact ih _ _
theorem order_map (f : α → β) (p : Deck F α) (l : Seen F) : order ω (f <$> p) l = order ω p l := order_bind p _ l
/-- Each term stands once, with its entry. -/
def Seen.True (ω : (z : Spot T) → Spot.Val F z) (l : Seen F) : Prop := (l.map (·.1)).Nodup ∧ ∀ y ∈ l, y.2 = ω (.inr y.1)
theorem Seen.True.order {l : Seen F} (h : l.True ω) (p : Deck F α) : (order ω p l).True ω := by
  induction p generalizing l with
  | ret a => exact h
  | draw l k ih => exact ih _ h
  | ask z k ih =>
    refine ih _ ?_
    cases z <;> simp only [Seen.add]
    · exact h
    · split
      · exact h
      · exact ⟨List.nodup_cons.2 ⟨‹_›, h.1⟩, List.forall_mem_cons.2 ⟨rfl, h.2⟩⟩

variable (cls : Term T → Bool) (i : ℕ) (other : Term T → Term T) (W : α → Seen F → Term T → Raw F → Raw F → Prop)
/-- The program up to the first read of the term number `i` of a class, then without this term, and a test of its entry at the end. -/
def spy : Deck F α → Seen F → Deck F Prop
  | .ret _, _ => .ret False
  | .draw .., _ => .ret False
  | .ask (.inl z) k, l => .ask (.inl z) fun v => spy (k v) l
  | .ask (.inr t) k, l => if t ∉ l.map (·.1) ∧ cls t ∧ l.countP (cls ·.1) = i then
      both (blind (.inr t) (Raw.zero F) (.ask (.inr t) k)) (readTerm (other t)) >>= fun y => W y.1 l t y.2 <$> readTerm t
    else .ask (.inr t) fun v => spy (k v) (Seen.add (.inr t) v l)
variable {cls i other W}
theorem spy_noDraw {p : Deck F α} (hp : NoDraw p) (l : Seen F) : NoDraw (spy cls i other W p l) := by
  induction p generalizing l with
  | ret a => trivial
  | draw l k ih => trivial
  | ask z k ih =>
    cases z <;> simp only [spy]
    · exact fun v => ih v (hp v) _
    · split
      · exact noDraw_bind (both_noDraw (blind_noDraw _ _ hp) fun _ => trivial) fun _ _ => trivial
      · exact fun v => ih v (hp v) _
theorem spy_le (G : Scene F) (ho : ∀ t, cls t → other t ≠ t) (hW : ∀ a l t u, cls t → mean (G.law t) (fun v => ind (W a l t u v)) ≤ ε) (p : Deck F α) {l : Seen F}
    {B : Common.Tab (Spot.Val F)} (hB : ∀ t, t ∉ l.map (·.1) → B (.inr t) = none) : mean (lazy G.laws (spy cls i other W p l) B) ind ≤ ε := by
  induction p generalizing l B with
  | ret a => simp [spy, lazy]
  | draw l k ih => simp [spy, lazy]
  | ask z k ih =>
    have step (z : Spot T) (k' : Spot.Val F z → Deck F Prop) (k : Spot.Val F z → Deck F α) (e' : ∀ v, k' v = spy cls i other W (k v) (Seen.add z v l))
        (ih : ∀ v {l : Seen F} {B : Common.Tab (Spot.Val F)}, (∀ t, t ∉ l.map (·.1) → B (.inr t) = none) → mean (lazy G.laws (spy cls i other W (k v) l) B) ind ≤ ε) :
        mean (lazy G.laws (.ask z k') B) ind ≤ ε := by
      have sub (v) (t) (ht : t ∉ (Seen.add z v l).map (·.1)) : t ∉ l.map (·.1) ∧ .inr t ≠ z := by
        refine ⟨fun m => ht (((Seen.suffix_add z v l).map _).subset m), ?_⟩
        rintro rfl
        by_cases m : t ∈ l.map (·.1) <;> simp [Seen.add, m] at ht
      rcases e : B z with _ | v
      · rw [lazy_none e, mean_bind]
        exact mean_le _ fun v _ => e' v ▸ ih v fun t ht => (@update_of_ne _ _ (_) _ _ (sub v t ht).2 _ _).trans (hB t (sub v t ht).1)
      · rw [lazy_some e, e']; exact ih v fun t ht => hB t (sub v t ht).1
    rcases z with z | t <;> simp only [spy]
    · exact step _ _ k (fun _ => rfl) ih
    · split
      · rename_i h
        have a : Avoids (· = (Sum.inr t : Spot T)) (readTerm (F := F) (other t)) := ⟨fun e => ho t h.2.1 (Sum.inr.inj e), fun _ => trivial⟩
        refine last_le (ν := G.laws) (p := both _ (readTerm (other t))) ((blind_avoids (Sum.inr t : Spot T) ..).bind fun _ => a.map _)
          (fun _ => Sum.inr t) (fun _ => rfl) (fun y => W y.1 l t y.2) (fun y => hW _ _ _ _ h.2.1) ?_
        rintro _ rfl; exact hB t h.1
      · exact step _ _ k (fun _ => rfl) ih
theorem spy_hits {p : Deck F α} (hp : NoDraw p) {l l' : Seen F} {t r} (h : (t, r) :: l' <:+ order ω p l) (le : l.length ≤ l'.length) (tr : l.True ω) (c : cls t)
    (e : l'.countP (cls ·.1) = i) (w : W (solve (reset ω (.inr t) (Raw.zero F)) p) l' t (ω (.inr (other t))) (ω (.inr t))) : solve ω (spy cls i other W p l) := by
  induction p generalizing l with
  | ret a => have := h.length_le; simp only [order, List.length_cons] at this; omega
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    have new : t ∉ l'.map (·.1) := (List.nodup_cons.1 ((tr.order (.ask z k)).1.sublist (h.sublist.map _))).1
    have tr' : (Seen.add z (ω z) l).True ω := tr.order (.ask z .ret)
    have up := suffix_order (ω := ω) (k (ω z)) (Seen.add z (ω z) l)
    rcases z with z | s
    · exact ih _ (hp _) h le tr (by rwa [solve, reset_ne ω (by simp)] at w)
    have cases (m : s ∉ l.map (·.1)) : (s = t ∧ l = l') ∨ (s, ω (.inr s)) :: l <:+ l' := by
      have h' : (t, r) :: l' <:+ order ω (k (ω (.inr s))) (Seen.add (.inr s) (ω (.inr s)) l) := h
      simp only [Seen.add, if_neg m] at up h'
      have := List.suffix_of_suffix_length_le up h' (Nat.succ_le_succ le)
      exact (List.suffix_cons_iff.1 this).imp_left fun e => ⟨congrArg Prod.fst (List.cons.inj e).1, (List.cons.inj e).2⟩
    rw [spy]
    split
    · rename_i x
      rcases cases x.1 with ⟨rfl, rfl⟩ | y
      · rw [solve_bind, solve_map, solve_both, solve_blind]; exact w
      · have := y.sublist.countP_le (p := fun y => cls y.1)
        simp only [List.countP_cons, x.2.1, if_true] at this
        exact absurd (x.2.2.trans e.symm) (Nat.ne_of_lt this)
    · rename_i x
      by_cases m : s ∈ l.map (·.1)
      · have : l <:+ l' := List.suffix_of_suffix_length_le ((Seen.suffix_add ..).trans up) ((List.suffix_cons ..).trans h) le
        refine ih _ (hp _) h (by simpa only [Seen.add, if_pos m] using le) tr' ?_
        rwa [solve, reset_ne ω (by rintro ⟨⟩; exact new ((this.map _).subset m))] at w
      · rcases cases m with ⟨rfl, rfl⟩ | y
        · exact (x ⟨m, c, e⟩).elim
        · refine ih _ (hp _) h (by simpa only [Seen.add, if_neg m] using y.length_le) tr' ?_
          rwa [solve, reset_ne ω (by rintro ⟨⟩; exact new ((y.map _).subset (by simp)))] at w
theorem rare_spy (G : Scene F) (ho : ∀ t, cls t → other t ≠ t) (hW : ∀ a l t u, cls t → mean (G.law t) (fun v => ind (W a l t u v)) ≤ ε) {p : Deck F α}
    (hp : NoDraw p) : Rare G.laws (fun ω => solve ω (spy cls i other W p [])) ε :=
  ⟨_, _, ind, spy_noDraw hp [], fun _ e => (ind_pos e).ge, spy_le G ho hW p fun _ _ => rfl⟩

end KeyMoves.Bytes
