import MoulinHelped.Proof.Approvals.WireSmall
noncomputable section
namespace MoulinHelped.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Linking (passAt)
variable {G : Setup} {o : Oracles} {I : GameState G → Prop} {z z' : GameState G} {a : ℕ ⊕ ℕ} {j : Party G} {D : Transcript G} {r : Broadcast G} {y : Response G}

theorem reply_old {n : ℕ} (u : n - 1 < D.past.length) : (⟨D.task, r :: D.past⟩ : Transcript G).reply n = D.reply n := by
  simp only [Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using u)]
theorem reply_new {n : ℕ} (u : n - 1 = D.past.length) : (⟨D.task, r :: D.past⟩ : Transcript G).reply n = r := by
  simp only [Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [u, List.getElem?_append_right (by simp)]; simp
def placed (z z' : GameState G) (a : ℕ ⊕ ℕ) : ℕ ⊕ ℕ := if z.2.runs.length < z'.2.runs.length then .inr z.2.runs.length else a
def turned (z z' : GameState G) (D : Transcript G) : Transcript G := if z.2.runs.length < z'.2.runs.length then D.afterCommit else D
structure Stepped (z z' : GameState G) (a : ℕ ⊕ ℕ) (j : Party G) (D : Transcript G) (r : Broadcast G) (y : Response G) : Prop where
  runs : ∀ b v, b ≠ a → runAt z b = some v → runAt z' b = some v
  ride : ∃ d, runAt z' (placed z z' a) = some (j, d) ∧ d.task = (turned z z' D).task ∧ (Flew y → d = turned z z' ⟨D.task, r :: D.past⟩)
  keeps : z.2.runs.length < z'.2.runs.length → ¬ Linking.Leaver D.task j
  fresh : placed z z' a = a ∨ a.isLeft ∧ runAt z (placed z z' a) = none
  left : Flew y → (placed z z' a).isLeft → D.past.length + 1 < passAt D.task
  old : ∀ b ∈ early z', b.2.past ≠ [] → b = (j, ⟨D.task, [r]⟩) ∨
    ∃ b' ∈ early z, b'.2.past ≠ [] ∧ b'.1 = b.1 ∧ b'.2.task = b.2.task ∧ b'.2.reply 1 = b.2.reply 1
  began : ∀ j m, Began z' j m → Began z j m
  pubs : if a.isRight ∧ Stores D.task j D.past.length ∧ Flew y then
    ∃ key, pubs z' = (j, key) :: pubs z ∧ Keyed D.task (rhoIn D.task (D.reply 25).list) (D.reply 27).list key else pubs z' = pubs z
theorem began_fresh {d : Transcript G} (f : Fresh z z' (j, d)) (w : ∀ x ∈ d.past.head?, x.request.1 = []) (j m) : Began z' j m → Began z j m := by
  rintro ⟨d', k, g, r, mr, n, e⟩
  refine ⟨d', k, ?_, r, mr, n, e⟩
  rcases g with ⟨τ, mτ, e₁, e₂⟩ | g
  · rcases f.1 τ mτ with u | u
    · exact .inl ⟨τ, u, e₁, e₂⟩
    · exact (n (w r ((Prod.mk.inj u).2 ▸ e₂ ▸ mr))).elim
  · obtain ⟨x, mx, ex⟩ := List.mem_map.1 g
    rcases f.2 x mx with u | u
    · exact .inr (List.mem_map.2 ⟨x, u, ex⟩)
    · exact (n (w r ((Prod.mk.inj (ex.symm.trans u)).2 ▸ mr))).elim

theorem after_head {t : Task G} {past : List (Broadcast G)} (h : (r :: past).length = passAt t) :
    (⟨t, r :: past⟩ : Transcript G).afterCommit.past.head? = some r := by
  by_cases k : t.slots = 0
  · rw [Transcript.after_plain (d := ⟨t, r :: past⟩) k]; rfl
  rw [Linking.passAt_packed k] at h
  simp only [Transcript.afterCommit, if_neg k, List.head?_reverse]
  rw [List.getLast?_append, List.getLast?_cons, List.getLast?_drop, List.getLast?_reverse]
  simp only [List.length_cons] at h
  simp [show ¬ past.length < 5 by omega]
theorem turned_same (v : z'.2.runs.length = z.2.runs.length) (D : Transcript G) : turned z z' D = D := if_neg (by omega)
theorem stepped_none (e : runAt z a = some (j, D)) (n : ¬ Flew y) (u : early z' = early z) (v : z'.2 = z.2) : Stepped z z' a j D r y := by
  have p : placed z z' a = a := if_neg (by rw [v]; exact lt_irrefl _)
  have H := holds_of u v
  have ts := turned_same (z := z) (z' := z') (by rw [v])
  exact ⟨fun b x _ => H.runs b x, ⟨D, p.symm ▸ H.runs _ _ e, by rw [ts], fun f => (n f).elim⟩, fun c => (lt_irrefl _ (v ▸ c)).elim, .inl p,
    fun f => (n f).elim,
    fun b m w => .inr ⟨b, u ▸ m, w, rfl, rfl, rfl⟩, fun j m => by unfold Began; rw [v]; exact id,
    by rw [if_neg fun c => n c.2.2]; exact H.pubs⟩
theorem old_set {e : ℕ} (m : (early z)[e]? = some (j, D)) (u : early z' = (early z).set e (j, ⟨D.task, r :: D.past⟩)) :
    ∀ b ∈ early z', b.2.past ≠ [] → b = (j, ⟨D.task, [r]⟩) ∨
      ∃ b' ∈ early z, b'.2.past ≠ [] ∧ b'.1 = b.1 ∧ b'.2.task = b.2.task ∧ b'.2.reply 1 = b.2.reply 1 := by
  intro b mb n
  rcases List.mem_or_eq_of_mem_set (u ▸ mb) with w | rfl
  · exact .inr ⟨b, w, n, rfl, rfl, rfl⟩
  · by_cases c : D.past = []
    · exact .inl (by rw [c])
    · exact .inr ⟨_, List.mem_of_getElem? m, c, rfl, rfl, (reply_old (by simpa [List.length_pos_iff] using c)).symm⟩
theorem acts_step {h : Bytes → Dig} {l : Link G} {p} (d : Acts o h (.step l r p) z y z') :
    l.runBelow.elim (fun e => ∃ p', Does o (.reply e r p') z y z') fun e =>
      (∃ x, Does o (.online (.fastNext e r x)) z y z') ∨ Does o (.online (.next e r p)) z y z' := by
  simp only [Acts] at d
  rcases hl : l.runBelow with e | e <;> rw [hl] at d
  · exact d
  · simp only [Sum.elim_inr] at d ⊢
    split_ifs at d
    exacts [.inl d, .inr d]

theorem stepped (C : Steps o I) (i : I z) (e : runAt z a = some (j, D)) (w : r.request.1 = []) {p}
    (d : a.elim (fun e => ∃ p', Does o (.reply e r p') z y z') fun e =>
      (∃ x, Does o (.online (.fastNext e r x)) z y z') ∨ Does o (.online (.next e r p)) z y z') :
    I z' ∧ Stepped z z' a j D r y := by
  cases a with
  | inl x =>
    obtain ⟨p', d⟩ := d
    obtain ⟨u, ⟨n, v₁, v₂⟩ | ⟨j', D', m, v₁, v⟩⟩ := C _ _ _ _ i d
    · exact ⟨u, stepped_none e n v₁ v₂⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (m.symm.trans e))
    have lt := (List.getElem?_eq_some_iff.1 m).1
    have left (b v) (n : b ≠ x) (e : (early z)[b]? = some v) : (early z')[b]? = some v := by rw [v₁, List.getElem?_set_ne n.symm, e]
    refine ⟨u, ?_⟩
    rcases v with ⟨v₂, v₃⟩ | ⟨v₂, v₃, v₄, v₅, v₆⟩
    · have p : placed z z' (.inl x) = .inl x := if_neg (by rw [v₂]; exact lt_irrefl _)
      have ts := turned_same (z := z) (z' := z') (by rw [v₂])
      refine ⟨fun b v n e => ?_, ⟨⟨D'.task, r :: D'.past⟩, ?_, by rw [ts], fun _ => by rw [ts]⟩, fun c => (lt_irrefl _ (v₂ ▸ c)).elim, .inl p,
        fun f _ => v₃ f, old_set m v₁,
        fun j m => by unfold Began; rw [v₂]; exact id, by rw [if_neg (by simp)]; simp [pubs, v₂]⟩
      · cases b with
        | inl b => exact left b v (fun c => n (c ▸ rfl)) e
        | inr b => simpa [runAt, late, v₂] using e
      · rw [p]; show (early z')[x]? = _; rw [v₁, List.getElem?_set_self lt]
    · have g : z.2.runs.length < z'.2.runs.length := by rw [← late_length, ← late_length, v₄]; simp
      have p : placed z z' (.inl x) = .inr (late z).length := by rw [late_length]; exact if_pos g
      have ts (D : Transcript G) : turned z z' D = D.afterCommit := if_pos g
      refine ⟨fun b v n e => ?_, ⟨(⟨D'.task, r :: D'.past⟩ : Transcript G).afterCommit, ?_, by rw [ts, Transcript.after_t, Transcript.after_t], fun _ => by rw [ts]⟩,
        fun _ => v₃, .inr ⟨rfl, by rw [p]; simp [runAt]⟩, fun _ c => (by rw [p] at c; cases c),
        old_set m v₁, began_fresh v₆ (fun x mx => by rw [after_head (by simpa using v₂)] at mx; cases mx; exact w), by rw [if_neg (by simp)]; exact v₅⟩
      · cases b with
        | inl b => exact left b v (fun c => n (c ▸ rfl)) e
        | inr b =>
          simp only [runAt, Sum.elim_inr, v₄] at e ⊢
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
      · rw [p]; simp [runAt, v₄]
  | inr x =>
    rcases d with ⟨x', d⟩ | d
    · obtain ⟨u, v₀, v₀', ⟨n, rfl⟩ | ⟨j', D', m, bt, v₁, v₂⟩⟩ := C _ _ _ _ i d
      · exact ⟨u, stepped_none e n rfl rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (m.symm.trans e))
      have lt := (List.getElem?_eq_some_iff.1 m).1
      have p : placed z z' (.inr x) = .inr x := if_neg (by rw [← late_length, ← late_length, v₁]; simp)
      have ts := turned_same (z := z) (z' := z') (by rw [← late_length, ← late_length, v₁]; simp)
      have ns : ¬ Stores D'.task j' D'.past.length := by revert bt; cases D'.task <;> simp [Stores]
      refine ⟨u, fun b v n e => ?_, ⟨⟨D'.task, r :: D'.past⟩, ?_, by rw [ts], fun _ => by rw [ts]⟩,
        fun c => (lt_irrefl _ (by rwa [← late_length, ← late_length, v₁, List.length_set] at c)).elim, .inl p,
        fun _ c => (by rw [p] at c; cases c), fun b mb n => .inr ⟨b, v₀ ▸ mb, n, rfl, rfl, rfl⟩,
        began_fresh v₂ (fun x mx => by cases mx; exact w), by rw [if_neg fun c => ns c.2.1]; exact v₀'⟩
      · cases b with
        | inl b => simpa [runAt, v₀] using e
        | inr b => simp only [runAt, Sum.elim_inr, v₁] at e ⊢; rw [List.getElem?_set_ne fun c => n (by rw [c]), e]
      · rw [p]; show (late z')[x]? = _; rw [v₁, List.getElem?_set_self lt]
    obtain ⟨u, v₀, ⟨n, rfl⟩ | ⟨j', D', m, v₁, v₂, v₃⟩⟩ := C _ _ _ _ i d
    · exact ⟨u, stepped_none e n rfl rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (m.symm.trans e))
    have lt := (List.getElem?_eq_some_iff.1 m).1
    have p : placed z z' (.inr x) = .inr x := if_neg (by rw [← late_length, ← late_length, v₁]; simp)
    have ts := turned_same (z := z) (z' := z') (by rw [← late_length, ← late_length, v₁]; simp)
    refine ⟨u, fun b v n e => ?_, ⟨⟨D'.task, r :: D'.past⟩, ?_, by rw [ts], fun _ => by rw [ts]⟩,
      fun c => (lt_irrefl _ (by rwa [← late_length, ← late_length, v₁, List.length_set] at c)).elim, .inl p, fun _ c => (by rw [p] at c; cases c),
      fun b mb n => .inr ⟨b, v₀ ▸ mb, n, rfl, rfl, rfl⟩, began_fresh v₂ (fun x mx => by cases mx; exact w), by simpa using v₃⟩
    · cases b with
      | inl b => simpa [runAt, v₀] using e
      | inr b => simp only [runAt, Sum.elim_inr, v₁] at e ⊢; rw [List.getElem?_set_ne fun c => n (by rw [c]), e]
    · rw [p]; show (late z')[x]? = _; rw [v₁, List.getElem?_set_self lt]
end MoulinHelped.Approvals.Wire
