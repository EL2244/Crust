import Gyre.Async.Quantum.Proof.Rule.LinkLookTab
import Gyre.Async.Quantum.Proof.Rule.LinkPlan
import Common.OracleGames.Proof.RelayTop
noncomputable section
namespace Common.Link.Looks
open Classical Function Common.Ahead
variable {X Y Q σ α β : Type} {R : Q → Type}

abbrev Up (X Y β : Type) := Prog (Probe X ⊕ Empty) (Two (fun _ : Probe X => Y) fun _ : Empty => Unit) β
def gather (f : (X → Y) → List X) (K : (X → Y) → List X → β) : ℕ → ℕ → (X → Y) → List X → Up X Y β
  | 0, _, τ, l => .ret (K τ l)
  | n + 1, j, τ, l => match (f τ)[j]? with
    | none => .ret (K τ l)
    | some y => if y ∈ l then gather f K n (j + 1) τ l else
        .ask (.inl (.look y)) fun v => gather f K n (j + 1) (update τ y v) (y :: l)
variable (D : Look X Y Q R σ) (o : Q → Bool) (w : ℕ)
def reply (x : Q) (z : σ × (X → Y) × List X) : Up X Y (R x × σ × (X → Y) × List X) :=
  if o x then (·, z) <$> (D.point x).elim (.ret (D.h z.2.1 x z.1).1) fun y =>
    .ask (.inl (.ask y)) fun v => .ret (D.h (update z.2.1 y v) x z.1).1
  else gather (D.reads · x z.1) (fun τ l => ((D.h τ x z.1).1, (D.h τ x z.1).2, τ, l)) w 0 z.2.1 z.2.2
def relay [Zero Y] (s : σ) : Relay R fun _ : Probe X => Y :=
  ⟨σ × (X → Y) × List X, Empty, fun _ => Unit, fun z => z.elim, (s, 0, []), reply D o w⟩

structure Reads (f : (X → Y) → List X) (I : (X → Y) → Prop) (l₀ : List X) (c : X → Bool) (w v : ℕ) : Prop where
  stay : ∀ τ τ', I τ → (∀ y ∈ l₀, τ' y = τ y) → I τ'
  ord : ∀ τ τ' j, I τ → (∀ y ∈ l₀, τ' y = τ y) → (∀ y ∈ (f τ).take j, τ' y = τ y) → (f τ').take (j + 1) = (f τ).take (j + 1)
  len : ∀ τ, I τ → (f τ).length ≤ w ∧ ((f τ).filter c).length ≤ v
variable {D o w} {f : (X → Y) → List X} {I : (X → Y) → Prop} {l₀ : List X} {c : X → Bool} {v : ℕ}
theorem take_some {l : List X} {j : ℕ} {y : X} (h : l[j]? = some y) : l.take (j + 1) = l.take j ++ [y] := by
  rw [List.take_add_one, h]; rfl
theorem count_take (l : List X) (j : ℕ) : ((l.take j).filter c).length ≤ (l.filter c).length :=
  ((List.take_sublist j l).filter c).length_le
theorem gather_spends (h : Reads f I l₀ c w v) (K : (X → Y) → List X → β) {P : β → ℕ → Prop} {B : ℕ}
    (hP : ∀ τ l m, I τ → l₀ ⊆ l → f τ ⊆ l → B ≤ m → P (K τ l) m) (n : ℕ) : ∀ j τ l N, I τ → l₀ ⊆ l → (f τ).take j ⊆ l →
    w ≤ j + n → B + v ≤ N + (((f τ).take j).filter c).length →
    Law.Spends (Sum.elim (fun p : Probe X => c p.point) fun _ => false) (gather f K n j τ l) N P := by
  induction n with
  | zero =>
    intro j τ l N hI h0 hj hw hN
    have := count_take (c := c) (f τ) j
    have := (h.len τ hI).2
    exact hP τ l N hI h0 (by rwa [List.take_of_length_le (i := j) ((h.len τ hI).1.trans hw)] at hj) (by omega)
  | succ n ih =>
    intro j τ l N hI h0 hj hw hN
    have h2 := (h.len τ hI).2
    rw [gather]
    cases e : (f τ)[j]? with
    | none =>
      have := count_take (c := c) (f τ) j
      exact hP τ l N hI h0 (by rwa [List.take_of_length_le (List.getElem?_eq_none_iff.1 e)] at hj) (by omega)
    | some y =>
      have e1 := take_some e
      have e2 : (((f τ).take (j + 1)).filter c).length = (((f τ).take j).filter c).length + (c y).toNat := by
        rw [e1, List.filter_append, List.length_append]
        cases hc : c y <;> simp [hc]
      have e3 := count_take (c := c) (f τ) (j + 1)
      dsimp only
      split_ifs with hy
      · exact ih _ τ l N hI h0 (by rw [e1]; simp [hj, hy]) (by omega) (by omega)
      · refine ⟨show (c y).toNat ≤ N by omega, fun u => ?_⟩
        have same : ∀ x ∈ l, update τ y u x = τ x := fun x hx => update_of_ne (by rintro rfl; exact hy hx) ..
        have e4 := h.ord τ (update τ y u) j hI (fun x hx => same x (h0 hx)) fun x hx => same x (hj hx)
        refine ih _ _ _ (N - (c y).toNat) (h.stay τ _ hI fun x hx => same x (h0 hx)) (List.subset_cons_of_subset _ h0) ?_
          (by omega) (by rw [e4]; omega)
        rw [e4, e1]
        simp [List.subset_cons_of_subset _ hj]
theorem gather_runs (h : Reads f I l₀ c w v) (K : (X → Y) → List X → β) {S : Finset X} {g : X → Y} (hI : I g)
    (hS : ∀ y ∈ f g, y ∈ S) (ν) (T : Side fun _ : Empty => Unit) (n : ℕ) : ∀ j τ l, (∀ y ∈ l, τ y = g y) → l₀ ⊆ l →
    (f g).take j ⊆ l → w ≤ j + n → ∃ τ' l', Runs S g (down ν (gather f K n j τ l) T) (graph g l) (K τ' l', T) (graph g l') ∧
      (∀ y ∈ l', τ' y = g y) ∧ ∀ y, y ∈ l' ↔ y ∈ f g ∨ y ∈ l := by
  induction n with
  | zero =>
    intro j τ l hτ _ hj hw
    rw [List.take_of_length_le (i := j) ((h.len g hI).1.trans hw)] at hj
    exact ⟨τ, l, .ret .., hτ, fun y => ⟨.inr, fun e => e.elim (@hj y) id⟩⟩
  | succ n ih =>
    intro j τ l hτ h0 hj hw
    have e0 : (f τ)[j]? = (f g)[j]? := by
      have := congrArg (·[j]?) (h.ord g τ j hI (fun y hy => hτ y (h0 hy)) fun y hy => hτ y (hj hy))
      simpa [List.getElem?_take] using this
    rw [gather, e0]
    cases e : (f g)[j]? with
    | none =>
      rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 e)] at hj
      exact ⟨τ, l, .ret .., hτ, fun y => ⟨.inr, fun e => e.elim (@hj y) id⟩⟩
    | some y =>
      have e1 := take_some e
      have hy' : y ∈ f g := List.mem_of_getElem? e
      dsimp only
      split_ifs with hy
      · exact ih _ τ l hτ h0 (by rw [e1]; simp [hj, hy]) (by omega)
      · obtain ⟨τ', l', r, h1, h2⟩ := ih (j + 1) (update τ y (g y)) (y :: l)
          (fun x hx => by
            by_cases e : x = y
            · rw [e, update_self]
            · rw [update_of_ne e, hτ x ((List.mem_cons.1 hx).resolve_left e)])
          (List.subset_cons_of_subset _ h0) (by rw [e1]; simp [List.subset_cons_of_subset _ hj]) (by omega)
        refine ⟨τ', l', .ask (c := .look y) (hS y hy') ?_, h1, fun x => (h2 x).trans ?_⟩
        · have : note (.look y) (g y) (graph g l) = graph g (y :: l) := by simp [note, graph, Probe.point]
          exact this ▸ r
        · rw [List.mem_cons]
          exact ⟨fun e => e.elim .inl fun e => e.elim (fun e => .inl (e ▸ hy')) .inr, fun e => e.imp_right .inr⟩

variable {part : X → Bool}
theorem reads_of (hD : D.Good o part w v) {x : Q} (hx : ¬ o x) (s : σ) (l : List X) :
    Reads (D.reads · x s) (D.Ok · (· ∈ l) s) l part w v :=
  ⟨fun τ τ' h e => hD.stay _ τ τ' s h e, fun τ τ' j h e => hD.ord _ τ τ' x s j hx h e, fun τ h => hD.len _ τ x s hx h⟩
theorem Reads.all (h : Reads f I l₀ c w v) : Reads f I l₀ (fun _ => true) w w :=
  ⟨h.stay, h.ord, fun τ e => ⟨(h.len τ e).1, by simpa using (h.len τ e).1⟩⟩
theorem pointwise : Law.Pointwise o (Sum.elim (fun c : Probe X => c matches .ask _) fun _ => true) 1 (reply D o w) := by
  intro x z hx
  refine ⟨_, ?_, if_pos hx⟩
  cases D.point x with
  | none => trivial
  | some y => exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem own (hD : D.Good o part w v) {u : ℕ}
    (hc : ∀ x s l, ¬ o x → Reads (D.reads · x s) (D.Ok · (· ∈ l) s) l c w u) (a : Prog Q R α) : ∀ n s τ l,
    Law.Calls (fun x => !o x) a n → D.Ok τ (· ∈ l) s →
    Law.Own o (Sum.elim (fun p : Probe X => c p.point) fun _ => false) (reply D o w) a (s, τ, l) (u * n) := by
  induction a with
  | ret a => exact fun _ _ _ _ _ _ => trivial
  | draw p k ih => exact fun n s τ l hn hs b hb => ih b n s τ l (hn b hb) hs
  | ask x k ih =>
    intro n s τ l ⟨h1, h2⟩ hs
    unfold Law.Own
    split_ifs with hx
    · exact fun r => ih r n s τ l (by simpa [hx] using h2 r) hs
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [reply, if_neg hx]
      refine gather_spends (B := u * n) (hc x s l hx) _ (fun τ' l' m hI h0 hf hm => ?_) w 0 τ l _ hs (fun _ h => h)
        (by simp) (by omega) (by simp [Nat.mul_add])
      exact (ih _ n _ τ' l' (h2 _) (hD.keep _ τ' x s hx (hD.mono _ _ τ' s hI fun y hy => h0 hy) fun y hy => hf hy)).mono hm
end Common.Link.Looks
