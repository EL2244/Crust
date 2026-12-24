import Model.AK.Stmt
import Model.SB.Full
import Model.SB.DJ1
/-! Costs of the store with names, for any price of tests and calls. -/
namespace E2E.AK.Ct
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.SB
variable {K : Kem1} {Q A α β : Type}

/-- A budget, and a property of all results. -/
def W (c : Q → Nat) (P : α → Prop) : Prog Q A α → Nat → Prop
  | .ret x, _ => P x
  | .ask q k, n => c q ≤ n ∧ ∀ a, W c P (k a) (n - c q)
  | .coin _ k, n => ∀ b, W c P (k b) n
theorem W.mono {c : Q → Nat} {P : α → Prop} {T : Prog Q A α} {n m : Nat} (h : W c P T n) (l : n ≤ m) : W c P T m := by
  induction T generalizing n m with
  | ret x => exact h
  | ask q k ih => exact ⟨Nat.le_trans h.1 l, fun a => ih a (h.2 a) (by omega)⟩
  | coin d k ih => exact fun b => ih b (h b) l
theorem W.bind {c : Q → Nat} {P : α → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n m : Nat} (h : W c P T n)
    (hf : ∀ x, P x → Budget c (f x) m) : Budget c (T.bind f) (n + m) := by
  induction T generalizing n with
  | ret x => exact (hf x h).mono (by omega)
  | ask q k ih => exact ⟨by have := h.1; omega, fun a => (ih a (h.2 a)).mono (by have := h.1; omega)⟩
  | coin d k ih => exact fun b _ => ih b (h b)
theorem W.fail {c : Q → Nat} {P : α → Prop} {n : Nat} : W c P (Prog.fail : Prog Q A α) n := fun b => b.elim
theorem W.ask {c : Q → Nat} {P : α → Prop} {q : Q} {k : A → Prog Q A α} {x n : Nat} (h : c q ≤ x) (hk : ∀ a, W c P (k a) n) :
    W c P (.ask q k) (x + n) := ⟨by omega, fun a => (hk a).mono (by omega)⟩
theorem cheaper {c c' : Q → Nat} (h : ∀ q, c' q ≤ c q) {T : Prog Q A α} {n : Nat} (b : Budget c T n) : Budget c' T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (h q) b.1, fun a => (ih a (b.2 a)).mono (by have := h q; omega)⟩
  | coin d k ih => exact fun y s => ih y (b y s)
theorem bud_map {c : Q → Nat} {T : Prog Q A α} {n : Nat} (b : Budget c T n) (f : α → β) : Budget c (T.map f) n :=
  b.bind (m := 0) fun _ => trivial

structure Cost (c : SQ (Slot K) ⊕ OQ K → Nat) (on : Prop) (M a s t u : Nat) : Prop where
  draw : ∀ b j, c (.inl (.draw b j)) ≤ 0
  shw : ∀ j, c (.inl (.show j)) ≤ 0
  long : ∀ b l j, (∀ e ∈ l, e.long = true) → (on → l.length ≤ j * M) → c (.inl (.probe b l)) ≤ j * a
  short : ∀ l, (∀ e ∈ l, e.long = false) → l.length ≤ 4 → c (.inl (.probe false l)) ≤ s
  kem : ∀ q, c (.inr q) ≤ q.isTest * t + q.isUse * u
structure Sz (s : NSt K) (k : Nat) : Prop where
  names : s.names.length + s.corrupted.length ≤ k
  ks : s.ks.length ≤ k
  apart : s.apart.length ≤ k
  nd : (s.lab.map (·.1)).Nodup
  sub : ∀ n ∈ s.lab.map (·.1), n ∈ s.names ++ s.corrupted.map .hedge
variable {s : NSt K} {k : Nat} {c : SQ (Slot K) ⊕ OQ K → Nat} {on : Prop} {M a sh t u m : Nat} {P : α → Prop}
theorem Sz.up (h : Sz s k) {k'} (l : k ≤ k') : Sz s k' :=
  ⟨Nat.le_trans h.names l, Nat.le_trans h.ks l, Nat.le_trans h.apart l, h.nd, h.sub⟩
theorem Sz.push (h : Sz s k) (n : KN K) {k'} (l : k + 1 ≤ k') : Sz (s.push n) k' :=
  ⟨by have := h.names; simp only [NSt.push, List.length_append, List.length_singleton]; omega, Nat.le_trans h.ks (by omega),
    Nat.le_trans h.apart (by omega), h.nd, fun x y => (List.mem_append.1 (h.sub x y)).elim
      (fun z => List.mem_append_left _ (List.mem_append_left _ z)) (List.mem_append_right _)⟩
theorem Sz.lab (h : Sz s k) : s.lab.length ≤ k := by
  have := nodup_len h.nd h.sub; have := h.names
  simp only [List.length_map, List.length_append] at *; omega
theorem flat_len {γ δ : Type} (l : List γ) (f : γ → List δ) (j : Nat) (h : ∀ x, (f x).length ≤ j) : (l.flatMap f).length ≤ j * l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => have := h x; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem parts_len (n : KN K) : (s.parts n).length ≤ 2 := by cases n <;> simp [NSt.parts]
theorem iparts_len (n : KN K) : (NSt.iparts n).length ≤ 2 := by cases n <;> simp [NSt.iparts]
theorem tries_len {l : List (Slot K)} (h : l.length ≤ 2) (v) : (tries l v).length ≤ 2 := by simpa [tries] using h
theorem meets_len {l l' : List (Slot K)} (h : l.length ≤ 2) (h' : l'.length ≤ 2) : (meets l l').length ≤ 4 := by
  simp only [meets, meet, List.length_append, List.length_map]; omega
theorem tries_long {γ : Type} (x : List γ) (l : γ → List (Slot K)) (v : γ → Bytes) : ∀ e ∈ x.flatMap fun y => tries (l y) (v y), e.long = true := fun e h => by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
theorem meets_long {γ : Type} (x : List γ) (l l' : γ → List (Slot K)) : ∀ e ∈ x.flatMap fun y => meets (l y) (l' y), e.long = true := fun e h => by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 h <;> rfl
theorem w_sask {q x} {f : Big → NP K α} (h : c (.inl q) ≤ x) (hf : ∀ b, W c P (f b) m) : W c P (sask q f) (x + m) :=
  W.ask h fun y => by cases y; exact hf _; exact W.fail
theorem w_kask {q x} {f : OA K → NP K α} (h : c (.inr q) ≤ x) (hf : ∀ b, W c P (f b) m) : W c P (kask q f) (x + m) :=
  W.ask h fun y => by cases y; exact W.fail; exact hf _
variable (C : Cost c on M a sh t u)
include C
theorem w_show {j} {f : Big → NP K α} (hf : ∀ b, W c P (f b) m) : W c P (sask (.show j) f) m := W.mono (w_sask (C.shw j) hf) (by omega)
theorem w_draw {b j} {f : Big → NP K α} (hf : ∀ b, W c P (f b) m) : W c P (sask (.draw b j) f) m := W.mono (w_sask (C.draw b j) hf) (by omega)
theorem w_mark (h : Sz s k) (hM : on → k ≤ M) {kd v} {f : NSt K → NP K α} (hf : W c P (f { s with ks := (kd, v) :: s.ks }) m) :
    W c P (mark s kd v f) (4 * a + m) := by
  have n := h.names
  refine W.mono (w_sask (C.long _ _ 2 (tries_long _ _ fun _ => v) fun o => ?_) fun _ =>
    w_sask (C.long _ _ 2 (tries_long _ _ fun _ => v) fun o => ?_) fun _ => hf) (by omega)
  · have := flat_len (s.cold kd) (fun n => tries (s.parts n) v) 2 fun _ => tries_len (parts_len _) _
    have : (s.cold kd).length ≤ s.names.length := List.length_filter_le ..
    have := hM o; omega
  · have := flat_len s.names (fun n => tries (NSt.iparts n) v) 2 fun _ => tries_len (iparts_len _) _
    have := hM o; omega
theorem w_born (h : Sz s k) (hM : on → k ≤ M) {n} {f : NSt K → NP K α} (hf : W c P (f s) m) : W c P (born s n f) (16 * a + m) := by
  have := h.names; have := h.ks; have := h.lab
  refine W.mono (w_sask (C.long _ _ 10 (fun e y => (List.mem_append.1 y).elim (tries_long _ _ _ e) (meets_long _ _ _ e)) fun o => ?_) fun _ =>
    w_sask (C.long _ _ 6 (fun e y => (List.mem_append.1 y).elim (tries_long _ _ _ e) (meets_long _ _ _ e)) fun o => ?_) fun _ => hf) (by omega)
  · have := flat_len s.ks (fun e => tries (s.parts n) e.2) 2 fun _ => tries_len (parts_len _) _
    have := flat_len (s.names ++ s.lab.map (·.1)) (fun m => meets (s.parts n) (s.parts m)) 4 fun _ => meets_len (parts_len _) (parts_len _)
    have := hM o
    simp only [List.length_append, List.length_map] at *; omega
  · have := flat_len s.ks (fun e => tries (NSt.iparts n) e.2) 2 fun _ => tries_len (iparts_len _) _
    have := flat_len s.names (fun m => meets (NSt.iparts n) (NSt.iparts m)) 4 fun _ => meets_len (iparts_len _) (iparts_len _)
    have := hM o
    simp only [List.length_append] at *; omega
variable {f : NSt K → Big → NP K α} {halt : NP K α}
theorem w_plain (h : Sz s (k + 1)) (ha : s.apart.length ≤ k) (hM : on → k ≤ M) {d} (hf : ∀ s' x, Sz s' (k + 1) → W c P (f s' x) m) :
    W c P (plainN s d f) (a + m) := by
  unfold plainN; split
  · refine w_draw C fun _ => W.mono (w_sask (C.long _ _ 1 (fun e y => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 y; rfl) fun o => ?_) fun _ =>
      w_show C fun _ => hf _ _ { h with apart := Nat.succ_le_succ ha }) (by omega)
    have := hM o; rw [List.length_map]; omega
  · exact W.mono (w_show C fun _ => hf _ _ h) (by omega)
theorem w_whole {n d} {f : Big → NP K α} (hf : ∀ x, W c P (f x) m) : W c P (wholeN s n d f) m := by
  unfold wholeN; split
  · exact w_show C fun _ => hf _
  · refine w_show C fun _ => ?_
    split
    · exact w_show C fun _ => hf _
    · exact hf _
theorem w_call (h : Sz s k) (hM : on → k ≤ M) (hh : W c P halt 0) {d} (hf : ∀ s' x, Sz s' (k + 1) → W c P (f s' x) m) :
    W c P (callN halt s d f) (5 * a + t + m) := by
  have h' := h.up (Nat.le_succ k)
  have p : ∀ d, W c P (plainN s d f) (a + m) := fun _ => w_plain C h' h.apart hM hf
  unfold callN; split
  · exact W.mono (p _) (by omega)
  · split
    · split
      · exact W.mono (w_whole C fun _ => hf _ _ h') (by omega)
      · refine W.mono (w_mark (m := a + m) C h hM ?_) (by omega)
        refine w_plain (k := k) C ?_ ?_ hM hf
        · exact ⟨h'.names, Nat.succ_le_succ h.ks, h'.apart, h.nd, h.sub⟩
        · exact h.apart
    · split
      · refine W.mono (w_kask (m := a + m) (C.kem _) fun y => ?_) (by simp only [OQ.isTest, OQ.isUse]; omega)
        split
        · exact p _
        · exact hh.mono (by omega)
      · exact W.mono (w_show C fun _ => hf _ _ h') (by omega)
    · exact W.mono (p _) (by omega)
theorem w_at (h : Sz s k) (hM : on → k ≤ M) (hh : W c P halt 0) {x d} (hf : ∀ s' x, Sz s' (k + 1) → W c P (f s' x) m) :
    W c P (atN halt s x d f) (5 * a + t + m) := by
  unfold atN; split
  · exact w_call C h hM hh hf
  · exact W.mono (w_show C fun _ => hf _ _ (h.up (Nat.le_succ k))) (by omega)
theorem w_half (h : Sz s k) (hM : on → k ≤ M) (hh : W c P halt 0) {x d} {f : NSt K → Bytes → NP K α}
    (hf : ∀ s' x, Sz s' (k + 1) → W c P (f s' x) m) : W c P (halfN halt s x d f) (5 * a + t + m) := by
  unfold halfN; split
  · exact W.mono (w_draw C fun _ => hf _ _ { h.up (Nat.le_succ k) with }) (by omega)
  · exact w_call C h hM hh fun _ _ => hf _ _
theorem w_tags (hh : W c P halt 0) {th i w} (l : List (Id × Nat)) : ∀ {s : NSt K} {k} {f : NSt K → List Bytes → NP K α}, Sz s k →
    (on → k + l.length ≤ M) → (∀ s' x, Sz s' (k + l.length) → W c P (f s' x) m) → W c P (tagsN halt th i w l s f) (l.length * (16 * a + t) + m) := by
  induction l with
  | nil => exact fun h _ hf => W.mono (hf _ _ h) (by omega)
  | cons x l ih =>
    intro s k f h hM hf
    rw [List.length_cons] at *
    exact W.mono (w_at C h (fun o => by have := hM o; omega) hh fun s' y z => ih z (fun o => by have := hM o; omega)
      fun _ _ g => hf _ _ (g.up (by omega))) (by rw [Nat.add_mul l.length]; omega)
theorem w_all (l : List (Slot K)) : ∀ {f : Bytes → NP K α}, (∀ x, W c P (f x) m) → W c P (showAll l f) m := by
  induction l with
  | nil => exact fun hf => hf _
  | cons j l ih => exact fun hf => w_show C fun _ => ih fun _ => hf _
theorem w_label {f : NSt K → NP K α} (hf : ∀ s', Sz s' k → W c P (f s') m) (l : List (KN K)) : ∀ {s : NSt K}, Sz s k →
    (∀ n ∈ l, n ∈ s.names ++ s.corrupted.map .hedge) → W c P (labelAll l s f) m := by
  induction l with
  | nil => exact fun h _ => hf _ h
  | cons n l ih =>
    intro s h hl
    have r := fun x y => hl x (List.mem_cons_of_mem _ y)
    unfold labelAll; split
    · rename_i g
      refine w_all C _ fun v => ?_
      split
      · exact W.fail
      · exact ih { h with
          nd := List.nodup_cons.2 ⟨fun y => by obtain ⟨e, z, rfl⟩ := List.mem_map.1 y; exact J.look_of_mem z g.2, h.nd⟩
          sub := fun x y => (List.mem_cons.1 y).elim (fun z => z ▸ hl n List.mem_cons_self) (h.sub x) } r
    · exact ih h r

end E2E.AK.Ct
