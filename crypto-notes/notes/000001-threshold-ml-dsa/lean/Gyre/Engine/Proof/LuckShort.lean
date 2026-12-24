import Gyre.Engine.Proof.Run
/-! # No vector of sums is longer than the tape -/
noncomputable section
namespace Gyre.Engine.Luck
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {α β : Type}

def Narrow (n : ℕ) : Circ Fq α → Prop
  | .ret _ => True
  | .ask r k => (gatesOf r).length ≤ n ∧ ∀ o, Narrow n (k o)
def Short (n : ℕ) : Plan Fq → Prop
  | .sum v k => v.length ≤ n ∧ ∀ o, Short n (k o)
  | .coin k => ∀ r, Short n (k r)
  | .echo k | .tell _ k | .lock k => Short n k
  | .show _ _ k => ∀ o, Short n (k o)
  | .ask k => ∀ m, Short n (k m)
  | _ => True
variable {n : ℕ}
theorem Narrow.mono {c : Circ Fq α} {m : ℕ} (h : Narrow n c) (l : n ≤ m) : Narrow m c := by
  induction c with
  | ret a => trivial
  | ask r k ih => exact ⟨h.1.trans l, fun o => ih o (h.2 o)⟩
theorem Narrow.bind {c : Circ Fq α} {f : α → Circ Fq β} (h : Narrow n c) (hf : ∀ a, Narrow n (f a)) : Narrow n (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | ask r k ih => exact ⟨h.1, fun o => ih o (h.2 o)⟩
theorem narrow_opens (m k : ℕ) (g v) (l : m + k ≤ n) : Narrow n (opens m g k v) :=
  ⟨by simpa [gatesOf] using l, fun _ => trivial⟩
theorem narrow_products (l g₀ m xy k v) (h : m * 1536 + k ≤ n) : Narrow n (products l g₀ m xy k v) :=
  (narrow_opens _ _ _ _ h).bind fun _ => trivial
theorem narrow_void (x : Option α) {k : α → Circ Fq (Option β)} (h : ∀ a, Narrow n (k a)) : Narrow n (orVoid x k) := by
  cases x; exacts [trivial, h _]
theorem narrow_rounding (l x u b) : Narrow 137077 (rounding l x u b) := by
  unfold rounding
  iterate 7 refine (narrow_products _ _ _ _ _ _ (by norm_num)).bind fun ⟨_, _⟩ => ?_
  trivial
theorem narrow_step {γ : Type} (m g) (l : m + 0 ≤ n) {x : (ℕ → Fq) → Option α} {k : (ℕ → Fq) → α → Circ Fq (Option γ)}
    (h : ∀ o a, Narrow n (k o a)) : Narrow n (opens m g >>= fun o => orVoid (x o) (k o)) :=
  (narrow_opens _ _ _ _ l).bind fun o => narrow_void _ (h o)
theorem narrow_prepare (A τ) : Narrow 137077 (prepare A τ) := by
  unfold prepare
  dsimp only
  refine narrow_step _ _ (by norm_num) fun _ _ => ?_
  refine narrow_step _ _ (by norm_num) fun _ _ => ?_
  refine narrow_step _ _ (by norm_num) fun _ _ => ?_
  exact (narrow_rounding _ _ _ _).bind fun _ => trivial
theorem narrow_key (κ) : Narrow 5904 (keyPrepare κ) := by
  unfold keyPrepare
  dsimp only
  refine narrow_step _ _ (by norm_num) fun _ _ => ?_
  exact narrow_step _ _ (by norm_num) fun _ _ => trivial
theorem narrow_together (r : ℕ) (cs : List (Circ Fq α)) (h : ∀ c ∈ cs, Narrow n c) :
    Narrow (cs.length * n) (together true r cs) := by
  induction r generalizing cs with
  | zero => trivial
  | succ r ih =>
    unfold together
    dsimp only
    split
    · trivial
    refine ⟨?_, fun o => ?_⟩
    · simp only [gatesOf, if_true, List.map_nil, List.append_nil, List.length_flatMap]
      refine (List.sum_le_card_nsmul _ n fun x hx => ?_).trans (by simp)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      cases c; exacts [Nat.zero_le _, (h _ hc).1]
    · refine (ih _ fun c hc => ?_).mono (by simp)
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
      have := h _ (List.getElem_mem hi)
      revert this
      cases cs[i]; exacts [fun _ => trivial, fun h => h.2 _]
theorem short_bySums {k : α → List (Claim Fq) → Plan Fq} (hk : ∀ a cs, Short n (k a cs)) {c : Circ Fq α} (h : Narrow n c) (cs) :
    Short n (bySums k c cs) := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih => exact ⟨by simpa using h.1, fun o => ih o (h.2 o) _⟩
theorem short_byShows {k : α → Plan Fq} (hk : ∀ a, Short n (k a)) (c : Circ Fq α) (note) : Short n (byShows k c note) := by
  induction c generalizing note with
  | ret a => exact hk a
  | ask r c ih => exact fun o => ih o _
theorem short_fold {a m w l X Y Z k} (ha : (2 * a - 2) * 16 ≤ n) (hk : ∀ r X Y Z, Short n (k r X Y Z)) :
    Short n (fold a m w l X Y Z k) := ⟨by simpa [List.length_flatMap] using ha, fun _ _ => hk _ _ _ _⟩
theorem short_lockIf {k} (hk : Short n k) (o) : Short n (lockIf k o) := by
  by_cases h : endsMeet o
  · rw [lockIf_pos _ h]; exact hk
  · rw [lockIf_neg _ h]; trivial
theorem short_folds (hn : 480 ≤ n) {τ k} (hk : Short n k) (i m w X Y Z) : Short n (folds τ k i m w X Y Z) := by
  have last (X Y Z) : Short n (lastFold τ k X Y Z) := short_fold (by omega) fun r _ _ _ => by
    unfold ends; split; exacts [trivial, short_lockIf hk]
  induction i generalizing m w X Y Z with
  | zero => rw [folds_last _ _ _ _ (.inl rfl)]; exact last X Y Z
  | succ i ih =>
    rcases m with _ | _ | m
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact last X Y Z
    · rw [folds_last _ _ _ _ (.inr (by omega))]; exact last X Y Z
    · rw [folds_succ]; exact short_fold (by omega) fun _ _ _ _ => ih _ _ _ _ _
theorem short_check (hn : 480 ≤ n) {τ cs k} (hk : Short n k) : Short n (check τ cs k) := by
  unfold check; split
  · trivial
  · exact fun _ => short_folds hn hk _ _ _ _ _ _
theorem short_spend (Γ H pk t s1 w i m rs) : Short n (spend Γ H pk t s1 w i m rs) := by
  induction i generalizing m rs with
  | zero => unfold spend; trivial
  | succ i ih =>
    rcases rs with _ | ⟨r, rs⟩
    · unfold spend; cases m <;> trivial
    · cases m <;> unfold spend
      · exact fun _ => ih _ _
      · refine short_byShows (fun _ => ?_) _ _
        split <;> exact ih _ _
theorem short_program (H E s1 τ) (task : Task p) : Short n (program gyre H E n s1 τ task) := by
  unfold program
  cases task <;> refine iteInduction (motive := Short n) (fun h => ?_) fun _ => trivial
  · unfold keygen
    refine short_bySums (fun k _ => short_check (by omega) ?_) ((narrow_key _).mono (by omega)) _
    cases k
    · trivial
    · show Short n (byShows _ _ _)
      apply short_byShows; intro _; trivial
  · unfold sign
    refine short_bySums (fun _ _ => short_check (by omega) (short_spend ..))
      ((narrow_together _ _ (n := 137077) fun c hc => ?_).mono ?_) _
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc; exact narrow_prepare _ _
    · simp only [List.length_map, List.length_range]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans ((Nat.div_mul_le_self _ 137077).trans (Nat.sub_le _ _))
theorem Short.after {c : Plan Fq} (h : Short n c) (e : Event p) : Short n (c.after e).1 := by
  have lock (c' : Plan Fq) (h : Short n c') : Short n ((Plan.echo c').after (.echoed : Event p)).1 := by
    cases c' <;> exact h
  cases c <;> cases e <;> first | exact lock _ (h.2 _) | exact lock _ (h _) | exact lock _ h | trivial
theorem Short.run {c : Plan Fq} (h : Short n c) (V : View p) : Short n (c.run V).1 := by
  unfold Plan.run
  generalize false = b
  induction V generalizing c b with
  | nil => exact h
  | cons e V ih => exact ih (h.after e) _
theorem Short.mono {c : Plan Fq} {m : ℕ} (h : Short n c) (l : n ≤ m) : Short m c := by
  induction c with
  | sum v k ih => exact ⟨h.1.trans l, fun o => ih o (h.2 o)⟩
  | coin k ih | «show» _ _ k ih | ask k ih => exact fun o => ih o (h o)
  | echo k ih | tell _ k ih | lock k ih => exact ih h
  | _ => trivial
theorem short_node (H E) (ω : Coins p) (s sid j V) : Short (p.rows * p.N) (node gyre H E ω s sid j V).1 := by
  unfold node; split
  · exact ((short_program ..).run _).mono (Nat.mul_le_mul (min_le_left _ _)
      ((Nat.sub_le _ _).trans ((card_le_univ _).trans (by simp))))
  · trivial
end Gyre.Engine.Luck
