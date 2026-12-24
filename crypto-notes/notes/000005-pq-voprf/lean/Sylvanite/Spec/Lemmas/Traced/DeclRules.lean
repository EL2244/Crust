import Sylvanite.Spec.Traced.DeclRules
/-!
Closure of `Good` traces under trace constructors; rules for `D`, `Dec.loop` and `Same` tying a declassifier's output
to the public values of a successful run's trace.
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

namespace Good
variable {α β : Type} {q q' : Bool} {n n' : ℕ} {t s : Trace}

theorem depth_le (h : Good q n t) : depth t ≤ n := by
  simpa [depth] using h.1 0 [] n (by simp) (by simp [depthFrom])
theorem quiet (h : Good true n t) : pubs t = [] := h.2 rfl
theorem mono (hq : (!q' || q) = true) (hn : Nat.ble n n' = true) (h : Good q n t) : Good q' n' t :=
  ⟨fun c s m hc => h.1 c s m (by have := Nat.le_of_ble_eq_true hn; omega),
    fun e => h.2 (by simpa [e] using hq)⟩
theorem nil : Good true 0 [] := ⟨fun _ _ _ _ h => h, fun _ => rfl⟩
theorem append (h : Good q n t) (h' : Good q n s) : Good q n (t ++ s) :=
  ⟨fun c r m hc hr => by rw [List.append_assoc]; exact h.1 c _ m hc (h'.1 c r m hc hr),
    fun e => by simp [h.2 e, h'.2 e]⟩
theorem cons (e : Ev) (he : e.plain = true) (h : Good q n t) : Good q n (e :: t) := by
  cases e <;> first | exact h | cases he
theorem pub (v) : Good false 0 [.pub v] := ⟨fun _ _ _ _ h => h, nofun⟩
theorem pre (h : Good q n t) (h' : Good q n s) : Good q n (Tr.pre t s) := h.append h'
theorem arm (i : ℕ) (h : Good q n t) : Good q n (Tr.arm i t) := h
theorem call (h : Good q n t) : Good q (n + 1) (Tr.call t) := by
  refine ⟨fun c s m hc hs => ?_, fun e => by simpa [Tr.call, pubs] using h.2 e⟩
  have := h.1 (c + 1) (.ret :: s) m (by omega) (by simp [depthFrom, hs]; omega)
  simp only [Tr.call, List.cons_append, List.append_assoc, List.nil_append, depthFrom]
  omega
theorem nil' : Good q n [] := nil.mono (by simp) (by simp)
theorem after (m : Result α) {u : α → Trace} (h : ∀ a, Good q n (u a)) : Good q n (Tr.after m u) := by
  unfold Tr.after; split
  · exact h _
  · exact nil'
theorem seq (m : Result α) {u : α → Trace} (h : Good q n t) (h' : ∀ a, Good q n (u a)) :
    Good q n (Tr.seq t m u) := h.append (after m h')
theorem ite (c : Prop) [Decidable c] (h : Good q n t) (h' : Good q n s) : Good q n (ite c t s) := by
  split <;> assumption
theorem flatMap {f : α → Trace} (l : List α) (h : ∀ a, Good q n (f a)) : Good q n (l.flatMap f) := by
  induction l with
  | nil => exact nil'
  | cons a l ih => exact (h a).append ih
theorem ops (k : ℕ) : Good true 0 (Prim.ops k) := by
  induction k with
  | zero => exact nil
  | succ k ih => exact ih
theorem loop (body : α → Result (ControlFlow α β)) {bt : α → Trace} (x : α) (h : ∀ a, Good q n (bt a)) :
    Good q n (Tr.loop body bt x) := by
  unfold Tr.loop Tr.after; split
  · rename_i t ht
    obtain ⟨xs, hx⟩ := Iter.of_ok (Result.match.isOk.1 ht)
    suffices ∀ s : α × Trace, ∀ xs t, Iter _ s xs t → Good q n s.2 → Good q n t from this _ _ _ hx nil'
    intro s xs t hx
    induction hx with
    | done e =>
      obtain ⟨r, -, e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      exact fun g => g.append (h _)
    | cont e _ ih =>
      obtain ⟨r, -, e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      exact fun g => ih (g.append (h _))
  · exact nil'
end Good

def D {α : Type} (acc : Pubs) (m : Result α) (t : Trace) (dm : Result Pubs) : Prop :=
  ∀ a, m = ok a → dm = ok (acc ++ pubs t)

/-- What the bodies `db` declassify at the states that the loop visits. -/
def Dec.loop {α β : Type} (body : α → Result (ControlFlow α β)) (db : α → Result Pubs) (x : α) :
    Result Pubs :=
  Std.loop (fun s : α × Pubs => db s.1 >>= fun d => body s.1 >>= fun
    | .cont y => ok (.cont (y, s.2 ++ d))
    | .done _ => ok (.done (s.2 ++ d))) (x, [])

/-- `rest x` is what the loop still declassifies from state `x`. -/
theorem Dec.loop_spec {α β : Type} (measure : α → ℕ) (inv : α → Prop) (rest : α → Pubs)
    (body : α → Result (ControlFlow α β)) (db : α → Result Pubs) (x : α)
    (h : ∀ x, inv x → db x ⦃ d => body x ⦃ r => match r with
      | .done _ => rest x = d
      | .cont y => inv y ∧ measure y < measure x ∧ rest x = d ++ rest y ⦄ ⦄)
    (hx : inv x) : Dec.loop body db x ⦃ d => d = rest x ⦄ := by
  refine Std.loop.spec_decr_nat (fun s => measure s.1) (fun s => inv s.1 ∧ s.2 ++ rest s.1 = rest x) _ _ _
    ?_ ⟨hx, rfl⟩
  rintro ⟨y, acc⟩ ⟨hy, e⟩
  obtain ⟨d, hd, hb⟩ := WP.spec_imp_exists (h y hy)
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists hb
  simp only [hd, hr, bind_tc_ok]
  cases r with
  | done z => exact (WP.spec_ok _).2 (by rw [← e, hp])
  | cont z => exact (WP.spec_ok _).2 ⟨⟨hp.1, by rw [← e, hp.2.2, List.append_assoc]⟩, hp.2.1⟩

/-- What `m` declassifies is the function `f` of its result. -/
def Same {α : Type} (f : α → Pubs) (m : Result α) (dm : Result Pubs) : Prop :=
  ∀ a, m = ok a → dm = ok (f a)

theorem Same.bind {α β : Type} {f : β → Pubs} {m : Result α} {k dk} (h : ∀ a, Same f (k a) (dk a)) :
    Same f (m >>= k) (m >>= dk) := fun b e => by
  obtain ⟨a, rfl, e1⟩ := bind_eq_ok e
  simpa using h a b e1

theorem Same.spec {α : Type} {f : α → Pubs} {m : Result α} {dm} {P : α → Prop} (h : Same f m dm) (hm : m ⦃ a => P a ⦄) :
    dm ⦃ d => ∃ a, P a ∧ d = f a ⦄ := by
  obtain ⟨a, h1, h2⟩ := WP.spec_imp_exists hm
  rw [h a h1]; exact (WP.spec_ok _).2 ⟨a, h2, rfl⟩

namespace D
variable {α β : Type} {acc v : Pubs} {n : ℕ} {m : Result α} {t : Trace} {dm : Result Pubs}
  {k : α → Result β} {u : α → Trace}

theorem run (h : D [] m t dm) {a} (hm : m = ok a) : dm = ok (pubs t) := h a hm

/-- The form in which the result is used. -/
theorem pubs_eq (h : D [] m t dm) {a} (hm : m = ok a) {l} (hd : dm ⦃ d => d = l ⦄) : pubs t = l := by
  obtain ⟨d, h1, h2⟩ := WP.spec_imp_exists hd
  exact (Result.ok_injective ((h.run hm).symm.trans h1)).trans h2

theorem leaf (m : Result α) (h : pubs t = v) : D acc m t (ok (acc ++ v)) := fun _ _ => by rw [h]
theorem quiet (m : Result α) (h : Good true n t) : D acc m t (ok acc) :=
  fun _ _ => by rw [h.quiet, List.append_nil]
theorem tail (h : D [] m t dm) : D acc m t (dm >>= fun d => ok (acc ++ d)) := fun a e => by
  rw [h.run e]; simp
theorem bindP {dk : α → Result Pubs} (h : pubs t = v) (hk : ∀ a, D (acc ++ v) (k a) (u a) (dk a)) :
    D acc (m >>= k) (Tr.seq t m u) (m >>= dk) := fun b e => by
  obtain ⟨a, rfl, e1⟩ := bind_eq_ok e
  simp [hk a b e1, Tr.seq, h]
theorem bind {dk : α → Result Pubs} (h : Good true n t) (hk : ∀ a, D acc (k a) (u a) (dk a)) :
    D acc (m >>= k) (Tr.seq t m u) (m >>= dk) :=
  bindP h.quiet (by simpa using hk)
theorem bindD {dk : Pubs → α → Result Pubs} (h : D [] m t dm)
    (hk : ∀ d a, D (acc ++ d) (k a) (u a) (dk d a)) :
    D acc (m >>= k) (Tr.seq t m u) (dm >>= fun d => m >>= dk d) := fun b e => by
  obtain ⟨a, ha, -⟩ := bind_eq_ok e
  rw [h.run ha, bind_tc_ok]
  exact bindP rfl (hk _) b e
theorem bindQ (k : α → Result β) (h : D acc m t dm) (hk : ∀ a, Good true n (u a)) :
    D acc (m >>= k) (Tr.seq t m u) dm := fun b e => by
  obtain ⟨a, rfl, -⟩ := bind_eq_ok e
  rw [h a rfl]; simp [Tr.seq, (hk a).quiet]
theorem pre {p} (hp : Good true n p) (h : D acc m t dm) : D acc m (Tr.pre p t) dm := fun a e => by
  rw [h a e]; simp [Tr.pre, hp.quiet]
theorem arm (i : ℕ) (h : D acc m t dm) : D acc m (Tr.arm i t) dm := h
theorem call (h : D acc m t dm) : D acc m (Tr.call t) dm := fun a e => by
  rw [h a e]; simp [Tr.call, pubs]
theorem ite (c : Prop) [Decidable c] {m' t' dm'} (h : D acc m t dm) (h' : D acc m' t' dm') :
    D acc (ite c m m') (ite c t t') (ite c dm dm') := by
  split <;> assumption
theorem loop {body : α → Result (ControlFlow α β)} {bt : α → Trace} {db : α → Result Pubs} (x : α)
    (h : ∀ a, D [] (body a) (bt a) (db a)) :
    D [] (loop body x) (Tr.loop body bt x) (Dec.loop body db x) := fun y e => by
  obtain ⟨xs, hx⟩ := Iter.of_ok e
  rw [hx.tr]
  unfold Dec.loop
  generalize ([] : Pubs) = acc
  clear e
  induction hx generalizing acc with
  | done hb => rw [Std.loop.eq_def]; simp [(h _).run hb, hb]
  | cont hb _ ih => rw [Std.loop.eq_def]; simp [(h _).run hb, hb, ih]
end D

end Sylvanite.Leak
