import LargeTables.Proof.Wire.Honest.Messages
import Common.LowBits.Proof.Prog

/-! # Honest runs on messages: the moves after the stock, one by one -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open Common.LowBits (fixed_bind fixed_map fixed_sample fixed_call)
open MoulinTables (Name Item Sums Plus lookUp)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Late act_late enter enter_apply)
variable {p : Profile} {R : Rings p} {α : Type}

abbrev Shifts (p : Profile) := p.Toss × Listing p × ℕ → Option Plus
def Grows (T U : Shifts p) : Prop := ∀ x y, T x = some y → U x = some y
def Agrees (G : Guide p) (T : Shifts p) : Prop := ∀ x y, T x = some y → G x = y
theorem Agrees.back {G : Guide p} {T U : Shifts p} (h : Agrees G U) (g : Grows T U) : Agrees G T := fun x y e => h x y (g x y e)
/-- The hash, H₊ and the fixed answers. -/
def calm (H : Bytes → Out) : (z : Bytes ⊕ Ask p) → Shifts p → PMF (Two (fun _ => Out) Ask.Reply z × Shifts p)
  | .inl z, T => pure (H z, T)
  | .inr (.plus κ l i), T => lookUp T (κ, l, i)
  | .inr z, T => pure (blank z, T)
theorem mem_lookUp {T : Shifts p} {x r} : r ∈ (lookUp T x).support ↔ (∀ y, T x = some y → r.1 = y) ∧ r.2 = enter T x r.1 := by
  rw [lookUp]
  cases e : T x with
  | none =>
    refine (PMF.mem_support_map_iff _ _ _).trans ⟨?_, fun h => ⟨r.1, PMF.mem_support_uniformOfFintype _, Prod.ext rfl h.2.symm⟩⟩
    rintro ⟨y, -, rfl⟩; exact ⟨nofun, rfl⟩
  | some y =>
    have u : enter T x y = T := funext fun z => by rw [enter_apply]; split <;> simp [*]
    refine (PMF.mem_support_pure_iff _ _).trans ⟨?_, fun h => Prod.ext (h.1 y rfl) (by rw [h.2, h.1 y rfl, u])⟩
    rintro rfl; exact ⟨fun _ h => Option.some.inj h, u.symm⟩
theorem grows_lookUp {T : Shifts p} {x r} (h : r ∈ (lookUp T x).support) : Grows T r.2 := fun z y e => by
  obtain ⟨a, b⟩ := mem_lookUp.1 h
  rw [b, enter_apply]
  split_ifs with c
  · subst c; rw [a y e]
  · exact e
variable {H : Bytes → Out}
theorem calm_step (z : Bytes ⊕ Ask p) (T : Shifts p) : (∀ r ∈ (calm H z T).support, Grows T r.2) ∧
    ∀ G, Agrees G T → ∃ r ∈ (calm H z T).support, Agrees G r.2 := by
  have same (a) (e : calm H z T = pure (a, T)) : (∀ r ∈ (calm H z T).support, Grows T r.2) ∧ ∀ G, Agrees G T → ∃ r ∈ (calm H z T).support, Agrees G r.2 :=
    ⟨fun r hr => by rw [e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact fun _ _ h => h,
      fun G h => ⟨(a, T), e ▸ (PMF.mem_support_pure_iff _ _).2 rfl, h⟩⟩
  rcases z with z | z
  · exact same _ rfl
  · cases z <;> first | exact same _ rfl | skip
    next κ l i =>
    refine ⟨fun r hr => grows_lookUp hr, fun G h => ⟨(G (κ, l, i), enter T (κ, l, i) (G (κ, l, i))), mem_lookUp.2 ⟨fun y e => h _ y e, rfl⟩, fun z y e => ?_⟩⟩
    by_cases c : z = (κ, l, i)
    · subst c; simpa [enter_apply] using e
    · exact h z y (by simpa [enter_apply, c] using e)
section Runs
variable {X σ : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {P : X → Prop}
theorem run_keeps {K : σ → σ → Prop} (refl : ∀ s, K s s) (trans : ∀ s t u, K s t → K t u → K s u)
    (step : ∀ x s, P x → ∀ r ∈ (h x s).support, K s r.2) {c : Prog X Y α} (hc : Only P c) (s : σ) : ∀ r ∈ (lawWith h c s).support, K s r.2 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact refl _
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact trans _ _ _ (step x s hc.1 z hz) (ih _ (hc.2 _) _ r hr)
theorem run_some {I : σ → Prop} (step : ∀ x s, P x → I s → ∃ r ∈ (h x s).support, I r.2) {c : Prog X Y α} (hc : Only P c) {s : σ} (i : I s) :
    ∃ r ∈ (lawWith h c s).support, I r.2 := by
  induction c generalizing s with
  | ret a => exact ⟨(a, s), mem_lawWith_pure.2 rfl, i⟩
  | draw l k ih =>
    obtain ⟨b, hb⟩ := l.support_nonempty
    obtain ⟨r, hr, j⟩ := ih b (hc b hb) i
    exact ⟨r, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, j⟩
  | ask x k ih =>
    obtain ⟨z, hz, j⟩ := step x s hc.1 i
    obtain ⟨r, hr, j⟩ := ih z.1 (hc.2 _) j
    exact ⟨r, (PMF.mem_support_bind_iff _ _ _).2 ⟨z, hz, hr⟩, j⟩
theorem only_true (c : Prog X Y α) : Only (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
end Runs
theorem calm_grows (c : Code p α) (T : Shifts p) : ∀ r ∈ (lawWith (calm H) c T).support, Grows T r.2 :=
  run_keeps (K := Grows) (fun _ _ _ h => h) (fun _ _ _ a b x y e => b x y (a x y e)) (fun x s _ => (calm_step x s).1) (only_true c) T
theorem calm_some (c : Code p α) {G : Guide p} {T : Shifts p} (h : Agrees G T) : ∃ r ∈ (lawWith (calm H) c T).support, Agrees G r.2 :=
  run_some (I := Agrees G) (fun x s _ => (calm_step x s).2 G) (only_true c) h

theorem fixed_serve {X σ Z : Type} {Y : X → Type} {V : Z → Type} (o : (z : Z) → V z) (k : (x : X) → σ → Prog Z V (Y x × σ)) (c : Prog X Y α) (s : σ) :
    fixed o (c.serve k s) = lawWith (fun x s => fixed o (k x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind o (k x s) _).trans (congrArg (fixed o (k x s)).bind (funext fun r => ih r.1 r.2))
variable {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key}
theorem booked_law (W : Desk R) (x : Call p) : fixed (oracles H g) (W.booked C Q hashed x) =
    (lawWith (calm H) (Book.step C Q x W.book) W.shifts).map fun r => (r.1.1, { W with book := r.1.2, shifts := r.2 }) := by
  rw [Desk.booked, fixed_map, fixed_serve]
  congr 2
  funext z T
  rcases z with z | z
  · rw [fixed_map]; exact PMF.pure_map _ _
  · cases z <;> first | rfl | exact fixed_sample _ _
theorem below_move (x : Move R) (s : Stock R) : below H g C Q C' key (.inr (.move x)) s =
    (fixed (oracles H g) (s.desk.move C Q hashed (exactNoise p.dev · 0) x)).map fun r => (r.1, { s with desk := r.2 }) := fixed_map _ _ _
def Stock.on (s : Stock R) (B : Book p) (T : Shifts p) : Stock R := { s with desk := { s.desk with book := B, shifts := T } }
theorem below_hash (z : Hash R) (s : Stock R) : below H g C Q C' key (.inr (.move (.hash z))) s = PMF.pure (g (.hash z), s) := by
  rw [below_move, Desk.move, fixed_map]
  exact (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)
theorem below_plus (κ l i) (s : Stock R) : below H g C Q C' key (.inr (.move (.late (.plus κ l i)))) s =
    (lawWith (calm H) (Book.step C Q (.plus κ l i) s.desk.book) s.desk.shifts).map fun r => (r.1.1, Stock.on s r.1.2 r.2) := by
  rw [below_move, Desk.move, booked_law]; exact PMF.map_comp _ _ _
theorem below_list (j l) (s : Stock R) : below H g C Q C' key (.inr (.move (.late (.list j l)))) s =
    (lawWith (calm H) (Book.step C Q (.list j l) s.desk.book) s.desk.shifts).map fun r =>
      (r.1.1.map fun _ => ⟨.list l, msgOf g C (s.desk.mine j) j [] (Stock.on s r.1.2 r.2).desk.matrix 0 (.list l)⟩, Stock.on s r.1.2 r.2) := by
  rw [below_move, Desk.move, fixed_bind, booked_law, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | a, B⟩, T⟩
  · exact PMF.pure_map _ _
  · simp only [comp, Option.isSome_some, if_true, fixed_map, send_fixed, PMF.pure_map]; rfl
theorem below_number (j n κ) (s : Stock R) : below H g C Q C' key (.inr (.move (.late (.number j n κ)))) s =
    (lawWith (calm H) (Book.step C Q (.number j n κ) s.desk.book) s.desk.shifts).map fun r =>
      (r.1.1.map fun o => ⟨.number o.1.view, msgOf g C (s.desk.mine j) j o.1.chals (Stock.on s r.1.2 r.2).desk.matrix 0 (.number o.1.view)⟩,
        Stock.on s r.1.2 r.2) := by
  rw [below_move, Desk.move, fixed_bind, booked_law, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | a, B⟩, T⟩
  · exact PMF.pure_map _ _
  · simp only [comp, Option.elim_some, fixed_map, send_fixed, PMF.pure_map]; rfl
theorem below_release (j n D c π) (s : Stock R) : below H g C Q C' key (.inr (.move (.release j n D c π))) s =
    PMF.pure ((s.desk.book.next j n D c).elim (none, s) fun o =>
      if j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1 → holdsOf g C π o.view j ((s.desk.mine j).numbers o.chals o.view) then
        (some ⟨.release o.view, msgOf g C (s.desk.mine j) j o.chals s.desk.matrix 0 (.release o.view)⟩,
          Stock.on s (still C Q s.desk.book (.release j n D c)) s.desk.shifts) else (none, s)) := by
  rw [below_move, Desk.move]
  cases s.desk.book.next j n D c with
  | none => exact PMF.pure_map _ _
  | some o =>
    simp only [Option.elim_some]
    by_cases k : j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1
    · simp only [k, and_self, if_true, fixed_bind, holds_fixed, PMF.pure_bind, true_imp_iff]
      split_ifs
      · simp only [fixed_map, send_fixed, PMF.pure_map]; rfl
      · exact PMF.pure_map _ _
    · simp only [k, if_false, pure_bind, if_true, false_imp_iff, fixed_map, send_fixed, PMF.pure_map]; rfl
theorem below_show (j n i k) (s : Stock R) : below H g C Q C' key (.inr (.move (.show j n i k))) s =
    PMF.pure ((s.desk.shown j n i).elim (False, s) fun v =>
      if k = keyAt g .lock v i j then (True, Stock.on s (s.desk.book.free j n i) s.desk.shifts) else (False, s)) := by
  rw [below_move, Desk.move]
  cases s.desk.shown j n i with
  | none => exact PMF.pure_map _ _
  | some v =>
    simp only [Option.elim_some, fixed_bind]
    show PMF.map _ ((PMF.pure _).bind _) = _
    rw [PMF.pure_bind]
    refine (PMF.pure_map _ _).trans (congrArg _ ?_)
    by_cases c : k = keyAt g .lock v i j
    · rw [if_pos c]; exact congrArg (fun r : Prop × Desk R => (r.1, { s with desk := r.2 })) (if_pos c)
    · rw [if_neg c]; exact congrArg (fun r : Prop × Desk R => (r.1, { s with desk := r.2 })) (if_neg c)

end LargeTables.Wire.Calm
