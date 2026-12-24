import RimeEarned.Statement.Credit
import RimeCapped.Proof.Counts.Game
import Common.Tools.Same
/-! # Two hosts that give equal answers until a bad state, and the counting lemma -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Relation Common RimeCapped.Counts
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem map_congr_leaves {p : Prog Q R α} {f g : α → β} (h : Leaves (fun a => f a = g a) p) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem below_of_leaves {p p' : Prog Q R Prop} (h : Leaves (fun a => ¬ a) p) : p.Below p' := fun _ _ s =>
  ((mean_ind_eq_zero ..).2 fun r hr => lawWith_leaves h s r hr).trans_le zero_le
theorem below_right {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R Prop} (e : ∀ a, P a → (f a).Below (f' a)) :
    (p >>= f).Below (p >>= f') := fun σ g s => by
  simp only [mean_lawWith_seq]; exact mean_mono _ fun r hr => e r.1 (lawWith_leaves h s r hr) σ g r.2

/-- The host h is read through abs as the host h', on states of the invariant, until a step that surely ends in a bad state, from which no run wins. -/
theorem serve_until {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (abs : σ → τ) {Inv Bad : σ → Prop}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (stay : ∀ x s, Inv s → Bad s → Leaves (fun r => Bad r.2) (h x s))
    (step : ∀ x s, Inv s → ¬ Bad s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s) ∨ Leaves (fun r => Bad r.2) (h x s))
    {fin : α × σ → Prog Q' R' Prop} {fin' : α × τ → Prog Q' R' Prop} (lost : ∀ a s, Bad s → Leaves (fun b => ¬ b) (fin (a, s)))
    (last : ∀ a s, (fin (a, s)).Below (fin' (a, abs s))) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (p.serve h s >>= fin).Below (p.serve h' (abs s) >>= fin') := by
  have dead (p : Prog Q R α) {s : σ} (b : Inv s ∧ Bad s) : Leaves (fun b => ¬ b) (p.serve h s >>= fin) :=
    leaves_bind (leaves_mono (leaves_serve (I := fun s => Inv s ∧ Bad s) (fun x s b => leaves_and (keep x s b.1) (stay x s b.1 b.2)) p b)
      fun r hr => lost r.1 r.2 hr.2)
  induction p using Prog.induction_do generalizing s with
  | hp a => exact last a s
  | hs β l k ih => simpa only [serve_seq, serve_sample, bind_map_left, bind_assoc] using Prog.Below.right (sample l) fun b => ih b hs
  | hc x k ih =>
    by_cases b : Bad s
    · exact below_of_leaves (dead _ ⟨hs, b⟩)
    simp only [serve_seq, serve_call, bind_assoc]
    rcases step x s hs b with e | e
    · rw [← e, bind_map_left]
      exact below_right (keep x s hs) fun r hr => ih r.1 hr
    · exact below_of_leaves (leaves_bind (leaves_mono (leaves_and (keep x s hs) e) fun r hr => dead _ hr))

theorem below_serve {p p' : Prog Q R Prop} (h : p.Below p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (Prod.fst <$> p.serve k s).Below (Prod.fst <$> p'.serve k s) := fun τ g t => by
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact h _ _ _
/-- From programs over two families of oracles to chances. -/
theorem pr_aside_le {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p p' : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop} (h : p.Below p') :
    Pr (aside ν p) ≤ Pr (aside ν p') := by
  rw [← World.rom_pr, ← World.rom_pr]
  exact (below_serve h _ _).pr _

/-- The result of p is true at most as often as that of p', but for e. -/
def Under₂ (e : ENNReal) (p p' : Prog Q R Prop) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
  mean (lawWith h p s) (fun r => ind r.1) ≤ e + mean (lawWith h p' s) fun r => ind r.1
theorem Under₂.serve {e} {p p' : Prog Q R Prop} (h : Under₂ e p p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Under₂ e (Prod.fst <$> p.serve k s) (Prod.fst <$> p'.serve k s) := fun τ g t => by
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact h _ _ _
theorem Under₂.pr {e} (he : e ≠ ⊤) {p p' : Prog Q R Prop} (h : Under₂ e p p') (E : Env Q R) : E.Pr p ≤ e.toReal + E.Pr p' := by
  simp only [Env.pr_eq_mean]
  refine toReal_le_add he (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) ?_
  rw [← mean_const E.start e, ← mean_add]
  exact mean_mono _ fun s _ => h _ E.answer s
theorem pr_aside_le_add {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p p' : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop} {e} (he : e ≠ ⊤)
    (h : Under₂ e p p') : Pr (aside ν p) ≤ e.toReal + Pr (aside ν p') := by
  rw [← World.rom_pr, ← World.rom_pr]
  exact (h.serve _ _).pr he _

/-! ## A list of steps, one after another -/
section Lists
variable {g : α → StateT σ (Prog Q R) β} {P : List α → σ → Prop}
theorem bind_congr_leaves {T : α → Prop} {p : Prog Q R α} (h : Leaves T p) {f f' : α → Prog Q R β} (e : ∀ a, T a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem mapM_leaves (next : ∀ j js s, P (j :: js) s → Leaves (fun r => P js r.2) (g j s)) :
    ∀ js s, P js s → Leaves (fun r => P [] r.2) ((js.mapM g).run s)
  | [], _, h => h
  | j :: js, s, h => by
    simp only [List.mapM_cons, StateT.run_bind]
    exact leaves_bind (leaves_mono (next j js s h) fun r hr => leaves_bind (leaves_mono (mapM_leaves next js r.2 hr) fun _ h => h))
theorem mapM_option {x : α → StateT σ (OptionT (Prog Q R)) β} (next : ∀ j js s, P (j :: js) s → Leaves (fun r => P js r.2) (g j s))
    (e : ∀ j js s, P (j :: js) s → (x j s).run = some <$> g j s) : ∀ js s, P js s → ((js.mapM x).run s).run = some <$> (js.mapM g).run s
  | [], _, _ => rfl
  | j :: js, s, h => by
    simp only [List.mapM_cons, StateT.run_bind, OptionT.run_bind, Option.elimM, map_bind]
    rw [show ((x j).run s).run = _ from e j js s h, bind_map_left]
    refine bind_congr_leaves (next j js s h) fun r hr => ?_
    simp only [Option.elim_some, mapM_option next e js r.2 hr, bind_map_left]
    rfl
theorem mapM_serve {k : α → Prog Q' R' (Option β)} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (next : ∀ j js s, P (j :: js) s → Leaves (fun r => P js r.2) (g j s))
    (e : ∀ j js s, P (j :: js) s → (k j).serve h s = (fun r => (some r.1, r.2)) <$> g j s) :
    ∀ js s, P js s → (js.mapM k).serve h s = (fun r => (r.1.map some, r.2)) <$> (js.mapM g).run s
  | [], _, _ => rfl
  | j :: js, s, hp => by
    simp only [List.mapM_cons, StateT.run_bind, serve_seq, map_bind, e j js s hp, bind_map_left]
    refine bind_congr_leaves (next j js s hp) fun r hr => ?_
    simp only [mapM_serve next e js r.2 hr, bind_map_left]
    rfl
theorem lift_map (p : Prog Q R α) (f : α → β) : (liftM p >>= fun a => pure (f a) : OptionT (Prog Q R) β).run = (fun a => some (f a)) <$> p :=
  (bind_assoc p (fun a => pure (some a)) _).trans (bind_pure_comp (fun a => some (f a)) p)
theorem reduce_some (l : List α) : (l.map some).reduceOption = l := by simp [List.reduceOption, List.filterMap_map]
end Lists

/-! ## Calls of a served program -/
section Calls
variable {o : Q → Bool} {o' : Q' → Bool}
theorem law_mono {p : Prog Q R α} : ∀ {m n}, Law.Calls o p m → m ≤ n → Law.Calls o p n := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw l k ih => exact fun h e b hb => ih b (h b hb) e
  | ask x k ih => exact fun h e => ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem law_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact law_mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x _ => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem law_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ} (hh : ∀ x s, (h x s).Calls o' (k * (o x).toNat)) {p : Prog Q R α} :
    ∀ {m}, Law.Calls o p m → ∀ s, Law.Calls o' (Prod.fst <$> p.serve h s) (k * m) := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ => trivial
  | hs β l f ih => exact fun c s b hb => ih b (c b hb) s
  | hc x f ih =>
    intro m c s
    simp only [serve_seq, serve_call, map_bind]
    refine law_mono (law_bind (hh x s) fun r => ih r.1 (c.2 r.1) r.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' c.1]
theorem calls_mapM {f : α → Prog Q R β} {k : ℕ} (h : ∀ x, (f x).Calls o k) : ∀ l : List α, (l.mapM f).Calls o (k * l.length)
  | [] => trivial
  | x :: l => by
    rw [List.mapM_cons]
    exact (h x).bind_le (fun _ => (calls_mapM h l).bind fun _ => Prog.Calls.pure _ 0) (by rw [List.length_cons, Nat.mul_succ]; omega)
end Calls

/-! ## A count that rises at marked calls alone -/
/-- The value stays, or the call is marked and the value rises by k. -/
def Rise (z : Bool) (k x y : ℕ) : Prop := y = x ∨ (z ∧ y = x + k)
theorem Rise.le {z k x y} (h : Rise z k x y) : x ≤ y := by rcases h with h | h <;> omega
theorem rises {o : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} {μ : σ → ℕ} {k n : ℕ}
    (step : ∀ x s, I s → Leaves (fun r => I r.2 ∧ Rise (o x) k (μ s) (μ r.2)) (h x s)) {p : Prog Q R α} (c : Law.Calls o p n) {s : σ} (hs : I s) (z : μ s = 0)
    (g : (y : Q') → τ → PMF (R' y × τ)) (t : τ) : ∀ r ∈ (lawWith g (p.serve h s) t).support, μ r.1.2 ≤ k * n := by
  intro r hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨m, -, e⟩ := lawWith_inv_calls (Inv := fun m (u : σ × τ) => I u.1 ∧ μ u.1 + k * m ≤ k * n) (fun x u m l i w hw => by
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨a, b⟩ := lawWith_leaves (step x u.1 i.1) _ v hv
    refine ⟨a, le_trans ?_ i.2⟩
    rcases b with b | ⟨b, b'⟩
    · exact add_le_add b.le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    · rw [b, Bool.toNat_true] at l ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
      dsimp only; rw [b', Nat.add_sub_cancel, Nat.mul_succ]; omega) c (s := (s, t)) ⟨hs, by simp [z]⟩ y hy
  exact le_self_add.trans e

/-! ## Sums over any finite set of callers -/
/-- The value x and the values of f on each finite set sum to at most y. -/
def Under {ι : Type} (x : ℕ) (f : ι → ℕ) (y : ℕ) : Prop := ∀ F : Finset ι, x + ∑ u ∈ F, f u ≤ y
namespace Under
variable {ι : Type} {x x' y y' : ℕ} {f g : ι → ℕ}
theorem le (h : Under x f y) : x ≤ y := by simpa using h ∅
theorem one (h : Under x f y) (u : ι) : x + f u ≤ y := by simpa using h {u}
theorem mono (h : Under x f y) (e : ∀ u, g u ≤ f u) : Under x g y := fun F => (Nat.add_le_add_left (sum_le_sum fun u _ => e u) _).trans (h F)
/-- One value changes. -/
theorem change (h : Under x f y) (u : ι) (e : ∀ v ≠ u, g v ≤ f v) (l : x' + g u + y ≤ x + f u + y') : Under x' g y' := fun F => by
  have a := h (insert u F)
  rw [← add_sum_erase _ _ (mem_insert_self u F), erase_insert_eq_erase] at a
  have b : ∑ v ∈ F, g v ≤ g u + ∑ v ∈ F.erase u, f v := by
    refine le_trans (sum_le_sum_of_subset (subset_insert u F)) ?_
    rw [← add_sum_erase _ _ (mem_insert_self u F), erase_insert_eq_erase]
    exact Nat.add_le_add_left (sum_le_sum fun v hv => e v (ne_of_mem_erase hv)) _
  omega
theorem update (h : Under x f y) (u : ι) {z : ℕ} (l : x' + z + y ≤ x + f u + y') : Under x' (update f u z) y' :=
  h.change u (fun v hv => (update_of_ne hv ..).le) (by rwa [update_self])
end Under

theorem counting : Counting := by
  intro Key U K pr w hw k
  have inv : Under (pr.D * w.res k) (fun u => w.credit (k, u)) (w.att k + w.copies k * pr.C) := by
    induction hw with
    | refl => intro F; simp
    | tail _ s ih =>
      cases s with
      | «open» k' u =>
        by_cases e : k = k'
        · subst e
          refine ih.change u (fun v hv => (update_of_ne (by simpa using hv) ..).le) ?_
          simp only [update_self]; omega
        · simpa [update_of_ne e, e] using ih
      | respond k' u n hn =>
        by_cases e : k = k'
        · subst e
          refine ih.change u (fun v hv => (update_of_ne (by simpa using hv) ..).le) ?_
          simp only [update_self, Nat.mul_add, Nat.mul_comm pr.D n]; omega
        · simpa [update_of_ne e, e] using ih
      | lose k' u => exact ih.mono fun v => by dsimp only; rw [update_apply]; split_ifs <;> simp
      | copy k' u v hv =>
        by_cases e : k = k'
        · subst e
          refine ih.change u (fun v hv => (update_of_ne (by simpa using hv) ..).le) ?_
          simp only [update_self, Nat.add_mul]; omega
        · simpa [update_of_ne e, e] using ih
  refine ⟨inv.le, fun Qa hD c a => (Nat.le_div_iff_mul_le hD).2 ?_⟩
  have := inv.le
  rw [c] at this; rw [Nat.mul_comm]; omega
end RimeEarned
