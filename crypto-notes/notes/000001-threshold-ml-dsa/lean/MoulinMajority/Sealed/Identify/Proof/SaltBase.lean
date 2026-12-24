import MoulinMajority.Sealed.Identify.Proof.BatchPlan
import MoulinMajority.Sealed.Identify.Proof.EndsSame
import MoulinMajority.Sealed.Identify.Proof.FindSplitAll
import MoulinMajority.Sealed.Identify.Proof.FindRowWalkRules
import Common.Hops.Proof.HiddenLate
/-! # Salts as values of a uniform table -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Salt
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Sealed.Identify.Split (Code Walk Trace)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal BigOperators
variable {G : Setup} {V α β τ : Type} {D : Form G V} {n : ℕ}

abbrev Moves (D : Form G V) := Prog (Threshold.Move (layered D)) Threshold.Move.Reply
/-- The side of the cheaters, where salts come from the table s. -/
def tab (B : Cheaters D) (s : Salts n) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ × Asked →
    Moves D (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ × Asked)
  | .inl x, u => .ask x fun y => .ret (y, u)
  | .inr x, u => B.act x u.1 >>= fun y =>
      pure (x.2.salt.elim (y.1, y.2, u.2) fun v => ({ y.1 with salt := s.at v.h.no v.h.rid }, y.2, (v.h.no, v.h.rid) :: u.2))
/-- The code of the coordinator with its log. -/
def code (dec : Reader G) (n : ℕ) (z : Start D) : Code D ((KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Outcome G)) × Held G) :=
  (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
    Coordinator D _).run {}
def out (u : (KeyInfo × (Selector G × List (List (Party G) × Finding G)) × List (Outcome G)) × Held G) : Logged G :=
  (((u.1.1, u.1.2.1.1, u.1.2.1.2, u.2.missed), u.1.2.2), u.2.read)
theorem kept_code (dec : Reader G) (B : Cheaters D) (z : Start D) : B.kept dec n z = (fun u => out u.1) <$> (code dec n z).serve (Sure.cheat B) (B.first z) :=
  Sure.kept_eq B n z
theorem salted_code (dec : Reader G) (B : Cheaters D) (s : Salts n) (z : Start D) :
    B.salted dec n s z = (fun u => (out u.1, u.2.2)) <$> (code dec n z).serve (tab B s) (B.first z, []) := by
  unfold Cheaters.salted
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun u => ?_)
  rcases x with x | x <;> rfl

/-! ## One point of the table -/
def put (s : Salts n) (i : Fin n) (rid v : Dig) : Salts n := update s i (update (s i) rid v)
theorem redraw {H N : Type} [DecidableEq H] [Fintype H] [Fintype N] [Nonempty N] {i : Fintype (H → N)} (h : H) (F : (H → N) → ℝ≥0∞) :
    avg (@unif (H → N) i _) F = avg (unif N) fun v => avg (@unif (H → N) i _) fun f => F (update f h v) := by
  convert Key.avg_redraw h F
theorem avg_put (i : Fin n) (rid : Dig) (F : Salts n → ℝ≥0∞) :
    avg (unif (Salts n)) F = avg (unif Dig) fun v => avg (unif (Salts n)) fun s => F (put s i rid v) := by
  rw [redraw i, redraw rid]
  refine congrArg _ (funext fun v => ?_)
  rw [redraw i fun s => F (put s i rid v)]
  simp only [put, update_self, update_idem]
/-- The values of s₀ at the points of Q, and those of s elsewhere. -/
def mix (Q : Asked) (s₀ s : Salts n) : Salts n := fun i rid => if (i.1, rid) ∈ Q then s₀ i rid else s i rid
theorem mix_nil (s₀ s : Salts n) : mix [] s₀ s = s := by funext i rid; simp [mix]
theorem mix_put {Q : Asked} {i : Fin n} {rid : Dig} (new : (i.1, rid) ∉ Q) (s₀ s : Salts n) (v : Dig) :
    mix Q s₀ (put s i rid v) = mix ((i.1, rid) :: Q) (put s₀ i rid v) s := by
  funext j r
  by_cases e : j = i ∧ r = rid
  · obtain ⟨rfl, rfl⟩ := e
    simp [mix, put, new]
  · have ne : (j.1, r) ≠ (i.1, rid) := fun u => e ⟨Fin.ext (Prod.mk.inj u).1, (Prod.mk.inj u).2⟩
    have same (t : Salts n) : put t i rid v j r = t j r := by
      unfold put
      by_cases a : j = i
      · subst a; rw [update_self, update_of_ne fun b => e ⟨rfl, b⟩]
      · rw [update_of_ne a]
    simp only [mix, same, List.mem_cons, ne, false_or]
theorem mix_old {Q : Asked} {c : ℕ × Dig} (old : c ∈ Q ∨ n ≤ c.1) (s₀ s : Salts n) : mix (c :: Q) s₀ s = mix Q s₀ s := by
  funext j r
  by_cases e : (j.1, r) = c
  · subst e
    simp [mix, old.resolve_right (not_le.2 j.2)]
  · simp [mix, e]
theorem at_old {Q : Asked} {i : ℕ} {rid : Dig} (old : (i, rid) ∈ Q ∨ n ≤ i) (s₀ s : Salts n) : (mix Q s₀ s).at i rid = s₀.at i rid := by
  unfold Salts.at
  split_ifs with h
  · exact if_pos (old.resolve_right (not_le.2 h))
  · rfl
theorem at_put (s : Salts n) (i : Fin n) (rid v : Dig) : (put s i rid v).at i rid = v := by
  simp [Salts.at, put]

/-! ## Means along the code -/
variable {H : (x : Threshold.Move (layered D)) → τ → PMF (x.Reply × τ)}
theorem val_bind (fin : β → τ → ℝ≥0∞) (p : Moves D α) (f : α → Moves D β) (t : τ) :
    val H fin (p.bind f) t = avg (lawWith H p t) fun r => val H fin (f r.1) r.2 := by
  unfold Hop.val; rw [lawWith_bind, Key.avg_bind']
theorem avg_same {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = F' a) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun a m => (h a m).le) (avg_le_avg fun a m => (h a m).ge)
theorem tab_ask (B : Cheaters D) (s : Salts n) (fin : α × B.σ × Asked → τ → ℝ≥0∞) (x : Held G × Seen G V) (k : Answer G → Code D α) (u : B.σ) (Q : Asked) (t : τ) :
    val H fin ((Prog.ask (Sum.inr x) k : Code D α).serve (tab B s) (u, Q)) t = avg (lawWith H (B.act x u) t) fun r =>
      x.2.salt.elim (val H fin ((k r.1.1).serve (tab B s) (r.1.2, Q)) r.2) fun v =>
        val H fin ((k { r.1.1 with salt := s.at v.h.no v.h.rid }).serve (tab B s) (r.1.2, (v.h.no, v.h.rid) :: Q)) r.2 := by
  show val H fin (Prog.bind (Prog.bind _ _) _) t = _
  rw [Law.bind_assoc, val_bind]
  refine congrArg _ (funext fun r => ?_)
  cases x.2.salt <;> rfl
theorem cheat_ask (B : Cheaters D) (fin : α × B.σ → τ → ℝ≥0∞) (x : Held G × Seen G V) (k : Answer G → Code D α) (u : B.σ) (t : τ) :
    val H fin ((Prog.ask (Sum.inr x) k : Code D α).serve (Sure.cheat B) u) t = avg (lawWith H (B.act x u) t) fun r =>
      x.2.salt.elim (val H fin ((k r.1.1).serve (Sure.cheat B) r.1.2) r.2) fun _ =>
        avg (unif Dig) fun v => val H fin ((k { r.1.1 with salt := v }).serve (Sure.cheat B) r.1.2) r.2 := by
  show val H fin (Prog.bind (Prog.bind _ _) _) t = _
  rw [Law.bind_assoc, val_bind]
  refine congrArg _ (funext fun r => ?_)
  cases x.2.salt
  · rfl
  · exact val_draw ..
theorem walk_suffix (a₀ : Answer G) {P : α → Trace G → Prop} (p : Code D α) : ∀ L, Walk (Row.all D) p L P → ∃ a L', P a L' ∧ L <:+ L' := by
  induction p with
  | ret a => exact fun L u => ⟨a, L, u, List.suffix_refl _⟩
  | draw q κ ih => exact fun L u => ih _ L (u _ q.support_nonempty.some_mem)
  | ask x κ ih =>
    rcases x with x | x
    · exact fun L u => ih _ L (u (Row.reply_some x).some trivial)
    · intro L u
      obtain ⟨a, L', y, z⟩ := ih a₀ _ (u a₀)
      refine ⟨a, L', y, List.IsSuffix.trans ?_ z⟩
      cases x.2.salt
      exacts [List.suffix_refl _, List.suffix_cons _ _]
/-- The numbers of the salts differ and lie below n. -/
def Spread (n : ℕ) (L : Trace G) : Prop := (L.map (·.1.h.no)).Nodup ∧ ∀ x ∈ L, x.1.h.no < n
/-- Fresh salts have the law of the values of a uniform table at new points. -/
theorem fresh_table (B : Cheaters D) (fin : α → τ → ℝ≥0∞) (p : Code D α) : ∀ L u (Q : Asked) t (s₀ : Salts n), Walk (Row.all D) p L (fun _ => Spread n) →
    (∀ c ∈ Q, c.1 ∈ L.map (·.1.h.no)) → val H (fun r => fin r.1) (p.serve (Sure.cheat B) u) t =
      avg (unif (Salts n)) fun s => val H (fun r => fin r.1) (p.serve (tab B (mix Q s₀ s)) (u, Q)) t := by
  induction p with
  | ret a => intro L u Q t s₀ _ _; simp only [Prog.serve, val_ret, avg_const]
  | draw q k ih =>
    intro L u Q t s₀ w m
    simp only [Prog.serve, val_draw]
    rw [Key.avg_comm]
    exact avg_same fun b hb => ih b L u Q t s₀ (w b hb) m
  | ask x k ih =>
    intro L u Q t s₀ w m
    rcases x with x | x
    · have e (s : Salts n) : (Prog.ask (Sum.inl x) k : Code D α).serve (tab B s) (u, Q) = .ask x fun y => (k y).serve (tab B s) (u, Q) := rfl
      have e' : (Prog.ask (Sum.inl x) k : Code D α).serve (Sure.cheat B) u = .ask x fun y => (k y).serve (Sure.cheat B) u := rfl
      simp only [e, e', val_ask]
      rw [Key.avg_comm]
      exact congrArg _ (funext fun r => ih r.1 L u Q r.2 s₀ (w r.1 trivial) m)
    simp only [tab_ask, cheat_ask]
    rw [Key.avg_comm]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨held, v⟩ := x
    cases e : v.salt with
    | none =>
      have := w r.1.1; simp only [e, Option.elim] at this ⊢
      exact ih _ L _ Q _ s₀ this m
    | some c =>
      have w' (a : Answer G) : Walk (Row.all D) (k a) ((c, a.salt) :: L) fun _ => Spread n := by have := w a; simpa only [e, Option.elim] using this
      obtain ⟨-, L', ⟨nd, lt⟩, sf⟩ := walk_suffix r.1.1 _ _ (w' r.1.1)
      have lt' : c.h.no < n := lt _ (sf.subset List.mem_cons_self)
      have nd' := (List.nodup_cons.1 (nd.sublist (sf.sublist.map _))).1
      have new : ((⟨c.h.no, lt'⟩ : Fin n).1, c.h.rid) ∉ Q := fun u => nd' (m _ u)
      simp only [Option.elim]
      rw [avg_put ⟨c.h.no, lt'⟩ c.h.rid]
      refine congrArg _ (funext fun y => ?_)
      simp only [mix_put new]
      have a (s : Salts n) : (mix ((c.h.no, c.h.rid) :: Q) (put s₀ ⟨c.h.no, lt'⟩ c.h.rid y) s).at c.h.no c.h.rid = y :=
        (at_old (.inl List.mem_cons_self) _ _).trans (at_put s₀ ⟨c.h.no, lt'⟩ c.h.rid y)
      simp only [a]
      refine ih _ _ _ _ _ _ (w' _) fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (m d hd)]
/-- A pair of the list is a point that was not read with its value. -/
def Right (s : Salts n) (Q : Asked) (l : List (Dig × Dig)) : Prop := ∃ y ∈ l, ∃ i < n, (i, y.1) ∉ Q ∧ y.2 = s.at i y.1
theorem right_rare (Q : Asked) (s₀ : Salts n) (l : List (Dig × Dig)) :
    avg (unif (Salts n)) (fun s => indB (decide (Right (mix Q s₀ s) Q l))) ≤ l.length * n * (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
  have one (y : Dig × Dig) (i : Fin n) : avg (unif (Salts n)) (fun s => indB (decide (s i y.1 = y.2))) = (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
    rw [avg_put i y.1]; simp only [put, update_self, avg_const]; convert Key.avg_point y.2
  refine le_trans (Key.avg_mono _ (F' := fun s => ∑ j : Fin l.length, ∑ i : Fin n, indB (decide (s i (l.get j).1 = (l.get j).2))) fun s => ?_) ?_
  · by_cases h : Right (mix Q s₀ s) Q l
    swap; · exact le_of_eq_of_le (by rw [decide_eq_false h]; rfl) zero_le
    obtain ⟨y, hy, i, lt, new, e⟩ := h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hy
    refine le_trans ?_ ((single_le_sum (f := fun i : Fin n => indB (decide (s i (l.get j).1 = (l.get j).2))) (fun _ _ => zero_le) (mem_univ ⟨i, lt⟩)).trans
      (single_le_sum (f := fun j : Fin l.length => ∑ i : Fin n, indB (decide (s i (l.get j).1 = (l.get j).2))) (fun _ _ => zero_le) (mem_univ j)))
    have : s ⟨i, lt⟩ (l.get j).1 = (l.get j).2 := by
      have u : (mix Q s₀ s).at i (l.get j).1 = s ⟨i, lt⟩ (l.get j).1 := (dif_pos lt).trans (if_neg new)
      exact (e.trans u).symm
    rw [decide_eq_true this]
    unfold indB; split_ifs <;> simp_all
  · simp only [Key.avg_sum, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, le_refl]
/-- Along any code, a list of at most N pairs holds a right pair with mean chance at most N n over the number of values. -/
theorem guess_rare (B : Cheaters D) {N : ℕ} (pairs : τ → List (Dig × Dig)) (I : τ → Prop) (few : ∀ t, I t → (pairs t).length ≤ N)
    (keep : ∀ x t, I t → ∀ r ∈ (H x t).support, I r.2) (p : Code D α) : ∀ u (Q : Asked) t (s₀ : Salts n), I t →
    avg (unif (Salts n)) (fun s => val H (fun r t => indB (decide (Right (mix Q s₀ s) r.2.2 (pairs t)))) (p.serve (tab B (mix Q s₀ s)) (u, Q)) t) ≤
      N * n * (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
  have along {γ : Type} (q : Moves D γ) : ∀ t, I t → ∀ r ∈ (lawWith H q t).support, I r.2 := by
    induction q with
    | ret a => intro t h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | draw q k ih => intro t h r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b t h r hr
    | ask x k ih => intro t h r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ (keep x t h y hy) r hr
  induction p with
  | ret a =>
    intro u Q t s₀ h
    simp only [Prog.serve, val_ret]
    refine (right_rare Q s₀ _).trans ?_
    gcongr; exact few t h
  | draw q k ih =>
    intro u Q t s₀ h
    simp only [Prog.serve, val_draw]
    rw [Key.avg_comm]
    exact (Key.avg_mono _ fun b => ih b u Q t s₀ h).trans (avg_const ..).le
  | ask x k ih =>
    intro u Q t s₀ h
    rcases x with x | x
    · have e (s : Salts n) : (Prog.ask (Sum.inl x) k : Code D α).serve (tab B s) (u, Q) = .ask x fun y => (k y).serve (tab B s) (u, Q) := rfl
      simp only [e, val_ask]
      rw [Key.avg_comm]
      exact (avg_le_avg fun r hr => ih r.1 u Q r.2 s₀ (keep x t h r hr)).trans (avg_const ..).le
    simp only [tab_ask]
    rw [Key.avg_comm]
    refine (avg_le_avg fun r hr => ?_).trans (avg_const ..).le
    have h' := along _ t h r hr
    obtain ⟨held, v⟩ := x
    cases e : v.salt with
    | none => exact ih _ _ Q _ s₀ h'
    | some c =>
      simp only [Option.elim]
      by_cases old : (c.h.no, c.h.rid) ∈ Q ∨ n ≤ c.h.no
      · simp only [at_old old]
        simp only [← mix_old (c := (c.h.no, c.h.rid)) old s₀]
        exact ih _ _ _ _ s₀ h'
      obtain ⟨new, lt⟩ := not_or.1 old
      have lt' := not_le.1 lt
      rw [avg_put ⟨c.h.no, lt'⟩ c.h.rid]
      refine (Key.avg_mono _ fun y => ?_).trans (avg_const ..).le
      simp only [mix_put (i := ⟨c.h.no, lt'⟩) new]
      have a (s : Salts n) : (mix ((c.h.no, c.h.rid) :: Q) (put s₀ ⟨c.h.no, lt'⟩ c.h.rid y) s).at c.h.no c.h.rid = y :=
        (at_old (.inl List.mem_cons_self) _ _).trans (at_put s₀ ⟨c.h.no, lt'⟩ c.h.rid y)
      simp only [a]
      exact ih _ _ _ _ _ h'
end MoulinMajority.Sealed.Identify.Salt
