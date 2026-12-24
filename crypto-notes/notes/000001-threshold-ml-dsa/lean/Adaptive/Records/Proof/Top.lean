import Adaptive.Records.Proof.Step
import Common.Tools.Calls
import Common.OracleGames.Proof.CountLaw
/-! # Whole runs, and the counts of the simulator's calls -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Net
open scoped ENNReal
variable {G I α S T β : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {E : Env G RG} {r : ℕ}

theorem leaves_seq {Q γ : Type} {R : Q → Type} {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ}
    (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_true {Q : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {Q γ : Type} {R : Q → Type} {P : γ → Prop} {p : Prog Q R β} {f : β → γ} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_seq h fun _ a => a
theorem leaves_all {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R β) (h : ∀ a, P a) : Leaves P p := by
  simpa using leaves_seq (f := pure) (leaves_true p) fun a _ => h a
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → Leaves (fun y => Inv y.2) (h x s)) (p : Prog Q R β) {s} (hs : Inv s) :
    Leaves (fun y => Inv y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_seq (keep x s hs) fun y i => ih y.1 i
omit [Fintype T] [Nonempty T] in
theorem stays_over (x : N.Real S T) (s : N.St × N.Tally S) (h : r < s.2.2) : Leaves (fun y => r < y.2.2.2) (records x s) := by
  rcases x with x | ⟨i, k⟩ | ⟨p, k, t, x⟩ | z <;> simp only [records]
  · exact leaves_map (leaves_all _ fun _ => h)
  · split
    · refine leaves_map (leaves_all _ fun _ => ?_)
      simp only [book]; split_ifs
      exacts [h, h, h.trans_le (Nat.le_add_right ..)]
    · exact h
  · split
    · refine leaves_seq (leaves_true _) fun v _ => ?_
      rcases v with _ | b
      exacts [h, leaves_map (leaves_all _ fun _ => h)]
    · exact h
  · split
    exacts [leaves_map (leaves_all _ fun _ => h), h]
theorem run (hg : N.Grows) (p : Prog (N.Real S T) Real.Reply β) (fin : β → N.St → E.σ → ℝ≥0∞) (one : ∀ a σ e, fin a σ e ≤ 1)
    {n : ℕ} (hn : Law.Calls (· matches .open ..) p n) {σ s A U} (e : E.σ) (h : Rel σ s A U) (few : s.count ≤ r) :
    evR E (p.serve records (σ, tally s)) A e (fun y _ e => if y.2.2.2 ≤ r then fin y.1 y.2.1 e else 0) ≤
      evI E (p.serve (Sim.host r) s) U (σ, e) (fun y _ u => fin y.1 u.1 u.2) + (n * rate T + spare T r s.count) := by
  induction p generalizing n σ s A U e with
  | ret a => exact (ev_ret ..).trans_le ((if_pos few).trans_le (le_of_eq_of_le (by rfl) ((ev_ret ..).ge.trans le_self_add)))
  | draw l k ih =>
    simp only [Prog.serve, evR, evI, ev_draw]
    rw [← mean_add_const]
    exact mean_mono _ fun b hb => ih b (hn b hb) e h few
  | ask x k ih =>
    simp only [Prog.serve, evR, evI, ← Prog.bind_eq, ev_bind]
    refine (step hg x h few
      (F := fun y A e => evR E ((k y.1).serve records y.2) A e fun y _ e => if y.2.2.2 ≤ r then fin y.1 y.2.1 e else 0)
      (F' := fun y U u => evI E ((k y.1).serve (Sim.host r) y.2) U u fun y _ u => fin y.1 u.1 u.2)
      (fun _ _ _ => ev_le_one _ fun _ _ _ => by split; exacts [one .., zero_le])
      (fun y e => ev_early (F := fun (y : β × N.St × N.Tally S) _ e => if y.2.2.2 ≤ r then fin y.1 y.2.1 e else 0) _
        (fun _ _ => early_const _) e)
      (fun y σ u A e l => (mean_congr _ fun z m => if_neg (not_le.2 (lawWith_leaves (leaves_serve (Inv := fun s => r < s.2.2)
        stays_over _ l) _ z m))).trans (mean_const ..))
      fun y σ' s' A' U' e' h' l => ih y (hn.2 y) e' h' l).trans ?_
    rw [add_assoc, add_right_comm]
    refine add_le_add_right (add_le_add_left ?_ _) _
    have a := hn.1
    rcases x with x | ⟨i, k⟩ | ⟨p, k, t, x⟩ | z <;> simp only [cost, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, add_zero] at *
    · exact le_rfl
    · exact le_rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' a
      simp only [Nat.add_sub_cancel]; push_cast; exact le_of_eq (by ring)
    · exact le_rfl

theorem real_run (A : I → Prog (N.Real S T) Real.Reply α) : (real r).run A () = aside Cell.law
    ((fun y => (y.1, y.2, fun _ => [], 0)) <$> left N.start >>= fun y => (A y.1).serve records y.2 >>= fun y =>
      (· ∧ y.2.2.2 ≤ r) <$> left (N.win y.1 y.2.1)) := rfl
theorem sim_run (A : I → Prog (N.Real S T) Real.Reply α) (i) : (simulator r).run A i = aside Cell.law
    (below (.pub .look) >>= fun v => (A i).serve (Sim.host r) ⟨v, fun _ => [], 0⟩ >>= fun y => pure y.1) := rfl
theorem mean_ind_and {γ : Type} (p : PMF γ) (P : γ → Prop) (c : Prop) [Decidable c] :
    mean p (fun a => ind (P a ∧ c)) = if c then mean p fun a => ind (P a) else 0 := by
  split
  · next h => simp only [h, and_true]
  · next h => simp only [h, and_false, ind_neg not_false, mean_const]
theorem realizes : Realizes := by
  intro G I α S T RG _ _ N r A E n hg hn
  have key : E.law ((real r).run A ()) True ≤ E.law (N.ideal ((simulator r).run A)) True + (n + r) * rate T := by
    rw [real_run, pr_aside, Env.law_true, ← mean_add_const]
    refine mean_mono _ fun e _ => ?_
    simp only [ideal, ev_bind, ev_map, ev_left, mean_lawWith_seq, mean_ind_and]
    rw [← mean_add_const]
    refine mean_mono _ fun y _ => ?_
    rw [mean_lawWith_serve]
    simp only [sim_run, aside, mean_lawWith_map, mean_lawWith_serve]
    have h0 : Rel y.1.2 (⟨N.shown y.1.2, fun _ => [], 0⟩ : N.Sim S T) (fun _ => none) fun _ => none :=
      ⟨rfl, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    refine (run hg (A y.1.1) (fun a σ e => mean (lawWith E.answer (N.win a σ) e) fun r => ind r.1)
      (fun _ _ _ => mean_ind_le_one ..) (hn _) y.2 h0 (Nat.zero_le r)).trans (add_le_add (le_of_eq ?_) ?_)
    swap
    · rw [add_mul]; exact le_rfl
    symm
    refine (ev_bind (g := under E.answer N.frames) (ν := Cell.law) (T := fun _ => none) (e := (y.1.2, y.2)) _ _
      fun a _ u => mean (lawWith E.answer (N.win a u.1) u.2) fun r => ind r.1).trans ?_
    refine (ev_below _ _).trans ((mean_lawWith_pure ..).trans ?_)
    simp only [ev_bind, ev_pure, evI]
  have fin : ((n : ℝ≥0∞) + r) * rate T = .ofReal ((n + r) / Fintype.card T) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, div_eq_mul_inv]
    congr 1
    rw [← Nat.cast_add, ← Nat.cast_add, ENNReal.ofReal_natCast]
  rw [fin] at key
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) key

/-! ## Counts -/
theorem law_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q → Bool}
    {o : Q' → Bool} (hh : ∀ x s, (h x s).Calls o (c x).toNat) {p : Prog Q R β} {n} (hp : Law.Calls c p n) (s) :
    Law.Calls o (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (hp b m) s
  | ask x k ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x s).law hp.1 fun y m l => Law.calls_mono (ih y.1 (hp.2 _) _) l)
theorem law_aside {Q Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Q → Bool}
    {p : Prog (Q ⊕ Z) (Two R V) β} {n} (hp : Law.Calls (Sum.elim o fun _ => false) p n) : Law.Calls o (aside ν p) n := by
  refine Law.calls_map.2 (law_serve (fun x T => ?_) hp _)
  rcases x with x | z
  · exact .map (.call x)
  · simp only [keeps]; split
    exacts [.pure _ _, .map (.sample _ _)]
theorem spends_leaves {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R β} {P : β → Prop} {k n} (l : Leaves P p)
    (c : p.Calls o k) (le : k ≤ n) {P' : β → ℕ → Prop} (i : ∀ a m, P a → n - k ≤ m → P' a m) : Law.Spends o p n P' := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw _ f ih => exact fun b _ => ih b (l b) (c b) le i
  | ask x f ih => exact ⟨c.1.trans le, fun y => ih y (l y) (c.2 y) (Nat.sub_le_sub_right le _) fun a m h l' => i a m h (by have := c.1; omega)⟩
section
variable {o : N.Ideal ⊕ N.Cell S T → Bool} {s : N.Sim S T} {a b c : ℕ}
omit [Fintype T] [Nonempty T] in
theorem calls_read (hc : ∀ z, (o (.inr z)).toNat ≤ c) (z : N.Cell S T) : (s.read z).Calls o c := by
  rcases z with ⟨k, b⟩ | ⟨k, t⟩ <;> simp only [Sim.read] <;> generalize List.find? _ _ = w <;> rcases w with _ | w <;>
    first | exact .pure _ _ | exact (Prog.Calls.call _).mono (hc _)
omit [Fintype T] [Nonempty T] in
theorem calls_step (x : N.Ideal) : (s.step x).Calls o ((o (.inl x)).toNat + (o (.inl (.pub .look))).toNat) :=
  Prog.Calls.bind (.call (Sum.inl x)) fun _ => .bind_le (.call (Sum.inl (Ideal.pub .look))) (fun _ => .pure _ 0) le_rfl
omit [Fintype T] [Nonempty T] in
theorem calls_twin (hs : ∀ i j, (o (.inl (.same i j))).toNat ≤ b) (i) (l : List (ℕ × β)) : (twin i l).Calls o (b * l.length) := by
  induction l with
  | nil => exact .pure _ _
  | cons w l ih =>
    refine .bind_le ((Prog.Calls.call (Sum.inl (Ideal.same i w.1))).mono (hs ..)) (b := b * l.length) (fun _ => ?_) (by simp [mul_add, add_comm])
    exact .ite (.pure _ _) ih
/-- The calls for one call, if no mark is on same. -/
theorem calls_host (x : N.Real S T) (s : N.Sim S T) {n : ℕ} (hc : ∀ z, (o (.inr z)).toNat ≤ c) (hs : ∀ i j, o (.inl (.same i j)) = false)
    (h2 : 2 * c ≤ n ∨ c = 0) (hp : ∀ y, x = .pub y → (o (.inl (.pub y))).toNat + (o (.inl (.pub .look))).toNat ≤ n)
    (ho : ∀ p k t y, x = .open p k t y → ∀ z, (z matches .arrive .. | .pub (.inject ..)) →
      2 * c + ((o (.inl z)).toNat + (o (.inl (.pub .look))).toNat) ≤ n) : (Sim.host r x s).Calls o n := by
  have two : c + (c + 0) ≤ n := by omega
  rcases x with x | ⟨i, k⟩ | ⟨p, k, t, x⟩ | z
  · rcases x with y | a | ⟨p, q, m⟩ | _
    · exact ((Prog.Calls.call (Sum.inl (Ideal.pub (.ask y)))).mono (le_self_add.trans (hp _ rfl))).map
    all_goals exact (calls_step _).mono (hp _ rfl)
  · refine .ite (.ite (.map (.bind_le (calls_read hc _) (fun _ => .bind (calls_read hc _) fun _ => .pure _ 0) two)) ?_) (.pure _ _)
    unfold Sim.madeUp; split
    · exact .pure _ _
    · refine .ite (.bind_le (calls_twin (b := 0) (fun i j => by simp [hs]) _ _) (b := 0) (fun w => .map ?_) (by simp)) (.pure _ _)
      rcases w with _ | w
      exacts [.sample _ _, .pure _ _]
  · simp only [Sim.host]
    refine .ite (.ite (.bind_le (a := c + (c + 0)) (b := n - 2 * c) (.bind (calls_read hc _) fun _ => .bind (calls_read hc _) fun _ => .pure _ 0)
      (fun v => ?_) (by omega)) ?_) (.pure _ _)
    · rcases v with _ | b
      exacts [.pure _ _, (calls_step _).mono (by have := ho _ _ _ _ rfl (.pub (.inject p k.src ⟨k.hd, b⟩)) rfl; omega)]
    · split
      · next w _ => exact (calls_step _).mono (by have := ho _ _ _ _ rfl (.arrive p w.1) rfl; omega)
      · exact .pure _ _
  · exact .ite (.map ((calls_read hc _).mono (by omega))) (.pure _ _)
end
theorem same_host (x : N.Real S T) (s : N.Sim S T) : Law.Spends (Sum.elim (· matches .same ..) fun _ => false) (Sim.host r x s)
    (r - s.count) fun y m => r - y.2.count ≤ m := by
  have step (y : N.Ideal) : Leaves (fun y => y.2.count = s.count) (s.step y) :=
    leaves_seq (leaves_true _) fun _ _ => leaves_seq (leaves_true _) fun _ _ => rfl
  have rd (z : N.Cell S T) : (s.read z).Calls (Sum.elim (· matches .same ..) fun _ => false) 0 := calls_read (fun _ => le_rfl) z
  have quiet {x : N.Real S T} (l : Leaves (fun y => y.2.count = s.count) (Sim.host r x s))
      (c : (Sim.host r x s).Calls (Sum.elim (· matches .same ..) fun _ => false) 0) :
      Law.Spends (Sum.elim (· matches .same ..) fun _ => false) (Sim.host r x s) (r - s.count) fun y m => r - y.2.count ≤ m :=
    spends_leaves l c (Nat.zero_le _) fun _ _ e l => e ▸ l
  rcases x with x | ⟨i, k⟩ | ⟨p, k, t, x⟩ | z
  · rcases x with y | a | ⟨p, q, m⟩ | _
    · exact quiet (leaves_map (leaves_all _ fun _ => rfl)) (.map (.call_zero rfl _))
    all_goals exact quiet (step _) (calls_step _)
  · simp only [Sim.host]
    split_ifs
    · exact spends_leaves (P := fun y => y.2 = s) (leaves_map (leaves_all _ fun _ => rfl))
        (.map (.bind (rd _) fun _ => .bind (rd _) fun _ => .pure _ 0)) (Nat.zero_le _) fun _ _ e l => e ▸ l
    · unfold Sim.madeUp; split
      · exact le_rfl
      · split
        · next room =>
          refine spends_leaves (P := fun y => y.2.count = s.count + (s.wires k).length) (k := 1 * (s.wires k).length + 0)
            (leaves_seq (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => rfl))
            (.bind (calls_twin (fun _ _ => le_rfl) _ _) fun w => .map ?_) (by omega) fun _ _ e l => by omega
          rcases w with _ | w
          exacts [.sample _ _, .pure _ _]
        · exact le_rfl
    · exact le_rfl
  · refine quiet ?_ ?_ <;> simp only [Sim.host] <;> split_ifs
    · refine leaves_seq (leaves_true _) fun v _ => ?_
      rcases v with _ | b
      exacts [rfl, step _]
    · split
      exacts [step _, rfl]
    · rfl
    · refine .bind (a := 0) (b := 0) (.bind (rd _) fun _ => .bind (rd _) fun _ => .pure _ 0) fun v => ?_
      rcases v with _ | b
      exacts [.pure _ _, calls_step _]
    · split
      exacts [calls_step _, .pure _ _]
    · exact .pure _ _
  · refine quiet ?_ (.ite (.map (rd _)) (.pure _ _))
    simp only [Sim.host]; split
    exacts [leaves_map (leaves_all _ fun _ => rfl), rfl]
theorem frugal : Frugal := by
  intro G I α S T RG _ _ N r A
  have all {o : N.Ideal → Bool} {i n} (look : o (.pub .look) = false)
      (h : ∀ v, Law.Calls (Sum.elim o fun _ => false) ((A i).serve (Sim.host r) ⟨v, fun _ => [], 0⟩) n) :
      Law.Calls o ((simulator r).run A i) n := by
    rw [sim_run]
    exact law_aside _ ⟨by simp [look], fun v => Law.calls_mono (Law.calls_map.2 (h v)) (by simp [look])⟩
  refine ⟨fun i n => ⟨fun o hA => all rfl fun v => law_serve (fun x s => ?_) hA _, fun hA => all rfl fun v => law_serve (fun x s => ?_) hA _,
    all rfl fun v => ?_⟩, fun x s => ⟨?_, ?_⟩, fun x s hx => ?_⟩
  · exact calls_host x s (c := 0) (fun _ => le_rfl) (fun _ _ => rfl) (.inr rfl) (by rintro (_ | _ | _ | _) rfl <;> exact le_rfl)
      (by rintro _ _ _ _ rfl ((_ | _ | _ | _) | _ | _) h <;> first | exact le_rfl | cases h)
  · exact calls_host x s (c := 0) (fun _ => le_rfl) (fun _ _ => rfl) (.inr rfl) (by rintro (_ | _ | _ | _) rfl <;> exact le_rfl)
      (by rintro _ _ _ _ rfl ((_ | _ | _ | _) | _ | _) h <;> first | exact le_rfl | cases h)
  · have go (p : Prog (N.Real S T) Real.Reply α) (s : N.Sim S T) :
        Law.Calls (Sum.elim (· matches .same ..) fun _ => false) (p.serve (Sim.host r) s) (r - s.count) := by
      induction p generalizing s with
      | ret a => trivial
      | draw l k ih => exact fun b _ => ih b s
      | ask x k ih => exact Law.calls_bind.2 ((same_host x s).imp fun y m l => Law.calls_mono (ih y.1 y.2) l)
    exact go _ _
  · exact calls_host x s (c := 1) (fun _ => le_rfl) (fun _ _ => rfl) (.inl le_rfl) (fun _ _ => Nat.zero_le _) fun _ _ _ _ _ _ _ => le_rfl
  · exact calls_host x s (c := 0) (fun _ => le_rfl) (fun _ _ => rfl) (.inr rfl)
      (fun _ _ => Nat.add_le_add (Bool.toNat_le _) (Bool.toNat_le _))
      fun _ _ _ _ _ _ _ => (Nat.zero_add _).trans_le (Nat.add_le_add (Bool.toNat_le _) (Bool.toNat_le _))
  · rcases x with (y | _ | _ | _) | _ | _ | z <;> simp at hx
    · exact ⟨below (.pub (.ask y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · simp only [Sim.host]
      split
      · refine ⟨some <$> s.read z, ?_, by simp⟩
        rcases z with ⟨k, b⟩ | ⟨k, t⟩ <;> simp only [Sim.read] <;> generalize List.find? _ _ = w <;> rcases w with _ | w <;>
          first | exact ⟨rfl, one_pos, fun _ => trivial⟩ | trivial
      · exact ⟨pure none, trivial, rfl⟩
end Adaptive.Records
