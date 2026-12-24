import AllLive.Proof.Sessions.CheapCode
/-! # Cheap: the calls of the reductions -/
noncomputable section
namespace AllLive.Proof.Rel
open Classical Common Common.Hop Function
open Finset hiding image
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {c : Q' → Bool}

/-! ## Counts through a host -/
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q' ⊕ Z) (Two R' V) α} {n : ℕ} (h : Law.Calls (onBelow c) p n) :
    Law.Calls c (aside ν p) n := by
  refine calls_map _ ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing n T with
  | ret x => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask y k ih =>
    rcases y with x | z
    · exact ⟨h.1, fun v => ih v (h.2 v) T⟩
    · refine calls_le (p := keeps ν (.inr z) T) (n := 0) ?_ (fun v => ih v.1 (h.2 v.1) v.2) (by simp)
      simp only [keeps]; split
      · trivial
      · exact calls_map _ (calls_sample _)
theorem calls_serve_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {w : ℕ} (hh : ∀ x s, Law.Calls c (h x s) (if o x then 1 else w))
    {p : Prog Q R α} {q M : ℕ} (hq : Law.Calls o p q) (hM : Law.Calls (!o ·) p M) (s : σ) : Law.Calls c (p.serve h s) (q + w * M) := by
  induction p generalizing q M s with
  | ret x => trivial
  | draw μ k ih => exact fun b hb => ih b (hq b hb) (hM b hb) s
  | ask x k ih =>
    refine calls_le (p := h x s) (hh x s) (fun y => ih y.1 (hq.2 y.1) (hM.2 y.1) y.2) ?_
    have a := hq.1; have b := hM.1
    cases e : o x <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false] at a b ⊢
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' b; simp [Nat.mul_succ]; omega
    · simp; omega
/-- A potential `Φ` pays for the calls that a host makes for messages. -/
theorem spends_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Φ : σ → ℕ) (Inv : σ → Prop)
    (hh : ∀ x s e, Inv s → Law.Spends c (h x s) ((o x).toNat + Φ s + e) fun y m => Inv y.2 ∧ Φ y.2 + e ≤ m)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) (e : ℕ) (i : Inv s) :
    Law.Spends c (p.serve h s) (n + Φ s + e) fun _ m => e ≤ m := by
  induction p generalizing n s with
  | ret x => exact Nat.le_add_left _ _
  | draw μ k ih => exact fun b hb => ih b (hp b hb) s i
  | ask x k ih =>
    have a := hp.1
    refine Law.spends_bind.2 (Pass.spends_up (hh x s (n - (o x).toNat + e) i) (by omega) fun y m m' ⟨j, l⟩ e' => ?_)
    exact Pass.spends_up (ih y.1 (hp.2 y.1) y.2 j) (by omega) fun _ _ _ _ _ => by omega
theorem spends_upper {p : P α} {n : ℕ} {E : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n E) :
    Law.Spends (onBelow fun _ => true) (Inner.upper p) n E := by
  induction p generalizing n with
  | ret x => exact h
  | draw μ k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩

/-! ## The simulator -/
section Sim
open Inner
variable {r : Row} (C : Finset r.Party) (qs : ℕ)
theorem calls_look' (s : Cover) (y : Bytes) : Law.Calls (fun _ => true) (look call s y) 1 := calls_elim (calls_one _) fun _ => calls_pure _
theorem calls_challenges (v) : Law.Calls (fun _ => true) (challenges call v) (8 * 1) := calls_each fun _ => calls_map _ (calls_one _)
theorem calls_again (s : Inner.State r) (off others n) : Law.Calls (fun _ => true) (Inner.again C call s off others n) (9 * n) := by
  induction n with
  | zero => exact calls_pure _
  | succ n ih =>
    rw [Inner.again]
    exact calls_le (n := 0) (calls_sample _) (fun _ => calls_add (calls_one _) fun _ => calls_add (n := 0) (calls_sample _) fun _ =>
      calls_add (n := 0) (calls_sample _) fun _ => calls_add (calls_challenges _) fun _ => calls_ite (calls_pure _) ih) (by omega)
theorem calls_attempt (s : Inner.State r) (off others ok) : Law.Calls (fun _ => true) (attempt C call s off others ok) (9 * 2701) :=
  calls_le (n := 0) (calls_sample _) (fun _ => calls_add (n := 0) (calls_sample _) fun _ => calls_add (calls_challenges _) fun _ =>
    calls_ite (calls_again C s off others 2700) (calls_pure _)) (by omega)
/-- All honest parties have bound a session that has a plan. -/
def Full (s : Inner.State r) : Prop := ∀ x ∈ s.contents, x.plan.isSome → ∀ j ∉ C, (x.w j).isSome
def done (s : Inner.State r) : ℕ := s.contents.countP (·.plan.isSome)
/-- The calls that completions may still take. -/
def left (s : Inner.State r) : ℕ := if s.lost then 0 else r.K * (9 * 2701) * (qs - done s)
theorem done_set {l : List (Content r)} {m : ℕ} {x : Content r} (h : l[m]? = some x) (y : Content r) :
    (l.set m y).countP (·.plan.isSome) + x.plan.isSome.toNat = l.countP (·.plan.isSome) + y.plan.isSome.toNat := by
  induction l generalizing m with
  | nil => cases h
  | cons z l ih =>
    cases m with
    | zero => cases h; simp only [List.set_cons_zero, List.countP_cons]; cases x.plan <;> cases y.plan <;> simp
    | succ m => have := ih (m := m) h; simp only [List.set_cons_succ, List.countP_cons]; omega
theorem done_fill {l : List (Content r)} {m : ℕ} {x : Content r} (h : l[m]? = some x) (e : x.plan = none) {w p} :
    (l.set m { x with w := w, plan := some p }).countP (·.plan.isSome) = l.countP (·.plan.isSome) + 1 := by
  simpa [e] using done_set h { x with w := w, plan := some p }
variable {C qs} in
/-- A step that keeps the plan of the session it changes. -/
theorem kept {s : Inner.State r} (i : Full C s) {m : ℕ} {x y : Content r} (h : s.contents[m]? = some x) (e : y.plan = x.plan)
    (w : ∀ j, (x.w j).isSome → (y.w j).isSome) (n : ℕ) :
    Full C { s with contents := s.contents.set m y } ∧ left qs { s with contents := s.contents.set m y } + n ≤ false.toNat + left qs s + n := by
  refine ⟨fun z hz p j hj => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hz with a | rfl
    · exact i z a p j hj
    · exact w j (i x (List.mem_of_getElem? h) (e ▸ p) j hj)
  · have := done_set h y; rw [e] at this
    simp only [left, done, Nat.add_right_cancel this]; simp
theorem spends_answer (x : Call r) (s : Inner.State r) (e : ℕ) (i : Full C s) : Law.Spends (fun _ => true) (Inner.answer C qs call x s)
    (x.isOra.toNat + left qs s + e) fun y m => Full C y.2 ∧ left qs y.2 + e ≤ m := by
  have same : Full C s ∧ left qs s + e ≤ false.toNat + left qs s + e := ⟨i, by simp⟩
  cases x with
  | f y => exact Law.spends_map.2 (Law.spends_of_calls (calls_look' _ _) (by simp [Call.isOra]; omega) fun _ _ l => ⟨i, by simp [Call.isOra] at l ⊢; omega⟩)
  | start mu =>
    refine ⟨fun z hz p => ?_, by simp [left, done, Call.isOra]⟩
    rcases List.mem_append.1 hz with a | a
    · exact i z a p
    · rw [List.mem_singleton.1 a] at p; cases p
  | bind m j off =>
    rw [Inner.answer]; split
    · rename_i x h
      split_ifs with ok last
      · have none : x.plan = none := by
          by_contra p
          have := i x (List.mem_of_getElem? h) (Option.isSome_iff_ne_none.2 p) j ok.2.1
          rw [ok.2.2.1] at this; cases this
        have lt : done s < qs := lt_of_le_of_lt (List.countP_mono_left fun z hz p => i z hz p j ok.2.1) ok.2.2.2
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
        have l : left (done s + d + 1) s = r.K * (9 * 2701) + r.K * (9 * 2701) * d := by
          simp only [left, ok.1, Bool.false_eq_true, if_false]; rw [show done s + d + 1 - done s = 1 + d by omega]; ring
        refine Law.spends_bind.2 fun b _ => ?_
        show Law.Spends _ (Prog.bind (each _ _) _) _ _
        refine Law.spends_bind.2 (Law.spends_of_calls (calls_each fun _ => calls_attempt C s _ _ _) (by rw [l]; omega) fun t n a => ?_)
        split_ifs
        · refine ⟨fun z hz p k hk => ?_, ?_⟩
          · rcases List.mem_or_eq_of_mem_set hz with u | rfl
            · exact i z u p k hk
            · by_cases kj : k = j
              · subst kj; simp
              · simpa [update_of_ne kj] using last.2 k hk kj
          · rw [l] at a
            simp only [left, ok.1, Bool.false_eq_true, if_false, done, done_fill h none]
            rw [show ∀ u, u + d + 1 - (u + 1) = d by omega]; omega
        · exact ⟨i, by simp only [left, if_true]; rw [l] at a; omega⟩
      · refine Law.spends_map.2 fun w _ => ?_
        refine kept i h (by rfl) (fun k hk => ?_) e
        by_cases kj : k = j
        · subst kj; simp
        · simpa [update_of_ne kj] using hk
      · exact same
    · exact same
  | flag m j streams =>
    rw [Inner.answer]; split
    · rename_i x h
      split_ifs
      · refine Law.spends_map.2 fun w _ => ?_
        exact kept i h (by rfl) (fun _ => by exact id) e
      · exact same
    · exact same
  | respond m j want =>
    rw [Inner.answer]; split
    · rename_i x h
      split_ifs
      · exact kept i h (by rfl) (fun _ => by exact id) e
      · exact same
    · exact same
variable {C qs}
theorem calls_simulated {α' : Type} {B : Caller r} {n : ℕ} (hB : ∀ i, Law.Calls Call.isOra (B i) n)
    {f : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (Shown r × Inner.State r)} (h0 : Law.Calls (onBelow fun _ => true) f 0)
    (hf : Leaves (·.2.contents = []) f) {l : Bytes × Sig → Inner.State r → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α'}
    (hl : ∀ o s, Law.Calls (onBelow fun _ => true) (l o s) 6) : Law.Calls (onBelow fun _ => true) (f >>= fun y =>
      (B y.1).serve (fun x s => upper (Inner.answer C qs call x s)) y.2 >>= fun y => l y.1 y.2) (n + r.K * (9 * 2701) * qs + 6) := by
  refine Law.calls_bind.2 (Pass.spends_up (spends_of h0 hf) (Nat.zero_le _) fun y m m' hy e => ?_)
  have : left qs y.2 ≤ r.K * (9 * 2701) * qs := by
    unfold left; split_ifs
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  exact Law.calls_bind.2 (Pass.spends_up (spends_serve (left qs) (Full C) (fun x s e i => spends_upper (spends_answer C qs x s e i))
    (hB _) y.2 6 (by simp [Full, hy])) (by omega) fun y m m' a e => Law.calls_mono (hl _ _) (by omega))
theorem calls_upper {p : P α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls (onBelow fun _ => true) (upper p) n :=
  Law.calls_iff.2 (spends_upper (Law.calls_iff.1 h))
theorem calls_toKey (S : Finset r.Party) {B : Caller r} {n : ℕ} (hB : ∀ i, Law.Calls Call.isOra (B i) n) (i) :
    Law.Calls (fun _ => true) ((toKey C qs S).run B i) (n + r.K * (9 * 2701) * qs + 6) := by
  refine calls_aside _ (calls_simulated (f := (toKey C qs S).first i) (l := (toKey C qs S).last) hB (fun _ _ _ _ => trivial)
    (fun _ _ => rfl) fun o s => calls_map _ (calls_upper ?_))
  unfold ending
  exact calls_add (n := 4) (m := 2 + 0) (calls_accepts (calls_look' _) ..) fun _ => calls_add (calls_digest (calls_look' _) ..) fun _ => calls_pure _
theorem calls_toTarget (S : Finset r.Party) {B : Caller r} {n : ℕ} (hB : ∀ i, Law.Calls Call.isOra (B i) n) (i) :
    Law.Calls (fun _ => true) ((toTarget C qs S).run B i) (n + r.K * (9 * 2701) * qs + 6) :=
  calls_aside _ (calls_simulated (f := (toTarget C qs S).first i) (l := (toTarget C qs S).last) hB (fun _ _ => trivial) (fun _ => rfl)
    fun o s => calls_map _ (calls_upper (Law.calls_mono (calls_recompute (calls_look' _) ..) (by omega))))
end Sim

variable {G : Setting}
theorem calls_outer {A : Adversary G} {q M : ℕ} (h : Counted A q M) (i) :
    Law.Calls Inner.Call.isOra ((outer G).run A i) (q + effort G.r * M) := by
  refine calls_aside _ (calls_le (n := 0) (m := q + effort G.r * M) (fun _ _ _ _ => trivial) (fun y => calls_add (m := 0)
    (calls_serve_two (fun x s => ?_) (h.1 _) (h.2 _) _) fun _ => calls_pure _) (by omega))
  rcases x with (z | x) | x
  · exact calls_map _ (calls_one _)
  · refine calls_map _ (Law.calls_mono (n := 0) ?_ (Nat.zero_le _))
    cases x with
    | expandA rho => simp only [Outer.look]; split_ifs <;> [exact calls_pure _; exact calls_call _ le_rfl]
    | commit gid j sd => simp only [Outer.look]; cases s.written (gid, j, sd) <;> [exact calls_call _ le_rfl; exact calls_pure _]
    | commitPad gid j sd k =>
      simp only [Outer.look]; cases s.written (gid, j, sd)
      · exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_map _ (calls_call _ le_rfl)
      · exact calls_pure _
    | _ => exact calls_call _ le_rfl
  · exact calls_sub (fun _ _ => rfl) (calls_answer x s)

theorem _root_.AllLive.Proof.cheap : Cheap := by
  intro G S A q M cnt _ own n
  have w : effort G.r + 6 ≤ G.r.work := by unfold Row.work effort; nlinarith
  have le : mine G M ≤ own := Nat.mul_le_mul_right _ (by omega)
  have sum : q + effort G.r * M + G.r.K * (9 * 2701) * G.qs + 6 ≤ n := by
    have := Nat.mul_le_mul_right (M + 2) w
    simp only [n, own]; nlinarith
  have up {I' Q' α' : Type} {R' : Q' → Type} (L : Layer (Input G) (Reply G) Output I' R' α') (c)
      (h : L.Steps isOra c (fun _ => True) (effort G.r)) : L.Own isOra c A own :=
    let o := owns _ _ _ _ _ _ _ _ L isOra c A M cnt.2; o.2.2 _ _ le (o.1 _ _ h)
  exact ⟨fun i => ⟨Law.calls_mono (calls_toKey S (calls_outer cnt) i) sum, Law.calls_mono (calls_toTarget S (calls_outer cnt) i) sum⟩,
    ⟨outer_profile, up _ _ (outer_steps _)⟩, fun j => ⟨cpa_profile j, up _ _ (cpa_steps j _)⟩⟩
end AllLive.Proof.Rel
