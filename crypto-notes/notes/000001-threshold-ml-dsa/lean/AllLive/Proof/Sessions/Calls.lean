import AllLive.Proof.Sessions.Via
/-! # Counts of calls in the session games and in the code of the protocol -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
variable {G : Setting} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {n k : ℕ}

theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p k) (l : k ≤ n) (h' : ∀ a, Law.Calls c (f a) (n - k)) :
    Law.Calls c (p >>= f) n := calls_le h h' (by omega)
theorem calls_map {p : Prog Q R α} (f : α → β) (h : Law.Calls c p n) : Law.Calls c (f <$> p) n := Law.calls_map.2 h
theorem calls_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Law.Calls c p n) (h' : ∀ b, Law.Calls c (f b) n) :
    Law.Calls c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem calls_each_sum {j : ℕ} {f : Fin j → Prog Q R α} {w : Fin j → ℕ} (h : ∀ i, Law.Calls c (f i) (w i)) :
    Law.Calls c (each j f) (∑ i, w i) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact calls_le (h 0) (fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by rw [Fin.sum_univ_succ]; omega)
theorem sum_wanted {j : ℕ} {want : Finset (Fin j)} (h : #want ≤ 2) (n : ℕ) : ∑ i, (if i ∈ want then n else 0) ≤ 2 * n := by
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h
theorem calls_sub {c' : Q → Bool} (hc : ∀ x, c' x → c x) {p : Prog Q R α} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have l : (c' x).toNat ≤ (c x).toNat := by cases e : c' x <;> simp [*, hc x]
    exact ⟨l.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem calls_serve {p : Prog Q' R' α} {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hp : Law.Calls (fun _ => true) p n)
    (hh : ∀ x s, Law.Calls c (h x s) 1) (s : σ) : Law.Calls c (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; simp at this ⊢; omega)

section Hash
variable {hash : Bytes → Prog Q R Out} (hh : ∀ y, Law.Calls c (hash y) 1)
include hh
theorem calls_digest (pk : PK) (msg : Bytes) : Law.Calls c (digest hash pk msg) 2 := by
  unfold digest; exact calls_then (hh _) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_recompute (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (recompute hash pk msg s) 3 := by
  unfold recompute; exact calls_then (calls_digest hh pk msg) (by omega) fun _ => calls_then (hh _) (by omega) fun _ => calls_pure _
theorem calls_accepts (ω : ℕ) (pk : PK) (msg : Bytes) (s : Sig) : Law.Calls c (accepts hash ω pk msg s) 4 := by
  unfold accepts verify
  exact calls_then (calls_then (calls_recompute hh pk msg s) (by omega) fun _ => calls_then (n := 1) (hh _) (by omega) fun _ =>
    calls_pure _) le_rfl fun _ => calls_pure _
theorem calls_steer (r : Row) (A t mu w) : Law.Calls c (r.steer hash A t mu w) 16 := by
  unfold Row.steer
  exact calls_then (calls_each fun _ => calls_map _ (hh _)) (by omega) fun _ =>
    calls_then (calls_each fun _ => calls_map _ (hh _)) (by omega) fun _ => calls_pure _
end Hash

/-! ## Code with the kept records -/
structure KC (c : Q → Bool) (p : KS G R α) (n : ℕ) : Prop where run : ∀ K, Law.Calls c (p K) n
namespace KC
theorem mono {p : KS G R α} (h : KC c p n) (l : n ≤ k) : KC c p k := ⟨fun K => Law.calls_mono (h.run K) l⟩
theorem pure' (a : α) : KC c (pure a : KS G R α) n := ⟨fun _ => trivial⟩
theorem bind {p : KS G R α} {f : α → KS G R β} (h : KC c p n) (h' : ∀ a, KC c (f a) k) : KC c (p >>= f) (n + k) :=
  ⟨fun K => calls_add (p := p K) (h.run K) fun r => (h' r.1).run r.2⟩
theorem map {p : KS G R α} (f : α → β) (h : KC c p n) : KC c (f <$> p) n :=
  ⟨fun K => calls_add (p := p K) (m := 0) (h.run K) fun _ => trivial⟩
theorem modify' (f : Kept G → Kept G) : KC c (modify f : KS G R Unit) 0 := ⟨fun _ => trivial⟩
theorem up {p : Prog Q R α} (h : Law.Calls c p n) : KC c (up p : KS G R α) n := ⟨fun _ => calls_map _ h⟩
theorem ite {p p' : KS G R α} {b : Prop} {_ : Decidable b} (h : KC c p n) (h' : KC c p' n) : KC c (if b then p else p') n := by
  split_ifs <;> assumption
theorem elim {o : Option β} {p : KS G R α} {f : β → KS G R α} (h : KC c p n) (h' : ∀ b, KC c (f b) n) :
    KC c (o.elim p f) n := by cases o <;> [exact h; exact h' _]
theorem each_sum {j : ℕ} {f : Fin j → KS G R α} {w : Fin j → ℕ} (h : ∀ i, KC c (f i) (w i)) : KC c (each j f) (∑ i, w i) := by
  induction j with
  | zero => exact pure' _
  | succ j ih =>
    exact ((h 0).bind fun _ => bind (k := 0) (ih fun i => h i.succ) fun _ => pure' _).mono (by rw [Fin.sum_univ_succ]; omega)
theorem each {j : ℕ} {f : Fin j → KS G R α} (h : ∀ i, KC c (f i) n) : KC c (each j f) (j * n) :=
  (each_sum h).mono (by simp)
end KC
/-- Bounds on the marked calls of a way to answer. -/
structure Sim.Few (m : Sim G R) (c : Q → Bool) : Prop where
  h : ∀ b w x, Law.Calls c (m.h b w x) 2
  f : ∀ y, Law.Calls c (m.f y) 1
  close : ∀ b g i n, Law.Calls c (m.close b g i n) (4 * G.r.K + 4)
  shown : ∀ a, Law.Calls c (m.shown a) 4
  test : ∀ b g i a lb, Law.Calls c (m.test b g i a lb) (2 * G.r.K + 4)
  mask : ∀ b i s lb k v K, Law.Calls c (m.mask b i s lb k v K) G.r.N
variable {m : Sim G R} (hm : m.Few c) (b : Fixed G)
include hm
theorem kc_ask (x) : KC c (ask m b x) 2 := ⟨fun _ => calls_map _ (hm.h ..)⟩
theorem kc_noted (x d) : KC c (noted m b x d) 2 := ⟨fun _ => calls_map _ (hm.h ..)⟩
theorem kc_opens (g j sd) : KC c (opens m b g j sd) 2 := ⟨fun _ => calls_map _ (hm.h ..)⟩
theorem kc_onF {p : P α} (h : Law.Calls (fun _ => true) p n) : KC c (onF (G := G) m p) n :=
  ⟨calls_serve h fun y _ => calls_map _ (hm.f y)⟩
theorem kc_known (i lb k) : KC c (known m b i lb k) (G.r.N * 2) :=
  .bind (k := 0) (.each fun _ => .ite (.map _ (kc_ask hm b _)) (.pure' _)) fun _ => .pure' _
theorem kc_dealing (ek) : KC c (dealing m b ek) (G.r.N * 4 + (G.r.N * 2 + 0)) := by
  refine .bind (.each fun _ => (KC.bind (n := 0) (k := 2 + (2 + 0)) (.up (calls_sample _)) fun _ => .ite (.bind (kc_ask hm b _) fun _ =>
    .bind (kc_ask hm b _) fun _ => .pure' _) (.map _ (.up (calls_sample _))))) fun _ => .bind (.each fun _ => ?_) fun _ => .pure' _
  exact kc_ask hm b _
theorem kc_step (x s) : KC c (step m b x s) (effort G.r) := by
  unfold effort
  cases x with
  | deal ek => rw [step]; exact .ite (.pure' _) (.ite (.map _ ((kc_dealing hm b _).mono (by omega))) (.pure' _))
  | load i p =>
    rw [step]; split
    · exact .ite (.map _ ((kc_ask hm b _).mono (by omega))) (.pure' _)
    · exact .pure' _
  | commit i =>
    rw [step]; split
    · exact .ite ((KC.bind (k := 0) (.up (hm.close ..)) fun _ => .elim (.pure' _) fun _ =>
        .bind (k := 0) (.modify' _) fun _ => .pure' _).mono (by omega)) (.pure' _)
    · exact .pure' _
  | reveal n ctx msg cms sum =>
    rw [step]; split
    · exact .ite (.ite ((KC.bind (kc_onF hm (calls_digest calls_one ..)) fun _ => .bind (kc_noted hm b _ _) fun _ =>
        .bind (k := 0) (.up (hm.shown _)) fun _ => .bind (k := 0) (.modify' _) fun _ => .pure' _).mono (by omega)) (.pure' _)) (.pure' _)
    · exact .pure' _
  | flag n sds =>
    rw [step]; split
    · refine KC.mono (n := G.r.N * 2 + (G.r.N * (G.r.K * 2) + (G.r.K * 16 + (2 + (2 * G.r.K + 4 + 0))))) ?_ (by nlinarith)
      refine .bind (.each fun _ => kc_opens hm b _ _ _) fun _ => .ite (.bind (.each fun _ => .each fun _ => ?_) fun _ =>
        .bind (.each fun _ => .up (calls_steer hm.f ..)) fun _ => .bind (kc_noted hm b _ _) fun _ =>
          .bind (.up (hm.test ..)) fun _ => .elim (.pure' _) fun _ => .bind (k := 0) (.modify' _) fun _ => .pure' _) (.pure' _)
      exact kc_ask hm b _
    · exact .pure' _
  | respond n want =>
    rw [step]; split
    · split_ifs with w
      · refine (KC.bind (k := 0) (.each_sum (w := fun k => if k ∈ want then G.r.N * 2 + G.r.N else 0) fun k => ?_)
          fun _ => .pure' _).mono ((sum_wanted w.2.1 _).trans (by omega))
        split
        · split_ifs
          · exact .bind (kc_known hm b _ _ _) fun _ => .map _ ⟨fun _ => hm.mask ..⟩
          · exact .pure' _
        · exact .pure' _
      · exact .pure' _
    · exact .pure' _
theorem calls_reply (x : Req G) (s) : Law.Calls c (reply m (.inr x) s) (effort G.r) := calls_map _ ((kc_step hm ..).run _)
theorem calls_final (sharp o s) : Law.Calls c (final m sharp o s) (effort G.r) :=
  calls_map _ (((kc_onF hm (calls_accepts calls_one ..)).mono (by unfold effort; omega)).run _)
omit hm in
theorem calls_begin (σ) : Law.Calls c (begin σ : Prog Q R (Input G × All G)) n := fun _ _ _ _ _ _ => trivial
end AllLive.Proof
