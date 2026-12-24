import Gyre.Unfiltered.Proof.AheadRun
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ahead
open Classical

variable {α β : Type} {n : ℕ}

theorem late_fresh {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ v, Late (f v)) : Late (fresh n >>= f) := h
theorem late_hash {x : Bytes} {f : Out → Circ Fq (Option α)} (h : ∀ v, Late (f v)) :
    Late (Coin.call (Op.hash x) >>= f) := h
theorem late_reveal {v : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (reveal v >>= f) := h
theorem late_discard {v : Fin n → Fq} {f : PUnit → Circ Fq (Option α)} (h : Good (f ⟨⟩)) :
    Late (discard (reveal v) >>= f) := fun _ => h
theorem late_multiply {x y l : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (multiply x y l >>= f) := h
theorem late_product {x y : Fin n → Fq} {f : (Fin n → Fq) → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (product x y >>= f) := fun _ _ => h _
theorem late_differ {x y : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (differ x y >>= f) := fun _ _ => h _
theorem late_borrow {p u b l : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)} (h : ∀ w, Good (f w)) :
    Late (borrow p u b l >>= f) := fun _ _ => h _

theorem late_prepare (A : Mat) : Late (prepare (S := Fq) A) := by
  unfold prepare
  refine late_fresh fun a => late_multiply fun square => ?_
  split
  · refine (late_fresh fun _ => late_product fun f => (late_multiply fun test => ?_).good).good
    split
    · refine (late_differ fun _ => (late_differ fun _ => (late_differ fun _ => (late_differ fun _ => ?_).good).good).good).good
      refine (late_product fun _ => (late_product fun _ => (late_reveal fun _ => ?_).good).good).good
      refine (late_product fun _ => (late_product fun _ => ?_).good).good
      refine (late_borrow fun _ => (late_borrow fun _ => (late_borrow fun _ => (late_borrow fun _ => ?_).good).good).good).good
      exact good_ret _
    · exact good_ret _
  · exact good_ret _

theorem late_finish (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) :
    Late (finish A t s1 r mu) := by
  unfold finish
  refine late_reveal fun e => (late_hash fun _ => late_hash fun _ => late_reveal fun psi => ?_).good
  refine (late_reveal fun psi' => ?_).good
  split
  · exact (late_discard (good_ret _)).good
  · exact good_ret _

theorem late_shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) : Late (shown d v lam ok) := by
  unfold shown
  refine late_discard (late_discard (late_discard ?_).good).good
  split
  · exact (late_discard (good_ret _)).good
  · exact good_ret _

theorem leaf_discard {v : Fin n → Fq} {f : PUnit → Circ Fq α} {w}
    (h : Leaf (whole Coin.call (discard (reveal v) >>= f)) w) : ∃ w', Leaf (whole Coin.call (f ⟨⟩)) w' ∧ w.2 = w'.2 := by
  obtain ⟨w', hw', rfl⟩ := leaf_map.1 h
  exact ⟨w', hw', rfl⟩

theorem shown_void {d : Vec 6 Fq} {v : View} {lam : Vec 5 Fq} {ok : Prop} {w}
    (h : Leaf (whole Coin.call (shown d v lam ok)) w) : w.2 = none := by
  unfold shown at h
  obtain ⟨w1, h1, e1⟩ := leaf_discard h
  obtain ⟨w2, h2, e2⟩ := leaf_discard h1
  obtain ⟨w3, h3, e3⟩ := leaf_discard h2
  rw [e1, e2, e3]
  split at h3
  · obtain ⟨w4, h4, e4⟩ := leaf_discard h3
    obtain rfl := leaf_pure.1 h4
    exact e4
  · obtain rfl := leaf_pure.1 h3
    rfl

def state (ts : ℕ → Attempt) (ms : List Bytes) : St := ⟨ts, ms, fun _ => none⟩

theorem state_hash (ts : ℕ → Attempt) (ms : List Bytes) : (state ts ms).hash = Coin.call := rfl

theorem flag_update (b : Bool) (ts : ℕ → Attempt) (i : ℕ) (c : Attempt) :
    (fun j => (b, Function.update ts i c j)) = Function.update (fun j => (b, ts j)) i (b, c) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem serve_eq (tr : Bytes) (fin : Bool → Ready Fq → Bytes → Coin.P Attempt) (b : Bool) (F : Finisher)
    (hF : ∀ ts ms r mu, F (state ts ms) r mu = fin b r mu >>= fun c => pure (c, state ts ms))
    (last : Forgery → St → Coin.P β) (last' : Forgery → List Bytes → Coin.P β)
    (hl : ∀ f ts ms, last f (state ts ms) = last' f ms) (p : Coin.Prog Call Call.Reply Forgery) (ts : ℕ → Attempt)
    (ms : List Bytes) : (p.serve (respond tr F) (state ts ms) >>= fun r => last r.1 r.2) =
      value (act tr fin) last' p (fun i => (b, ts i)) ms := by
  induction p generalizing ts ms with
  | ret f => exact hl f ts ms
  | coin n k ih => simp only [serve_coin, coin_bind, value, ih]
  | ask x k ih =>
    cases x with
    | hash x => simp only [serve_ask, respond, state_hash, map_def, bind_assoc, pure_def, ret_bind, value, ih]
    | step i =>
      simp only [serve_ask, respond, St.step, state_hash, map_def, bind_assoc, pure_def, ret_bind, value, act,
        List.nil_append, ← flag_update, ← ih]
      rfl
    | message i m =>
      have idle (hc : ready (ts i) = none) (e : respond tr F (.message i m) (state ts ms) = pure ([], state ts ms)) :
          ((Coin.Prog.ask (.message i m) k).serve (respond tr F) (state ts ms) >>= fun r => last r.1 r.2) =
            value (act tr fin) last' (.ask (.message i m) k) (fun i => (b, ts i)) ms := by
        simp only [serve_ask, e, pure_def, ret_bind, value, act, hc, Option.elim_none, List.nil_append,
          Function.update_eq_self, ih]
      have hi : (state ts ms).attempts i = ts i := rfl
      rcases hc : ts i with (_ | r) | _ | _
      · exact idle (by rw [hc]; rfl) (by simp only [respond, hi, hc])
      · simp only [serve_ask, respond, hi, hc, hF, St.step, state_hash, map_def, bind_assoc, pure_def, ret_bind, value,
          act, ready, Option.elim_some, Function.update_self, Function.update_idem, ← flag_update, ← ih]
        rfl
      · exact idle (by rw [hc]; rfl) (by simp only [respond, hi, hc])
      · exact idle (by rw [hc]; rfl) (by simp only [respond, hi, hc])

def fins (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Bool → Ready Fq → Bytes → Coin.P Attempt
  | false, r, mu => pure (finish A t s1 r mu)
  | true, r, mu => unset A t s1 (St.init A) r mu >>= fun c => pure c.1

theorem unset_state (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (ts : ℕ → Attempt) (ms : List Bytes) (r : Ready Fq)
    (mu : Bytes) : unset A t s1 (state ts ms) r mu = fins A t s1 true r mu >>= fun c => pure (c, state ts ms) := by
  simp only [fins, unset, bind_assoc, pure_def, ret_bind]
  rfl

theorem leaf_unset {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {r : Ready Fq} {mu : Bytes} {c : Attempt}
    (h : Leaf (fins A t s1 true r mu) c) : ∃ v lam ok, c = shown r.d v lam ok := by
  simp only [fins, unset, bind_assoc, pure_def, ret_bind] at h
  obtain ⟨⟨lam, lam', xi, u⟩, -, h⟩ := leaf_bind.1 h
  obtain ⟨o, -, h⟩ := leaf_bind.1 h
  obtain ⟨o', -, h⟩ := leaf_bind.1 h
  exact ⟨_, _, _, leaf_pure.1 h⟩

theorem same_prepare (hP : PrepareLaw) (hF : FinishLaw) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (tr : Bytes)
    (last : Forgery → List Bytes → Coin.P β) :
    Same (act tr (fins A t s1)) last (pure (false, prepare A)) (pure (true, prepare A)) := by
  refine (same_ahead false (late_prepare A).good).trans (Same.trans ?_ (same_ahead true (late_prepare A).good).symm)
  refine (Same.of_eqv ((hP A).bind_left _)).trans ?_
  rw [bind_assoc]
  refine Same.bind fun w _ => ?_
  obtain ⟨view, _ | r⟩ := w
  · exact same_void false true view
  · simp only [Option.elim_some, map_def, bind_assoc, pure_def, ret_bind]
    refine same_late false true (hidden A r.d) r (fun h mu c hc => ?_) (fun mu c hc => ?_) (fun mu w hw => ?_)
      (fun mu => ?_) view
    · obtain rfl := leaf_pure.1 hc
      exact (late_finish _ _ _ _ _).good
    · obtain ⟨v, lam, ok, rfl⟩ := leaf_unset hc
      exact (late_shown _ _ _ _).good
    · obtain ⟨c, hc, hw⟩ := leaf_bind.1 hw
      obtain ⟨v, lam, ok, rfl⟩ := leaf_unset hc
      exact shown_void hw
    · simp only [fins, bind_assoc, pure_def, ret_bind]
      exact hF A t s1 (St.init A) r mu

end Gyre.Unfiltered.Ahead

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Ahead

theorem hopAhead : PrepareLaw → FinishLaw → HopAhead := by
  intro hP hF p A rho t s1
  refine Eqv.prob (Eqv.bind_right fun o _ => ?_) _
  have real := serve_eq (take 64 o) (fins A t s1) false (realFin A t s1) (fun _ _ _ _ => rfl) (wins A rho t)
    (fun f ms => wins A rho t f (state (fun _ => prepare A) ms)) (fun _ _ _ => rfl) p (fun _ => prepare A) []
  have late := serve_eq (take 64 o) (fins A t s1) true (unset A t s1) (unset_state A t s1) (wins A rho t)
    (fun f ms => wins A rho t f (state (fun _ => prepare A) ms)) (fun _ _ _ => rfl) p (fun _ => prepare A) []
  exact (Eqv.of_eq real).trans ((value_congr p [] fun _ => same_prepare hP hF A t s1 _ _).trans (Eqv.of_eq late.symm))

end Gyre.Unfiltered
