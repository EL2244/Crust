import Refine.AllLive.Statement.LinkRun
import Refine.AllLive.Proof.Honest.Sums
/-! # Heads on the values of a run -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed

theorem first_len (o : Stream) (n : ℕ) : (first o n).length = n := List.length_ofFn
theorem short_length (d : Dig) {k : ℕ} (h : k ≤ 3 := by decide) : (short d k).length = 32 := by simp [short]; omega
theorem body_bytes (q : Slice U8) : bytes (body q).val = (bytes q.val).drop 32 := by rw [body, Slice.from_val, bytes_drop]
theorem body_of {q : Slice U8} {h b : Bytes} (e : bytes q.val = h ++ b) (l : h.length = 32) : bytes (body q).val = b ∧ h <+: bytes q.val :=
  ⟨by rw [body_bytes, e, List.drop_left' l], e ▸ List.prefix_append ..⟩
theorem untagged_of {p : Slice U8} {b t : Bytes} (e : bytes p.val = b ++ t) (l : t.length = 32) : bytes (untagged p).val = b := by
  have := congrArg List.length e
  rw [bytes_length, List.length_append] at this
  rw [untagged, Slice.from_val, bytes_take, e, List.take_left' (by rw [Slice.length]; omega)]
theorem under_of {n k : ℕ} {nm a} {b : Fin n → Bytes} {vs : Slice (alloc.vec.Vec U8)} (l : vs.length = n)
    (e : owned vs.val = .ofFn fun i : Fin n => replyHead nm (i.val + 1) k a ++ b i) :
    Under nm k a vs ∧ ∀ ws, Stripped vs ws → ws.length = n ∧ owned ws.val = .ofFn b := by
  refine ⟨fun j hj => by rw [e, getD_ofFn _ ⟨j, l ▸ hj⟩]; exact List.prefix_append .., fun ws h => ?_⟩
  have : owned ws.val = .ofFn b := by
    rw [h, e, List.map_ofFn]; exact congrArg _ (funext fun i => List.drop_left' (first_len ..))
  exact ⟨by simpa [owned] using congrArg List.length this, this⟩
section
variable {α β γ δ : Type} {x : Result (Res α)} {out : Res β} {P : α → Prop} {p : Res α → Prop}
theorem After.gives (a : After x out P) {Q : α → Prop} (h : x ⦃ v => p v ⦄) (k : ∀ v, p v → Gives v Q) : ∃ y, Q y ∧ P y := by
  obtain ⟨res, e, a⟩ := a
  obtain ⟨y, rfl, q⟩ := k _ (at_ok h e)
  exact ⟨y, q, a⟩
theorem After.tracks (a : After x out P) {o : Option γ} {Q : α → γ → Prop} {S : β → γ → Prop} (h : x ⦃ v => p v ⦄)
    (k : ∀ v, p v → match o with | none => ∃ w, Refuses v w | some b => Gives v (Q · b))
    (j : ∀ y b, o = some b → Q y b → P y → Gives out (S · b)) :
    match (generalizing := false) o with | none => ∃ w, Refuses out w | some b => Gives out (S · b) := by
  obtain ⟨res, e, a⟩ := a
  have k := k _ (at_ok h e)
  cases o with
  | none => obtain ⟨_, w, rfl, -⟩ := k; exact ⟨_, w, a, rfl⟩
  | some b => obtain ⟨y, rfl, q⟩ := k; exact j y b rfl q a
theorem After.ok {out'} (a : After x (.Ok out' : Res β) P) : ∃ y, x = ok (.Ok y) ∧ P y := by
  obtain ⟨_ | _, e, a⟩ := a
  exacts [⟨_, e, a⟩, nomatch a]
theorem sure_turn {s : link.Session} {ready : Prop} {k n : ℕ} {vs inner} {c : Result (Res β × link.Session)}
    {T : Res β × link.Session → α → coordinator.Session → Prop} {p : Slice (alloc.vec.Vec U8) → Res α × coordinator.Session → Prop}
    {Q : α → Prop} (S : coordinator.Session → δ → Prop) {d} {b : Fin n → Bytes} (h : c ⦃ y => Turn s ready k vs inner y (T y) ⦄)
    (go : ready) (l : vs.length = n) (e : owned vs.val = .ofFn fun i : Fin n => replyHead (dig s.session) (i.val + 1) k (bytes s.list.val) ++ b i)
    (h' : ∀ ws, inner ws ⦃ z => p ws z ⦄) (k' : ∀ ws, ws.length = n → owned ws.val = .ofFn b → ∀ z, p ws z → Gives z.1 Q ∧ S z.2 d)
    (fine : ∀ y v s', T y v s' → ∃ z, y.1 = .Ok z) : Sure (steps c) fun y => ∃ v s', Q v ∧ S s' d ∧ T (.Ok y.1, y.2) v s' := by
  obtain ⟨⟨y, s₁⟩, ec, t⟩ := spec_imp_exists h
  obtain ⟨u, st⟩ := under_of l e
  rw [Turn, if_neg (not_not.2 go), if_neg (not_not.2 u)] at t
  obtain ⟨ws, res, s', w, ei, t⟩ := t
  obtain ⟨⟨v, rfl, q⟩, hs⟩ := k' ws (st _ w).1 (st _ w).2 _ (at_ok (h' ws) ei)
  obtain ⟨z, rfl⟩ := fine _ _ _ t
  exact ⟨(z, s₁), by rw [steps, OptionT.run_mk, ec, bind_tc_ok], v, s', q, hs, t⟩
end
end AllLive.Tie
