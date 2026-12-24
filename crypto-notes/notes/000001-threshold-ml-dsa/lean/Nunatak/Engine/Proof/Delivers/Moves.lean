import Nunatak.Engine.Statement.Attempts
import Nunatak.Engine.Proof.Delivers.Turns
/-! # What a step of signing can change

A step on one attempt stores that attempt and its nonce with other marks, messages and challenges, and may end a party's
session. So it keeps the values of all records, all other attempts, and each free nonce of another attempt. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

variable {M : EtaMac}
/-- The values of an attempt that signing never changes. -/
def fixedOf (t : Protocol.AttemptRec M) := (t.batch, t.nonce, t.P, t.eta, t.maskedW1, t.key, t.tag)
/-- The values of a nonce that signing never changes. -/
def valuesOf (n : Protocol.NonceRec) := (n.roles, n.X, n.g)
/-- The state `st'` follows `st` by a step on attempt `i`, which gives `E₁` no new message but one that meets `μ`. -/
def Moves (μ : Bytes → Prop) (i : ℕ) (st st' : Protocol.State M) : Prop :=
  ∃ u, (u = st ∨ ∃ t n t' n' more, st.find i = some (t, n) ∧ fixedOf t' = fixedOf t ∧ valuesOf n' = valuesOf n ∧
    (∀ m, t'.message 0 = some m → t.message 0 = some m ∨ μ m) ∧ u = st.put i t' n' more) ∧ (st' = u ∨ ∃ p, st' = u.endSession p)
variable {μ : Bytes → Prop}
theorem Moves.stay (i : ℕ) (st : Protocol.State M) : Moves μ i st st := ⟨st, .inl rfl, .inl rfl⟩
theorem Moves.abort (i : ℕ) (st : Protocol.State M) (c roles j) : Moves μ i st (st.abort c roles j) := by
  unfold Protocol.State.abort
  split
  exacts [.stay i st, ⟨st, .inl rfl, .inr ⟨_, rfl⟩⟩]
theorem Moves.put {i : ℕ} {st : Protocol.State M} {t t' n n'} (h : st.find i = some (t, n)) (more)
    (h1 : fixedOf t' = fixedOf t) (h2 : valuesOf n' = valuesOf n) (h3 : ∀ m, t'.message 0 = some m → t.message 0 = some m ∨ μ m) :
    Moves μ i st (st.put i t' n' more) := ⟨_, .inr ⟨t, n, t', n', more, h, h1, h2, h3, rfl⟩, .inl rfl⟩
theorem Moves.putAbort {i : ℕ} {st : Protocol.State M} {t t' n n'} (h : st.find i = some (t, n)) (more) (c roles j)
    (h1 : fixedOf t' = fixedOf t) (h2 : valuesOf n' = valuesOf n) (h3 : ∀ m, t'.message 0 = some m → t.message 0 = some m ∨ μ m) :
    Moves μ i st ((st.put i t' n' more).abort c roles j) := by
  unfold Protocol.State.abort
  split
  exacts [.put h more h1 h2 h3, ⟨_, .inr ⟨t, n, t', n', more, h, h1, h2, h3, rfl⟩, .inr ⟨_, rfl⟩⟩]
theorem leaves_any {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)

theorem leaves_forall {Q α ι : Type} {R : Q → Type} {P : ι → α → Prop} {p : Prog Q R α} (h : ∀ i, Leaves (P i) p) :
    Leaves (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b fun i => h i b
  | ask x k ih => exact fun b => ih b fun i => h i b

/-- The attempt that a step of signing names; the asks of the ideal preprocessing are no steps. -/
def stepOn : Protocol.Ask M → Option ℕ
  | .step1 j _ | .step2 j _ _ | .step3 j _ | .step4 j _ | .step5 j _ | .close j | .skip j _ => some j
  | .abandon _ => some 0
  | _ => none
theorem moves [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    {x : Protocol.Ask M} {i : ℕ} (hx : stepOn x = some i) (st : Protocol.State M) :
    Leaves (fun r => Moves (fun m => x = .step1 i m) i st r.2) (Protocol.parties W c a s piece (.inr x) st) := by
  cases x <;> cases hx
  case abandon p => exact ⟨st, .inl rfl, .inr ⟨p, rfl⟩⟩
  all_goals
    simp only [Protocol.parties]
    split
    · exact .stay _ st
    rename_i t n f
    repeat' first
      | exact Moves.stay _ st
      | exact Moves.abort _ st _ _ _
      | exact Moves.put f _ rfl rfl fun _ => .inl
      | exact Moves.put f _ rfl rfl fun _ e => .inr (congrArg _ (Option.some.inj e))
      | exact Moves.putAbort f _ _ _ _ rfl rfl fun _ => .inl
      | refine leaves_any _ fun _ => ?_
      | split

theorem find_iff {st : Protocol.State M} {j : ℕ} {t n} :
    st.find j = some (t, n) ↔ st.attempts[j]? = some t ∧ st.nonces[t.nonce]? = some n := by
  simp only [Protocol.State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _, h2, e1, e2⟩ => by subst e1 e2; exact ⟨h1, h2⟩, fun h => ⟨t, h.1, n, h.2, rfl, rfl⟩⟩
theorem endBy_free {n : Protocol.NonceRec} (h : Free n) (p : Party) : n.endBy p = n := by
  obtain ⟨r, X, g, l, sp⟩ := n
  simp only [Protocol.NonceRec.endBy, Protocol.NonceRec.mk.injEq, true_and]
  exact ⟨funext fun i => by rw [show l i = none from (h i).1, ite_self], funext fun i => if_neg fun c => c.2 (h i).1⟩
namespace Moves
variable {i : ℕ} {st st' : Protocol.State M} (h : Moves μ i st st')
include h
theorem nonces : st'.nonces.map valuesOf = st.nonces.map valuesOf := by
  obtain ⟨u, h1, h2⟩ := h
  have e : u.nonces.map valuesOf = st.nonces.map valuesOf := by
    rcases h1 with rfl | ⟨t, n, t', n', more, f, e1, e2, -, rfl⟩
    · rfl
    · obtain ⟨hl, hn⟩ := List.getElem?_eq_some_iff.1 (find_iff.1 f).2
      rw [Protocol.State.put, List.map_set, e2, show t'.nonce = t.nonce from congrArg (·.2.1) e1, ← hn, ← List.map_set,
        List.set_getElem_self]
  rcases h2 with rfl | ⟨p, rfl⟩
  · exact e
  · rw [← e, Protocol.State.endSession, List.map_map]; rfl
theorem attempts : st'.attempts.map fixedOf = st.attempts.map fixedOf ∧ ∀ j ≠ i, st'.attempts[j]? = st.attempts[j]? := by
  obtain ⟨u, h1, h2⟩ := h
  have e : u.attempts.map fixedOf = st.attempts.map fixedOf ∧ ∀ j ≠ i, u.attempts[j]? = st.attempts[j]? := by
    rcases h1 with rfl | ⟨t, n, t', n', more, f, e1, e2, -, rfl⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
    · obtain ⟨hl, hn⟩ := List.getElem?_eq_some_iff.1 (find_iff.1 f).1
      refine ⟨?_, fun j hj => List.getElem?_set_ne hj.symm⟩
      rw [Protocol.State.put, List.map_set, e1, ← hn, ← List.map_set, List.set_getElem_self]
  rcases h2 with rfl | ⟨p, rfl⟩ <;> exact e
theorem free {k : ℕ} {n : Protocol.NonceRec} (away : ∀ t, st.attempts[i]? = some t → t.nonce ≠ k) (hn : st.nonces[k]? = some n)
    (hf : Free n) : st'.nonces[k]? = some n := by
  obtain ⟨u, h1, h2⟩ := h
  have e : u.nonces[k]? = some n := by
    rcases h1 with rfl | ⟨t, m, t', n', more, f, e1, e2, -, rfl⟩
    · exact hn
    · exact (List.getElem?_set_ne ((congrArg (·.2.1) e1).trans_ne (away t (find_iff.1 f).1))).trans hn
  rcases h2 with rfl | ⟨p, rfl⟩
  · exact e
  · rw [Protocol.State.endSession, List.getElem?_map, e, Option.map_some, endBy_free hf]
theorem message (ok : ∀ t, st.attempts[i]? = some t → ∀ m, t.message 0 = some m → μ m) :
    ∀ t, st'.attempts[i]? = some t → ∀ m, t.message 0 = some m → μ m := by
  obtain ⟨u, h1, h2⟩ := h
  have e : ∀ t, u.attempts[i]? = some t → ∀ m, t.message 0 = some m → μ m := by
    rcases h1 with rfl | ⟨t, n, t', n', more, f, -, -, e3, rfl⟩
    · exact ok
    · intro t'' ht m hm
      rw [Protocol.State.put, List.getElem?_set_self (List.getElem?_eq_some_iff.1 (find_iff.1 f).1).1] at ht
      obtain rfl := Option.some.inj ht
      exact (e3 m hm).elim (ok t (find_iff.1 f).1 m) id
  rcases h2 with rfl | ⟨p, rfl⟩ <;> exact e
theorem mono {μ' : Bytes → Prop} (i' : ∀ m, μ m → μ' m) : Moves μ' i st st' := by
  obtain ⟨u, h1, h2⟩ := h
  exact ⟨u, h1.imp_right fun ⟨t, n, t', n', more, a, b, c, d, e⟩ =>
    ⟨t, n, t', n', more, a, b, c, fun m hm => (d m hm).imp_right (i' m), e⟩, h2⟩
theorem nonce_at {k : ℕ} {n : Protocol.NonceRec} (hn : st.nonces[k]? = some n) :
    ∃ n', st'.nonces[k]? = some n' ∧ valuesOf n' = valuesOf n := by
  have := congrArg (·[k]?) h.nonces
  simp only [List.getElem?_map, hn, Option.map_some] at this
  exact Option.map_eq_some_iff.1 this
theorem away {k : ℕ} (away : ∀ t, st.attempts[i]? = some t → t.nonce ≠ k) : ∀ t, st'.attempts[i]? = some t → t.nonce ≠ k := by
  intro t ht
  have := congrArg (·[i]?) h.attempts.1
  simp only [List.getElem?_map, ht, Option.map_some] at this
  obtain ⟨t', e1, e2⟩ := Option.map_eq_some_iff.1 this.symm
  exact (congrArg (·.2.1) e2).symm.trans_ne (away t' e1)
theorem trueRecords {A : Mat} {piece : Party → ModPair} (tr : TrueRecords A piece st) : TrueRecords A piece st' := by
  refine ⟨fun n hn => ?_, fun t ht => ?_⟩
  · obtain ⟨n', h1, h2⟩ := List.mem_map.1 (h.nonces ▸ List.mem_map_of_mem (f := valuesOf) hn)
    simp only [valuesOf, Prod.mk.injEq] at h2
    rw [← h2.2.2, ← h2.2.1]; exact tr.1 n' h1
  · obtain ⟨t', h1, h2⟩ := List.mem_map.1 (h.attempts.1 ▸ List.mem_map_of_mem (f := fixedOf) ht)
    obtain ⟨n, e1, e2⟩ := tr.2 t' h1
    obtain ⟨n', e3, e4⟩ := h.nonce_at e1
    simp only [fixedOf, valuesOf, Prod.mk.injEq] at h2 e4
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2
    refine ⟨n', a2 ▸ e3, ?_⟩
    rw [e4.1, e4.2.1, e4.2.2, ← a1, ← a3, ← a4, ← a5, ← a6, ← a7]
    exact e2
end Moves

variable {F : Field₂}
theorem on_world {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (o : (z : Z') → V' z) {P : α → Prop} {p : Prog Z V α}
    (h : Leaves P p) : On o P (p.via fun y => call (R := Two V V') (Sum.inl y)) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v _ => ih v (h v)
theorem eng_sign [EarlyRule] (G : Ctx F M) (W : World) {x : Protocol.Ask M} {i : ℕ} (hx : stepOn x = some i) (z : RState F M)
    (st : Protocol.State M) : G.eng W (.inr (.sign x)) (z, st) = (fun r => (r.1, z, r.2)) <$> (G.hk W).sign x st := by
  cases x <;> first | rfl | cases hx
theorem Recorded.kept {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey} {z : RState F M} {st st' : Protocol.State M}
    (h : st'.nonces.map valuesOf = st.nonces.map valuesOf) {roles y} (hy : Recorded Fpr key z st roles y) :
    Recorded Fpr key z st' roles y := by
  obtain ⟨k, n, h1, h2, h3⟩ := hy
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map, h2, Option.map_some] at this
  obtain ⟨n', e1, e2⟩ := Option.map_eq_some_iff.1 this
  simp only [valuesOf, Prod.mk.injEq] at e2
  exact ⟨k, n', h1, e1, by rw [e2.1, e2.2.1, e2.2.2]; exact h3⟩
theorem signingKeeps : SigningKeeps := by
  intro _ W F M c Fpr key a s piece x z st
  refine leaves_aside _ fun o => ?_
  rw [Net.ask, serve_call]
  by_cases ha : ∃ p, x = .abandon p
  · obtain ⟨p, rfl⟩ := ha
    have h : Moves (fun _ => True) 0 st (st.endSession p) := ⟨st, .inl rfl, .inr ⟨p, rfl⟩⟩
    refine ⟨rfl, fun _ _ => Recorded.kept h.nonces, h.trueRecords, fun _ _ => rfl, fun k n hn hf _ => ?_⟩
    show (st.nonces.map (·.endBy p))[k]? = _
    rw [List.getElem?_map, hn, Option.map_some, endBy_free hf]
  cases hx : stepOn x with
  | none => cases x <;> first | exact ⟨rfl, fun _ _ h => h, id, fun _ _ => rfl, fun _ _ h _ _ => h⟩ | cases hx
  | some i =>
    have hi : attemptOf x = some i := by cases x <;> first | exact hx | exact absurd ⟨_, rfl⟩ ha
    exact (congrArg (On o _) (eng_sign ⟨c, a, s, piece, Fpr, key⟩ W hx z st)).mpr ((on_map o).2 (on_world o
      (leaves_mono (moves W c a s piece hx st) fun r h => ⟨rfl, fun _ _ => Recorded.kept h.nonces, h.trueRecords,
        fun j hj => h.attempts.2 j fun e => hj (e ▸ hi), fun k n hn hf away => h.free (away i hi) hn hf⟩)))
end Nunatak.Engine.Delivery
