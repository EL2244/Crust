import Sylvanite.Proof.Math.Cost.LayerKit
/-! Rules for a whole layer: its coins and its cost. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy
variable {Q Q' G G' κ κ' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}
  {RG' : G' → Type}

namespace Words
variable {t : Q → Prop} {t' : Q' → Prop}

theorem bind {c : Comp Q R α} {k : α → Comp Q R β} (h : Words t c) (hk : ∀ a, Words t (k a)) :
    Words t (c >>= k) := by
  induction h with
  | pure a => exact hk a
  | query q f _ ih => exact .query q _ ih
  | word q f e _ ih => exact .word q (fun r w => f r w >>= k) e ih

theorem map {c : Comp Q R α} (h : Words t c) (f : α → β) : Words t (f <$> c) :=
  h.bind fun _ => .pure _
theorem ask (q : Q) : Words t (Comp.ask q : Comp Q R _) := .query _ _ fun _ => .pure _

theorem of_det {c : Comp Q R α} (h : c.Det) : Words t c := by
  induction h with
  | pure a => exact .pure a
  | query q k _ ih => exact .query q k ih

/-- Handlers that pass ticks on. -/
theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, Words t' (h q s))
    (ht : ∀ q s, t q → ∃ (q' : Q') (f : R' q' → R q × σ), t' q' ∧ h q s = .query q' fun r => .pure (f r))
    {c : Comp Q R α} (hc : Words t c) (s : σ) : Words t' (c.sim h s) := by
  induction hc generalizing s with
  | pure a => exact .pure _
  | query q k _ ih => exact (hh q s).bind fun o => ih _ _
  | word q k e _ ih =>
    obtain ⟨q', f, e', eh⟩ := ht q s e
    rw [sim_query, eh]
    exact .word q' (fun r w => (k (f r).1 w).sim h (f r).2) e' fun r w => ih _ _ _

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, Words t' (g q)) {c : Comp Q R α} (hc : c.Det) :
    Words t' (c.subst g) := by
  induction hc with
  | pure a => exact .pure _
  | query q k _ ih => exact (hg q).bind ih
end Words

theorem det_tree (f : Code α) (n L) : (f.tree n L).Det := by
  induction n generalizing L with
  | zero =>
    unfold Code.tree; dsimp only; split
    · exact .pure _
    · split <;> first | exact .pure _ | exact .query _ _ fun _ => .pure _ | omega
  | succ n ih =>
    unfold Code.tree; dsimp only; split
    · exact .pure _
    split
    · exact .query _ _ fun _ => .pure _
    · rename_i e; cases e; exact .query _ _ fun _ => ih _
    · exact .pure _

/-- All operations of the environment draw only paid words. -/
structure Env.Paid (E : Env Q R) (t : Q → Prop) : Prop where
  tick : ∀ n, Words t (E.tick n)
  word : Words t E.word
  hash : ∀ b, Words t (E.hash b)
  run : ∀ {α} b (f : Code α), Words t (E.run b f)
  put : ∀ b v, Words t (E.put b v)
  mark : Words t E.mark
  undo : Words t E.undo
  ask : ∀ m, Words t (E.ask m)

namespace Env.Paid
variable {E : Env Q R} {t : Q → Prop} (h : E.Paid t) (P : Program)

theorem andThen {c : Comp Q R (Option α)} {k : α → Comp Q R (Option β)} (hc : Words t c)
    (hk : ∀ a, Words t (k a)) : Words t (Env.andThen c k) :=
  hc.bind fun o => by cases o; exacts [.pure _, hk _]

include h
theorem words (n) : Words t (E.words n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact h.word.bind fun _ => ih.map _

theorem go (n s b m ws) : Words t (E.go P n s b m ws) := by
  induction n generalizing s b m ws with
  | zero => exact .pure _
  | succ n ih =>
    rw [Env.go]
    refine (h.tick _).bind fun _ => ?_
    split
    · split
      · refine andThen (h.run _ _) ?_
        rintro ⟨s, a⟩
        cases a with
        | Draw k b => exact (h.words _).bind fun _ => ih ..
        | Ask a => exact (h.tick _).bind fun _ => andThen (h.ask _) fun _ => ih ..
        | Echo a => exact ih ..
        | Put b v => exact andThen (h.put ..) fun _ => ih ..
        | Mark => exact andThen h.mark fun _ => ih ..
        | Undo => exact andThen h.undo fun _ => ih ..
        | Return a => exact (h.tick _).map _
      · exact .pure _
    · exact .pure _

theorem serve (C : Codec G RG) (q s) : Words t (E.serve P C q s) := by
  have a : ∀ q s, Words t (E.answer P C q s) := fun q s => by
    cases s; exacts [.pure _, (h.go P ..).map _]
  rcases q with (n | b) | q
  · exact (h.tick _).map _
  · simp only [Env.serve]; split; exacts [(h.hash _).map _, a ..]
  · exact a ..
end Env.Paid

namespace Layer
variable (L : Layer G RG G' RG' κ κ' α β)

theorem finish_words (h : L.env.Paid isTick) (ms n s) : Words isTick (L.finish ms n s) := by
  induction ms generalizing s with
  | cons m ms ih => rw [finish]; exact Env.Paid.andThen (h.go ..) fun _ => (ih _).map _
  | nil =>
    induction n generalizing s with
    | zero => rw [finish]; exact .pure _
    | succ n ih =>
      rw [finish]
      refine Env.Paid.andThen (h.go ..) fun _ => ?_
      split; exacts [.pure _, (ih _).map _]

theorem run_words (h : L.env.Paid isTick) {A : κ → timed.Adv G RG (Option α)}
    (hA : ∀ k, Words isTick (A k)) (k) : Words isTick (L.run A k) := by
  refine Env.Paid.andThen (h.go ..) fun o => (Words.sim (h.serve _ _) ?_ (hA _) _).bind ?_
  · rintro ((n | b) | q) s e
    · exact ⟨.inl (.inl n), fun _ => ((), s), e, rfl⟩
    all_goals exact e.elim
  · rintro ⟨_ | a, _ | s⟩
    exacts [.pure _, .pure _, .pure _, (L.finish_words h ..).map _]

/-- **Cost of a layer.** `I m s`: the state is sound and has room for `m` more of the budget `v`. A
call `q` of weight `w q` costs as much in the weight `w'` below; calls with `u q ≠ 0` are not made. -/
theorem run_bound {w v u : (timed.E ⊕ Bytes) ⊕ G → ℕ} {w' : (timed.E ⊕ Bytes) ⊕ G' → ℕ}
    (I : ℕ → L.P.σ → Prop) (hI : ∀ m m' s, m ≤ m' → I m' s → I m s) {Pa : α → Prop} {Pb : β → Prop}
    {c₀ c₁ n m : ℕ} {A : κ → timed.Adv G RG (Option α)} {k : κ'}
    (start : (L.env.go L.P Env.fuel L.P.init false (0#u8, L.start k) []).Bound w' c₀
      fun o => ∃ s r, o = some (s, r) ∧ I m s)
    (step : ∀ q s m, u q = 0 → I (v q + m) s → (L.env.serve L.P L.C q (some s)).Bound w' (w q)
      fun o => ∃ s', o.2 = some s' ∧ I m s')
    (fin : ∀ a s, Pa a → I 0 s → (L.finish (L.out a) (2 ^ 128) s).Bound w' c₁
      fun o => ∃ r, o = some r ∧ Pb (L.result r))
    (hA : ∀ k, (A k).Bound w n fun o => ∃ a, o = some a ∧ Pa a) (hv : ∀ k, (A k).Cost v m)
    (hu : ∀ k, (A k).Cost u 0) :
    (L.run A k).Bound w' (c₀ + n + c₁) fun o => ∃ b, o = some b ∧ Pb b := by
  have main : ∀ {γ} {c : timed.Adv G RG γ} {n m P s}, c.Bound w n P → c.Cost v m → c.Cost u 0 → I m s →
      (c.sim (L.env.serve L.P L.C) (some s)).Bound w' n fun o => P o.1 ∧ ∃ s', o.2 = some s' ∧ I 0 s' := by
    intro γ c
    induction c with
    | pure a => exact fun h _ _ i => ⟨h, _, rfl, hI _ _ _ (Nat.zero_le _) i⟩
    | query q f ih =>
      intro n m P s h hv hu i
      obtain ⟨v1, v2⟩ := hv.of_query
      obtain ⟨u1, u2⟩ := hu.of_query
      refine (step q s (m - v q) (by omega) (by rwa [Nat.add_sub_cancel' v1])).bind (m := n - w q) ?_
        (by have := h.1; omega)
      rintro ⟨r, _⟩ ⟨s', rfl, i'⟩
      exact ih r (h.2 r) (v2 r) (by simpa using u2 r) i'
    | sample p f ih => exact fun h hv hu i b => ih b (h b) (hv.of_sample b) (hu.of_sample b) i
  refine start.bind (m := n + c₁) ?_ (by omega)
  rintro _ ⟨s, r, rfl, i⟩
  refine (main (hA _) (hv _) (hu _) i).bind (m := c₁) ?_ le_rfl
  rintro ⟨_, _⟩ ⟨⟨a, rfl, pa⟩, s', rfl, i'⟩
  exact (fin a s' pa i').map _ (by rintro _ ⟨r, rfl, h⟩; exact ⟨_, rfl, h⟩)

end Layer
end Sylvanite.Cost
