import Gyre.Keyed.Quantum.Proof.RedrawDeal
/-! # The two kinds of moves, and what each leaves -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

theorem Path.and_leaves {Q α : Type} {R : Q → Type} {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post P : α → Prop} {c : Prog Q R α}
    (h : Path ok ans post c) (h' : Leaves P c) : Path ok ans (fun a => post a ∧ P a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h.1, fun r a => ih r (h.2 r a) (h' r)⟩
/-- The addresses that have disclosed, after a move. -/
def openedAfter (mv : Move p π) (m : Mem p π) (o : Sent p π) : List (Address p) :=
  if mv matches .disclose .. ∧ o.keys ≠ [] then ((m.state.procs[mv.proc]?).bind fun x => x.batch.map (·.sid, x.party)).toList ++ m.opened
  else m.opened
variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (ν : ℕ → Digest)
  (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The code of a move that is no dealing. -/
def otherCode (mv : Move p π) (m : Mem p π) : Code p π (Sent p π × State p π) :=
  if g.val < 2 then drive enc mat Γ H E z.public mv m.state else sieve Γ H E m mv >>= fun mv' => drive enc mat Γ H E z.public mv' m.state
def otherAt (mv : Move p π) (m : Mem p π) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  (fun y => (y.1.1.1, { m with state := y.1.1.2, book := y.2, opened := openedAfter mv m y.1.1.1 }, y.1.2)) <$>
    inside z ν (g = 3) m (logged (otherCode g z enc mat Γ H E mv m) l)
/-- The move is no dealing that runs. -/
def NoDeal (mv : Move p π) (t : State p π) : Prop := ∀ n M a o, mv = .deal n M a o → t.record = none ∨ t.procs[n]? = none
theorem moveAt_cases (mv : Move p π) (m : Mem p π) :
    (∃ n M a o c x, mv = .deal n M a o ∧ m.state.record = some c ∧ m.state.procs[n]? = some x ∧
      ∀ g ω l, moveAt g z ω enc mat Γ H E mv m l = dealAt g z ω enc c n x M a o m l) ∨
    (NoDeal mv m.state ∧ ∀ g ω l, moveAt g z ω enc mat Γ H E mv m l = otherAt g z (nth ω.2) enc mat Γ H E mv m l) := by
  by_cases h : ∃ n M a o c x, mv = .deal n M a o ∧ m.state.record = some c ∧ m.state.procs[n]? = some x
  · obtain ⟨n, M, a, o, c, x, rfl, hr, hx⟩ := h
    exact .inl ⟨n, M, a, o, c, x, rfl, hr, hx, fun g ω l => by unfold moveAt; simp only [Move.proc, hr, hx]⟩
  · refine .inr ⟨fun n M a o e => ?_, fun g ω l => ?_⟩
    · by_contra c
      obtain ⟨c₁, c₂⟩ := not_or.1 c
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 c₁
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 c₂
      exact h ⟨n, M, a, o, c, x, e, hc, hx⟩
    · unfold moveAt
      split
      · next n M a o c x e₁ e₂ => exact (h ⟨n, M, a, o, c, x, rfl, e₁, e₂⟩).elim
      · rfl
theorem host_read (y : In p π) (s : Mem p π × Log p π) :
    host g z ω enc mat Γ H E (.inl y) s = (·, s) <$> look z 0 (g = 0) (g = 3) s.1 y := by
  cases y <;> rfl
theorem same_other {mv : Move p π} {m : Mem p π} (h : NoDeal mv m.state) :
    Leaves (fun r => Same m.state r.2) (otherCode g z enc mat Γ H E mv m) := by
  unfold otherCode
  split
  · exact sm_drive enc mat Γ H E _ mv _ h
  · exact Leaves.bind (sieve_leaves Γ H E m mv) fun mv' h' => sm_drive enc mat Γ H E _ mv' _ fun n M a o e => h n M a o (h' n M a o e)
/-- A dealing after its checks. -/
def dealTail (n : ℕ) (x : Proc p π) (M : Hellos p π) (o : Party p → Sigs p π) (m : Mem p π) (sid : Digest) (l₁ : Log p π) :
    Tabs p π (Sent p π × Mem p π × Log p π) :=
  drawn (sid, x.party) >>= fun k => sample (unif (Party p → Rows p Fq)) >>= fun u₀ =>
    inside z (nth ω.2) (g = 3)
      { m with streams := update m.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party (ω.1.of n) u₀) }
      (logged (bodyOf enc x sid M o k) l₁) >>= fun r₂ =>
    pure (r₂.1.1.1, { m with
      streams := update m.streams (sid, x.party) (rows x.job M, vOf (rows x.job M) (listed M) x.party (ω.1.of n) u₀),
      book := r₂.2, state := { m.state with procs := m.state.procs.set n r₂.1.1.2 } }, r₂.1.2)
theorem dealAt_tail (c : Record p π) (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π)
    (l : Log p π) : dealAt g z ω enc c n x M a o m l = inside z (nth ω.2) (g = 3) m (logged (checkList enc c x M a o) l) >>= fun r₁ =>
      r₁.1.1.elim (pure ({}, m, l)) fun sid => dealTail g z ω enc n x M o m sid r₁.1.2 := by
  rw [dealAt_parts]; congr 1; funext ⟨⟨res, l₁⟩, b⟩; cases res <;> rfl
variable {g z ω ν enc}
theorem tail_support {n : ℕ} {x : Proc p π} {M : Hellos p π} {o : Party p → Sigs p π} {m : Mem p π} {sid : Digest} {l₁ : Log p π}
    {U : Part p π} : ∀ r ∈ (lawWith (ro law₂) (dealTail g z ω enc n x M o m sid l₁) U).support,
      ∃ y, Becomes x sid M o y ∧ r.1.2.1.state = { m.state with procs := m.state.procs.set n y } := by
  intro r hr
  obtain ⟨k, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨u, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨r₂, hr₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  rw [lawWith_inside] at hr₂
  obtain ⟨r₃, hr₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr₂
  exact ⟨_, body_becomes enc z _ _ _ x sid M o _ _ r₃ hr₃, rfl⟩
theorem inside_post {α : Type} {inlaid : Prop} {m : Mem p π} {c : Code p π α} {P : α → Prop} (h : Leaves P c) {l : Log p π} {U : Part p π} :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U).support, P r.1.1.1 := by
  intro r hr
  rw [lawWith_inside] at hr
  obtain ⟨r₃, hr₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves h _ r₃ hr₃
theorem leaves_of_path {Q α : Type} {R : Q → Type} {ok : Q → Prop} {post : α → Prop} {c : Prog Q R α}
    (h : Path ok (fun _ _ => True) post c) : Leaves post c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r trivial)
end Gyre.Keyed.Typed.Lifted
