import Gyre.Records.Quantum.Proof.RedrawDeal
/-! # The two kinds of moves, and what each leaves -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The addresses that have disclosed, after a move. -/
def openedAfter (mv : Move p π) (m : Mem p π) (o : Sent p π) : List Address :=
  if mv matches .disclose .. ∧ o.keys ≠ [] then
    ((m.state.procs[mv.proc]?).bind fun x => x.batch.map (·.sid, x.num x.party)).toList ++ m.opened
  else m.opened
variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (ν : ℕ → Digest)
  (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The shares that the giver `x` notes for its vector `v`. -/
def shareOf (x : Proc p π) (v : List Fq) (j : ℕ) (ct : π.kem.CT) : Vec 5 Fq := byNumber x.duty.next.com (fun l (k : Fin (5 * 256)) =>
  if l ∉ p.C ∧ Links z ct (x.duty.next.keys l) then (slice v l).getD k 0 else 0) j
/-- The note of a move. -/
def noteOf (s : State p π) (gf : Address → ℕ → π.kem.CT → Vec 5 Fq) (mv : Move p π) : Address → ℕ → π.kem.CT → Vec 5 Fq :=
  (noted z Γ H E { (Mem.empty : Mem p π) with state := s, gifts := gf } mv).gifts
theorem noted_eq (m : Mem p π) (mv : Move p π) : noted z Γ H E m mv = { m with gifts := noteOf z Γ H E m.state m.gifts mv } := by
  unfold noteOf noted
  dsimp only
  repeat' first | rfl | split
theorem noteOf_cases (s : State p π) (gf) (mv : Move p π) : noteOf z Γ H E s gf mv = gf ∨ ∃ x ∈ s.procs, ∃ v k name n b, (place Γ H E x).1 = .tell v k ∧
    x.duty.job = .reshare name n ∧ x.batch = some b ∧ noteOf z Γ H E s gf mv = update gf (b.sid, x.num x.party) (shareOf z x v) := by
  unfold noteOf noted
  dsimp only
  split
  · split
    · next x hx =>
      split
      · next h₁ h₂ h₃ => exact .inr ⟨x, List.mem_of_getElem? hx, _, _, _, _, _, h₁, h₂, h₃, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl
variable [Inhabited π.kem.EK]
/-- The code of a move that is no dealing, from game 2 on. -/
def otherCode (mv : Move p π) (m : Mem p π) : Code p π (Sent p π × State p π) :=
  sieve Γ H E m mv >>= fun mv' => drive enc mat Γ H E z.public mv' m.state
def otherAt (inlaid : Prop) (mv : Move p π) (m : Mem p π) (l : Log p π) : Tabs p π (Sent p π × Mem p π × Log p π) :=
  (fun y => (y.1.1.1, { m with state := y.1.1.2, book := y.2, opened := openedAfter mv m y.1.1.1 }, y.1.2)) <$>
    inside z ν inlaid m (logged (otherCode z enc mat Γ H E mv m) l)
theorem moveAt_cases (mv : Move p π) (s : State p π) :
    (∃ n M a o x, mv = .deal n M a o ∧ s.procs[n]? = some x ∧
      ∀ g ω m l, m.state = s → moveAt g z ω enc mat Γ H E mv m l = dealAt g z ω enc n x M a o m l) ∨
    (NoDeal mv s ∧ ∀ g ω m l, m.state = s → ¬ g.val < 2 → moveAt g z ω enc mat Γ H E mv m l =
      otherAt z (nth ω.2) enc mat Γ H E (g = 3) mv { m with gifts := noteOf z Γ H E s m.gifts mv } l) := by
  by_cases h : ∃ n M a o x, mv = .deal n M a o ∧ s.procs[n]? = some x
  · obtain ⟨n, M, a, o, x, rfl, hx⟩ := h
    exact .inl ⟨n, M, a, o, x, rfl, hx, fun g ω m l e => by unfold moveAt; simp only [Move.proc, e, hx]⟩
  · refine .inr ⟨fun n M a o e => ?_, fun g ω m l e hg => ?_⟩
    · by_contra c
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 c
      exact h ⟨n, M, a, o, x, e, hx⟩
    · subst e
      unfold moveAt
      split
      · next n M a o x e => exact (h ⟨n, M, a, o, x, rfl, e⟩).elim
      · simp only [noted_eq, if_neg hg]; rfl
theorem host_read (y : In p π) (s : Mem p π × Log p π) :
    host g z ω enc mat Γ H E (.inl y) s = (·, s) <$> look z 0 False (g = 0) (g = 3) s.1 y := by
  cases y <;> rfl
omit [Inhabited π.kem.EK] in
theorem noDeal_sieved {mv mv' : Move p π} {s : State p π} (h : NoDeal mv s) (h' : mv' = mv ∨ (mv' matches .pass .. | .take .. | .disclose ..)) :
    NoDeal mv' s := by
  rcases h' with rfl | h'
  · exact h
  · rintro _ _ _ _ rfl; cases h'
theorem same_other {mv : Move p π} {m : Mem p π} (h : NoDeal mv m.state) :
    Leaves (fun r => Same m.state r.2) (otherCode z enc mat Γ H E mv m) :=
  Leaves.bind (leaves_of_path (pq_sieve Γ H E m mv)) fun mv' h' => sm_drive enc mat Γ H E _ mv' _ (noDeal_sieved h h')
omit [Inhabited π.kem.EK]
variable {g z ω ν enc}
theorem inside_post {α : Type} {inlaid : Prop} {m : Mem p π} {c : Code p π α} {P : α → Prop} (h : Leaves P c) {l : Log p π} {U : Part p π} :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U).support, P r.1.1.1 ∧ l <:+ r.1.1.2 := by
  intro r hr
  rw [lawWith_inside] at hr
  obtain ⟨r₃, hr₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨lawWith_leaves h _ r₃ hr₃, run_grows z ν inlaid m c _ r₃ hr₃⟩
/-- A run draws a gift only where the code reads one. -/
theorem once_run {α : Type} {inlaid : Prop} {m : Mem p π} {c : Code p π α} {post : Address → α → Prop} (h : Once post c) (u) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, ∀ K ct sid V i j,
      r.2.2 (PG K ct sid V i j) ≠ none → u.2 (PG K ct sid V i j) ≠ none ∨ post (sid, i) r.1 := by
  induction c generalizing u with
  | ret a => intro r hr; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact fun _ _ _ _ _ _ => .inl
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) u r hb
  | ask x k ih =>
    intro r hr K ct sid V i j e
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih y.1 (h.2 _) _ r hb K ct sid V i j e).elim (fun e' => ?_) .inr
    have c := hostL_cases z ν inlaid m x u y hy
    rcases x with x | x
    · exact .inl (c.2.2 ▸ e')
    · refine (Path.fills law₂ (look_gives z ν True inlaid m x) _ _ c.2 _ e').imp id fun q => ?_
      exact lawWith_leaves (h.1 K ct sid V i j (congrArg _ (q _ _ _ _ _ _ rfl).1) y.1) _ r hb
theorem once_inside {α : Type} {inlaid : Prop} {m : Mem p π} {c : Code p π α} {post : Address → α → Prop} (h : Once post c) (l U) :
    ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U).support, ∀ K ct sid V i j,
      r.2 (PG K ct sid V i j) ≠ none → U (PG K ct sid V i j) ≠ none ∨ post (sid, i) r.1.1.1 := by
  intro r hr
  rw [lawWith_inside] at hr
  obtain ⟨r₃, hr₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact once_run h _ r₃ hr₃
theorem tail_support {inlaid c} {n : ℕ} {x : Proc p π} {M : Hellos p π} {o : Party p → Sigs p π} {m : Mem p π} {sid : Digest} {links}
    {l₁ : Log p π} {U : Part p π} : ∀ r ∈ (lawWith (ro law₂) (dealTail enc z ν inlaid c n x M o m sid links l₁) U).support,
      (∃ y, Becomes x sid y ∧ r.1.2.1.state = { m.state with procs := m.state.procs.set n y }) ∧ r.1.2.1.gifts = m.gifts ∧ l₁ <:+ r.1.2.2 ∧
        ∀ K ct sid V i j, r.2 (PG K ct sid V i j) ≠ none → U (PG K ct sid V i j) ≠ none := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨r₂, hr₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  have h := inside_post (leaves_of_path (pq_body enc x sid M o links k.1)) r₂ hr₂
  refine ⟨⟨_, h.1, rfl⟩, rfl, h.2, fun K ct sid V i j e => ?_⟩
  have e₁ := (once_inside (post := fun _ _ => False) (.plain ((pq_body enc ..).imp fun _ _ => trivial)) _ _ r₂ hr₂ _ _ _ _ _ _ e).resolve_right id
  have e₂ := (Path.fills law₂ (P := fun _ => False) (Path.sample _) _ u hu _ e₁).resolve_right id
  exact (Path.fills law₂ (open_keysAt ..) _ k hk _ e₂).resolve_right fun q => q ⟨_, rfl, trivial⟩
end Gyre.Records.Typed.Lifted.Redraw
