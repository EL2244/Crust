import Gyre.Keyed.Quantum.Proof.ScrubMoves
import Gyre.Keyed.Quantum.Proof.ScrubDefs
/-! # Game 2 reads no tag that was not made -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Scrub
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {α : Type} {T : Table p π} {enc : Use × Digest → Bytes} {z : Seeds p.N π} {ν : ℕ → Digest}
  {inlaid : Prop} {m : Mem p π} {P Q : Digest → Party p → Party p → Digest → Prop}

/-- The table holds tags only in `Q`. -/
def Only (Q : Digest → Party p → Party p → Digest → Prop) (U : Part p π) : Prop := ∀ sid i l y, U (PT sid i l y) ≠ none → Q sid i l y
theorem Only.fills {c : Tabs p π α} {U : Part p π} (hU : Only Q U) {post}
    (hc : Path (fun a => ∀ sid i l y, a = PT sid i l y → Q sid i l y) (fun _ _ => True) post c) :
    ∀ r ∈ (lawWith (ro law₂) c U).support, Only Q r.2 := fun r hr sid i l y h =>
  Scrub.fills hc (fun _ ha sid i l y e => hU sid i l y (e ▸ ha)) r hr _ h sid i l y rfl
theorem code_grows (c : Code p π α) (u : (Book p.N π × Log p π) × Part p π) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, ∀ a v, u.2 a = some v → r.2.2 a = some v :=
  lawWith_inv (Inv := fun w : (Book p.N π × Log p π) × Part p π => ∀ a v, u.2 a = some v → w.2 a = some v) (fun x s hs r hr a v e => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lazy_grows law₂ _ _ y hy a v (hs a v e)) c fun _ _ => id
/-- A run of honest code, read on a full table that extends its last one. -/
theorem code_tags {post : α → Prop} {c : Code p π α} (hc : Way T P post c) (hP : ∀ sid i l y, P sid i l y → Q sid i l y)
    (u : (Book p.N π × Log p π) × Part p π) (hU : Only Q u.2) :
    ∀ r ∈ (lawWith (under (ro law₂) (hostL z ν inlaid m)) c u).support, Extends T r.2.2 → post r.1 ∧ Only Q r.2.2 := by
  induction c generalizing u with
  | ret a => intro r hr _; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact ⟨hc, hU⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hc b) u hU r hb
  | ask x k ih =>
    intro r hr hT
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hT' : Extends T y.2.2 := hT.of_grows (code_grows _ _ r hb)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases x with x | x
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hw)
      exact ih _ (hc.2 _ trivial) _ (hU.fills ((path_service z x _).mono (fun _ => False.elim) fun _ => id) v hv) r hb hT
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lawWith_map _ _ _ ▸ hw)
      refine ih _ (hc.2 _ ?_) _ (hU.fills ((look_tags z ν True inlaid m x).mono (fun a ha sid i l y e => ?_) fun _ => id) v hv) r hb hT
      · cases x
        case hash h =>
          have := congrFun (mem_ro law₂ (lawWith_call (h := ro law₂) _ _ ▸ hv)).1 (.inl (.hash h))
          exact (hT' _ _ (by simpa using this)).symm
        all_goals trivial
      · obtain ⟨⟨k, rfl⟩, -⟩ := ha sid i l y e
        exact hP _ _ _ _ hc.1
theorem inside_tags {post : α → Prop} {c : Code p π α} (hc : ∀ T, Way T (fun _ _ _ _ => False) post c) {l : Log p π} {U : Part p π}
    (hU : Only Q U) : ∀ r ∈ (lawWith (ro law₂) (inside z ν inlaid m (logged c l)) U).support, post r.1.1.1 ∧ Only Q r.2 := by
  intro r hr
  rw [lawWith_inside] at hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨T, hT⟩ := exists_extends law₂ w.2.2
  exact code_tags (hc T) (fun _ _ _ _ => False.elim) _ hU w hw hT
theorem Permit.grow {m' : Mem p π} {sid i l y} (h : Permit m sid i l y) (f : ∀ x ∈ m.state.procs, Fit x) (g : Grows m.state m'.state)
    (o : m.opened ⊆ m'.opened) : Permit m' sid i l y := by
  refine h.imp id (Or.imp (fun h => o h) fun ⟨w, hw, h₁, h₂, h₃, h₄⟩ => ?_)
  obtain ⟨v, hv, k⟩ := g.1 w hw
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 h₂
  exact ⟨v, hv, k.party.trans h₁, by rw [k.batch b hb, ← e]; rfl, k.said h₃, by rw [(k.lock (f w hw i h₄)).2]; exact h₄⟩
theorem w_body {x : Proc p π} (hx : x.batch = none) (sid M o k) : Way T P (fun r => Moves x r.2) (bodyOf enc x sid M o k) := by
  unfold bodyOf restOf
  refine w_seq (Path.each' fun _ => w_map (w_ask (by trivial)) fun _ => trivial) fun s => w_seq (of_plain (pn_parcels ..)) fun wd => ?_
  obtain ⟨w, d⟩ := wd
  exact w_seq (of_plain (pn_gamma ..)) fun _ => w_seq (w_signOn ..) fun _ =>
    ⟨rfl, fun b h => (by rw [hx] at h; cases h), fun _ => id, fun h => ⟨h, rfl⟩, id⟩
theorem kept_tag {x : Proc p π} {b : Batch p π} {y : Party p → Digest} {τ : Proofs p π} {i a}
    (h : valid' m.state x b y τ i = some (.inl a)) : Permit m b.sid x.party i (y i) := by
  unfold valid' at h; split at h
  · split at h
    · next c => exact c.imp id .inr
    · cases h
  · next c => exact (c _ h).elim
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- After the sieve a move tests only tags that the table may hold. -/
def Sieved (T : Table p π) (m : Mem p π) (mv mv' : Move p π) : Prop := mv'.proc = mv.proc ∧ (NoDeal mv m.state → NoDeal mv' m.state) ∧
  ∀ x b, m.state.procs[mv.proc]? = some x → x.batch = some b → ∀ l d, Tested Γ H E T x b mv' l d → Permit m b.sid x.party l d
theorem w_sieve (mv : Move p π) : Way T P (Sieved Γ H E T m mv) (sieve Γ H E m mv) := by
  rcases hx : m.state.procs[mv.proc]? with _ | x
  · simp only [sieve, hx]; exact ⟨rfl, id, fun _ _ e => by rw [hx] at e; cases e⟩
  rcases hb : x.batch with _ | b
  · simp only [sieve, hx, hb]; exact ⟨rfl, id, fun _ _ e e' => by cases hx.symm.trans e; rw [hb] at e'; cases e'⟩
  have one {mv' : Move p π} (h₁ : mv'.proc = mv.proc) (h₂ : NoDeal mv m.state → NoDeal mv' m.state)
      (h : ∀ l d, Tested Γ H E T x b mv' l d → Permit m b.sid x.party l d) : Sieved Γ H E T m mv mv' :=
    ⟨h₁, h₂, fun _ _ e e' => by cases hx.symm.trans e; cases hb.symm.trans e'; exact h⟩
  by_cases ho : (b.sid, x.party) ∈ m.opened
  · simp only [sieve, hx, hb, ho, if_true]; exact one rfl id fun _ _ _ => .inr (.inl ho)
  simp only [sieve, hx, hb, ho, if_false]
  split
  · next V n τ hl =>
    refine (w_hash _).map fun y e => one rfl (fun _ _ _ _ _ e => by cases e) fun l d ⟨⟨a, h⟩, W, hW, e'⟩ => ?_
    cases hl.symm.trans hW; rw [e', ← e]; exact kept_tag h
  · next V n Q τ hl =>
    refine (Path.each fun i => w_sharing ..).map fun y e => one rfl (fun _ _ _ _ _ e => by cases e) fun l d ⟨⟨a, h⟩, W, hW, e'⟩ => ?_
    cases hl.symm.trans hW; rw [e', ← e l]; exact kept_tag h
  · refine (w_hash _).map fun y e => one rfl (fun _ _ _ _ _ e => by cases e) fun l d ⟨⟨a, h⟩, e'⟩ => ?_
    rw [e', ← e]; exact kept_tag h
  · next mv _ _ h₁ h₂ h₃ =>
    refine one rfl id fun l d h => ?_
    cases mv
    case pass => obtain ⟨-, V, hV, -⟩ := h; exact (h₂ _ _ _ hV rfl).elim
    case take => obtain ⟨-, V, hV, -⟩ := h; exact (h₃ _ _ _ _ hV rfl).elim
    case disclose => exact (h₁ _ _ rfl).elim
    all_goals exact h.elim
theorem cleanStep : CleanStep := fun p π z ω enc mat Γ H E x m l U h r hr => by
  have hU : Only (Permit m) U := h.2
  cases x with
  | inl x =>
    rw [host_read, lawWith_map] at hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine .inr ⟨h.1, hU.fills ((look_tags z 0 _ _ m x).mono (fun a ha sid i l y e => ?_) fun _ => id) v hv⟩
    exact ((ha sid i l y e).2.resolve_left (by decide)).2.imp id .inl
  | inr mv =>
    by_cases hc : Clash l
    · simp only [host, if_pos hc] at hr; rw [mem_lawWith_pure.1 hr]; exact .inl hc
    simp only [host, if_neg hc, lawWith_map] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    dsimp only
    split
    · next c => exact .inl c
    right
    rcases moveAt_cases z enc mat Γ H E mv m with ⟨n, M, a, o, c₀, x, rfl, -, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq, dealAt_tail] at hw
      obtain ⟨⟨⟨⟨res, l₁⟩, b⟩, V⟩, h₁, hw⟩ := mem_lawWith_seq.1 hw
      obtain ⟨h₂, h₃⟩ := inside_tags (fun _ => of_plain (pn_checkList' enc c₀ x M a o)) hU _ h₁
      cases res with
      | none => rw [mem_lawWith_pure.1 hw]; exact ⟨h.1, h₃⟩
      | some sid =>
        obtain ⟨k, hk, hw⟩ := mem_lawWith_seq.1 hw
        have h₄ := Only.fills h₃ (c := drawn (sid, x.party)) (post := fun _ => True) ⟨fun _ _ _ _ e => (by cases e), fun _ _ => trivial⟩ k hk
        obtain ⟨u, hu, hw⟩ := mem_lawWith_seq.1 hw
        have h₅ := Only.fills h₄ (Path.sample _) u hu
        obtain ⟨r₂, hr₂, hw⟩ := mem_lawWith_seq.1 hw
        rw [mem_lawWith_pure.1 hw]
        obtain ⟨h₆, h₇⟩ := inside_tags (fun _ => w_body (h₂ sid rfl) sid M o k.1) h₅ _ hr₂
        have g : Grows m.state { m.state with procs := m.state.procs.set n r₂.1.1.1.2 } := .set hx h₆ rfl
        exact ⟨g.2 h.1, fun sid i l y e => (h₇ sid i l y e).grow h.1 g fun _ => id⟩
    · rw [eq, otherAt, lawWith_map, lawWith_inside, otherCode, if_neg (by decide)] at hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      obtain ⟨s₁, h₁, h₂⟩ := mem_lawWith_seq.1 hs
      obtain ⟨T, hT⟩ := exists_extends law₂ s.2.2
      obtain ⟨⟨e₁, e₂, e₃⟩, h₃⟩ := code_tags (w_sieve (T := T) (P := fun _ _ _ _ => False) Γ H E mv) (fun _ _ _ _ => False.elim) _ hU s₁ h₁
        (hT.of_grows (code_grows _ _ s h₂))
      obtain ⟨Y, hY⟩ := w_drive (T := T) (enc := enc) mat Γ H E z.public s₁.1 m.state (e₂ hm)
      obtain ⟨⟨g, sd⟩, h₄⟩ := code_tags (Q := fun sid i l y => Permit m sid i l y ∨ Allowed Γ H E T m.state s₁.1 Y sid i l y) hY
        (fun _ _ _ _ => .inr) _ (fun sid i l y e => .inl (h₃ sid i l y e)) s h₂ hT
      have op : m.opened ⊆ openedAfter mv m s.1.1 := by
        unfold openedAfter; split_ifs
        exacts [List.subset_append_right _ _, fun _ => id]
      refine ⟨g.2 h.1, fun sid i l y e => ?_⟩
      rcases h₄ sid i l y e with c | ⟨x, b, hx, hb, rfl, ⟨rfl, hk, hy⟩ | ⟨rfl, ht⟩⟩
      · exact c.grow h.1 g op
      · obtain ⟨v, hv, k, hd⟩ := sd x hx y hy
        exact .inr (.inr ⟨v, hv, k.party, by rw [k.batch b hb]; rfl, hd,
          by rw [(k.lock (h.1 x (List.mem_of_getElem? hx) i hk)).2]; exact hk⟩)
      · exact (e₃ x b (e₁ ▸ hx) hb l y ht).grow h.1 g op
end Gyre.Keyed.Typed.Lifted.Scrub
