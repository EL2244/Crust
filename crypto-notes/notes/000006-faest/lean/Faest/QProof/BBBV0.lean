import Faest.QProof.Tri
/-! Direct semantics of a forger against an abstract signer. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α σ τ : Type}

theorem qn_eq (ψ : QState d) : qnorm ψ = lsum (List.finRange d) fun w => ψ w * ψ w := Prog.sumFin_eq _ _
theorem qn_nonneg (ψ : QState d) : 0 ≤ qnorm ψ := by rw [qn_eq]; exact lsum_nonneg fun _ _ => sq_pos _
theorem qn_cut (b : Fin d → Bool) (ψ : QState d) : qnorm (cut b true ψ) + qnorm (cut b false ψ) = qnorm ψ := by
  simp only [qn_eq, ← lsum_add]
  refine lsum_congr fun w _ => ?_
  unfold cut; cases b w <;> simp <;> grind
theorem lsum_invol (π : Fin d → Fin d) (h : ∀ w, π (π w) = w) (f : Fin d → Rat) :
    lsum (List.finRange d) (fun w => f (π w)) = lsum (List.finRange d) f := by
  rw [← lsum_map]
  refine lsum_perm ((List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange d)).2 fun a => ?_) f
  · exact nodup_map_of_inj (List.nodup_finRange d) fun a b e => by rw [← h a, e, h]
  · simp only [List.mem_finRange, iff_true, List.mem_map, true_and]; exact ⟨π a, h a⟩

/-- The map of a superposition query is an involution. -/
theorem put_invol {m : Nat} {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (H : Fn m) (w) :
    put (H (x (put (H (x w)) w))) (put (H (x w)) w) = w := by rw [(hk _ w).1, (hk _ w).2]
theorem qn_put {m : Nat} {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (H : Fn m) (ψ : QState d) :
    qnorm (fun w => ψ (put (H (x w)) w)) = qnorm ψ := by
  rw [qn_eq, qn_eq]
  exact lsum_invol (fun w => put (H (x w)) w) (put_invol hk H) fun w => ψ w * ψ w

abbrev Sg (σ : Type) := Bits → σ → (Option Bits × σ → Rat) → Rat

def ans (H : Fn C.P.M) (sg : Sg σ) : (q : WQ) → σ → (C.WSig.R q × σ → Rat) → Rat
  | .ro x, s, F => F (H x, s)
  | .sign msg, s, F => sg msg s F

noncomputable def V (H : Fn C.P.M) (sg : Sg σ) :
    QProg C.WSig C.P.M d α → σ → QState d → (α → σ → QState d → Rat) → Rat
  | .pure a, s, ψ, K => K a s ψ
  | .unif _ k, s, ψ, K => avg fun i => V H sg (k i) s ψ K
  | .query q k, s, ψ, K => ans H sg q s fun r => V H sg (k r.1) r.2 ψ K
  | .gate U _ k, s, ψ, K => V H sg k s (applyGate U ψ) K
  | .measure b k, s, ψ, K => V H sg (k true) s (cut b true ψ) K + V H sg (k false) s (cut b false ψ) K
  | .qquery x put _ k, s, ψ, K => V H sg k s (fun w => ψ (put (H (x w)) w)) K

/-- A deterministic signer that may abort. -/
abbrev Stp (σ : Type) := Bits → σ → Option (Option Bits × σ)
def dsg (o : Stp σ) : Sg σ := fun msg s F => (o msg s).elim 0 F

/-- A signer is a sub-probability. -/
def SgOK (sg : Sg σ) : Prop :=
  ∀ msg s F (c : Rat), 0 ≤ c → (∀ r, 0 ≤ F r ∧ F r ≤ c) → 0 ≤ sg msg s F ∧ sg msg s F ≤ c
theorem dsg_ok (o : Stp σ) : SgOK (dsg o) := fun msg s F c hc h => by
  unfold dsg; cases o msg s
  · exact ⟨Rat.le_refl, hc⟩
  · exact h _

def KOK (K : α → σ → QState d → Rat) : Prop := ∀ a s ψ, 0 ≤ K a s ψ ∧ K a s ψ ≤ qnorm ψ

theorem V_range {H : Fn C.P.M} {sg : Sg σ} (hs : SgOK sg) {K : α → σ → QState d → Rat} (hK : KOK K)
    (p : QProg C.WSig C.P.M d α) (s ψ) : 0 ≤ V H sg p s ψ K ∧ V H sg p s ψ K ≤ qnorm ψ := by
  induction p generalizing s ψ with
  | pure a => exact hK a s ψ
  | unif n k ih => exact ⟨avg_nonneg fun i => (ih i s ψ).1, avg_le fun i => (ih i s ψ).2⟩
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ
    | sign msg => exact hs msg s _ _ (qn_nonneg ψ) fun r => ih _ _ _
  | gate U h k ih => exact ⟨(ih s _).1, Rat.le_trans (ih s _).2 (h ψ)⟩
  | measure b k ih =>
    have h1 := ih true s (cut b true ψ); have h0 := ih false s (cut b false ψ)
    have := qn_cut b ψ
    simp only [V]; grind
  | qquery x put hk k ih => have := ih s fun w => ψ (put (H (x w)) w); rwa [qn_put hk] at this

theorem gate_add (U : Fin d → Fin d → Rat) (ψ χ : QState d) :
    applyGate U (qadd ψ χ) = qadd (applyGate U ψ) (applyGate U χ) := by
  funext i; simp only [applyGate, qadd, Prog.sumFin_eq, ← lsum_add]
  exact lsum_congr fun _ _ => by grind
theorem cut_add (b v) (ψ χ : QState d) : cut b v (qadd ψ χ) = qadd (cut b v ψ) (cut b v χ) := by
  funext w; simp only [cut, qadd]; split <;> grind

theorem V_tri {H : Fn C.P.M} (o : Stp σ) {K : α → σ → QState d → Rat} (hK : ∀ a s, QF (K a s))
    (p : QProg C.WSig C.P.M d α) (s ψ χ) :
    Tri (V H (dsg o) p s (qadd ψ χ) K) (V H (dsg o) p s ψ K) 1 (V H (dsg o) p s χ K) := by
  induction p generalizing s ψ χ with
  | pure a => exact (hK a s).tri ψ χ
  | unif n k ih => exact Tri.avg fun i => ih i s ψ χ
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ χ
    | sign msg =>
      simp only [V, ans, dsg]; cases o msg s
      · exact Tri.of_le (by simp) Rat.le_refl Rat.le_refl
      · exact ih _ _ ψ χ
  | gate U h k ih => simp only [V, gate_add]; exact ih s _ _
  | measure b k ih => simp only [V, cut_add]; exact (ih _ s _ _).add (ih _ s _ _)
  | qquery x put hk k ih => exact ih s _ _

def hit (S : Query → Prop) : WQ → Prop
  | .ro x => S x
  | .sign _ => False

noncomputable def onS (S : Query → Prop) (x : Fin d → Query) (ψ : QState d) : Rat :=
  lsum (List.finRange d) fun w => ind (S (x w)) * (ψ w * ψ w)

/-- Total query weight on `S`. -/
noncomputable def Ms (H : Fn C.P.M) (S : Query → Prop) (o : Stp σ) :
    QProg C.WSig C.P.M d α → σ → QState d → Rat
  | .pure _, _, _ => 0
  | .unif _ k, s, ψ => avg fun i => Ms H S o (k i) s ψ
  | .query q k, s, ψ => ind (hit S q) * qnorm ψ + ans H (dsg o) q s fun r => Ms H S o (k r.1) r.2 ψ
  | .gate U _ k, s, ψ => Ms H S o k s (applyGate U ψ)
  | .measure b k, s, ψ => Ms H S o (k true) s (cut b true ψ) + Ms H S o (k false) s (cut b false ψ)
  | .qquery x put _ k, s, ψ => onS S x ψ + Ms H S o k s fun w => ψ (put (H (x w)) w)

theorem onS_nonneg (S) (x : Fin d → Query) (ψ) : 0 ≤ onS S x ψ :=
  lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (sq_pos _)

theorem Ms_nonneg {H : Fn C.P.M} {S} {o : Stp σ} (p : QProg C.WSig C.P.M d α) (s ψ) : 0 ≤ Ms H S o p s ψ := by
  induction p generalizing s ψ with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_nonneg fun i => ih i s ψ
  | query q k ih =>
    refine Rat.add_nonneg (Rat.mul_nonneg (ind_nonneg _) (qn_nonneg _)) ?_
    cases q with
    | ro x => exact ih _ s ψ
    | sign msg => simp only [ans, dsg]; cases o msg s; exact Rat.le_refl; exact ih _ _ _
  | gate U h k ih => exact ih s _
  | measure b k ih => exact Rat.add_nonneg (ih _ s _) (ih _ s _)
  | qquery x put hk k ih => exact Rat.add_nonneg (onS_nonneg ..) (ih s _)

/-- One deterministic signer simulates another. -/
def Sim (Rl : σ → τ → Prop) (o : Stp σ) (o' : Stp τ) : Prop :=
  ∀ msg s s' r, Rl s s' → o msg s = some r → ∃ t, o' msg s' = some (r.1, t) ∧ Rl r.2 t

theorem V_sim {H : Fn C.P.M} {Rl : σ → τ → Prop} {o o'} (h : Sim Rl o o') {K : α → σ → QState d → Rat}
    {K' : α → τ → QState d → Rat} (hK' : KOK K') (hK : ∀ a s s' ψ, Rl s s' → K a s ψ ≤ K' a s' ψ)
    (p : QProg C.WSig C.P.M d α) (s s' ψ) (hr : Rl s s') :
    V H (dsg o) p s ψ K ≤ V H (dsg o') p s' ψ K' := by
  induction p generalizing s s' ψ with
  | pure a => exact hK a s s' ψ hr
  | unif n k ih => exact avg_mono fun i => ih i s s' ψ hr
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s s' ψ hr
    | sign msg =>
      cases e : o msg s with
      | none =>
        have := (V_range (H := H) (dsg_ok o') hK' (.query (.sign msg) k) s' ψ).1
        simpa only [V, ans, dsg, e, Option.elim] using this
      | some r =>
        obtain ⟨t, e', hr'⟩ := h msg s s' r hr e
        simp only [V, ans, dsg, e, e', Option.elim]; exact ih _ _ _ ψ hr'
  | gate U _ k ih => exact ih s s' _ hr
  | measure b k ih => have := ih true s s' (cut b true ψ) hr; have := ih false s s' (cut b false ψ) hr; simp only [V]; grind
  | qquery x put hk k ih => exact ih s s' _ hr

end Faest.H3
