import MoulinUnaided.Proof.Box.WitLines
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (mem_bind mem_pure mem_map)
variable {G : Setup} {O : Table} {s s₀ : State G} {r ρ : ℕ} {j h : Party G} {u : Run G} {P : Finset (Party G)} {L : Seen G}
  {rid : Dig}

theorem runs_named (hc : s.tosses.length < G.coins) (ρ : ℕ) (rid : Dig) (x : Script G) (w : WideInputs G) (g : Toss) :
    Runs O (named ρ ⟨rid, 0, x, w⟩) s (some (zeros ρ rid x w g)) { s with tosses := (ρ, 0, g) :: s.tosses } := by
  refine Runs.bind (a := g) ?_ (.pure _ _)
  show _ ∈ (fixed O ((call (Call.toss ρ 0)).serve answer s)).support
  rw [serve_call, answer, State.toss, if_pos hc]
  exact Shared.Gauss.Live.mem_map _ (mem_sample O (mem_support_unif g))
theorem sum_first {M : Type} [AddCommMonoid M] (H : Finset (Party G)) (F : Party G → First) (g : First → M) :
    ∑ j, (if j ∈ H then some (F j) else none).elim 0 g = ∑ j ∈ H, g (F j) := by
  simp only [apply_ite (Option.elim · 0 g), Option.elim_some, Option.elim_none, sum_ite_mem, univ_inter]
theorem not_least (hh : h ∈ P) (least : Least P h) (hj : j ∈ P) (ne : j ≠ h) : Least P j = False :=
  eq_false fun l => ne (le_antisymm (l h hh) (least j hj))
theorem sum_sent {z : Conversion Fp} {base mb ω a a'} {x : Party G → Conversion Fp} {w y : Party G → Mv ℤ} {b} (hh : h ∈ P \ G.C)
    (least : Least P h) (e : MoveNil z) (hx : ∀ j ∈ P, x j = if j = h then z.plus base mb ω a a' else z)
    (hy : y = update w h b) : ∑ j ∈ P \ G.C, (x j).sent (Least P j) (y j) +
      ∑ c ∈ P ∩ G.C, (fun i => -((w c).1 i : Fp), fun l => -((w c).2 l : Fp)) = (base, spread mb) - lift (∑ j ∈ P, y j) := by
  have hP := (mem_sdiff.1 hh).1
  have one : ∑ j ∈ P \ G.C, (x j).sent (Least P j) 0 = (base, spread mb) := by
    rw [sum_eq_single_of_mem h hh fun j hj ne => by
      rw [hx j (mem_sdiff.1 hj).1, if_neg ne, not_least hP least (mem_sdiff.1 hj).1 ne, sent_nil e]]
    rw [hx h hP, if_pos rfl, eq_true least, sent_plus e]
  have two : ∑ c ∈ P ∩ G.C, (fun i => -((w c).1 i : Fp), fun l => -((w c).2 l : Fp)) = -∑ c ∈ P ∩ G.C, lift (y c) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [hy, update_of_ne fun e : c = h => (mem_sdiff.1 hh).2 (e ▸ (mem_inter.1 hc).2)]
    rfl
  rw [sum_congr rfl fun j _ => sent_sub (x j) _ (y j), sum_sub_distrib, one, two, lift_sum,
    ← sum_inter_add_sum_sdiff P G.C fun j => lift (y j)]
  abel
theorem step_made {x te d dw a} (e : s.place r j = ⟨L, .made x te⟩) : s.step r j u (.sums d dw a) =
    pure (some (.lines ((omegaLines x.ω).sent j u) none,
      s.put r j ⟨.sums d dw a :: L, .sums (omegaLines x.ω) 0 (.rho (shifted a.1 0) a.2 x.tie te)⟩)) := by
  simp only [State.step, e]
theorem made_member {fair held own two S} (_ : s.addKeygen ρ rid fair held own two ∈ (S : Set _)) (hj : j ∈ G.on ρ \ G.C) :
    (s.addKeygen ρ rid fair held own two).2.place s.runs.length j = ⟨[], .made (own j).1 (own j).2⟩ := by
  simp only [State.addKeygen, State.start, State.keep, update_self, if_neg (mem_sdiff.1 hj).2, if_pos (mem_sdiff.1 hj).1]
theorem keep_held (fair held) : (s.keep fair held).held s.runs.length = held := update_self ..

structure Draw where
  (e : Signs) (qm : Proof.Quotient) (tk : Fin 3 → Fp) (ψ : Fin 127 → Auth Fp) (mb : Fin 7 → Fin 3 → Fp) (ω : Fin 4 → Fin 3 → Fp)
  (a : Fin 7 → Moulin.F) (a' : Fin 4 → Moulin.F) (β : Moulin.F) (β' : Fin 256 × Fin 2 → Moulin.F) (wide : Mv ℤ) (ψq : Fin 127 → Mv Fq)
structure Early (rid : Dig) (s : State G) : Prop where
  run : s.runs = [.keygen 0 0 rid]
  fair : s.fair = [0]
  idle : s.requests = [] ∧ s.batches = 0 ∧ s.reshares = 0 ∧ s.met = 0 ∧ s.tosses.length = 1
  tags : ∀ x ∈ s.tags, x.2.1 = 0
theorem Early.same {s' : State G} (e : Early rid s) (a : Same s s') (t : ∀ x ∈ s'.tags, x.2.1 = 0) : Early rid s' := by
  obtain ⟨_, _, _, _, rfl⟩ := a; exact ⟨e.run, e.fair, e.idle, t⟩
theorem Early.gen (e : Early rid s) : s.runs[0]? = some (.keygen 0 0 rid) := by rw [e.run]; rfl
def wides (P : Finset (Party G)) (y : WideInputs G) : Mv ℤ := ∑ j ∈ P, y.wide j
structure Born (h : Party G) (D : Draw) (y : WideInputs G) (o : Passed G) (s : State G) : Prop where
  early : Early o.1.rid s
  rows : ∃ z te d dw, ∃ own : Party G → Conversion Fp × Image Fp, MoveNil z ∧ TeeNil te ∧ (∀ j ∈ G.on 0, own j = if j = h then
    (z.plus (modP (keyOf D.e)).1 D.mb D.ω D.a D.a', te.plus (G.cls 0).row (keyOf D.e) D.qm D.β D.β') else (z, te)) ∧
    (∀ j ∈ G.on 0 \ G.C, s.place 0 j = ⟨[], .made (own j).1 (own j).2⟩ ∧
      o.2 j = some ⟨0, fun _ => none, (own j).1.sent (Least (G.on 0) j) (y.wide j)⟩) ∧
    o.sums = .sums d dw (((modP (keyOf D.e)).1, spread D.mb) - lift (wides (G.on 0) y))
  held : ∃ Δ, s.held 0 = fun j => (Δ + curve Fp 0 (whole (G.cls 0).row (keyOf D.e) D.tk - Δ) D.ψ j, dealt 0 (G.on 0) y j)
  given : ∀ c ∈ G.on 0 ∩ G.C, o.1.heldQ (G.on 0) o.1.loose c = dealt 0 (G.on 0) y c
  recs : s.stored = [] ∧ s.reports = []
theorem born (hG : G.Ok) (hl : lead (G.on 0) = some h) (least : Least (G.on 0) h) (hR : 0 < G.R) (hc : 0 < G.coins) :
    ∃ x, ∀ (O : Table) (D : Draw) rid w, ∃ o s y, Runs O (keyGate ⟨rid, 0, x, w⟩) .init (some o) s ∧ o.1.rid = rid ∧
      Born h D y o s ∧ Redrawn 0 (G.on 0) h w D.wide D.ψq y := by
  obtain ⟨x, z, te, Δ, hz, ht, gate⟩ := gate_make hG hl least 0
  refine ⟨x, fun O D rid w => ?_⟩
  obtain ⟨own, y, ho, hy, m⟩ := gate O { (.init : State G) with tosses := [(0, 0, 0)] } rid w D.e D.qm D.tk D.ψ D.mb D.ω D.a D.a'
    D.β D.β' D.wide D.ψq hR (List.mem_singleton_self _)
  refine ⟨(_, _), _, y, (runs_named (s := .init) hc 0 rid x w 0).bind
    (Runs.bind ((serve_call _ _).symm ▸ m :) (.pure _ _)), rfl, ⟨⟨rfl, if_pos trivial, ⟨rfl, rfl, rfl, rfl, rfl⟩, nofun⟩,
    ⟨z, te, _, _, own, hz, ht, ho, fun j hj => ⟨?_, if_pos hj⟩, congrArg (Item.sums _ _) ?_⟩, ⟨Δ, keep_held (s := { (.init : State G) with tosses := [(0, 0, 0)] }) True _⟩,
    fun c hc => ?_, rfl, rfl⟩, hy⟩
  · exact made_member m hj
  · exact (congrArg (· + _) (sum_first _ _ _)).trans (sum_sent (lead_mem hl) least hz
      (fun j hj => (congrArg Prod.fst (ho j hj)).trans (apply_ite Prod.fst ..)) hy.1)
  · rw [hy.2, (curves.2 G 0 _ hG).1 _ _ c hc, add_zero]
    exact congrFun (zeros_held w) c
theorem differ {x : Conversion Fp} {p : Prop} {w : Mv ℤ} (h1 : ∀ i, (w.1 i : Fp) ≠ 0) (h2 : ∀ l, (w.2 l : Fp) ≠ 0) :
    (∀ i, (x.sent p w).1 i ≠ (x.sent p 0).1 i) ∧ ∀ l, (x.sent p w).2 l ≠ (x.sent p 0).2 l := by
  rw [sent_sub x p w]
  exact ⟨fun i e => h1 i (sub_eq_self.1 e), fun l e => h2 l (sub_eq_self.1 e)⟩
theorem moved (hG : G.Ok) {k : Pair} {g b Tz} {y : WideInputs G} {yq : Listed G} (hk : InRange k) (hW : Small (wides P y))
    (hq : ∀ i ∈ G.on u.home, yq i = listed g (dealt u.home P y i)) (own : (s.held r j).2 = dealt u.home P y j) :
    s.Moved r j u g (k.1 - (wides P y).1) (valT (weighed g (modP k).1 + (lift (wides P y)).2) b Tz) yq :=
  ⟨fun hj => own ▸ hq j hj, fun l => by
    obtain ⟨F, a, b, c⟩ := dealt_curve (P := P) hG u.home y (listing g l)
    exact ⟨F, a, by rw [tieOf_valT, tie_value hk hW]; exact b, fun i hi => by rw [hq i hi]; exact c i⟩⟩
theorem sq_curve (hG : G.Ok) (k : Pair) (y : WideInputs G) :
    OnCurve ρ (modq k.1) fun j => (dealt ρ P y j).1 + modq (k.1 - (wides P y).1) := fun p => by
  obtain ⟨F, a, b, c⟩ := dealt_curve (P := P) hG ρ y (LinearMap.proj p ∘ₗ LinearMap.fst Fq _ _)
  have := (hG.2 ρ).2.1
  refine ⟨F + .C (modq (k.1 - (wides P y).1) p), (Polynomial.degree_add_le _ _).trans_lt (max_lt a
    (Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega)))), ?_, fun j _ => by simp [c]⟩
  rw [Polynomial.eval_add, b, Polynomial.eval_C]
  simp [modq, Mv.modq, wides]
end MoulinUnaided.Box.Wit
