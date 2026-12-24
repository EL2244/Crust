import Gyre.Keyed.Quantum.Proof.SplitFresh
/-! # From the real parties to parties on drawn nonces, a table of keys and the split tables -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

abbrev High (p : Setup) (π : Primitives) := Real p π × Tab (In.Out (p := p) (π := π))
def top (non : Src p π) (key : State p π → Address p → Code p π (Pair p)) :
    (x : In p π ⊕ Move p π) → High p π → PMF (Two In.Out (fun _ => Sent p π) x × High p π)
  | .inl (.nonce ..), u => .pure (0, u)
  | .inl x, u => (ro In.law x u.2).map fun r => (r.1, u.1, r.2)
  | .inr mv, u => (lawWith (step₁ z non) (moveC z enc mat Γ H E (key u.1.1) mv u.1.1) (u.1.2, u.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)
theorem under_top (non) (key : State p π → Address p → Prog (In p π) In.Out (Pair p)) (keyC)
    (hk : ∀ s a t, (keyC s a).serve (hand z call non) t = (·, t) <$> key s a) :
    under (ro In.law) (hostOpen z enc mat Γ H E call non key) = top z enc mat Γ H E non keyC := by
  funext x u
  rcases x with x | mv
  · cases x <;> simp only [under, hostOpen, top, lawWith_map, lawWith_call, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
  · simp only [under, hostOpen, top, moveG_eq z enc mat Γ H E _ _ key (keyC u.1.1) mv u.1 (hk _), lawWith_map, lawWith_serve, PMF.map_comp]; rfl
def anew : State p π → Address p → Code p π (Pair p) := fun _ _ => sample (unif _)
def kept' (K : Address p → Pair p) : State p π → Address p → Code p π (Pair p) := fun s a => if a ∈ Used s then sample (unif _) else pure (K a)
theorem calm_anew (s : State p π) (a) : Calm (fun _ => True) (anew s a) := ⟨fun _ => trivial, fun _ => trivial⟩
theorem calm_kept (K) (s : State p π) (a) : Calm (fun _ => True) (kept' K s a) := .ite (calm_anew s a) (.pure trivial)
theorem map_point {p p' : PMF α} (f : α → β) (r : β) (h : ∀ a, f a = r → p a = p' a) : p.map f r = p'.map f r := by
  simp only [PMF.map_apply]
  exact tsum_congr fun a => by split; exacts [h a (Eq.symm ‹_›), rfl]
theorem top_steady (non key) (hk : ∀ s a, Calm (fun _ => True) (key s a)) (x) (u : High p π) : ∀ r ∈ (top z enc mat Γ H E non key x u).support,
    u.1.1.procs.length ≤ r.2.1.1.procs.length ∧ Used u.1.1 ⊆ Used r.2.1.1 := by
  intro r hr
  rcases x with x | mv
  · have : r.2.1 = u.1 := by
      cases x <;> first | (rw [(PMF.mem_support_pure_iff ..).1 hr]; done) | (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl)
    rw [this]; exact ⟨le_rfl, subset_rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases (fresh_given z (fresh_move z enc mat Γ H E (hk _) mv u.1.1) _).2.2 non w hw with h | h
    exacts [⟨by have := h.1; dsimp only at this ⊢; omega, h.2⟩, ⟨h.1.ge, h.2⟩]
variable (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (φ : α × Real p π → ℝ≥0∞)
theorem hop₁ : mean (lawWith (top z enc mat Γ H E tabled anew) 𝒜 (.start, fun _ => none)) (fun r => φ (r.1, r.2.1)) =
    mean (lawWith (top z enc mat Γ H E sampled anew) 𝒜 (.start, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  have e : erase (p := p) (π := π) (fun _ => none) = fun _ => none := by funext y; cases y <;> rfl
  refine (abs_inv (fun u : High p π => (u.1, erase u.2)) (Inv := fun u => ∀ m, u.1.1.procs.length ≤ m → ∀ i t e, u.2 (.nonce m i t e) = none)
    (fun x u hu => ?_) (fun x u hu r hr m hm i t e => ?_) 𝒜 (fun _ _ _ _ _ => rfl) fun r => φ (r.1, r.2.1)).trans (by rw [e])
  · rcases x with x | mv
    · cases x
      case nonce => exact PMF.pure_map _ _
      all_goals simp only [top]; rw [← ro_erase rfl, PMF.map_comp, PMF.map_comp]; rfl
    · simp only [top]
      rw [← (fresh_erase z (fresh_move z enc mat Γ H E (calm_anew _) mv u.1.1) (u.1.2, u.2) (.inr (hu _ le_rfl))).1, PMF.map_comp, PMF.map_comp]; rfl
  · rcases x with x | mv
    · cases x
      case nonce => rw [(PMF.mem_support_pure_iff ..).1 hr] at hm ⊢; exact hu m hm ..
      all_goals
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        show w.2 _ = _
        rw [(mem_ro _ hw).1, update_of_ne (by simp)]; exact hu m hm i t e
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, b⟩ := (fresh_erase z (fresh_move z enc mat Γ H E (calm_anew _) mv u.1.1) (u.1.2, u.2) (.inr (hu _ le_rfl))).2 w hw
      dsimp only at hm ⊢
      by_cases hn : m = u.1.1.procs.length
      · subst hn
        rcases a with a | a
        · have := a.1; omega
        · exact (a.2 i t e).trans (hu _ le_rfl i t e)
      · exact (b m hn i t e).trans (hu m (by rcases a with a | a; (have := a.1; omega); exact a.1.1 ▸ hm) i t e)
theorem hop₂ (u F) : mean (lawWith (top z enc mat Γ H E sampled anew) 𝒜 u) F =
    mean (unif (Fin p.procs → Digest)) fun ν => mean (lawWith (top z enc mat Γ H E (given ν) anew) 𝒜 u) F := by
  have same {ν ν' : Fin p.procs → Digest} {n} (h : ∀ hn : n < p.procs, ν ⟨n, hn⟩ = ν' ⟨n, hn⟩) : nth ν n = nth ν' n := by
    unfold nth; split; exacts [h _, rfl]
  refine drawn_late (fun ν => top z enc mat Γ H E (given ν) anew) (fun u => {n | n.val < u.1.1.procs.length}) _
    (fun ν x u r hr n hn => lt_of_lt_of_le hn (top_steady z enc mat Γ H E _ _ calm_anew x u r hr).1) (fun ν ν' x u h => ?_)
    (fun ν ν' x u r h => ?_) (fun x u => ?_) F 𝒜 u
  · rcases x with x | mv
    · cases x <;> rfl
    · exact congrArg (PMF.map _) (PMF.ext fun r => (fresh_given z (fresh_move z enc mat Γ H E (calm_anew _) mv u.1.1) _).1 ν ν' r
        (.inl (same fun hn => h _ (Nat.lt_irrefl _))))
  · rcases x with x | mv
    · cases x <;> rfl
    · refine map_point _ _ fun a ha => (fresh_given z (fresh_move z enc mat Γ H E (calm_anew _) mv u.1.1) _).1 ν ν' a (or_iff_not_imp_right.2 fun b => ?_)
      subst ha
      exact same fun hn => h _ (by have := (not_not.1 b).1; show _ < a.1.2.procs.length; dsimp only; omega)
  · rcases x with x | mv
    · cases x <;> exact (PMF.bind_const _ _).symm
    · simp only [top]; rw [(fresh_given z (fresh_move z enc mat Γ H E (calm_anew _) mv u.1.1) _).2.1, PMF.map_bind]
theorem hop₃ (non u F) : mean (lawWith (top z enc mat Γ H E non anew) 𝒜 u) F =
    mean (unif (Address p → Pair p)) fun K => mean (lawWith (top z enc mat Γ H E non (kept' K)) 𝒜 u) F := by
  refine drawn_late (fun K => top z enc mat Γ H E non (kept' K)) (fun u => Used u.1.1) _
    (fun K x u r hr => (top_steady z enc mat Γ H E _ _ (calm_kept K) x u r hr).2) (fun K K' x u h => ?_) (fun K K' x u r h => ?_) (fun x u => ?_) F 𝒜 u
  · rcases x with x | mv
    · cases x <;> rfl
    · have : kept' (π := π) K u.1.1 = kept' K' u.1.1 := funext fun a => by unfold kept'; split; exacts [rfl, by rw [h a ‹_›]]
      simp only [top, this]
  · rcases x with x | mv
    · cases x <;> rfl
    refine map_point _ _ fun w hw => ?_
    subst hw
    rcases deal_cases mv u.1.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
    swap; · rw [moveC_other _ _ _ _ _ _ hd, moveC_other _ _ _ _ _ _ hd]
    simp only [moveC_deal _ _ _ _ _ _ hr hx, lawWith_seq, PMF.bind_apply]
    refine tsum_congr fun r => congrArg _ ?_
    rcases r with ⟨_ | sid, t⟩
    · rfl
    by_cases e : kept' (π := π) K u.1.1 (sid, x.party) = kept' K' u.1.1 (sid, x.party)
    · simp only [Option.elim, e]
    have no (K) : lawWith (step₁ z non) (kept' K u.1.1 (sid, x.party) >>= fun k =>
        (fun y => (y.1, { u.1.1 with procs := u.1.1.procs.set n y.2 })) <$> dealRest enc x M o sid k) t w = 0 := by
      by_contra m
      have := lawWith_leaves (((calm_kept K _ _).bind fun k => (calm_rest enc x M o sid k).map'
        (P := fun y : Sent p π × State p π => (sid, x.party) ∈ Used y.2) fun y hy =>
          ⟨y.2, List.mem_set (List.getElem?_eq_some_iff.1 hx).1 _, hy⟩).2) t w ((PMF.mem_support_iff _ _).2 m)
      exact e (by unfold kept'; rw [h _ this])
    exact (no K).trans (no K').symm
  · rcases x with x | mv
    · cases x <;> exact (PMF.bind_const _ _).symm
    simp only [top, ← PMF.map_bind]
    refine congrArg _ ?_
    rcases deal_cases mv u.1.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
    swap; · simp only [moveC_other _ _ _ _ _ _ hd]; exact (PMF.bind_const _ _).symm
    simp only [moveC_deal _ _ _ _ _ _ hr hx, lawWith_seq]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨_ | sid, t⟩
    · exact (PMF.bind_const _ _).symm
    simp only [Option.elim, kept']
    split
    · exact (PMF.bind_const _ _).symm
    · refine ext_mean fun ψ => ?_
      rw [mean_bind]
      refine Eq.trans ?_ (by convert (Late.Chain.resample (V := fun _ : Address p => Pair p) (sid, x.party) _).symm)
      simp only [anew, mean_lawWith_sample_seq, pure_bind, update_self, mean_const]
theorem unif_any {γ : Type} {i i' : Fintype γ} {n n' : Nonempty γ} {f g : γ → ℝ≥0∞} (h : ∀ a, f a = g a) :
    mean (@unif γ i n) f = mean (@unif γ i' n') g := by rw [Subsingleton.elim i i', funext h]
/-- The parties on the split tables, with the nonces `ν`. -/
def hostZ (ν : Fin p.procs → Digest) := hostOpen z enc mat Γ H E (fun x => spread' z (nth ν) (.inl x)) (fun n _ _ _ => pure (nth ν n))
  fun s a => if a ∈ Used s then sample (unif _) else drawn a
theorem real_split : mean (lazy In.law (𝒜.serve (realHost z enc mat Γ H E) .start) fun _ => none) φ =
    mean (unif (Fin p.procs → Digest)) fun ν => mean (lazy law₂ (𝒜.serve (hostZ z enc mat Γ H E ν) .start) fun _ => none) φ := by
  rw [(Same.serve_host 𝒜 (real_same z enc mat Γ H E) _).lazy_eq, Late.Chain.lazy_ro, mean_map, mean_lawWith_serve]
  erw [under_top z enc mat Γ H E tabled _ anew fun _ _ _ => rfl]
  rw [hop₁, hop₂]
  refine congrArg _ (funext fun ν => ?_)
  let c : One p π (α × Real p π) := 𝒜.serve (hostOpen z enc mat Γ H E (fun x => call (R := Two In.Out fun _ => Pair p) (.inl x)) (fun n _ _ _ => pure (nth ν n))
    fun s a => if a ∈ Used s then sample (unif _) else call (R := Two In.Out fun _ => Pair p) (.inr a)) .start
  have e : c.via (spread' z (nth ν)) = 𝒜.serve (hostZ z enc mat Γ H E ν) .start := by
    simp only [c, via_serve, via_hostOpen, via_call, via_pure, via_ite, via_sample]; rfl
  rw [hop₃, ← e, ← route, split_off law₁ In.law keys₁ (fun _ _ e => e) fun _ => PMF.map_id _]
  refine unif_any fun K => ?_
  have e' : c.via (keys₁.read K) = 𝒜.serve (hostOpen z enc mat Γ H E call (given ν) fun s a => if a ∈ Used s then sample (unif _) else pure (K a)) .start := by
    simp only [c, via_serve, via_hostOpen, via_call, via_pure, via_ite, via_sample]
    rw [show (fun x : In p π => keys₁.read K (.inl x)) = call from funext fun x => spot_left K x]
    congr 1
  rw [e', Late.Chain.lazy_ro, mean_map, mean_lawWith_serve,
    under_top z enc mat Γ H E (given ν) _ (kept' K) fun s a t => by unfold kept'; split <;> rfl]
end Gyre.Keyed.Typed.Lifted
