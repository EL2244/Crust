import ExactSeeds.Proof.BatchGo
/-! # A batch goes on -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {pk : Online.Key} {s : Pair}
  {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)} {t : Late Δ}

/-- The state after the batch of the note `z` has gone on. -/
def gone (t : Late Δ) (z : Note Δ) (B : Protocol.Batch Γ.N) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) (ω : Δ.rule.Coins)
    (ζ : ℕ → PerSlot Fp) (x : Option (Residues × Δ.Rest)) : Late Δ where
  d := { t.d with gone := update t.d.gone z.b true }
  os := t.os
  st := went t.st z.b B (put G.slots z.A t.st.values z.b z.r k f (Δ.known z.pieces).named g ω ζ)
  w1 := here z.b (fun a => if z.Gives .low a then some (tops (z.A.app (modq (noncesOf t.st.values z.b z.r k f a)))) else none) t.w1
  γ := update t.γ z.b x
section
variable {A : Mat} (h : Inv A t) {z : Note Δ} (hz : t.d.note z.b = some z) (hb : ¬ t.d.gone z.b) {B : Protocol.Batch Γ.N}
include h hb
theorem gone_hid (k f g' ω ζ x) :
    (gone t z B k f g' ω ζ x).hid = redo (update t.coord z.b none) (update t.γ z.b x) t.d.reqs.length := by
  refine redo_congr _ fun i _ => ?_
  by_cases e : i = z.b
  · rw [e, update_self]; exact if_pos (update_self ..)
  · rw [update_of_ne e]
    refine if_ctx_congr (by simp only [gone, update_of_ne e]) (fun _ => rfl) fun _ => ?_
    cases c : t.d.note i with
    | none => simp only [gone, c, Option.bind_none]
    | some y =>
      have n := h.note i y c
      simp only [gone, c, Option.bind_some, went]
      refine congrArg (Option.map · (t.os i)) (funext fun o => ?_)
      rw [hiddenLaw, hiddenLaw, Note.start, Note.start, n.index,
        heldParts_put (b := z.b) fun k x a b e => hb (e ▸ n.carried k x a b)]
include hz in
theorem gone_inv (hB : t.st.batches[z.b]? = some B) (k f g' ω ζ x) : Inv A (gone t z B k f g' ω ζ x) := by
  have n := h.note _ z hz
  have grow {i} (c : t.d.gone i) : update t.d.gone z.b true i := by
    by_cases e : i = z.b
    · rw [e]; exact update_self ..
    · exact (update_of_ne e ..).trans c
  refine ⟨(map_set (B' := { B with going := true }) hB rfl).trans h.reqs, fun i y c => ?_, fun i c => ?_, fun a w c => ?_⟩
  · have n := h.note i y c
    exact ⟨n.A, n.index, n.req, fun k x a b => grow (n.carried k x a b), n.opened⟩
  · by_cases e : i = z.b
    · rw [e]; exact hz ▸ Option.some_ne_none _
    · exact h.gone i ((update_of_ne e ..).symm.trans c)
  · by_cases e : a.1 = z.b
    · simp only [gone, here, if_pos e] at c
      split_ifs at c with c'
      have lt : a.2 < z.r.attempts.length := c'.2.1.1
      have mem : z.r.attempts.getD a.2 default ∈ z.r.attempts := by
        rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem _
      have part (k x) (m : x ∈ partsOf z.r k) : update t.d.gone z.b true x.1 := by
        by_cases e : x.1 = z.b
        exacts [e ▸ update_self .., grow (n.carried k x m e)]
      have p : (gone t z B k f g' ω ζ x).st.values.parts a = z.r.attempts.getD a.2 default := if_pos e
      refine ⟨?_, e ▸ update_self .., p ▸ part .kept _ (List.mem_map_of_mem mem), p ▸ part .fresh _ (List.mem_map_of_mem mem)⟩
      rw [← Option.some.inj c, nonces_eq _ _ _ _ _ lt, Held.nonce, p, n.A]; rfl
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := h.tops a w ((if_neg e).symm.trans c)
      have p : (gone t z B k f g' ω ζ x).st.values.parts a = t.st.values.parts a := if_neg e
      refine ⟨?_, grow e₂, p ▸ grow e₃, p ▸ grow e₄⟩
      rw [e₁, Held.nonce, Held.nonce, p]
      have k₁ : (gone t z B k f g' ω ζ x).st.values.kept (t.st.values.parts a).1 = _ :=
        if_neg fun c : _ = z.b => hb (c ▸ e₃)
      have k₂ : (gone t z B k f g' ω ζ x).st.values.fresh (t.st.values.parts a).2 = _ :=
        if_neg fun c : _ = z.b => hb (c ▸ e₄)
      rw [k₁, k₂]
end

theorem tied_go (law : BatchLaw) (hG : G.Sound) (small : G.f ≤ 255) (h : Inv pk.1.2 t) {z : Note Δ} (hz : t.d.note z.b = some z)
    (hb : ¬ t.d.gone z.b) (spoil : Bool) :
    Tied pk.1.2 g t (fun v => going (circuits W Γ Δ C cap pk s) t.d (t.store v) z spoil)
      (going (served W Γ Δ C cap pk s) t.d (t.os, t.st) z spoil) := by
  have n := h.note _ z hz
  obtain ⟨o, ho, m, seen, fit⟩ := n.opened
  obtain ⟨B, hB, er⟩ : ∃ B, t.st.batches[z.b]? = some B ∧ B.req = z.r := by
    have := n.req
    rw [← h.reqs, reqs, List.getElem?_map] at this
    exact Option.map_eq_some_iff.1 this
  rw [funext fun v => going_circuits t.d (st := t.store v) hB spoil, going_served t.d t.os hB, ho, er, ← n.A]
  by_cases ready : Ready C cap t.st z.b B (Δ.known z.pieces).named
  swap
  · rw [if_neg ready, funext fun v => if_neg (show ¬ Ready C cap (t.store v) z.b B _ from ready)]
    exact tied_pure (n.A ▸ h) _
  rw [if_pos ready, funext fun v => if_pos (show Ready C cap (t.store v) z.b B _ from ready)]
  have after' (k f g' ω ζ x) : Tied pk.1.2 g (gone t z B k f g' ω ζ x)
      (fun v => closing (circuits W Γ Δ C cap pk s) t.d z.b spoil ((gone t z B k f g' ω ζ x).store v))
      (closing (served W Γ Δ C cap pk s) t.d z.b spoil (t.os, (gone t z B k f g' ω ζ x).st)) := by
    cases spoil
    exacts [tied_pure (gone_inv h hz hb hB ..) _, tied_pass (x := .spoil z.b) not_false (gone_inv h hz hb hB ..)]
  intro F F' hF e
  have c : t.coord z.b = some (hiddenLaw z t.st.values o) := by simp [Late.coord, hb, hz, ho]
  refine Eq.trans ?_ ((go_law law hG m seen fit t.st.values fun y =>
    mean (lawWith g (closing (served W Γ Δ C cap pk s) t.d z.b spoil (t.os, went t.st z.b B y)) e) F').trans ?_)
  · rw [Late.hid, mean_redo_first n.lt c, hiddenLaw, mean_bind]
    refine mean_congr _ fun y hy => ?_
    rw [mean_map]
    refine congrArg _ (funext fun κ => ?_)
    obtain ⟨a, b⟩ := after_fits law hG (z.start (heldParts t.st.values z.r)) m hy
    have far (i) (hi : z.r.gates ≤ i) : y.2.hidden i = 0 := by
      have := after_far _ hy hi
      rwa [← b] at this
    refine (mean_congr _ fun v hv => ?_).trans ((mean_comm ..).trans (congrArg _ (funext fun k' => (mean_comm ..).trans
      (congrArg _ (funext fun f' => (congrArg (mean · _) (gone_hid h hb ..)).symm.trans
        (after' _ _ _ _ _ (some (y.2, κ)) F F' (n.A ▸ hF) e))))))
    have := circuit_go (Q := W.Q) (R := W.R) hG (run_done hG seen fit κ a) s z.seen t.w1
      ((redo_support (update_self ..) hv).trans (update_self ..)) small far
    refine (congrArg (fun p => mean (lawWith g (p >>= _) e) F) this).trans ?_
    simp only [bind_assoc, pure_bind, lawWith_several, mean_bind]
    rfl
  · refine Eq.trans ?_ (congrArg (fun p => mean (lawWith g (p >>= _) e) F') (true_go ..)).symm
    simp only [bind_assoc, pure_bind, lawWith_several, lawWith_masks, lawWith_sample_seq, mean_bind]
    rfl
end ExactSeeds.Proof.Batch
