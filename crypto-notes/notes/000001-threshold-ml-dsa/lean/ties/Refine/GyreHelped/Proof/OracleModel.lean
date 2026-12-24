import Refine.GyreHelped.Proof.OraclePay
/-! # The host between against the reduction and the model -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

attribute [-simp] List.ofFn_succ
variable {P : Setting} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {share : Fin P.N → Layer.KeyShare lock P.N}
  {key : Fin P.N → Fin P.N → Bytes} {sk : Pair} {L : Name → List (Fin P.N)} {ids : List Name} {T : Table P.N}
  {U : Tab (Spot.V (C := C))} {m : Layer.State lock P.N} {D c a : ℕ}

/-- Replies that `E` relates, equal records and tied tables. -/
def Backs {ρ : Type} (E : ρ → ρ → Prop) (L : Name → List (Fin P.N)) (ids : List Name) (T : Table P.N) (ns : Recs P)
    (r : (ρ × Recs P) × Tab (Spot.V (C := C))) (r' : ρ × Layer.State lock P.N) : Prop :=
  E r.1.1 r'.1 ∧ (r.1.2 = ns ∧ r'.2.nonces = ns) ∧ Tie L ids T r.2 r'.2

variable [Wide]
/-- The streams under the digest of `τ` against the model's pads at `τ`. -/
theorem grp_step {Kx Γ : Type} [AddCommGroup Γ] [Fintype Γ] {tr : Kx → Tr} {pads : Kx → Option (Fin P.N → Γ)} {rel} {τ d A}
    (h : Tie L ids T U m) (f : From T ids U tr pads rel) (e : link T ids (tr τ) = some d) (used : pads τ = none → ¬ Used m (tr τ))
    (law : Sim (rel τ) (sample (unif (Hon C → Blk P.N))) (sample (Layer.fill A 0))) :
    Pays (fun r r' => rel τ r.1 r'.1 ∧ ((r.2 = U ∧ r'.2 = pads) ∨ (U (.grp d) = none ∧ r.2 = update U (.grp d) (some r.1) ∧
      r'.2 = update pads τ (some r'.1)))) (pot D c a U) (peek Spot.law (.grp d) U) (Layer.padAt A pads τ) fun r => pot D c a r.2 := by
  unfold Layer.padAt
  rcases k : pads τ with _ | p
  · have := h.fresh e (used k)
    rw [peek_none _ this]
    exact (Pays.of_sim law).bind fun u p r => .pure ⟨r, .inr ⟨this, rfl, rfl⟩⟩ (pot_mono (pend_other (by simp) _) le_rfl le_rfl)
  · obtain ⟨d', u, e', b, r⟩ := f τ p k
    obtain rfl := Option.some.inj (e.symm.trans e')
    rw [peek_some _ b]
    exact .pure ⟨r, .inl ⟨rfl, rfl⟩⟩ le_rfl

theorem back1_step (h : Tie L ids T U m) {n j msg d r} (e : link T ids (n, msg, []) = some d) (hr : m.nonces[n]? = some r)
    (k : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) :
    Pays (Backs Eq L ids T (m.nonces.set n { r with msg1 := update r.msg1 j (some msg) })) (pot D c a U) ((back1 P C m.nonces n j msg d).serve (peek Spot.law) U)
      (model sk C K share (.inr (.round1 n j msg)) m) fun r => pot D c a r.2 := by
  simp only [back1, hr, model_one hr k, if_pos k, serve_seq, serve_call, serve_pure]
  have sa : setAt m.nonces n = some r.S := by rw [setAt, hr]; rfl
  refine (grp_step (τ := (n, msg)) h h.one e (fun k => ?_) ((pads_one ⟨j, mem_sdiff.2 ⟨k.1, k.2.1⟩⟩).imp fun u p t => ⟨_, sa, t⟩)).bind ?_
  · rintro (⟨τ, t, s⟩ | ⟨τ, t, -⟩ | ⟨τ, t, -⟩)
    exacts [s (tr1_inj t ▸ k), by simp [tr1, tr2] at t, by simp [tr1, tr3] at t]
  rintro ⟨u, U'⟩ ⟨p, pads⟩ ⟨rel, cases⟩
  dsimp only at rel cases
  obtain ⟨A, hA, rfl⟩ := id rel
  obtain rfl := Option.some.inj (sa.symm.trans hA)
  refine .pure ⟨rfl, ⟨rfl, rfl⟩, Tie.set (m := { m with pads1 := pads }) ?_ hr rfl fun _ => id⟩ le_rfl
  rcases cases with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩
  · exact h
  · refine h.draw u e rfl rfl (.inl ⟨(n, msg), rfl, by simp⟩) (fun t => Or.imp_left fun ⟨τ, a, b⟩ => ⟨τ, a, ?_⟩) (h.one.put e k' rel)
      (h.two.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => id) (h.three.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => id)
    by_cases s : τ = (n, msg) <;> simp [s, b]

theorem back2_step (h : Tie L ids T U m) {n j y x d r} (e : link T ids (n, y, [ofFn x]) = some d) (hr : m.nonces[n]? = some r)
    (hj : j ∈ r.S \ C) (hm : r.msg1 j = some y) (k : r.e2 j = none) :
    Pays (Backs Eq L ids T (m.nonces.set n { r with e2 := update r.e2 j (some x) })) (pot D c a U) ((back2 P C share m.nonces n j x d).serve (peek Spot.law) U)
      (model sk C K share (.inr (.round2 n j x)) m) fun r => pot D c a r.2 := by
  simp only [back2, hr, model_two hr hm k, hm, if_pos k, serve_seq, serve_call, serve_pure]
  have sa : setAt m.nonces n = some r.S := by rw [setAt, hr]; rfl
  refine (grp_step (τ := (n, y, x)) h h.two e (fun k => ?_) ((pads_two ⟨j, hj⟩).imp fun u p t => ⟨_, sa, t⟩)).bind ?_
  · rintro (⟨τ, t, -⟩ | ⟨τ, t, s⟩ | ⟨τ, t, -⟩)
    exacts [by simp [tr1, tr2] at t, s (tr2_inj t ▸ k), by simp [tr2, tr3] at t]
  rintro ⟨u, U'⟩ ⟨p, pads⟩ ⟨rel, cases⟩
  dsimp only at rel cases
  obtain ⟨A, hA, rfl⟩ := id rel
  obtain rfl := Option.some.inj (sa.symm.trans hA)
  refine .pure ⟨rfl, ⟨rfl, rfl⟩, Tie.set (m := { m with pads2 := pads }) ?_ hr rfl fun _ => id⟩ le_rfl
  rcases cases with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩
  · exact h
  · refine h.draw u e rfl rfl (.inr (.inl ⟨(n, y, x), rfl, by simp⟩)) (fun t => Or.imp_right (Or.imp_left fun ⟨τ, a, b⟩ => ⟨τ, a, ?_⟩))
      (h.one.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => id) (h.two.put e k' rel)
      (h.three.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => id)
    by_cases s : τ = (n, y, x) <;> simp [s, b]

theorem back3_step (ht : P.t = image P.a.2 sk) (h : Tie L ids T U m) {n id y x' psi psi' d r} {j : {j // j ∉ C}} (hid : ids[n]? = some id)
    (nd : (L id).Nodup) (e : link T ids (tr3 (n, y, x', psi, psi')) = some d) (hr : m.nonces[n]? = some r) (hj : j.1 ∈ r.S)
    (hm : r.msg1 j = some y) (he : r.e2 j = some x') (k : r.v3 j = none) :
    Pays (Backs (fun v v' => ∀ w, Third.flat (L id) (v.getD 0 + w) = Third.flat (L id) (v'.getD 0 + w)) L ids T
      (m.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) })) (pot D c a U)
      ((back3 P C K share (L id) m.nonces n j psi psi' d).serve (peek Spot.law) U)
      (model sk C K share (.inr (.round3 n j psi psi')) m) fun r => pot D c a r.2 := by
  have hN := P.signers.2.2
  simp only [back3, hr]
  set r' : Layer.NonceRec lock P.N := { r with v3 := update r.v3 j (some (psi, psi')) } with hr'
  have h1 : Tie L ids T U { m with nonces := m.nonces.set n r' } := h.set hr rfl fun i t => by
    by_cases s : i = j <;> simp [hr', s, t]
  have at' : (m.nonces.set n r')[n]? = some r' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 hr).1
  by_cases pass : Passes r.d P.t (Wrapped.chal H (P.mu y) (Layer.highOfPacked r.d x')) (Layer.highOfPacked r.d x', psi, psi')
  swap
  · have : model sk C K share (.inr (.round3 n j psi psi')) m = pure (none, { m with nonces := m.nonces.set n r' }) := by
      simp only [model, Layer.parties, hr, hm, he, if_pos k, ← ht]
      exact if_neg pass
    simp only [this, hm, he, if_pos k, if_neg pass]
    exact .pure ⟨fun _ => rfl, ⟨rfl, rfl⟩, h1⟩ le_rfl
  simp only [model_three hr ht hm he k pass, hm, he, if_pos k, if_pos pass, serve_seq, serve_call, serve_pure]
  have unsown := h.unsown e hr k
  rw [peek_none _ unsown, LawfulMonad.bind_assoc, ← seed_law]
  let bad : Set F11 := {g | U (.pub (.head (lockInp d j.1 g))) ≠ none}
  have first : Pays (fun s g => g = seedOf s ∧ g ∉ bad) (pot D c a U) (sample (unif Head)) (sample ((unif Head).map seedOf))
      fun s => pot D c a (update U (.seed d j) (some s)) := by
    have : (sample ((unif Head).map seedOf) : Pg _).Same (seedOf <$> sample (unif Head)) := by
      have := Prog.Same.sample_map (Q := Empty) (R := fun _ => Unit) (unif Head) seedOf pure
      rwa [bind_pure] at this
    intro F F' f1 f2
    rw [lawOf, lawOf, this.env_law]
    refine (Pays.map_right (g := seedOf) ((Pays.draw (Φ := fun s => pot D c a (update U (.seed d j) (some s))) (unif Head)
      (fun s => seedOf s ∉ bad) ?_).imp ?_)) F F' f1 f2
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 bad.toFinite.encard_lt_top.ne
      have le := mean_unif_set bad n hn.ge
      rw [← seed_law, mean_map, show (Fintype.card F11 : ℝ≥0∞) = (q : ℝ≥0∞) ^ 11 by rw [card_F11, Nat.cast_pow], div_eq_mul_inv] at le
      simp only [not_not]
      rw [mean_add]
      refine (add_le_add le (mean_le (c := pot D c a U - n * εq) _ fun s _ => ?_)).trans ?_
      · refine ENNReal.le_sub_of_add_le_right (by simp [εq, ENNReal.mul_ne_top, q]) ?_
        have := pend_seed unsown s
        rw [show Set.encard {g | U (.pub (.head (lockInp d j.1 g))) ≠ none} = n from hn.symm] at this
        unfold pot
        grw [← this]
        simp only [ENat.toENNReal_add, ENat.toENNReal_coe, add_mul]
        exact le_of_eq (by ring)
      · refine (add_tsub_cancel_of_le ?_).le
        have := pend_seed unsown 0
        rw [show Set.encard {g | U (.pub (.head (lockInp d j.1 g))) ≠ none} = n from hn.symm] at this
        unfold pot
        grw [← this]
        simp only [ENat.toENNReal_add, ENat.toENNReal_coe, add_mul]
        exact le_add_right (le_add_right le_add_self)
    · rintro s _ ⟨rfl, t⟩
      exact ⟨⟨rfl, t⟩, le_rfl⟩
  refine first.bind ?_
  rintro s _ ⟨rfl, miss⟩
  simp only [pure_bind]
  have h2 := h1.sow (j := j) s e ⟨r', at', by simp [hr']⟩
  have nm : Names T ids ((n, y, x', psi, psi'), j.1, seedOf s) (lockInp d j.1 (seedOf s)) := names_iff.2 ⟨d, e, rfl⟩
  have u0 : update U (.seed d j) (some s) (.pub (.head (lockInp d j.1 (seedOf s)))) = .none := by
    rw [update_of_ne (by simp)]; exact not_not.1 miss
  have t0 : T (.head (lockInp d j.1 (seedOf s))) = .none := by
    by_contra t
    obtain ⟨v, t⟩ := Option.ne_none_iff_exists'.1 t
    rw [(h2.head _ v).2 (.inl t)] at u0; cases u0
  have m0 : m.table ((n, y, x', psi, psi'), j.1, seedOf s) = .none := (h2.at_lock hN nm t0).symm.trans u0
  simp only [Layer.oracleAt, m0]
  rw [peek_none _ u0, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine (Pays.of_sim (Sim.refl (sample (unif Head)))).bind ?_
  rintro G _ rfl
  simp only [pure_bind]
  have h3 := h2.mirrored (inst := fun a b => Classical.propDecidable (a = b)) hN nm t0 G
  have sa : setAt (m.nonces.set n r') n = some r.S := by rw [setAt, at']; rfl
  refine ((grp_step (τ := (n, y, x', psi, psi')) h3 h3.three e (fun k => ?_) ((pads_three ⟨j, mem_sdiff.2 ⟨hj, j.2⟩⟩ nd).imp
    fun u p t => ⟨_, sa, id, hid, t⟩)).mono (pot_mono (pend_sown hN (by simp) _ _) le_rfl le_rfl)).bind ?_
  · rintro (⟨τ, t, -⟩ | ⟨τ, t, -⟩ | ⟨τ, t, s⟩)
    exacts [by simp [tr1, tr3] at t, by simp [tr2, tr3] at t, s (tr3_inj t ▸ k)]
  rintro ⟨u, U'⟩ ⟨p, pads⟩ ⟨rel, cases⟩
  dsimp only at rel cases
  obtain ⟨A, hA, id', hid', ag⟩ := _root_.id rel
  obtain rfl := Option.some.inj (sa.symm.trans hA)
  obtain rfl := Option.some.inj (hid.symm.trans hid')
  refine .pure ⟨fun w => flat_third_congr ?_ fun i hi => ?_, ⟨rfl, rfl⟩, ?_⟩ le_rfl
  · simp only [send3, Option.getD_some, Prod.fst_add, (ag j).1]
  · simp only [send3, Option.getD_some, Prod.snd_add, Pi.add_apply, (ag j).2 i hi]
  rcases cases with ⟨rfl, rfl⟩ | ⟨k', rfl, rfl⟩
  · exact h3
  · refine h3.draw u e rfl rfl (.inr (.inr ⟨(n, y, x', psi, psi'), rfl, by simp⟩))
      (fun t => Or.imp_right (Or.imp_right fun ⟨τ, a, b⟩ => ⟨τ, a, ?_⟩))
      (h3.one.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => _root_.id)
      (h3.two.mono (.refl _) List.prefix_rfl (grp_keep k') fun _ _ _ => _root_.id) (h3.three.put e k' rel)
    by_cases s : τ = (n, y, x', psi, psi') <;> simp [s, b]
end Refine.GyreHelped
