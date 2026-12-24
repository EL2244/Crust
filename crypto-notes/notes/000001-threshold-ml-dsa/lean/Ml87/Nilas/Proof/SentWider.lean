import Ml87.Nilas.Proof.SentTop
import Ml87.Nilas.Proof.LeakQuantum
-- A copy of `Nilas.Proof.SentWider` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The win on responses holds the wins by Reveals and the clause of Corollary 1 -/
noncomputable section
namespace Nilas.Sent.Wide
open Nilas Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps Nilas.Count Nilas.Sent
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {γ : (x : Point I.PK P.b) → x.Ans} {a : Rho × Mat}

/-- The responses of a run on a message, with its bound nonces that took the message, are at most the Reveals logged for it. -/
def Paid (a : Rho × Mat) (t : Noted P I) : Prop := ∀ ℓ r v m (B : Finset ℕ), t.1.1.runs ℓ = some r → r.vouch a = some v →
  (∀ n ∈ B, (∃ mu, BoundTo r mu n) ∧ t.2.took (ℓ, n) = m) → t.2.sent.count (ℓ, m) + B.card ≤ t.1.1.log.count (r.p, v, m)

/-- The invariant at a run that may not have finished yet, read at a later form of it. -/
theorem Paid.at {t : Noted P I} (h : Paid a t) (k : True' γ a t) {ℓ r r' v m} {B : Finset ℕ} (hr : t.1.1.runs ℓ = some r) (l : r.Later r')
    (hv : r'.vouch a = some v) (hB : ∀ n ∈ B, (∃ mu, BoundTo r mu n) ∧ t.2.took (ℓ, n) = m) :
    t.2.sent.count (ℓ, m) + B.card ≤ t.1.1.log.count (r'.p, v, m) := by
  cases e : r.vouch a with
  | some w =>
    cases (vouch_later l e).symm.trans hv
    rw [l.p]; exact h ℓ r _ m B hr e hB
  | none =>
    have : B = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨⟨mu, b⟩, -⟩ := hB n hn
      obtain ⟨q, w, hq, hw, -⟩ := k.took ℓ r mu n hr b
      cases hr.symm.trans hq
      cases e.symm.trans hw
    rcases k.sent ℓ m with z | ⟨q, w, hq, hw, -⟩
    · simp [this, z]
    · cases hr.symm.trans hq
      cases e.symm.trans hw
theorem Paid.calm {g g' : Leak.Seen P I} {N} (h : Paid a (g, N)) (k : True' γ a (g, N)) (c : Calm g.1 g'.1) : Paid a (g', N) := by
  intro ℓ r' v m B e hv hB
  show N.sent.count (ℓ, m) + B.card ≤ g'.1.log.count (r'.p, v, m)
  rw [c.1]
  rcases c.2 ℓ r' e with ⟨r, hr, q⟩ | ⟨e', no⟩
  · exact h.at k hr q.1 hv fun n hn => ⟨(hB n hn).1.imp fun mu b => q.2.1 mu n b, (hB n hn).2⟩
  · have : B = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨⟨mu, b⟩, -⟩ := hB n hn
      exact no mu n b
    rcases k.sent ℓ m with z | ⟨q, w, hq, -⟩
    · have z' : N.sent.count (ℓ, m) = 0 := z
      simp [this, z']
    · exact absurd (k.good ℓ q hq).1 (e' ▸ lt_irrefl _)
theorem answer_gone (g : State P I) (ℓ n ops) : Leaves (fun y => y.1.isOk = true → ∃ r r' e β, g.runs ℓ = some r ∧
    y.2.runs ℓ = some r' ∧ r.nonces n = some e ∧ e.bound = some β ∧ r'.nonces n = none)
    (Nilas.host P I a (.answer ℓ n ops) g) := by
  have k (r : Run I.PK P.b) : Leaves (fun x => x.1.isOk = true → ∃ e β, r.nonces n = some e ∧ e.bound = some β ∧
      x.2.nonces n = none) (answer P a n ops r) := by
    unfold answer
    split
    next o y op cm β _ hn =>
      exact leaves_ite (fun _ c => nomatch c) fun _ => leaves_ite (fun _ c => nomatch c) fun _ =>
        leaves_seq _ fun _ => leaves_ite (fun _ c => nomatch c) fun _ => leaves_seq _ fun _ =>
          leaves_ite (fun _ c => nomatch c) fun _ _ => ⟨_, β, hn, rfl, update_self ..⟩
    · exact fun c => nomatch c
  refine (leaves_onRun ℓ g k).mono fun y hy ok => ?_
  rcases hy with rfl | ⟨r, r', er, -, x, e⟩
  · cases ok
  · obtain ⟨z, β, h⟩ := x ok
    exact ⟨r, r', z, β, er, by rw [e]; exact update_self .., h⟩
theorem Paid.step {K} {t : Noted P I} (h : Paid a t) (k : True' γ a t) (x : Leak.Call P I) :
    ∀ y ∈ (Leak.above γ a K x t.1).support, Paid a (y.2, note x y.1 t.2) := by
  intro y hy
  have l := (k.step x y hy).2.1
  obtain ⟨g, N⟩ := t
  rcases x with x | ℓ
  swap
  · cases (PMF.mem_support_pure_iff ..).1 hy
    exact h.calm k (.refl _)
  rw [Leak.above_inl, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have calm (hx : ∀ ℓ n salt ds sum ctx M, x ≠ .reveal ℓ n salt ds sum ctx M) : Calm g.1 z.2 :=
    fixed_leaves γ (Nilas.leaves_via (calm_host g.1 x hx) _) z hz
  cases x with
  | reveal ℓ n salt ds sum ctx M =>
    rcases reveal_effect g.1 ℓ n salt ds sum ctx M z hz with ⟨no, c⟩ | ⟨ok, r, r', v, hr, e, lg, hv, hp, sp, rest, own⟩
    · simp only [note, no, Bool.false_eq_true, if_false]
      exact h.calm (g' := (z.2, g.2)) k c
    have here : z.2.runs ℓ = some r' := by rw [e]; exact update_self ..
    simp only [note, ok, if_true]
    intro j q w m B hq hw hB
    show N.sent.count (j, m) + B.card ≤ z.2.log.count (q.p, w, m)
    rw [lg, List.count_cons]
    by_cases c : j = ℓ
    · subst c
      cases here.symm.trans hq
      cases hv.symm.trans hw
      obtain ⟨q', hq', k'⟩ := l.runs j r hr
      cases here.symm.trans hq'
      have base := h.at k (B := B.erase n) (m := m) hr k' hv fun i hi => by
        obtain ⟨⟨mu, x, β, h1, h2⟩, tk⟩ := hB i (Finset.mem_of_mem_erase hi)
        have ne := Finset.ne_of_mem_erase hi
        refine ⟨⟨mu, x, β, (rest i ne).symm.trans h1, h2⟩, ?_⟩
        have tk' : update N.took (j, n) (formatted ctx M) (j, i) = m := tk
        rwa [update_of_ne (fun c => ne (Prod.mk.inj c).2)] at tk'
      have base' : N.sent.count (j, m) + (B.erase n).card ≤ g.1.log.count (r'.p, v, m) := base
      by_cases mem : n ∈ B
      · have tk' : update N.took (j, n) (formatted ctx M) (j, n) = m := (hB n mem).2
        rw [update_self] at tk'
        rw [Finset.card_erase_of_mem mem] at base'
        have := Finset.card_pos.2 ⟨n, mem⟩
        rw [if_pos (by simp [hp, tk'])]
        omega
      · rw [Finset.erase_eq_of_notMem mem] at base'; omega
    · have hq' : g.1.runs j = some q := by have : z.2.runs j = some q := hq; rwa [e, update_of_ne c] at this
      have := h j q w m B hq' hw fun i hi => ⟨(hB i hi).1, by
        have tk' : update N.took (ℓ, n) (formatted ctx M) (j, i) = m := (hB i hi).2
        rwa [update_of_ne (fun d => c (Prod.mk.inj d).1)] at tk'⟩
      have this' : N.sent.count (j, m) + B.card ≤ g.1.log.count (q.p, w, m) := this
      omega
  | answer ℓ n ops =>
    have c := calm nofun
    have base := h.calm (g' := (z.2, g.2)) k c
    simp only [note]
    split_ifs with ok
    swap
    · exact base
    obtain ⟨r, r', e, β, hr, hr', hn, hb, gone⟩ := fixed_leaves γ (Nilas.leaves_via (answer_gone g.1 ℓ n ops) _) z hz ok
    intro j q w m B hq hw hB
    show ((ℓ, N.took (ℓ, n)) :: N.sent).count (j, m) + B.card ≤ z.2.log.count (q.p, w, m)
    by_cases eq : (ℓ, N.took (ℓ, n)) = (j, m)
    swap
    · have := base j q w m B hq hw hB
      simpa only [List.count_cons, beq_iff_eq, if_neg eq, Nat.add_zero] using this
    cases eq
    cases hr'.symm.trans hq
    rcases c.2 ℓ r' hr' with ⟨r0, hr0, qt⟩ | ⟨e', -⟩
    swap
    · exact absurd (k.good ℓ r hr).1 (e' ▸ lt_irrefl _)
    cases hr.symm.trans hr0
    have out : n ∉ B := fun mem => by
      obtain ⟨⟨_, _, _, x, _⟩, -⟩ := hB n mem
      rw [gone] at x; cases x
    have := h.at k (B := insert n B) (m := N.took (ℓ, n)) hr qt.1 hw fun i hi =>
      (Finset.mem_insert.1 hi).elim (fun x => by subst x; exact ⟨⟨β.mu, e, β, hn, hb, rfl⟩, rfl⟩)
        fun hi => ⟨(hB i hi).1.imp fun mu b => qt.2.1 mu i b, (hB i hi).2⟩
    have this' : N.sent.count (ℓ, N.took (ℓ, n)) + (insert n B).card ≤ g.1.log.count (r'.p, w, N.took (ℓ, n)) := this
    rw [Finset.card_insert_of_notMem out] at this'
    rw [List.count_cons_self, c.1]
    omega
  | _ => exact h.calm (g' := (z.2, g.2)) k (calm nofun)
theorem paid_run (n : ℕ) (𝒜 : Leak.Adversary P I) : ∀ x ∈ (fixed γ (run P I n 𝒜)).support, Paid x.1 x.2.2 := by
  intro x hx
  simp only [Sent.run, fixed_seq, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, ks, -, r, hr, rfl⟩ := hx
  rw [Common.via_serve, Split.fixed_serve, law_host] at hr
  refine (lawWith_inv (Inv := fun t => True' γ a t ∧ Paid a t) (fun x t h y hy => ?_) _
    ⟨true_start _, fun _ _ _ _ _ e => (nomatch e)⟩ r hr).2
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨(h.1.step x z hz).1, h.2.step h.1 x z hz⟩
theorem ends {out : Output I} {t : Noted P I} (h : Paid a t) :
    fixed γ (Nilas.wins P I a out (Leak.exposed a t.1 (vouchOf γ a out))) True ≤ fixed γ (Sent.wins P I a out t) True := by
  rw [fixed_jwins, fixed_swins]
  refine mean_ind_mono _ fun vs _ ⟨T, nd, p, k, hk, hc, hp, few⟩ => ⟨T, nd,
    List.length_pos_iff.1 (Nat.zero_lt_of_lt few), p, k, hk, fun m => hc (List.mem_append_right _ m), hp,
    fun ⟨ℓ, r, hr, rp, rv⟩ => ?_⟩
  obtain ⟨j, nl, q, hq, qp, qv⟩ : ∃ j ∉ t.1.2, ∃ q, t.1.1.runs j = some q ∧ q.p = p ∧ q.vouch a = some (vouchOf γ a out) := by
    by_contra no
    have all (k r') (e : t.1.1.runs k = some r') (ep : r'.p = p) (ev : r'.vouch a = some (vouchOf γ a out)) : k ∈ t.1.2 :=
      not_not.1 fun m => no ⟨k, m, r', e, ep, ev⟩
    refine hc (List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, all ℓ r hr rp rv, ?_⟩))
    rw [hr, Option.filter_some, if_pos (decide_eq_true ⟨rv, fun k r' e ep => all k r' e (ep.trans rp)⟩), Option.map_some, rp]
  refine ⟨j, nl, ⟨q, hq, qp, qv⟩, lt_of_le_of_lt ?_ few⟩
  have := h j q _ (formatted out.ctx out.M) ∅ hq qv nofun
  rw [qp] at this
  exact this
/-- Each win of Theorem A's game with leaks is a win when responses are counted, with no clash term. -/
theorem leakLeSent (n : ℕ) (𝒜 : Leak.Adversary P I) : Leak.chance P I n 𝒜 ≤ Sent.chance P I n 𝒜 := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simpa using le_sum_of_fixed Point.law {()} (Leak.gameOf P I (Nilas.wins P I) n 𝒜) (fun _ => Sent.gameOf P I (Sent.wins P I) n 𝒜) fun γ => by
    rw [Finset.sum_singleton, Leak.fixed_gameOf, Sent.fixed_gameOf, mean_drop]
    exact mean_mono _ fun x hx => ends (paid_run n 𝒜 x hx)
theorem wider : Wider := fun P I => ⟨leakLeSent, fun a t p v msg m none few ⟨ℓ, f⟩ => by
  refine ⟨ℓ, none ℓ f, f, lt_of_le_of_lt ?_ few⟩
  rw [List.count_eq_countP]
  refine List.countP_mono_left fun x _ hx => ?_
  have : x = (ℓ, msg) := by simpa using hx
  subst this
  simp [f]⟩
theorem pointwise : Pointwise := fun _ _ _ _ x s hx => by
  obtain ⟨y, rfl⟩ := Leak.oracle_point hx
  exact ⟨call y, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
end Nilas.Sent.Wide
