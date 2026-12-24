import MoulinMajority.Sealed.Identify.Proof.SeatBase
import MoulinMajority.Sealed.Identify.Proof.EndsSign
import MoulinMajority.Proof.Findings.DealAudit
/-! # What a placed entry gives -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
variable {L : Split.Trace G}
theorem head_honest (hG : G.Ok) (ok : t.Ok) : ∃ j ∈ t.signers \ G.corrupt, (honest t.signers).head? = some j := by
  obtain ⟨j, hj⟩ := honest_nonempty hG (ok.after hG)
  rw [Task.after_old] at hj
  rcases e : honest t.signers with _ | ⟨i, l⟩
  · have : j ∈ honest t.signers := (mem_sort _).2 hj
    rw [e] at this; cases this
  · exact ⟨i, (mem_sort (· ≤ ·)).1 (show i ∈ honest t.signers from e ▸ List.mem_cons_self), rfl⟩
/-- The facts on the machines, for a batch whose honest signers are near and firm. -/
theorem stands_of (hG : G.Ok) {S key K pub rid salt th r κ} {o : Party G → PartyState G} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ pub)
    (all : ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z j (c j) = some a ∧ Near t j rid salt r (o j) κ a ∧ Firm th a) : let q (i : Party G) := (z.1.state i).2
    Stands pub q t c ∧ toldAt q t c = κ.revealed ∧ (Rounds t → ∀ τ, truePart q t c τ = partAt t r o κ.revealed τ) ∧ wordAt q t c = r.word := by
  intro q
  have one (j) (hj : j ∈ t.signers \ G.corrupt) : ∃ b, early' q c j = some b ∧ b.transcript.task = t ∧ pinned b.transcript = r ∧ b.own = o j ∧
      (t.plan.party t j).after b.transcript.gots = .done κ := by
    obtain ⟨a, ha, ⟨-, -, -, -, b, hb, e₁, -, e₂, e₃, u⟩, -, -, -, b', hb', -⟩ := all j hj
    refine ⟨b, by rw [early', show (q j).procs (c j) = some a from ha]; exact hb, e₁, e₂, e₃, (u.resolve_left fun u => ?_).2⟩
    rw [u.1] at hb'; cases hb'
  have told : toldAt q t c = κ.revealed := by
    obtain ⟨j, hj, e⟩ := head_honest hG ok
    obtain ⟨b, hb, -, -, -, u⟩ := one j hj
    simp only [toldAt, e, Option.bind_some, hb, u, Option.getD_some]
  refine ⟨⟨⟨S, key, K, ht, kept⟩, ok, rid, th, fun j hj => ?_⟩, told, fun rd τ => ?_, ?_⟩
  · obtain ⟨a, ha, near, live, e, -, b, hb, -⟩ := all j hj
    exact ⟨a, ha, live, near.1, near.2.1, e, by rw [Option.mem_def.1 hb]; rfl⟩
  · unfold truePart partAt
    rw [told, shownBy_congr (x' := fun j => (o j).received true j) fun j hj => by obtain ⟨b, hb, -, -, e, -⟩ := one j hj; rw [hb, Option.elim_some, e]]
    refine congrArg (· + _) (congrArg both (funext fun k => sum_congr rfl fun i hi => ?_))
    obtain ⟨b, hb, e₁, e₂, e₃, -⟩ := one i (mem_sdiff.2 ⟨Find.rounders_keepers hG ok (by rw [ht]; rfl) hi, disjoint_left.1 rd hi⟩)
    rw [hb, Option.elim_some, e₃, Correct.roundingPair, e₁, ← e₂]; rfl
  · obtain ⟨j, hj, e⟩ := head_honest hG ok
    obtain ⟨b, hb, -, u, -⟩ := one j hj
    rw [wordAt, e, Option.bind_some, hb, ← u]; rfl
theorem Placed.seated (hG : G.Ok) {x : Label G} (u : Placed w z L x) : x.1.Seated w.pub.1 fun i => (z.1.state i).2 := by
  obtain ⟨e, no, rid, salt⟩ := x
  cases e with
  | load => trivial
  | phase t c p part ts msg got =>
    obtain ⟨⟨S, K, ht⟩, ok, kept, -, sub, κ, th, r, o, ⟨im, -⟩, pt, all⟩ := u
    obtain ⟨st, told, tp, -⟩ := stands_of hG ht ok kept fun j hj => (all j hj).2
    exact ⟨st, fun τ m => told ▸ im τ (sub τ m), fun τ m => told ▸ im τ m, fun rd τ m => (pt rd τ (told ▸ m)).trans (tp rd τ).symm⟩
theorem Seated.out (hG : G.Ok) {n log} (u : Seated w z L n log) : ∀ e ∈ log, e.Seated w.pub.1 fun i => (z.1.state i).2 := by
  obtain ⟨-, -, l, rfl, all, -⟩ := u
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact (all x hx).seated hG
theorem tally_kept (B : Cheaters D) (n z) : Tally (!·.isOracle) G.n (B.kept dec n z) 0 fun y k => y.2.length ≤ k := by
  have := tally_joined dec B n z; rw [same G V D dec B n z] at this; exact Tally.unmap this
theorem near_add {p p' r x e d : ℝ} (n : Common.Near p' r x e) (le : p ≤ p' + d) (d0 : 0 ≤ d) (x0 : 0 ≤ x) (r0 : 0 ≤ r + e) : Common.Near p (r + d) x e := by
  have s := Real.sqrt_nonneg (r + e); have s' : √(r + e) ≤ √(r + d + e) := Real.sqrt_le_sqrt (by linarith)
  have q := Real.sq_sqrt r0; have q' := Real.sq_sqrt (show 0 ≤ r + d + e by linarith)
  have hb : p' ≤ (√(r + e) + x) ^ 2 := (Real.sqrt_le_iff.1 n).2
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
theorem two {Z : Type} {W : Z → Type} [∀ z, Countable (W z)] (ν : (z : Z) → PMF (W z)) (p a b : Prog Z W Bool)
    (h : ∀ g, fixed g p true ≤ fixed g a true + fixed g b true) :
    lazy ν p (fun _ => none) true ≤ lazy ν a (fun _ => none) true + lazy ν b (fun _ => none) true := by
  simpa using ByteBlame.Finding.lazy_le_sum ν p [a, b] 0 (by simpa using h)
/-- If a win shows one of two events, it costs their sum. -/
theorem adv_or (A : Threshold.Adversary (layered D) α) (W E E' : α → Config (layered D) → Prop) (h : ∀ y g, W y g → E y g ∨ E' y g) :
    advOf (fun y g => pure (W y g)) A ≤ advOf (fun y g => pure (E y g)) A + advOf (fun y g => pure (E' y g)) A := by
  have := countable_oracle (G := G)
  simp only [advOf, adv_eq', Hop.chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine two _ _ _ _ fun o => ?_
  simp only [Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  show PMF.pure (@decide _ (propDecidable _)) true ≤ PMF.pure (@decide _ (propDecidable _)) true + PMF.pure (@decide _ (propDecidable _)) true
  by_cases w : W y.1 y.2
  · rcases h _ _ w with u | u <;> simp [w, u]
  · simp [w]
theorem endsFollow_of (batch : BatchTrue) (log : LogSeated) : EndsFollow := fun G V D dec B n n₀ M₀ S₀ M v hG room reads gr hv hM => by
  intro e
  have a := batch G V _ D (B.kept dec n) n₀ M₀ S₀ M v hG room gr hv hM
  have b := log G V D dec B n M v hG reads gr hv hM
  have l : Sealed.own G M ≤ e := Nat.le_add_left ..
  have c₁ := gr.2.2 _ _ (1 / 2 ^ 384) l (by positivity)
  have c₂ := gr.2.2 _ _ (1 / 2 ^ 512) l (by positivity)
  have d₁ := gr.2.2 e e (1 / 2 ^ 384) le_rfl (by positivity)
  have d₂ := gr.2.2 e e (1 / 2 ^ 512) le_rfl (by positivity)
  rw [add_assoc]
  refine near_add a ((adv_or (B.kept dec n) _ _ _ fun y g ⟨⟨x, mx, bad⟩, bud⟩ => ?_).trans (add_le_add le_rfl (b.trans (add_le_add c₁.1 c₂.1))))
    (add_nonneg d₁.2 d₂.2) ?_ ?_
  · have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
    have h₁ := (gr.1 e e _ _ le_rfl μ0 le_rfl).2.2.1
    have h₂ := (gr.1 e e (1 / 2 ^ 384) _ le_rfl (by positivity) le_rfl).2.2.1
    have h₃ := (gr.2.1 e e M (1 / 2 ^ 384) le_rfl (by positivity)).2.2.1
    unfold rootTerm; linarith
  · have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
    have h₁ := (gr.1 e e _ _ le_rfl μ0 le_rfl).2.2.2
    have h₂ := (gr.1 e e (1 / 2 ^ 384) _ le_rfl (by positivity) le_rfl).2.2.2
    have h₃ := (gr.2.1 e e M (1 / 2 ^ 384) le_rfl (by positivity)).2.2.2
    have h₄ : (0 : ℝ) ≤ 6 * secrets G M ^ 2 / 2 ^ 513 := by positivity
    have h₅ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
    have h₆ : 0 ≤ checkError G := by unfold checkError; positivity
    unfold addedTerm; linarith [d₂.2]
  · by_cases s : x.Seated g.log.pub.1 fun i => (g.state i).2
    · refine .inl ⟨?_, bud⟩
      cases x with
      | load => exact (bad ⟨s, trivial⟩).elim
      | phase t c => exact ⟨t, c, s.1, fun f => bad ⟨s, f⟩⟩
    · exact .inr ⟨x, mx, s⟩
end MoulinMajority.Sealed.Identify.Sure
