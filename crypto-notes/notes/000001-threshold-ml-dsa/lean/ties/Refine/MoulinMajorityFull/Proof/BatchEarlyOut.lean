import Refine.MoulinMajorityFull.Proof.BatchEarlyOutIs
import Refine.MoulinMajorityFull.Proof.BatchEarlyOutKeep
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common Moulin MoulinMajority
open moulin_majority_full.batch moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem outputs_spec {c : program.Program} {m : Prog} (hc : Prog.Is c m) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {t : MoulinMajority.Task G}
    (ht : t = .batch S key K) (few : K ≤ 32) {i : Party G} {own : Option (PartyState G)} {p : dealt.Points} {kv : ℕ → Fp}
    (mine : ∀ o, own = some o → Audit.Tab IsP p.kept.val (t.plan.count t true).1 (fun k => (t.plan.points t i o true k).1) ∧
      Audit.Tab IsQ p.kept_q.val (t.plan.count t true).2 (fun k => (t.plan.points t i o true k).2) ∧
      ∀ k < (t.plan.count t true).1, kv k = (t.plan.points t i o true k).1)
    (hub : own = none → p.kept.val = [] ∧ p.kept_q.val = []) {r : Broadcast G} {lw : Slice Usize}
    (hl : Audit.Tab (fun (x : Usize) n => x.val = n) lw.val K (candidateOf t r)) (low : ∀ τ < K, candidateOf t r τ < 2 * K)
    {images dy : Slice field.Fq} {word : Vals} {dyv : ℕ → Fq} (hi : Audit.Tab IsQ images.val (1536 * K) fun k => (word k).2)
    (hd : Audit.Tab IsQ dy.val (if own.isSome then 0 else 5632 * K) dyv) {out : MoulinMajority.Outputs Affine} {o' : MoulinMajority.Outputs Fp} (told : out.revealed = o'.revealed)
    (held : ∀ o, own = some o → ∀ x k, t.plan.eval t i o (out.shared x k) = o'.shared x k) {shown : Slice Revealed}
    (hmo : ∀ k < 2816, o'.shared .keyMask k = kv (5632 * K + k))
    (rising : (shown.val.map (·.number.val)).Pairwise (· < ·)) (each : ∀ s ∈ shown.val, AttemptAt m kv t.plan.kept K (candidateOf t r) s o')
    (cover : ∀ τ, (o'.revealed τ).isSome → ∃ k, ∃ hk : k < shown.val.length, shown.val[k].number.val = τ) (past : ∀ τ, K ≤ τ → o'.revealed τ = none)
    {tries : Usize} (htries : tries.val = K) :
    batch.outputs c p lw images dy shown tries ⦃ outs => OutputsIs t i outs out r word (fun τ k => dyv (2816 * candidateOf t r τ + k)) own ⦄ := by
  have big := Code.usize_big
  have nk : t.plan.kept = 6130 * K + 2816 := by rw [ht]; rfl
  have nq : t.plan.keptModQ = 5632 * K := by rw [ht]; rfl
  have tK : t.attempts = K := by rw [ht]; rfl
  have ck : (t.plan.count t true).1 = t.plan.kept + 8 := by rw [ht]; rfl
  have cq : (t.plan.count t true).2 = 5632 * K + 16 := by rw [ht]; rfl
  obtain ⟨N, kq, hk, hq, n0, hkq⟩ : ∃ N kq, Audit.Tab IsP p.kept.val N kv ∧ Audit.Tab IsQ p.kept_q.val (if N = 0 then 0 else 5632 * K + 16) kq ∧
      N = (if own.isSome then t.plan.kept + 8 else 0) ∧ ∀ o, own = some o → ∀ k, kq k = (t.plan.points t i o true k).2 := by
    cases own with
    | none => exact ⟨0, 0, by rw [(hub rfl).1]; exact Tab.nil _, by rw [(hub rfl).2]; exact Tab.nil _, rfl, nofun⟩
    | some o =>
      obtain ⟨a, b, e⟩ := mine o rfl
      refine ⟨_, _, (ck ▸ a).congr fun k u => (e k (by rw [ck]; exact u)).symm,
        by simp only [Option.isSome_some, if_true]; rw [if_neg (show t.plan.kept + 8 ≠ 0 by omega), ← cq]; exact b, rfl,
        by rintro _ ⟨⟩ _; rfl⟩
  have zero : N = 0 ↔ own = none := by cases own <;> simp [n0]
  have hN : t.plan.kept ≤ N ∨ N = 0 := by rw [n0]; split_ifs <;> simp
  have hd' : Audit.Tab IsQ dy.val (if N = 0 then 5632 * K else 0) dyv := by cases own <;> simpa [zero] using hd
  let Q (s : Revealed) (e : Option (Usize × alloc.vec.Vec field.Fp × Attempt)) : Prop := ∃ sh tr, e = some (s.number, sh, tr) ∧
    ∃ x, out.revealed s.number.val = some x ∧ Audit.Tab IsP sh.val 2816 x ∧ Audit.Tab IsQ tr.image.val 1536 (fun j => (word (1536 * s.number.val + j)).2) ∧
      Audit.Tab IsQ tr.z.val (if own.isSome then 0 else 1280) (fun k => dyv (2816 * candidateOf t r s.number.val + k)) ∧
      ∀ o, own = some o → Online.PointsIs tr s.number.val ((keptOf t out r).out i o)
  have one (s) (u : s ∈ shown.val) : batch.keep c p lw images dy s ⦃ y => Q s (some y) ⦄ := by
    have h := each s u
    refine spec_mono (keep_spec hc hk hN (by omega) few (Nq := 5632 * K + 16) (fun _ => by omega) hq hl low hi hd' h) ?_
    rintro ⟨_, sh, tr⟩ ⟨rfl, a1, a2, a3, a4⟩
    obtain ⟨x, ex, -⟩ := h.nx.2
    refine ⟨sh, tr, rfl, x, told ▸ ex, by simpa [ex] using a1, a2, by cases own <;> simpa [zero] using a3, ?_⟩
    rintro o rfl
    obtain ⟨b1, b2, b3⟩ := a4 (by simp [zero])
    refine ⟨b1.congr fun n _ => ?_, b2.congr fun n _ => (held o rfl _ _).symm, b3.congr fun n u => ?_⟩
    · simp only [Gate.gateOf, keptOf, held o rfl]
    · simp [keptOf, told, ex, u, hkq o rfl]
  unfold batch.outputs
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, bind_tc_ok]
  step as ⟨n2, e2⟩
  refine spec_bind (candidate_tab _ n2 hk.deref (by omega)) fun s1 t1 => spec_bind (to_vec_val _ s1 fun _ => rfl) fun v1 e1 => ?_
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × Attempt)) => List.Forall₂ Q shown.val v.val) ?_ fun v hv => ?_
  · unfold batch.outputs_loop
    refine Plan.span_loop _ (fun k (v : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × Attempt))) => List.Forall₂ Q (shown.val.take k) v.val)
      _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' v _ hk' nx hv
      have hk' : k.val < shown.val.length := by simpa using hk'
      have vl : v.val.length = k.val := by simpa [hk'.le] using hv.length_eq.symm
      have := shown.property
      simp only [batch.outputs_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨s, es⟩
      refine spec_bind (one s (es ▸ List.getElem_mem _)) fun y hy => ?_
      step as ⟨v', ev⟩
      rw [ev, List.take_succ_eq_append_getElem hk', ← es]
      exact List.rel_append hv (.cons hy .nil)
    · intro it v nx hv
      simp only [batch.outputs_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
      simpa using hv
  have vl := hv.length_eq
  have at' (k) (hk : k < v.val.length) : Q (shown.val[k]'(vl ▸ hk)) v.val[k] := (List.forall₂_iff_get.1 hv).2 k (vl ▸ hk) hk
  refine (spec_ok _).2 ⟨fun k hk => ?_, ?_, fun τ u => ?_, fun τ u => told ▸ past τ (tK ▸ u), fun o e => ?_, fun e => ?_⟩
  · obtain ⟨sh, tr, e, q⟩ := at' k hk
    exact ⟨_, sh, tr, e, q⟩
  · rw [show (v.val.map fun e => (e.map (·.1.val)).getD 0) = shown.val.map (·.number.val) from List.ext_getElem (by simp [vl]) fun k h1 h2 => by
      obtain ⟨sh, tr, e, -⟩ := at' k (by simpa using h1)
      simp [e]]
    exact rising
  · obtain ⟨k, hk, e⟩ := cover τ (told ▸ u)
    obtain ⟨sh, tr, e', -⟩ := at' k (vl ▸ hk)
    exact ⟨k, vl ▸ hk, by rw [e', ← e]; rfl⟩
  · have : N = t.plan.kept + 8 := by simp [n0, e]
    rw [if_pos (by omega)] at t1
    show Audit.Tab IsP v1.val _ _
    rw [e1]
    exact t1.congr fun k u => by
      show _ = (t.plan.eval t i o (out.shared .keyMask k))
      rw [held o e, hmo k (by omega), show 2816 * n2.val = 5632 * K by omega]
  · rw [if_neg (by have := zero.2 e; omega)] at t1
    show v1.val = []
    rw [e1]; exact List.eq_nil_of_length_eq_zero t1.1
end Refine.MoulinMajorityFull.Batch
