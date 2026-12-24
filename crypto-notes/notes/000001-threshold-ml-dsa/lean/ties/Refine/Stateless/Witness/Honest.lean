import Refine.Stateless.Proof.RelayNine
import Stateless.Proof.Completes
/-!
# Two honest evaluators take each other's messages

In a session that passed, with both evaluators honest and true tags from the dealer, steps 7, 8 and 9 on bytes answer the
message before, and they send what the model's parties send. If attempt 0 of nonce 0 signs and is listed, step 9 gives its
signature.
-/
noncomputable section
namespace Refine.Stateless.Witness
open Common Rust _root_.Stateless _root_.Stateless.Sessions Code Classical Function Finset
open _root_.Nunatak (cOf ctOf)
open Refine.Nunatak (H sigBytes Accepts)

variable {C : Ctx} {N : Notes} {b : Book}
/-- The messages of the model's honest parties. -/
abbrev m6 (C : Ctx) : Claims := send6 C.V C.S
abbrev m7 (C : Ctx) : Claims := send7 H C.pk C.t C.V C.S (m6 C)
abbrev m8 (C : Ctx) : Finals := send8 C.V C.S (m7 C)
abbrev m9 (C : Ctx) : Item → Option Sig := send9 H C.a.2 C.pk C.t C.V C.S (m6 C) (m8 C)

/-- The tag that an evaluator shows from true dealt tags is the one that the other expects. -/
theorem holds_shown (hd : C.S.D = C.J → C.p.err = 0) {P W : Party} (h : C.S.other P = W) (h' : C.S.other W = P) (i : Item)
    {ps : List Sessions.Poly} (hps : ps.Nodup) (test : Test) : (C.L W).Holds ⟨i, shownBy (C.L P) i ps, test⟩ := by
  subst h
  have e : (C.L P).dealt i = itemTags (C.κ P (C.S.other P)) (label C.mu) i
      (itemPart C.a.2 ((C.F (label C.mu) i.1).1 (C.S.other P)) ((C.F (label C.mu) i.1).2 i.2 (C.S.other P))) := by
    funext r
    show _ + (if C.S.D = C.J then C.p.err P (maskAt i r) r else 0) = _
    split_ifs with x
    · rw [hd x]; exact add_zero _
    · exact add_zero _
  show (ps.map fun r => (C.L P).dealt i r + ∑ k, ((C.L P).c i k : Fq) • keyTags (C.κ P (C.S.other P)) (C.key (C.S.other P)) r k).sum =
    expectedTag (C.κ (C.S.other (C.S.other P)) (C.S.other P)) _ _ _ _ _
  rw [e, prove_eq _ _ _ _ _ _ _ hps, h']
  exact expectedTag_congr fun r hr => (if_pos (List.mem_toFinset.1 hr)).symm

variable (T : C.Named) (G : C.Good N b) (h₁ : C.S.E₁ ≠ C.J) (h₂ : C.S.E₂ ≠ C.J) (hd : C.S.D = C.J → C.p.err = 0)
include G h₂ hd in
theorem six_holds (x : Bytes) : C.L₁.refusal (C.read6 x) = none := by
  have e : C.read6 x = (C.items.map fun i => ⟨i, shownBy C.L₂ i lows, .none⟩, none) := by
    rw [Ctx.read6, Ctx.heard, heard, if_neg h₂]; exact read6_bytes _ _ _
  rw [e, Setting.refusal, Option.or_none, List.findSome?_eq_none_iff]
  intro y hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  rw [if_pos (holds_shown hd (other_E₂ G.valid.1) other_E₁ i lows_nodup _)]; rfl
include h₂ in
theorem six_eq' (x : Bytes) : C.six x = m6 C := by rw [Ctx.six, sixOf, if_neg h₂]
include T G h₁ h₂ hd
/-- Step 7 takes step 6. -/
theorem seven_ok : ∃ f o, C.L₁.step7 C.L₂.step6 = .ok (bytes7 C.a C.t C.J C.n C.p (m7 C), f, o) ∧
    ∀ i, i ∈ o ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) i ∧ Pass7 H C.pk C.t C.V C.S (m6 C) i := by
  obtain ⟨o, ho, hm⟩ := step7_taken T G h₁ [] (six_holds G h₂ hd [])
  rw [Ctx.seven, six_eq' h₂, Ctx.heard, heard, if_neg h₂] at ho
  rw [six_eq' h₂] at hm
  exact ⟨_, o, ho, hm⟩
/-- Step 8 takes step 7. -/
theorem eight_ok : ∃ f, C.L₂.step8 (bytes7 C.a C.t C.J C.n C.p (m7 C)) = .ok (bytes8 C.a C.t C.J C.n C.p (m8 C), f) := by
  have hx : Heard7 C (bytes7 C.a C.t C.J C.n C.p (m7 C)) := fun _ => rfl
  have hr : C.L₂.refusal (read7 C.items [] (bytes7 C.a C.t C.J C.n C.p (m7 C))) = none := by
    rw [hx.read T G h₁, Setting.refusal, Option.or_none, List.findSome?_eq_none_iff]
    intro y hy
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hy
    have ok (ps : List Sessions.Poly) (hps : ps.Nodup) (test) := holds_shown hd other_E₁ (other_E₂ G.valid.1) i hps test
    have : C.L₂.Holds y := by
      unfold ents7 at hi
      split_ifs at hi
      · rcases List.mem_pair.1 hi with rfl | rfl
        exacts [ok _ lows_nodup _, ok _ highs_nodup _]
      · cases e : firstLow (low6 C.V C.S (send6 C.V C.S) i) <;> rw [e] at hi <;> rw [List.mem_singleton.1 hi]
        exacts [ok _ lows_nodup _, ok _ (List.nodup_singleton _) _]
      · cases hi
    rw [if_pos this]; exact tests_honest T y hi
  have := step8_taken T G h₂ hx hr
  rw [sevenOf, if_neg h₁] at this
  exact ⟨_, this⟩
/-- Step 9 takes step 8, for a short key, and gives the model's signature. -/
theorem nine_ok (hs : Gyre.Online.Short C.s) {o : List Item}
    (ho : ∀ i, i ∈ o ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) i ∧ Pass7 H C.pk C.t C.V C.S (m6 C) i) :
    ∃ f, C.L₁.step9 o (bytes8 C.a C.t C.J C.n C.p (m8 C)) = .ok (f, (C.items.findSome? (m9 C)).map sigBytes) := by
  have e7 : C.seven [] = m7 C := by rw [Ctx.seven, six_eq' h₂]
  have hx : Heard8 C [] (bytes8 C.a C.t C.J C.n C.p (m8 C)) := fun _ => by rw [e7]
  have hp := passes_iff (by rwa [← six_eq' h₂ []] at ho)
  set r := read9 C.items o (bytes8 C.a C.t C.J C.n C.p (m8 C)) with hr
  obtain ⟨r2, hm, hc⟩ := honest_read (r := r) T G hx hp rfl h₂
  have hR := (read8_entries _ _ _ true _).2.1 r2
  have sound := (sound9_iff T G hp hR hc hm).1 (by
    rw [e7, six_eq' h₂]; exact sound9_true H C.a C.s C.key C.F C.κ C.S hs)
  have hn : C.L₁.refusal r = none := by
    rw [Setting.refusal, r2, Option.or_none, List.findSome?_eq_none_iff]
    intro y hy
    have hp' : ∀ ν a, (o.find? (·.1 = ν)).map (·.2) = some a ↔ UpTo C.S (Opens (m7 C)) (ν, a) ∧ Opens (m7 C) (ν, a) :=
      fun ν a => (passes_iff ho ν a).trans upTo_send7.symm
    have : C.L₁.Holds y := by
      have ok (i) (ps : List Sessions.Poly) (hps : ps.Nodup) (test) := holds_shown hd (other_E₂ G.valid.1) other_E₁ i hps test
      rw [hr, read9, bytes8_eq, read8_honest T G h₂ hp' (C.items.map (·.1)).dedup [] true rfl (by simp)] at hy
      obtain ⟨ν, -, hi⟩ := List.mem_flatMap.1 hy
      unfold ents8 at hi
      beta_reduce at hi
      cases e : (o.find? (·.1 = ν)).map (·.2) <;> rw [e] at hi
      · cases hi
      rename_i a
      cases e' : firstResp (resp8 C.V C.S (m7 C) (ν, a)) <;> simp only [Option.elim, e'] at hi
      · split_ifs at hi
        · rw [List.mem_singleton.1 hi]; exact ok _ _ highs_nodup _
        · cases hi
      · rw [List.mem_singleton.1 hi]; exact ok _ _ (List.nodup_singleton _) _
    rw [if_pos this]
    by_cases hf : Final y
    · obtain ⟨u, w, ht⟩ := hf
      rw [tests_final _ ht, hc y hy, if_pos (sound y hy u w ht)]; rfl
    · rw [tests_other _ hf, hc y hy]
  obtain ⟨-, -, hσ, -⟩ := nine_taken (r := r) T G hx hp rfl hn
  rw [six_eq' h₂, eightOf, if_neg h₂, e7] at hσ
  unfold Setting.step9
  dsimp only
  rw [items_eq, ← hr, hn, hσ]; exact ⟨_, rfl⟩
omit T G h₁ h₂ hd

open Honest in
/-- If attempt 0 of nonce 0 is listed and signs, the model's step 9 gives its signature, which passes the stock checks. -/
theorem nine_signs (hs : Gyre.Online.Short C.s) (hl : C.S.Lists (0, 0)) (hsig : Sessions.Signs H C.a.2 C.s C.F C.mu (0, 0)) :
    ∃ σ, m9 C (0, 0) = some σ ∧ IsSignature H C.a.2 C.s C.J C.F C.mu σ ∧ σ.ct = ctOf H C.mu (C.V.w1 (0, 0)) ∧
      (∀ k, σ.h k = true ↔ highBits (C.a.2.app σ.z - scale (cOf H C.mu (C.V.w1 (0, 0))) (scaleUp (high C.t))) k ≠ C.V.w1 (0, 0) k) ∧
      (∀ k, useHint (σ.h k) ((C.a.2.app σ.z - scale (cOf H C.mu (C.V.w1 (0, 0))) (scaleUp (high C.t))) k) = C.V.w1 (0, 0) k) ∧
      Accepts C.a C.t C.p.s.msg σ := by
  have hw : ∀ j, C.V.w1 j = (trueView H C.a.2 C.s C.F C.mu j).1 := fun _ => rfl
  have ht : ∀ j, C.V.total j = polys (trueView H C.a.2 C.s C.F C.mu j).2.2 (trueView H C.a.2 C.s C.F C.mu j).2.1 := fun _ => rfl
  have hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) (0, 0) := ⟨hl, fun x hx => absurd hx (Fin.not_lt_zero _)⟩
  have hp : Pass7 H C.pk C.t C.V C.S (m6 C) (0, 0) := (pass7_iff hw ht hl).2 hsig.2.1
  have ho : Opens (m7 C) (0, 0) := (Honest.opens_iff _).2 ⟨hu, hp⟩
  have h8 : m8 C (0, 0) = some (claimOf C.V C.S.E₂ C.S.E₁ (0, 0) respPolys, some (C.V.opens C.S.E₁ (0, 0))) := by
    rw [m8, send8_eq, if_pos ⟨(upTo_opens _).2 hu, ho⟩, if_neg fun h => (Honest.fails8_iff ht ho).1 h hsig.2.2,
      if_pos (show LowerFailed _ _ _ _ from fun x hx => absurd hx (Fin.not_lt_zero _))]
  have low : LowerFailed C.S (Pass7 H C.pk C.t C.V C.S (m6 C)) (Fails9 C.V C.S (m8 C)) 0 :=
    fun x hx => absurd hx (Fin.not_lt_zero _)
  obtain ⟨-, -, -, hint, acc⟩ := sound9_true H C.a C.s C.key C.F C.κ C.S hs (0, 0) _ _ _ h8 hu hp (ok_claimOf ..) rfl low
  have e : (settle H C.a.2 C.s C.J (C.F (label C.mu) 0).1 ((C.F (label C.mu) 0).2 0) C.mu).2 =
      some (sig9 H C.a.2 C.pk C.t C.V C.S (m6 C) (0, 0) (claimOf C.V C.S.E₂ C.S.E₁ (0, 0) respPolys)
        (C.V.opens C.S.E₁ (0, 0)).1 (C.V.opens C.S.E₁ (0, 0)).2) := by
    unfold sig9 settle
    dsimp only
    rw [if_pos (by exact hsig.2), low6_eq ht hl, seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys,
      update_eq_self C.S.E₁ (fun j => (C.V.opens j (0, 0)).1), update_eq_self C.S.E₁ (fun j => (C.V.opens j (0, 0)).2)]
    rfl
  have hm : muOf H C.pk C.S.msg = C.mu := rfl
  refine ⟨_, ?_, ⟨(0, 0), hsig, fun x hx => absurd hx (Fin.not_lt_zero _), e⟩,
    by simp only [sig9, Nunatak.signature, hm], fun k => ?_, hint, accepts_one.2 acc⟩
  · unfold m9 send9
    rw [h8]
    exact if_pos ⟨hu, hp, rfl, fun h => ((Honest.fails9_iff ht _).1 h).2 hsig.2.2, low, acc⟩
  · simp only [sig9, Nunatak.signature, decide_eq_true_eq, chal, hm]

end Refine.Stateless.Witness
