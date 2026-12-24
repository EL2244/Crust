import GyreHelped.Engine.Witness.Relay.Batch
import GyreHelped.Engine.Proof.Key.Products
/-! # The relay of the hand-off

The honest holders make nonces, each sender hands off its points less its streams, and the honest signers take the label. The
coordinator's share and the signers' shares add up to the values of the lane, with each signer's tag under its key `Kᵢ`
(`handoff_total`), since the senders' points lie on polynomials of degree below their count. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image
open GyreHelped.Layer (Share packE packMask)
open Parts (Low shareOfVals)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L}

variable (w O) in
/-- The hand-off's stream from sender `b` to signer `j` for group 0: the game's between honest parties, and the corrupt parties'
otherwise. -/
def Own.hand (lab : Label p) (b : Fin p.M) (j : Fin p.N) : Share L p.N :=
  if b ∈ p.Ch ∨ j ∈ p.Cs then w.O (.stream lab 0 b j) else O (.stream lab 0 b j)
variable (w O) in
/-- Signer `j`'s share of lane `l`. -/
def Own.share (lab : Label p) (l : Fin p.κ) (j : Fin p.N) : Share L p.N :=
  Deal.handoffHeld lab.req.senders (fun b => w.hand O lab b j) l
variable (sl) in
/-- A sender's point of what it hands off, from its outputs and its key. -/
def sentPoint (rq : Request p) (o : Circuit.Out p.κ Fq) (key : KeyOut p L sl) : Share L p.N :=
  shareOfVals L rq.signers o.xi o.x o.e (fun i => (o.m i).value) fun i e => sl.elt (key.levels rq.level i e)

theorem handoff_goes {s : State p L} {n : ℕ} {x : Proc p p.κ} {a : Fin p.M} {ns : Fin p.M → Nonce p}
    {outs : Fin x.task.val → Circuit.Out p.κ Fq} {key : KeyOut p L sl} {rq : Request p} (hx : s.batches[n]? = some x)
    (hp : x.party = .inl a) (hn : x.nonces = some ns) (hc : x.signAt E ω x.view = .pass outs)
    (hk : helperKey E sl ω s a x.run = some key) (hR : rq.Rules) (ha : a ∈ rq.senders) (hg : rq.groups = [0])
    (h0 : 0 < x.task.val) (hu : (n, 0) ∉ s.spent) (named : ℕ → Fin p.N → Share L p.N) {lab : Label p}
    (hl : lab = ⟨⟨x.run, x.task, ns⟩, rq, [pubOf (outs ⟨0, h0⟩)]⟩) {rs : Fin p.N → Share L p.N}
    (hrs : ∀ j ∈ rq.signers, rs j = if j ∈ p.Cs then named 0 j else O (.stream lab 0 a j)) :
    Goes O (answer H E sl ω (.handoff n rq named) s) (· = ([Deal.handoffSent rq.signers (sentPoint sl rq (outs ⟨0, h0⟩) key) rs],
      { s with spent := s.spent ++ [(n, 0)], said := (a, .label lab) :: s.said })) := by
  subst hl
  simp only [answer, answerWith, hx, hp, hn, hc, hk]
  rw [if_pos ⟨hR, ha, by rw [hg]; simpa using ⟨h0, hu⟩⟩]
  simp only [hg, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, dif_pos h0, Option.map_some, Option.getD_some]
  refine goes_bind.2 (goes_bind.2 (Goes.bind_eq (goes_each (v := fun j => if j ∈ rq.signers then rs j else 0) fun j => ?_) ?_))
  · by_cases h : j ∈ rq.signers
    · have e : (rq.groups.map fun g => ((if h : g < x.task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD
          fun _ => (true, 0)) = [pubOf (outs ⟨0, h0⟩)] := by simp [hg, h0]
      rw [if_pos h, if_pos h, hrs j h]
      split_ifs
      · rfl
      · rw [e]; rfl
    · rw [if_neg h, if_neg h]; rfl
  · refine congrArg (fun v => ([v], _)) ?_
    unfold Deal.handoffSent
    rw [Finset.sum_congr rfl fun j hj => if_pos hj]
    rfl

theorem nonces_must (hN : p.N ≤ p.procs) {s : State p L} (hs : s.nonces = []) :
    Must O H E sl ω (each p.N fun i => if i ∈ p.Cs then pure none else move (.nonce i)) s fun hn s' =>
      hn = (fun i => if i ∈ p.Cs then none else some (rank p.Cs i.val)) ∧ s' = { s with nonces := s'.nonces } ∧
      ∀ i, i ∉ p.Cs → s'.nonces[rank p.Cs i.val]? = some (i, true) := by
  refine (must_each (fun m s₁ => s₁ = { s with nonces := s₁.nonces } ∧ s₁.nonces.length = rank p.Cs m)
    (fun j a s₁ => a = (if j ∈ p.Cs then none else some (rank p.Cs j.val)) ∧ (j ∉ p.Cs → s₁.nonces[rank p.Cs j.val]? = some (j, true)))
    (fun i s₁ ⟨a1, a2⟩ => ?_) ⟨rfl, by rw [hs, rank_zero]; rfl⟩).mono fun hn s' ⟨⟨e, _⟩, b⟩ =>
      ⟨funext fun j => (b j).1, e, fun j => (b j).2⟩
  by_cases hi : i ∈ p.Cs
  · simp only [if_pos hi]
    exact ⟨⟨a1, by rw [rank_succ, if_pos hi]; exact a2⟩, ⟨rfl, fun h => (h hi).elim⟩, fun _ _ _ h => h⟩
  · simp only [if_neg hi]
    have hlt : rank p.Cs i.val < p.procs := (rank_lt_card hi).trans_le hN
    rw [must_move]
    simp only [answer, answerWith, hi, a2, hlt, not_false_eq_true, and_self, if_true]
    refine ⟨⟨by rw [a1], by simp [a2, rank_succ, hi]⟩, ⟨rfl, fun _ => by rw [← a2]; exact List.getElem?_concat_length⟩,
      fun j hj b h => ⟨h.1, fun hc => ?_⟩⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 (h.2 hc)).1).trans (h.2 hc)

theorem handoff_must {rid : Rid p} (hi : ∀ i j, i ∉ p.Ch → j ∉ p.Ch → rid.nonces i = rid.nonces j → i = j) (h0 : 0 < rid.task.val)
    {pk : Rho × Vec 6 Fq} {rq : Request p} (hR : rq.Rules) (hg : rq.groups = [0]) {D : Desk p p.κ} {xs : Fin p.M → Proc p 1}
    {o : Fin rid.task.val → Circuit.Out p.κ Fq[X]} {key : Key.Held Fq[X] p.N L.ℓ sl.d} {s : State p L} (hs : s.spent = [])
    (hb : ∀ j, (j ∉ p.Ch → s.batches[(rid.nonces j).val]? = some ((signCrew (L := L) rid pk).proc w D j)) ∧
      ((signCrew rid pk).proc w D j).signAt E (w.tab ω (.inl j)) D.V = .pass fun b => (o b).map (evalAt (helperPt j)))
    (hk : ∀ j, if j ∈ p.Ch then helperKey E sl w.ω (keyAlone (xs j)).2 j rid.run = some (key.map (evalAt (helperPt j)))
      else helperKey E sl ω s j rid.run = some (key.map (evalAt (helperPt j)))) {lab : Label p}
    (hl : lab = ⟨rid, rq, [fun l => ((o ⟨0, h0⟩).void l, Bare.lowD fun c => (o ⟨0, h0⟩).d c l)]⟩) :
    Must O H E sl ω (relayHandoff H E sl w lab xs ((signCrew (L := L) rid pk).proc w D)) s fun sent s' =>
      sent = (fun b => if b ∈ rq.senders then [Deal.handoffSent rq.signers (sentPoint sl rq ((o ⟨0, h0⟩).map (evalAt (helperPt b)))
        (key.map (evalAt (helperPt b)))) (w.hand O lab b)] else []) ∧
      s' = { s with spent := s'.spent, said := s'.said } ∧ ∀ b ∈ rq.senders, b ∉ p.Ch → (b, .label lab) ∈ s'.said := by
  have er : lab.req = rq := by rw [hl]
  have ei : lab.rid = rid := by rw [hl]
  unfold relayHandoff
  rw [er, ei]
  refine (must_each (fun m s₁ => s₁ = { s with spent := s₁.spent, said := s₁.said } ∧
      ∀ y ∈ s₁.spent, ∃ b : Fin p.M, b ∉ p.Ch ∧ b.val < m ∧ y.1 = (rid.nonces b).val)
    (fun b a s₁ => a = (if b ∈ rq.senders then [Deal.handoffSent rq.signers (sentPoint sl rq ((o ⟨0, h0⟩).map (evalAt (helperPt b)))
        (key.map (evalAt (helperPt b)))) (w.hand O lab b)] else []) ∧ (b ∈ rq.senders → b ∉ p.Ch → (b, .label lab) ∈ s₁.said))
    (fun b s₁ ⟨a1, a2⟩ => ?_) ⟨rfl, by simp [hs]⟩).mono fun sent s' ⟨⟨e, _⟩, h⟩ => ⟨funext fun b => (h b).1, e, fun b => (h b).2⟩
  have a3 : ∀ y ∈ s₁.spent, ∃ c : Fin p.M, c ∉ p.Ch ∧ c.val < b.val + 1 ∧ y.1 = (rid.nonces c).val :=
    fun y hy => (a2 y hy).imp fun _ h => ⟨h.1, by omega, h.2.2⟩
  have hp := (hb b).2
  have hk' := hk b
  by_cases hs : b ∈ rq.senders
  swap
  · simp only [if_neg hs]
    exact ⟨⟨a1, a3⟩, ⟨rfl, fun h => (hs h).elim⟩, fun _ _ _ h => h⟩
  by_cases hc : b ∈ p.Ch
  · simp only [if_pos hs, if_pos hc] at hk' ⊢
    rw [Own.tab_bad hc] at hp
    refine ⟨⟨a1, a3⟩, ⟨?_, fun _ h => (h hc).elim⟩, fun _ _ _ h => h⟩
    refine congrArg Prod.fst (handoff_goes (O := w.O) (H := H) (ω := w.ω) (n := 0) (a := b)
      (s := { (State.empty : State p L) with batches := [(signCrew rid pk).proc w D b], keys := [xs b] }) rfl rfl rfl hp hk' hR hs hg h0
      (by simp [State.empty]) (fun g j => w.O (.stream lab g b j)) hl fun j _ => ?_).run
    simp [Own.hand, hc]
  · simp only [if_pos hs, if_neg hc] at hk' ⊢
    rw [Own.tab_honest hc] at hp
    have hu : ((rid.nonces b).val, 0) ∉ s₁.spent := fun h => by
      obtain ⟨c, h1, h2, h3⟩ := a2 _ h
      have := hi b c hc h1 (Fin.ext h3)
      omega
    refine (handoff_goes (O := O) (H := H) (s := s₁) (a := b) (by rw [a1]; exact (hb b).1 hc) rfl rfl hp (by rw [a1]; exact hk') hR hs hg
      h0 hu (fun g j => w.O (.stream lab g b j)) hl (rs := w.hand O lab b) fun j _ => by simp [Own.hand, hc]).mono ?_
    rintro _ rfl
    refine ⟨⟨by rw [a1], fun y hy => ?_⟩, ⟨rfl, fun _ _ => List.mem_cons_self⟩,
      fun j _ _ h => ⟨h.1, fun h1 h2 => List.mem_cons_of_mem _ (h.2 h1 h2)⟩⟩
    rcases List.mem_append.1 hy with h | h
    · exact a3 y h
    · exact ⟨b, hc, by omega, by rw [List.mem_singleton.1 h]⟩

theorem takes_must {lab : Label p} (hR : lab.req.Rules) (hn : ∀ i, i ∉ p.Cs → (lab.req.nonces i).val = rank p.Cs i.val) {s : State p L}
    (hs : s.takes = []) (hl : ∀ i, i ∉ p.Cs → s.nonces[rank p.Cs i.val]? = some (i, true))
    (hb : ∀ b ∈ lab.req.senders, b ∉ p.Ch → (b, .label lab) ∈ s.said) (hr : lab.rid.run ∈ s.born)
    (hk : ∀ i, i ∉ p.Cs → (holderKey E sl ω s i lab.rid.run).isSome) :
    Must O H E sl ω (each p.N fun i => if i ∈ lab.req.signers ∧ i ∉ p.Cs then
        move (.accept i lab fun g b => w.O (.stream lab g b i)) else pure false) s fun v s' =>
      s' = { s with nonces := s'.nonces, takes := s'.takes } ∧
      (∀ g l, ∀ j ∈ lab.req.signers, j ∉ p.Cs → s'.took (lab, g, l) j = some fun g b => w.O (.stream lab g b j)) ∧
      (∀ i, i ∈ lab.req.signers ∧ i ∉ p.Cs → v i = true) ∧ ∀ y ∈ s'.takes, y.2.1 = lab := by
  refine (must_each (fun m s₁ => s₁ = { s with nonces := s₁.nonces, takes := s₁.takes } ∧
      (∀ i : Fin p.N, i ∉ p.Cs → m ≤ i.val → s₁.nonces[rank p.Cs i.val]? = some (i, true)) ∧
      ∀ y ∈ s₁.takes, y.2 = (lab, fun g b => w.O (.stream lab g b y.1)))
    (fun i a s₁ => i ∈ lab.req.signers ∧ i ∉ p.Cs → a = true ∧ (i, lab, fun g b => w.O (.stream lab g b i)) ∈ s₁.takes)
    (fun i s₁ ⟨a1, a2, a3⟩ => ?_) ⟨rfl, fun i h _ => hl i h, by simp [hs]⟩).mono fun _ s' ⟨⟨e, _, h3⟩, h4⟩ =>
      ⟨e, fun g l j hj hc => ?_, fun i hi => (h4 i hi).1, fun y hy => by rw [h3 y hy]⟩
  · by_cases hi : i ∈ lab.req.signers ∧ i ∉ p.Cs
    · rw [if_pos hi, must_move]
      simp only [answer, answerWith, hn i hi.2, a2 i hi.2 le_rfl]
      rw [if_pos ⟨hi.2, trivial, hR, hi.1⟩, if_pos ⟨fun a ha hc => by rw [a1]; exact hb a ha hc, by rw [a1]; exact hr,
        by rw [a1]; exact hk i hi.2⟩]
      refine ⟨⟨by rw [a1], fun j hj hm => (List.getElem?_set_ne fun e => ?_).trans (a2 j hj (by omega)), fun y hy => ?_⟩,
        fun _ => by simp, fun j _ _ h h' => ⟨(h h').1, List.mem_append_left _ (h h').2⟩⟩
      · have := rank_inj hi.2 hj e; subst this; omega
      · rcases List.mem_append.1 hy with h | h
        · exact a3 y h
        · rw [List.mem_singleton.1 h]
    · rw [if_neg hi]
      exact ⟨⟨a1, fun j hj hm => a2 j hj (by omega), a3⟩, fun h => (hi h).elim, fun _ _ _ h => h⟩
  · unfold State.took
    cases h : s'.takes.find? fun y => y.1 = j ∧ y.2.1 = lab with
    | none => simpa using List.find?_eq_none.1 h _ (h4 j ⟨hj, hc⟩).2
    | some y =>
      have h1 := List.find?_some h
      simp only [decide_eq_true_eq] at h1
      rw [Option.map_some, h3 y (List.mem_of_find?_eq_some h), h1.1]

theorem shareOf_goes (lab : Label p) (l : Fin p.κ) {j : Fin p.N} (hj : j ∉ p.Cs) :
    Goes O (shareOf (lab, 0, l) j fun g b => w.O (.stream lab g b j)) (· = w.share O lab l j) := by
  refine Goes.bind_eq (goes_each (v := fun b => if b ∈ lab.req.senders then w.hand O lab b j else 0) fun b => ?_) ?_
  · simp only [Own.hand, hj, or_false]
    split_ifs <;> rfl
  · exact Finset.sum_congr rfl fun b hb => congrArg _ (if_pos hb)
theorem ownShare_eq (lab : Label p) (l : Fin p.κ) {j : Fin p.N} (hj : j ∈ p.Cs) : ownShare w (lab, 0, l) j = w.share O lab l j := by
  simp [ownShare, Own.share, Own.hand, hj]

/-- **The hand-off's total.** The coordinator's share and the signers' shares add up to the lane's values and the tags. -/
theorem handoff_total (hp : p.Ok) {lab : Label p} (hR : lab.req.Rules) (l : Fin p.κ) {o : Circuit.Out p.κ Fq[X]}
    (ho : (∀ i, (o.xi i).natDegree ≤ p.D₀) ∧ (∀ c, (o.x c).natDegree ≤ p.D₀) ∧ (∀ c, (o.e c).natDegree ≤ p.D₀) ∧
      ∀ i, (o.m i).value.natDegree ≤ 2 * p.D₀) {key : Key.Held Fq[X] p.N L.ℓ sl.d} {K : Fin p.N → Fin L.ℓ → L.F}
    (hK : ∀ l ∈ p.levels, ∀ i e c, (key.levels l i e c).natDegree ≤ l + p.h - 1 ∧
      ∀ s < l, (key.levels l i e c).eval (-((s : ℕ) : Fq)) = sl.coords (K i e) c) :
    Deal.handoffHeld lab.req.senders (fun b => (if b ∈ lab.req.senders then [Deal.handoffSent lab.req.signers
        (sentPoint sl lab.req (o.map (evalAt (helperPt b))) (key.map (evalAt (helperPt b)))) (w.hand O lab b)] else []).headD 0) l +
      ∑ j ∈ lab.req.signers, w.share O lab l j =
      shareOfVals L lab.req.signers ((o.map (toLanes p.κ)).lane l).xi ((o.map (toLanes p.κ)).lane l).x
        ((o.map (toLanes p.κ)).lane l).e ((o.map (toLanes p.κ)).lane l).m K := by
  obtain ⟨-, -, -, hlv, hc, -⟩ := hR
  have hκ := (hp.2.2.2.2.2.2.1 _ hlv).1
  have h1 := hp.1.1
  have low := Parts.low_share (d := p.D₀ + p.h + lab.req.level - 1) L lab.req.signers (xi := fun y i => (o.xi i).eval y)
    (x := fun y c => (o.x c).eval y) (e := fun y c => (o.e c).eval y) (m := fun y i => (o.m i).value.eval y)
    (K := fun y i a => sl.elt fun c => (key.levels lab.req.level i a c).eval y) (d₂ := lab.req.level + p.h - 1)
    (Low.pi fun i => Low.eval (ho.1 i)) (Low.pi fun i => Low.eval (ho.2.1 i)) (Low.pi fun i => Low.eval (ho.2.2.1 i))
    (Low.pi fun i => Low.eval ((ho.2.2.2 i).trans (by unfold Geometry.D₀; omega)))
    (fun i _ a => (Low.pi fun c => Low.eval (hK _ hlv i a c).1).map sl.basis.equivFun.symm.toLinearMap) (by omega)
  have e := low.sum_weight (M := p.M) (by have := hp.1.2.2.2; norm_num [q]; omega) hc (lanePt l)
  have eK : (fun i a => sl.elt fun c => (key.levels lab.req.level i a c).eval (lanePt l)) = K := by
    funext i a
    rw [← Key.elt_coords sl (K i a)]
    exact congrArg _ (funext fun c => (hK _ hlv i a c).2 l.val (l.2.trans_le hκ))
  rw [eK] at e
  have em : ((o.map (toLanes p.κ)).lane l).m = fun i => (o.m i).value.eval (lanePt l) :=
    funext fun i => congrFun (Show.value_toLanes p.κ (o.m i)) l
  rw [em]
  refine Eq.trans ?_ e
  unfold Own.share Deal.handoffHeld
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [if_pos hb, List.headD_cons, Deal.handoffSent, ← Finset.smul_sum, ← smul_add, sub_add_cancel]
  simp only [sentPoint, Circuit.Out.map, Show.value_evalAt]
  rfl
end GyreHelped.Engine.Witness
