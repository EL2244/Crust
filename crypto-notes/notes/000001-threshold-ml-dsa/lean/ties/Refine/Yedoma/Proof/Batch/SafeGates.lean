import Refine.Yedoma.Proof.Batch.Ops
/-! # The steps on gates return -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New}

theorem gateNumbers_stays (S : Serves E) (now : x.stage ≠ .joined) {g : GateRun} {f t c i : ℕ} (h : g.Stands x.net f t c) (hi : i ≤ f)
    (knows : if i < f then x.me = g.senders[i]! else ¬ g.set.val.testBit x.me) : Stays E x (Mind.gateNumbers g i) (Residues q c) := by
  obtain ⟨-, -, hl, hb, hmu, -⟩ := h
  obtain ⟨h10, hb⟩ := hb i hi
  have hi' : i < g.bits.length := by omega
  rw [getElem!_pos g.bits i hi'] at h10 hb
  refine Stays.runs fun r hr => (Stays.counts S hmu).bind fun n hn => ?_
  subst hn
  refine (Stays.foldlM (fun k l => Residues (2 ^ k) n l) ⟨by simp, by simp⟩ fun k hk l hl => ?_).mono fun l hl =>
    ⟨hl.1, fun a ha => (hl.2 a ha).trans (by simp [q_eq])⟩
  simp only [List.length_range, List.getElem_range] at hk ⊢
  refine (Stays.entry hi').bind fun _ e => ?_
  subst e
  refine (Stays.entry (h10 ▸ hk)).bind fun _ e => ?_
  subst e
  obtain ⟨⟨y, hy, hring, rfl, hc, -, hm⟩, hk'⟩ := hb _ (List.getElem_mem (h10 ▸ hk))
  have K : x.Knows y := (hk' y hy _ (S.state r x hr).2.2.2.2.2.2.1).2 knows
  refine (Stays.reads fun r hr => (S.values r x _ y hr hy hc hm now).2 hring).bind fun w hw => ?_
  rw [if_pos K] at hw
  refine (Stays.need (by rw [hw.1]; simp [upTo])).bind fun _ _ => Stays.pure ⟨by simp [Deal.addPlane, hl.1], fun a ha => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 ha
  have := hl.2 _ (List.getElem_mem hj)
  refine (Nat.mod_le _ _).trans_lt ?_
  rw [pow_succ]
  split <;> omega

omit X in
theorem plus_returns {a b : List ℕ} {c n : ℕ} (ha : Residues q n a) (hb : Residues q n b) (hc : c < q) : ∃ l ∈ plus a c b, Residues q n l := by
  have e : plus a c b = some _ := given_eq.2 ⟨⟨by rw [ha.1, hb.1], ha.2, hb.2, hc⟩, rfl⟩
  exact ⟨_, e, ha.1 ▸ plus_facts e⟩

variable (G : Ground E x b U carried)
include G
theorem gateTerms_stays (now : x.Until 0) : Stays E x b.gateTerms fun _ => True := by
  have S := G.laws.serves
  have joined : x.stage ≠ .joined := by simp [now.1]
  obtain ⟨F, -, -, hU, eU, -⟩ := G.stands.formed
  have V := F.1.sizes
  refine Stays.forM fun i hi => ?_
  have hi := List.mem_range.1 hi
  have ht : i / (b.p.f + 1) < b.layout.gates.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : i % (b.p.f + 1) < b.p.f + 1 := Nat.mod_lt _ (by omega)
  have H := G.stands.gates.2 _ ht
  generalize i % (b.p.f + 1) = rank at hr
  refine (Stays.entry ht).bind fun g e => ?_
  subst e
  generalize b.layout.gates[i / (b.p.f + 1)] = g at H
  have hs : rank < g.senders.length := by rw [H.1, inTurn_length]; exact hr
  refine (Stays.entry hs).bind fun j e => ?_
  subst e
  split
  · next hme =>
    refine (Stays.reads fun r hr => (S.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.1).bind fun W e => ?_
    subst e
    refine (Stays.need (by rw [eU, hU]; omega)).bind fun _ _ => (gateNumbers_stays S joined H (by simp only [Mind.p] at hr; omega) ?_).bind
      fun own hown => ?_
    · rw [← G.me, ← hme]
      split
      · rw [getElem!_pos]
      · next hc =>
        obtain rfl : rank = b.layout.profile.f := by simp only [Mind.p] at hr; omega
        have nd : g.senders.Nodup := H.1 ▸ inTurn_nodup (by rw [eU, hU]; omega)
        rw [H.2.1, testBit_setOf]
        rintro ⟨-, hm⟩
        obtain ⟨k, hk, e⟩ := List.mem_take_iff_getElem.1 hm
        have := (List.Nodup.getElem_inj_iff nd).1 e
        omega
    · refine (Stays.drawn S joined H.2.2.2.2.1).bind fun mu hmu => (Stays.may (plus_returns ⟨by simp [hmu.1], fun a ha => ?_⟩ hown
        ((Bool.toNat_le _).trans_lt (by simp [q_eq])))).bind fun l hl => ?_
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        exact Nat.mod_lt _ q_pos
      · obtain ⟨_, -, -, -, hc, -⟩ := H.2.2.2.2.1
        exact Stays.of (S.hands x _ _ 1 l H.2.2.2.2.2.1 hc le_rfl now hl.1 hl.2)
  · exact Stays.pure trivial

theorem gateSides_stays (now : x.Until 1) (hd : x.done = 1) : Stays E x b.gateSides (Residues q (b.o.gates * 1536)) := by
  have S := G.laws.serves
  have joined : x.stage ≠ .joined := by simp [now.1]
  have V := G.stands.formed.1.1.sizes
  obtain ⟨hl, H⟩ := G.stands.gates
  refine (Stays.foldlM (fun t l => Residues q (b.o.gates * 1536 * t / b.p.m) l) ⟨by simp, by simp⟩ fun t ht all ha => ?_).mono fun l h => ?_
  · have H := H t ht
    generalize b.layout.gates[t] = g at H
    obtain ⟨_, -, -, -, hc, -⟩ := id H.2.2.2.2.1
    refine (Stays.drawn S joined H.2.2.2.2.1).bind fun mu hmu => (Stays.replied S joined).bind fun y ⟨hy, r, e⟩ => ?_
    obtain ⟨v, ev, hv⟩ := (hy _ _ H.2.2.2.2.2.2.1 rfl (by rw [hd]) hc).2 (.inl rfl)
    subst e
    refine (Stays.may ⟨v, ev, show Residues q _ v from ⟨hv, Pieces.reduced ev⟩⟩).bind fun v hv =>
      (Stays.may (plus_returns hmu hv (by simp [q_eq]))).bind fun side hs => ?_
    have rest : ∀ l, Residues q (Pieces.size (b.o.gates * 1536) b.p.m t) l →
        Stays E x (do giveResidues g.side side; pure (all ++ l)) (Residues q (b.o.gates * 1536 * (t + 1) / b.p.m)) := fun l hl =>
      (Stays.gives S H.2.2.2.2.2.2.2.1 (.inl rfl) now hs).bind fun _ _ => Stays.pure ⟨by
        rw [List.length_append, ha.1, hl.1, Pieces.size, Nat.add_sub_cancel' (Pieces.cut_le _ _ _)],
        fun a h => (List.mem_append.1 h).elim (ha.2 a) (hl.2 a)⟩
    dsimp only
    split
    · exact (Stays.pure hs).bind rest
    · next hb =>
      exact (gateNumbers_stays S joined H le_rfl (by rw [if_neg (lt_irrefl _), ← G.me]; exact hb)).bind fun w hw =>
        (Stays.may (plus_returns hs hw (ZMod.val_lt _))).bind rest
  · rw [hl] at h
    split at h
    · next hz => simpa [show b.o.gates * 1536 = 0 from hz] using h
    · rwa [Nat.mul_div_cancel _ (by omega)] at h

end Refine.Yedoma.Proof.Batch
