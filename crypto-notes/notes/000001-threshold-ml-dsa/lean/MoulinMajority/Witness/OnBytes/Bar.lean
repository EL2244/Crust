import MoulinMajority.Witness.OnBytes.Take
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness
open Common (Layer Game Nothing)
variable {G : Setup}

def OutsideOk (k : Kit G) (h : Party G) (w : Wires G) (ct low high x : Bytes) : Prop :=
  k.host h = h ∧ [x].filter (· ∉ w.committees.map (·.2.2)) ≠ [] ∧ low.length = 1568 ∧ high.length = 1568 ∧ (ct = low ∨ ct = high)

theorem act_outside (k : Kit G) (w : Wires G) (h : Party G) (ct data i j low high : Bytes) :
    act k (.outside h ct (.inl data) i j low high) w = .ask (.sec (.hash (encode [label "cohort", data]))) fun x =>
      if OutsideOk k h w ct low high x then
        .ask (.sec (.outside h ct [i, j, x, low, high])) fun z =>
          .ret (some z, { w with barred := [x].filter (· ∉ w.committees.map (·.2.2)) ++ w.barred })
      else .ret (none, w) := by
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext x
  by_cases hx : OutsideOk k h w ct low high x
  · rw [if_pos hx]
    have h' := hx
    unfold OutsideOk at h'
    dsimp only [Prog.bind, need', Sum.elim_inl]
    rw [if_pos h']
    rfl
  · rw [if_neg hx]
    have h' := hx
    unfold OutsideOk at h'
    dsimp only [Prog.bind, need', Sum.elim_inl]
    rw [if_neg h']
    rfl

theorem act_outside_free (k : Kit G) (w : Wires G) (h : Party G) (ct data i j low high : Bytes) (hk : k.host h = h) (hr : w.committees = [])
    (hl : low.length = 1568) (hh : high.length = 1568) (hc : ct = low ∨ ct = high) :
    act k (.outside h ct (.inl data) i j low high) w = .ask (.sec (.hash (encode [label "cohort", data]))) fun x =>
      .ask (.sec (.outside h ct [i, j, x, low, high])) fun z =>
        .ret (some z, { w with barred := [x].filter (· ∉ w.committees.map (·.2.2)) ++ w.barred }) := by
  rw [act_outside]
  congr 1
  funext x
  rw [if_pos ⟨hk, by simp [hr], hl, hh, hc⟩]

def ringKey (k : Kit G) (r : KemState G) (h : Party G) (ct : Bytes) : Bytes :=
  (((r.2.find? fun y => y.1 = h ∧ y.2.1 = ct).filter fun _ => false).map (·.2.2)).getD (List.ofFn (k.K.dec (k.K.gen (r.1 h)).2 ct))

theorem host_outside (k : Kit G) (s : St k) (h : Party G) (ct data i j low high : Bytes) (hk : k.host h = h) (hr : s.1.1.committees = [])
    (hl : low.length = 1568) (hh : high.length = 1568) (hc : ct = low ∨ ct = high) :
    (Γ k).host (.outside h ct (.inl data) i j low high) s =
      .ask (.inr (funAt k (.hash (encode [label "cohort", data])))) fun v =>
        .ask (.inr (funAt k (.prf (ringKey k s.2.2 h ct) (label "pair") (encode [i, j, List.ofFn v, low, high])))) fun u =>
          .ret (some (u.read 0 64), ({ s.1.1 with barred := [List.ofFn v].filter (· ∉ s.1.1.committees.map (·.2.2)) ++ s.1.1.barred },
            s.1.2), s.2) := by
  simp only [Γ, onBytes, above, Layer.comp, wire, Wires.answer, Law.nest, act_outside_free k s.1.1 h ct data i j low high hk hr hl hh hc]
  rfl
def hostBar : Party (small 1) := seat3 0 (by norm_num)
def rBar : Option Bytes := some (Stream.read (fairTab plainKit (funAt plainKit (Fun.prf (ringKey plainKit s0.2.2 hostBar (flat 7))
  (label "pair") (encode [[], [], rosterHash plainKit (fairTab plainKit) data0, flat 7, flat 7])))) 0 64)
def sBar : St plainKit :=
  (({ s0.1.1 with barred := [rosterHash plainKit (fairTab plainKit) data0].filter (· ∉ s0.1.1.committees.map (·.2.2)) ++ s0.1.1.barred },
    s0.1.2), s0.2)

theorem bars : Bars := by
  refine ⟨small 1, plainKit, fairTab plainKit, pkOf, s0, sBar, hostBar, flat 7, data0, [], [], flat 7, flat 7, rBar,
    plain_ok, fair_tab _, reached_s0, read_data0, by simp [s0, w0], ?_, ?_⟩
  · unfold Answers
    rw [host_outside plainKit s0 _ _ _ _ _ _ _ rfl rfl (flat_len _) (flat_len _) (Or.inl rfl)]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · show _ ∈ List.filter _ [_] ++ _
    simp [s0, w0]
end MoulinMajority.ByteMove.Wit
