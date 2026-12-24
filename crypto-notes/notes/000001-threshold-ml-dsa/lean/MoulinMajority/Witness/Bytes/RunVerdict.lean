import MoulinMajority.Witness.Bytes.RunAfter
import MoulinMajority.Witness.Bytes.RunSeatE
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Sit kit keyTask dgOf lvl Walks)
open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

structure KlAfter (S : Script) (d : Hosts KG) (w : Wires KG) (sf : Safe KG) (s : State KG) : Prop where
  reports : s.reports = []
  recs5 : s.stored.length ≤ 5
  stored : ∃ r ∈ s.stored, r.2.1 = S.key
  filed : ¬ SharesMisfiled d s
  granted : ¬ RunUnapproved d s
  equal : ¬ ByteMove.Unequal w sf
  matched : ByteMove.Matches w (s.stored.map fun y => (y.1, y.2.1))

theorem kl_after {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script} {tab : ByteMove.Wit.Tab kit}
    {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}
    (core : ∀ m, Lo.core m = m.1.2) {w w' : Wires KG} {m m' : ByteMove.Run.Below} {d d' : Hosts KG}
    (iv : KlInv S Lo 27 ∅ w m d) (r27 : Round S ct tab Lo pk 27 ∅ w m) (lay : KlLay S h pk 27 ∅ d)
    (hcore : m'.1.2.2 = m.1.2.2) (hrecs : w'.stored = w.stored) (gr : PrGrow kit m.2 m'.2) (hdisk : d'.disk = d.disk)
    (hro : d'.committees = [(0, yOf h pk)])
    (hsp : ∀ j : Sit, ∃ γ ∈ d'.spent, γ.1 = j ∧ γ.2.r.name = [] ∧ (0, γ.2.new) ∈ d'.committees) :
    KlAfter S d' w' m'.2.1 m'.1.2.2 := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, -, i9, -⟩ := iv
  rw [core m] at i1 i2 i3 i4 i5 i6
  obtain ⟨-, -, -, ⟨⟨A₀, ⟨bs, -, p⟩, -⟩, -⟩, e, -⟩ := r27
  rw [core m] at bs p
  rw [hcore]
  refine ⟨i1, ?_, ?_, ?_, ?_, not_unequal_grow i7 gr hrecs, ?_⟩
  · have hl := List.Nodup.length_le_card i5
    rw [List.length_map] at hl
    have hc : Fintype.card (Party ByteMove.Run.Tri) = 3 := Fintype.card_fin _
    omega
  · exact ⟨_, (p ⟨0, by decide⟩).2 (by simp [lvl]), rfl⟩
  · intro hU
    refine hU ⟨i5, hdisk ▸ i4, fun e' me => ⟨S.key.keyNo, me, ?_, ?_⟩⟩
    · rw [hdisk] at me
      rw [(lay.disk e' me).2.1, hro, ByteMove.Run.Ideal.home_zero]
      exact List.mem_singleton_self _
    · rw [hdisk] at me
      have hmem : e'.1 ∈ d.disk.map (fun x : Party KG × Report => x.1) := List.mem_map_of_mem me
      rw [i4] at hmem
      obtain ⟨y₀, my, ey⟩ := List.mem_map.1 hmem
      have k₀ := bs.2.2.2.2 y₀ my
      exact ⟨y₀, my, ey, by rw [k₀], by rw [k₀, (i9 e' me).1], by rw [k₀, (i9 e' me).2]⟩
  · rintro ⟨a, ha, hm⟩
    rw [i2 a ha] at hm
    obtain ⟨j, -, hj⟩ := hm
    obtain ⟨γ, mγ, e1, e2, e3⟩ := hsp j
    exact hj γ mγ ⟨e1, e2, e3⟩
  · exact pr_matches w' _ (by rw [hrecs]; exact i3) fun x hx y hy => by
      rw [hrecs] at hx hy
      exact ⟨(e x hx).1.trans (e y hy).1.symm, (e x hx).2.trans (e y hy).2.symm⟩

def KlTail (w₀ : Wires KG) (m₀ : ByteMove.Run.Below) (d₀ : Hosts KG) (w : Wires KG) (m : ByteMove.Run.Below)
    (d : Hosts KG) : Prop :=
  m.1.2.2 = m₀.1.2.2 ∧ w.stored = w₀.stored ∧ PrGrow kit m₀.2 m.2 ∧ d.disk = d₀.disk ∧ d.committees = d₀.committees ∧ d.spent = d₀.spent

theorem kl_after_tail {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script} {tab : ByteMove.Wit.Tab kit}
    {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}
    (core : ∀ m, Lo.core m = m.1.2) {w₀ w : Wires KG} {m₀ m : ByteMove.Run.Below} {d₀ d : Hosts KG}
    (iv : KlInv S Lo 27 ∅ w₀ m₀ d₀) (r27 : Round S ct tab Lo pk 27 ∅ w₀ m₀) (lay : KlLay S h pk 27 ∅ d₀)
    (hro : d₀.committees = [(0, yOf h pk)])
    (hsp : ∀ j : Sit, ∃ γ ∈ d₀.spent, γ.1 = j ∧ γ.2.r.name = [] ∧ (0, γ.2.new) ∈ d₀.committees)
    (t : KlTail w₀ m₀ d₀ w m d) : KlAfter S d w m.2.1 m.1.2.2 :=
  kl_after core iv r27 lay t.1 t.2.1 t.2.2.1 t.2.2.2.1 (t.2.2.2.2.1.trans hro)
    fun j => let ⟨γ, mγ, a, b, c⟩ := hsp j; ⟨γ, t.2.2.2.2.2 ▸ mγ, a, b, t.2.2.2.2.1 ▸ c⟩

theorem klinv_traces {o : Oracles} {h : Bytes → Dig} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below o h} {n : ℕ}
    {D : Finset Sit} {w : Wires KG} {m : ByteMove.Run.Below} {d : Hosts KG} (iv : KlInv S Lo n D w m d) :
    d.traces.length = 3 := iv.2.2.2.2.2.2.2.2.2
end MoulinMajority.OnBytes.Witness
