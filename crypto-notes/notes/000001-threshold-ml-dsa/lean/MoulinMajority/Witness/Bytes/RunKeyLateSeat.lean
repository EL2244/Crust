import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Proof.CallWalkShow
import MoulinMajority.Witness.Approvals.PassMore
import MoulinMajority.Witness.Bytes.Spec
import MoulinMajority.Witness.OnBytes.RunBytesLap
open MoulinMajority.Approvals.Wit.Pass
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open MoulinMajority.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' lvl lvl_self lvl_out lvl_other lvl_next Walks)
open MoulinMajority.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

abbrev KG : Setup := ByteMove.Run.Tri

def KlTr (S : Script) (h : Bytes → Dig) (pk : Sit → Bytes) (j : Sit) (k : ℕ) (τ : Trace KG) : Prop :=
  τ.party = j ∧ τ.parts = keyTask (yOf h pk) ∧ τ.new = yOf h pk ∧ τ.makes = true ∧ τ.joins = true ∧ τ.n = k ∧ τ.live = true ∧
    (1 ≤ k → τ.digest = dgOf tK S.ν S.B h (keyTask (yOf h pk)) k) ∧ τ.r.name = []

theorem kl_olds : tK.partyList = (univ : Finset Sit).sort (· ≤ ·) := by
  show (KG.members 0).sort (· ≤ ·) = _
  rw [ByteMove.Run.OnBytes.on_zero]

theorem kl_dg {S : Script} {h : Bytes → Dig} {pk : Sit → Bytes} {j : Sit} {n : ℕ} {τ : Trace KG} (ct : Sit → Sit → Bytes)
    (nu : ∀ i, (S.ν i).length = 64) (u : KlTr S h pk j n τ) (p : Bytes) :
    (τ.next h ((lap S ct (yOf h pk)).common n) p).digest = dgOf tK S.ν S.B h (keyTask (yOf h pk)) (n + 1) := by
  obtain ⟨-, hp, -, -, -, hn, -, hd, -⟩ := u
  show hashOf h "view" [_, _] = hashOf h "view" [_, _]
  congr 3
  by_cases n0 : n = 0
  · subst n0
    rw [if_pos hn, hp]
    show hashOf h "rid" _ = ridOf S.ν h (keyTask (yOf h pk))
    unfold ridOf
    congr 2
    have e : (lap S ct (yOf h pk)).common 0 = (((univ : Finset Sit).sort (· ≤ ·)).map S.ν).flatten := by
      show commonOf tK (at' tK 0) (S.B 0) S.ν = _
      simp [commonOf, at', Task.rounds, kl_olds, Task.receiverList, Task.receivers, List.flatMap]
    have l3 : (((univ : Finset Sit).sort (· ≤ ·)).map S.ν).length = 3 := by simp; rfl
    have len : ((lap S ct (yOf h pk)).common 0).length / 64 = 3 := by
      rw [e, List.length_flatten, List.map_map, show (List.length ∘ S.ν) = fun _ => 64 from funext nu, List.map_const',
        List.sum_replicate, Finset.length_sort]
      rfl
    rw [len, e, ← l3, ByteBlame.Road.pieces_flatten fun y m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact nu i]
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    rw [if_neg (hn ▸ n0 : ¬ τ.n = 0), hd (by omega)]

structure KlLay (S : Script) (h : Bytes → Dig) (pk : Sit → Bytes) (n : ℕ) (D : Finset Sit) (d : Hosts KG) : Prop where
  traces : ∀ j : Sit, ∃ τ, d.traces[j.val]? = some τ ∧ KlTr S h pk j (lvl n D j) τ
  disk : ∀ e ∈ d.disk, lvl n D e.1 = 27 ∧ e.2.committee = yOf h pk ∧ e.2.name = dgOf tK S.ν S.B h (keyTask (yOf h pk)) 27 ∧
    e.2.origin = [] ∧ ∃ τ, d.traces[e.1.val]? = some τ ∧ e.2.rho = τ.r.rho ∧ e.2.t = τ.r.t
  stored : ∀ j, lvl n D j = 27 → ∃ r, (j, r) ∈ d.disk
def KlSame (d d' : Hosts KG) : Prop := d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧
  d'.approved = d.approved ∧ d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched
theorem kl_same_refl (d : Hosts KG) : KlSame d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem kl_same_trans {d d₁ d₂ : Hosts KG} (a : KlSame d d₁) (b : KlSame d₁ d₂) : KlSame d d₂ :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩
theorem kl_same_replied (o : Oracles) (h : Bytes → Dig) (d : Hosts KG) (c : ℕ) (τ : Trace KG) (a b : Bytes) (s : Bool) :
    KlSame d (Held.replied o h d c τ a b s) := by
  unfold Held.replied; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem kl_traces_replied (o : Oracles) (h : Bytes → Dig) (d : Hosts KG) (c : ℕ) (τ : Trace KG) (a b : Bytes) (s : Bool) :
    (Held.replied o h d c τ a b s).traces = d.traces.set c (τ.next h a b) := by
  unfold Held.replied; split <;> rfl

theorem kl_disk_replied (o : Oracles) (h : Bytes → Dig) (d : Hosts KG) (c : ℕ) (τ : Trace KG) (a b : Bytes) (s : Bool) :
    (Held.replied o h d c τ a b s).disk = if s then (τ.party, ⟨τ.new, (τ.next h a b).digest, (τ.next h a b).r.rho,
      (τ.next h a b).r.t, (τ.next h a b).r.name⟩) :: d.disk else d.disk := by
  unfold Held.replied; split <;> simp_all [Hosts.saw]

theorem kl_next_name {h : Bytes → Dig} (τ : Trace KG) (a b : Bytes) : (τ.next h a b).r.name = τ.r.name := by
  simp only [Trace.next]; split_ifs <;> rfl

theorem kl_read_none {S : Script} {h : Bytes → Dig} {pk : Sit → Bytes} {n : ℕ} {D : Finset Sit} {d : Hosts KG}
    (ly : KlLay S h pk n D d) {j : Sit} (hj : lvl n D j ≠ 27) (y : Bytes) : d.read kit (kit.host j) y = none := by
  unfold Hosts.read
  rw [List.find?_eq_none]
  intro e me he
  have := (ly.disk e me).1
  have e1 : e.1 = j := (of_decide_eq_true he).1
  rw [e1] at this
  exact hj this

def KlLong {o : Oracles} {h : Bytes → Dig} (Lo : ByteMove.Run.Low ByteMove.Run.Below o h) : Prop :=
  ∀ (c : ℕ) (l : Link KG) (w : Wires KG) (m : ByteMove.Run.Below) (a b y : Bytes) (w' : Wires KG) (m' : ByteMove.Run.Below),
    w.links[c]? = some l → l.task = tK → l.n = 26 → l.attempts = 0 → l.party ∈ l.task.partyList → l.task.partyList.length = 3 →
    Lo.Makes (.reply c a b) (w, m) (some y) (w', m') → (∃ l', w'.links[c]? = some l' ∧ l'.isOpen) → 1 < y.length

end MoulinMajority.OnBytes.Witness
