import Refine.MoulinMajorityFull.Proof.BatchCarriedSetup
import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
open Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority
open MoulinMajority moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof

theorem carried_returns [X : Rust.Ext] (hw : System.Platform.numBits = 64) {tk : task.Task} {roster : Committee}
    (hk : tk.kind = task.Kind.Batch) (hrise : Rising (tk.parties.val.map (·.val)))
    (hfits : CommitteeFits (bytes roster.val))
    (hholds : ∀ s ∈ tk.parties.val, 1 ≤ s.val ∧ s.val ≤ committeeSize (bytes roster.val))
    (htries : tk.attempts.val % 4 = 0 ∧ 4 ≤ tk.attempts.val ∧ tk.attempts.val ≤ 32)
    (hmany : 2 * ((committeeThreshold (bytes roster.val) - 1) / 2) < tk.parties.val.length) :
    ∃ c, batch.carried tk roster = ok c := by
  set d := bytes roster.val with ed
  set s := tk.parties.val.map (·.val) with es
  have hr : s.Pairwise (· < ·) := hrise.2.1
  have hsl : s.length = tk.parties.val.length := List.length_map _
  have hmany' : 2 * ((committeeThreshold d - 1) / 2) < s.length := hsl ▸ hmany
  have hin : ∀ x ∈ s, 1 ≤ x ∧ x ≤ committeeSize d := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hholds y hy
  let key : KeyInfo := ⟨0, 0, 0, fun _ => 0, fun _ => 0⟩
  let t : _root_.MoulinMajority.Task (setupOf d) := .batch (partiesOf d s) key tk.attempts.val
  have gok := setupOf_ok d hfits
  have ok : t.Ok := task_ok d hr hin key rfl ⟨htries.2.1, htries.2.2, Nat.dvd_of_mod_eq_zero htries.1⟩ hmany' (.inl ⟨rfl, rfl⟩)
  have hsm : Small t := by
    have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
    have hn := hfits.most
    have hc : t.partyList.length ≤ 128 := by
      show ((partiesOf d s).sort (· ≤ ·)).length ≤ 128
      rw [Finset.length_sort]
      refine (Finset.card_le_univ _).trans ?_
      show Fintype.card (Fin (committeeSize d)) ≤ 128
      rw [Fintype.card_fin]; exact hn
    have hf : t.f ≤ 128 := by show (setupOf d).f 0 ≤ 128; rw [setupOf_f]; have := hfits.le; omega
    have hnews : t.receiverList = [] := by
      show (∅ : Finset (Party (setupOf d))).sort (· ≤ ·) = []
      exact Finset.sort_empty _
    unfold Small; rw [hmax, hnews, List.append_nil]
    omega
  obtain ⟨i, hi⟩ : ∃ i, t.partyList.head? = some i := by
    have : t.partyList ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [show t.partyList = (partiesOf d s).sort (· ≤ ·) from rfl, Finset.length_sort, card_partiesOf d hr hin, List.length_nil] at this
      omega
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 this)
  have hs : tk.parties.val.map (·.val) = t.partyList.map (setupOf d).point := (olds_points d hr hin).symm
  have hhead : ∃ n, CommitteeHead roster t.f n :=
    ⟨_, by rw [show t.f = (committeeThreshold d - 1) / 2 from setupOf_f d _]; exact committee_head roster hfits⟩
  obtain ⟨c, e, -⟩ := spec_imp_exists
    (carried_spec gok ok hsm hw (task := tk) (roster := roster) (by rw [hk]; rfl) hs hhead rfl hi)
  exact ⟨c, e⟩

theorem carried_returns_packed [X : Rust.Ext] (hw : System.Platform.numBits = 64) {tk : task.Task} {roster : Committee}
    (hk : tk.kind = task.Kind.Packed) (hrise : Rising (tk.parties.val.map (·.val)))
    (hfits : CommitteeFits (bytes roster.val))
    (hholds : ∀ s ∈ tk.parties.val, 1 ≤ s.val ∧ s.val ≤ committeeSize (bytes roster.val))
    (htries : tk.attempts.val % 4 = 0 ∧ 4 ≤ tk.attempts.val ∧ tk.attempts.val ≤ 32)
    (hmany : 2 * ((committeeThreshold (bytes roster.val) - 1) / 2) < tk.parties.val.length)
    (hpack : 2 ≤ tk.k.val ∧ 2 * ((committeeThreshold (bytes roster.val) - 1) / 2 + tk.k.val - 1) + 1 ≤ tk.parties.val.length ∧
      2 * ((committeeThreshold (bytes roster.val) - 1) / 2) < tk.w.val ∧ tk.w.val ≤ tk.parties.val.length) :
    ∃ c, batch.carried tk roster = ok c := by
  set d := bytes roster.val with ed
  set s := tk.parties.val.map (·.val) with es
  have hr : s.Pairwise (· < ·) := hrise.2.1
  have hsl : s.length = tk.parties.val.length := List.length_map _
  have hmany' : 2 * ((committeeThreshold d - 1) / 2) < s.length := hsl ▸ hmany
  have hin : ∀ x ∈ s, 1 ≤ x ∧ x ≤ committeeSize d := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hholds y hy
  let key : KeyInfo := ⟨0, 0, 0, fun _ => 0, fun _ => 0⟩
  let t : _root_.MoulinMajority.Task (setupOf d) := .batch (partiesOf d s) key ⟨tk.attempts.val, tk.k.val, tk.w.val⟩
  have gok := setupOf_ok d hfits
  have ok : t.Ok := task_ok d hr hin key rfl ⟨htries.2.1, htries.2.2, Nat.dvd_of_mod_eq_zero htries.1⟩ hmany' (.inr (hsl ▸ hpack))
  have hk0 : t.slots ≠ 0 := by show tk.k.val ≠ 0; omega
  obtain ⟨i, hi⟩ : ∃ i, t.partyList.head? = some i := by
    have : t.partyList ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [show t.partyList = (partiesOf d s).sort (· ≤ ·) from rfl, Finset.length_sort, card_partiesOf d hr hin, List.length_nil] at this
      omega
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 this)
  have hs : tk.parties.val.map (·.val) = t.partyList.map (setupOf d).point := (olds_points d hr hin).symm
  have hhead : ∃ n, CommitteeHead roster t.f n :=
    ⟨_, by rw [show t.f = (committeeThreshold d - 1) / 2 from setupOf_f d _]; exact committee_head roster hfits⟩
  have hol : t.partyList.length = tk.parties.val.length := by simpa using (congrArg List.length hs).symm
  have hf : t.f = (committeeThreshold d - 1) / 2 := setupOf_f d _
  have hkeep : t.signers.card = min tk.w.val t.partyList.length := by
    obtain ⟨k', hk'⟩ : ∃ k', tk.k.val = k' + 1 := ⟨tk.k.val - 1, by omega⟩
    simp only [t, hk', Task.signers]
    rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup (Finset.sort_nodup _ _)), List.length_take]; rfl
  obtain ⟨c, e, -⟩ := spec_imp_exists
    (carried_packed_spec ⟨gok, ok, hk0⟩ hw ((Finset.mem_sort _).1 (List.mem_of_mem_head? hi)) (task := tk) (roster := roster)
      (by rw [hk, kindOf_packed.2 hk0]) hs hhead rfl ⟨rfl, hkeep.symm, by rw [hkeep, hol, hf]; omega⟩)
  exact ⟨c, e⟩

end Refine.MoulinMajorityFull.Batch
