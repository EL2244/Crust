import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.WireRounds
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem cut_b4 {l : Link G} {b : Bool} {common private' : Bytes} {x : Cut G} {s R S : List (Party G)} {φ ψ : Form} {n : ℕ}
    (hf : l.fields = [.sum s φ, .octets R, .toCoordinator S ψ, .image n]) (h : cutAt b l common private' = some x) :
    common.length = φ.size + Form.size [(true, n)] ∧
      MoulinMajority.pack φ (MoulinMajority.unpack φ (common.take φ.size)) = common.take φ.size ∧
      (∀ (l' : Link G) w' a c, (l'.common x w' a c).sum = MoulinMajority.unpack φ (common.take φ.size)) ∧
      (∀ (l' : Link G) w' a c, (l'.common x w' a c).word = MoulinMajority.unpack [(true, n)] (common.drop φ.size)) := by
  have e := cut_common_forms l.task [.sum s φ, .octets R, .toCoordinator S ψ, .image n]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  have hforms : formsOf (·.common l.task) [.sum s φ, .octets R, .toCoordinator S ψ, .image n] = [(φ, 0), ([(true, n)], 0)] := by
    simp [formsOf, Field.common]
  rw [hforms] at hp
  unfold cutBy at hp
  dsimp only at hp
  split_ifs at hp with c
  simp only [List.map_cons, List.map_nil, add_zero, pieces] at c hp
  obtain rfl := Option.some.inj hp
  obtain ⟨c1, c2⟩ := c
  obtain ⟨⟨hl0, hpk⟩, c2⟩ := List.forall₂_cons.1 c2
  obtain ⟨⟨hl1, -⟩, -⟩ := List.forall₂_cons.1 c2
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at c1
  have hl0' : (List.take φ.size common).length = φ.size := by simpa using hl0
  have hdrop : List.take (Form.size [(true, n)]) (List.drop φ.size common) = List.drop φ.size common := by
    have := congrArg (List.drop φ.size) c1
    rwa [List.drop_left' hl0'] at this
  have hlen : common.length = φ.size + Form.size [(true, n)] := by
    have h1 := congrArg List.length hdrop
    have h2 : φ.size ≤ common.length := by simp at hl0'; omega
    simp at h1 hl1; omega
  refine ⟨hlen, by simpa [List.take_take] using hpk, ?_, ?_⟩
  · intro l' w' a c
    cases s <;> simp [Link.common, Cut.find, Field.senders, Field.common]
  · intro l' w' a c
    cases s <;> simp [Link.common, Cut.find, Field.senders, Field.common, hdrop]

theorem b4_landed {k n : ℕ} {fs' : alloc.vec.Vec wire.Field} {ld : link.received.Received} {H' : Here G} {y : Landing G}
    {s R S : List (Party G)} {ψ : Form}
    (hF : ({ H'.l with n := y.n } : Link G).fields = [.sum s [(false, k)], .octets R, .toCoordinator S ψ, .image n])
    (hO : MOut fs' ld H' y) :
    SumsAt ld k y.r ∧ (∀ n', k ≤ n' → (y.r.sum n').1 = 0) ∧
      link.received.Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar ld 3#usize
        ⦃ w => Audit.Tab Audit.IsQ w.val n (fun j => (y.r.word j).2) ⦄ := by
  obtain ⟨⟨kept, common, private', hL, -, -, hcut⟩, ⟨w, a, cc, hr⟩, -, -⟩ := hO
  obtain ⟨hlen, hpk, hsum, hword⟩ := cut_b4 hF hcut
  rw [hF] at hL
  have hc : CommonFits H'.l.task [.sum s [(false, k)], .octets R, .toCoordinator S ψ, .image n] common := by
    simp [CommonFits, formsOf, Field.common, formsSize, hlen]
  refine ⟨?_, fun n' hn' => ?_, ?_⟩
  · refine spec_mono (landed_values_p_spec hL hc 0#usize (by simp) (m := k) (by simp [fieldForms, Field.common])) fun r h => ?_
    obtain ⟨ha, e2⟩ := Bits.holdsP_iff.1 h
    refine ⟨ha, e2.trans ?_⟩
    rw [hr, landedSums, hsum H'.l w a cc]
    simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, Bits.wordsOf, Function.comp_def]
  · rw [hr, hsum H'.l w a cc]
    simp [MoulinMajority.unpack, cat, span, hn']
  · refine spec_mono (landed_values_q_spec hL hc 3#usize (by simp) (m := n) (by simp [fieldForms, Field.common])) fun r h => ?_
    rw [hr, hword H'.l w a cc]
    have e : bytesOf (·.common H'.l.task) [.sum s [(false, k)], .octets R, .toCoordinator S ψ, .image n] 3 common =
        common.drop (Form.size [(false, k)]) := by
      simp [bytesOf, formsOf, fieldForms, formsSize, Field.common]
      omega
    rw [show ((3#usize : Usize) : ℕ) = 3 from rfl, e] at h
    exact Check.holdsQ_tab.1 h

theorem b4_game_fields {t t' : MoulinMajority.Task G} {n' : ℕ} {kept' : Bool} {f : wire.Field} {more : List wire.Field}
    {G' : List (MoulinMajority.Field G)} {k N : ℕ} {R S : List (Party G)}
    (hsh : f.kind.val = 1 ∧ f.name = .Dealt ∧ f._fill.val = 0 ∧ VecsAre f.entry [(false, k)] ∧ f.other_entry = f.entry ∧
      f.from = .Dealers ∧ f.to = .Old)
    (hmore : List.Forall₂ (FieldIs t 3 false) more [.octets R, .toCoordinator S [(false, 40), (true, 40)], .image N])
    (hL : List.Forall₂ (FieldIs t' n' kept') (f :: more) G') :
    ∃ s R' S' ψ', G' = [.sum s [(false, k)], .octets R', .toCoordinator S' ψ', .image N] := by
  obtain ⟨c1, c2, c3, rfl⟩ : ∃ c1 c2 c3, more = [c1, c2, c3] := List.length_eq_three.1 (by simpa using hmore.length_eq)
  simp only [List.forall₂_cons] at hmore
  obtain ⟨m1, m2, m3, -⟩ := hmore
  obtain ⟨g0, g1, g2, g3, rfl⟩ : ∃ g0 g1 g2 g3, G' = [g0, g1, g2, g3] :=
    List.length_eq_four.1 (by simpa using hL.length_eq.symm)
  simp only [List.forall₂_cons] at hL
  obtain ⟨l0, l1, l2, l3, -⟩ := hL
  obtain ⟨-, -, m1⟩ := m1; obtain ⟨-, -, m2⟩ := m2; obtain ⟨-, -, m3⟩ := m3
  obtain ⟨-, -, l0⟩ := l0; obtain ⟨-, -, l1⟩ := l1; obtain ⟨-, -, l2⟩ := l2; obtain ⟨-, -, l3⟩ := l3
  dsimp only at m1 m2 m3
  simp only [Bool.false_eq_true, if_false] at m2
  have e0 : ∃ s, g0 = .sum s [(false, k)] := by
    cases g0 <;> dsimp only at l0 <;> first
      | (exfalso; have := l0.1.symm.trans hsh.1; (try split at this) <;> omega)
      | skip
    case sum s x => exact ⟨s, by rw [l0.2.1.unique hsh.2.2.2.1]⟩
  have e1 : ∃ R', g1 = .octets R' := by
    cases g1 <;> dsimp only at l1 <;> first
      | (exfalso; have := l1.1.symm.trans m1.1; (try split at this) <;> omega)
      | skip
    case octets R' => exact ⟨R', rfl⟩
    case toCoordinator S' ψ' => exact (m1.2.1.not_vecs l1.2.1).elim
  have e2 : ∃ S' ψ', g2 = .toCoordinator S' ψ' := by
    cases g2 <;> dsimp only at l2 <;> first
      | (exfalso; have := l2.1.symm.trans m2.1; (try split at this) <;> omega)
      | skip
    case toCoordinator S' ψ' => exact ⟨S', ψ', rfl⟩
    case octets R' => exact (l2.2.1.not_vecs m2.2.1).elim
  have e3 : g3 = .image N := by
    cases g3 <;> dsimp only at l3 <;> first
      | (exfalso; have := l3.1.symm.trans m3.1; (try split at this) <;> omega)
      | skip
    case image n => rw [List.cons.inj (l3.2.1.unique m3.2.1) |>.1 |> Prod.mk.inj |>.2]
    case word n => exact (l3.2.1.not_vecs m3.2.1).elim
  obtain ⟨s, rfl⟩ := e0; obtain ⟨R', rfl⟩ := e1; obtain ⟨S', ψ', rfl⟩ := e2; subst e3
  exact ⟨s, R', S', ψ', rfl⟩

end Refine.MoulinMajorityFull.Batch
