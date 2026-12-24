import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.WireRounds
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem pieces_zeros_last (n m k : ℕ) (d : Bytes) :
    pieces (n :: (List.replicate m 0 ++ [k])) d = d.take n :: (List.replicate m [] ++ [(d.drop n).take k]) := by
  simp only [pieces]
  congr 1
  generalize d.drop n = e
  induction m generalizing e with
  | zero => simp [pieces]
  | succ m ih => simp [List.replicate_succ, pieces, ih]

theorem cut_b3 {l : Link G} {b : Bool} {common private' : Bytes} {x : Cut G} {s R : List (Party G)} {φ ψ : Form}
    {S T : List (Party G)} (hf : l.fields = [.sum s φ, .echo "dealt" S T [] [], .toCoordinator R ψ, .word 64])
    (h : cutAt b l common private' = some x) :
    MoulinMajority.pack φ (MoulinMajority.unpack φ (common.take φ.size)) = common.take φ.size ∧ common.length = φ.size + 64 ∧
      (∀ (l' : Link G) w' a c, (l'.common x w' a c).sum = MoulinMajority.unpack φ (common.take φ.size)) ∧
      x.word = common.drop φ.size := by
  have e := cut_common_forms l.task [.sum s φ, .echo "dealt" S T [] [], .toCoordinator R ψ, .word 64]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  have hforms : formsOf (·.common l.task) [.sum s φ, .echo "dealt" S T [] [], .toCoordinator R ψ, .word 64] =
      (φ, 0) :: (List.replicate S.length ([], 0) ++ [([], 64)]) := by
    simp [formsOf, Field.common, Field.senders, Field.entry, List.map_const']
  rw [hforms] at hp
  unfold cutBy at hp
  dsimp only at hp
  split_ifs at hp with c
  simp only [List.map_cons, List.map_append, List.map_replicate, List.map_cons, List.map_nil] at c hp
  have hsz0 : Form.size ([] : Form) = 0 := by simp [Form.size]
  simp only [hsz0, add_zero, zero_add, pieces_zeros_last] at c hp
  obtain rfl := Option.some.inj hp
  obtain ⟨c1, c2⟩ := c
  obtain ⟨⟨hl0, hpk⟩, c2⟩ := List.forall₂_cons.1 c2
  have hlast := (List.forall₂_iff_get.1 c2).2 S.length (by simp) (by simp)
  simp [List.getElem_append_right] at hlast
  obtain ⟨hl64, -⟩ := hlast
  simp only [List.flatten_cons, List.flatten_append, List.flatten_replicate_nil, List.nil_append, List.flatten_cons,
    List.flatten_nil, List.append_nil] at c1
  have hl0' : (List.take φ.size common).length = φ.size := by simpa using hl0
  have hdrop : List.take 64 (List.drop φ.size common) = List.drop φ.size common := by
    have := congrArg (List.drop φ.size) c1
    rwa [List.drop_left' hl0'] at this
  have hlen : common.length = φ.size + 64 := by
    have h1 := congrArg List.length hdrop
    have h2 : φ.size ≤ common.length := by have := List.length_take_le' φ.size common; simp at hl0'; omega
    simp at h1 hl64; omega
  refine ⟨?_, hlen, ?_, ?_⟩
  · simpa [List.take_take] using hpk
  · intro l' w' a c
    cases s <;> simp [Link.common, Cut.find, Field.senders, Field.common]
  · have e1 : ((List.map some s ++ [none]).zip [(φ, 0)]).length = 1 := by cases s <;> simp
    have e2 : ((List.map some S ++ [none]).zip (List.map (fun j => (Field.entry l.task j (Field.echo "dealt" S T), 0)) S)).length =
        S.length := by simp
    simp only [Cut.word, Cut.find, Field.senders, Field.common, hdrop, List.flatMap_cons, List.flatMap_nil, List.map_append,
      List.zip_nil_right, List.map_nil, List.nil_append, List.append_nil]
    rw [show List.take φ.size common :: (List.replicate S.length [] ++ [List.drop φ.size common]) =
      [List.take φ.size common] ++ (List.replicate S.length [] ++ [List.drop φ.size common]) from rfl,
      List.zip_append (by simp [e1]), List.zip_append (by simp [e2])]
    cases s <;> simp [List.findSome?_append]
    all_goals
      rw [List.findSome?_eq_none_iff.2 ?_]
      · rfl
      · intro y hy
        have h1 := (List.of_mem_zip hy).1
        simp only [List.mem_map, Function.comp_apply] at h1
        obtain ⟨z, -, hz⟩ := h1
        rw [← hz]
        rfl

theorem b3_landed {k : ℕ} {fs' : alloc.vec.Vec wire.Field} {ld : link.received.Received} {H' : Here G} {y : Landing G}
    {s S T R : List (Party G)} {ψ : Form}
    (hF : ({ H'.l with n := y.n } : Link G).fields = [.sum s [(false, k)], .echo "dealt" S T [] [], .toCoordinator R ψ, .word 64])
    (hO : MOut fs' ld H' y) :
    SumsAt ld k y.r ∧ (∀ n, k ≤ n → (y.r.sum n).1 = 0) ∧
      (∃ dr : Slice U8, link.received.Received.common ld 3#usize = ok dr ∧ Rust.bytes dr.val = y.x.word) ∧
      (∃ hd, link.received.Received.impl.held ld 2#usize = ok hd ∧ hd.val = []) := by
  obtain ⟨⟨kept, common, private', hL, -, -, hcut⟩, ⟨w, a, cc, hr⟩, -, hheld⟩ := hO
  obtain ⟨hpk, hlen, hsum, hword⟩ := cut_b3 hF hcut
  rw [hF] at hL
  have hsz0 : Form.size ([] : Form) = 0 := by simp [Form.size]
  have hc : CommonFits H'.l.task [.sum s [(false, k)], .echo "dealt" S T [] [], .toCoordinator R ψ, .word 64] common := by
    simp [CommonFits, formsOf, Field.common, Field.senders, Field.entry, formsSize, hsz0, hlen]
  refine ⟨?_, fun n hn => ?_, ?_, ?_⟩
  · refine spec_mono (landed_values_p_spec hL hc 0#usize (by simp) (m := k) (by simp [fieldForms, Field.common])) fun r h => ?_
    obtain ⟨ha, e2⟩ := Bits.holdsP_iff.1 h
    refine ⟨ha, e2.trans ?_⟩
    rw [hr, landedSums, hsum H'.l w a cc]
    simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, Field.senders, Field.entry, Bits.wordsOf,
      Function.comp_def]
  · rw [hr, hsum H'.l w a cc]
    simp [MoulinMajority.unpack, cat, span, hn]
  · obtain ⟨c3, e3, h3⟩ := spec_imp_exists (landed_common_spec hL hc 3#usize (by simp))
    refine ⟨c3, e3, ?_⟩
    rw [h3, hword]
    simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, Field.senders, Field.entry, hsz0, hlen]
  · have hl := hL.held
    have h2 : (2#usize : Usize).val = 2 := rfl
    obtain ⟨hd, e, hv⟩ := spec_imp_exists (landed_held_spec ld 2#usize (by simp at hl; rw [h2]; omega))
    refine ⟨hd, e, ?_⟩
    rw [hv]
    exact hheld _ (List.getElem_mem _)

theorem b3_game_fields {t t' : MoulinMajority.Task G} {n' : ℕ} {kept' : Bool} {f : wire.Field} {more : List wire.Field}
    {G' : List (MoulinMajority.Field G)} {k : ℕ} {R : List (Party G)} {K : ℕ}
    (hsh : f.kind.val = 1 ∧ f.name = .Dealt ∧ f._fill.val = 0 ∧ VecsAre f.entry [(false, k)] ∧ f.other_entry = f.entry ∧
      f.from = .Dealers ∧ f.to = .Old)
    (hmore : List.Forall₂ (FieldIs t 2 true) more [.echo "dealt" t.partyList t.partyList, .toCoordinator R [(true, K)], .word 64])
    (hL : List.Forall₂ (FieldIs t' n' kept') (f :: more) G') :
    ∃ s S T R' ψ', G' = [.sum s [(false, k)], .echo "dealt" S T [] [], .toCoordinator R' ψ', .word 64] := by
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
  have e0 : ∃ s, g0 = .sum s [(false, k)] := by
    cases g0 <;> dsimp only at l0 <;> first
      | (exfalso; have := l0.1.symm.trans hsh.1; (try split at this) <;> omega)
      | skip
    case sum s x => exact ⟨s, by rw [l0.2.1.unique hsh.2.2.2.1]⟩
  have e1 : ∃ S T, g1 = .echo "dealt" S T [] [] := by
    cases g1 <;> dsimp only at l1 <;> first
      | (exfalso; have := l1.1.symm.trans m1.1; (try split at this) <;> omega)
      | skip
    case echo w S T x more' =>
      have hw : w = "dealt" := l1.2.1.symm.trans m1.2.1
      have hx := l1.2.2.1.unique m1.2.2.1
      simp only [List.append_nil, List.append_eq_nil_iff] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨S, T, by rw [hw]⟩
  have e2 : ∃ R' ψ', g2 = .toCoordinator R' ψ' := by
    cases g2 <;> dsimp only at l2 <;> first
      | (exfalso; have := l2.1.symm.trans m2.1; simp only [if_true] at this; (try split at this) <;> omega)
      | skip
    case toCoordinator R' ψ' => exact ⟨R', ψ', rfl⟩
  have e3 : g3 = .word 64 := by
    cases g3 <;> dsimp only at l3 <;> first
      | (exfalso; have := l3.1.symm.trans m3.1; (try split at this) <;> omega)
      | skip
    case word n => rw [l3.2.1.unique m3.2.1]
    case image n => exact (m3.2.1.not_vecs l3.2.1).elim
  obtain ⟨s, rfl⟩ := e0; obtain ⟨S, T, rfl⟩ := e1; obtain ⟨R', ψ', rfl⟩ := e2; subst e3
  exact ⟨s, S, T, R', ψ', rfl⟩

end Refine.MoulinMajorityFull.Batch
