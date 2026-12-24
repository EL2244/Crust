import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayOps
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRead
/-! # The hash, the source, nonces and seeds -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable (k : Kit G)

theorem ev_more {u : Val} {i : ℕ} (h : store β j p s w) : Ev E (pair v (pair u w)) s (store β j (p + i)) (.comp .snd .snd) 3 :=
  ⟨_, _, rfl, h.mono le_rfl (Nat.le_add_right ..) h.1.cap, le_rfl⟩
theorem hash_made : Made 300 (Light k (· matches .hash _)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv hu hw r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i y
    have Y : Ev E (pair v (pair u w)) y (sized (big β)) (.comp .snd .fst) 3 := ⟨_, _, rfl, hv.2, le_rfl⟩
    apply exLe
    · apply exAs ((fun d : Dig => (List.ofFn d, z.s)) <$> call (R := UniformCell.Ans) (UniformCell.pub (.hash y))) rfl
      apply exMap (r := sized (α := Dig) 520) (ex_pub inferInstance (by omega))
      exact fun d => ev_both (evAs d.a fun _ e => ⟨e, List.length_ofFn⟩) (ev_more hw).inRound
    · unfold big; omega
  · exact Sized.out.trans (by decide +kernel)
theorem hedge_made : Made 100 (Light k (· matches .hedge ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv hu hw r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i y n
    have Y : Ev E (pair v (pair u w)) (y, n) (Cost.both (sized β) (sized (β + 1))) (.comp .snd .fst) 3 :=
      ⟨_, _, rfl, ⟨hv.2.1, sized_le (Nat.le_succ β) hv.2.2⟩, le_rfl⟩
    have l : n < 2 ^ (β - 1) := lt_pow (sized_num.1 hv.2.2).2
    have g : Good β j { z.s with hedge := (y, n) } := { hw.1 with hedge := l.trans_le (Nat.le_add_right ..) }
    have S := ev_done (p := p + 4) (ev_put 25 (ev_begin { z.s with hedge := (y, n) } (ev_more (i := 4) hw)) (Y.as fun _ => id)) g
      (hw.2.1.trans (Nat.le_add_right p 4))
    exact exLe (exPure (a := ((), { z.s with hedge := (y, n) })) (ev_both (r := any) (c := .num 0) (m := 1) ⟨_, _, rfl, trivial, le_rfl⟩ S))
      (by unfold big; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem host_made : Made 500 (Light k (· matches .source _)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv hu hw r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i h
    have H : Ev E (pair v (pair u w)) (some h) (maybe seat) (.pair (.num 1) (.comp .snd .fst)) 6 :=
      ⟨_, _, rfl, ⟨rfl, by rw [show v = code (12, h) from hv]; exact seat_sized (E := E) h⟩, by decide⟩
    exact exLe (exPure (a := ((), HiddenStore.source { z.s with owner := some h })) (ev_both (r := any) (c := .num 0) (m := 1)
      ⟨_, _, rfl, trivial, le_rfl⟩ (ev_source (ev_more (i := 3) hw) H r.2.2.2.2.1 L.large.1))) (by unfold big; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem nonce_made : Made 1000 (Light k (· matches .nonce)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv hu hw r => ?_, ?_⟩
  · cases x <;> cases e
    apply exLe
    · apply exAs ((fun y => (y, z.s.note 64 (.inr y))) <$> fresh 64) rfl
      apply exMap (block_made.spec E δ _ _ _ _)
      intro y
      have Y := (ev_snd (E := E) (v := pair v (pair u w)) y.ok.1).as (e' := y.a) (r' := sized 520) fun _ => sized_le (by decide)
      exact ev_both (Y.as fun _ q => ⟨q, y.ok.2⟩) (ev_note 64 (ev_more (i := 2) hw).inRound (ev_open Y) r.2.2.2.2.1 L.large.1 y.ok.2)
    · unfold big; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seed_made : Made 1300 (Light k (· matches .seed)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv hu hw r => ?_, ?_⟩
  · cases x <;> cases e
    have S := ev_more (E := E) (v := v) (u := u) (i := 1) hw
    have N : Ev E (pair v (pair u w)) z.s.names.length hid _ _ := inferInstance
    exact exLe (exPure (a := (z.s.names.length, _)) (ev_both (N.as fun _ => sized_le (by decide))
      (ev_note 64 (ev_name S (ev_hid N) inferInstance r.2.2.2.1) (ev_hid N) r.2.2.2.2.1 L.large.1 rfl))) (by unfold big; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
