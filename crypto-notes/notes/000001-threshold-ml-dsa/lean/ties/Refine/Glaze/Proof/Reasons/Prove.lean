import Refine.Glaze.Proof.Reasons.Yield
import Refine.Glaze.Proof.Honest.Local
/-! # Reasons in Prove -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

theorem called_same {a p : Pool} (h : Shadows a p) {Γ Γ' : Setting} (e : Γ'.perBlock = Γ.perBlock) (m : Bytes) :
    match p.called Γ m with
    | .error x => a.called Γ' m = .error x
    | .ok (b, k, sent, _, bd) => ∃ d bd', a.called Γ' m = .ok (b, k, sent, d, bd') ∧ SameBound bd' bd := by
  have kb {α β : Type} (x : α) (f : α → Except Abort β) : (Except.ok x >>= f) = f x := rfl
  have eb {α β : Type} (x) (f : α → Except Abort β) : (Except.error x >>= f) = .error x := rfl
  unfold Pool.called
  rw [h.named.2.1, e]
  rcases Parse.all (do pure (← Parse.take 32, ← Parse.num 2, ← Parse.num 2, ← Parse.elements p.set.length)) m with x | ⟨id, b, k, sent⟩
  · rfl
  simp only [kb, h.names]
  rcases p.names id b with x | _
  · rfl
  simp only [kb]
  rcases need (k < Γ.perBlock) .coordinator with x | _
  · rfl
  simp only [kb]
  have s := h.state.2 b
  revert s
  rcases a.state[b]! with _ | _ | ⟨d, u⟩ | _ | _ <;> rcases p.state[b]! with _ | _ | ⟨d', v⟩ | _ | _ <;> intro s <;>
    first | exact s.elim | rfl | skip
  have n := SameBound.nil s
  by_cases c : v.picks = []
  · simp only [need, c, n.2 c, ne_eq, not_true, if_false, eb]
  · simp only [need, c, n.not.2 c, ne_eq, not_false_iff, if_true, kb]
    exact ⟨_, _, rfl, s⟩

theorem sees_prove : Sees (· matches .prove _) := by
  intro Y K g pub dealt s t c hg keys h i S x hx hi p hp a sh seed f y σ' e
  obtain ⟨m, rfl⟩ : ∃ m, x = .prove m := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  obtain ⟨id, hd, r, md, z, -⟩ := h.living hi hp
  set O := programsFor (K.X g 0) (dealt i) i S f
  set Γ := Y.numbers (K.X g 0) (dealt i).1
  simp only [Request.call, Signer.step, Signer.onPool, show (s.signers i S).pool = _ from hp, Pool.prove] at e
  have same := called_same sh (Γ := Γ) (Γ' := Y.sizes) rfl m
  rcases ec : p.called Γ m with x | ⟨b, k, sent, drawn, bd⟩ <;> rw [ec] at e same <;> dsimp only at same
  · cases e
    exact ⟨fun _ w => by cases w; exact .of_eq (by rw [same]), some a, .of_eq (by rw [same]), .some sh⟩
  obtain ⟨d, bd', same, sb⟩ := same
  obtain ⟨⟨y', p'⟩, e2, w⟩ := Option.map_eq_some_iff.1 e
  clear e
  cases w
  obtain ⟨-, hb, -, hs, -⟩ := History.called_inv ec
  rcases History.keep_inv e2 with ⟨x, rfl, rfl⟩ | ⟨out, rfl, run⟩
  · refine ⟨fun x' w => ?_, _, .of_eq (by rw [same]), .some ((sh.put b (x := .used) (y := .used) trivial).wipe ..)⟩
    cases w
    refine .of_eq ?_
    rw [same]
    have ref : Honest.Refuses (p.openLeaf O Γ (keyFor (K.X g 0) (dealt i) i S) b k drawn[k]!.1.rho bd sent (str seed)) x := by
      obtain ⟨u, e3, w⟩ := Option.map_eq_some_iff.1 e2
      rcases u with u | ⟨_, _⟩ <;> cases w
      rcases (Honest.err_bind.1 e3) with w | ⟨_, -, w⟩
      · exact w
      · exact (Honest.err_pure.1 w).elim
    obtain ⟨tt, ht⟩ : ∃ tt, p.toss = some tt := Option.ne_none_iff_exists'.1 fun w => by rw [z.early w _ hb] at hs; cases hs
    have pk : bd'.picks[k]! ≠ none ↔ bd.picks[k]! ≠ none := by
      have := sb.picks k
      revert this; cases bd'.picks[k]! <;> cases bd.picks[k]! <;> simp
    have win : InWindow Y.sizes sent ↔ InWindow Γ sent := .rfl
    simp only [pk, win, sh.named.2.2.1, sb.2.2.2.2.2]
    unfold Pool.openLeaf at ref
    simp only [Honest.err_bind, Honest.err_except, run_except, ht, Honest.err_need, Honest.err_call, Honest.err_option, Honest.err_pure, false_or,
      and_false, exists_false, or_false] at ref
    rcases ref with w | ⟨pick, hp', w | ⟨_, w1, w | ⟨_, -, w⟩⟩⟩
    · rcases q : bd.picks[k]! with _ | _ <;> rw [q] at w <;> cases w
      exact if_neg fun v => v.1 rfl
    · rw [if_neg fun v => w.1 v.2]; exact w.2
    · cases w
    · rw [if_pos ⟨by rw [History.orElse_ok.1 hp']; nofun, History.need_ok.1 w1⟩]
      rcases w with w | ⟨_, -, _, -, w⟩ <;> exact w.2
  · obtain ⟨⟨o, l⟩, -, w⟩ := History.run_bind.1 run
    cases History.run_pure.1 w
    exact ⟨nofun, _, .of_eq (by rw [same]), .some ((sh.wipe Γ b).put b (x := .proved [] 0 bd' k sent) ⟨sb, rfl, rfl⟩)⟩

end Refine.Glaze.Play
