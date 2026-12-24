import Rime.Witness.OpenForm.Num
import Rime.Witness.OpenForm.Phase
open Rime.OpenForm.Blame
noncomputable section
namespace Rime.Witness.OpenForm
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Rime.Live (fine)
variable {ok tw : Bool} {off : Option Rule} {lie : Lie two (world ok tw)} {v : Fin 256} {ks : Key}
theorem refuses : (scheme ok).verify 0 [] [] (1, [], []) = false :=
  decide_eq_false fun e : ((1 : Key), ([] : Bytes), ([] : Bytes)) = (0, [], []) => by cases congrFun (congrArg Prod.fst e) 0
theorem some_true {P} (A) (h : P two (world true tw) (τ true tw) A) : Some True P :=
  ⟨two, two_mem, world true tw, iff_true_intro fun _ _ _ _ _ e => by obtain rfl := Option.some.inj e; exact decide_eq_true rfl,
    ⟨0, [], [], (1, [], []), refuses⟩, _, A, h⟩
abbrev to1 (v : Fin 256) (ks : Key) (l : List (C ok tw)) : List (C ok tw) :=
  .start p0 (rec0 0) :: .link 0 p0 (rec0 v) [] (held0 ks) :: .ask 0 (.offer 0) :: .carry 0 0 yes :: .bring 0 0 :: l
abbrev to2 (v : Fin 256) (ks : Key) (l : List (C ok tw)) := to1 v ks (.ask 0 (.commit 0 S0) :: .carry 0 1 yes :: .bring 0 1 :: l)
abbrev to3 (v : Fin 256) (ks : Key) (l : List (C ok tw)) := to2 v ks (.ask 0 (.reveal (asked 0)) :: .carry 0 2 yes :: .bring 0 2 :: l)
abbrev to4 (l : List (C ok tw)) := to3 0 0 (.ask 0 (.sign (fun _ => 0) sigs) :: .carry 0 3 yes :: .bring 0 3 :: l)
theorem at1 (l t) (hg : Holds off .gid (v = 0)) (h : ∀ x, lie (.offer x) = .offer x) : Path off lie (to1 v ks l) .empty t ↔
    ∃ f, Path off lie l (st (wire v (if off = some .load then ks else 0) ⟨some (f, uOf tw f), none⟩ [r1]
      [(tag 7 0 0, .offer (uOf tw f))] none (some (uOf tw f)) none [f]) false) t := by
  rw [path_start, path_link, if_pos hg, phase_offer _ _ (k := 0) (n := 0) rfl rfl h]; rfl
abbrev f0 : Seed := fun _ => 0
abbrev f1 : Seed := fun _ => 1
theorem two_draws : (∀ f ∈ [f1, f0], ∃ c, f = fun _ => c) ∧ [f1, f0].Nodup :=
  ⟨by simp only [List.forall_mem_cons]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by simp⟩, by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true]
    exact fun e => absurd (congrFun e 0) (by decide)⟩
theorem apart (f : Seed) (n : ℕ) : ∀ r ∈ ([r1, r2 f, r3 f 0, r4 f] : List (Request two (world ok tw))).take n,
    ∀ r' ∈ ([r1, r2 f, r3 f 0, r4 f] : List (Request two (world ok tw))).take n, echoOf r.1 = echoOf r'.1 → r = r' := by
  intro r h r' h'
  have h := List.mem_of_mem_take h; have h' := List.mem_of_mem_take h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl | rfl <;> intro e <;>
    first | rfl | exact absurd (congrFun e 1) (fun h => by cases h)
def Ending (off : Option Rule) (lie : Lie two (world ok tw)) (l : List (C ok tw)) (n : ℕ) (P : Seed → Prop) : Prop :=
  (∀ t, Path off lie l .empty t → ∃ f, P f → t.guilty = false) ∧ (¬ P f0 → ∃ v ks s back o u b,
    Path off lie l .empty (st (wire v ks s ([r1, r2 f0, r3 f0 0, r4 f0].take n) back o u b [f1, f0]) true))
theorem Ending.named {lie : Lie two (world ok false)} {l n P} (h : Ending off lie l n P) (hP : ¬ P f0) :
    ∃ s, Ends off lie (τ ok false) (fun _ => script l) s ∧ s.guilty ∧ Clean (τ ok false) s := by
  obtain ⟨v, ks, s, back, o, u, b, e⟩ := h.2 hP
  exact ⟨_, (ends_iff ..).2 e, rfl, clean two_draws.1 two_draws.2 (apart f0 n)⟩
theorem Ending.free {l n P} (h : Ending off lie l n P) (hP : ∀ f, P f) (s) (e : Ends off lie (τ ok tw) (fun _ => script l) s) :
    s.guilty = false := let ⟨f, h⟩ := h.1 s ((ends_iff ..).1 e); h (hP f)
theorem end2 {sw} {list : Fin 256 → Digests two} (h₁ : ∀ x, lie (.offer x) = .offer x)
    (h₂ : ∀ a x, lie (.commit (cm0, 0, listOf a, x)) = .commit (cm0, sw, list a, x)) :
    Ending off lie (to2 0 0 []) 2 fun f => Holds off .handle ((list (byte tw f) 0).1 2 = byte tw f) := by
  have h := fun t => (at1 (off := off) (v := 0) (ks := 0) _ t (.inr rfl) h₁).trans
    (exists_congr fun f => phase_commit [] t (k := 1) (n := 1) rfl rfl (h₂ _))
  refine ⟨fun t e => ?_, fun n => ⟨_, _, _, _, _, _, _, (h _).2 ⟨f0, f1, (if_neg n).symm⟩⟩⟩
  obtain ⟨f, f', rfl⟩ := (h t).1 e
  exact ⟨f, fun p => by rw [if_pos p]; rfl⟩
theorem at2 {sw} (l t) (hg : Holds off .gid (v = 0)) (h₁ : ∀ x, lie (.offer x) = .offer x)
    (h₂ : ∀ a x, lie (.commit (cm0, 0, listOf a, x)) = .commit (cm0, sw, listOf a, x)) : Path off lie (to2 v ks l) .empty t ↔
    ∃ f f', Path off lie l (st (wire v (if off = some .load then ks else 0) ⟨some (f', uOf tw f'), some (tok f, none)⟩ [r1, r2 f]
      [(tag 7 0 0, .offer (uOf tw f)), (tag 7 1 0, .commit (cm0, sw, listOf (byte tw f), uOf tw f'))] none (some (uOf tw f'))
      (some ⟨uOf tw f, 0, S0, some (cm0, sw, listOf (byte tw f)), none, none⟩) [f', f]) false) t := by
  rw [at1 _ _ hg h₁]
  refine exists_congr fun f => (phase_commit _ _ (k := 1) (n := 1) rfl rfl (h₂ _)).trans (exists_congr fun f' => ?_)
  rw [if_pos (show Holds off .handle ((listOf (byte tw f) 0).1 2 = byte tw f) from .inr rfl)]; rfl
theorem end3 {sw sd sig} {c : Fin 256 → Fin 256} (hg : Holds off .gid (v = 0)) (h₁ : ∀ x, lie (.offer x) = .offer x)
    (h₂ : ∀ a x, lie (.commit (cm0, 0, listOf a, x)) = .commit (cm0, sw, listOf a, x))
    (h₃ : ∀ a, lie (.reveal (0, nsOf a, (if off = some .load then ks else 0), ctxOpen, msg ok v 0)) = .reveal (sd, nsOf (c a), sig)) :
    Ending off lie (to3 v ks []) 3 fun f => Holds off .cm (sd 0 = 0) ∧ Holds off .range (∀ k, (unwrap (sw k)).isSome) ∧
      Holds off .sig (sig = (0, ctxOpen, signed (tag 6 0 0) 1 (tag 9 0 (bit 0)))) ∧
      Holds off .seed (c (byte tw f) = byte tw f) ∧ Holds off .nonce (∀ k ∈ audited 9 0, sw k = 0) := by
  have h := fun t => (at2 (ks := ks) _ t hg h₁ h₂).trans
    (exists_congr fun f => exists_congr fun f' => phase_reveal [] t (k := 2) (n := 2) rfl rfl (h₃ _))
  refine ⟨fun t e => ?_, fun n => ⟨_, _, _, _, _, _, _, (h _).2 ⟨f0, f1, (if_neg n).symm⟩⟩⟩
  obtain ⟨f, f', rfl⟩ := (h t).1 e
  exact ⟨f, fun p => by rw [if_pos p]; rfl⟩
theorem range_zero (k : Index two) : (unwrap ((0 : Index two → Wrap 2) k)).isSome := by
  rw [Pi.zero_apply, ← wrap_zero, unwrap_wrap (by decide)]; rfl
theorem at4 {lie : Lie two (world true tw)} {w : Fin 256 → Fin 9 → Outcome} (t) (h₁ : ∀ x, lie (.offer x) = .offer x)
    (h₂ : ∀ x, lie (.commit x) = .commit x) (h₃ : ∀ x, lie (.reveal x) = .reveal x) (h₄ : ∀ a, lie (.sign (outs a)) = .sign (w a)) :
    Path off lie (to4 []) .empty t ↔ ∃ f f', t =
      let back : List (Dig × Value two (world true tw)) := [(tag 7 0 0, .offer (uOf tw f)),
        (tag 7 1 0, .commit (cm0, 0, listOf (byte tw f), uOf tw f')),
        (tag 7 2 (bit 0), .reveal (0, nsOf (byte tw f), 0, ctxOpen, msg true 0 0)), (tag 7 3 0, .sign (w (byte tw f)))]
      if (∀ m, Per off (byte tw f) (bit 0) m (w (byte tw f) m)) ∧ Holds off .sum (sumTest P0 (answers (w (byte tw f)))) then
        st (wire 0 0 ⟨some (f', uOf tw f'), none⟩ [r1, r2 f, r3 f 0, r4 f] back none (some (uOf tw f')) none [f', f]) false
      else st (wire 0 0 ⟨some (f', uOf tw f'), none⟩ [r1, r2 f, r3 f 0, r4 f] back (some (r4 f)) (some (uOf tw f'))
        (some ⟨uOf tw f, 0, S0, some (cm0, 0, listOf (byte tw f)), some (asked 0), some 0⟩) [f', f]) true := by
  rw [at2 (sw := 0) _ _ (.inr rfl) h₁ fun _ _ => h₂ _, ite_self]
  refine exists_congr fun f => exists_congr fun f' => ?_
  rw [phase_reveal _ _ (k := 2) (n := 2) rfl rfl (h₃ _), if_pos ⟨.inr rfl, .inr range_zero, .inr rfl, .inr rfl, .inr fun _ _ => rfl⟩]
  exact phase_sign _ _ (k := 3) (n := 3) rfl rfl rfl (h₄ _)
theorem end4 {lie : Lie two (world true tw)} {w : Fin 256 → Fin 9 → Outcome} (h₁ : ∀ x, lie (.offer x) = .offer x)
    (h₂ : ∀ x, lie (.commit x) = .commit x) (h₃ : ∀ x, lie (.reveal x) = .reveal x) (h₄ : ∀ a, lie (.sign (outs a)) = .sign (w a)) :
    Ending off lie (to4 []) 4 fun f =>
      (∀ m, Per off (byte tw f) (bit 0) m (w (byte tw f) m)) ∧ Holds off .sum (sumTest P0 (answers (w (byte tw f)))) := by
  have h := fun t => at4 (off := off) t h₁ h₂ h₃ h₄
  refine ⟨fun t e => ?_, fun n => ⟨_, _, _, _, _, _, _, (h _).2 ⟨f0, f1, (if_neg n).symm⟩⟩⟩
  obtain ⟨f, f', rfl⟩ := (h t).1 e
  exact ⟨f, fun p => by simp only [if_pos p]; rfl⟩

theorem flo_zero (k) : xor (upOf k) (flo (bit 0)) = upOf k := by rw [bit, if_pos rfl, flo, if_pos rfl, Live.xor_zero]
theorem per_excuse {a c m} (h : m ≠ 0) (e : Holds off .opens (c = a)) : Per off a (bit 0) m (.excuse fun _ => c) :=
  ⟨e, .inr (by rw [flo_zero, upOf, if_neg fun x => h ((live_j0 m).1 x)]; exact phi_le)⟩
def shape (x : Outcome) (c : Fin 256) (m : Fin 9) : Outcome := if m = 0 then x else .excuse fun _ => c
theorem per_shape {a c x} (h : Per off a (bit 0) 0 x) (e : Holds off .opens (c = a)) (m) : Per off a (bit 0) m (shape x c m) := by
  unfold shape; split
  · subst m; exact h
  · exact per_excuse ‹_› e
theorem answers_one (z c) : answers (shape (.answer z) c) = [(sampleInBall fine, z, Live.low)] :=
  one_answer _ _ (by simp only [shape, if_true]) fun m => by simp [shape, Fin.succ_ne_zero]
theorem answers_none {w} (h : ∀ m z, w m ≠ .answer z) : answers w = [] :=
  List.filterMap_eq_nil_iff.2 fun m _ => by have := h m; cases e : w m <;> simp_all
theorem pass_outs (a) : (∀ m, Per off a (bit 0) m (outs a m)) ∧ Holds off .sum (sumTest P0 (answers (outs a))) :=
  ⟨per_shape (x := .answer 0) (.inr (Live.short_zero _)) (.inr rfl), .inr (by
    rw [show outs a = shape (.answer 0) a from rfl, answers_one]; exact Live.sum_one P0 P0_mem)⟩
theorem lives : Lives := by
  refine some_true (tw := false) (fun _ => script (to4 [])) ⟨by simp [script, Law.Calls], _, (ends_iff ..).2
    ((at4 (w := outs) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).2 ⟨f0, f1, (if_pos (pass_outs _)).symm⟩), rfl,
    clean two_draws.1 two_draws.2 (apart f0 4), _, List.mem_singleton.2 rfl, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩,
    _, _, _, _, rfl, ⟨0, 0, rfl⟩, 1, _, rfl⟩
end Rime.Witness.OpenForm
