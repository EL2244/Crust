import MoulinHelped.Counted.Proof.Coordinator.HubBase
import MoulinHelped.Counted.Proof.Coordinator.HubLogAct
import MoulinHelped.Counted.Proof.Coordinator.HubLogAsk
import MoulinHelped.Counted.Proof.Coordinator.HubOwed
import MoulinHelped.Counted.Proof.Coordinator.Plan
open Cost MoulinHelped.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.OnBytes (Log Play Question Aim)
open MoulinHelped.Counted.Programs.Safe (evIte exLe exIte exPure exMap exBind exAs)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}

def Stage.tag : Stage G → ℕ | first _ => 0 | pick .. => 1 | gathered .. => 2 | wave .. => 3 | asks .. => 4 | done _ => 5 | sums .. => 6
theorem evTagIs {s : Stage G} (t : ℕ) (h : Ev E v s (stage β j) c m) (l : t < 8 := by decide) :
    Ev E v (s.tag = t) (sized 2) (ap .eq (.comp .fst c) (.num t)) (m + 20) := by
  have A : Ev E v s.tag (sized 4) (.comp .fst c) (m + 1 + 1) := h.comp fun _ p =>
    ⟨_, 1, rfl, by cases s <;> exact ⟨p.1, p.1 ▸ by decide⟩, le_rfl⟩
  have B : Ev E v t (sized 4) (.num t) 4 := ⟨_, _, rfl, ⟨rfl, size_le_of_lt (d := 3) l⟩, size_le_of_lt (d := 3) l⟩
  exact (inferInstance : Ev E v (s.tag = t) (sized 2) _ _).le (by omega)
theorem mark_made (k : Kit G) : Made (2 ^ 12 + 2 ^ 11 + 2 ^ 7) fun g => ∀ E β π [Lends E G k β π] j n (s : Stage G) (a : ByteBlame.CorruptReply G) x ws wa wx,
    stage β j s ws → asSet a.mute wa → mine n x wx → Ev E (pair ws (pair wa wx)) (s.mark a x) (mine n) g (2 ^ 12 * G.n + 2 ^ 23 + 2 ^ 18 + (2 ^ 8 + 1) * π) := by
  apply Exists.intro; refine ⟨fun E β π L j n s a x ws wa wx hs ha hx => ?_, ?_⟩
  · refine ((evTagIs 2 (evFst hs)).branch (fun _ => test_zero) (m' := 2 ^ 12 * G.n + 2 ^ 23 + 2 ^ 17 + (2 ^ 8 + 1) * π + 60) (m'' := 3)
      (c' := .comp (missing_made k).code (.pair (.pair (.comp (crowd_made k).code (.pair (.comp (placeCode 2) .fst) (.comp afterPart .fst)))
        (.pair (.comp (placeCode 4) .fst) (.comp (placeCode 5) .fst))) .snd)) (c'' := .comp .snd .snd) (fun g => ?_) fun g => ?_).le (by omega)
    · cases s <;> first | (cases g; done) | skip
      obtain ⟨-, -, h₂, -, h₄, h₅, h₆⟩ := hs
      have C := use2 (E := E) (v := pair ws (pair wa wx)) (c := .comp (placeCode 2) .fst) (m := 7) ⟨_, _, rfl, h₂, le_rfl⟩
        (c' := .comp afterPart .fst) (m' := 13) ⟨_, _, rfl, h₆, le_rfl⟩ ((crowd_made k).spec E β π _ _ _ _)
      have D : Ev E (pair ws (pair wa wx)) () (same (pair (place 4 ws) (place 5 ws))) (.pair (.comp (placeCode 4) .fst) (.comp (placeCode 5) .fst)) 25 :=
        ⟨_, _, rfl, rfl, le_rfl⟩
      exact (((C.two D).two (ev_snd (r := same (pair wa wx)) (x := ()) rfl)).comp fun _ ⟨_, _, e, ⟨_, _, e', p, q⟩, q'⟩ => e ▸ e' ▸ q ▸ q' ▸
        (missing_made k).spec E β π n _ _ _ a x _ _ _ wa wx p h₄ h₅.1 ha hx).le (by omega)
    · cases s <;> first | exact absurd rfl g | exact ⟨_, 3, rfl, hx, le_rfl⟩
  · exact Sized.out.trans (by decide +kernel)
theorem told_blank : told' ({} : ByteBlame.View G) (pair (pair (num 1) (num 0)) (num 0)) :=
  ⟨⟨⟨rfl, by decide⟩, fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩, fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩, [], by simp, fun _ _ => ⟨rfl, rfl⟩⟩
theorem asked_made (k : Kit G) : Made (2 ^ 12 + 2 ^ 7) fun g => ∀ E β π [Lends E G k β π] j N (s : Stage G) x ws wx,
    stage β j s ws → mine (128 * N) x wx → Ev E (pair ws wx) (s.question x) (sized (wide G N)) g (2 ^ 14 * G.n + 2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E β π L j N s x ws wx hs hx => ?_, ?_⟩
  · have V : Ev E (pair ws wx) s.view told' _ _ := (evTagIs 2 (evFst hs)).branch (fun _ => test_zero) (m' := 23) (m'' := 6)
      (c' := .pair (.comp (placeCode 3) .fst) (.comp (placeCode 5) .fst)) (c'' := .pair (.pair (.num 1) (.num 0)) (.num 0)) (fun g => by
        cases s <;> first | (cases g; done) | skip
        rename_i b _ _ _ _ _
        obtain ⟨-, h₁, -, h₃, -, h₅, -⟩ := hs
        exact ⟨_, _, rfl, ⟨h₃.1, fun i => (h₅.1 i).1, b.task.partyList, by rw [Task.partyList, length_sort]; exact card_old h₁.ok,
          fun i e => ⟨h₃.2 i (by simpa [seats, Task.receiverList, Turn.task, Task.receivers] using e),
            h₅.2 i fun g => e ((mem_sort _).2 (Homed.old ((mem_sort _).1 g)))⟩⟩, le_rfl⟩)
      fun g => by cases s <;> first | exact absurd rfl g | exact ⟨_, _, rfl, told_blank, le_rfl⟩
    refine ((evTagIs 5 (evFst hs)).branch (fun _ => test_zero) (c' := .num 0) (m' := 1) (fun g => ?_) fun g =>
      (use2 (ev_snd hx) V ((question_made k).spec E β π N x s.view)).as fun _ p => ?_).le (by omega)
    · cases s <;> first | (cases g; done) | exact ⟨_, _, rfl, ⟨rfl, by unfold wide; simp only [Val.size, sizes]; omega⟩, le_rfl⟩
    · cases s <;> first | exact absurd rfl g | exact p
  · exact Sized.out.trans (by decide +kernel)
variable (k) in
def Planned (c : Code) (p : Price) (q : ℕ) : Prop := ∀ E β π [Lends E G k β π] δ φ z m ψ [Searches E z m ψ] j (a : ByteBlame.CorruptReply G) (s : Stage G) wa ws,
  m + 2 ^ 30 ≤ β → j < 2 ^ 290 → act z m a wa → stage β j s ws → Ex E δ (wiredPort β φ) (pair wa ws) (s.plan a) (next β (j + 1)) c
    (p.a + p.b * π + p.sec * φ.sec + p.ora * φ.ora + q * ψ + s.spend * replayFee π)
theorem now_first (e : n < 2 ^ 256) : now β 0 k ((.first n, ([], ∅), {}) : Now G) (pair (pair (num 0) (num n)) (num 0)) :=
  ⟨⟨rfl, rfl, size_le_of_lt e⟩, ⟨many_nil.2 rfl, asSet_zero (by simp), asSet_zero (by simp)⟩, fun _ => 0,
    ⟨⟨rfl, le_rfl⟩, fun _ => get_zero _, fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩, asSet_zero (by simp)⟩, fun _ => le_rfl, by simp⟩
theorem now.mono {z : Now G} (h : now β j k z w) : now β (j + 1) k z w :=
  ⟨h.1.mono (by omega), mine.mono h.2.1 (by omega), log.mono h.2.2 (by omega)⟩
theorem resumed_made (k : Kit G) (P : Code) : Made (P.size + 2 ^ 14 + 2 ^ 13) fun g => ∀ p q, Planned k P p q → ∀ E β π [Lends E G k β π] δ φ z b ψ
    [Searches E z b ψ] j (a : CorruptReply G) (y : Now G) wy, b + 2 ^ 30 ≤ β → j < 2 ^ 290 → (code a).size ≤ b →
    a.key.runNo + a.key.keyNo + a.key.committee < 2 ^ 256 → now β j k y wy → Ex E δ (downPort G β φ) (pair (code a) wy) (resume k (a.up z) y) (now β (j + 1) k) g
      (p.a + 70 * (p.sec + p.ora) + 2 ^ 24 + 2 ^ 23 + 2 ^ 19 + (p.b + 2 ^ 12 + 2 ^ 9 + 1) * π + 128 * φ.move + p.sec * φ.sec + p.ora * φ.ora + q * ψ + 2 ^ 12 * G.n
        + y.1.spend * replayFee π) := by
  apply Exists.intro; refine ⟨fun p q H E β π L δ φ z b ψ _ j a y wy e hj ha hk hy => ?_, ?_⟩
  · have S : Ev E (pair (code a) wy) y.1 (stage β j) (.comp .fst .snd) 3 := ⟨_, _, rfl, hy.1, le_rfl⟩
    have T : Ev E (pair (code a) wy) y.2.2 (log k (128 * j)) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, hy.2.2, le_rfl⟩
    have A := use2 (evFst (r := same (code a)) (x := ()) rfl) T fun u w g => g ▸ (load_made k).spec E β π z b _ a _ w (by omega) ha hk
    refine' exLe (exAs (if y.1.tag = 5 then pure y else runOn k (cutIn (a.up z) y.2.2) y) ?a (exIte (evTagIs 5 S)
      (fun _ => exPure (ev_snd hy.mono)) fun _ => Ex.once (fun a => runOn k a y) A fun x => exBind (exUse2 (ev_snd x.ok) S.inRound fun u w g g' =>
        exQuiet (n := p.a + p.b * π + p.sec * (φ.sec + 70) + p.ora * (φ.ora + 70) + q * ψ + y.1.spend * replayFee π) { y.2.2 with cut := ∅ }
          (H E β π δ _ z b ψ j _ _ u w e hj g g')) fun r => ?b)) ?c
    case a => obtain ⟨s, y⟩ := y; cases s <;> rfl
    case b =>
      obtain ⟨i, -, g, -⟩ := x.ok
      have M : Ev E (pair (pair (pair (code a) wy) x.w) r.w) x.a.mute asSet (.comp (placeCode 1) (.comp .snd .fst)) 7 := ⟨_, _, rfl, g.2.1, le_rfl⟩
      have X : Ev E (pair (pair (pair (code a) wy) x.w) r.w) y.2.1 (mine (128 * j)) (.comp (placeCode 1) (.comp .snd (.comp .fst .fst))) 9 :=
        ⟨_, _, rfl, hy.2.1, le_rfl⟩
      exact exUse2 (ev_snd r.ok.1) (ev_pair (use2 S.inRound.inRound (M.two X) fun u _ g ⟨_, _, e, q, q'⟩ =>
          e ▸ (mark_made k).spec E β π j _ _ _ _ u _ _ g q q') ((evClear T).inRound.inRound.as fun _ g => log.kin g r.ok.2))
        fun u w g g' => (go_made k).spec E β π δ φ (j + 1) (128 * j) _ _ _ u w (by omega) (by omega) g g'
    case c => ring_nf; omega
  · have : Sized P P.size := ⟨le_rfl⟩
    exact Sized.out.trans (by
      have := (load_made k).choose_spec.2; have := (mark_made k).choose_spec.2; have := (go_made k).choose_spec.2
      simp only [sizes, show Nat.size 5 = 3 by decide]; omega)
theorem resume_paid (a : ByteBlame.CorruptReply G) (y : Now G) : Always (fun z => Paid y.1 z.1) (resume k a y) := by
  obtain ⟨s, y⟩ := y
  cases s <;> first | exact runOn_paid .. | exact le_rfl
theorem paid_first (s : Stage G) : Paid s (.first 0) := by
  have : s.spend ≤ s.past.length + 1 := by
    cases s <;> try exact le_rfl
    rename_i o; cases o <;> first | exact Nat.zero_le _ | exact le_rfl
  change 0 + _ ≤ _; omega
theorem resume_made (k : Kit G) (P : Code) : Made (P.size + 2 ^ 14 + 2 ^ 13 + 2 ^ 10) fun g => ∀ p q, Planned k P p q → ∀ E β π [Lends E G k β π] δ φ z b ψ
    [Searches E z b ψ] j (a : CorruptReply G) (y : Now G) wy, b + 2 ^ 30 ≤ β → j < 2 ^ 290 → (code a).size ≤ b →
    a.key.runNo + a.key.keyNo + a.key.committee < 2 ^ 256 → now β j k y wy → Ex E δ (downPort G β φ) (pair (code a) wy) (resume k (a.up z) y)
      (fun x w => now β (j + 1) k x w ∧ Paid y.1 x.1) g
      (p.a + 70 * (p.sec + p.ora) + 2 ^ 24 + 2 ^ 23 + 2 ^ 20 + (p.b + 2 ^ 12 + 2 ^ 9 + 1) * π + 128 * φ.move + p.sec * φ.sec + p.ora * φ.ora + q * ψ + 2 ^ 12 * G.n
        + y.1.spend * replayFee π) := by
  apply Exists.intro; refine ⟨fun p q H E β π L δ φ z b ψ _ j a y wy e hj ha hk hy => ?_, ?_⟩
  · have S (u) : Ev E (pair (pair (code a) wy) u) y.1 (stage β j) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, hy.1, le_rfl⟩
    have F : now β (j + 1) k ((.first 0, ([], ∅), {}) : Now G) (pair (pair (num 0) (num 0)) (num 0)) :=
      have F := now_first (β := β) (k := k) (n := 0) (by positivity)
      ⟨F.1, mine.mono F.2.1 (by omega), log.mono F.2.2 (by omega)⟩
    refine exLe (exAs _ ((resume_paid _ y).kept (.first 0, ([], ∅), {})) (exMap ((resumed_made k P).spec p q H E β π δ φ z b ψ j a y wy e hj ha hk hy)
      fun r => Ev.branch (p := Paid y.1 r.a.1) (use2 (S _) (c' := .comp .fst .snd) (m' := 3) ⟨_, _, rfl, r.ok.1, le_rfl⟩
        (paid_made.spec G E β j (j + 1) y.1 r.a.1)) (fun _ => test_zero) (fun g => (ev_snd r.ok).as fun _ t => by rw [if_pos g]; exact ⟨t, g⟩)
        (c'' := .pair (.pair (.num 0) (.num 0)) (.num 0)) (m'' := 5) fun g => ⟨_, _, rfl, by rw [if_neg g]; exact ⟨F, paid_first _⟩, le_rfl⟩)) (by omega)
  · have : Sized (resumed_made k P).code (P.size + 2 ^ 14 + 2 ^ 13) := ⟨(resumed_made k P).choose_spec.2⟩
    exact Sized.out.trans (by simp only [Nat.size_zero]; omega)
def spentOn (x : Play G) (s : Stage G) : ℕ := x.elim (fun _ => 0) fun _ => s.spend
theorem host_made (k : Kit G) (P : Code) : Made (P.size + 2 ^ 16) fun g => ∀ p q, Planned k P p q → ∀ E β π [Lends E G k β π] δ φ z b ψ
    [Searches E z b ψ] j N f (x : Play G) u (y : Now G) wy, b + 2 ^ 30 ≤ β → j < N → N < 2 ^ 290 → (playPort z b N f).call x (.inl u) →
    now β j k y wy → Ex E δ (downPort G β φ) (pair u wy) (served k x y) (fun r w => Cost.both ((playPort z b N f).reply x) (now β (j + 1) k) r w ∧
        r.2.1.past.length + spentOn x y.1 ≤ y.1.past.length + 1) g
      (p.a + 70 * (p.sec + p.ora) + 2 ^ 25 + (p.b + 2 ^ 13) * π + 128 * φ.move + p.sec * φ.sec + p.ora * φ.ora + q * ψ + 2 ^ 15 * G.n
        + spentOn x y.1 * replayFee π) := by
  apply Exists.intro (Cost.pick (.comp .fst .fst) [_, Cost.pick (.comp (placeCode 1) .fst) [_, _] 0] 0)
  refine ⟨fun p q H E β π L δ φ z b ψ _ j N f x u y wy e hj hN hx hy => ?_, ?_⟩
  · have := L.large
    have back {u w : Val} {X : Type} {r : Cost.Rep X} {a : X} {s : Log G} (h : Cost.both r (log k (128 * j + 1)) (a, s) w) :
        Ev E (pair (pair u wy) w) (a, y.1, y.2.1, s) (Cost.both r (now β (j + 1) k)) (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst))
          (.pair (.comp (placeCode 1) (.comp .snd .fst)) (.comp .snd .snd)))) 21 :=
      ⟨_, _, rfl, ⟨h.1, hy.mono.1, hy.mono.2.1, log.mono h.2 (by omega)⟩, le_rfl⟩
    rcases x with (x | x) | x
    · obtain ⟨g, l⟩ := hx; obtain rfl := Sum.inl.inj g
      refine exLe (Ex.pick (k := 1) (m := 3) rfl rfl (Ex.pick (k := 0) (m := 5) rfl rfl
        (exMap (((word_made k).spec E β δ φ _ y.2.1.1 y.2.2 x _ (by omega) hy.2.2 ((le_pair (le_pair l).2).2.trans (by omega))).after
          (c' := .pair (.comp .snd (.comp .snd .snd)) (.comp .snd (.comp .snd .fst))) rfl) fun r => (back ⟨r.ok.1, log.mono r.ok.2 (by omega)⟩).as fun _ g => ⟨g, Nat.le_succ _⟩))) ?_
      simp only [sizes]; ring_nf; omega
    · obtain ⟨g, o, l⟩ := hx; obtain rfl := Sum.inl.inj g
      refine exLe (Ex.pick (k := 0) (m := 3) rfl rfl
        (exMap (((pass_made k).spec E β π δ φ _ y.2.1.1 y.2.2 x _ _ (by omega) hy.2.1.2.1 hy.2.2 o (l.trans (by omega))).after
          (c' := .pair (.pair (.comp (placeCode 1) (.comp (placeCode 1) .snd)) (.comp .snd (.comp .snd .snd))) (.comp .snd .fst)) rfl)
          fun r => (back r.ok).as fun _ g => ⟨⟨by cases x <;> first | exact g.1 | exact absurd rfl o, g.2⟩, Nat.le_succ _⟩)) ?_
      simp only [sizes]; ring_nf; omega
    · obtain ⟨a, rfl, g, l, o⟩ := hx; obtain rfl := Sum.inl.inj g
      refine exLe (Ex.pick (k := 1) (m := 3) rfl rfl (Ex.pick (k := 1) (m := 5) rfl rfl
        (exMap (((resume_made k P).spec p q H E β π δ φ z b ψ j a y wy e (by omega) (le_pair (le_pair l).2).2 (not_le.1 o) hy).after
          (c' := .pair (.comp .snd (.comp .snd .fst)) .snd) rfl) fun r => Ev.as (ev_pair (use2
            (⟨_, 3, rfl, r.ok.1.1, le_rfl⟩ : Ev E (pair _ r.w) r.a.1 (stage β (j + 1)) (.comp .fst .snd) 3)
            (⟨_, 5, rfl, mine.mono r.ok.1.2.1 (by omega), le_rfl⟩ : Ev E (pair _ r.w) r.a.2.1 (mine (128 * N)) (.comp (placeCode 1) .snd) 5)
            ((asked_made k).spec E β π (j + 1) N _ _)) (ev_snd r.ok.1)) fun _ g => ⟨g, r.ok.2⟩))) ?_
      simp only [sizes, spentOn, Sum.elim_inr]; ring_nf; omega
  · have : Sized P P.size := ⟨le_rfl⟩
    have : Sized (resume_made k P).code (P.size + 2 ^ 14 + 2 ^ 13 + 2 ^ 10) := ⟨(resume_made k P).choose_spec.2⟩
    exact Sized.out.trans (by simp only [zero_add, sizes]; omega)
abbrev lastCode : Code := .pair .fst (.pair (.ite (ap .eq (.comp .fst (.comp .fst .snd)) (.num 5))
  (.comp (.pair (.num 1) (.pair (.comp (placeCode 1) .fst) (.pair (.comp (placeCode 2) .fst) (.pair (.comp (placeCode 3) .fst)
    (.pair (.comp (.comp .snd .snd) (placeCode 1)) (.pair (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) .fst) (.num 0))))))) .snd) (.num 0)) (.num 0))
theorem ev_last {N : ℕ} {a : OnBytes.Aim} {y : Now G} {u : Val} (ha : sized b a u) (hy : now β j k y w) (e : j ≤ N) :
    Ev E (pair u w) (a, y.1.account y.2.1, y.2.2.odd) (Cheaters.ended b N) lastCode (2 ^ 7) := by
  have S : Ev E (pair u w) y.1 (stage β j) (.comp .fst .snd) 3 := ⟨_, _, rfl, hy.1, le_rfl⟩
  refine (ev_pair (evFst ha) (ev_pair ((evTagIs 5 S).branch (r := maybe (account N)) (fun _ => test_zero) (m' := 50) (m'' := 1) (fun g => ?_) fun g => ?_)
    (evEnd.as (r' := any) fun _ _ => trivial))).le (by omega)
  · obtain ⟨s, x, l⟩ := y
    cases s <;> first | (cases g; done) | skip
    have h := result.mono hy.1.2 e
    exact ⟨_, _, rfl, ⟨rfl, _, _, _, _, _, rfl, h.1, h.2.1, h.2.2.1, asSet_table.1 hy.2.1.2.2, h.2.2.2⟩, by decide⟩
  · obtain ⟨s, x, l⟩ := y
    cases s <;> first | exact absurd rfl g | exact ⟨_, _, rfl, rfl, le_rfl⟩
theorem hub_of_plan {P : Code} {p : Price} {q : ℕ} (H : Planned k P p q) :
    HubCert k (P.size + 2 ^ 16 + 2 ^ 10) ⟨p.a + Ending.flightFee.a + 70 * (p.sec + p.ora) + 2 ^ 25,
      p.b + Ending.flightFee.p + 2 ^ 13, 128, 0, p.sec, p.ora⟩ (2 ^ 15) q := fun n hn => by
  obtain ⟨C, hC, sC⟩ := host_made k P
  have sn : n.size ≤ 256 := Nat.size_le.2 hn
  refine ⟨⟨.pair .id (.pair (.pair (.num 0) (.num n)) (.num 0)), .num 0, C, lastCode⟩, ?_, fun E β π L δ _ φ N u hN z b ψ _ e =>
    ⟨fun j c s w => now β j k s w ∧ s.1.past.length * replayFee π ≤ c, fun i w h => ?_, fun j _ x v s t _ o hc _ => ?_, fun j hj x v s t c o hc hs => ?_, fun j hj a w s t _ ha hs => ?_⟩⟩
  · have : lastCode.size ≤ 200 := by decide +kernel
    change 1 + (1 + (n.size + 1) + 1 + 1 + 1) + 1 + 1 + C.size + lastCode.size ≤ _; omega
  · have A : Ev E w (i, ((.first n, ([], ∅), {}) : Now G)) (Cost.both hostKeys (now β 0 k)) (.pair .id (.pair (.pair (.num 0) (.num n)) (.num 0))) (2 ^ 12) :=
      ⟨_, _, rfl, ⟨h, now_first hn⟩, by simp only [sizes]; omega⟩
    exact (exPure (r := fun y u => Cost.both hostKeys (now β 0 k) y u ∧ y.2.1.past = []) (A.as fun _ g => ⟨g, rfl⟩)).out.mono
      fun _ _ _ g => ⟨g.1.1.1, 0, ⟨g.1.1.2, by rw [g.1.2]; exact (Nat.zero_mul _).le⟩, g.2⟩
  · rcases x with (x | x) | x
    · cases o
    · exact absurd o hc.2.1
    · cases o
  · refine (Safe.Sim.atop (hC p q H E β π δ φ z b ψ j N _ x v s t e hj hN hc hs.1).out).mono fun y _ _ g => ⟨g.1.1.1, _, ⟨g.1.1.2, le_rfl⟩, ?_⟩
    have := Nat.mul_le_mul_right (replayFee π) g.1.2; have := g.2; have := hs.2
    have : replayFee π = Ending.flightFee.a + Ending.flightFee.p * π := rfl
    generalize Ending.flightFee.a = f, Ending.flightFee.p = f' at *
    change _ ≤ Price.at _ π φ + _ + _ + _
    simp only [Price.at, Nat.add_mul] at *; omega
  · exact (exPure (ev_last ha hs.1 hj)).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; omega⟩
end MoulinHelped.Counted.Cheaters.Coordinator
