import MoulinMajority.Counted.Proof.Programs.GameWReply
import MoulinMajority.Counted.Proof.Programs.GameWorld
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Game MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
variable {G : Setup} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

theorem numbered_replied {ideal} {z : World G} {c a r p x} (h : Numbered ideal z.runs) (e : z.runs[c]? = some a) (g : ¬ Counted z c a r) :
    Numbered ideal (z.runs.set c (replied a r p x)) := by
  by_cases u : a.transcript.past = []
  · intro i j b e'
    by_cases q : c = j
    · subst q
      obtain ⟨hc, rfl⟩ : c < z.runs.length ∧ replied a r p x = b := by simpa [List.getElem?_set] using e'
      simpa [replied, u] using (not_not.1 fun q => g ⟨by simp [u], q⟩).1
    · exact h i j b (by rwa [List.getElem?_set_ne q] at e')
  · exact (h.same e).again rfl (by obtain ⟨y, t, q⟩ := List.exists_cons_of_ne_nil u; simp [replied, q])
theorem ev_first {x : α × γ} {r r'} (h : _root_.Cost.both r r' x w) : Ev E (pair v w) x.1 r (.comp .fst .snd) 3 := ⟨_, _, rfl, h.1, le_rfl⟩
theorem ev_second {x : α × γ} {r r'} (h : _root_.Cost.both r r' x w) : Ev E (pair v w) x.2 r' (.comp .snd .snd) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
variable (k : Kit G) (H W B F : Code)
theorem goOn_made : Made (2 ^ 28 + 2 ^ 20 + 5 * H.size + W.size + 3 * B.size + F.size) fun g => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF →
    ∀ n (z : World G) s (c : ℕ) (a : PrepRun G) r p y wz ws wc wa wr wp wy, n + 4 < 2 ^ 299 → world β ideal n z wz → state β n s ws →
    cnt c wc → earlyRun β a wa → common β r wr → privE p wp → going β (earlyKind G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3 y wy →
    z.runs[c]? = some a → a.transcript.past.length < 44 → ¬ Counted z c a r →
    _root_.Cost.Ex E δ J (pair (pair u (pair wz ws)) (pair (pair wc wa) (pair (pair wr wp) wy))) (goOn η first z s c a r p y)
                  (_root_.Cost.both (_root_.Cost.both said (world β ideal (n + 1))) (state β (n + 4))) g (earlySteps + earlyBoxes * π + 192 * 2 ^ 38 + 1740 * π +
                    newFee (tableSteps + 2 ^ 32) z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) + doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) y) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n z s c a r p y wz ws wc wa wr wp wy hn h₀ h₁ h₂ h₃ h₄ h₅ h₆ e₀ e₁ e₂ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₃⟩; have := L.large
    have g₀ : Ev E (pair (pair u (pair wz ws)) (pair (pair wc wa) (pair (pair wr wp) wy))) (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) (maybe rid) _ _ :=
      (use2 (ev a.transcript) (fetch h₄) fun _ _ q q' => (longer_made G).spec E β a.transcript r _ _ q q' e₁).comp ((rid_made k).spec E β π _)
    refine' exLe (exBind (r := fun z' w => world β ideal n z' w ∧ z'.runs = z.runs) (exSome (n' := 2 ^ 32 + 2 * π + newFee (tableSteps + 2 ^ 32) z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩))
      g₀ (exPure ((ev z).as fun _ q => ⟨q, rfl⟩)) fun I wI eI hI => ?ga) fun z' => exBind (r := diths) ?gb fun x => ?gc) ?gd
    case ga =>
      have g₁ := ev_byRid (E := E) (v := pair (pair (pair u (pair wz ws)) (pair (pair wc wa) (pair (pair wr wp) wy))) wI)
        (f := fun I => z.tables.lookup I) (Ev.as (ev z.tables) fun _ => id) (ev_snd hI)
      refine' exLe (exIte (m' := 2 * π + newFee (tableSteps + 2 ^ 32) z (some I)) (Ev.want (e := (z.tables.lookup I).isSome = true) (r := sized 2))
        (fun _ => exPure ((ev z).as fun _ q => ⟨q, rfl⟩))
        fun e => exLe (exMap (hk.lift _ _ _ _ _ (Ex.from ((ev (seats a.transcript.task)).as fun _ q => many_mono (fun _ _ => sized_le (by decide)) q q.1)
          ((table_made G).spec E _ _ δ _ a.transcript.task))) fun T => ?ge) ?gh) ?gi
      case' gh => rw [newFee, Option.elim_some, if_neg e]
      case' gi => rw [eI]
      case ge =>
        exact (ev_world (z := { z with tables := (I, T.a) :: z.tables }) h₀.1.1 h₀.1.2.1 h₀.1.2.2 (ev z.runs) (ev z.tags)
          (Ev.as (keyedBy.put (P := Seated) (key := rkey) (r := fun I => maybe (streams I.1)) (f := fun I => z.tables.lookup I)
            (f' := fun J => ((I, T.a) :: z.tables).lookup J) (Ev.as (ev z.tables) fun _ => id) (fetch hI.2.1)
            (Ev.some ((ev_snd T.ok).as fun _ q => (congrArg (fun t => streams t _ _) (rid_task eI)).mpr q)) (fun _ q => rkey_inj hI.1 q)
            (by simp) fun J _ q => by simp [List.lookup_cons, beq_false_of_ne q]) fun _ => id) (ev z.committed)).as fun _ q => ⟨q, rfl⟩
      case gh => exact billed β π f nW nB tableSteps L.large.2.1 (by decide +kernel)
      case gi => omega
    case gb =>
      exact exIte (Ev.want (e := a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ ¬ a.transcript.task.attempts = 0) (r := sized 2))
        (fun _ => exMap (hk.lift _ _ _ _ _ (Ex.from (ev a.transcript.task.roundingRow) (diths_made.spec E _ _ δ _ _))) fun d => ev_snd d.ok)
        fun _ => exPure (ev_dith (ev a))
    case gc =>
      refine' exUse2 (part_of u) (((fetch z'.ok.1).two (fetch h₁)).two (ev_three (fetch h₂) (use2 (e := replied a r p x.a) (s := earlyRun β)
        ((ev a).two (fetch h₄)) ((fetch h₅).two (ev_snd x.ok)) ?ge) (fetch h₆)))
        (n := earlySteps + earlyBoxes * π + 169 * 2 ^ 38 + 700 * π + doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) y) ?gf
      case ge =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
        exact (replied_made k).spec E β π a r p _ _ _ _ _ p₀ p₁ p₂ p₃ e₁
      case gf =>
        rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, _, rfl, p₂, p₃, p₄⟩
        exact (onward_made k H W B F).spec E β π δ Q R J ideal η first _ f nW nB nF hk n _ s c _ y _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₄
          ⟨a, by rw [z'.ok.2]; exact e₀, rfl, rfl⟩ (by rw [z'.ok.2]; exact numbered_replied h₀.1.1 e₀ e₂)
    case gd =>
      generalize earlyBoxes * π = X
      exact billed β π X earlySteps (newFee (tableSteps + 2 ^ 32) z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩))
        (doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) y) L.large.2.1 (by decide +kernel),
  by
    have : Sized H H.size := ⟨le_rfl⟩
    exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
theorem halted_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E β ideal n (z : World G) c a wz wc wa, world β ideal n z wz → cnt c wc →
    earlyRun β a wa → z.runs[c]? = some a → Ev E (tuple [wz, wc, wa]) (halted z c a) (world β ideal n) g (2 ^ 14) :=
  ⟨_, fun E β ideal n z c a wz wc wa h₀ h₁ h₂ e => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₂⟩
    rw [tuple3]
    exact (ev_placed (ev z) (fetch h₁) (ev_running (x := { a with wait := none }) h₂.1.1 (fun e => by simp at e) (ev a.party) (ev a.transcript) (ev a.own)
      (ev a.log.head?) evNone (ev a.result)) (ev z.tags) ⟨a, e, rfl, rfl⟩ ((h₀.1.1.same e).again rfl rfl)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem onReply_made : Made (2 ^ 28 + 2 ^ 21 + 5 * H.size + W.size + 3 * B.size + F.size) fun g => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF →
    ∀ n (z : World G) s (c : ℕ) r p wz ws wc wr wp, n + 4 < 2 ^ 299 → ideal = true → world β ideal n z wz → state β n s ws →
    cnt c wc → common β r wr → privE p wp →
    _root_.Cost.Ex E δ J (pair (pair u (pair wz ws)) (pair wc (pair wr wp))) ((MoulinMajority.answer Task.plan (mode η first) (.reply c r p) z).run s)
                  (_root_.Cost.both (_root_.Cost.both said (world β ideal (n + 1))) (state β (n + 4))) g (earlySteps + earlyBoxes * π + 287 * 2 ^ 38 + 4220 * π +
                    drawFee (tableSteps + 2 ^ 32) (.reply c r p) z + passFee (fun t => nF t + nW + nB + (1664 * 2 ^ 38 + 3904 * π)) (.reply c r p) z) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n z s c r p wz ws wc wr wp hn hi h₀ h₁ h₂ h₃ h₄ => by
    subst hi
    have : Has _ z wz := ⟨h₀⟩; have := L.large
    have h₀' := h₀.mono (Nat.le_succ n); have h₁' := h₁.mono (Nat.le_add_right n 4)
    rw [reply_eq]
    generalize hD : drawFee (tableSteps + 2 ^ 32) (.reply c r p) z = D
    generalize hP : passFee (fun t => nF t + nW + nB + (1664 * 2 ^ 38 + 3904 * π)) (.reply c r p) z = P
    refine' exLe (exSome (ev_earlyAt (ev z.runs) (fetch h₂)) (exPure (ev_pair (ev_pair ev_quiet (fetch h₀')) (fetch h₁'))) fun a wa e ha => ?ga) ?gb
    case ga =>
      have : Has _ a wa := ⟨ha⟩
      simp only [drawFee, passFee, e, Option.elim_some] at hD hP
      rw [take_eq] at hP ⊢
      refine' exKeep (use2 (((part_of wz).two (part_of wa)).two (ev_tagsAt (ev z.tags) (ev a.transcript))) ((part_of wa).two ((fetch h₃).two (fetch h₄)))
        (s := took β (earlyKind G) a r) ?gc) fun wy hy => exSome (ev_snd hy.1) (exPure (ev_pair (ev_pair ev_quiet (fetch h₀')) (fetch h₁')))
          fun y wx ey hx => exIte (use2 ((part_of wz).two (part_of wc)) ((part_of wa).two (part_of wr)) ?gd)
            (fun _ => exPure (ev_pair (ev_pair ev_quiet ?ge) (fetch h₁'))) fun q => ?gf
      case gc =>
        rintro _ _ ⟨_, wt, rfl, ⟨_, _, rfl, rfl, rfl⟩, p₀⟩ ⟨_, _, rfl, rfl, _, _, rfl, p₁, p₂⟩
        exact (takingBy_made k _).spec E β π _ _ _ _ _ _ _ _ _ a _ r p _ _ _ _ _ ha p₁ (heeded_early ha p₂) fun l wl j q q' =>
          (spoiled_made k).spec E β π n z a l j _ _ wt wl h₀ ha p₀ q q'
      case gd =>
        rintro _ _ ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, rfl⟩
        exact (counted_made G).spec E β true n z c a r _ _ _ _ (by omega) h₀ h₂ ha h₃
      case ge =>
        exact (use3 (fetch h₀) (fetch h₂) (fetch ha) fun _ _ _ q q' q'' => (halted_made G).spec E β true n z c a _ _ _ q q' q'' e).as
          fun _ q => q.mono (Nat.le_succ n)
      case gf =>
        refine' Ex.caseSum (s := fun y' w => going β (earlyKind G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3 y' w ∧ y = .inr y') (Sum.elim _ _)
          ((ev_snd hx).as fun _ g => by cases y; exacts [g, ⟨g.1, g.2, rfl⟩]) (fun x => exPure (ev_pair (ev_pair (ev_snd x.ok) ((use3 (fetch h₀) (fetch h₂) (fetch ha)
          fun _ _ _ q q' q'' => (halted_made G).spec E β true n z c a _ _ _ q q' q'' e).as fun _ q => q.mono (Nat.le_succ n))) (fetch h₁')))
          fun x => exUse2 (part_of (pair u (pair wz ws))) (((part_of wc).two (part_of wa)).two ((part_of (pair wr wp)).two (ev_snd x.ok.1)))
            (n := earlySteps + earlyBoxes * π + 192 * 2 ^ 38 + 1740 * π + D + P) ?gg
        case gg =>
          rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, rfl, p₀⟩
          refine exLe ((goOn_made k H W B F).spec E β π δ Q R J true η first _ f nW nB nF hk n z s c a r p _ _ _ _ _ _ _ _ hn h₀ h₁ h₂ ha h₃ h₄ p₀ e
            (hy.2 (by rw [ey]; rfl)).1 q) (Nat.add_le_add (Nat.add_le_add_left (le_of_eq ?_) _) ?_)
          · rw [← hD, if_pos]
            cases e' : a.wait; exacts [by simp [takeBy, e'] at ey, rfl]
          rw [ey, x.ok.2] at hP; rw [← hP]
          cases x.a <;> simp only [doneFee] <;> omega
    case gb =>
      refine le_trans (b := earlySteps + earlyBoxes * π + 287 * 2 ^ 38 + 4220 * π + D + P) ?_ (by omega)
      rw [keyBits]; generalize earlyBoxes * π = X; skip
      exact billed β π X earlySteps D P L.large.2.1 (by decide +kernel),
  by
    have : (spoiled_made k).code.size ≤ _ := Sized.out
    exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
end MoulinMajority.Counted.Programs
