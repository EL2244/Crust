import MoulinHelped.Adaptive.Counted.Proof.Code.GameWReply
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWorld
/-! # A reply before the commit point -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup}

theorem numbered_replied [Bad] {z : World G} {c a r p x} (h : Numbered z.runs) (e : z.runs[c]? = some a) (g : ¬ Misnumbered z c a r) :
    Numbered (z.runs.set c (replied a r p x)) := by
  by_cases u : a.transcript.past = []
  · intro j b e'
    by_cases q : c = j
    · subst q
      obtain ⟨hc, rfl⟩ : c < z.runs.length ∧ replied a r p x = b := by simpa [List.getElem?_set] using e'
      simpa [replied, u] using (not_not.1 fun q => g ⟨by simp [u], q⟩).1
    · exact h j b (by rwa [List.getElem?_set_ne q] at e')
  · exact (h.same e).again rfl (by obtain ⟨y, t, q⟩ := List.exists_cons_of_ne_nil u; simp [replied, q])
variable (k : Kit G) (C : Codes)
/-- t is the charge for the draw of streams. -/
def goFee (π : ℕ) (N : Counts) (t : ℕ) : ℕ := onwardFee π N + 24 * 2 ^ 38 + 1200 * π + t + N.D
theorem goOn_made : Made (2 ^ 28 + 2 ^ 20 + 5 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N, Hooked β E δ J Y C N →
    ∀ I n (z : World G) s (c : ℕ) (a : PrepRun G) r p y wz ws wc wa wr wp wy, n + 4 < 2 ^ 299 → world β n z wz → state β n s ws →
    cnt c wc → earlyRun β a wa → common β r wr → privE p wp → going β (earlyKind G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3 y wy →
    z.runs[c]? = some a → a.transcript.past.length < 44 → ¬ Misnumbered z c a r →
    Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I → ∀ t, (¬ (z.tables.lookup I).isSome → N.T ≤ t) →
    _root_.Cost.Ex E δ J (pair (pair wz ws) (pair (pair wc wa) (pair (pair wr wp) wy))) (goOn Y I z s c a r p y)
      (_root_.Cost.both (_root_.Cost.both said (world β (n + 1))) (state β (n + 4))) g (goFee π N t) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk I n z s c a r p y wz ws wc wa wr wp wy hn h₀ h₁ h₂ h₃ h₄ h₅ h₆ e₀ e₁ e₂ eI t ht => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₃⟩
    rw [goOn, eI]
    refine' exLe (exKeep (((use2 (ev a.transcript) (fetch h₄) fun _ _ q q' => (longer_made G).spec E β a.transcript r _ _ q q' e₁).comp
      ((rid_made k).spec E β π _)).got eI) fun wI hI => exBind (r := fun z' w => world β n z' w ∧ z'.runs = z.runs) ?ga fun z' =>
        exBind (r := diths) ?gb fun x => ?gc) ?gd
    case ga =>
      have g₁ := ev_drawn (E := E) (v := pair (pair (pair wz ws) (pair (pair wc wa) (pair (pair wr wp) wy))) wI) (ev z.tables) (ev_snd hI)
      exact exIte (Ev.want (e := (z.tables.lookup I).isSome = true) (r := sized 2)) (fun _ => exPure ((ev z).as fun _ q => ⟨q, rfl⟩))
        fun e => exMap (Ex.from (ev_snd hI) fun u q => exLe (hk.tab I u q) (ht e)) fun T => (ev_world (z := { z with tables := (I, T.a) :: z.tables }) h₀.1.1 h₀.1.2.1 h₀.1.2.2
          (ev z.runs) (ev z.tags) (use3 (ev z.tables) (fetch hI) (ev_snd T.ok) ((drawPush_made k).spec E β π _ I T.a)) (ev z.committed)
          (world_flags (ev z))).as fun _ q => ⟨q, rfl⟩
    case gb =>
      exact exIte (Ev.want (e := a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ ¬ a.transcript.task.attempts = 0) (r := sized 2))
        (fun _ => exUse2 (fetch hI) (ev a.party) fun _ _ q q' => q'.1 ▸ hk.dit I a.party _ q ((rid_task eI).symm ▸ h₃.1.1)) fun _ => exPure (ev_dith (ev a))
    case gc =>
      refine' exUse2 ((fetch z'.ok.1).two (fetch h₁)) (ev_three (fetch h₂) (use2 (e := replied a r p x.a) (s := earlyRun β)
        ((ev a).two (fetch h₄)) (ev_three (fetch h₅) (ev_snd x.ok) (world_flags (ev z))) ?ge) (fetch h₆)) (n := onwardFee π N) ?gf
      case ge =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (replied_made k).spec E β π a r p _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e₁
      case gf =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (onward_made k C).spec E β π δ Q R J Y N hk I n n _ s c _ y _ _ _ _ _ (by omega) hn (fun _ q => Option.some.inj (q.symm.trans eI))
          p₀ p₁ p₂ p₃ p₄ ⟨a, by rw [z'.ok.2]; exact e₀, rfl⟩ (by rw [z'.ok.2]; exact numbered_replied h₀.1.1 e₀ e₂)
    case gd => rw [goFee]; exact billed β π (onwardFee π N) t N.D n L.large.2.1 (by decide +kernel),
  by
    have : Sized C.T C.T.size := ⟨le_rfl⟩; have : Sized C.D C.D.size := ⟨le_rfl⟩
    exact Sized.out.trans (by simp only [sizes, sizes', Codes.size]; omega)⟩
theorem session_reply {z : World G} {c a} (e : z.runs[c]? = some a) (r p) :
    Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some (Stored.session z (.reply c r p)) := by
  simp only [Stored.session, e, Option.bind_some]
  cases e' : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with
  | none => simp [Transcript.sid] at e'
  | some I => rfl
def replyFee (π : ℕ) (N : Counts) (t : ℕ) : ℕ := goFee π N t + 96 * 2 ^ 38 + 2500 * π
theorem onReply_made : Made (2 ^ 28 + 2 ^ 21 + 5 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N, Hooked β E δ J Y C N →
    ∀ n (z : World G) s (c : ℕ) r p wz ws wc wr wp, n + 4 < 2 ^ 299 → world β n z wz → state β n s ws → cnt c wc → common β r wr → privE p wp →
    ∀ t, (∀ a f, z.runs[c]? = some a → a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p = some (.inr f) → ¬ Misnumbered z c a r →
      ¬ (z.tables.lookup (Stored.session z (.reply c r p))).isSome → N.T ≤ t) →
    _root_.Cost.Ex E δ J (pair (pair wz ws) (pair wc (pair wr wp)))
      ((MoulinHelped.Adaptive.answer Task.plan (Y.mode (Stored.session z (.reply c r p))) (.reply c r (narrowed z c p)) z).run s)
      (_root_.Cost.both (_root_.Cost.both said (world β (n + 1))) (state β (n + 4))) g (replyFee π N t) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk n z s c r p wz ws wc wr wp hn h₀ h₁ h₂ h₃ h₄ t ht => by
    have : Has _ z wz := ⟨h₀⟩
    have h₀' := h₀.mono (Nat.le_succ n); have h₁' := h₁.mono (Nat.le_add_right n 4)
    rw [reply_eq]
    refine' exLe (exSome (ev_earlyAt (ev z.runs) (fetch h₂)) (exPure (ev_pair (ev_pair ev_quiet (fetch h₀')) (fetch h₁'))) fun a wa e ha => ?ga) ?gb
    case ga =>
      have : Has _ a wa := ⟨ha⟩
      have halt {v c₀ c₁ c₂ m₀ m₁ m₂} (g₀ : Ev E v z (world β n) c₀ m₀) (g₁ : Ev E v c cnt c₁ m₁) (g₂ : Ev E v a (earlyRun β) c₂ m₂) :=
        (use3 g₀ g₁ g₂ fun _ _ _ q q' q'' => (halted_made G).spec E β n z c a _ _ _ q q' q'' e).as (r' := world β (n + 1)) fun _ q => q.mono (Nat.le_succ n)
      rw [take_eq]
      refine' exKeep (use2 (((part_of wz).two (part_of wa)).two (ev_tagsAt (ev z.tags) (ev a.transcript))) ((part_of wa).two ((fetch h₃).two (fetch h₄)))
        (s := took β (earlyKind G) a r) ?gc) fun wy hy => exSome (ev_snd hy.1) (exPure (ev_pair (ev_pair ev_quiet (fetch h₀')) (fetch h₁')))
          fun y wx ey hx => exIte (use2 ((part_of wz).two (part_of wc)) ((part_of wa).two (part_of wr)) ?gd)
            (fun _ => exPure (ev_pair (ev_pair ev_quiet (halt (fetch h₀) (fetch h₂) (fetch ha))) (fetch h₁'))) fun q => ?gf
      case gc =>
        rintro _ _ ⟨_, wt, rfl, ⟨_, _, rfl, rfl, rfl⟩, p₀⟩ ⟨_, _, rfl, rfl, _, _, rfl, p₁, p₂⟩
        exact (takingBy_made k _).spec E β π _ _ _ _ _ _ _ _ _ a _ r p _ _ _ _ _ ha p₁ (heeded_early ha p₂) fun l wl j q q' =>
          (spoiled_made k).spec E β π n z a l j _ _ wt wl h₀ ha p₀ q q'
      case gd =>
        rintro _ _ ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, rfl⟩
        exact (misnumbered_made G).spec E β n z c a r _ _ _ _ (by omega) h₀ h₂ ha h₃
      case gf =>
        refine' Ex.caseSum (Sum.elim _ _) (s := fun f u => going β (earlyKind G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3 f u ∧ y = .inr f)
          ((ev_snd hx).as fun _ g => by cases y; exacts [g, ⟨g.1, g.2, rfl⟩]) (fun x => exPure (ev_pair (ev_pair (ev_snd x.ok) (halt (fetch h₀) (fetch h₂) (fetch ha))) (fetch h₁')))
          fun x => exUse2 (part_of (pair wz ws)) (((part_of wc).two (part_of wa)).two ((part_of (pair wr wp)).two (ev_snd x.ok.1))) (n := goFee π N t) ?gg
        case gg =>
          rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, rfl, p₀⟩
          exact (goOn_made k C).spec E β π δ Q R J Y N hk _ n z s c a r p _ _ _ _ _ _ _ _ hn h₀ h₁ h₂ ha h₃ h₄ p₀ e
            (hy.2 (by rw [ey]; rfl)).1 q (session_reply e r p) t (ht a _ e (by rw [take_eq, ey, x.ok.2]) q)
    case gb => rw [keyBits, replyFee]; exact billed β π (goFee π N t) n n n L.large.2.1 (by decide +kernel),
  by
    have : (spoiled_made k).code.size ≤ _ := Sized.out
    exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
end MoulinHelped.Adaptive.Code
