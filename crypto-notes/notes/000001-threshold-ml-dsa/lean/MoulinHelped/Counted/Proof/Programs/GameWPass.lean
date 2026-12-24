import MoulinHelped.Counted.Proof.Programs.GameEarly
import MoulinHelped.Counted.Proof.Programs.GameEnter
import MoulinHelped.Counted.Proof.Programs.GameWOwn
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Counted.Programs.Game MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
variable {G : Setup} {k : Kit G} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

def entryOf (z : World G) (a : PrepRun G) (κ : PrepResult G) (o : PartyState G) (I : SessionId G) : Entry G :=
  let no := (z.committed.map (·.1)).idxOf I
  ⟨a.party, a.transcript.afterCommit, no, makes (z.committed.take no), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) o.streams .online) + (z.committed.lookup I).getD 0 a.party⟩
def noted (first : Prog Q R (Party G → OutputShares)) (z : World G) (I : SessionId G) : Prog Q R (World G) :=
  if (z.committed.lookup I).isSome then pure z else (fun x => { z with committed := z.committed ++ [(I, x)] }) <$> first
variable (η : Hooks G (Prog Q R)) (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares))
theorem pass_eq (z : World G) (a κ s) : (z.commit (mode η first) a κ).run s = a.transcript.sid.elim (pure ((.quiet, z), s)) fun I =>
    noted (first z a κ) z I >>= fun z' => (fun y => ((y.1, z'), y.2)) <$> State.enter η (entryOf z' a κ (z'.own a) I) s := by
  unfold World.commit noted
  cases a.transcript.sid with
  | none => rfl
  | some I =>
    simp only [Option.elim]
    split_ifs
    · rfl
    · refine Eq.trans ?_ (bind_bind _ _ _).symm
      exact (bind_bind _ _ _).trans (bind_bind _ _ _)
omit η first in
theorem side_sub {t : Task G} {i j : Party G} (e : j ∈ t.padSet i) : j ∈ seats t := by
  unfold Task.padSet at e; split_ifs at e
  exacts [mem_seats.2 (mem_union_right _ e), mem_seats.2 (mem_union_left _ (holders_sub t e))]
theorem entry_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] ideal n (z : World G) a κ o I wz wa wκ wo wI,
    world β ideal n z wz → earlyRun β a wa → keptAt a.party o κ wκ → own a.transcript.task o wo → rid I wI → I.1 = a.transcript.task →
    (z.committed.lookup I).isSome → a.transcript.past.length ≤ 31 → a.party ∈ seats a.transcript.task.afterCommit →
    Ev E (pair (pair wz wI) (pair wa (pair wκ wo))) (entryOf z a κ o I) (entered β) c (13 * 2 ^ 38 + 268 * π) :=
  ⟨_, fun E β π _ ideal n z a κ o I wz wa wκ wo wI h₀ h₁ h₂ h₃ h₄ e₀ e₁ e₂ e₄ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has _ I wI := ⟨h₄⟩
    obtain ⟨x, e₃⟩ := Option.isSome_iff_exists.1 e₁
    have h₅ : atSeats a.transcript.task arcs o.streams wo.fst := let ⟨_, _, _, e, p, _⟩ := h₃; e ▸ p
    have g₀ := ev_byRid (E := E) (v := pair (pair wz wI) (pair wa (pair wκ wo))) (f := passedAt z.committed)
      ((ev z.committed).place 2 fun _ u => u.2.2) (ev I)
    rw [passedAt, e₃] at g₀
    refine' ((g₀.comp (c' := .snd) (m' := 1) (r' := _root_.Cost.both cnt (_root_.Cost.both cnt (atSeats I.1 keep))) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩).keep
      fun wy hy => ?ga).le ?gb
    case ga =>
      have f₀ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) _ cnt (.comp .fst .snd) 3 := ⟨_, _, rfl, hy.1, le_rfl⟩
      have f₁ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) _ cnt (.comp (.comp .fst .snd) .snd) 5 :=
        ⟨_, _, rfl, hy.2.1, le_rfl⟩
      have f₂ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) x (atSeats I.1 keep) (.comp (.comp .snd .snd) .snd) 5 :=
        ⟨_, _, rfl, hy.2.2, le_rfl⟩
      have f₃ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) κ.revealed (table (maybe vecP))
          (.comp (.comp .fst .fst) (.comp (.comp .snd .snd) .fst)) 9 := ⟨_, _, rfl, h₂.1, le_rfl⟩
      have f₄ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) (κ.out a.party o) keep
          (.comp (.comp .snd .fst) (.comp (.comp .snd .snd) .fst)) 9 := ⟨_, _, rfl, h₂.2.1, le_rfl⟩
      have f₅ : Ev E (pair (pair (pair wz wI) (pair wa (pair wκ wo))) wy) o.streams (atSeats a.transcript.task arcs)
          (.comp (.comp .fst .snd) (.comp (.comp .snd .snd) .fst)) 9 := ⟨_, _, rfl, h₅, le_rfl⟩
      have f₆ := atSeats.get f₂ (ev a.party) (e₀ ▸ h₁.1.1)
      have f₇ := use2 (ev a.party) ((evIte (ev (a.party ∈ a.transcript.task.receivers)) (fun _ => ev a.transcript.task.receivers) fun _ => ev a.transcript.task.holders).two (f₅.two ((evTag 4).two evEnd))) (e := padOver a.party (a.transcript.task.padSet a.party) o.streams .online) (by
        rintro _ _ ⟨rfl, -⟩ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, rfl, rfl⟩
        exact (latePad_made G).spec E a.transcript.task a.party _ o.streams .online _ _ p (fun j e => side_sub e) p')
      have f₈ := call2 (f := (· + ·)) (addK.spec E) (call2 (f := (· + ·)) (addK.spec E) f₄
        (call2 (f := fun x y => (Pi.single x y : OutputShares)) (singleK.spec E) (ev (r := titled) Output.pad) f₇)) f₆
      exact ev_six (ev a.party) ((ev a.transcript).comp ((locked_made k).spec E β π a.transcript)) f₀ f₁ f₃ f₈ fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        ⟨⟨(after_task a.transcript).symm ▸ e₄, (after_short a.transcript).trans (max_le (by decide) e₂), h₂.2.2⟩, p₀, p₁, p₂, p₃, p₄, by simp only [entryOf, e₃]; exact p₅⟩
    case gb => simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem lookup_last {l : List (SessionId G × (Party G → OutputShares))} {I x} : ((l ++ [(I, x)]).lookup I).isSome := by
  rw [List.lookup_append]; cases l.lookup I <;> simp
theorem pass_made (k : Kit G) (H W B F : Code) : Made (3 * 2 ^ 26 + 2 ^ 18 + 3 * H.size + W.size + 3 * B.size + F.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ i n (z : World G) s (a : PrepRun G) κ wz ws wa wp wκ wo, i < 2 ^ 299 → n + 4 < 2 ^ 299 →
    world β ideal i z wz → state β n s ws → earlyRun β a wa → passedBy β a κ wp → keptAt a.party (z.own a) κ wκ → own a.transcript.task (z.own a) wo →
    _root_.Cost.Ex E δ J (pair (pair u ws) (pair (pair wz wp) (pair wa (pair wκ wo)))) ((z.commit (mode η first) a κ).run s)
                  (_root_.Cost.both (_root_.Cost.both said (world β ideal (i + 1))) (state β (n + 4))) g (3024 * 2 ^ 38 + 6988 * π + nW + nB + nF a.transcript.task) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk i n z s a κ wz ws wa wp wκ wo hi hn h₀ h₁ h₂ h₃ h₄ h₅ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ s ws := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩; have : Has _ κ wp := ⟨h₃⟩
    have e₀ : a.transcript.past.length ≤ 31 := let ⟨_, _, _, _, _, _, _, _, _, e, _, e', _⟩ := h₃; by have : _ ≤ 31 := e'; omega
    have g₀ : Ev E (pair (pair u ws) (pair (pair wz wp) (pair wa (pair wκ wo)))) a.transcript.sid (maybe fun I w => rid I w ∧ I.1 = a.transcript.task) _ _ :=
      (ev a.transcript.sid).as fun w u => by
        cases e : a.transcript.sid <;> rw [e] at u
        exacts [u, ⟨u.1, u.2, rid_task e⟩]
    rw [pass_eq]
    refine' exLe (Ex.caseOption (fun o => o.elim _ _) g₀ (exPure (ev_pair (ev_pair ev_quiet ((ev z).as fun _ q => q.mono (by omega)))
      ((ev s).as fun _ q => q.mono (by omega)))) fun I => exBind (r := fun z' w => world β ideal (i + 1) z' w ∧ z'.own a = z.own a ∧
        (z'.committed.lookup I.a).isSome) ?ga fun y => ?gb) ?gc
    case ga =>
      have : Has _ I.a I.w := ⟨I.ok.1⟩
      have g₁ := ev_byRid (E := E) (v := pair (pair (pair u ws) (pair (pair wz wp) (pair wa (pair wκ wo)))) I.w) (f := passedAt z.committed)
        ((ev z.committed).place 2 fun _ u => u.2.2) (ev I.a)
      refine' exIte ((Ev.want (e := (passedAt z.committed I.a).isSome = true) (r := sized 2)).test (by simp [passedAt]))
        (fun e => exPure ((ev z).as fun _ q => ⟨q.mono (by omega), rfl, e⟩)) fun e => exMap (exUse3 (ev z) (ev a) (ev κ)
          (hk.first i hi z a κ)) fun x => ?gd
      case gd =>
        exact (ev_world (z := { z with committed := z.committed ++ [(I.a, x.a)] }) h₀.1.1 (h₀.1.2.1.trans (by omega))
          (by simpa using h₀.1.2.2) (ev z.runs) (ev z.tags) (ev z.tables) (use3 (ev z.committed) (ev I.a) (ev_snd x.ok) fun _ _ _ p p' p'' =>
            (passPush_made G).spec E _ _ _ _ _ _ p p' (I.ok.2.symm ▸ p'') (Option.not_isSome_iff_eq_none.1 e) (by have := h₀.1.2.2; omega))).as
          fun _ q => ⟨q, rfl, lookup_last⟩
    case gb =>
      have : Has _ I.a I.w := ⟨I.ok.1⟩; have : Has _ y.a y.w := ⟨y.ok.1⟩
      rw [y.ok.2.1]
      refine' exMap (exUse2 (part_of u) ((use2 (e := entryOf y.a a κ (z.own a) I.a) (s := entered β) ((ev y.a).two (ev I.a))
        (part_of (pair wa (pair wκ wo))) ?ge).two (ev s)) ?gf) fun x => ?gg
      case ge =>
        rintro _ _ ⟨_, _, rfl, p, p'⟩ rfl
        exact (entry_made k).spec E β π ideal _ y.a a κ _ I.a _ _ _ _ _ p h₂ h₄ h₅ p' I.ok.2 y.ok.2.2 e₀ (h₃.seat h₂.1.1)
      case gf =>
        rintro _ _ rfl ⟨_, _, rfl, p, p'⟩
        exact (enter_made k H W B F).spec E β π δ Q R J ideal η first _ f nW nB nF hk n _ s _ _ hn p p'
      case gg =>
        exact ev_pair (ev_pair ((ev_snd x.ok).comp (c' := .fst) fun _ q => ⟨_, 1, rfl, q.1, le_rfl⟩) (fetch y.ok.1))
          ((ev_snd x.ok).comp (c' := .snd) fun _ q => ⟨_, 1, rfl, q.2, le_rfl⟩)
    case gc => exact billed β π f nB nW (nF a.transcript.task) L.large.2.1 (by decide +kernel),
  by
    have : Sized F F.size := ⟨le_rfl⟩
    exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
end MoulinHelped.Counted.Programs
