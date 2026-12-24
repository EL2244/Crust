import MoulinMajority.Adaptive.Counted.Proof.Code.GameEarly
import MoulinMajority.Adaptive.Counted.Proof.Code.GameEnter
import MoulinMajority.Adaptive.Counted.Proof.Code.GameLists
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWEq
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWOwn
/-! # A run passes its commit point -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
variable {G : Setup} {k : Kit G} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

theorem ev_first {x : α × γ} {r r'} (h : _root_.Cost.both r r' x w) : Ev E (pair v w) x.1 r (.comp .fst .snd) 3 := ⟨_, _, rfl, h.1, le_rfl⟩
theorem ev_second {x : α × γ} {r r'} (h : _root_.Cost.both r r' x w) : Ev E (pair v w) x.2 r' (.comp .snd .snd) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
theorem entry_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a κ o I wz wa wκ wo wI,
    world β n z wz → earlyRun β a wa → keptAt a.party o κ wκ → own a.transcript.task o wo → rid I wI → I.1 = a.transcript.task →
    (z.committed.lookup I).isSome → a.transcript.past.length ≤ 32 → a.party ∈ seats a.transcript.task.afterCommit →
    Ev E (pair (pair wz wI) (pair wa (pair wκ wo))) (entryOf z a κ o I) (entered β) c (13 * 2 ^ 38 + 2 * π) :=
  ⟨_, fun E β π _ _ n z a κ o I wz wa wκ wo wI h₀ h₁ h₂ h₃ h₄ e₀ e₁ e₂ e₄ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has _ I wI := ⟨h₄⟩
    obtain ⟨x, e₃⟩ := Option.isSome_iff_exists.1 e₁
    have h₅ : atSeats a.transcript.task arcs o.streams wo.fst := let ⟨_, _, _, e, p, _⟩ := h₃; e ▸ p
    have g₀ := ev_byRid (E := E) (v := pair (pair wz wI) (pair wa (pair wκ wo))) (f := passedAt z.committed)
      ((ev z.committed).place 2 fun _ u => u.2.2.1) (ev I)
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
      have f₇ := use2 (ev a.party) ((ev a.transcript.task.parties).two (f₅.two ((evTag 4).two evEnd))) (e := padOver a.party a.transcript.task.parties o.streams .online) (by
        rintro _ _ ⟨rfl, -⟩ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, rfl, rfl⟩
        exact (latePad_made G).spec E a.transcript.task a.party _ o.streams .online _ _ p (fun j e => mem_seats.2 (mem_union_left _ e)) p')
      have f₈ := call2 (f := (· + ·)) (addK.spec E) (call2 (f := (· + ·)) (addK.spec E) f₄
        (call2 (f := fun x y => (Pi.single x y : OutputShares)) (singleK.spec E) (ev (r := titled) Output.pad) f₇)) f₆
      exact ev_six (ev a.party) ((ev a.transcript).comp ((locked_made k).spec E β π a.transcript)) f₀ f₁ f₃ f₈ fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        ⟨⟨(after_task a.transcript).symm ▸ e₄, (after_short a.transcript).trans (max_le (by decide) e₂), h₂.2.2⟩, p₀, p₁, p₂, p₃, p₄, by simp only [entryOf, e₃]; exact p₅⟩
    case gb => simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem lookup_last {l : List (SessionId G × (Party G → OutputShares))} {I x} : ((l ++ [(I, x)]).lookup I).isSome := by
  rw [List.lookup_append]; cases l.lookup I <;> simp
def enterFee (π : ℕ) (N : Counts) : ℕ := 2 ^ 49 + 2 ^ 13 * π + N.W + N.B
def passFee (π : ℕ) (N : Counts) : ℕ := enterFee π N + 14 * 2 ^ 38 + 16 * π + N.F + N.A
theorem pass_made (k : Kit G) (C : Codes) : Made (3 * 2 ^ 26 + 2 ^ 18 + 4 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N, Hooked β E δ J Y C N →
    ∀ I i n (z : World G) s (a : PrepRun G) κ wz ws wa wp wκ wo, i < 2 ^ 299 → n + 4 < 2 ^ 299 → (∀ I' ∈ a.transcript.sid, I' = I) →
    world β i z wz → state β n s ws → earlyRun β a wa → passedBy β a κ wp → keptAt a.party (z.own a) κ wκ → own a.transcript.task (z.own a) wo →
    _root_.Cost.Ex E δ J (pair ws (pair (pair wz wp) (pair wa (pair wκ wo)))) ((z.commit (Y.mode I) a κ).run s)
      (_root_.Cost.both (_root_.Cost.both said (world β (i + 1))) (state β (n + 4))) g (passFee π N) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk I i n z s a κ wz ws wa wp wκ wo hi hn hI h₀ h₁ h₂ h₃ h₄ h₅ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ s ws := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩; have : Has _ κ wp := ⟨h₃⟩
    have e₀ : a.transcript.past.length ≤ 32 := let ⟨_, _, _, _, _, _, _, _, _, e, _, e', _⟩ := h₃; by have : _ ≤ 32 := e'; omega
    rw [pass_eq]
    refine' exLe (exSome (ev a.transcript.sid) (exPure (ev_pair (ev_pair ev_quiet ((ev z).as fun _ q => q.mono (by omega)))
      ((ev s).as fun _ q => q.mono (by omega)))) fun I' wI eI rI => exBind (r := fun z' w => world β (i + 1) z' w ∧ z'.own a = z.own a ∧
        (z'.committed.lookup I').isSome) ?ga fun y => ?gb) ?gc
    case ga =>
      obtain rfl := hI I' eI
      have : Has _ I' wI := ⟨rI⟩
      have g₁ := ev_byRid (E := E) (v := pair (pair ws (pair (pair wz wp) (pair wa (pair wκ wo)))) wI) (f := passedAt z.committed)
        ((ev z.committed).place 2 fun _ u => u.2.2.1) (ev I')
      refine' exIte ((Ev.want (e := (passedAt z.committed I').isSome = true) (r := sized 2)).test (by simp [passedAt]))
        (fun e => exPure ((ev z).as fun _ q => ⟨q.mono (by omega), rfl, e⟩)) fun e => exMap (exUse2 (ev z) (ev_three (ev a) (ev κ) (ev I'))
          (by rintro _ _ p ⟨_, _, _, rfl, p₀, p₁, p₂⟩; exact hk.first i hi I' z a κ _ _ _ _ p p₀ p₁ p₂ eI)) fun x => ?gd
      case gd =>
        exact (ev_world (z := { z with committed := z.committed ++ [(I', x.a)] }) h₀.1.1 (h₀.1.2.1.trans (by omega))
          (by simpa using h₀.1.2.2) (ev z.runs) (ev z.tags) (ev z.tables) (use3 (ev z.committed) (ev I') (ev_snd x.ok) fun _ _ _ p p' p'' =>
            (passPush_made k).spec E β π _ _ _ _ _ _ p p' ((rid_task eI).symm ▸ p'') (Option.not_isSome_iff_eq_none.1 e) (by have := h₀.1.2.2; omega))
          (world_flags (ev z))).as fun _ q => ⟨q, rfl, lookup_last⟩
    case gb =>
      obtain rfl := hI I' eI
      have : Has _ I' wI := ⟨rI⟩; have : Has _ y.a y.w := ⟨y.ok.1⟩
      rw [y.ok.2.1]
      refine' exBind (exUse3 (ev I') (use2 (e := entryOf y.a a κ (z.own a) I') (s := entered β) ((ev y.a).two (ev I'))
        (part_of (pair wa (pair wκ wo))) ?ge) (world_flags (ev z)) fun _ _ _ p p' p'' => hk.add I' _ _ _ _ p p' p'' ((rid_task eI).symm ▸ h₂.1.1))
        fun e => exMap (exUse2 (n := enterFee π N) (ev_snd e.ok) (ev s) fun _ _ p p' =>
          (enter_made k C).spec E β π δ Q R J Y N hk n _ s _ _ hn p p') fun x => ev_pair (ev_pair (ev_first x.ok) (fetch y.ok.1)) (ev_second x.ok)
      case ge =>
        rintro _ _ ⟨_, _, rfl, p, p'⟩ rfl
        exact (entry_made k).spec E β π _ y.a a κ _ I' _ _ _ _ _ p h₂ h₄ h₅ p' (rid_task eI) y.ok.2.2 e₀ (h₃.seat h₂.1.1)
    case gc => rw [passFee]; exact billed β π (enterFee π N) N.F N.A n L.large.2.1 (by decide +kernel),
  by
    have : Sized C.F C.F.size := ⟨le_rfl⟩; have : Sized C.A C.A.size := ⟨le_rfl⟩
    exact Sized.out.trans (by simp only [sizes, sizes', Codes.size]; omega)⟩
end MoulinMajority.Adaptive.Code
