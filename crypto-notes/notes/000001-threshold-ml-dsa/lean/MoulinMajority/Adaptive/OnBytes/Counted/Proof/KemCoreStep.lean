import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreLate
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreReply
/-! # One code for all moves of the real steps -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
open OnBytes.Code (bareCall bareReply Beneath.isOra)
open Stored (map_set grown_serve leaves_any)
variable {G : Setup} {s s' s'' : State G}

/-! ## No move drops a run or a share -/
def Later (s s' : State G) : Prop := (s.runs.map (·.party)).Sublist (s'.runs.map (·.party)) ∧ (s.stored.map (·.1)).Sublist (s'.stored.map (·.1))
theorem Later.refl (s : State G) : Later s s := ⟨.refl _, .refl _⟩
theorem Later.trans (h : Later s s') (h' : Later s' s'') : Later s s'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem Later.set {c a b t} (h : s.runs[c]? = some a) (e : b.party = a.party) : Later s { s with runs := s.runs.set c b, tags := t } :=
  ⟨(map_set (f := (·.party)) h e).symm ▸ .refl _, .refl _⟩
theorem later_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Leaves (fun r => Later s r.2) (State.settle hooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨(List.ext_getElem? fun i => ?_ : _ = s.runs.map (·.party)).symm ▸ .refl _, .refl _⟩
    simp only [List.getElem?_map, List.getElem?_modify]
    cases s.runs[i]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
    split <;> rfl
  | fail => exact .refl s
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact .refl s
    | some a => exact .set ha (congrArg (fun o => (o.getD a).party) ha)
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact .refl s
    | some a => exact (grown_serve a x).bind fun r h => (ih _ _).mono fun _ g =>
        Later.trans ⟨h.1 ▸ List.sublist_append_left .., h.2.1.sublist.map _⟩ g
section
variable [Bad]
theorem later_reply {c a} (h : s.runs[c]? = some a) (r) : ∀ y, Leaves (fun z => Later s z.2) (onReply aids.η c r a s y)
  | .inl _ => .set h rfl | .inr _ => (later_settle ..).mono fun _ g => .trans (by exact .set h rfl) g
def Early (z z' : World G) : Prop := z'.tables = z.tables ∧ (z.runs.map (·.party)).Sublist (z'.runs.map (·.party))
theorem Early.set {z : World G} {c b t l} (h : ∃ a ∈ z.runs[c]?, b.party = a.party) : Early z { z with runs := z.runs.set c b, tags := t, committed := l } :=
  let ⟨_, h, e⟩ := h; ⟨rfl, (map_set (f := (·.party)) h e).symm ▸ .refl _⟩
theorem early_settle (x) {z : World G} {c a} (p) (s) (h : ∃ a₀ ∈ z.runs[c]?, a.party = a₀.party) :
    Leaves (fun r => Early z r.1.2 ∧ Later s r.2) ((z.settle (real x) c a p).run s) := by
  cases p with
  | ask y => exact y.elim
  | send | fail => exact ⟨.set h, .refl s⟩
  | done κ =>
    rw [World.settle, commit_eq]
    cases a.transcript.sid; · exact ⟨.set h, .refl s⟩
    refine .map _ (Leaves.mono (P := fun r => Later s r.2) ?_ fun _ g => ⟨.set h, g⟩)
    simp only [State.enter]
    split <;> exact (leaves_any _).bind fun _ _ => (later_settle ..).mono fun _ g => .trans (by exact ⟨by simp, .refl _⟩) g
end
/-- The calls other than a fall and a reply of the ideal game. -/
def Plain : OnBytes.StepCall G → Prop | .fall _ | .move (.reply ..) => False | _ => True
def Kept (z z' : Stand G) : Prop := z'.falls = z.falls ∧ z'.w.tables = z.w.tables ∧ (owners z).Sublist (owners z')
section
variable [Fair G] (z : Stand G) {ρ : Type}
abbrev early (r : (ρ × World G) × State G) : ρ × Stand G := (r.1.1, { z with w := r.1.2, s := r.2 })
abbrev late (r : ρ × State G) : ρ × Stand G := (r.1, { z with s := r.2 })
theorem abort_at (c) : OnBytes.StepCall.answer (.move (.abort c)) z = letI := Bad.of z.fallen
    early z <$> (Adaptive.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.abort c) z.w).run z.s := Functor.map_map ..
theorem reply_at (c r p d x) : OnBytes.StepCall.answer (.reply c r p d x) z = letI := Bad.of z.fallen; early z <$> replying c r p d x z.w z.s := by
  rw [OnBytes.StepCall.answer, @reply_eq G _ (Bad.of z.fallen)]; exact Functor.map_map ..
theorem next_at (c r p) : OnBytes.StepCall.answer (.move (.online (.next c r p))) z = letI := Bad.of z.fallen
    late z <$> State.answer aids.η (.next c r p) z.s := by
  rw [← @next_hooks G (Bad.of z.fallen)]; exact (Functor.map_map ..).trans (bind_bind _ _ _)
theorem kept_answer (x : OnBytes.StepCall G) (h : Plain x) :
    Leaves (fun r => Kept z r.2) (x.answer z) := by
  let _ := Bad.of z.fallen
  have key {w s o} (e : Early z.w w) (l : Later z.s s) : Kept z { z with w := w, s := s, opened := o } := ⟨rfl, e.1, (e.2.append l.1).append l.2⟩
  have same : Early z.w z.w := ⟨rfl, .refl _⟩
  match x, h with
  | .move .look, _ | .move (.online .look), _ => exact key same (.refl _)
  | .move (.online (.ora y)), _ => exact fun _ => key same (.refl _)
  | .move (.start j t), _ =>
    refine .map _ ?_
    rw [start_eq]
    split_ifs; swap; · exact key same (.refl _)
    exact (early_settle _ _ _ ⟨fresh0 j t, by simp, rfl⟩).mono fun _ g => key ⟨g.1.1, .trans (by simp) g.1.2⟩ g.2
  | .move (.abort c), _ =>
    rw [abort_at]
    refine .map _ (Eq.mpr (congrArg _ (stop_eq aids (.keygen 0, fun _ => none, 0) z.w z.s c)) ?_)
    cases e : z.w.runs[c]?
    exacts [key same (.refl _), key (.set ⟨_, e, by rfl⟩) (.refl _)]
  | .reply c r p d v, _ =>
    rw [reply_at, replying]
    refine .map _ ?_
    cases e : z.w.runs[c]?; · exact key same (.refl _)
    simp only [Option.elim_some]
    rcases takeBy _ _ r p with _ | _ | _
    exacts [key (.set ⟨_, e, by rfl⟩) (.refl _), key (.set ⟨_, e, by rfl⟩) (.refl _), (early_settle _ _ _ ⟨_, e, by rfl⟩).mono fun _ g => key g.1 g.2]
  | .next c r p, _ =>
    rw [OnBytes.StepCall.answer, late_eq]
    refine .map _ ?_
    cases e : z.s.runs[c]?; · exact key same (.refl _)
    simp only [Option.elim_some]
    cases takeBy _ _ r p
    exacts [key same (.refl _), (later_reply e r _).mono fun _ g => key same g]
  | .move (.online (.next c r p)), _ =>
    rw [next_at, next_eq]
    refine .map _ ?_
    cases e : z.s.runs[c]?; · exact key same (.refl _)
    simp only [Option.elim_some]
    cases takeBy _ _ r p
    exacts [key same (.refl _), (later_reply e r _).mono fun _ g => key same g]
  | .move (.online (.sign c ts msg)), _ =>
    refine .map _ ?_
    rw [open_hooks, open_eq]
    cases e : z.s.runs[c]?; · exact key same (.refl _)
    simp only [Option.elim_some]
    cases Option.join _; · exact key same (.refl _)
    simp only [Option.elim_some]
    split_ifs; swap; · exact key same (.refl _)
    exact .map _ ((later_settle ..).mono fun _ g => key same (.trans (by exact ⟨by simp [opened, map_set (f := (·.party)) e, ← List.map_set], .refl _⟩) g))
end

/-! ## The code -/
section
variable [Fair G] {E : Library} {β n m : ℕ} {δ} {J : Port Ora Ora.Ans} {z : Stand G} {ρ γ : Type} {r : Rep ρ} {y t : Val} {c d : Code} (hz : bared β n z t)
include hz
abbrev earlyCode (c : Code) : Code := .comp (.pair (.comp .fst (.comp .fst .snd))
  (three (.comp .snd (.comp .fst .snd)) (.comp .snd .snd) (.comp (placeCode 2) (.comp .snd .fst)))) (.pair .id c)
theorem ex_early {p} (h : Cost.Ex E δ J (pair y t) p (Cost.both (Cost.both r (ground β (n + 4))) (@state G β (Bad.of z.fallen) (n + 4))) c m) :
    Cost.Ex E δ J (pair y t) (early z <$> p) (Cost.both r (bared β (n + 4))) (earlyCode c) (m + 40) :=
  exLe (exMap h fun u => ⟨_, _, rfl, ⟨u.ok.1.1, u.ok.1.2, u.ok.2, hz.2.2⟩, le_rfl⟩) (by simp only [Nat.size_zero]; omega)
abbrev lateCode (c d : Code) : Code := .comp (.pair (.comp d (.comp .fst .snd))
  (three (.comp (placeCode 0) (.comp .snd .fst)) (.comp .snd .snd) (.comp (placeCode 2) (.comp .snd .fst)))) (.pair .id c)
theorem ex_late {p} {r' : Rep γ} {g : γ → ρ} {o : γ × State G → _} (h : Cost.Ex E δ J (pair y t) p (Cost.both r' (@state G β (Bad.of z.fallen) (n + 4))) c m)
    (e : ∀ a u, r' a u → Ev E u (g a) r d 1) : Cost.Ex E δ J (pair y t) ((fun x => (g x.1, { z with s := x.2, opened := o x })) <$> p)
      (Cost.both r (bared β (n + 4))) (lateCode c d) (m + 40) :=
  exLe (exMap h fun u => ev_pair ((ev_first u.ok).comp (e _))
    ⟨_, _, rfl, ⟨hz.1.mono (Nat.le_add_right n 4), u.ok.2, hz.2.2⟩, le_rfl⟩) (by simp only [Nat.size_zero]; omega)
end
theorem ex_tag {E δ y t c n m cs} {α : Type} {J : Port Ora Ora.Ans} {p : X α} {r} (i : ℕ) (h : y.fst = num i) (e : cs[i]? = some c)
    (H : Cost.Ex E δ J (pair y t) p r c n) (l : n + 2 ^ 8 ≤ m) (lt : i < 10 := by decide) : Cost.Ex E δ J (pair y t) p r (Cost.pick (.comp .fst .fst) cs 0) m := by
  have := Nat.mul_le_mul (show i + 1 ≤ 10 by omega) (show 3 + 3 * i.size + 6 ≤ 21 by have := Nat.size_le.2 (show i < 2 ^ 4 by omega); omega)
  exact exLe (Ex.pick (k := i) (m := 3) (by rw [← h]; rfl) e H) (by omega)
variable (k : Kit G)
abbrev both₂ : Code := .pair (.comp (placeCode 0) .snd) (.comp (placeCode 1) .snd)
abbrev arg (i : ℕ) : Code := .comp (placeCode i) .fst
abbrev rest : Code := .pair (.comp .snd .fst) (.comp (placeCode 1) .snd)
def stepFee (β π o : ℕ) : ℕ := 2 ^ 51 + 2 ^ 16 * π + 2 ^ 11 * (counts β o).f
def looks : OnBytes.StepCall G → Bool | .move .look | .move (.online .look) => true | _ => false
theorem step_made : Made (2 ^ 31) fun g => ∀ E β π [Lends E G k β π] δ o b n (z : Stand G) x y t, n + 4 < 2 ^ 299 → z.w.tables = [] → bared β n z t →
    bareCall β false x y → ¬ Beneath.isOra (.inl x) → Plain x → Cost.Ex E δ (oraPort β o) (pair y t) (x.answer z)
      (Cost.both (bareReply b false x) (bared β (n + if looks x then 0 else 4))) g (if looks x then 2 ^ 15 else stepFee β π o) :=
  ⟨Cost.pick (.comp .fst .fst) [.id, earlyCode (.comp (start_made k).code (.pair both₂ (.pair (arg 1) (arg 2)))), .id,
      earlyCode (.comp (abort_made k).code (.pair both₂ (.comp .snd .fst))), .pair (.comp (placeCode 0) (.comp .fst (.comp (placeCode 0) .snd))) .snd,
      .pair (.comp (Acts.watch_made G).code (five (five (.num 0) (.num 0) (.num 0) (.comp .snd (.comp (placeCode 0) .snd))
        (.comp (placeCode 5) (.comp (placeCode 1) .snd))) (.comp (placeCode 1) .snd) (.comp (placeCode 2) .snd) (.num 0) (.num 0))) .snd,
      lateCode (.comp (next_made k codes).code rest) .id, lateCode (.comp (open_made k codes).code rest) .fst,
      earlyCode (.comp (reply_made k).code (.pair (.pair both₂ (arg 5)) (.pair (.pair (arg 1) (arg 4)) (.pair (arg 2) (arg 3))))),
      lateCode (.comp (late_made k).code rest) .id] 0, fun E β π L δ o b n z x y t hn e hz h h₀ h₁ => by
    let _ := Bad.of z.fallen
    have five : (counts β o).B = 5 := rfl
    match x, h, h₀, h₁ with
    | .move (.start j u), ⟨⟨a, q, p⟩, _⟩, _, _ =>
      subst q
      refine ex_tag 1 rfl rfl (ex_early hz (((start_made k).spec E β π δ o n z.w z.s j u _ _ a hn e hz.1 hz.2.1 p).after rfl)) ?_
      change _ ≤ stepFee β π o; simp only [stepFee, onwardFee]; omega
    | .move (.abort c), ⟨⟨q, p⟩, _⟩, _, _ =>
      rw [abort_at]
      refine ex_tag 3 q rfl (ex_early hz (((abort_made k).spec E β π δ o n z.w z.s c _ _ _ hz.1 hz.2.1 p).after rfl)) ?_
      change _ ≤ stepFee β π o; simp only [stepFee]; omega
    | .move .look, ⟨q, _⟩, _, _ =>
      obtain rfl : y = _ := q
      have g := ev_pair (x := (z.w.tags, z.w.runs.length)) (r := fun y : List (Tag G) × ℕ => cnt y.2)
        (((ev_runs ((Fall.ev_part (E := E) (v := tuple [num 4]) 0).holds hz.1)).cnt (by omega)).as fun _ => id) (ev_snd hz)
      exact ex_tag 4 rfl rfl (exPure g) (show _ ≤ 2 ^ 15 by decide)
    | .move (.online .look), ⟨q, _⟩, _, _ =>
      obtain rfl : y = _ := q
      have S := (Fall.ev_part (E := E) (v := tuple [num 5]) 1).holds hz.2.1
      have g := ev_pair (x := (z.s.tags, z.s.runs.map lastStep, z.s.stored.map fun y => (y.1, y.2.1))) (r := fun y : List (Tag G) × _ => OnBytes.Code.looked y.2)
        (((ev_stand (z := { z with w := strip z.w.committed, opened := [] }) (ev_strip (ev_passes ((Fall.ev_part 0).holds hz.1)) (state_flags S) hz.1.2.2.2) S
          ((Fall.ev_part 2).holds hz.2.2) (evEnd.as fun _ q => many_nil.2 q)).comp fun _ q => (Acts.watch_made G).spec E β n _ _ (by omega) q).as fun _ => id)
        (ev_snd hz)
      exact ex_tag 5 rfl rfl (exPure g) (show _ ≤ 2 ^ 15 by decide)
    | .move (.online (.next c r p)), ⟨⟨a, a', d, q, p₀, p₁, p₂⟩, _⟩, _, _ =>
      subst q; rw [next_at]
      refine ex_tag 6 rfl rfl (ex_late hz (g := id) (o := fun _ => z.opened)
        (((next_made k codes).spec E β π δ _ _ _ aids _ hooked n c r p z.s a a' d _ hn p₀ p₁ p₂ hz.2.1).after rfl) fun _ _ => ev_id) ?_
      change _ ≤ stepFee β π o; simp only [stepFee]; omega
    | .move (.online (.sign c ts msg)), ⟨⟨a, a', d, q, p₀, p₁, p₂⟩, _⟩, _, _ =>
      subst q
      refine ex_tag 7 rfl rfl (ex_late hz (g := Prod.fst) (r' := fun x w => OnBytes.Code.waved ts x.1 w.fst) (exAs _ (open_hooks ..)
        (((ex_leaves ((open_made k codes).spec E β π δ _ _ _ aids _ hooked n c ts msg z.s a a' d _ hn p₀ p₁.1 p₂ hz.2.1) (open_waved hz.2.1 c ts msg)).mono
          (fun _ _ q => ⟨q.2 _ q.1.1.1, q.1.2⟩) le_rfl).after rfl)) fun _ _ q => ⟨_, _, rfl, by exact q, le_rfl⟩) ?_
      change _ ≤ stepFee β π o; simp only [stepFee]; omega
    | .reply c r p d v, ⟨a, a', u, g, i, q, p₀, p₁, p₂, p₃, _⟩, _, _ =>
      subst q; rw [reply_at]
      refine ex_tag 8 rfl rfl (ex_early hz (((reply_made k).spec E β π δ o n z.w z.s c r p d v _ _ a a' u g i hn e hz.1 hz.2.1
        p₀ p₁ p₂ (p₃ rfl).1 (p₃ rfl).2).after rfl)) ?_
      change _ ≤ stepFee β π o; simp only [stepFee, onwardFee]; omega
    | .next c r p, ⟨a, a', d, q, p₀, p₁, p₂⟩, _, _ =>
      subst q
      refine ex_tag 9 rfl rfl (ex_late hz (g := id) (o := fun _ => z.opened)
        (((late_made k).spec E β π δ o n c r p z.s a a' d _ hn p₀ p₁ p₂ hz.2.1).after rfl) fun _ _ => ev_id) ?_
      change _ ≤ stepFee β π o; simp only [stepFee]; omega,
  have := sized_by (next_made k codes); have := sized_by (open_made k codes); Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Bare
