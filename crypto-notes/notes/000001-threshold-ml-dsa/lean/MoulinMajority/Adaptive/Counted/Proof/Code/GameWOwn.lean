-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.GameWOwn`.
import MoulinMajority.Adaptive.Counted.Proof.Code.GameRun
import MoulinMajority.Adaptive.Counted.Proof.Code.SafeBase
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
open MoulinMajority.Adaptive.Code.Game
variable {G : Setup} {k : Kit G} {α γ : Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

class Inside (v u : Val) (c : outParam Code) (n : outParam ℕ) : Prop where out : ∀ E, Ev E v () (same u) c n
instance {u u' : Val} [h : Inside w u c n] : Inside (pair u' w) u (.comp c .snd) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := same w) ⟨w, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
instance {u u' : Val} [h : Inside w u c n] : Inside (pair w u') u (.comp c .fst) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := same w) ⟨w, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
instance : Inside v v .id 1 := ⟨fun _ => ⟨v, 1, rfl, rfl, le_rfl⟩⟩
theorem fetch {x : α} {r : _root_.Cost.Rep α} {u : Val} (h : r x u) [i : Inside v u c n] : Ev E v x r c n := (i.out E).as fun _ e => (show _ = u from e) ▸ h
theorem part_of (u : Val) [i : Inside v u c n] : Ev E v () (same u) c n := i.out E
def seatOf (t : Task G) : _root_.Cost.Rep (Party G) := fun j w => seat j w ∧ j ∈ seats t
def laidAt (t : Task G) (s : ℕ) (r : _root_.Cost.Rep γ) : _root_.Cost.Rep (Party G → γ) := fun f w => atSeats t r f w ∧
  (∀ j ∉ seats t, w.get (code j).path = num 0) ∧ ((∀ y u, r y u → u.size ≤ s) → w.size ≤ 256 * (1028 + s) + 1)
theorem ev_laidAt {t : Task G} {f : Party G → γ} {r : _root_.Cost.Rep γ} (h : Ev E v (seats t) (many seat 256) c m)
    (h' : ∀ z : Held (seatOf t), Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v f (laidAt t s r) (walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c')))) (m + 256 * (m' + 560) + 17) :=
  (Ev.walk (r := seatOf t) (m'' := 3 + (1 + (5 + m' + 1) + 1) + 1 + 514 + 1) (fun d u => (∀ j ∈ d, r (f j) (u.get (code j).path)) ∧
      (∀ j ∉ d, u.get (code j).path = num 0) ∧ ((∀ y u, r y u → u.size ≤ s) → u.size ≤ d.length * (1028 + s) + 1))
    (h.as fun _ q => many_in q fun _ e => e) evEnd (fun _ e => by subst e; simp [get_zero, Val.size])
    (fun d y _ _ u t q g => (Ev.soFar (s := same t) (e := ()) rfl).op .put ((ev_snd q.1).two (h' ⟨y, u, q⟩).atCell) (by
      rintro t₁ _ (e₀ : t₁ = t) ⟨_, x, rfl, ⟨rfl, p⟩, p'⟩; rw [e₀]; change (code y).size ≤ 257 at p
      refine ⟨⟨fun j e => ?_, fun j e => ?_, fun e => ?_⟩, Nat.mul_le_mul_left 2 p⟩
      · show r _ ((Val.put t (code y).path x).get _); rw [get_put]; split_ifs with e'
        · rw [Inj.out e']; exact p'
        · exact g.1 j ((List.mem_append.1 e).resolve_right fun e'' => e' (by rw [List.mem_singleton.1 e'']))
      · show (Val.put t (code y).path x).get _ = _
        rw [get_put, if_neg fun e' => e (by simp [Inj.out e'])]; exact g.2.1 j fun e' => e (by simp [e'])
      · have := size_put x (code y).path t; have := length_path (code y); have := g.2.2 e; have := e _ _ p'
        show (Val.put t (code y).path x).size ≤ _; rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega))
    fun _ g => ⟨g.1, g.2.1, fun e => (g.2.2 e).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long))⟩).le (by simp only [sizes]; omega)
theorem arc_zero : arc 0 (num 0) := ⟨fun _ => (get_zero _).symm ▸ fun _ => (get_zero _).symm ▸ twin_zero, by decide⟩
theorem arcs_zero : arcs 0 (num 0) := ⟨⟨arc_zero, arc_zero⟩, by decide⟩
theorem ev_arcs {x y : PairStreams} (h : Ev E v x arc c m) (h' : Ev E v y arc c' m') : Ev E v (x, y) arcs (.pair c c') (m + m' + 1) :=
  (h.two h').as (by rintro _ ⟨_, _, rfl, p, p'⟩; exact ⟨⟨p, p'⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩)
section
variable {x : PrepRun G} (h : Ev E v x (earlyRun β) c m)
include h
theorem ev_named : Ev E v x.own.1.named (atSeats x.transcript.task (maybe arcs)) (.comp .fst (.comp (placeCode 2) c)) (m + 8) :=
  (h.place (y := x.own) (r' := holding x.transcript.task) 2 fun _ u => u.2.2.2.1).comp (m' := 1) fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem ev_handed : Ev E v x.own.1.received (handedAt x.transcript.task) (.comp (.comp .fst .snd) (.comp (placeCode 2) c)) (m + 10) :=
  (h.place (y := x.own) (r' := holding x.transcript.task) 2 fun _ u => u.2.2.2.1).comp (m' := 3) fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem ev_dith : Ev E v x.own.2 diths (.comp (.comp .snd .snd) (.comp (placeCode 2) c)) (m + 10) :=
  (h.place (y := x.own) (r' := holding x.transcript.task) 2 fun _ u => u.2.2.2.1).comp (m' := 3) fun _ u => ⟨_, _, rfl, u.2.2, le_rfl⟩
end
theorem rid_task {d : Transcript G} {I : SessionId G} (e : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
def ownAll (t : Task G) : _root_.Cost.Rep (PartyState G) := fun o w => own t o w ∧ laidAt t (2 ^ 36 + 1) arcs o.streams (place 0 w)
theorem ownAll_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a wz wa,
    world β n z wz → earlyRun β a wa → Ev E (pair wz wa) (z.own a) (ownAll a.transcript.task) c (2 ^ 32 + 344 * π) :=
  ⟨_, fun E β π _ _ n z a wz wa h₀ h₁ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩
    have g₀ : Ev E (pair wz wa) a.transcript.sid (maybe fun I w => rid I w ∧ I.1 = a.transcript.task) _ _ := (ev a.transcript.sid).as fun w u => by
      cases e : a.transcript.sid <;> rw [e] at u
      exacts [u, ⟨u.1, u.2, rid_task e⟩]
    have g₁ := Ev.caseOption (fun o : Option (SessionId G) => o.bind (z.tables.lookup ·)) (r' := maybe (streams a.transcript.task)) g₀ evNone fun I =>
      (ev_drawn (ev z.tables) (ev_snd I.ok.1)).as fun _ u => (congrArg (fun t => maybe (streams t) _ _) I.ok.2).mp u
    have g₂ := Ev.caseOption (fun o : Option (Table G) => o.getD 0) (r' := streams a.transcript.task) g₁ (evEnd.as fun _ e => e ▸ fun _ _ =>
      (get_zero _).symm ▸ fun _ _ => (get_zero _).symm ▸ arc_zero) fun T => ev_snd T.ok
    refine' (g₂.keep fun wT hT => (ev_three (ev_laidAt (s := 2 ^ 36 + 1) (f := (z.own a).streams) (ev (seats a.transcript.task)) fun j => ?a)
      (ev_handed (ev_snd h₁)).inRound (ev_dith (ev_snd h₁)).inRound).as ?b).le ?c
    case a =>
      have hj : Ev E (pair (pair (pair wz wa) wT) j.w) j.a seat .snd 1 := ev_snd j.ok.1
      have hT' : ∀ u, Ev E (pair (pair (pair wz wa) wT) u) _ (streams a.transcript.task) (.comp .snd .fst) 3 := fun _ => Ev.soFar hT
      exact Ev.caseOption (fun o : Option (PairStreams × PairStreams) => o.getD _) (atSeats.get (ev_named (ev a)) hj j.ok.2)
        (Safe.evIte (evFlag (g := world_flags (ev z)) (h := hj)) (fun _ => evEnd.as fun _ e => e ▸ arcs_zero) fun _ => ev_arcs
          (atSeats.get (atSeats.get (hT' _) (ev a.party) h₁.1.1) hj j.ok.2) (atSeats.get (atSeats.get (hT' _) hj j.ok.2) (ev a.party) h₁.1.1))
        fun y => ev_snd y.ok
    case b => rintro _ ⟨_, _, _, rfl, p, p', p''⟩; exact ⟨⟨_, _, _, rfl, p.1, p', p''⟩, p⟩
    case c => omega, Sized.out.trans (by decide +kernel)⟩

def Mates (d : Transcript G) (j : Party G) (b : PrepRun G) : Prop := b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = d.sid
theorem mate_eq {z : World G} (hN : Numbered z.runs) (hs : ∀ b ∈ z.runs, b.party ∈ seats b.transcript.task) (d : Transcript G) (j : Party G) :
    z.peerRun d j = d.past.reverse.head?.bind fun r => (r.nonces j).getLeft?.bind fun i => z.runs[i]?.filter fun b => decide (Mates d j b) := by
  have key : ∀ (i : ℕ) b, z.runs[i]? = some b → Mates d j b → ∃ r, d.past.getLast? = some r ∧ r.nonces j = .inl i := by
    rintro i b e ⟨rfl, e₁, e₂⟩
    obtain ⟨I, e₃⟩ := Option.isSome_iff_exists.1 e₁
    obtain ⟨r', e₄, rfl⟩ := Option.map_eq_some_iff.1 e₃
    obtain ⟨r, e₅, e₆⟩ := Option.map_eq_some_iff.1 (e₂.symm.trans e₃)
    have e₇ := congrFun (congrArg (·.2.1) e₆) b.party
    have e₈ : d.task = b.transcript.task := congrArg (·.1) e₆
    simp only [e₈, mem_seats.1 (hs b (List.mem_of_getElem? e)), if_true, Option.some.injEq] at e₇
    exact ⟨r, e₅, e₇.trans (hN i b e r' e₄)⟩
  rw [List.head?_reverse]
  refine (show _ = z.runs.find? fun b => decide (Mates d j b) by unfold World.peerRun Mates; congr; funext b; congr).trans ?_
  cases e : z.runs.find? fun b => decide (Mates d j b) with
  | some b =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some e)
    have hb : Mates d j b := by simpa using List.find?_some e
    obtain ⟨r, e₁, e₂⟩ := key i b hi hb
    simp [e₁, e₂, hi, hb, Option.filter]
  | none =>
    symm
    simp only [Option.bind_eq_none_iff, Option.filter_eq_none_iff]
    intro r _ i _ b hb
    exact List.find?_eq_none.1 e b (List.mem_of_getElem? hb)
theorem earlies_seat {l : List (PrepRun G)} (h : earlies β l w) : ∀ b ∈ l, b.party ∈ seats b.transcript.task := fun b e => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem e
  have := h.2.1 i; simp only [hi] at this; exact this.2.1.1
theorem ev_left {x : ℕ ⊕ ℕ} (h : Ev E v x nonce c m) : Ev E v x.getLeft? (maybe cnt) (.comp (.ite .fst .id (.num 0)) c) (m + 3 + 1) :=
  h.comp fun w u => by
    cases x with
    | inl i => rw [u.1]; exact ⟨_, _, run_then rfl (by simp [Val.fst]) rfl, ⟨rfl, cnt_of u.2⟩, le_rfl⟩
    | inr i => rw [u.1]; exact ⟨_, _, run_else rfl rfl, rfl, le_rfl⟩
theorem rid_code {o : Option (SessionId G)} (h : maybe rid o w) : w = o.elim (num 0) (fun I => pair (num 1) (rkey I)) ∧ w.size ≤ 2 ^ 30 + 3 := by
  cases o with
  | none => rw [show w = num 0 from h]; exact ⟨rfl, by decide⟩
  | some I =>
    have e := h.1; have := h.2.2.1
    cases w with
    | num => simp [Val.fst] at e
    | pair x y => obtain rfl : x = num 1 := e; exact ⟨congrArg _ this.1, by have := this.2; simp only [Val.size, Val.snd, sizes] at *; omega⟩
theorem ev_ridEq {o o' : Option (SessionId G)} (h : Ev E v o (maybe rid) c m) (h' : Ev E v o' (maybe rid) c' m') :
    Ev E v (o = o') (sized 2) (ap .eq c c') (m + m' + 1 + 2 ^ 32 + 1) := h.op .eq h' fun u u' p p' => by
  have := rid_code p; have := rid_code p'
  refine ⟨⟨?_, by simp only [Op.run]; split_ifs <;> decide⟩, by simp only [Op.run]; omega⟩
  have e : u = u' ↔ o = o' := by
    rw [(rid_code p).1, (rid_code p').1]
    cases o <;> cases o' <;> simp
    exact ⟨rkey_inj p'.2.1 p.2.1, congrArg _⟩
  simp [Op.run, code, e]
theorem mate_made (k : Kit G) : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) (d : Transcript G) (j : Party G) wz wd,
    world β n z wz → digest β d wd →
    Ev E (tuple [wz, wd, code j]) (z.peerRun d j) (maybe fun b w => earlyRun β b w ∧ b.transcript.task = d.task) c (2 ^ 32 + 2 ^ 20 + 6 * π) :=
  ⟨_, fun E β π _ _ n z d j wz wd h₀ h₁ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ d wd := ⟨h₁⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    rw [mate_eq h₀.1.1 (earlies_seat h₀.2.1), tuple3]
    refine' (Ev.caseOption (r := common β) (fun o => o.bind _) Ev.want evNone fun r =>
      Ev.caseOption (fun o => o.bind _) (ev_left (ev_nonce (β := β) Ev.want (ev j))) evNone fun i =>
      Ev.caseOption (fun o => o.filter _) (ev_earlyAt (ev z.runs) (ev_snd i.ok)) evNone fun b => ?ga).le ?gb
    case ga =>
      have q := ev_ridEq (ev (v := pair (pair (pair (pair wz (pair wd (pair (code j) (num 0)))) r.w) i.w) b.w) (E := E) b.a.transcript.sid) (ev d.sid)
      refine' (Ev.want (e := b.a.party = j ∧ b.a.transcript.sid.isSome ∧ b.a.transcript.sid = d.sid) (r := sized 2)).branch (p := Mates d j b.a)
        (fun _ => test_zero) (fun e => ?gc) fun e => ?gd
      case gc =>
        obtain ⟨I, e₁⟩ := Option.isSome_iff_exists.1 e.2.1
        simp only [Option.filter, e, decide_true, if_true]
        exact evSome ⟨b.ok, (rid_task e₁).symm.trans (rid_task (e.2.2 ▸ e₁))⟩
      case gd => simp only [Option.filter, e, decide_false]; exact evNone
    case gb => simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem parted_made (k : Kit G) : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a (j : Party G) wz wa,
    world β n z wz → earlyRun β a wa → j ∈ seats a.transcript.task → Ev E (tuple [wz, wa, code j]) (z.KeysDiffer a j) (sized 2) c (2 ^ 32 + 2 ^ 21 + 6 * π) :=
  ⟨_, fun E β π _ _ n z a j wz wa h₀ h₁ e => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    rw [tuple3]
    have g₀ := atSeats.get (ev_named (E := E) (v := pair wz (pair wa (pair (code j) (num 0)))) (ev a)) (ev j) e
    have g₁ := use3 (E := E) (v := pair wz (pair wa (pair (code j) (num 0)))) (ev z) (ev a.transcript) (ev j) fun _ _ _ p p' p'' =>
      p''.1 ▸ (mate_made k).spec E β π n z a.transcript j _ _ p p'
    have g₂ := Ev.caseOption (fun o : Option (PrepRun G) => o.elim False fun b => ¬ b.own.1.named a.party = none) g₁ (ev_false id) fun b =>
      have : Has _ b.a b.w := ⟨b.ok.1⟩
      have := atSeats.get (ev_named (E := E) (v := pair (pair wz (pair wa (pair (code j) (num 0)))) b.w) (ev b.a)) (ev a.party)
        ((congrArg (a.party ∈ seats ·) b.ok.2).mpr h₁.1.1)
      Ev.want (e := ¬ b.a.own.1.named a.party = none)
    exact ((Ev.want (e := ¬ a.own.1.named j = none ∨ (z.peerRun a.transcript j).elim False fun b => ¬ b.own.1.named a.party = none) (r := sized 2)).test
      (by unfold World.KeysDiffer; cases z.peerRun a.transcript j <;> simp)).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
