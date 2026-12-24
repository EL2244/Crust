import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreEarly
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.Linking.Core (hooks leaves_mono leaves_map')
variable {G : Setup}

def _root_.MoulinMajority.StepCall.Clean : StepCall G → Prop
  | .reply _ r _ _ _ => r.request.1 = [] | .next _ r _ => r.request.1 = []
  | .move (.reply ..) => False | .move (.online (.next _ r _)) => r.request.1 = [] | _ => True

theorem early_openNew {s s' : State G} {dd : Transcript G} (h : EarlyOpen s dd s') (hd : ¬ dd.OpenHead) :
    WaitsClean s' ∧ OpenNew s s' (fun _ => False) (fun _ => False) :=
  ⟨h.1, fun τ hτ ho => (h.2.2 τ hτ).imp_right fun (e : τ.2.1 = dd) => hd (e ▸ ho), fun y hy => .inl (h.2.1 ▸ hy)⟩
theorem not_openHead_after {dd : Transcript G} (h : ¬ dd.OpenHead) : ¬ dd.afterCommit.OpenHead := by
  unfold Transcript.afterCommit
  split
  · exact h
  rintro ⟨c, hc, w⟩
  rw [Option.mem_def, List.head?_reverse, List.getLast?_append, List.getLast?_cons] at hc
  by_cases l : dd.past.reverse.length ≤ 5
  · rw [List.drop_eq_nil_of_le l] at hc
    obtain rfl : dd.reply 7 = c := Option.some.inj hc
    exact w (by rw [Transcript.reply, List.getD_eq_default _ _ (by omega)])
  · rw [List.getLast?_drop, if_neg l, List.getLast?_reverse] at hc
    obtain ⟨x, e⟩ : ∃ x, dd.past.head? = some x := by
      cases hp : dd.past with
      | nil => simp [hp] at l
      | cons x _ => exact ⟨x, rfl⟩
    rw [e] at hc
    exact h ⟨c, e.trans hc, w⟩
theorem not_openHead_nil {t : MoulinMajority.Task G} : ¬ (⟨t, []⟩ : Transcript G).OpenHead := by
  rintro ⟨c, hc, -⟩; simp at hc

theorem bare_next_open (c : ℕ) (r : Broadcast G) (p : Private G) (hr : r.request.1 = []) (z : GameState G) (hc : WaitsClean z.2) :
    Leaves (fun res : Response G × GameState G => WaitsClean res.2.2 ∧ OpenNew z.2 res.2.2 (fun _ => False) (fun _ => False))
      ((StepCall.next c r p).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  cases ha : s.runs[c]? with
  | none => exact ⟨hc, OpenNew.refl _ _ _⟩
  | some a =>
    simp only
    cases hy : a.heard r p with
    | none => exact ⟨hc, OpenNew.refl _ _ _⟩
    | some y =>
      simp only
      let a1 : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
      have l := (List.getElem?_eq_some_iff.1 ha).1
      have hc1 : WaitsClean { s with runs := s.runs.set c a1 } := waitsClean_set hc fun k hk => by simp [a1] at hk
      rcases y with x | f
      · exact ⟨hc1, fun τ hτ _ => .inl hτ, fun y hy => .inl hy⟩
      · obtain ⟨k, hk, l', rfl⟩ := take_inr hy
        have hns : NoSpend (k r l') := hc a (List.mem_of_getElem? ha) k hk r l'
        refine leaves_map' (settle_clean (fun _ => drawWideMask) _ hns { s with runs := s.runs.set c a1 } (List.getElem?_set_self l))
          fun res v => ⟨v.clean hc1, fun τ hτ ho => ?_, fun y hy => .inl (v.phases ▸ hy)⟩
        rcases v.tags τ hτ with u | ⟨-, e, -⟩
        · exact .inl u
        · exact absurd (e ▸ ho) (not_openHead_cons hr)

theorem bare_reply_open (c : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (hr : r.request.1 = []) (z : GameState G)
    (hc : WaitsClean z.2) :
    Leaves (fun res : Response G × GameState G => WaitsClean res.2.2 ∧ OpenNew z.2 res.2.2 (fun _ => False) (fun _ => False))
      ((StepCall.reply c r p d v).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  cases ha : w.runs[c]? with
  | none => exact ⟨hc, OpenNew.refl _ _ _⟩
  | some a =>
    simp only
    cases hy : a.heard r p with
    | none => exact ⟨hc, OpenNew.refl _ _ _⟩
    | some y =>
      rcases y with x | f
      · exact ⟨hc, OpenNew.refl _ _ _⟩
      · simp only
        exact leaves_map' (worldSettle_open (fun _ => pure v) _ w c _ f s hc) fun res u =>
          early_openNew u (not_openHead_after (not_openHead_cons hr))

def BareP (z : GameState G) : (x : StepCall G) → x.Reply → Tag G → Prop
  | .move (.online (.sign c ts msg)), y, τ => ts ≠ [] ∧ ∃ a ∈ z.2.runs[c]?, τ.1 = a.party ∧
      τ.2.1 = ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ ∧ ∃ b, y = .sent b
  | _, _, _ => False
def BareQ (z : GameState G) : (x : StepCall G) → ℕ × Transcript G × Bytes × Bytes → Prop
  | .move (.online (.sign c ts msg)), y => ts ≠ [] ∧ ∃ a ∈ z.2.runs[c]?, y.2.1 = ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ ∧
      y.2.2.1 = msg ∧ ∃ pool, a.result = some (some pool) ∧ y.1 = pool.key.keyNo
  | _, _ => False

theorem after_lift (y : OnlineMove G) (w : World G) (s : State G) (R : y.Reply → State G → Prop)
    (h : Leaves (fun p : y.Reply × State G => R p.1 p.2) (State.answer realHooks y s)) :
    Leaves (fun res : (StepCall.move (.online y)).Reply × GameState G => R res.1 res.2.2) ((StepCall.move (.online y)).answer (w, s)) := by
  simp only [StepCall.answer, host, answer, StateT.run_map]
  exact leaves_map' (P := fun p : ((y.Reply × World G) × State G) => R p.1.1 p.2)
    (leaves_map' (P := fun p : y.Reply × State G => R p.1 p.2) h fun _ u => u) fun _ u => u

theorem bare_after_open (y : OnlineMove G) (hy : ∀ c r p, y = .next c r p → r.request.1 = []) (z : GameState G) (hc : WaitsClean z.2) :
    Leaves (fun res : (StepCall.move (.online y)).Reply × GameState G => WaitsClean res.2.2 ∧
      OpenNew z.2 res.2.2 (BareP z (.move (.online y)) res.1) (BareQ z (.move (.online y))))
      ((StepCall.move (.online y)).answer z) := by
  obtain ⟨w, s⟩ := z
  refine after_lift y w s (fun a s' => WaitsClean s' ∧ OpenNew s s' (BareP (w, s) (.move (.online y)) a) (BareQ (w, s) (.move (.online y)))) ?_
  cases y with
  | ora q =>
    show Leaves _ ((·, s) <$> (call q : X _))
    exact leaves_map' (leaves_true _) fun _ _ => ⟨hc, OpenNew.refl _ _ _⟩
  | look => exact ⟨hc, OpenNew.refl _ _ _⟩
  | next c r p =>
    exact leaves_mono (next_open (fun _ => drawWideMask) c r p (hy c r p rfl) s hc) fun _ u =>
      ⟨u.1, u.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
  | sign c ts msg => exact onlineOpen_core (fun _ => drawWideMask) c ts msg s hc

theorem move_lift (x : Move G) (w : World G) (s : State G) (R : x.Reply → State G → Prop)
    (h : Leaves (fun p : (x.Reply × World G) × State G => R p.1.1 p.2)
      ((answer Task.plan (mode realHooks fun _ _ _ => pure 0) x w).run s)) :
    Leaves (fun res : (StepCall.move x).Reply × GameState G => R res.1 res.2.2) ((StepCall.move x).answer (w, s)) := by
  simp only [StepCall.answer, host]
  exact leaves_map' h fun _ u => u

theorem bare_move_open (x : Move G) (hx : (StepCall.move x).Clean) (z : GameState G) (hc : WaitsClean z.2) :
    Leaves (fun res : (StepCall.move x).Reply × GameState G => WaitsClean res.2.2 ∧
      OpenNew z.2 res.2.2 (BareP z (.move x) res.1) (BareQ z (.move x))) ((StepCall.move x).answer z) := by
  obtain ⟨w, s⟩ := z
  cases x with
  | online y =>
    refine bare_after_open y (fun c r p e => ?_) (w, s) hc
    subst e; exact hx
  | look =>
    refine move_lift _ w s (fun a s' => WaitsClean s' ∧ OpenNew s s' (BareP (w, s) (.move .look) a) (BareQ (w, s) (.move .look))) ?_
    exact ⟨hc, OpenNew.refl _ _ _⟩
  | abort c =>
    refine move_lift _ w s (fun a s' => WaitsClean s' ∧ OpenNew s s' (BareP (w, s) (.move _) a) (BareQ (w, s) (.move _))) ?_
    simp only [answer]
    cases w.runs[c]? <;> exact ⟨hc, OpenNew.refl _ _ _⟩
  | start j t =>
    refine move_lift _ w s (fun a s' => WaitsClean s' ∧ OpenNew s s' (BareP (w, s) (.move _) a) (BareQ (w, s) (.move _))) ?_
    simp only [answer, StateT.run_bind]
    refine leaves_bind (P := fun p => p.2 = s) ?_ fun p hp => ?_
    · show Leaves _ (pure _ : X _); exact rfl
    obtain ⟨b, s1⟩ := p
    simp only at hp; subst hp
    split_ifs
    · exact leaves_mono (worldSettle_open (fun _ => drawWideMask) _ _ _ _ _ s1 hc) fun _ u =>
        let v := early_openNew u (not_openHead_after not_openHead_nil); ⟨v.1, v.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
    · exact ⟨hc, OpenNew.refl _ _ _⟩
  | reply c r p => exact hx.elim

theorem bare_open (x : StepCall G) (hx : x.Clean) (z : GameState G) (hc : WaitsClean z.2) :
    Leaves (fun res : x.Reply × GameState G => WaitsClean res.2.2 ∧ OpenNew z.2 res.2.2 (BareP z x res.1) (BareQ z x)) (x.answer z) := by
  cases x with
  | move y => exact bare_move_open y hx z hc
  | reply c r p d v => exact leaves_mono (bare_reply_open c r p d v hx z hc) fun _ u => ⟨u.1, u.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
  | next c r p => exact leaves_mono (bare_next_open c r p hx z hc) fun _ u => ⟨u.1, u.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
end Refine.MoulinMajorityFull
