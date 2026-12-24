import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Invariants.ReplyLemmas
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Proof.Simulation.TidyMoves
open MoulinMajority
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {a : OnlineRun G} {c : ℕ}

def Past (g : Oracles) (C : Crowd G) (a : OnlineRun G) (m : ℕ) : Prop := ∀ n y, a.log[n]? = some y → n + m ≤ C.at a.transcript ∧
  ∃ k, (C.flow g a.party (a.transcript.upto (a.transcript.past.length - (n + m)))).head g = .send y.1 k ∧ y.2 = y.1.body a.own.2
def Logged (g : Oracles) (s : State G) (cs : List (Crowd G)) : Prop :=
  ∀ a ∈ s.runs, ∀ C, cs[a.own.1]? = some C → a.wait.isSome → Past g C a 0
theorem Past.took (h : Past g C a 0) (u : C.Under a.transcript) (r : Broadcast G) : Past g C (OnlineRun.took a r) 1 := fun n y hy => by
  obtain ⟨h1, k, h2, h3⟩ := h n y hy
  refine ⟨?_, k, ?_, h3⟩
  · show n + 1 ≤ C.at ⟨a.transcript.task, r :: a.transcript.past⟩
    rw [u.at_cons]; omega
  · show (C.flow g a.party ((⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).upto ((r :: a.transcript.past).length - (n + 1)))).head g = _
    rw [List.length_cons, Nat.add_sub_add_right, Transcript.upto_next (by omega)]; exact h2
theorem fine_of (T : s.Tidy g cs) (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) : s.Fine g C a := by
  obtain ⟨C', h, F⟩ := T.runs a ha
  cases hC.symm.trans h; exact F
theorem logged_ends (L : ∀ b ∈ s.runs, b ≠ a → ∀ C, cs[b.own.1]? = some C → b.wait.isSome → Past g C b 0) (h : s.runs[c]? = some a)
    (hw : a.wait = none) (P : ∀ C, cs[a.own.1]? = some C → Past g C a 1) (p) (T : (s.ends g c a p).2.Tidy g cs) :
    Logged g (s.ends g c a p).2 cs := by
  have old (b) (hb : b ∈ s.runs) (C) (hC : cs[b.own.1]? = some C) (w : b.wait.isSome) : Past g C b 0 :=
    L b hb (fun e => by rw [e, hw] at w; cases w) C hC w
  have r := called_runs g s a p
  intro b hb C hC w
  have F := fine_of T hb hC
  unfold State.ends at hb
  dsimp only at hb
  split at hb
  · rename_i f k _
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact old b (r ▸ hb) C hC w
    · intro n y hy
      cases n with
      | zero =>
        obtain ⟨-, f', h1, h2, -⟩ := F.wait k rfl
        refine ⟨Nat.zero_le _, k, ?_, ?_⟩
        · rw [Nat.sub_zero, Transcript.upto_length, h1]
          cases hy; cases h2; rfl
        · cases hy; rfl
      | succ n => exact P C hC n y hy
  · rw [r, List.modify_eq_set_getElem?, h] at hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact old b hb C hC w
    · rw [show (a.ready _).wait = none from hw] at w; cases w
  · exact old b (r ▸ hb) C hC w
theorem logged_enter (L : Logged g s cs) (wide : Bool → X Vals) (e : Entry G) :
    ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, r.2.Tidy g cs → Logged g r.2 cs := by
  intro r hr T
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  refine logged_ends (fun b hb ne => L b ((List.mem_append.1 hb).resolve_right fun h => ne (List.mem_singleton.1 h)))
    (add_get ..) rfl (fun C _ n y hy => by cases hy) _ T
theorem logged_briefly (L : ∀ b ∈ s.runs, b ≠ a → ∀ C, cs[b.own.1]? = some C → b.wait.isSome → Past g C b 0) (hw : a.wait = none) {p y}
    (h : s.Briefly g c a p y) : Logged g y.2 cs := by
  have old (b) (hb : b ∈ s.runs) (C) (hC : cs[b.own.1]? = some C) (w : b.wait.isSome) : Past g C b 0 :=
    L b hb (fun e => by rw [e, hw] at w; cases w) C hC w
  have r := called_runs g s a p
  unfold State.Briefly at h
  split at h
  · obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    intro b hb C hC w
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact old b (r ▸ hb) C hC w
    · rw [hw] at w; cases w
  · subst h; exact fun b hb => old b (r ▸ hb)
theorem logged_answer (T₀ : s.Tidy g cs) (Sh : s.Shorts g cs) (L : Logged g s cs) (wide : Bool → X Vals) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, r.2.Tidy g cs → Logged g r.2 cs := by
  have same {β : Type} {y : β} {s' : State G} (h : Logged g s' cs) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, r.2.Tidy g cs → Logged g r.2 cs := fun r hr _ => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  cases x with
  | ora z => exact same L
  | look => exact same L
  | peek c r => rw [fixed_peek]; exact same L
  | next c r p =>
    rw [answer_next]; split
    · exact same L
    · rename_i a ha
      have put (b) (hb : b ∈ (s.put c (OnlineRun.took a r)).runs) (ne : b ≠ OnlineRun.took a r) := L b ((List.mem_or_eq_of_mem_set hb).resolve_right ne)
      split
      · exact same L
      · exact same fun b hb C hC w => put b hb (fun e => by rw [e] at w; cases w) C hC w
      · rename_i h
        obtain ⟨k, hk⟩ := take_wait h
        intro y hy T
        rw [fixed_settle g wide _ _ (put_get ha _), PMF.mem_support_pure_iff] at hy
        subst hy
        have m := List.mem_of_getElem? ha
        exact logged_ends put (put_get ha _) rfl (fun C hC => (L a m C hC (by rw [hk]; rfl)).took (fine_of T₀ m hC).under.1 r) _ T
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same L
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · intro y hy T
          rw [fixed_settle g wide _ _ (waved_get ..), PMF.mem_support_pure_iff] at hy
          subst hy
          refine logged_ends (fun b hb ne => ?_) (waved_get ..) rfl (fun C _ n y hy => by cases hy) _ T
          rcases List.mem_or_eq_of_mem_set ((List.mem_append.1 hb).resolve_right fun h => ne (List.mem_singleton.1 h)) with hb | rfl
          · exact L b hb
          · exact L a (List.mem_of_getElem? ha)
        · exact same L
      · exact same L
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same L
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · refine fun y hy _ => logged_briefly (fun b hb ne => ?_) rfl (briefly_of g wide (fits_padded g) (briefed_get ..) x _ y hy)
          rcases List.mem_or_eq_of_mem_set ((List.mem_append.1 hb).resolve_right fun h => ne (List.mem_singleton.1 h)) with hb | rfl
          · exact L b hb
          · exact L a (List.mem_of_getElem? ha)
        · exact same L
      · exact same L
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha hk
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hk
      obtain ⟨a', ha', C, hC, F, -⟩ := Sh.waits c k (by rw [e]; simp)
      cases ha.symm.trans ha'
      exact fun y hy _ => logged_briefly (a := OnlineRun.on a r) (fun b hb ne => L b ((List.mem_or_eq_of_mem_set hb).resolve_right ne))
        (Sh.runs a (List.mem_of_getElem? ha) C hC F.1).1 (briefly_of g wide (fits_padded g) (onward_get ha r) x _ y hy)
    · exact same L

theorem batch_head {S key K i d f k} (ht : C.t = .batch S key K) (h : (C.flow g i d).head g = .send f k) :
    C.at d ≠ 2 ∧ C.at d ≤ 8 ∧
    (C.at d = 4 → ∃ st, f = spreadSent C.t (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d)) st) ∧
    (C.at d = 7 → ∃ st, f = upList i C.t.parties C.t.parties (accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key))) st) ∧
    (C.at d = 8 → f = C.zSent g d key) := by
  have D := Crowd.does g C i d
  rw [h] at D
  generalize (C.flow g i d).asks g = l at D
  generalize e : PartySteps.send f k = P at D
  cases D <;> (try cases e) <;> rename_i h1 <;> first
    | (rename_i h2; cases h2.symm.trans ht; done)
    | (rename_i h2 _; exact absurd (by rw [ht]) h2)
    | (rename_i h2 _ _; exact absurd (by rw [ht]) h2)
    | (rename_i h2 _ _; cases h2.symm.trans ht; done)
    | (rename_i h2; cases h2.symm.trans ht
       exact ⟨by omega, by omega, fun _ => by first | exact ⟨_, rfl⟩ | omega, fun _ => by first | exact ⟨_, rfl⟩ | omega, fun _ => by omega⟩)
    | (rename_i h2 h3; cases h2.symm.trans ht
       exact ⟨by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ => by first | rfl | omega⟩)
end MoulinHelped.Correct
