import Sylvanite.Proof.Impl.Tokens.ClientWitness
import Sylvanite.Proof.Impl.Tokens.ClientStore
/-! Runs over the shared store in which a token is shown, and in which the failure budget is used up. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl.Wit
open Sylvanite.Tok Sylvanite.Tok.Client

def fetched (b : Bytes) : machine.Event := if h : b.length ≤ 65535 then .Bytes (text b h) else .Failed .Store

/-- The store answers for the records 2 and 3. -/
def honest (s : Shared.Store) (ev : machine.Event) : BAction → machine.Event × Shared.Store
  | .read 2 => (fetched (s.wallet 0x5303), s)
  | .read 3 => (fetched s.failures, s)
  | .swap 2 a b => if a = s.wallet 0x5303 then (yes, s.put 0x5303 2#u8 b) else (.Flag false, s)
  | .swap 3 a b => if a = s.failures then (yes, s.put 0x5303 3#u8 b) else (.Flag false, s)
  | _ => (ev, s)

theorem honest_ok (s ev a) : Shared.Answers 0x5303 s a (honest s ev (actionV a)).1 (honest s ev (actionV a)).2 := by
  have st : ∀ r, Shared.Kept r → Shared.Answers 0x5303 s (.Read r) (fetched (s.get 0x5303 r)) s := fun r h => by
    unfold fetched; split
    · exact .read h (by simp [text, vec, bytesV, Function.comp_def])
    · exact .fail ..
  have sw : ∀ r x y, Shared.Kept r → let z := if vV x = s.get 0x5303 r then (yes, s.put 0x5303 r (vV y)) else (.Flag false, s)
      Shared.Answers 0x5303 s (.Swap r x y) z.1 z.2 := fun r x y h => by
    dsimp only; split
    · exact .swap h ‹_› (.inl rfl)
    · exact .miss ‹_›
  cases a
  case Read r =>
    by_cases a : r = 2#u8
    · subst a; exact st _ (.inl rfl)
    by_cases b : r = 3#u8
    · subst b; exact st _ (.inr rfl)
    have : honest s ev (.read r.val) = (ev, s) := by
      unfold honest; split <;> simp_all [u8_eq]
    simp only [actionV, this]; exact .other _ (by rintro _ ⟨⟩; exact not_or.2 ⟨a, b⟩) fun _ _ _ h => by cases h
  case Swap r x y =>
    by_cases a : r = 2#u8
    · subst a; exact sw _ x y (.inl rfl)
    by_cases b : r = 3#u8
    · subst b; exact sw _ x y (.inr rfl)
    have : honest s ev (.swap r.val (vV x) (vV y)) = (ev, s) := by
      unfold honest; split <;> simp_all [u8_eq]
    simp only [actionV, this]; exact .other _ (fun _ h => by cases h) (by rintro _ _ _ ⟨⟩; exact not_or.2 ⟨a, b⟩)
  all_goals exact .other _ (fun _ h => by cases h) fun _ _ _ h => by cases h

noncomputable def drive (x : MObj × Shared.Store) (l : List machine.Event) : MObj × Shared.Store :=
  l.foldl (fun x ev => let r := honest x.2 ev x.1.act.bytes; (x.1.move (cfgV cfg) (.got (evOf x.1.act r.1)), r.2)) x

def At5 (b : Prop) (w : Shared.World) : Prop := b → (w.obj 0).now = 5#u64 ∧ ∀ t ∈ w.begun, t = 5


theorem moved {w : Shared.World} {o'} (h : Shared.Reach (fun _ => cfg) w) (r : Rel cfg (w.obj 0) o') {b} (t : At5 b w) (ev) :
    ∃ n, let x := honest w.store ev o'.act.bytes; let v := w.play 0 (.got x.1) n x.2
      (w.obj 0).move cfg (.got x.1) = some n ∧ Shared.Reach (fun _ => cfg) v ∧
        Rel cfg (v.obj 0) (o'.move (cfgV cfg) (.got (evOf o'.act x.1))) ∧ At5 b v := by
  obtain ⟨n, e, r'⟩ := r.move (.got (honest w.store ev o'.act.bytes).1)
  obtain ⟨c1, c2⟩ := move_got e
  refine ⟨n, e, h.got (r.act ▸ honest_ok ..) e, r', fun y => ⟨c2.trans (t y).1, fun u hu => ?_⟩⟩
  rw [begun_got _ _ _ _ c1, c2, (t y).1] at hu
  rcases List.mem_append.1 hu with q | q
  · split at q <;> simp at q; exact q
  · exact (t y).2 u q

theorem many {w : Shared.World} {o'} (h : Shared.Reach (fun _ => cfg) w) (r : Rel cfg (w.obj 0) o') {b} (t : At5 b w) (l) :
    ∃ v, Shared.Reach (fun _ => cfg) v ∧ Rel cfg (v.obj 0) (drive (o', w.store) l).1 ∧ v.store = (drive (o', w.store) l).2 ∧
      At5 b v := by
  induction l generalizing w o' with
  | nil => exact ⟨w, h, r, rfl, t⟩
  | cons ev l ih => obtain ⟨n, -, a, b, c⟩ := moved h r t ev; exact ih a b c

noncomputable def first : MObj × Shared.Store := (follow cfg {} [fill], ⟨fun _ => [], []⟩)

theorem started (l) : ∃ v, Shared.Reach (fun _ => cfg) v ∧ Rel cfg (v.obj 0) (drive first l).1 ∧
    v.store = (drive first l).2 ∧ At5 True v := by
  obtain ⟨m, hm, -⟩ := ok_of memory_spec
  obtain ⟨n, e, r⟩ := (rel_init cfg_ok hm).move fill
  refine many ((Shared.Reach.init [] (fun _ => cfg_ok) hm).begin (i := 0) e) r (fun _ => ⟨?_, nofun⟩) l
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl

def mark : BAction → ℕ | .finalize _ => 29 | .header _ => 30 | _ => 0

noncomputable def second : MObj × Shared.Store :=
  ((drive first events).1.move (cfgV cfg) (moveOf (drive first events).1.act ask), (drive first events).2)

noncomputable def goes (x : Next L Bytes Bytes Bytes × Shared.Store) (l : List machine.Event) :=
  l.foldl (fun x ev => let r := honest x.2 ev x.1.2.2.bytes; (step (cfgV cfg) x.1.1 x.1.2.1 (evOf x.1.2.2 r.1), r.2)) x

theorem goes_drive (x l) : (core (drive x l).1, (drive x l).2) = goes (core x.1, x.2) l := by
  induction l generalizing x with
  | nil => rfl
  | cons ev l ih => exact ih _

theorem goes_fill (n) : goes (core first.1, first.2) (events.take (n + 2)) = goes (x3, first.2) ((events.drop 2).take n) := by
  have := s3 []
  rw [first, s1, take_events]
  simp only [ahead, List.foldl] at this
  have e : step (cfgV cfg) x1.1 x1.2.1 (evOf x1.2.2 nil) = _ := step_due _ _ _ rfl
  rw [e] at this
  simp only [goes, List.foldl, show ∀ s ev, honest s ev x1.2.2.bytes = (ev, s) from fun _ _ => rfl, e,
    show ∀ s ev, honest s ev (Action.bytes .list) = (ev, s) from fun _ _ => rfl, this]

theorem drive_parts (x l) : (drive x l).1.mem = (goes (core x.1, x.2) l).1.1 ∧ (drive x l).1.act = (goes (core x.1, x.2) l).1.2.2 ∧
    (drive x l).2 = (goes (core x.1, x.2) l).2 := by rw [← goes_drive]; exact ⟨rfl, rfl, rfl⟩

theorem drive_last (x a b) : let y := drive x [a]
    y.1.move (cfgV cfg) (.got (evOf y.1.act (honest y.2 b y.1.act.bytes).1)) = (drive x [a, b]).1 := rfl

theorem driven : mark (drive first (events.take 12)).1.act.bytes = 29 ∧
    (let x := drive second [nil]
     mark (x.1.move (cfgV cfg) (.got (evOf x.1.act (honest x.2 yes x.1.act.bytes).1))).act.bytes = 30) := by
  constructor
  · rw [(drive_parts ..).2.1, goes_fill 10]
    delta goes x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
  · obtain ⟨a, -, b⟩ := drive_parts first events
    rw [← show events.take (15 + 2) = events from rfl, goes_fill 15, show events.take (15 + 2) = events from rfl] at a b
    dsimp only
    rw [drive_last, (drive_parts ..).2.1]
    simp only [second, ask, moveOf, Obj.move, core, a, b]
    erw [asked]
    delta goes x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel

theorem shown_some : ∃ c w, Shared.Reach c w ∧ w.shown ≠ [] := by
  obtain ⟨w, h, r, s, t⟩ := started events
  obtain ⟨n, e, r⟩ := r.move ask
  obtain ⟨w, h, r, s', t⟩ := many (h.begin e) (by simpa only [Shared.World.play, Function.update_self] using r)
    (b := False) nofun [nil]
  simp only [Shared.World.play, s, ← second.eq_1] at r s'
  replace s := s'
  obtain ⟨n, -, a, b, -⟩ := moved h r t yes
  refine ⟨_, _, a, ?_⟩
  have := driven.2
  dsimp only at this
  rw [← s, ← b.act] at this
  simp only [Shared.World.play, Function.update_self] at this
  simp only [Shared.World.shown, Shared.World.play, List.filterMap_cons]
  cases q : n.act
  case Header => simp
  all_goals rw [q] at this; cases this

/-- The hypotheses of `Budget` hold with `n = 1`, and one operation fails. -/
theorem budget_used : ∃ c w, Shared.Reach c w ∧ (∀ i, (c i).failures.val ≤ 1) ∧
    w.begun.Pairwise (fun later earlier => earlier ≤ later + 0) ∧ 5 ∈ w.failed c := by
  obtain ⟨w, h, r, s, t⟩ := started (events.take 12)
  obtain ⟨n, e, a, -, u⟩ := moved h r t (.Failed .Forged)
  refine ⟨_, _, a, fun _ => le_rfl, List.pairwise_of_forall_mem_list fun x hx y hy => by rw [(u trivial).2 x hx, (u trivial).2 y hy], ?_⟩
  have := driven.1
  obtain ⟨c1, c2⟩ := move_got e
  rw [failed_got' _ _ _ _ _ c1, c2, (t trivial).1]
  rw [← r.act] at this ⊢
  cases q : (w.obj 0).act
  case Finalize => rw [if_pos (by rintro ⟨_, ⟨⟩, _⟩)]; exact .head _
  all_goals rw [q] at this; cases this

end Sylvanite.Impl.Tok.Cl.Wit
