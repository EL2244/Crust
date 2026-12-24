import MoulinMajority.Counted.Proof.Programs.BackDithLaw
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.RelaySpec
import MoulinMajority.Proof.LinkDeferTabs
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Safe
variable {E : Library} {v w : Val} {c c' c'' : Code} {a a' b j n n' m m' m'' : ℕ}

theorem blocky_put {k : Val} {x : ℕ} (h : blocky w) (l : x.size ≤ 513) : blocky (w.put k.path (num x)) := fun y => by
  rw [get_put]; split_ifs; exacts [⟨x, rfl, l⟩, h y]
theorem refit_made : Made 100 fun g => ∀ E (s : Stream) w, stream s w → Ev E w s (fun s u => stream s u ∧ blocky u) g (2 ^ 27) := by
  refine ⟨Simulator.refitCode (2 ^ 19), fun E s w h => (Ev.upToBy (N := 2 ^ 19) (m := 100) (m' := 1) (m'' := 21) (x := ()) (r := fun _ u => u = num 0)
    (fun i u => u.size ≤ i * 600 + 1 ∧ (∀ l < i, u.get (num l).path = code (s.read (64 * l) 64)) ∧ blocky u)
    ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩ ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => e ▸ ⟨by simp [Val.size], fun _ e => absurd e (Nat.not_lt_zero _), fun _ => ⟨0, get_zero _, by simp⟩⟩)
    (fun i e u p => ?_) fun _ u => ⟨⟨u.1.trans (by decide +kernel), u.2.1⟩, u.2.2⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
  have l : i.size ≤ 19 := Nat.size_le.2 e
  have z : (_root_.Cost.pack (s.read (64 * i) 64)).size = 513 := by rw [size_pack]; simp [Stream.read]
  refine ⟨u.put (num i).path (w.get (num i).path), _, rfl, ⟨?_, fun x hx => ?_, ?_⟩, by simp only [Val.fst, Val.snd, Val.size]; omega⟩
  · have := size_put (w.get (num i).path) (num i).path u; have := length_path (num i); have := p.1
    have : (w.get (num i).path).size = 514 := by rw [h.2 i e]; exact congrArg (· + 1) z
    simp only [Val.size] at *; omega
  · rw [get_put]; split_ifs with q
    · cases q; exact h.2 _ e
    · exact p.2.1 x (lt_of_le_of_ne (by omega) fun e' => q (congrArg num e'))
  · rw [h.2 i e]; exact blocky_put p.2.2 z.le
theorem put_named {f : Bytes → Option ℕ} {x : Bytes} {d : ℕ} (h : Ev E v f (namedAt a) c m) (h' : Ev E v x (sized 514) c' m')
    (h'' : Ev E v (d + 1) (sized 301) c'' m'') :
    Ev E v (update f x (some d)) (namedAt (a + 1)) (ap .put c (.pair c' c'')) (m + m' + m'' + 1031) :=
  Ev.le (hm := by omega) <| h.op (k := 1028) .put (h'.two h'') fun u _ g ⟨y, z, e, p, q⟩ => by
    subst e; obtain ⟨rfl, p⟩ := p; obtain ⟨rfl, q⟩ := sized_num.1 q
    refine ⟨⟨?_, fun y => ?_, fun y => ?_⟩, Nat.mul_le_mul_left 2 p⟩
    · have := size_put (num (d + 1)) (code x).path u; have := length_path (code x); have := g.1
      change (u.put (code x).path (num (d + 1))).size ≤ _; simp only [Val.size] at *; omega
    · change (u.put (code x).path (num (d + 1))).get _ = _
      rw [get_put]; split_ifs with e
      · rw [Inj.out e, update_self]; rfl
      · rw [update_of_ne fun e' => e (congrArg _ e')]; exact g.2.1 y
    · change ∃ k, (u.put (code x).path (num (d + 1))).get _ = _ ∧ _
      rw [get_put]; split_ifs; exacts [⟨_, rfl, Nat.le_of_succ_le_succ q.2⟩, g.2.2 y]
theorem put_held {f : Key → Option Stream} {x : Key} {s : Stream} (h : Ev E v f (heldAt n) c m) (h' : Ev E v x (sized (2 ^ 20)) c' m')
    (h'' : Ev E v s stream c'' m'') : Ev E v (update f x (some s)) (heldAt (n + 1))
      (.pair (.num 0) (ap .put (.comp .snd c) (.pair c' (.comp refit_made.code c'')))) (m + m' + m'' + 2 ^ 28) := by
  have A := (h.comp (e' := f) (r' := fun f u => ∃ y, heldAt n f y ∧ u = y.snd) (c' := .snd) fun y g => ⟨_, _, rfl, ⟨y, g, rfl⟩, le_rfl⟩).op
    (z := ()) (r'' := fun _ u => heldAt (n + 1) (update f x (some s)) (pair (num 0) u)) (k := 2 ^ 21) .put
    (h'.two (h''.comp (refit_made.spec E s))) fun _ _ ⟨u, g, e⟩ ⟨y, z, e', p, q⟩ => by
    subst e e'; obtain ⟨rfl, p⟩ := p
    refine ⟨⟨?_, rfl, fun y => ?_, fun y => ?_⟩, (Nat.mul_le_mul_left 2 p).trans (by decide)⟩
    · have := size_put z (code x).path u.snd; have := length_path (code x); have := g.1; have := q.1.1
      have : u.snd.size ≤ u.size := by cases u <;> simp [Val.snd, Val.size]; omega
      change (num 0).size + (u.snd.put (code x).path z).size + 1 ≤ _; simp only [Val.size, Nat.size_zero] at *; omega
    · change (update f x (some s) y).elim ((u.snd.put (code x).path z).get _ = _) (stream · ((u.snd.put (code x).path z).get _))
      rw [get_put]; split_ifs with e
      · rw [Inj.out e, update_self]; exact q.1
      · rw [update_of_ne fun e' => e (congrArg _ e')]; exact g.2.2.1 y
    · change blocky ((u.snd.put (code x).path z).get _)
      rw [get_put]; split_ifs; exacts [q.2, g.2.2.2 y]
  exact (A.tag 0 fun _ => id).le (by simp only [Nat.size_zero]; omega)
def ditherKey (c : ℕ) (b : Bytes) (j : ℕ) : Key := (c, label "dither", b ++ encode [le 2 j])
theorem dither_key (c y j) : Shelf.dither c y j = ditherKey c (encode y) j := by
  simp only [Shelf.dither, ditherKey, Linking.Defer.encode_append]
end MoulinMajority.Counted.Programs.Relay
