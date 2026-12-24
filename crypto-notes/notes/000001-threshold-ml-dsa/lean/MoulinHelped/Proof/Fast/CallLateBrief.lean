import MoulinHelped.Proof.CallLateDoor
import MoulinHelped.Proof.Fast.CallWireBrief
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Help.CallWire
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open MoulinHelped.Fast.CallWire (ShortAt brief_moves brief_none short_first)
variable {G : Setup} {k : Kit G} {g : Fix'} {z : St G} {l : Link G} {K : Party G → Party G → ℕ} {j : Party G}

theorem ShortAt.keep {t : Task G} {s s' : State G} {e : ℕ} {p : PostCommit G Unit} {x : Response G} (h : ShortAt j t e p x s)
    (r : s'.runs[e]? = s.runs[e]?) (w : s'.fast.waits.lookup e = s.fast.waits.lookup e) : ShortAt j t e p x s' := by
  obtain ⟨a, ha, h1, h2, h3⟩ := h
  refine ⟨a, r.trans ha, h1, h2, ?_⟩
  cases p <;> first | exact h3 | exact ⟨h3.1, w.trans h3.2⟩
variable (g) in
def shortLink (l : Link G) (ts : List ℕ) (msg : Bytes) : Link G :=
  { l with digest := hashOf g "sign" [l.digest, counted ts, msg, le 1 1], start := l.n, attempts := ts.length, fast := true }
variable (g) in
def WentShort (l : Link G) (K : Party G → Party G → ℕ) (j : Party G) (c : ℕ) (q : PostCommit G Unit) (w : Option Bytes) (z : St G) : Prop :=
  ∃ l' e x, Beside { l with digest := l'.digest } K j l' e ∧ Put g l' c x w z ∧ ShortAt j l.task e (q.run (oras g)) x (lt z.2) ∧
    ∀ f p, q.run (oras g) = .send f p → l'.live = liveAt f l.live
theorem put_keep {z z' : St G} {l' : Link G} {c : ℕ} {x : Response G} {w : Option Bytes} (h : Put g l' c x w z) (gr : Grown g z z')
    (e : z'.1.links[c]? = z.1.links[c]?) : Put g l' c x w z' := by
  cases x
  case sent b => exact ⟨e.trans h.1, h.2.imp fun _ u => ⟨u.1.later gr.later, u.2⟩⟩
  all_goals exact ⟨e.trans h.1, h.2⟩
theorem wentShort_keeps {c : ℕ} {q : PostCommit G Unit} {w : Option Bytes} : Keeps k g [c] (WentShort g l K j c q w) :=
  fun z z' _ gr sp ⟨l', e, x, h1, h2, h3, h4⟩ => by
  have hl : ∃ l'', z.1.links[c]? = some l'' ∧ l''.runBelow = l'.runBelow := by cases x <;> exact ⟨_, h2.1, rfl⟩
  obtain ⟨l'', a, b⟩ := hl
  obtain ⟨u1, u2⟩ := sp c (List.mem_singleton_self _) l'' a
  rw [b, h1.at'] at u2
  exact ⟨l', e, x, h1, put_keep h2 gr (u1.trans a.symm), ShortAt.keep h3 u2.1 u2.2, h4⟩
end MoulinHelped.ByteBlame.Road.Help.CallWire
