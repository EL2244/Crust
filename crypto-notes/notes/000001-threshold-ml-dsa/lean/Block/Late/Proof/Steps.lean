import Block.Late.Statement.Scheme
import Block.Proof.Second.Match
/-! # What a party's step sends, and what it does to the runs of attempts -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {α β : Type} {ok : rounds.At → Prop} {i n : ℕ} {m m₀ : Machine}

/-- With the oracles at the table g, the program sends at places that meet ok alone, and its result meets post. -/
def Along (g : Table) (ok : rounds.At → Prop) (post : α → Prop) : Party α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Along g ok post (k b)
  | .ask (.inl (.inl z)) k => Along g ok post (k (g z))
  | .ask (.inl (.inr _)) k => ∀ r, Along g ok post (k r)
  | .ask (.inr y) k => (∀ a x, y = .send a x → ok a) ∧ ∀ r, Along g ok post (k r)
theorem Along.mono {P P' : α → Prop} {p : Party α} (h : Along g ok P p) (e : ∀ a, P a → P' a) : Along g ok P' p := by
  induction p with
  | ret a => exact e a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with (z | y) | y
    exacts [ih _ h, fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Along.via {P : β → Prop} {q : Prog Oracle Oracle.Answer α} (h : NoDraw q) {k : α → Party β}
    (hk : Along g ok P (k (Hop.eval g q))) : Along g ok P (q.via ora >>= k) := by
  induction q with
  | ret a => exact hk
  | draw p f ih => exact h.elim
  | ask z f ih => exact ih _ (h _) hk
theorem Along.oracle {P : β → Prop} {z} {k : _ → Party β} (hk : Along g ok P (k (g z))) : Along g ok P (ora z >>= k) := hk
theorem Along.send {P : β → Prop} {a x} {k : _ → Party β} (h : ok a) (hk : Along g ok P (k ())) : Along g ok P (act (.send a x) >>= k) :=
  ⟨fun _ _ e => by cases e; exact h, fun _ => hk⟩
theorem Along.mu {P : β → Prop} {pk : PK} {msg} {k : Bytes → Party β}
    (hk : Along g ok P (k (take 64 (g (.hash (take 64 (g (.hash pk.encode)) ++ msg)))))) :
    Along g ok P (digest (ora <| .hash ·) pk msg >>= k) := hk
attribute [local irreducible] pick in
theorem Along.picked {P : β → Prop} {key : Key} {msg w} {k : Option Pick → Party β} (hk : Along g ok P (k (pickAt g key msg w))) :
    Along g ok P (pick (ora <| .hash ·) (g (.expandA key.1))
      (take 64 (g (.hash (take 64 (g (.hash (PK.encode ⟨key.1, g (.expandA key.1), key.2⟩))) ++ msg)))) w >>= k) := by
  rw [OnCore.pick_via]; exact Along.via (OnCore.noDraw_pick ..) hk

/-- No run of an attempt is new. -/
def Old (m₀ m : Machine) : Prop := ∀ n sid a msg c L, m.runs n = some (.online sid a msg c L) → m₀.runs n = some (.online sid a msg c L)
abbrev Still (g : Table) (ok : rounds.At → Prop) (m₀ : Machine) (p : Machine.Result) := Along g ok (fun r => Old m₀ r.2) p
theorem Old.set (h : Old m₀ m) {r : Option Run} (no : ∀ sid a msg c L, r ≠ some (.online sid a msg c L)) : Old m₀ (m.set n r) :=
  fun n' _ _ _ _ _ e => by
    by_cases c : n' = n
    · subst c; exact (no _ _ _ _ _ (by simpa only [Machine.set, update_self] using e)).elim
    · exact h _ _ _ _ _ _ ((update_of_ne c ..).symm.trans e)
theorem Old.fetch (h : Old m₀ m) {P : β → Prop} {sid t new} {k : Option Machine → Party β} (no : Along g ok P (k none))
    (yes : ∀ m', Old m₀ m' → Along g ok P (k (some m'))) : Along g ok P (m.fetch sid t new >>= k) := fun r => by
  cases r; exacts [no, yes _ h]
theorem Old.given (h : Old m₀ m) {y : Act rounds Val F} {k : Machine.Result} (hy : (∃ a, y = .release a) ∨ ∃ a, y = .passes a)
    (e : y.Ans = Prop) (hk : Still g ok m₀ k) : Still g ok m₀ (m.given (e ▸ act y) k) := by
  rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> refine ⟨nofun, fun r => ?_⟩ <;>
    (show Still g ok m₀ (if r then k else m.quiet); split_ifs; exacts [hk, h])
variable (none_ok : ∀ a : rounds.At, a.1.attempt = none → ok a) (h : Old m₀ m)
include none_ok h
theorem keying_still (sid t L) : Still g ok m₀ (m.keying i n sid t L) := by
  have next {L'} : Old m₀ (m.set n (Run.keying sid t L')) := h.set nofun
  unfold Machine.keying
  dsimp only
  split
  · exact .send (none_ok _ rfl) next
  · exact .send (none_ok _ rfl) next
  · exact ⟨nofun, fun _ => next⟩
  · exact h.given (.inl ⟨_, rfl⟩) rfl next
  · exact h.given (.inr ⟨_, rfl⟩) rfl (.oracle (.oracle (.send (none_ok _ rfl) next)))
  · exact .oracle (.oracle ⟨nofun, fun _ => next⟩)
  · split
    · refine h.given (.inr ⟨_, rfl⟩) rfl (.oracle ?_)
      split_ifs; exacts [h.set (r := none) nofun, h]
    · exact h.given (.inr ⟨_, rfl⟩) rfl (h.set (r := none) nofun)
  · exact h
theorem batch_still (sid t old x L) : Still g ok m₀ (m.batch i n sid t old x L) := by
  have next {L'} : Old m₀ (m.set n (Run.batch sid t old x L')) := h.set nofun
  unfold Machine.batch
  dsimp only
  split
  · exact .oracle (.send (none_ok _ rfl) next)
  · exact ⟨nofun, fun _ => next⟩
  · exact h.given (.inl ⟨_, rfl⟩) rfl next
  · exact h.given (.inr ⟨_, rfl⟩) rfl (h.set (r := none) nofun)
  · exact h
omit none_ok
theorem join_still (sid t x l L) : Still g ok m₀ (m.join n sid t x l L) := by
  unfold Machine.join
  split
  · refine h.given (.inr ⟨_, rfl⟩) rfl fun r => ?_
    cases r; exacts [h, Along.oracle (Old.set (m := { m with got := _ }) h nofun)]
  · refine h.given (.inr ⟨_, rfl⟩) rfl (.oracle ?_)
    split_ifs; exacts [h.set (r := none) nofun, h]
  · exact h
attribute [local irreducible] pick pickAt assemble digest Along Hop.eval in
theorem gather_still (key msg pub W Z) : Still g ok m₀ (m.gather n key msg pub W Z) := by
  unfold Machine.gather
  refine .oracle (.mu (.picked (key := key) ?_))
  generalize pickAt g key msg _ = r
  cases r with
  | none => unfold Machine.quiet Along; exact h
  | some p =>
    dsimp only
    rw [OnCore.assemble_via]
    refine .via (OnCore.noDraw_assemble ..) ?_
    unfold Along
    exact h.set (r := none) nofun
omit h

variable (g n m) (x : Command τ ⊕ In)
/-- A message of round 4 goes out in the step that reads the sum of round 3. -/
def Fourth (a : rounds.At) : Prop := ∀ k msg σ L, a.1.attempt = some (k, msg) → a.1.view = .sum σ :: L →
  ∃ p v W b, m.runs n = some (.online a.1.sid k msg (some p) [.v v, .W W]) ∧ x = .inr (.sum σ) ∧ m.loaded a.1.sid = some b ∧ .W W ∈ L
/-- A run of an attempt is old, starts on a request that the party takes, or goes on by one reply. -/
def Next (m' : Machine) : Prop := ∀ n' sid a msg c L, m'.runs n' = some (.online sid a msg c L) →
  m.runs n' = some (.online sid a msg c L) ∨ n' = n ∧
  ((c = none ∧ ∃ h S, x = .inl (.sign ⟨h, S, msg, .attempt sid a⟩) ∧ ∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∨
    ∃ c₀ L₀ y, m.runs n = some (.online sid a msg c₀ L₀) ∧ L = y :: L₀ ∧ ((c = c₀ ∧ ∀ W, y ≠ .W W) ∨ ∃ W b, y = .W W ∧ L₀ = [] ∧
      m.loaded sid = some b ∧ c = pickAt g b.hold.key msg (unpack W + pubDigits (g (.expandA b.hold.key.1)) ((m.got sid false).pub a))))
variable {g n m x}
theorem Old.next {m'} (h : Old m m') : Next g n m x m' := fun _ _ _ _ _ _ e => .inl (h _ _ _ _ _ _ e)
theorem next_set {m' : Machine} (e : m'.runs = m.runs) {sid a msg c L} (h : (c = none ∧ ∃ h S, x = .inl (.sign ⟨h, S, msg, .attempt sid a⟩) ∧
      ∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∨ ∃ c₀ L₀ y, m.runs n = some (.online sid a msg c₀ L₀) ∧ L = y :: L₀ ∧
      ((c = c₀ ∧ ∀ W, y ≠ .W W) ∨ ∃ W b, y = .W W ∧ L₀ = [] ∧ m.loaded sid = some b ∧
        c = pickAt g b.hold.key msg (unpack W + pubDigits (g (.expandA b.hold.key.1)) ((m.got sid false).pub a)))) :
    Next g n m x (m'.set n (Run.online sid a msg c L)) := fun n' _ _ _ _ _ q => by
  by_cases c : n' = n
  · subst c; cases (update_self ..).symm.trans q; exact .inr ⟨rfl, h⟩
  · exact .inl (e ▸ (update_of_ne c ..).symm.trans q)
attribute [local irreducible] pick pickAt digest Attempt.openW Attempt.openCheck Attempt.respond pubDigits vCoef vConst unpack in
theorem online_next {sid a msg c y L} (run : m.runs n = some (.online sid a msg c L)) :
    Along g (Fourth n m (.inr y)) (fun r => Next g n m (.inr y) r.2) (m.online i n sid a msg c (y :: L)) := by
  have same : Old m m := fun _ _ _ _ _ _ => id
  unfold Machine.online
  cases ld : m.loaded sid with
  | none => exact same.next
  | some b =>
    refine .oracle ?_
    dsimp only
    split
    · contradiction
    · rename_i W e; cases e
      refine .mu ?_
      rw [Attempt.openV, LawfulMonad.bind_assoc]
      refine .picked (key := b.hold.key) ?_
      cases pk : pickAt g b.hold.key msg _ with
      | none => exact (same.set (r := none) nofun).next
      | some p => exact .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inr ⟨_, _, _, run, rfl, .inr ⟨W, b, rfl, rfl, ld, pk.symm⟩⟩))
    · rename_i e; cases e
      exact .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inr ⟨_, _, _, run, rfl, .inl ⟨rfl, nofun⟩⟩))
    · rename_i e; cases e
      refine .send (fun _ _ _ _ q e => ?_) (same.set (r := none) nofun).next
      cases q; cases e
      exact ⟨_, _, _, b, run, rfl, ld, by simp⟩
    · exact same.next
attribute [local irreducible] Machine.gather Machine.keying Machine.join Machine.batch pick in
theorem step_next (x : Command τ ⊕ In) : Along g (Fourth n m x) (fun r => Next g n m x r.2) (m.step i n x) := by
  have same : Old m m := fun _ _ _ _ _ _ => id
  have no (a : rounds.At) (e : a.1.attempt = none) : Fourth n m x a := fun _ _ _ _ q => nomatch e.symm.trans q
  have up {p} (h : Still g (Fourth n m x) m p) : Along g (Fourth n m x) (fun r => Next g n m x r.2) p := h.mono fun _ => Old.next
  rcases x with c | y
  · show Along _ _ _ (m.start i n c)
    unfold Machine.start
    split
    · exact same.fetch same.next fun _ e => up (keying_still no e ..)
    · exact (same.set (by nofun)).next
    · split_ifs
      swap; · exact same.next
      exact same.fetch same.next fun _ e => up (keying_still no e ..)
    · split_ifs
      exacts [fun _ => same.next, same.next]
    · rename_i old _ _
      cases m.stored old with
      | none => exact same.next
      | some z => exact same.fetch same.next fun _ e => up (batch_still no e ..)
    · split_ifs with v
      swap; · exact same.next
      obtain ⟨b, ld, e⟩ := v.1
      unfold Machine.online
      rw [show Machine.loaded _ _ = _ from ld]
      exact .oracle ⟨nofun, fun _ => .send (fun _ _ _ _ _ e => nomatch e) (next_set rfl (.inl ⟨rfl, _, _, rfl, b, ld, e⟩))⟩
    · exact (same.set (by nofun)).next
    · exact same.next
  · unfold Machine.step
    dsimp only
    split
    · exact up (keying_still no same ..)
    · exact up (join_still same ..)
    · exact up (batch_still no same ..)
    · rename_i v; exact online_next v
    · exact up (gather_still same ..)
    · exact same.next
end Block.Late
