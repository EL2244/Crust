import Bridge.Proof.Contained
import Bridge.Toy
/-! Plays of a small machine in the common game: the goals can be won, enough approvals excuse a message, and a command naming another key voids the win. -/
noncomputable section
namespace Bridge.Toy
open Threshold Threshold.Moulin Skel Function Classical
open Common.Threshold (Command Note Log Config Move Goal Adversary Model)

/-- The entry step reports the empty key and writes a share. All other entries reply with one byte. -/
def toy : Machine XQ Bytes where
  blank _ _ := []
  view := id
  exec e _ _ := .ret (if e = .step then [.commit [5], .reply [] [1]] else [.reply [1] []])
def accept (_ _ _ : Bytes) : Orc (Option Bool) := .ret (some true)
abbrev S := scheme toy (fun _ : Unit => toy) toyW accept
abbrev M := model toy (fun _ : Unit => toy) toyW accept
abbrev home := com (Ξ := Unit) (plain toyW) 0
def make (i : Id) : Command (Names Unit) := .other (.make i, ())
def keygen (i : Id) : Command (Names Unit) := .keygen home (.start i .keygen 0 0 0 [] [], ())
def batch (i : Id) : Command (Names Unit) := .other (.start i .batch 0 0 0 [] [1], ())
def sign (k : Octets) : Command (Names Unit) := .sign ⟨⟨k, home⟩, ∅, [], .call 2 .begin [] [], ()⟩
def leave (i : Id) : Command (Names Unit) := .reshare ⟨[], home⟩ home (.start i .leave 0 0 0 [] [2], ())
def join (i : Id) : Command (Names Unit) := .reshare ⟨[], home⟩ home (.start i .join 0 0 0 [] [2], ())
/-- A message to the key generation of party i. -/
abbrev message (i : ℕ) : Move S := .step (0, i) 1 (.inr (.call 1 .step [] [], ()))
abbrev tell (i run : ℕ) (c : Command (Names Unit)) : Move S := .step (0, i) run (.inl c)
/-- Parties 0 and 1 make keys, party 2 claims one, both honest parties start a key generation, end it on a message and start a batch, and the parties l get a command
to sign the empty message that names the key k. The forgery is on this message under the empty key. -/
def adversary (k : Octets) (l : List ℕ) : Adversary S (Forged Unit) := fun _ =>
  ([tell 0 0 (make (0, 0)), tell 1 0 (make (0, 1)), .ideal (some (0, 2)) (.claim (.replicate ekLen 0)), tell 0 1 (keygen (0, 0)),
    tell 1 1 (keygen (0, 1)), message 0, message 1, tell 0 2 (batch (0, 0)), tell 1 2 (batch (0, 1))] ++ l.map (tell · 3 (sign k))).foldr
    (fun x r => .ask x fun _ => r) (.ret ⟨⟨[], home⟩, [], []⟩)
/-- Party 0 generates the key and leaves it in a resharing, and party 1, which holds no share, joins on the name that party 0 wrote. -/
def mover : Adversary S (Forged Unit) := fun _ =>
  [tell 0 0 (make (0, 0)), tell 1 0 (make (0, 1)), .ideal (some (0, 2)) (.claim (.replicate ekLen 0)), tell 0 1 (keygen (0, 0)), message 0,
    tell 0 2 (leave (0, 0)), tell 1 2 (join (0, 1))].foldr (fun x r => .ask x fun _ => r) (.ret ⟨⟨[], home⟩, [], []⟩)
abbrev chance (win : Goal S (Forged Unit)) (k : Octets) (l : List ℕ) : ℝ := M.adv rom (corrupt toyW) win (adversary k l)

/-! ## Programs whose result is sure -/
section
variable {Q α β τ : Type} {R : Q → Type}
def Always (φ : α → Prop) : Common.Prog Q R α → Prop
  | .ret a => φ a
  | .draw p k => ∀ b ∈ p.support, Always φ (k b)
  | .ask _ k => ∀ y, Always φ (k y)
theorem Always.bind {φ : α → Prop} {ψ : β → Prop} {p : Common.Prog Q R α} {f : α → Common.Prog Q R β} (h : Always φ p)
    (k : ∀ a, φ a → Always ψ (f a)) : Always ψ (p.bind f) := by
  induction p with
  | ret a => exact k a h
  | draw p _ ih => exact fun b m => ih b (h b m)
  | ask x _ ih => exact fun y => ih y (h y)
theorem Always.support {φ : α → Prop} {p : Common.Prog Q R α} (h : Always φ p) (o : (x : Q) → τ → PMF (R x × τ)) (s) :
    ∀ r ∈ (Common.lawWith o p s).support, φ r.1 := by
  induction p generalizing s with
  | ret a => intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw p _ ih => intro r m; obtain ⟨b, m, m'⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b m) s r m'
  | ask x _ ih => intro r m; obtain ⟨b, -, m'⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih _ (h _) _ r m'
theorem Always.law {φ : α → Prop} {p : Common.Prog Q R α} (h : Always φ p) (E : Common.Env Q R) : ∀ a ∈ (E.law p).support, φ a := by
  intro a m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact h.support _ s r m'
theorem Always.one {p : Common.Prog Q R Prop} (h : Always id p) (E : Common.Env Q R) : E.Pr p = 1 := by
  have : (E.law p).support = {True} := Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a m => eq_true (h.law E a m)⟩
  rw [Common.Env.Pr, (PMF.apply_eq_one_iff ..).2 this, ENNReal.toReal_one]
theorem Always.zero {p : Common.Prog Q R Prop} (h : Always Not p) (E : Common.Env Q R) : E.Pr p = 0 := by
  rw [Common.Env.Pr, (PMF.apply_eq_zero_iff ..).2 fun m => h.law E _ m trivial, ENNReal.toReal_zero]
end

/-! ## The states of the play -/

/-- The runs begun, the runs that noted the key, the keys, the parties with a share, the processes with their kind, and the parties that answered under another key. -/
structure At (g : Config S) (begun : List (Id × ℕ × Command (Names Unit))) (noted : List (Id × ℕ)) (K : Id → Option Bytes) (H : List Id)
    (B : List (Id × ℕ × Entry)) (X : List Id) : Prop where
  bad : ∀ i, g.log.Corrupt i ↔ i.2 = 2
  st : ∀ i n c, g.log.Started i n c ↔ (i, n, c) ∈ begun
  no : ∀ i n y, g.log.Noted i n y ↔ (i, n) ∈ noted ∧ y = .key []
  keys : g.shared.keys = K
  files : ∀ i, (g.state i).files = if i ∈ H then [(i, [], [1])] else []
  procs : ∀ i n p, (g.state i).procs n = some p → ∃ c, (i, n, c) ∈ begun
  written : ∀ i ∈ H, (i, []) ∈ g.shared.written
  live : ∀ x ∈ B, ∃ p, (g.state x.1).procs x.2.1 = some p ∧ p.who = x.1 ∧ p.task.e = x.2.2 ∧ (x.2.2 = .batch → p.task.msg = [1])
  mis : ∀ i, (g.state i).misnamed ↔ i ∈ X
variable {g : Config S} {St No K H B X} {i : Id} {α : Type} {φ : α → Prop}

theorem At.next (h : At g St No K H B X) {n x} {k : Move.Reply (S := S) (.step i n x) × Config S → _} {ψ : World Bytes → Prop}
    (hi : i.2 ≠ 2) (n1 : (i, handle n (move x).1) ∉ No) (n2 : x.isLeft → ∀ c', (i, n, c') ∉ St)
    (n3 : ∀ o ∈ coins (move x).1, ∀ n' c', (i, n', c') ∈ St → o ∉ coins (move (.inl c')).1) (f : Fits (plain toyW) i n x)
    (t : Always (fun r => ∃ a u, r = some (a, u) ∧ ψ u)
      (up (step toy (plain toyW) ((g.state i).world i g.shared (handle n (move x).1)) (aimed 0 (move x).1))))
    (go : ∀ r a u, ψ u → Always φ (k (r, after g i n x a u))) : Always φ ((M.answer (.step i n x) g).bind k) := by
  rw [answer_step ⟨mt (h.bad i).1 hi, ⟨fun k e => n1 ((h.no ..).1 e).1, fun o e n' c' s => n3 o e n' c' ((h.st ..).1 s)⟩,
    fun l c' s => n2 l c' ((h.st ..).1 s)⟩ f]
  intro _ _
  dsimp only
  rw [assoc]
  exact t.bind fun _ ⟨a, u, e, p⟩ => e ▸ go _ a u p
theorem At.own (h : At g St No K H B X) (n) : ((g.state i).world i g.shared n).files.filter (·.1 = i) = if i ∈ H then [(i, [], [1])] else [] := by
  simp only [Party.world, h.files, List.filter_append]
  rw [List.filter_eq_nil_iff (l := List.map _ (List.filter _ _)) |>.2 (by simp; aesop), List.append_nil]
  split <;> simp
theorem At.none (h : At g St No K H B X) {n} (n2 : ∀ c', (i, n, c') ∉ St) : (g.state i).procs n = none := by
  cases e : (g.state i).procs n with
  | none => rfl
  | some p => obtain ⟨c, k⟩ := h.procs _ _ _ e; exact absurd k (n2 c)
theorem At.after (h : At g St No K H B X) {n x a u No' H' B' X'}
    (e1 : ∀ j m y, (j = i ∧ m = n ∧ y ∈ notes (Ξ := Unit) (u.procs.getLast?.map fun p => (p.task.e, toy.view p.store))) ∨ ((j, m) ∈ No ∧ y = .key []) ↔
      (j, m) ∈ No' ∧ y = .key [])
    (e2 : u.files.filter (·.1 = i) = if i ∈ H' then [(i, [], [1])] else []) (e3 : ∀ j ≠ i, j ∈ H' ↔ j ∈ H)
    (e4 : ∃ c', (i, handle n (move x).1, c') ∈ (x.getLeft?.map (i, n, ·)).toList ++ St)
    (e5 : ∀ y ∈ B', (y ∈ B ∧ ¬ (y.1 = i ∧ handle n (move x).1 = y.2.1)) ∨ y.1 = i ∧ handle n (move x).1 = y.2.1 ∧
      ∃ p, u.procs.getLast? = some p ∧ p.who = i ∧ p.task.e = y.2.2 ∧ (y.2.2 = .batch → p.task.msg = [1]))
    (e6 : (i ∈ X ∨ ∃ r, x = .inl (.sign r) ∧ ∃ y ∈ u.begun, y.2.2.1 ≠ Octets.nat r.share.key) ↔ i ∈ X') (e7 : ∀ j ≠ i, j ∈ X' ↔ j ∈ X) :
    At (after g i n x a u) ((x.getLeft?.map (i, n, ·)).toList ++ St) No' (update K i (u.ek i)) H' B' X' := by
  refine ⟨fun j => corrupt_add.trans (h.bad j), fun j m c' => started_add.trans ?_, fun j m y => noted_add.trans ?_, by simp [Bridge.after, h.keys],
    fun j => ?_, fun j m p e => ?_, fun j hj => ?_, fun ⟨j, m, k⟩ hj => ?_, fun j => ?_⟩
  · cases x <;> simp [h.st, eq_comm]
  · rw [h.no, e1]
  · by_cases e : j = i
    · subst e; simp [Bridge.after, e2]
    · simp [Bridge.after, e, h.files, e3 j e]
  · by_cases z : j = i ∧ m = handle n (move x).1
    · obtain ⟨rfl, rfl⟩ := z; exact e4
    · refine (h.procs j m p ?_).imp fun _ => List.mem_append_right _
      by_cases z' : j = i
      · subst z'; simpa [Bridge.after, update_of_ne fun q => z ⟨rfl, q⟩] using e
      · simpa [Bridge.after, z'] using e
  · by_cases e : j = i
    · subst e; simp [Bridge.after, e2, hj]
    · exact List.mem_append_right _ (h.written j ((e3 j e).1 hj))
  · rcases e5 _ hj with ⟨q, z⟩ | ⟨z', z, p, e⟩
    · obtain ⟨p, e⟩ := h.live _ q
      refine ⟨p, ?_, e.2⟩
      by_cases z' : j = i
      · subst z'; simpa [Bridge.after, update_of_ne fun q => z ⟨rfl, Eq.symm q⟩] using e.1
      · simpa [Bridge.after, z'] using e.1
    · dsimp only at z z'; subst z'; exact ⟨p, by simp [Bridge.after, z, e.1], e.2⟩
  · by_cases e : j = i
    · subst e; simpa [Bridge.after, h.mis] using e6
    · simp [Bridge.after, e, h.mis, e7 j e]

theorem honest {j : ℕ} (hj : j < 2) : Honest (plain toyW) (0, j) := by simp [Honest, plain, toyW]; omega
variable {j : ℕ}
theorem At.make (h : At g St No K H B X) {k} (hj : j < 2) (n1 : ((0, j), 0) ∉ No) (n2 : ∀ c', ((0, j), 0, c') ∉ St) (hK : K (0, j) = .none) (hB : ∀ y ∈ B, y.2.1 ≠ 0)
    (go : ∀ r g, At g (((0, j), 0, make (0, j)) :: St) No (update K (0, j) (some [1])) H B X → Always φ (k (r, g))) :
    Always φ ((M.answer (tell j 0 (make (0, j))) g).bind k) := by
  refine h.next (ψ := fun u => u.procs = [] ∧ u.begun = [] ∧ u.ek (0, j) = some [1] ∧ u.files = ((g.state (0, j)).world (0, j) g.shared 0).files)
    (by simp; omega) n1 (fun _ => n2) nofun rfl ?_ fun r a u ⟨p1, p2, p3, p4⟩ => go _ _ ?_
  · show Always _ (up (step toy _ ((g.state (0, j)).world (0, j) g.shared 0) (.make (0, j))))
    simp only [step]
    rw [if_pos (And.intro (honest hj) (show ((g.state (0, j)).world (0, j) g.shared 0).ek (0, j) = .none by rw [Party.world, h.keys]; exact hK))]
    rw [up, Always]
    rintro (_ | ys) m
    · exact absurd (by show weight _ .none = 0; simp [weight, mass_make]) m
    · exact ⟨_, _, rfl, by simp [Party.world, h.none n2], rfl, by simp [upd_eq, replies], rfl⟩
  · rw [← p3]
    exact h.after (by simp [p1, notes]) (p4 ▸ h.own 0) (fun _ _ => .rfl) ⟨_, .head _⟩ (fun _ m => .inl ⟨m, fun z => hB _ m z.2.symm⟩)
      (by simp [p2]) fun _ _ => .rfl
theorem At.claim (h : At g St No K H B X) {k} (hK : K (0, 2) = .none)
    (go : ∀ r g, At g St No (update K (0, 2) (some (Octets.nat (.replicate ekLen 0)))) H B X → Always φ (k (r, g))) :
    Always φ ((M.answer (.ideal (some (0, 2)) (.claim (.replicate ekLen 0))) g).bind k) := by
  have b : g.log.Corrupt (0, 2) := (h.bad _).2 rfl
  simp only [Model.answer]
  rw [if_pos (by rintro _ ⟨⟩; exact b)]
  refine go _ _ { h with keys := ?_, written := ?_ } <;> simp only [Board.serve, h.keys] <;> rw [if_pos ⟨b, hK, List.length_replicate⟩]
  exact h.written
theorem At.descr (h : At g St No K H B X) (hK : ∀ x < 3, (K (0, x)).isSome) (n) :
    ∃ d, ((g.state i).world i g.shared n).comDescr (plain toyW) 0 = some d := by
  obtain ⟨k0, e0⟩ := Option.isSome_iff_exists.1 (hK 0 (by decide))
  obtain ⟨k1, e1⟩ := Option.isSome_iff_exists.1 (hK 1 (by decide))
  obtain ⟨k2, e2⟩ := Option.isSome_iff_exists.1 (hK 2 (by decide))
  exact ⟨head (plain toyW) 0 ++ [k0, k1, k2].flatten, by simp [World.comDescr, Party.world, h.keys, plain, toyW, List.range_succ, e0, e1, e2]⟩
/-- A start on which the board and the disk give an input begins a process. -/
theorem At.start (h : At g St No K H B X) {n c e co} {k : Move.Reply (tell j n c) × Config S → _} (hc : move (.inl c) = (.start (0, j) e 0 0 0 [] co, ())) (f : Fits (plain toyW) (0, j) n (.inl c))
    (he : e ≠ .step) (hj : j < 2) (n1 : ((0, j), n) ∉ No) (n2 : ∀ c', ((0, j), n, c') ∉ St)
    (n3 : ∀ n' c', ((0, j), n', c') ∈ St → co ∉ coins (move (.inl c')).1) (hB : ∀ y ∈ B, ¬ (y.1 = (0, j) ∧ n = y.2.1)) (hK : K (0, j) = some [1])
    (inp : ∃ d, ((g.state (0, j)).world (0, j) g.shared n).input (plain toyW) (0, j) e 0 (Octets.nat []) = some d ∧ (e = .batch → d.1 = []))
    (go : ∀ r g, At g (((0, j), n, c) :: St) No K H (((0, j), n, e) :: B) X → Always φ (k (r, g))) :
    Always φ ((M.answer (tell j n c) g).bind k) := by
  have hn : handle n (move (Ξ := Unit) (.inl c)).1 = n := by rw [hc]; rfl
  refine h.next (ψ := fun u => (∃ p, u.procs = [p] ∧ p.store = [] ∧ p.who = (0, j) ∧ p.task.e = e ∧ (e = .batch → p.task.msg = [1])) ∧
      u.begun = [] ∧ u.ek = K ∧ u.files = ((g.state (0, j)).world (0, j) g.shared n).files)
    (by simp; omega) (by rwa [hn]) (fun _ => n2) (by rw [hc]; rintro _ ⟨⟩; exact n3) f ?_ fun r a u ⟨⟨p, p0, ps, p1⟩, p2, p3, p4⟩ => go _ _ ?_
  · obtain ⟨d, hd, hb⟩ := inp
    have ek : ((g.state (0, j)).world (0, j) g.shared n).ek (0, j) = some [1] := by rw [Party.world, h.keys]; exact hK
    rw [hn, hc]
    simp only [aimed, step, hd, ek, if_pos (honest hj), World.run, toy, if_neg he]
    refine ⟨_, _, rfl, ⟨_, by simp [Party.world, h.none n2]; rfl, rfl, rfl, rfl, fun z => by simp [hb z]⟩, ?_, h.keys, by simp [replies]⟩
    cases e <;> simp [Party.world]
  · have q := h.after (n := n) (x := .inl c) (a := a) (u := u) (No' := No) (H' := H) (B' := ((0, j), n, e) :: B) (X' := X)
      (by cases e <;> simp [p0, p1.2.1, ps, notes, toy]) (p4 ▸ h.own n) (fun _ _ => .rfl) ⟨c, by rw [hn]; exact .head _⟩
      (fun y m => by
        rw [hn]
        rcases List.mem_cons.1 m with rfl | m
        exacts [.inr ⟨rfl, rfl, p, by simp [p0], p1⟩, .inl ⟨m, hB y m⟩])
      (by simp [p2]) fun _ _ => .rfl
    rwa [p3, update_eq_self] at q
theorem At.keygen (h : At g St No K H B X) (hK : ∀ x < 3, (K (0, x)).isSome) (n) :
    ∃ d, ((g.state i).world i g.shared n).input (plain toyW) (0, j) .keygen 0 (Octets.nat []) = some d ∧ (Entry.keygen = .batch → d.1 = []) := by
  obtain ⟨d, e⟩ := h.descr (i := i) hK n
  exact ⟨_, by simp only [World.input, e]; rfl, nofun⟩
theorem At.batch (h : At g St No K H B X) (hH : i ∈ H) (n) :
    ∃ d, ((g.state i).world i g.shared n).input (plain toyW) i .batch 0 (Octets.nat []) = some d ∧ (Entry.batch = .batch → d.1 = []) :=
  ⟨([], [1]), by simp [World.input, Party.world, h.files, hH, Octets.nat], fun _ => rfl⟩
theorem At.leave (h : At g St No K H B X) (hK : ∀ x < 3, (K (0, x)).isSome) (hH : i ∈ H) (n) :
    ∃ d, ((g.state i).world i g.shared n).input (plain toyW) i .leave 0 (Octets.nat []) = some d ∧ (Entry.leave = .batch → d.1 = []) := by
  obtain ⟨d, e⟩ := h.descr (i := i) hK n
  obtain ⟨d', e', -⟩ := h.batch hH n
  simp only [World.input] at e'
  exact ⟨_, by simp only [World.input, e, e']; rfl, nofun⟩
theorem At.join (h : At g St No K H B X) (hK : ∀ x < 3, (K (0, x)).isSome) (hH : (0, 0) ∈ H) (n) :
    ∃ d, ((g.state (0, 1)).world (0, 1) g.shared n).input (plain toyW) (0, 1) .join 0 (Octets.nat []) = some d ∧ (Entry.join = .batch → d.1 = []) := by
  obtain ⟨d, e⟩ := h.descr (i := (0, 1)) hK n
  refine ⟨(1 :: d ++ d, []), ?_, nofun⟩
  · simp only [World.input, e]
    rw [if_neg]; · rfl
    exact List.ne_nil_of_mem (a := ((0, 0), [], [])) (List.mem_filter.2 ⟨List.mem_append_right _
      (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h.written _ hH, by simp⟩, rfl⟩), by simp [Octets.nat]⟩)
theorem At.message (h : At g St No K H B X) {k} (hj : j < 2) (n1 : ((0, j), 1) ∉ No) (hH : (0, j) ∉ H) (hB : ((0, j), 1, .keygen) ∈ B)
    (hB' : ∀ y ∈ B, y.2.2 = .keygen)
    (go : ∀ r g, At g St (((0, j), 1) :: No) K ((0, j) :: H) B X → Always φ (k (r, g))) :
    Always φ ((M.answer (message j) g).bind k) := by
  obtain ⟨q, q0, q1, q2, -⟩ := h.live _ hB
  refine h.next (ψ := fun u => (∃ p, u.procs = [p] ∧ p.who = (0, j) ∧ p.task.e = .keygen ∧ p.store = [5]) ∧ u.begun = [] ∧ u.ek = K ∧
      u.files = ((0, j), [], [1]) :: ((g.state (0, j)).world (0, j) g.shared 1).files)
    (by simp; omega) n1 nofun nofun ⟨rfl, nofun⟩ ?_ fun r a u ⟨⟨p, p0, pw, p1, p1'⟩, p2, p3, p4⟩ => go _ _ ?_
  · have e : ((g.state (0, j)).world (0, j) g.shared 1).procs = [q] := by simp [Party.world, show (g.state (0, j)).procs 1 = _ from q0]
    simp only [move, aimed, step, handle, e, List.getElem?_cons_zero]
    rw [if_pos (by simp), World.run, show toy.exec _ _ _ = .ret [.commit [5], .reply [] [1]] from congrArg _ (if_pos rfl)]
    refine ⟨_, _, rfl, ⟨_, rfl, ?_⟩, by simp [Party.world], h.keys, by simp [replies, show q.who = _ from q1]⟩
    repeat' split
    all_goals exact ⟨q1, q2, rfl⟩
  · have : notes (Ξ := Unit) (u.procs.getLast?.map fun p => (p.task.e, toy.view p.store)) = [.key []] := by
      have x : ∃ k : Octets, ([5] : Bytes).take (P.pkLen + 1) = 5 :: k.nat := ⟨[], by simp [Octets.nat]⟩
      have : x.choose = [] := List.map_eq_nil_iff.1 ((List.cons.inj x.choose_spec).2.symm.trans List.take_nil)
      simp only [p0, List.getLast?_singleton, Option.map_some, p1, p1', toy, id, notes, dif_pos x]
      exact congrArg (fun k => [Note.key k]) this
    have z := h.after (i := (0, j)) (n := 1) (x := .inr (.call 1 .step [] [], ())) (a := a) (u := u) (No' := ((0, j), 1) :: No) (H' := (0, j) :: H)
      (B' := B) (X' := X) (by simp [this, or_and_right, and_assoc]) (by simp [p4, List.filter_cons, h.own, hH]) (fun _ e => by simp [e])
      (h.procs _ _ _ q0)
      (fun y m => by
        by_cases e : y.1 = (0, j) ∧ 1 = y.2.1
        exacts [.inr ⟨e.1, e.2, p, by simp [p0], pw, p1.trans (hB' y m).symm, by simp [hB' y m]⟩, .inl ⟨m, e⟩])
      (by simp [p2]) fun _ _ => .rfl
    rwa [p3, update_eq_self] at z
theorem At.sign (h : At g St No K H B X) (key : Octets) {k} (hj : j < 2) (n1 : ((0, j), 2) ∉ No) (n2 : ∀ c', ((0, j), 3, c') ∉ St)
    (hB : ((0, j), 2, .batch) ∈ B) (hB' : ∀ y ∈ B, y.2.1 = 2 → y.2.2 = .batch)
    (go : ∀ r g, At g (((0, j), 3, Toy.sign key) :: St) No K H B (if key = [] then X else (0, j) :: X) → Always φ (k (r, g))) :
    Always φ ((M.answer (tell j 3 (Toy.sign key)) g).bind k) := by
  obtain ⟨q, q0, q1, q2, q3⟩ := h.live _ hB
  replace q3 := q3 rfl
  dsimp only at q0 q1 q2
  refine h.next (ψ := fun u => (∃ p, u.procs = [p] ∧ p.who = (0, j) ∧ p.task.e = .batch ∧ p.task.msg = [1]) ∧
      (∃ y, u.begun = [y] ∧ y.2.2.1 = []) ∧ u.ek = K ∧ u.files = ((g.state (0, j)).world (0, j) g.shared 2).files)
    (by simp; omega) n1 (fun _ => n2) nofun ⟨rfl, rfl⟩ ?_ fun r a u ⟨⟨p, p0, p1⟩, ⟨y, p2, p2'⟩, p3, p4⟩ => go _ _ ?_
  · have e : ((g.state (0, j)).world (0, j) g.shared 2).procs = [q] := by simp [Party.world, q0]
    simp only [Toy.sign, move, aimed, step, handle, e, List.getElem?_cons_zero]
    rw [if_pos (by simp)]
    refine ⟨_, _, rfl, ⟨_, rfl, ?_⟩, ⟨_, by simp [replies, q2, Party.world]; rfl, by simp [q3]⟩, h.keys, by simp [replies]⟩
    repeat' split
    all_goals exact ⟨q1, q2, q3⟩
  · have z := h.after (n := 3) (x := .inl (Toy.sign key)) (a := a) (u := u) (No' := No) (H' := H) (B' := B) (X' := if key = [] then X else (0, j) :: X)
      (by simp [p0, p1.2.1, notes]) (p4 ▸ h.own 2) (fun _ _ => .rfl) ((h.procs _ _ _ q0).imp fun _ => .tail _)
      (fun y m => by
        by_cases e : y.1 = (0, j) ∧ 2 = y.2.1
        exacts [.inr ⟨e.1, e.2, p, by simp [p0], p1.1, p1.2.1.trans (hB' y m e.2.symm).symm, fun _ => p1.2.2⟩, .inl ⟨m, e⟩])
      (by by_cases e : key = [] <;> simp [p2, p2', Toy.sign, e, Octets.nat]) fun _ e => by split <;> simp [e]
    rwa [p3, update_eq_self] at z

/-- The state after the set-up, the key generation and the starts of the batches. -/
abbrev ready : List (Id × ℕ × Command (Names Unit)) := [((0, 1), 2, batch (0, 1)), ((0, 0), 2, batch (0, 0)), ((0, 1), 1, keygen (0, 1)),
  ((0, 0), 1, keygen (0, 0)), ((0, 1), 0, make (0, 1)), ((0, 0), 0, make (0, 0))]
def Ends (k : Octets) (l : List ℕ) (g : Config S) : Prop := ∃ K H B, At g (l.reverse.map (fun i => ((0, i), 3, sign k)) ++ ready)
  [((0, 1), 1), ((0, 0), 1)] K H B (if k = [] then [] else l.reverse.map (0, ·))
abbrev keys : Id → Option Bytes :=
  update (update (update (fun _ => .none) (0, 0) (some [1])) (0, 1) (some [1])) (0, 2) (some (Octets.nat (.replicate ekLen 0)))
theorem keys_some : ∀ x < 3, (keys (0, x)).isSome := by intro x hx; interval_cases x <;> simp
theorem first : At (⟨⟨(), (corrupt toyW).toList.map .corrupt⟩, fun _ => {}, ⟨fun _ => .none, []⟩⟩ : Config S) [] [] (fun _ => .none) [] [] [] :=
  ⟨fun i => (good_start.bad i).trans (by simp [toyW]), by simp [Log.Started], by simp [Log.Noted], rfl, fun _ => rfl, nofun, nofun, nofun, by simp⟩
theorem play {k l} (hl : l = [0] ∨ l = [0, 1]) {win : Goal S (Forged Unit)} {φ}
    (h : ∀ g, Ends k l g → Always φ (win ⟨⟨[], home⟩, [], []⟩ g)) : Always φ (M.game (corrupt toyW) win (adversary k l)) := by
  have h0 := first
  rw [game_eq]
  generalize (⟨_, _, _⟩ : Config S) = g at h0
  simp only [adversary, List.cons_append, List.nil_append, List.foldr_cons, Common.Prog.serve, assoc]
  refine h0.make (by decide) (by simp) (by simp) rfl nofun fun _ g h1 => h1.make (by decide) (by simp) (by simp) (by simp) nofun fun _ g h2 =>
    h2.claim (by simp) fun _ g h3 => ?_
  refine h3.start rfl ⟨rfl, rfl⟩ nofun (by decide) (by simp) (by simp) (by simp +contextual [or_imp, make, move, coins]) (by simp) (by simp)
    (h3.keygen keys_some _) fun _ g h4 => h4.start rfl ⟨rfl, rfl⟩ nofun (by decide) (by simp) (by simp)
    (by simp +contextual [or_imp, make, move, coins]) (by simp) (by simp) (h4.keygen keys_some _) fun _ g h5 => ?_
  refine h5.message (by decide) (by simp) (by simp) (by simp) (by simp) fun _ g h5 =>
    h5.message (by decide) (by simp) (by simp) (by simp) (by simp) fun _ g h5 => ?_
  refine h5.start rfl rfl nofun (by decide) (by simp) (by simp) (by simp +contextual [or_imp, make, keygen, move, coins]) (by simp) (by simp)
    (h5.batch (by simp) _) fun _ g h6 => h6.start rfl rfl nofun (by decide) (by simp) (by simp)
    (by simp +contextual [or_imp, make, keygen, move, coins]) (by simp) (by simp) (h6.batch (by simp) _) fun _ g h7 => ?_
  rcases hl with rfl | rfl <;> simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Common.Prog.serve, assoc] <;>
    refine h7.sign k (by decide) (by simp) (by simp) (by simp) (by simp) fun _ g h8 => ?_
  · exact h g ⟨_, _, _, h8⟩
  · refine h8.sign k (by decide) (by simp) (by simp) (by simp) (by simp) fun _ g h9 => h g ?_
    unfold Ends
    by_cases e : k = [] <;> simp only [e, if_true, if_false] at h9 ⊢ <;> exact ⟨_, _, _, h9⟩

variable {k : Octets} {l : List ℕ}
theorem Ends.born (h : Ends k l g) : g.log.Born ⟨[], home⟩ := by
  obtain ⟨_, _, _, h⟩ := h
  exact .inr ⟨(0, 0), by simp [com, plain, toyW], _, rfl, 1, _, (h.st _ _ (keygen (0, 0))).2 (by simp), (h.no ..).2 (by simp)⟩
theorem Ends.approved (h : Ends k l g) {c r} : g.log.Approved c r ↔ (c.1 = 0 ∧ c.2 ∈ l) ∧ .sign r = sign k := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨d, j⟩ := c
  simp [Log.Approved, Log.Party, h.st, make, keygen, batch]
  aesop
theorem Ends.honest (h : Ends k l g) {s c} : ¬ M.Honest g.log s c ↔ c.2 = 2 := by
  obtain ⟨_, _, _, h⟩ := h; rw [honest_iff, not_not, h.bad]
theorem Ends.still (h : Ends k l g) {i n a b c} : ¬ g.log.Started i n (.reshare a b c) := by
  obtain ⟨_, _, _, h⟩ := h; simp [h.st, make, keygen, batch, sign]
theorem Ends.named (h : Ends k l g) (hl : 0 ∈ l) : (∀ i, ¬ (g.state i).misnamed) ↔ k = [] := by
  obtain ⟨_, _, _, h⟩ := h
  by_cases e : k = [] <;> simp only [h.mis, e, if_true, if_false, List.not_mem_nil, not_false_eq_true, implies_true, iff_false]
  exact fun z => z (0, 0) (by simpa using hl)
theorem Ends.fresh (h : Ends k l g) (e : k ≠ [] ∨ 1 ∉ l) (d) : ¬ M.Trivial g.log g.log.Approved false ⟨[], com (plain toyW) d⟩ [] 1 := fun z => by
  have : 3 ≤ ({(d, 0), (d, 2)} : Finset Id).card := le_trans z (Finset.card_le_card fun c m => by
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 m
    have : j < 3 := Finset.mem_range.1 hj
    interval_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    obtain ⟨r, ⟨z1, -⟩, z2⟩ | z := z
    · obtain ⟨⟨-, z4⟩, z3⟩ := h.approved.1 z2
      cases z3
      exact e.elim (absurd (congrArg (·.key) z1)) (absurd z4)
    · cases h.honest.1 z)
  have := Finset.card_le_two (a := ((d, 0) : Id)) (b := (d, 2))
  omega
theorem Ends.excused (h : Ends [] [0, 1] g) : M.Trivial g.log g.log.Approved false ⟨[], home⟩ [] 1 := by
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := (home).parties) fun c m => Finset.mem_filter.2 ⟨m, ?_⟩)
  · show 3 = ((Finset.range 3).image fun j => ((0 : Moulin.Num), j)).card
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective _), Finset.card_range]
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 m
    have : j < 3 := Finset.mem_range.1 hj
    by_cases e : j = 2
    · exact .inr (h.honest.2 e)
    · exact .inl ⟨_, ⟨rfl, rfl⟩, h.approved.2 ⟨⟨rfl, by simp; omega⟩, rfl⟩⟩
theorem Ends.protects (h : Ends k l g) : M.Protects g.log true ⟨[], home⟩ := by
  have one (p : Id → Prop) (hp : ∀ c, ¬ p c) : Finset.card {c ∈ (home).parties | p c ∨ ¬ M.Honest g.log ⟨[], home⟩ c} ≤ 1 :=
    le_trans (Finset.card_le_card (t := {(0, 2)}) fun c m => by
      obtain ⟨m, z⟩ := Finset.mem_filter.1 m
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 m
      cases h.honest.1 (z.resolve_left (hp _)); simp) (by simp)
  refine ⟨h.born, fun s r => ?_⟩
  have : s = ⟨[], home⟩ := by
    induction r with
    | first => rfl
    | next _ a ih =>
      subst ih
      obtain ⟨aux, a⟩ := a
      exact absurd (le_trans a (one _ fun c ⟨_, _, _, z⟩ => h.still z)) (by decide)
  subst this
  have := one (fun _ => False) fun _ => id
  simp only [false_or] at this
  exact ⟨lt_of_le_of_lt (by convert this) (show 1 < 3 by decide), le_trans (by convert this) (le_refl 1)⟩

/-! ## The claims -/

/-- The premises of Contained hold for the small machine and each of these adversaries. -/
theorem premises (k l) : Family toy (fun _ : Unit => toy) ∧ (∀ a b c, Whole (accept a b c)) ∧ (∀ d, (toyW d).Fit) ∧
    Rational (adversary k l (Bridge.first toyW)) := by
  refine ⟨fun _ => ⟨rfl, fun _ _ _ => trivial⟩, fun _ _ _ => trivial, fun _ => by simp [Com.Fit, toyW] <;> decide, ?_⟩
  unfold adversary
  generalize (_ ++ _ : List (Move S)) = x
  induction x with
  | nil => trivial
  | cons _ _ ih => exact fun _ => ih
/-- With one approval, which with the corrupt party stays below the threshold, both goals are won. -/
theorem reached : chance (named _ _ _ _ (unexcused _ _ _ _)) [] [0] = 1 ∧ chance (named _ _ _ _ (atHome _ _ _ _)) [] [0] = 1 := by
  refine ⟨(play (.inl rfl) fun g h => ?_).one _, (play (.inl rfl) fun g h => ?_).one _⟩
  · exact ⟨⟨⟨_, rfl, nofun⟩, h.born, h.fresh (by simp)⟩, (h.named (by simp)).2 rfl⟩
  · refine ⟨⟨⟨⟨⟨_, rfl, nofun⟩, h.protects⟩, fun s r => ?_⟩, fun c r a _ _ => by cases (h.approved.1 a).2; rfl⟩, (h.named (by simp)).2 rfl⟩
    cases r with
    | first => exact h.fresh (by simp) 0
    | next _ _ _ z => obtain ⟨_, _, _, _, z, -⟩ := z; exact absurd z h.still
/-- With two approvals both goals are lost, and no party has answered under another key. -/
theorem excused : chance (unexcused _ _ _ _) [] [0, 1] = 0 ∧ chance (atHome _ _ _ _) [] [0, 1] = 0 ∧
    chance (named _ _ _ _ fun _ _ => pure True) [] [0, 1] = 1 := by
  refine ⟨(play (.inr rfl) fun g h => ?_).zero _, (play (.inr rfl) fun g h => ?_).zero _, (play (.inr rfl) fun g h => ?_).one _⟩
  exacts [fun z => z.2.2 0 h.excused, fun z => z.1.2 _ .first h.excused, ⟨trivial, (h.named (by simp)).2 rfl⟩]
/-- If the two commands name another key, the parties answer all the same: the message is not excused, and named voids the win. -/
theorem misnamed : chance (unexcused _ _ _ _) [0] [0, 1] = 1 ∧ chance (named _ _ _ _ (unexcused _ _ _ _)) [0] [0, 1] = 0 := by
  refine ⟨(play (.inr rfl) fun g h => ?_).one _, (play (.inr rfl) fun g h => ?_).zero _⟩
  exacts [⟨⟨_, rfl, nofun⟩, h.born, h.fresh (by simp)⟩, fun z => nomatch (h.named (by simp)).1 z.2]
/-- Both sides of a resharing start, the new party on a name that it reads from the board. -/
theorem moved : M.adv rom (corrupt toyW) (fun _ g => pure (∃ p q, (g.state (0, 0)).procs 2 = some p ∧ p.task.e = .leave ∧
    (g.state (0, 1)).procs 2 = some q ∧ q.task.e = .join ∧ (g.state (0, 1)).files = [])) mover = 1 := by
  refine Always.one ?_ _
  have h0 := first
  rw [game_eq]
  generalize (⟨_, _, _⟩ : Config S) = g at h0
  simp only [mover, List.foldr_cons, List.foldr_nil, Common.Prog.serve, assoc]
  refine h0.make (by decide) (by simp) (by simp) rfl nofun fun _ g h1 => h1.make (by decide) (by simp) (by simp) (by simp) nofun fun _ g h2 =>
    h2.claim (by simp) fun _ g h3 => ?_
  refine h3.start rfl ⟨rfl, rfl⟩ nofun (by decide) (by simp) (by simp) (by simp +contextual [or_imp, make, move, coins]) (by simp) (by simp)
    (h3.keygen keys_some _) fun _ g h4 => h4.message (by decide) (by simp) (by simp) (by simp) (by simp) fun _ g h5 => ?_
  refine h5.start rfl ⟨rfl, rfl, rfl⟩ nofun (by decide) (by simp) (by simp) (by simp +contextual [or_imp, make, keygen, move, coins]) (by simp)
    (by simp) (h5.leave keys_some (by simp) _) fun _ g h6 => h6.start rfl ⟨rfl, rfl, rfl⟩ nofun (by decide) (by simp) (by simp)
    (by simp +contextual [or_imp, make, move, coins]) (by simp) (by simp) (h6.join keys_some (by simp) _) fun _ g h7 => ?_
  obtain ⟨p, p1, -, p2, -⟩ := h7.live ((0, 0), 2, .leave) (by simp)
  obtain ⟨q, q1, -, q2, -⟩ := h7.live ((0, 1), 2, .join) (by simp)
  exact ⟨p, q, p1, p2, q1, q2, by simp [h7.files]⟩
/-- The parties take each move of an honest run: set-up, the four starts, each later call as a message of its run, and begin under a command to sign. -/
theorem admits {Ξ : Type} (V : Moulin.Num → Com) (i : Id) (run h a b : ℕ) (d : Moulin.Num) (x c k : Octets) (A : Finset Id) (e : Entry) (ξ : Ξ) :
    Fits V i run (.inl (.other (.make i, ξ))) ∧ Fits V i run (.inl (.keygen (com V i.1) (.start i .keygen d a b x c, ξ))) ∧
    Fits V i run (.inl (.other (.start i .batch d a b x c, ξ))) ∧
    Fits V i run (.inl (.reshare ⟨k, com V i.1⟩ (com V d) (.start i .leave d a b x c, ξ))) ∧
    Fits V i run (.inl (.reshare ⟨k, com V d⟩ (com V i.1) (.start i .join d a b x c, ξ))) ∧
    (e ≠ .begin → Fits V i run (.inr (.call run e x c, ξ))) ∧ Fits V i run (.inl (.sign ⟨⟨k, com V i.1⟩, A, c, .call h .begin x c, ξ⟩)) :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun n => ⟨rfl, n⟩, rfl, rfl⟩

end Bridge.Toy
