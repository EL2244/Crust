import MoulinUnaided.Proof.Released.Late
import MoulinUnaided.Statement.ReleasedWire
/-! # What a step on real messages sends, and what it does to the runs of attempts -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical Function Finset Suite Middle
open IdealSigner (Oracle)
variable {f : Functions} {ok : Prop} {e : (suite f).Proof} {i n : ℕ} {α β : Type} {m m₀ m' : Machine} {bad : ℕ → Prop} {Q : Caps}

/-! ## Preprocessing -/
/-- Party i may take part at each place of the task. -/
def Placed (i : ℕ) (t : Task) : Prop := i ∈ t.S ∧ #(t.S ∪ t.receivers.elim ∅ (·.parties)) ≤ 256
def Fetches (i : ℕ) : (y : Ask) → y.Ans → Prop
  | .name .., _ => True
  | .fetch _ t new, r => r.isSome → new = false → Placed i t
/-- Each named task is fit. -/
def Named (bad : ℕ → Prop) (b : Prep) : Prop := ∀ sid t N, b.named sid = some (t, N) → t.Fit bad
theorem placed {t : Task} (h : t.Fit bad) (mem : i ∈ t.S) : Placed i t := by
  refine ⟨mem, (card_union_le ..).trans ?_⟩
  rcases t with c | ⟨_, x, S, c⟩ | ⟨_, x, S, _⟩
  · exact add_le_add h.2.2.1 h.2.2.1
  · exact add_le_add ((card_le_card h.2.1).trans h.1.2.2.1) h.2.2.2.2.2.1
  · exact add_le_add ((card_le_card h.2.1).trans h.1.2.2.1) (Nat.zero_le 128)
theorem prep_leaves {O σ : Type} {R : O → Type} {draw : ℕ → Task → MoulinUnaided.Named → σ → Prog O R ((ℕ → Fetched) × σ)} (c y) {z : Prep × σ}
    (g : Named bad z.1) : Leaves (fun r => Named bad r.2.1 ∧ ∀ i, c = some i → Fetches i y r.1) (Prep.answer Q bad draw c y z) := by
  obtain ⟨b, s⟩ := z
  rcases y with ⟨sid, t, N⟩ | ⟨sid, t, new⟩
  · have : Named bad (b.name Q bad sid t N) := by
      unfold Prep.name; dsimp only; split_ifs with h
      swap; · exact g
      intro j t' N' q
      by_cases k : j = sid
      · subst k; cases (update_self ..).symm.trans q; exact h.2.1
      · exact g j t' N' ((update_of_ne k ..).symm.trans q)
    cases c <;> exact ⟨this, fun _ _ => trivial⟩
  rcases c with _ | j
  · exact ⟨g, nofun⟩
  simp only [Prep.answer]
  cases h : b.may bad j sid t new with
  | none => exact ⟨g, fun _ _ => nofun⟩
  | some N =>
    refine Core.leaves_seq _ fun _ => ⟨g, fun _ q _ k => ?_⟩
    cases q; subst k
    obtain ⟨⟨t', N'⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
    have v := (Option.ite_none_right_eq_some.1 h).1
    obtain rfl : t' = t := v.1
    exact placed (g _ _ _ hx) (by simpa using v.2.2.2)

/-! ## The acts of a step -/
abbrev Said := List (Act rounds Val F)
/-- For all answers of the oracles and all answers that preprocessing can give, the result and the acts meet post. -/
def Does (i : ℕ) (ok : Prop) (e : (suite f).Proof) (post : α → Said → Prop) : Party α → Said → Prop
  | .ret a, t => post a t
  | .draw _ k, t => ∀ b, Does i ok e post (k b) t
  | .ask (.inl (.inl _)) k, t => ∀ r, Does i ok e post (k r) t
  | .ask (.inl (.inr y)) k, t => ∀ r, Fetches i y r → Does i ok e post (k r) t
  | .ask (.inr y) k, t => Does i ok e post (k (Suite.answer ok e y t).1) (Suite.answer ok e y t).2
theorem Does.mono {P P' : α → Said → Prop} {p : Party α} {t} (h : Does i ok e P p t) (u : ∀ a t, P a t → P' a t) : Does i ok e P' p t := by
  induction p generalizing t with
  | ret a => exact u a t h
  | draw d k ih => exact fun b => ih b (h b)
  | ask y k ih =>
    rcases y with (z | y) | y
    exacts [fun r => ih r (h r), fun r q => ih r (h r q), ih _ h]
theorem Does.via {P : β → Said → Prop} {q : Prog Oracle Oracle.Answer α} {k : α → Party β} {t} (hk : ∀ a, Does i ok e P (k a) t) :
    Does i ok e P (q.via ora >>= k) t := by
  induction q with
  | ret a => exact hk a
  | draw p g ih => exact ih
  | ask z g ih => exact ih
theorem Does.oracle {P : β → Said → Prop} {z} {k : _ → Party β} {t} (hk : ∀ a, Does i ok e P (k a) t) : Does i ok e P (ora z >>= k) t := hk
theorem Does.send {P : β → Said → Prop} {a x} {k : _ → Party β} {t} (hk : Does i ok e P (k ()) (t ++ [.send a x])) :
    Does i ok e P (act (.send a x) >>= k) t := hk
theorem Does.commit {P : β → Said → Prop} {a x} {k : _ → Party β} {t} (hk : Does i ok e P (k ()) (t ++ [.commit a x])) :
    Does i ok e P (act (.commit a x) >>= k) t := hk
abbrev Early (f : Functions) (Q : Caps) := Real (MoulinUnaided.protocol Q) (suite f)
theorem Does.leaves {p : Party α} {t P} (h : Does i ok e P p t) {z : (Early f Q).Shared} (g : Named bad z.1.1) :
    Leaves (fun r => P r.1.1 r.1.2 ∧ Named bad r.2.1.1)
      ((p.serve ((MoulinUnaided.protocol Q).inStep (suite f) (fun x => call x) ok e) t).serve ((Early f Q).link bad i) z) := by
  induction p generalizing t z with
  | ret a => exact ⟨h, g⟩
  | draw d k ih => exact fun b => ih b (h b) g
  | ask y k ih =>
    rcases y with (y | y) | y
    · exact fun r => ih r (h r) g
    · refine Hop.leaves_bind (p := _ <$> Prog.via _ _) (P := fun r => Named bad r.2.1.1 ∧ Fetches i y r.1) ?_ fun r q => ih r.1 (h r.1 q.2) q.1
      rw [via_self]
      exact Leaves.map _ ((prep_leaves (some i) y g).mono fun _ q => ⟨q.1, q.2 i rfl⟩)
    · exact ih _ h g

/-- The party has its place in each batch that it runs or holds. -/
structure Held (i : ℕ) (m : Machine) : Prop where
  loaded : ∀ sid b, m.loaded sid = some b → Placed i b.task
  batch : ∀ n sid t old h L, m.runs n = some (.batch sid t old h L) → Placed i t
structure Soft (i : ℕ) (m₀ m : Machine) : Prop where (old : Old m₀ m) (spent : m.spent = m₀.spent) (held : Held i m)
def Quiet (t : Said) : Prop := ∀ a v, .send a v ∈ t → a.1.attempt = none
def Bare (l : List (Note τ)) : Prop := ∀ y, .release y ∉ l
abbrev Calm' (i : ℕ) (ok : Prop) (e : (suite f).Proof) (m₀ : Machine) (p : Machine.Result) (t : Said) :=
  Does i ok e (fun r t => Soft i m₀ r.2 ∧ Quiet t ∧ Bare r.1.2) p t
theorem Held.set (h : Held i m) {r : Option Run} (b : ∀ sid t old x L, r = some (.batch sid t old x L) → Placed i t) : Held i (m.set n r) :=
  ⟨h.loaded, fun n' _ _ _ _ _ q => by
    by_cases c : n' = n
    · subst c; exact b _ _ _ _ _ (by simpa only [Machine.set, update_self] using q)
    · exact h.batch _ _ _ _ _ _ ((update_of_ne c ..).symm.trans q)⟩
theorem Soft.set (h : Soft i m₀ m) {r : Option Run} (no : ∀ sid a msg c L, r ≠ some (.online sid a msg c L))
    (b : ∀ sid t old x L, r = some (.batch sid t old x L) → Placed i t) : Soft i m₀ (m.set n r) := ⟨h.old.set no, h.spent, h.held.set b⟩
theorem Soft.store (h : Soft i m₀ m) {sid x} : Soft i m₀ (m.store n sid x) :=
  let s := h.set (n := n) (r := none) nofun nofun; ⟨s.old, s.spent, s.held.loaded, s.held.batch⟩
theorem Quiet.add {t y} (h : Quiet t) (u : ∀ a v, y = .send a v → a.1.attempt = none) : Quiet (t ++ [y]) := fun a v q =>
  (List.mem_append.1 q).elim (h a v) fun q => u a v (List.mem_singleton.1 q).symm
theorem bare_nil : Bare [] := fun _ => nofun
theorem Soft.fetch (h : Soft i m₀ m) {P : β → Said → Prop} {sid t new u} {k : Option Machine → Party β} (no : Does i ok e P (k none) u)
    (yes : ∀ m', Soft i m₀ m' → (new = false → Placed i t) → Does i ok e P (k (some m')) u) : Does i ok e P (m.fetch sid t new >>= k) u := fun r q => by
  cases r; exacts [no, yes _ ⟨h.old, h.spent, h.held.loaded, h.held.batch⟩ (q rfl)]
theorem Soft.given (h : Soft i m₀ m) {y : Act rounds Val F} {k : Machine.Result} {t} (q : Quiet t) (hy : (∃ a, y = .release a) ∨ ∃ a, y = .passes a)
    (u : y.Ans = Prop) (hk : ∀ t, Quiet t → Calm' i ok e m₀ k t) : Calm' i ok e m₀ (m.given (u ▸ act y) k) t := by
  have : Quiet (Suite.answer ok e y t).2 := by
    rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [Suite.answer] <;> split_ifs <;> first | exact q | exact q.add nofun
  rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    (show Calm' i ok e m₀ (if _ then k else m.quiet) _; split_ifs; exacts [hk _ this, ⟨h, this, bare_nil⟩])
section
variable (h : Soft i m₀ m) {u : Said} (q : Quiet u)
include h q
theorem keying_calm (sid t L) : Calm' i ok e m₀ (m.keying i n sid t L) u := by
  have next {L'} : Soft i m₀ (m.set n (Run.keying sid t L')) := h.set nofun nofun
  have sent {u : Said} (q : Quiet u) {L v} : Quiet (u ++ [.send (Place.at ⟨sid, t, none, L⟩) v]) := q.add fun _ _ x => by cases x; rfl
  unfold Machine.keying
  dsimp only
  split
  · exact .send ⟨next, sent q, bare_nil⟩
  · exact .send ⟨next, sent q, bare_nil⟩
  · exact .commit ⟨next, q.add nofun, bare_nil⟩
  · exact h.given q (.inl ⟨_, rfl⟩) rfl fun _ q => ⟨next, q, bare_nil⟩
  · exact h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => .oracle fun _ => .oracle fun _ => .send ⟨next, sent q, bare_nil⟩
  · exact .oracle fun _ => .oracle fun _ => .commit ⟨next, q.add nofun, bare_nil⟩
  · split
    · refine h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => .oracle fun _ => ?_
      split_ifs; exacts [⟨h.store, q, fun _ => by simp⟩, ⟨h, q, bare_nil⟩]
    · exact h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => ⟨h.set (r := none) nofun nofun, q, bare_nil⟩
  · exact ⟨h, q, bare_nil⟩
theorem batch_calm (sid t old x L) (p : Placed i t) : Calm' i ok e m₀ (m.batch i n sid t old x L) u := by
  have next {L'} : Soft i m₀ (m.set n (Run.batch sid t old x L')) := h.set nofun fun _ _ _ _ _ y => by cases y; exact p
  unfold Machine.batch
  dsimp only
  split
  · exact .oracle fun _ => .send ⟨next, q.add fun _ _ x => by cases x; rfl, bare_nil⟩
  · exact .commit ⟨next, q.add nofun, bare_nil⟩
  · exact h.given q (.inl ⟨_, rfl⟩) rfl fun _ q => ⟨next, q, bare_nil⟩
  · refine h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => ?_
    have s := h.set (n := n) (r := none) nofun nofun
    refine ⟨⟨s.old, s.spent, fun j b y => ?_, s.held.batch⟩, q, bare_nil⟩
    by_cases c : j = sid
    · subst c; cases (update_self ..).symm.trans y; exact p
    · exact h.held.loaded j b ((update_of_ne c ..).symm.trans y)
  · exact ⟨h, q, bare_nil⟩
theorem join_calm (sid t x l L) : Calm' i ok e m₀ (m.join n sid t x l L) u := by
  unfold Machine.join
  split
  · exact h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => h.fetch ⟨h, q, bare_nil⟩ fun _ h _ => .oracle fun _ => ⟨h.set nofun nofun, q, bare_nil⟩
  · refine h.given q (.inr ⟨_, rfl⟩) rfl fun _ q => .oracle fun _ => ?_
    split_ifs; exacts [⟨h.store, q, fun _ => by simp⟩, ⟨h, q, bare_nil⟩]
  · exact ⟨h, q, bare_nil⟩
attribute [local irreducible] pick assemble in
theorem gather_calm (key msg k pub W Z) : Calm' i ok e m₀ (m.gather n key msg k pub W Z) u := by
  unfold Machine.gather
  refine .oracle fun A => .oracle fun _ => .oracle fun _ => ?_
  show Does i ok e _ (pick _ _ _ _ >>= _) u
  rw [OnCore.pick_via]
  refine .via fun r => ?_
  cases r with
  | none => exact ⟨h, q, bare_nil⟩
  | some p =>
    dsimp only
    rw [OnCore.assemble_via]
    exact .via fun _ => ⟨h.set (r := none) nofun nofun, q, fun _ => by simp⟩
end

variable (i n) in
/-- A step leaves the attempts alone, starts one, or takes one a round further. -/
inductive Took (x : Command τ ⊕ In) (m : Machine) (l : List (Note τ)) (m' : Machine) (t : Said) : Prop
  | calm : Soft i m m' → Quiet t → Bare l → releases n x m = none → ((∃ r, x = .inl (.sign r)) → t = []) → Took x m l m' t
  | start (h msg sid a) (b : Loaded) (v) : x = .inl (.sign ⟨h, b.task.S, msg, .attempt sid a⟩) → m.loaded sid = some b → (sid, a) ∉ m.spent →
      m' = Machine.set n { m with spent := insert (sid, a) m.spent } (Run.online sid a msg none []) → l = [.release []] →
      t = [.follow b.run, .send (Place.at ⟨sid, b.task, some (a, msg), [.loaded b.D b.dw]⟩) v] → Took x m l m' t
  | next (y sid a msg c L) (b : Loaded) (v r) : x = .inr y → m.runs n = some (.online sid a msg c L) → m.loaded sid = some b → m' = m.set n r →
      (r = none ∨ ∃ c', r = some (.online sid a msg c' (y :: L))) → l = [] →
      t = [.send (Place.at ⟨sid, b.task, some (a, msg), y :: L ++ [.loaded b.D b.dw]⟩) v] → Took x m l m' t
theorem releases_eq {x z} (h : releases n x m = some z) : ∃ σ sid a msg p v W, x = .inr (.sum σ) ∧
    m.runs n = some (.online sid a msg (some p) [.v v, .W W]) ∧ (m.loaded sid).isSome := by
  unfold releases at h
  split at h
  · split at h
    · exact ⟨_, _, _, _, _, _, _, rfl, ‹_›, Option.isSome_iff_ne_none.2 fun u => by rw [u] at h; cases h⟩
    · cases h
  · cases h
attribute [local irreducible] pick Attempt.openW Attempt.openCheck Attempt.respond pubDigits vCoef vConst unpack in
theorem online_took (H : Held i m) {sid a msg c y L} (run : m.runs n = some (.online sid a msg c L)) :
    Does i ok e (fun r t => Took i n (.inr y) m r.1.2 r.2 t) (m.online i n sid a msg c (y :: L)) [] := by
  have same : Soft i m m := ⟨fun _ _ _ _ _ _ => id, rfl, H⟩
  have no (h : ∀ σ p v W, y = .sum σ → c = some p → L = [.v v, .W W] → (m.loaded sid).isSome → False) : releases n (.inr y) m = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun z q => ?_
    obtain ⟨σ, _, _, _, p, v, W, q, r, s⟩ := releases_eq q
    cases run.symm.trans r
    exact h σ p v W (Sum.inr.inj q) rfl rfl s
  unfold Machine.online
  cases ld : m.loaded sid with
  | none => exact .calm same nofun bare_nil (no fun _ _ _ _ _ _ _ s => by simp [ld] at s) nofun
  | some b =>
    refine .oracle fun A => ?_
    dsimp only
    split
    · contradiction
    · rename_i W u; cases u
      refine .oracle fun _ => .oracle fun _ => ?_
      show Does i ok e _ (Attempt.openV _ _ _ _ _ _ _ _ >>= _) []
      rw [Attempt.openV, LawfulMonad.bind_assoc, OnCore.pick_via]
      refine .via fun r => ?_
      cases r with
      | none => exact .calm (same.set (r := none) nofun nofun) nofun bare_nil rfl nofun
      | some p => exact .send (.next _ _ _ _ _ _ b _ _ rfl run ld rfl (.inr ⟨_, rfl⟩) rfl rfl)
    · rename_i u; cases u
      exact .send (.next _ _ _ _ _ _ b _ _ rfl run ld rfl (.inr ⟨_, rfl⟩) rfl rfl)
    · rename_i u; cases u
      exact .send (.next _ _ _ _ _ _ b _ _ rfl run ld rfl (.inl rfl) rfl rfl)
    · rename_i u
      exact .calm same nofun bare_nil (no fun σ p v W h₁ h₂ h₃ _ => u _ _ _ _ (by rw [h₁, h₃]) h₂) nofun
attribute [local irreducible] Machine.gather Machine.keying Machine.join Machine.batch pick in
theorem step_took (H : Held i m) (x : Command τ ⊕ In) : Does i ok e (fun r t => Took i n x m r.1.2 r.2 t) (m.step i n x) [] := by
  have same : Soft i m m := ⟨fun _ _ _ _ _ _ => id, rfl, H⟩
  have q : Quiet [] := nofun
  have up {p} (no : releases n x m = none) (ns : ∀ r, x ≠ .inl (.sign r)) (h : Calm' i ok e m p []) :
      Does i ok e (fun r t => Took i n x m r.1.2 r.2 t) p [] := h.mono fun _ _ u => .calm u.1 u.2.1 u.2.2 no fun ⟨r, s⟩ => (ns r s).elim
  rcases x with c | y
  · have still {m'} (s : Soft i m m') : Took i n (.inl c) m [] m' [] := .calm s q bare_nil rfl fun _ => rfl
    show Does _ _ _ _ (m.start i n c) _
    unfold Machine.start
    split
    · exact same.fetch (still same) fun _ s _ => up rfl nofun (keying_calm s q ..)
    · exact still (same.set nofun nofun)
    · split_ifs
      swap; · exact still same
      exact same.fetch (still same) fun _ s _ => up rfl nofun (keying_calm s q ..)
    · rename_i old _ _
      cases m.stored old with
      | none => exact still same
      | some z => exact same.fetch (still same) fun _ s p => up rfl nofun (batch_calm s q _ _ _ _ _ (p rfl))
    · split_ifs with v
      swap; · exact still same
      obtain ⟨⟨b, ld, -, rfl⟩, v⟩ := v
      unfold Machine.online
      rw [show Machine.loaded _ _ = _ from ld]
      exact .oracle fun _ => .start _ _ _ _ b _ rfl ld v rfl rfl rfl
    · exact still (same.set nofun nofun)
    · exact still same
  · have no (h : ∀ sid a msg c L, m.runs n ≠ some (.online sid a msg c L)) : releases n (.inr y) m = none :=
      Option.eq_none_iff_forall_ne_some.2 fun z u => let ⟨_, _, _, _, _, u⟩ := releases_some u; h _ _ _ _ _ u
    unfold Machine.step
    dsimp only
    split
    · rename_i v; exact up (no fun _ _ _ _ _ u => nomatch v.symm.trans u) nofun (keying_calm same q ..)
    · rename_i v; exact up (no fun _ _ _ _ _ u => nomatch v.symm.trans u) nofun (join_calm same q ..)
    · rename_i v; exact up (no fun _ _ _ _ _ u => nomatch v.symm.trans u) nofun (batch_calm same q _ _ _ _ _ (H.batch _ _ _ _ _ _ v))
    · rename_i v; exact online_took H v
    · rename_i v; exact up (no fun _ _ _ _ _ u => nomatch v.symm.trans u) nofun (gather_calm same q ..)
    · exact .calm same q bare_nil (no fun _ _ _ _ _ u => by solve_by_elim) nofun

/-! ## Each place of an attempt is used once -/
/-- An attempt has one run, and what was sent for it lies at the rounds that the run has passed. -/
structure Tidy (i : ℕ) (m : Machine) (s : rounds.At → Prop) : Prop where
  held : Held i m
  spent : ∀ n sid a msg c L, m.runs n = some (.online sid a msg c L) → (sid, a) ∈ m.spent
  once : ∀ n n' sid a msg c L msg' c' L', m.runs n = some (.online sid a msg c L) → m.runs n' = some (.online sid a msg' c' L') → n = n'
  sent : ∀ p a msg, s p → p.1.attempt = some (a, msg) → (p.1.sid, a) ∈ m.spent ∧
    ∀ n msg' c L, m.runs n = some (.online p.1.sid a msg' c L) → p.1.view.length ≤ L.length + 1
theorem tidy_init : Tidy i .init fun _ => False := ⟨⟨nofun, nofun⟩, nofun, nofun, nofun⟩
theorem set_online {r n' sid a msg c L} (q : (m.set n r).runs n' = some (.online sid a msg c L)) :
    (n' = n ∧ r = some (.online sid a msg c L)) ∨ (n' ≠ n ∧ m.runs n' = some (.online sid a msg c L)) := by
  by_cases c : n' = n
  · subst c; exact .inl ⟨rfl, by simpa only [Machine.set, update_self] using q⟩
  · exact .inr ⟨c, (update_of_ne c ..).symm.trans q⟩
variable {x : Command τ ⊕ In} {l : List (Note τ)} {t : Said} {s s' : rounds.At → Prop}
theorem Took.tidy (T : Took i n x m l m' t) (h : Tidy i m s) (hs : ∀ p, s' p → s p ∨ ∃ v, .send p v ∈ t) : Tidy i m' s' := by
  rcases T with ⟨S, q, -, -, -⟩ | ⟨_, msg, sid, a, b, v, -, ld, new, rfl, -, rfl⟩ | ⟨y, sid, a, msg, c, L, b, v, r, -, run, ld, rfl, hr, -, rfl⟩
  · refine ⟨S.held, fun _ _ _ _ _ _ u => S.spent ▸ h.spent _ _ _ _ _ _ (S.old _ _ _ _ _ _ u),
      fun _ _ _ _ _ _ _ _ _ _ u u' => h.once _ _ _ _ _ _ _ _ _ _ (S.old _ _ _ _ _ _ u) (S.old _ _ _ _ _ _ u'), fun p a msg u w => ?_⟩
    have := h.sent p a msg ((hs p u).resolve_right fun ⟨v, u⟩ => nomatch (q p v u).symm.trans w) w
    exact ⟨S.spent ▸ this.1, fun _ _ _ _ u => this.2 _ _ _ _ (S.old _ _ _ _ _ _ u)⟩
  · refine ⟨Held.set (m := { m with spent := insert (sid, a) m.spent }) ⟨h.held.loaded, h.held.batch⟩ nofun, fun _ _ _ _ _ _ u => ?_, fun _ _ _ _ _ _ _ _ _ _ u u' => ?_,
      fun p a' msg' u w => ?_⟩
    · rcases set_online u with ⟨-, u⟩ | ⟨-, u⟩
      · cases u; exact .inl rfl
      · exact .inr (h.spent _ _ _ _ _ _ u)
    · rcases set_online u with ⟨e, w⟩ | ⟨-, w⟩ <;> rcases set_online u' with ⟨e', w'⟩ | ⟨-, w'⟩
      · exact e.trans e'.symm
      · cases w; exact (new (h.spent _ _ _ _ _ _ w')).elim
      · cases w'; exact (new (h.spent _ _ _ _ _ _ w)).elim
      · exact h.once _ _ _ _ _ _ _ _ _ _ w w'
    · rcases hs p u with u | ⟨v', u⟩
      · have := h.sent p a' msg' u w
        refine ⟨.inr this.1, fun _ _ _ _ u => ?_⟩
        rcases set_online u with ⟨-, u⟩ | ⟨-, u⟩
        · cases u; exact (new this.1).elim
        · exact this.2 _ _ _ _ u
      · obtain rfl : p = Place.at ⟨sid, b.task, some (a, msg), [.loaded b.D b.dw]⟩ := by simpa using (by simpa using u : _ ∧ _).1
        cases w
        exact ⟨.inl rfl, fun _ _ _ _ _ => Nat.le_add_left ..⟩
  · have hr' {sid' a' msg' c' L'} (u : r = some (.online sid' a' msg' c' L')) : sid' = sid ∧ a' = a ∧ L' = y :: L := by
      rcases hr with rfl | ⟨_, rfl⟩ <;> cases u; exact ⟨rfl, rfl, rfl⟩
    refine ⟨h.held.set (fun _ _ _ _ _ u => by rcases hr with rfl | ⟨_, rfl⟩ <;> cases u), fun _ _ _ _ _ _ u => ?_, fun _ _ _ _ _ _ _ _ _ _ u u' => ?_,
      fun p a' msg' u w => ?_⟩
    · rcases set_online u with ⟨-, u⟩ | ⟨-, u⟩
      · obtain ⟨rfl, rfl, -⟩ := hr' u; exact h.spent _ _ _ _ _ _ run
      · exact h.spent _ _ _ _ _ _ u
    · rcases set_online u with ⟨e, w⟩ | ⟨-, w⟩ <;> rcases set_online u' with ⟨e', w'⟩ | ⟨-, w'⟩
      · exact e.trans e'.symm
      · obtain ⟨rfl, rfl, -⟩ := hr' w; exact e.trans (h.once _ _ _ _ _ _ _ _ _ _ run w')
      · obtain ⟨rfl, rfl, -⟩ := hr' w'; exact (h.once _ _ _ _ _ _ _ _ _ _ w run).trans e'.symm
      · exact h.once _ _ _ _ _ _ _ _ _ _ w w'
    · rcases hs p u with u | ⟨v', u⟩
      · have := h.sent p a' msg' u w
        refine ⟨this.1, fun _ _ _ _ u => ?_⟩
        rcases set_online u with ⟨-, u⟩ | ⟨-, u⟩
        · obtain ⟨e₁, rfl, rfl⟩ := hr' u
          exact (this.2 _ _ _ _ (e₁ ▸ run)).trans (by simp)
        · exact this.2 _ _ _ _ u
      · obtain rfl : p = Place.at ⟨sid, b.task, some (a, msg), y :: L ++ [.loaded b.D b.dw]⟩ := by simpa using (by simpa using u : _ ∧ _).1
        cases w
        refine ⟨h.spent _ _ _ _ _ _ run, fun _ _ _ _ u => ?_⟩
        rcases set_online u with ⟨-, u⟩ | ⟨c, u⟩
        · obtain ⟨-, -, rfl⟩ := hr' u; simp [Place.at]
        · exact (c (h.once _ _ _ _ _ _ _ _ _ _ u run)).elim
/-- A step that notes the late release sends at a place of its own that is still free. -/
theorem Took.fresh (T : Took i n x m l m' t) (h : Tidy i m s) {y} (r : releases n x m = some y) :
    ∃ p v, t = [.send p v] ∧ rounds.Member i p ∧ ¬ s p := by
  obtain ⟨σ, sid, a, msg, p, v, W, rfl, run, -⟩ := releases_eq r
  rcases T with ⟨-, -, -, no, -⟩ | ⟨_, _, _, _, _, _, u, -⟩ | ⟨_, _, _, _, _, _, b, _, _, u, run', ld, -, -, -, rfl⟩
  · cases no.symm.trans r
  · cases u
  · cases run.symm.trans run'
    exact ⟨_, _, rfl, ⟨(h.held.loaded _ _ ld).1, by convert (h.held.loaded _ _ ld).2 <;> rfl⟩, fun u => absurd ((h.sent _ _ _ u rfl).2 _ _ _ _ run) (by simp [Place.at])⟩

/-! ## The channel code -/
variable {k : (suite f).Local}
theorem hear_sent : Leaves (fun r => r.2.sent = k.sent) (hear i k e) := by
  unfold hear
  repeat' first | exact Core.leaves_map _ fun _ => rfl | refine Core.leaves_seq _ fun _ => ?_ | rfl | split | dsimp only
theorem after_sent {y : Act rounds Val F} {p} (h : (k.after i n e y).sent p) : k.sent p ∨ ∃ v, y = .send p v := by
  unfold Local.after at h
  split at h
  · exact h.imp_right fun u => ⟨_, by rw [u]⟩
  all_goals (repeat' split at h) <;> exact .inl h
theorem emit_sent (y : Act rounds Val F) : Leaves (fun r => ∀ p, r.2.sent p → k.sent p ∨ ∃ v, y = .send p v) (emit i n e k y) := by
  unfold emit
  split
  · split_ifs; exacts [Core.leaves_map _ fun _ p q => Or.imp_right (fun u : p = _ => by subst u; exact ⟨_, rfl⟩) q, fun _ => .inl]
  all_goals repeat' first | exact Core.leaves_map _ fun _ _ => after_sent | refine Core.leaves_seq _ fun _ => ?_ | exact fun _ => after_sent | exact fun _ => .inl | split | dsimp only
theorem emitAll_sent (t : Said) : Leaves (fun r => r.1.length = t.length ∧ ∀ p, r.2.sent p → k.sent p ∨ ∃ v, .send p v ∈ t)
    (emitAll (emit i n e) t k) := by
  induction t generalizing k with
  | nil => exact ⟨rfl, fun _ => .inl⟩
  | cons y t ih =>
    refine Hop.leaves_bind (emit_sent y) fun r u => Hop.leaves_bind ih fun r' u' => ⟨congrArg (· + 1) u'.1, fun p q => ?_⟩
    rcases u'.2 p q with q | ⟨v, q⟩
    · exact (u p q).imp_right fun ⟨v, q⟩ => ⟨v, q ▸ List.mem_cons_self⟩
    · exact .inr ⟨v, List.mem_cons_of_mem _ q⟩
theorem emit_padded {p v} (h : rounds.Member i p) (h' : ¬ k.sent p) : Leaves (fun r => ∃ y, r.1 = [.padded y]) (emitAll (emit i n e) [.send p v] k) := by
  refine Hop.leaves_bind (P := fun r => ∃ y, r.1 = .padded y) ?_ fun r ⟨y, u⟩ => ⟨y, congrArg (· :: []) u⟩
  rw [emit, if_pos ⟨h, h'⟩]
  exact Core.leaves_map _ fun _ => ⟨_, rfl⟩
theorem code_leaves {p : (suite f).Code α} {P} (h : Leaves P p) {z : (Early f Q).Shared} (g : Named bad z.1.1) :
    Leaves (fun r => P r.1 ∧ Named bad r.2.1.1) (((MoulinUnaided.protocol Q).code (suite f) p).serve ((Early f Q).link bad i) z) := by
  induction p generalizing z with
  | ret a => exact ⟨h, g⟩
  | draw d k ih => exact fun b => ih b (h b) g
  | ask y k ih =>
    exact Hop.leaves_bind (p := _ <$> Suite.serve (suite f).keyed bad (some i) y z.2) (P := fun r => Named bad r.2.1.1)
      (Core.leaves_map _ fun _ => g) fun r q => ih r.1 (h r.1) q
/-- **A step on real messages.** -/
theorem step_leaves {u : Machine × (suite f).Local} (h : Tidy i u.1 u.2.sent) {z : (Early f Q).Shared} (g : Named bad z.1.1) (x) :
    Leaves (fun r => Named bad r.2.1.1 ∧ Tidy i r.1.2.1 r.1.2.2.sent ∧
      (∃ t, Took i n (x.map id (·.1)) u.1 r.1.1.2 r.1.2.1 t ∧ r.1.1.1.2.length = t.length) ∧
      ∀ y, releases n (x.map id (·.1)) u.1 = some y → ∃ v, r.1.1.1.2 = [.padded v])
      (((Early f Q).step i n x () u).serve ((Early f Q).link bad i) z) := by
  erw [serve_seq]
  refine Hop.leaves_bind (code_leaves hear_sent g) fun a ⟨a₁, g⟩ => ?_
  erw [serve_seq]
  refine Hop.leaves_bind ((step_took h.held _).leaves g) fun b ⟨T, g⟩ => ?_
  erw [serve_seq]
  have pad : Leaves (fun r => ∀ y, releases n (x.map id (·.1)) u.1 = some y → ∃ v, r.1 = [.padded v])
      (emitAll (emit i n (x.elim (fun _ => .none) (·.2))) b.1.2 a.1.2) := by
    cases r : releases n (x.map id (·.1)) u.1 with
    | none => exact Leaves.of_forall (fun _ => nofun) _
    | some y =>
      obtain ⟨p, v, e, mem, new⟩ := T.fresh h r
      rw [e]
      exact (emit_padded mem (a₁ ▸ new)).mono fun _ q _ _ => q
  exact Hop.leaves_bind (code_leaves ((emitAll_sent _).and pad) g) fun c ⟨⟨q, p⟩, g⟩ => ⟨g, T.tidy h (a₁ ▸ q.2), ⟨_, T, q.1⟩, p⟩
end MoulinUnaided.Released
