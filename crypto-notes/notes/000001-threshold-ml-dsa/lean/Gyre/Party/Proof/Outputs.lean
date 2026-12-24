import Gyre.Party.Statement.Progress
/-! # The signatures of the coordinator: the hash in each comes from the message asked last -/
noncomputable section
namespace Gyre.Party
open Common Classical
open Gyre.Circuit (Circ opens)
open Gyre.Engine (gatesOf Plan Suite bySums byShows folds check spend)

/-- Every signature that the circuit gives, on any answers, has the commitment hash `ct`. -/
def CtIs (ct : Bytes) : Circ Fq (Option Sig) → Prop
  | .ret (some σ) => σ.ct = ct
  | .ret none => True
  | .ask _ k => ∀ o, CtIs ct (k o)

theorem ctIs_bind {α : Type} {ct : Bytes} (c : Circ Fq α) {f : α → Circ Fq (Option Sig)} (h : ∀ a, CtIs ct (f a)) :
    CtIs ct (c >>= f) := by
  induction c with
  | ret a => exact h a
  | ask r k ih => exact fun o => ih o

theorem ctIs_pure_none {ct : Bytes} : CtIs ct (pure none) := trivial

theorem ctIs_atLeast {ct : Bytes} : ∀ (n : ℕ) (c : Circ Fq (Option Sig)), CtIs ct c → CtIs ct (Band.Engine.atLeast n c)
  | 0, c, h => h
  | n + 1, .ret _, h => fun _ => ctIs_atLeast n _ h
  | n + 1, .ask _ _, h => fun o => ctIs_atLeast n _ (h o)

variable (H : Bytes → Out) (E : Rho → Mat)
/-- The message digest under a stored key, and the commitment hash with the high bits `w`. -/
def muOf (s : Sharing) (m : Bytes) : Bytes := take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m))
def ctOf (s : Sharing) (m : Bytes) (w : Vec 6 (ZMod 16)) : Bytes := take 48 (H (muOf H E s m ++ w1Encode w))
/-- The high bits after the first opening `o`. -/
def after1 (w : Vec 6 (ZMod 16)) (o : List Fq) : Vec 6 (ZMod 16) := fun j => w j + (Circuit.unpack 5 16 (o.getD · 0) j : ℕ) + 1

theorem unpack_take (o : List Fq) (j : Fin (6 * 256)) : Circuit.unpack 5 16 ((o.take 308).getD · 0) j = Circuit.unpack 5 16 (o.getD · 0) j := by
  have : (j : ℕ) / 5 < 308 := by omega
  simp [Circuit.unpack, List.getD_eq_getElem?_getD, List.getElem?_take, this]



/-- The short form: the first opening fixes `w₁`, and with it `c~`. -/
theorem finish_first (A : Mat) (t : Vec 6 Fq) (D : Vec 6 Fq) (mu : Bytes) :
    ∃ r k, Circuit.finish H A t 0 ⟨0, 0, 0, 0, D⟩ mu = .ask r k ∧ (gatesOf r).length = 308 ∧ ∀ o : List Fq,
      CtIs (take 48 (H (mu ++ w1Encode fun j => (Circuit.unpack 5 16 (o.getD · 0) j : ℕ) + 1 - (D j).val))) (k o) := by
  refine ⟨_, _, rfl, by simp [gatesOf, opens], fun o => ?_⟩
  show CtIs _ (Circ.bind (.ret _) _)
  simp only [Circ.bind]
  refine ctIs_bind _ fun o' => ?_
  split
  · exact ctIs_bind _ fun _ => rfl
  · trivial

/-- The wide form, with its empty rounds. -/
theorem wide_first (A : Mat) (t : Vec 6 Fq) (D : Vec 6 Fq) (mu : Bytes) :
    ∃ r k, Band.Engine.atLeast 3 (Band.Circuit.finish H A t 0 ⟨0, 0, 0, 0, 0, D⟩ mu) = .ask r k ∧ (gatesOf r).length = 308 ∧
      ∀ o : List Fq, CtIs (take 48 (H (mu ++ w1Encode fun j => (Circuit.unpack 5 16 (o.getD · 0) j : ℕ) + 1 - (D j).val))) (k o) := by
  refine ⟨_, _, rfl, by simp [gatesOf, opens], fun o => ctIs_atLeast 2 _ ?_⟩
  show CtIs _ (Circ.bind (.ret _) _)
  simp only [Circ.bind]
  refine ctIs_bind _ fun o' => ?_
  split
  · refine ctIs_bind _ fun o'' => ?_
    split
    · exact ctIs_bind _ fun _ => rfl
    · trivial
  · trivial

/-! ## Notes of a program -/
def IsShow : Plan Fq → Prop | .show .. => True | _ => False
/-- Sums and challenges come before the lock, notes and questions after it, no show follows the lock at once, and each note
before the next question is about a message of `M`. The flag tells whether the lock has passed. -/
def Notes : List Bytes → Bool → Plan Fq → Prop
  | M, b, .sum _ k => b = false ∧ ∀ o, Notes M b (k o)
  | M, b, .coin k => b = false ∧ ∀ r, Notes M b (k r)
  | M, b, .echo k => Notes M b k
  | M, b, .show _ note k => (note ≠ [] → b = true ∧ ∀ x ∈ note, x.2 ∈ M) ∧ ∀ o, Notes M b (k o)
  | M, b, .tell _ k => Notes M b k ∧ ¬ IsShow k
  | M, _, .lock k => Notes M true k ∧ ¬ IsShow k
  | _, b, .ask k => b = true ∧ ∀ m, Notes [m] b (k m)
  | _, _, .store .. => True
  | _, _, .stop => True

theorem notes_ite {M : List Bytes} {b : Bool} {p : Prop} {_ : Decidable p} {x y : Plan Fq} (hx : Notes M b x) (hy : Notes M b y) :
    Notes M b (if p then x else y) := by split_ifs <;> assumption
theorem notes_stop {M : List Bytes} {b : Bool} : Notes M b .stop := trivial
theorem notes_echo {M : List Bytes} {b : Bool} {k : Plan Fq} (h : Notes M b k) : Notes M b (.echo k) := h
theorem notes_show {M : List Bytes} {b : Bool} {v : List Fq} {note : Engine.Note} {k : List Fq → Plan Fq}
    (h : note ≠ [] → b = true ∧ ∀ x ∈ note, x.2 ∈ M) (hk : ∀ o, Notes M b (k o)) : Notes M b (.show v note k) := ⟨h, hk⟩
theorem notes_bySums {α : Type} {M : List Bytes} {k : α → List (Engine.Claim Fq) → Plan Fq} (hk : ∀ a cs, Notes M false (k a cs))
    (c : Circ Fq α) (cs) : Notes M false (bySums k c cs) := by
  induction c generalizing cs with
  | ret a => exact hk a cs
  | ask r c ih => exact ⟨rfl, fun o => ih o _⟩
theorem notes_byShows {α : Type} {M : List Bytes} {k : α → Plan Fq} (hk : ∀ a, Notes M true (k a)) (c : Circ Fq α) (note : Engine.Note)
    (hn : ∀ x ∈ note, x.2 ∈ M) : Notes M true (byShows k c note) := by
  induction c generalizing note with
  | ret a => exact hk a
  | ask r c ih => exact ⟨fun _ => ⟨rfl, hn⟩, fun o => ih o [] (by simp)⟩
theorem notes_folds (τ : ℕ → Fq) {M : List Bytes} {k : Plan Fq} (hk : Notes M false (.lock k)) (i m w X Y Z) :
    Notes M false (folds τ k i m w X Y Z) := by
  have last : ∀ (X Y : ℕ → Engine.Ext Fq) (Z : Engine.Ext Fq), Notes M false (Engine.fold 2 1 0 (fun u => Engine.Ext.read τ (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z fun r F G E =>
      if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] fun o =>
        if Engine.Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop) := by
    intro X Y Z
    refine ⟨rfl, fun o => ⟨rfl, fun r => ?_⟩⟩
    with_reducible refine notes_ite notes_stop (notes_echo (notes_show (fun h => absurd rfl h) fun o' => ?_))
    with_reducible exact notes_ite hk notes_stop
  induction i generalizing m w X Y Z with
  | zero => rw [folds]; exact last X Y Z; intro _ _ h; cases h
  | succ i ih =>
    match m with
    | m + 2 => rw [folds]; exact ⟨rfl, fun o => ⟨rfl, fun r => ih ..⟩⟩
    | 0 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
    | 1 => rw [folds]; exact last X Y Z; intro _ _ _ h; cases h
theorem notes_check (τ : ℕ → Fq) (cs) {M : List Bytes} {k : Plan Fq} (hk : Notes M false (.lock k)) : Notes M false (check τ cs k) := by
  unfold check; split_ifs
  · trivial
  · exact ⟨rfl, fun _ => notes_folds τ hk ..⟩
theorem notes_spend (Γ : Suite) (H pk t) (s1 : Vec 5 Fq) (w n) (rs : List (Γ.Ready Fq)) :
    (∀ M, Notes M true (spend Γ H pk t s1 w n none rs)) ∧ ∀ m, Notes [m] true (spend Γ H pk t s1 w n (some m) rs) := by
  induction n generalizing rs with
  | zero => exact ⟨fun _ => by simp [spend, Notes], fun _ => by simp [spend, Notes]⟩
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · exact ⟨fun _ => by simp [spend, Notes], fun _ => by simp [spend, Notes]⟩
    refine ⟨fun M => ?_, fun m => ?_⟩
    · rw [spend]; exact ⟨rfl, fun m => (ih _).2 m⟩
    · rw [spend]
      refine notes_byShows (fun left => ?_) _ _ (by simp; intro a b h; obtain ⟨r', -, e⟩ := List.mem_map.1 (List.mem_of_mem_take h); simp at e; exact e.2.symm)
      split
      · exact ⟨(ih _).1 _, by cases n <;> cases ((r :: rs).drop (w + 1)) <;> simp [spend, IsShow]⟩
      · exact (ih _).2 _

theorem spend_none_shape (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w n : ℕ) (rs : List (Γ.Ready Fq)) :
    ¬ IsShow (spend Γ H pk t s1 w n none rs) := by
  cases n <;> cases rs <;> simp [spend, IsShow]
theorem notes_program (x : Task) (M : List Bytes) (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) : Notes M false (x.program H E n s1 τ) := by
  unfold Task.program
  split
  · refine notes_bySums (fun k cs => notes_check τ cs ⟨?_, ?_⟩) ..
    · cases k
      · trivial
      · refine notes_echo (notes_byShows ?_ _ _ (by simp))
        intro _; trivial
    · cases k <;> simp [IsShow]
  · refine notes_bySums (fun left cs => notes_check τ cs ⟨(notes_spend ..).1 _, ?_⟩) ..
    exact spend_none_shape x.suite H _ _ s1 _ _ _
  · refine ⟨⟨trivial, ?_⟩, ?_⟩ <;> simp [IsShow]
  · trivial

/-! ## The set of attempts -/
/-- An attempt before its first opening, and after it. -/
def Before (s : Sharing) (m : Bytes) (x : Circ Fq (Option Sig) × Vec 6 (ZMod 16)) : Prop :=
  ∃ r k, x.1 = .ask r k ∧ (gatesOf r).length = 308 ∧ ∀ o : List Fq, CtIs (ctOf H E s m (after1 x.2 o)) (k (o.take 308))
def After (s : Sharing) (m : Bytes) (x : Circ Fq (Option Sig) × Vec 6 (ZMod 16)) : Prop := CtIs (ctOf H E s m x.2) x.1

theorem feed_first (s : Sharing) (m : Bytes) :
    ∀ (l : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))) (o : List Fq), (∀ x ∈ l, Before H E s m x) →
      ∀ y ∈ Lead.feed true l o, After H E s m y
  | [], _, _ => by simp [Lead.feed]
  | (.ret a, w) :: l, o, h => by
    obtain ⟨r, k, e, -⟩ := h _ List.mem_cons_self
    cases e
  | (.ask r k, w) :: l, o, h => by
    obtain ⟨r', k', e, hn, hk⟩ := h _ List.mem_cons_self
    cases e
    intro y hy
    simp only [Lead.feed, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rw [hn]; exact hk o
    · exact feed_first s m l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy
theorem feed_later (s : Sharing) (m : Bytes) :
    ∀ (l : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))) (o : List Fq), (∀ x ∈ l, After H E s m x) →
      ∀ y ∈ Lead.feed false l o, After H E s m y
  | [], _, _ => by simp [Lead.feed]
  | (.ret a, w) :: l, o, h => by
    intro y hy
    simp only [Lead.feed, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h _ List.mem_cons_self
    · exact feed_later s m l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy
  | (.ask r k, w) :: l, o, h => by
    intro y hy
    simp only [Lead.feed, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h _ List.mem_cons_self _
    · exact feed_later s m l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy
theorem fresh_before (s : Sharing) (m : Bytes) (wide : Bool) (d : List Fq) :
    Before H E s m ((if wide then Band.Engine.atLeast 3 (Band.Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, 0, (d.getD · 0)⟩ (muOf H E s m))
        else Circuit.finish H (E s.rho) s.t 0 ⟨0, 0, 0, 0, (d.getD · 0)⟩ (muOf H E s m)), fun j => -((d.getD j 0).val : ZMod 16)) := by
  have key : ∀ k : List Fq → Circ Fq (Option Sig), (∀ o : List Fq, CtIs (take 48 (H (muOf H E s m ++ w1Encode fun j =>
      (Circuit.unpack 5 16 (o.getD · 0) j : ℕ) + 1 - ((d.getD · 0) j : Fq).val))) (k o)) →
      ∀ o : List Fq, CtIs (ctOf H E s m (after1 (fun j => -((d.getD j 0).val : ZMod 16)) o)) (k (o.take 308)) := by
    intro k hk o
    have := hk (o.take 308)
    have e : (fun j : Fin (6 * 256) => (Circuit.unpack 5 16 ((o.take 308).getD · 0) j : ZMod 16) + 1 - ((d.getD j 0).val : ZMod 16)) =
        after1 (fun j => -((d.getD j 0).val : ZMod 16)) o := by
      funext j; rw [unpack_take]; simp only [after1]; ring
    simpa only [ctOf, e] using this
  split
  · obtain ⟨r, k, e, hn, hk⟩ := wide_first H (E s.rho) s.t (d.getD · 0) (muOf H E s m)
    exact ⟨r, k, e, hn, key k hk⟩
  · obtain ⟨r, k, e, hn, hk⟩ := finish_first H (E s.rho) s.t (d.getD · 0) (muOf H E s m)
    exact ⟨r, k, e, hn, key k hk⟩

/-! ## What a signature of the coordinator reads -/
/-- Two states that agree on the task, the mode, the program, the lock, the count of openings and the set. -/
structure Same (c d : Lead) : Prop where
  (task : d.task = c.task) (mode : d.mode = c.mode) (plan : d.plan = c.plan) (locked : d.locked = c.locked)
  (shown : d.shown = c.shown) (set : d.set = c.set) (idle : d.idle = c.idle)
theorem Same.rfl' {c : Lead} : Same c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {c d e : Lead} (h : Same c d) (h' : Same d e) : Same c e :=
  ⟨h'.task.trans h.task, h'.mode.trans h.mode, h'.plan.trans h.plan, h'.locked.trans h.locked, h'.shown.trans h.shown, h'.set.trans h.set,
  h'.idle.trans h.idle⟩
theorem same_name (c : Lead) (l : List ℕ) : Same c (c.name l) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same_hush (c : Lead) (i : ℕ) (v : Bool) : Same c (c.hush i v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same_missed (c : Lead) (a : Answers) (i : ℕ) : Same c (c.missed a i) := by
  unfold Lead.missed; split_ifs
  exacts [same_name .., Same.rfl', same_hush ..]
theorem same_back (c : Lead) (i : ℕ) (b : Bytes) : Same c (c.back i b) := by
  unfold Lead.back; split_ifs <;> first | exact Same.rfl' | exact same_name .. | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same_foldl {α : Type} (f : Lead → α → Lead) (hf : ∀ c x, Same c (f c x)) : ∀ (l : List α) (c : Lead), Same c (l.foldl f c)
  | [], _ => Same.rfl'
  | x :: l, c => (hf c x).trans (same_foldl f hf l _)

variable (O : Oracles) (Ends : Rho → Prop)
  (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)

theorem same_sort (c : Lead) (r : List (ℕ × Option Bytes)) : Same c (c.sort O r).2 := by
  unfold Lead.sort
  generalize hF : (fun (x : Answers × Lead) (y : ℕ × Option Bytes) => _) = F
  suffices h : ∀ (l : List (ℕ × Option Bytes)) (p : Answers × Lead), Same c p.2 → Same c (l.foldl F p).2 from h r _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    intro p hp
    refine ih _ ?_
    obtain ⟨i, r⟩ := x
    obtain ⟨a, d⟩ := p
    rw [← hF]
    dsimp only
    generalize hD : (if d.away.getD (d.place i) false = true then d else { d with sent := d.sent.set (d.place i) (d.log.length - 1 + 1) }) = D
    have hcD : Same c D := by
      rw [← hD]; split_ifs
      · exact hp
      · exact hp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split_ifs <;> refine hcD.trans ?_ <;> first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | exact same_back ..
      | exact (same_back ..).trans (same_name ..)
      | exact (same_back ..).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | exact (same_hush ..).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_object (c : Lead) (a : Answers) : Same c (c.object O a) := by
  unfold Lead.object; split_ifs
  · exact Same.rfl'
  · refine same_foldl _ (fun d x => ?_) _ _
    obtain ⟨i, b⟩ := x
    dsimp only
    split
    · split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact same_name ..
    · exact same_name ..

/-! ## The invariant -/
variable (ms : List Bytes)
/-- All attempts of the set have begun, or none. -/
def SetIs (c : Lead) (P : Sharing → Bytes → Circ Fq (Option Sig) × Vec 6 (ZMod 16) → Prop) : Prop :=
  c.set = [] ∨ ∃ s ∈ c.task.sharing, ∃ m ∈ ms.getLast?, ∀ x ∈ c.set, P s m x
/-- What a running coordinator keeps. A set that a show has just begun waits for its first opening. -/
structure Core (c : Lead) : Prop where
  notes : Notes ms.getLast?.toList c.locked c.plan
  unlocked : c.locked = false → c.shown = 0 ∧ c.set = []
  begun : c.set ≠ [] → 1 ≤ c.shown
  fresh : c.shown = 1 → IsShow c.plan → SetIs ms c (Before H E)
  later : ¬ (c.shown = 1 ∧ IsShow c.plan) → SetIs ms c (After H E)
  /-- A declined request goes back to the node before it. -/
  idle : (∀ M, Notes M true c.idle.2) ∧ ¬ IsShow c.idle.2
/-- After a call for votes or a failure the batch signs nothing. -/
def Ended (c : Lead) : Prop := c.mode = .votes ∨ c.mode = .seeds ∨ c.mode = .over
/-- A batch that deals has not locked. -/
def Good (c : Lead) : Prop := Ended c ∨ (Core H E ms c ∧ (c.mode = .dealing → c.locked = false))

/-- The same, but for the mode. -/
structure Like (c d : Lead) : Prop where
  (task : d.task = c.task) (plan : d.plan = c.plan) (locked : d.locked = c.locked) (shown : d.shown = c.shown) (set : d.set = c.set)
  (idle : d.idle = c.idle)
theorem Same.like {c d : Lead} (e : Same c d) : Like c d := ⟨e.task, e.plan, e.locked, e.shown, e.set, e.idle⟩
theorem setIs_same {c d : Lead} {P} (h : SetIs ms c P) (e : d.task = c.task ∧ d.set = c.set) : SetIs ms d P := by
  unfold SetIs; rw [e.2, e.1]; exact h
theorem Core.like {c d : Lead} (h : Core H E ms c) (e : Like c d) : Core H E ms d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.locked, e.plan]; exact h.notes
  · rw [e.locked, e.shown, e.set]; exact h.unlocked
  · rw [e.shown, e.set]; exact h.begun
  · rw [e.shown, e.plan]; exact fun a b => setIs_same ms (h.fresh a b) ⟨e.task, e.set⟩
  · rw [e.shown, e.plan]; exact fun a => setIs_same ms (h.later a) ⟨e.task, e.set⟩
  · rw [e.idle]; exact h.idle
theorem Good.same {c d : Lead} (h : Good H E ms c) (e : Same c d) : Good H E ms d := by
  rcases h with h | ⟨h, h'⟩
  · left; unfold Ended at *; rw [e.mode]; exact h
  · exact Or.inr ⟨h.like H E ms e.like, by rw [e.mode, e.locked]; exact h'⟩
theorem core_good {c : Lead} (h : Core H E ms c) (hm : c.mode ≠ .dealing) : Good H E ms c := Or.inr ⟨h, fun e => absurd e hm⟩

theorem good_fail (c : Lead) : Good H E ms c.fail.2 := Or.inl (Or.inr (Or.inr rfl))
theorem good_vote (c : Lead) : Good H E ms c.vote.2 := Or.inl (Or.inl rfl)
theorem core_send {c : Lead} (h : Core H E ms c) (co : Bytes) (ow : List Bytes) (m : Mode) : Core H E ms (c.send co ow m).2 :=
  h.like H E ms ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem setIs_nil {c : Lead} {P} (h : c.set = []) : SetIs ms c P := Or.inl h
/-- Entering a node keeps the invariant, from a set whose attempts have all begun. -/
theorem core_enter (c : Lead) (P : Plan Fq) (hn : Notes ms.getLast?.toList c.locked P)
    (hu : c.locked = false → c.shown = 0 ∧ c.set = []) (hb : c.set ≠ [] → 1 ≤ c.shown) (ha : SetIs ms c (After H E))
    (hi : (∀ M, Notes M true c.idle.2) ∧ ¬ IsShow c.idle.2) :
    Core H E ms (c.enter H E P) := by
  have plain : ∀ P : Plan Fq, ¬ IsShow P → Notes ms.getLast?.toList c.locked P → Core H E ms { c with plan := P } := fun P hs hn' =>
    ⟨hn', hu, hb, fun _ h => absurd h hs, fun _ => setIs_same ms ha ⟨rfl, rfl⟩, hi⟩
  cases P with
  | lock k =>
    refine ⟨hn.1, fun h => absurd h (by simp [Lead.enter]), hb, fun _ h => absurd h hn.2, fun _ => setIs_same ms ha ⟨rfl, rfl⟩, hi⟩
  | «show» v note k =>
    unfold Lead.enter
    by_cases hl : c.locked = true
    · simp only [hl, not_true_eq_false, if_false]
      rw [hl] at hn
      by_cases hnote : note = []
      · simp only [hnote, if_true]
        refine ⟨by rw [← hnote]; exact hn, fun h => by simp at h, fun _ => Nat.le_add_left 1 c.shown, fun h1 _ => ?_, fun _ => setIs_same ms ha ⟨rfl, rfl⟩, hi⟩
        have : c.shown = 0 := by simpa using h1
        exact setIs_nil ms (by by_contra hne; have := hb hne; omega)
      · simp only [hnote, if_false]
        refine ⟨hn, fun h => by simp at h, fun _ => le_rfl, fun _ _ => ?_, fun h => absurd ⟨rfl, trivial⟩ h, hi⟩
        obtain ⟨-, hm⟩ := hn.1 hnote
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil note hnote
        have hxm := hm x hx
        cases hs : c.task.sharing with
        | none => exact setIs_nil ms (by simp [hs])
        | some s =>
          obtain ⟨m, hlast⟩ : ∃ m, ms.getLast? = some m := by
            cases h : ms.getLast? with
            | none => simp [h] at hxm
            | some m => exact ⟨m, rfl⟩
          refine Or.inr ⟨s, by simp [hs], m, hlast, fun y hy => ?_⟩
          simp only [hs, Option.elim, List.mem_map] at hy
          obtain ⟨⟨d, m'⟩, hd, rfl⟩ := hy
          have : m' = m := by simpa [hlast] using hm _ hd
          subst this
          exact fresh_before H E s m' c.task.wide d
    · have hl' : c.locked = false := by simpa using hl
      simp only [hl', Bool.false_eq_true, not_false_eq_true, if_true]
      obtain ⟨h0, hs⟩ := hu hl'
      rw [hl'] at hn
      exact ⟨hn, fun _ => ⟨h0, hs⟩, hb, fun h => absurd h (by simp [h0]), fun _ => setIs_nil ms hs, hi⟩
  | sum v k => exact plain _ (by simp [IsShow]) hn
  | coin k => exact plain _ (by simp [IsShow]) hn
  | echo k => exact plain _ (by simp [IsShow]) hn
  | tell v k => exact plain _ (by simp [IsShow]) hn
  | ask k => exact plain _ (by simp [IsShow]) hn
  | store rho t s1 => exact plain _ (by simp [IsShow]) hn
  | stop => exact plain _ (by simp [IsShow]) hn

/-! ## The steps of the coordinator -/
theorem feed_length (b : Bool) : ∀ (l : List (Circ Fq (Option Sig) × Vec 6 (ZMod 16))) (o : List Fq), (Lead.feed b l o).length = l.length
  | [], _ => rfl
  | (.ret _, _) :: l, o => by simp [Lead.feed, feed_length b l]
  | (.ask _ _, _) :: l, o => by simp [Lead.feed, feed_length b l]
theorem core_round {c : Lead} (h : Core H E ms c) (hl : c.locked = false) {P : Plan Fq} (hn : Notes ms.getLast?.toList false P) :
    Core H E ms (c.round P) := by
  obtain ⟨h0, hs⟩ := h.unlocked hl
  refine ⟨?_, fun _ => ⟨h0, hs⟩, fun e => absurd hs e, fun e => absurd e (by simp [Lead.round, h0]), fun _ => setIs_nil ms hs, h.idle⟩
  show Notes _ c.locked P
  rw [hl]; exact hn
theorem good_dealt {c : Lead} (h : Core H E ms c) (hl : c.locked = false) (a : Answers) : Good H E ms (c.dealt O H E a).2 := by
  unfold Lead.dealt
  dsimp only
  split_ifs
  · exact good_fail ..
  · exact good_fail ..
  · refine core_good H E ms (core_send H E ms (core_round H E ms ?_ ?_ (notes_program H E _ _ _ _ _)) _ _ _) (by simp [Lead.send, Lead.askAnswers])
    · exact h.like H E ms ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hl
theorem same_foldl_ite {α : Type} (p : α → Bool) (g : Lead → α → Lead) (hg : ∀ d x, Same d (g d x)) :
    ∀ (l : List α) (c : Lead), Same c (l.foldl (fun d x => if p x = true then d else g d x) c) :=
  same_foldl _ fun d x => by show Same d (if p x = true then d else g d x); split_ifs; exacts [Same.rfl', hg d x]
theorem good_answered {c : Lead} (h : Core H E ms c) (a : Answers) : Good H E ms (c.answered a).2 := by
  simp only [Lead.answered]
  split_ifs
  · exact good_fail ..
  · refine core_good H E ms (core_send H E ms (h.like H E ms ?_) _ _ _) (by simp [Lead.send, Lead.askAnswers])
    have hs := fun p l c' => same_foldl_ite p (fun (d : Lead) (y : ℕ × ℕ) => d.missed a y.2) (fun d y => same_missed ..) l c'
    exact ⟨(hs _ _ _).task, (hs _ _ _).plan, (hs _ _ _).locked, (hs _ _ _).shown, (hs _ _ _).set, (hs _ _ _).idle⟩

theorem good_announce {c : Lead} (h : Core H E ms c) {v : List Fq} {k : List Fq → Plan Fq} (hp : c.plan = .sum v k) :
    Good H E ms (c.announce O k).2 := by
  have hn := h.notes; rw [hp] at hn
  obtain ⟨hl, hk⟩ := hn
  have hks := hk c.sums
  rw [hl] at hks
  have go : ∀ (V : Bytes) (P : Plan Fq), Notes ms.getLast?.toList false P →
      Core H E ms (({ c with view := V }.round P).send (3 :: pack c.sums ++ ({ c with view := V }.round P).request.bytes) [] .running).2 :=
    fun V P hP => core_send H E ms (core_round H E ms (c := { c with view := V }) (h.like H E ms ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hl hP) _ _ _
  simp only [Lead.announce]
  cases e : k c.sums <;> rw [e] at hks <;> simp only []
  case coin f =>
    split_ifs
    · exact good_vote ..
    · exact core_good H E ms (go _ _ (hks.2 _)) (by simp [Lead.send, Lead.askAnswers])
  case stop => exact good_vote ..
  all_goals exact core_good H E ms (go _ _ hks) (by simp [Lead.send, Lead.askAnswers])

theorem good_parts {c : Lead} (h : Core H E ms c) {v : List Fq} {k : List Fq → Plan Fq} (hp : c.plan = .sum v k) (a : Answers) :
    Good H E ms (c.parts O k a).2 := by
  have hs : ∀ l, Same c ((c.name l).object O a) := fun l => (same_name c l).trans (same_object O _ a)
  simp only [Lead.parts]
  split_ifs
  · exact good_vote ..
  · exact good_fail ..
  · refine core_good H E ms (core_send H E ms (h.like H E ms ?_) _ _ _) (by simp [Lead.send, Lead.askAnswers])
    exact ⟨(hs _).task, (hs _).plan, (hs _).locked, (hs _).shown, (hs _).set, (hs _).idle⟩
  · refine good_announce H E O ms (v := v) (h.like H E ms ?_) ?_
    · exact ⟨(hs _).task, (hs _).plan, (hs _).locked, (hs _).shown, (hs _).set, (hs _).idle⟩
    · exact (hs _).plan.trans hp
  · refine core_good H E ms (core_send H E ms (h.like H E ms ?_) _ _ _) (by simp [Lead.send, Lead.askAnswers])
    exact ⟨(hs _).task, (hs _).plan, (hs _).locked, (hs _).shown, (hs _).set, (hs _).idle⟩
theorem good_votes (c : Lead) (a : Answers) : Good H E ms (c.relay O a 9 id .seeds).2 := by
  simp only [Lead.relay]; split_ifs
  · exact good_fail ..
  · exact Or.inl (Or.inr (Or.inl rfl))
theorem good_echo {c : Lead} (h : Core H E ms c) {k : Plan Fq} (hp : c.plan = .echo k) (a : Answers) :
    Good H E ms (c.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running).2 := by
  simp only [Lead.relay]; split_ifs
  · exact good_fail ..
  · refine core_good H E ms (core_send H E ms (core_enter H E ms _ k ?_ ?_ ?_ ?_ ?_) _ _ _) (by simp [Lead.send, Lead.askAnswers])
    · have := h.notes; rw [hp] at this; exact this
    · exact h.unlocked
    · exact h.begun
    · exact h.later (by rw [hp]; simp [IsShow])
    · exact h.idle

theorem same_opening {c : Lead} {a : Answers} {n : ℕ} {o : List Fq} {own : List Bytes} {d : Lead}
    (e : c.opening O dec a n = some (o, own, d)) : Same c d := by
  simp only [Lead.opening, Lead.decoded, Option.map_map, Option.map_eq_some_iff, Function.comp_def] at e
  obtain ⟨g, -, e⟩ := e
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem feed_nil (b : Bool) (o : List Fq) : Lead.feed b [] o = [] := rfl
/-- After an opening each attempt of the set has begun. -/
theorem fed_after {c : Lead} (h : Core H E ms c) {v note k} (hp : c.plan = .show v note k) (o : List Fq) :
    SetIs ms { c with set := Lead.feed (decide (c.shown = 1)) c.set o } (After H E) := by
  by_cases hs1 : c.shown = 1
  · rcases h.fresh hs1 (by rw [hp]; trivial) with e | ⟨s, hs, m, hm, hall⟩
    · exact Or.inl (by simp [e, feed_nil])
    · refine Or.inr ⟨s, hs, m, hm, fun y hy => feed_first H E s m c.set o hall y ?_⟩
      simpa [hs1] using hy
  · rcases h.later (fun e => hs1 e.1) with e | ⟨s, hs, m, hm, hall⟩
    · exact Or.inl (by simp [e, feed_nil])
    · refine Or.inr ⟨s, hs, m, hm, fun y hy => feed_later H E s m c.set o hall y ?_⟩
      simpa [hs1] using hy
theorem good_shares {c : Lead} (h : Core H E ms c) {v : List Fq} {note : Engine.Note} {k : List Fq → Plan Fq}
    (hp : c.plan = .show v note k) (a : Answers) : Good H E ms (c.shares O H E dec v k a).2 := by
  have hn := h.notes; rw [hp] at hn
  simp only [Lead.shares]
  split
  · split_ifs
    · exact good_fail ..
    · exact good_vote ..
  · next o own d hop =>
    have hd := same_opening O dec hop
    have hA := fed_after H E ms h hp o
    have hu : c.locked = false → c.shown = 0 ∧ Lead.feed (decide (c.shown = 1)) c.set o = [] := fun e => by
      obtain ⟨h0, hs⟩ := h.unlocked e; exact ⟨h0, by rw [hs]; rfl⟩
    have hb : Lead.feed (decide (c.shown = 1)) c.set o ≠ [] → 1 ≤ c.shown := fun e =>
      h.begun fun e' => e (List.eq_nil_of_length_eq_zero (by rw [feed_length, e']; rfl))
    have go : ∀ (X : Lead) (P : Plan Fq), X.task = c.task → X.locked = c.locked → X.shown = c.shown →
        X.set = Lead.feed (decide (c.shown = 1)) c.set o → X.idle = c.idle → Notes ms.getLast?.toList c.locked P →
        Core H E ms (X.enter H E P) := fun X P e1 e2 e3 e4 e5 hP => core_enter H E ms X P (by rw [e2]; exact hP)
      (by rw [e2, e3, e4]; exact hu) (by rw [e3, e4]; exact hb) (setIs_same ms hA ⟨e1, e4⟩) (by rw [e5]; exact h.idle)
    have hk := hn.2 o
    split
    · split_ifs
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact good_vote ..
    · next P e =>
      rw [e] at hk
      split_ifs
      · refine core_good H E ms (core_send H E ms (go _ _ ?_ ?_ ?_ ?_ ?_ hk) _ _ _) (by simp [Lead.send, Lead.askAnswers]) <;> first | exact hd.task | exact hd.locked | exact hd.shown | exact hd.idle | exact congrArg (fun l => Lead.feed _ l o) hd.set
      · exact good_fail ..
      · refine core_good H E ms (core_send H E ms (go _ _ ?_ ?_ ?_ ?_ ?_ hk) _ _ _) (by simp [Lead.send, Lead.askAnswers]) <;> first | exact hd.task | exact hd.locked | exact hd.shown | exact hd.idle | exact congrArg (fun l => Lead.feed _ l o) hd.set
    · next v' note' P e =>
      rw [e] at hk
      split_ifs
      · refine core_good H E ms (core_send H E ms (go _ _ ?_ ?_ ?_ ?_ ?_ hk) _ _ _) (by simp [Lead.send, Lead.askAnswers]) <;> first | exact hd.task | exact hd.locked | exact hd.shown | exact hd.idle | exact congrArg (fun l => Lead.feed _ l o) hd.set
      · refine core_good H E ms (core_send H E ms (go _ _ ?_ ?_ ?_ ?_ ?_ hk) _ _ _) (by simp [Lead.send, Lead.askAnswers]) <;> first | exact hd.task | exact hd.locked | exact hd.shown | exact hd.idle | exact congrArg (fun l => Lead.feed _ l o) hd.set
    · refine core_good H E ms (core_send H E ms (go _ _ ?_ ?_ ?_ ?_ ?_ hk) _ _ _) (by simp [Lead.send, Lead.askAnswers]) <;> first | exact hd.task | exact hd.locked | exact hd.shown | exact hd.idle | exact congrArg (fun l => Lead.feed _ l o) hd.set

theorem same_decoded {c : Lead} {a : Answers} {kind n tags : ℕ} {g : List (ℕ × List Fq)} {d : Lead}
    (e : c.decoded dec a kind n tags = some (g, d)) : Same c d := by
  simp only [Lead.decoded, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨g', -, -, rfl⟩ := e
  exact (same_name ..).trans (same_name ..)
theorem good_signature {c : Lead} (h : Core H E ms c) (hm : c.mode = .running) {v : List Fq} {k : Plan Fq} (hp : c.plan = .tell v k)
    (n : ℕ) (a : Answers) :
    Good H E ms (c.signature O E dec assemble n k a).2 := by
  have hn := h.notes; rw [hp] at hn
  simp only [Lead.signature]
  cases e : c.decoded dec a 10 n 0 with
  | none => exact good_fail ..
  | some x =>
    obtain ⟨g, d⟩ := x
    have hd := same_decoded dec e
    have core : Core H E ms { d with view := O.view c.view 15 [], plan := k } := by
      refine ⟨?_, ?_, ?_, fun _ hs => absurd hs hn.2, fun _ => ?_, ?_⟩
      · show Notes _ d.locked k; rw [hd.locked]; exact hn.1
      · show d.locked = false → d.shown = 0 ∧ d.set = []; rw [hd.locked, hd.shown, hd.set]; exact h.unlocked
      · show d.set ≠ [] → 1 ≤ d.shown; rw [hd.shown, hd.set]; exact h.begun
      · exact setIs_same ms (h.later (by rw [hp]; simp [IsShow])) ⟨hd.task, hd.set⟩
      · show (∀ M, Notes M true d.idle.2) ∧ ¬ IsShow d.idle.2; rw [hd.idle]; exact h.idle
    simp only [Option.elim]
    split
    · exact core_good H E ms core (by simp [hd.mode, hm])
    · exact good_fail ..
theorem sig_signature {c : Lead} (h : Core H E ms c) {v : List Fq} {k : Plan Fq} (hp : c.plan = .tell v k) (n : ℕ) (a : Answers)
    {σ : Bytes} {t : ℕ} (e : (c.signature O E dec assemble n k a).1 = .signature σ t) :
    ∃ s ∈ c.task.sharing, ∃ m ∈ ms.getLast?, ∃ ct z w1, some σ = assemble (PK.of (s.rho, E s.rho) s.t).encode ct z w1 ∧
      ct = take 48 (H (take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m)) ++ w1Encode w1)) := by
  simp only [Lead.signature] at e
  cases ed : c.decoded dec a 10 n 0 with
  | none => simp [ed, Lead.fail] at e
  | some x =>
    obtain ⟨g, d⟩ := x
    simp only [ed, Option.elim] at e
    split at e
    · rename_i σ' hσ
      simp only [Event.signature.injEq] at e
      obtain ⟨rfl, -⟩ := e
      cases hs : c.task.sharing with
      | none => simp [hs] at hσ
      | some s =>
        cases hf : List.find? Lead.running c.set with
        | none => simp [hs, hf] at hσ
        | some x =>
          obtain ⟨cx, w⟩ := x
          cases cx with
          | ret r => simp [hs, hf] at hσ
          | ask r f =>
            cases hf' : f (c.value g n) with
            | ask r' f' => simp [hs, hf, hf'] at hσ
            | ret y =>
              cases y with
              | none => simp [hs, hf, hf'] at hσ
              | some σ'' =>
                simp [hs, hf, hf'] at hσ
                rcases h.later (by rw [hp]; simp [IsShow]) with e0 | ⟨s', hs', m, hm, hall⟩
                · simp [e0] at hf
                · have hs'' : s' = s := by rw [hs] at hs'; exact (Option.some_inj.1 hs').symm
                  subst hs''
                  have hmem := List.mem_of_find?_eq_some hf
                  have h2 := hall _ hmem (c.value g n)
                  rw [hf'] at h2
                  exact ⟨s', rfl, m, hm, σ''.ct, σ''.z, w, hσ.symm, h2⟩
    · simp [Lead.fail] at e

theorem good_stored (c : Lead) (rho : Rho) (t : Vec 6 Fq) (a : Answers) : Good H E ms (c.stored O E Ends rho t a).2 := by
  simp only [Lead.stored]; split_ifs <;> first | exact good_fail .. | exact Or.inl (Or.inr (Or.inr rfl))
theorem good_given (c : Lead) (a : Answers) : Good H E ms (c.given O a).2 := Or.inl (Or.inr (Or.inr rfl))
theorem good_replay (c : Lead) (a : Answers) : Good H E ms (c.replay O H E Ends a).2 := Or.inl (Or.inr (Or.inr rfl))
theorem good_attested {c : Lead} (h : Good H E ms c) (r : List (ℕ × Option Bytes)) : Good H E ms (c.attested O r).2 := by
  simp only [Lead.attested]
  split_ifs
  · exact good_fail ..
  · refine h.same H E ms ((same_foldl _ (fun d x => ?_) _ _).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    beta_reduce
    split_ifs
    · exact Same.rfl'
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact same_name ..
    · exact same_hush ..
/-- A struck request fails, or goes back to the node before it. -/
theorem strike_form (c : Lead) : ∃ sent behind, let d := { c with sent, behind }
    c.strike = d.fail ∨ c.strike = (.declined, { d with log := d.log.dropLast, view := d.idle.1, plan := d.idle.2 }) := by
  have all : ∀ (l : List ℕ) (F : Lead → ℕ → Lead), (∀ d i, ∃ sent behind, F d i = { d with sent, behind }) → ∀ c : Lead,
      ∃ sent behind, l.foldl F c = { c with sent, behind } := fun l F h => by
    induction l with
    | nil => exact fun c => ⟨_, _, rfl⟩
    | cons i l ih => intro c; obtain ⟨s, b, e⟩ := h c i; obtain ⟨s', b', e'⟩ := ih (F c i); exact ⟨s', b', by rw [List.foldl_cons, e', e]⟩
  unfold Lead.strike
  extract_lets d
  obtain ⟨s, b, e⟩ : ∃ sent behind, d = { c with sent, behind } := all _ _ (fun d i => by dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩) c
  refine ⟨s, b, ?_⟩
  rw [e]; split_ifs
  exacts [.inl rfl, .inr rfl]
/-- The last step of incoming, by mode and node. -/
def dispatch (c : Lead) (a : Answers) : Event × Lead :=
  match c.mode, c.plan with
  | .dealing, _ => c.dealt O H E a
  | .answers, _ => c.answered a
  | .votes, _ => c.relay O a 9 id .seeds
  | .seeds, _ => c.replay O H E Ends a
  | .running, .sum _ k => c.parts O k a
  | .running, .echo k => if c.locked ∧ c.task.kind = Kind.sign ∧ a.length < c.task.who.T then c.strike else
    let c := c.object O a
    if c.Objected then c.askAnswers else if ¬ c.locked ∧ ∃ x ∈ a, x.2 = [3] then c.vote
    else c.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running
  | .running, .show v _ k => c.shares O H E dec v k a
  | .running, .tell v k => if c.task.kind = Kind.reshare then c.given O a else c.signature O E dec assemble v.length k a
  | .running, .store rho t _ => c.stored O E Ends rho t a
  | _, _ => c.fail
set_option maxHeartbeats 4000000 in
theorem good_dispatch {c : Lead} (h : Good H E ms c) (a : Answers) : Good H E ms (dispatch H E O Ends dec assemble c a).2 := by
  unfold dispatch
  have core : ∀ m, c.mode = m → m = .dealing ∨ m = .answers ∨ m = .running → Core H E ms c := fun m e hm => by
    rcases h with h | h
    · unfold Ended at h; rw [e] at h; rcases hm with rfl | rfl | rfl <;> simp at h
    · exact h.1
  split
  · next e =>
    have hc := core _ e (Or.inl rfl)
    have hl : c.locked = false := by
      rcases h with h | h
      · unfold Ended at h; rw [e] at h; simp at h
      · exact h.2 e
    exact good_dealt H E O ms hc hl a
  · next e => exact good_answered H E ms (core _ e (Or.inr (Or.inl rfl))) a
  · exact good_votes H E O ms c a
  · exact good_replay H E O Ends ms c a
  · next v k e p => exact good_parts H E O ms (core _ e (Or.inr (Or.inr rfl))) p a
  · next k e p =>
    have hc := core _ e (Or.inr (Or.inr rfl))
    split_ifs with hdecl
    · obtain ⟨s, b, e' | e'⟩ := strike_form c <;> rw [e']
      · exact good_fail ..
      refine core_good H E ms ⟨?_, fun h' => absurd (hdecl.1.symm.trans h') (by simp), hc.begun, fun _ hs => absurd hs hc.idle.2, fun _ => ?_, hc.idle⟩
        (by simp [e])
      · show Notes _ c.locked c.idle.2; rw [hdecl.1]; exact hc.idle.1 _
      · exact setIs_same ms (hc.later (by rw [p]; simp [IsShow])) ⟨rfl, rfl⟩
    have hs := same_object O c a
    have hc' := hc.like H E ms hs.like
    simp only []
    split_ifs
    · exact core_good H E ms (core_send H E ms hc' _ _ _) (by simp [Lead.send, Lead.askAnswers])
    · exact good_vote ..
    · exact good_echo H E O ms hc' (hs.plan.trans p) a
  · next v note k e p => exact good_shares H E O dec ms (core _ e (Or.inr (Or.inr rfl))) p a
  · next v k e p =>
    split_ifs
    · exact good_given H E O ms c a
    · exact good_signature H E O dec assemble ms (core _ e (Or.inr (Or.inr rfl))) e p _ a
  · exact good_stored H E O Ends ms c _ _ a
  · exact good_fail ..

set_option maxHeartbeats 4000000 in
theorem good_rest {c : Lead} (h : Good H E ms c) (replies : List (ℕ × Option Bytes)) : Good H E ms (
  let (a, c) := c.sort O replies
  if c.side matches .none ∧ (a.length < c.task.who.T ∨ c.mode matches .seeds ∨ (c.mode matches .running ∧ ¬ c.locked ∧ c.plan matches .show ..)) ∧
      c.lacking ≠ [] ∧ c.vouched.1 + 1 = c.log.length then
    (Event.next, { c with held := a, side := .attest }) else
  let (a, c) := if c.side matches .again then
    (c.held.merge a fun x y => x.1 < y.1, { c.name c.lacking with held := [], side := .none }) else (a, c)
  match c.mode, c.plan with
  | .dealing, _ => c.dealt O H E a
  | .answers, _ => c.answered a
  | .votes, _ => c.relay O a 9 id .seeds
  | .seeds, _ => c.replay O H E Ends a
  | .running, .sum _ k => c.parts O k a
  | .running, .echo k => if c.locked ∧ c.task.kind = Kind.sign ∧ a.length < c.task.who.T then c.strike else
    let c := c.object O a
    if c.Objected then c.askAnswers else if ¬ c.locked ∧ ∃ x ∈ a, x.2 = [3] then c.vote
    else c.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running
  | .running, .show v _ k => c.shares O H E dec v k a
  | .running, .tell v k => if c.task.kind = Kind.reshare then c.given O a else c.signature O E dec assemble v.length k a
  | .running, .store rho t _ => c.stored O E Ends rho t a
  | _, _ => c.fail).2 := by
  have hd := same_sort O c replies
  split
  next a d heq =>
  rw [heq] at hd
  have hgd := h.same H E ms hd
  split_ifs
  · exact hgd.same H E ms ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show Good H E ms (dispatch H E O Ends dec assemble { d.name d.lacking with held := [], side := .none }
      (d.held.merge a fun x y => x.1 < y.1)).2
    refine good_dispatch H E O Ends dec assemble ms (hgd.same H E ms ?_) _
    exact Same.trans (same_name d d.lacking) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show Good H E ms (dispatch H E O Ends dec assemble d a).2
    exact good_dispatch H E O Ends dec assemble ms hgd _
set_option maxHeartbeats 4000000 in
theorem good_incoming {c : Lead} (h : Good H E ms c) (r : List (ℕ × Option Bytes)) :
    Good H E ms (c.incoming O H E Ends dec assemble r).2 := by
  unfold Lead.incoming
  split_ifs
  · exact h
  · exact h
  · exact good_attested H E O ms h _
  · exact good_rest H E O Ends dec assemble ms h _

/-! ## Which step gives a signature -/
/-- The event is not a signature. -/
def NoSig : Event → Prop | .signature .. => False | _ => True
theorem noSig_send (c : Lead) (co : Bytes) (ow : List Bytes) (m : Mode) : NoSig (c.send co ow m).1 := trivial
theorem noSig_fail (c : Lead) : NoSig c.fail.1 := trivial
theorem noSig_vote (c : Lead) : NoSig c.vote.1 := trivial
theorem noSig_dealt (c : Lead) (a : Answers) : NoSig (c.dealt O H E a).1 := by
  unfold Lead.dealt; dsimp only; split_ifs <;> trivial
theorem noSig_answered (c : Lead) (a : Answers) : NoSig (c.answered a).1 := by
  simp only [Lead.answered]; split_ifs <;> trivial
theorem noSig_relay (c : Lead) (a : Answers) (kind : ℕ) (f : Lead → Lead) (m : Mode) : NoSig (c.relay O a kind f m).1 := by
  simp only [Lead.relay]; split_ifs <;> trivial
theorem noSig_announce (c : Lead) (k : List Fq → Plan Fq) : NoSig (c.announce O k).1 := by
  simp only [Lead.announce]; cases k c.sums <;> simp only [] <;> split_ifs <;> trivial
theorem noSig_parts (c : Lead) (k : List Fq → Plan Fq) (a : Answers) : NoSig (c.parts O k a).1 := by
  simp only [Lead.parts]; split_ifs <;> first | trivial | exact noSig_announce ..
theorem noSig_shares (c : Lead) (v : List Fq) (k : List Fq → Plan Fq) (a : Answers) : NoSig (c.shares O H E dec v k a).1 := by
  simp only [Lead.shares]; split
  · split_ifs <;> trivial
  · split <;> (try split_ifs) <;> trivial
theorem noSig_stored (c : Lead) (rho : Rho) (t : Vec 6 Fq) (a : Answers) : NoSig (c.stored O E Ends rho t a).1 := by
  simp only [Lead.stored]; split_ifs <;> trivial
theorem noSig_given (c : Lead) (a : Answers) : NoSig (c.given O a).1 := by
  simp only [Lead.given]; split_ifs <;> trivial
theorem noSig_attested (c : Lead) (r : List (ℕ × Option Bytes)) : NoSig (c.attested O r).1 := by
  simp only [Lead.attested]; split_ifs <;> trivial
theorem ne_sig {e : Event} (h : NoSig e) {σ : Bytes} {t : ℕ} : e ≠ .signature σ t := by rintro rfl; exact h

/-- The conclusion of Outputs for one state. -/
def SigOk (ms : List Bytes) (c : Lead) (σ : Bytes) : Prop :=
  ∃ s ∈ c.task.sharing, ∃ m ∈ ms.getLast?, ∃ ct z w1, some σ = assemble (PK.of (s.rho, E s.rho) s.t).encode ct z w1 ∧
    ct = take 48 (H (take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m)) ++ w1Encode w1))
set_option maxHeartbeats 4000000 in
theorem sig_dispatch {c : Lead} (h : Good H E ms c) (a : Answers) {σ : Bytes} {t : ℕ}
    (e : (dispatch H E O Ends dec assemble c a).1 = .signature σ t) : SigOk H E assemble ms c σ := by
  unfold dispatch at e
  split at e
  · exact absurd e (ne_sig (noSig_dealt ..))
  · exact absurd e (ne_sig (noSig_answered ..))
  · exact absurd e (ne_sig (noSig_relay ..))
  · exact absurd e (by simp [Lead.replay, Lead.fail])
  · exact absurd e (ne_sig (noSig_parts ..))
  · dsimp only at e
    split_ifs at e
    · obtain ⟨s, b, e' | e'⟩ := strike_form c <;> rw [e'] at e <;> cases e
    · exact absurd e (ne_sig (noSig_send ..))
    · exact absurd e (ne_sig (noSig_vote ..))
    · exact absurd e (ne_sig (noSig_relay ..))
  · exact absurd e (ne_sig (noSig_shares ..))
  · next v k hm hp =>
    split_ifs at e
    · exact absurd e (ne_sig (noSig_given ..))
    · rcases h with h | h
      · unfold Ended at h; rw [hm] at h; simp at h
      · exact sig_signature H E O dec assemble ms h.1 hp _ _ e
  · exact absurd e (ne_sig (noSig_stored ..))
  · exact absurd e (ne_sig (noSig_fail ..))

theorem sig_incoming {c : Lead} (h : Good H E ms c) (r : List (ℕ × Option Bytes)) {σ : Bytes} {t : ℕ}
    (e : (c.incoming O H E Ends dec assemble r).1 = .signature σ t) : SigOk H E assemble ms c σ := by
  have key : ∀ d a, Same c d → (dispatch H E O Ends dec assemble d a).1 = .signature σ t → SigOk H E assemble ms c σ :=
    fun d a hd e => by have := sig_dispatch H E O Ends dec assemble ms (h.same H E ms hd) a e; unfold SigOk at *; rwa [hd.task] at this
  unfold Lead.incoming at e
  split_ifs at e
  · exact absurd e (ne_sig (noSig_attested ..))
  · have hd := same_sort O c (c.served.map fun i => (i, ((r.filter (·.1 = i)).findSome? (·.2)).filter (· ≠ [])))
    extract_lets replies at e
    split at e
    next a d heq =>
    rw [show Lead.sort O c _ = (a, d) from heq] at hd
    split_ifs at e
    · exact key { d.name d.lacking with held := [], side := .none } (d.held.merge a fun x y => x.1 < y.1)
        ⟨hd.task, hd.mode, hd.plan, hd.locked, hd.shown, hd.set, hd.idle⟩ e
    · exact key d a hd e
theorem good_sign {c : Lead} (h : Good H E ms c) (m : Bytes) (ps : List ℕ) (as : List Bytes) (e : (c.sign O m ps as).1 = true) :
    Good H E (ms ++ [m]) (c.sign O m ps as).2 := by
  unfold Lead.sign at e ⊢
  split at e
  · next k hm hp =>
    rcases h with h | ⟨h, -⟩
    · unfold Ended at h; rw [hm] at h; simp at h
    have hn := h.notes; rw [hp] at hn
    dsimp only at e ⊢
    split_ifs at e ⊢
    all_goals refine core_good H E _ (core_send H E _ ?_ _ _ _) (by simp [Lead.send])
    all_goals refine ⟨?_, fun x => absurd (hn.1.symm.trans x) (by simp), fun x => absurd rfl x,
      fun _ _ => Or.inl rfl, fun _ => Or.inl rfl, fun M => ?_, ?_⟩
    · simpa using hn.2 m
    · show Notes M true c.plan; rw [hp]; exact ⟨rfl, hn.1 ▸ hn.2⟩
    · show ¬ IsShow c.plan; rw [hp]; exact id
    · simpa using hn.2 m
    · show Notes M true c.plan; rw [hp]; exact ⟨rfl, hn.1 ▸ hn.2⟩
    · show ¬ IsShow c.plan; rw [hp]; exact id
  · simp at e
theorem good_reaches {c : Lead} {ms : List Bytes} (h : Reaches O H E Ends dec assemble c ms) : Good H E ms c := by
  induction h with
  | lead x book hellos c e =>
    simp only [lead, Option.bind_eq_bind] at e
    split_ifs at e
    · obtain ⟨B, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      exact Or.inr ⟨⟨trivial, fun _ => ⟨rfl, rfl⟩, fun x => absurd rfl x, fun _ _ => Or.inl rfl, fun _ => Or.inl rfl,
        fun _ => trivial, id⟩, fun _ => rfl⟩
    · simp at e
  | incoming r _ ih => exact good_incoming H E O Ends dec assemble _ ih r
  | sign m ps as _ e ih => exact good_sign H E O _ ih m ps as e
theorem outputs : Outputs O H E Ends dec assemble := fun _ ms r _ _ h e =>
  sig_incoming H E O Ends dec assemble ms (good_reaches H E O Ends dec assemble h) r e
end Gyre.Party
