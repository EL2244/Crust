import MoulinHelped.Sealed.OnBytes.Proof.CoreFormed
import MoulinHelped.Sealed.OnBytes.Proof.CoreReplyTake
import MoulinHelped.Sealed.OnBytes.Proof.NodesStill
/-! # What a process reads from bytes, and which steps write the log of hashes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {i : Party G} {l : Shares G} {a : Proc G} {s : Mid G} {b : Books D} {σ : Under G}

/-! ## Steps that leave the log of hashes alone -/
def logs : Want G → Bool | .hash _ | .nonce _ => true | _ => false
def Quiet' : Steps G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ y, Quiet' (k y)
  | .ask x k => logs x = false ∧ ∀ y, Quiet' (k y)
structure Mum (p : Steps G α) : Prop where out : Quiet' p
theorem Mum.ret (x : α) : Mum (pure x : Steps G α) := ⟨trivial⟩
theorem Mum.want {x : Want G} (h : logs x = false) : Mum (want x) := ⟨h, fun _ => trivial⟩
theorem Mum.bind {p : Steps G α} {f : α → Steps G β} (h : Mum p) (h' : ∀ x, Mum (f x)) : Mum (p >>= f) := by
  refine ⟨show Quiet' (p.bind f) from ?_⟩
  obtain ⟨h⟩ := h
  induction p with
  | ret x => exact (h' x).1
  | draw q k ih => exact fun y => ih y (h y)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Mum.map {p : Steps G α} (f : α → β) (h : Mum p) : Mum (f <$> p) := h.bind fun _ => .ret _
theorem Mum.mapM {f : α → Steps G β} (h : ∀ x, Mum (f x)) (l : List α) : Mum (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => .ret _
theorem Mum.each {n : ℕ} {f : Fin n → Steps G β} (h : ∀ x, Mum (f x)) : Mum (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .ret _
theorem Mum.via {Q : Type} {R : Q → Type} {r : (x : Q) → Steps G (R x)} (h : ∀ x, Mum (r x)) (p : Prog Q R α) : Mum (p.via r) := by
  induction p with
  | ret x => exact .ret _
  | draw q k ih => exact ⟨fun y => (ih y).1⟩
  | ask x k ih => exact (h x).bind ih
theorem seen_mum (x : Want G) (h : logs x = false) : (does g true true true i x s).2.seen = s.seen := by
  cases x with
  | hash | nonce => cases h
  | close l v S last m =>
    rw [does_close]; split
    · rfl
    · unfold Mid.closed; split <;> rfl
  | check => rw [does_check]
  | due => rw [does_due]
  | expects => rw [does_expects]
  | verdict => rw [does_verdict]
  | deposit => rw [does_deposit]; split <;> rfl
  | padded =>
    rw [does_padded]; split
    · rfl
    · unfold Mid.paddedAt; dsimp only; split <;> rfl
  | _ => simp
theorem Mum.seen {p : Steps G α} (h : Mum p) (s : Mid G) : (lefts g i p s).2.seen = s.seen := by
  obtain ⟨h⟩ := h
  induction p generalizing s with
  | ret x => rfl
  | draw q k ih => exact ih _ s (h _)
  | ask x k ih => rw [lefts, runs_ask]; exact (ih _ _ (h.2 _)).trans (seen_mum x h.1)
theorem keys_does (x : Want G) : (does g true true true i x s).2.keys = s.keys := by
  cases x with
  | hash | nonce => rfl
  | close l v S last m =>
    rw [does_close]; split
    · rfl
    · unfold Mid.closed; split <;> rfl
  | check => rw [does_check]
  | due => rw [does_due]
  | expects => rw [does_expects]
  | verdict => rw [does_verdict]
  | deposit => rw [does_deposit]; split <;> rfl
  | padded =>
    rw [does_padded]; split
    · rfl
    · unfold Mid.paddedAt; dsimp only; split <;> rfl
  | _ => simp
theorem keys_runs (p : Steps G α) (s : Mid G) : (lefts g i p s).2.keys = s.keys := by
  induction p generalizing s with
  | ret x => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => rw [lefts, runs_ask]; exact (ih _ _).trans (keys_does x)
theorem leaves_runs {P : α → Prop} {p : Steps G α} (h : Leaves P p) (s : Mid G) : P (lefts g i p s).1 := by
  induction p generalizing s with
  | ret x => exact h
  | draw q k ih => exact ih _ (h _) s
  | ask x k ih => rw [lefts, runs_ask]; exact ih _ (h _) _
theorem mum_inner (c old new k x) : Mum (a.inner i D l c old new k x) := by
  refine (Mum.via (fun y => ?_) _).bind fun y => ?_
  · rcases y with _ | ⟨_, _, _ | _⟩ | _ | _
    exacts [.want rfl, (Mum.want rfl).bind fun _ => .want rfl, (Mum.want rfl).bind fun _ => .want rfl, .ret _, .want rfl]
  dsimp only
  split
  · split
    exacts [Mum.bind (Mum.each fun _ => by exact .want (x := .tag ..) rfl) fun _ => .ret _, (Mum.ret _).bind fun _ => .ret _]
  · exact (Mum.ret _).bind fun _ => .ret _
theorem mum_coins (salt) : Mum (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [(Mum.want rfl).bind fun _ => Mum.map _ (Mum.each fun _ => by exact Mum.map _ (.want (x := .pub _) rfl)), .ret _]
theorem mum_asked {q : X α} : Mum (q.via (want <| .ora ·) : Steps G α) := .via (fun _ => .want rfl) _
theorem mum_padded (k b v f next) : Mum (a.padded i k b v f next) := (Mum.want rfl).bind fun _ => .ret _
/-- A step keeps the task and its parts. -/
theorem take_keeps (armed : List (Request (types G V))) (x) : Leaves (fun y => ∀ z ∈ y, z.2.t = a.t ∧ z.2.parts = a.parts) (a.take i D l armed x) := by
  have any {γ} {p : Steps G γ} {f : γ → Steps G (Option (Word G × Proc G))} (h : ∀ y, Leaves (fun y => ∀ z ∈ y, z.2.t = a.t ∧ z.2.parts = a.parts) (f y)) :
      Leaves (fun y => ∀ z ∈ y, z.2.t = a.t ∧ z.2.parts = a.parts) (p >>= f) := Rule.leaves_bind (Rule.leaves_true p) fun y _ => h y
  have one {z : Word G × Proc G} (h : z.2.t = a.t ∧ z.2.parts = a.parts) :
      Leaves (fun y => ∀ z ∈ y, z.2.t = a.t ∧ z.2.parts = a.parts) (pure (some z) : Steps G _) := fun _ m => by cases m; exact h
  have no : Leaves (fun y => ∀ z ∈ y, z.2.t = a.t ∧ z.2.parts = a.parts) (pure none : Steps G (Option (Word G × Proc G))) := nofun
  unfold Proc.take
  split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    refine any fun _ => ?_
    split
    · exact one ⟨rfl, rfl⟩
    exact any fun _ => any fun _ => any fun _ => any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rw [reply_eq]
    refine any fun _ => ?_
    split
    · exact one ⟨rfl, rfl⟩
    refine any fun _ => ?_
    split
    · exact one ⟨rfl, rfl⟩
    refine any fun _ => any fun _ => any fun y => ?_
    unfold afterInner; split
    · exact any fun _ => any fun _ => one ⟨rfl, rfl⟩
    · exact one ⟨rfl, rfl⟩
    · unfold Proc.deposit; split
      exacts [any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩, one ⟨rfl, rfl⟩]
  | handed marks => dsimp only; split; exacts [any fun _ => one ⟨rfl, rfl⟩, no]
  | stop =>
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, any fun _ => any fun _ => any fun _ => one ⟨rfl, rfl⟩]
  | sign k r =>
    dsimp only; split
    swap; · exact no
    unfold Proc.sign; split
    swap; · exact no
    refine any fun _ => any fun _ => ?_
    split; exacts [one ⟨rfl, rfl⟩, no]
  | online k x tags =>
    dsimp only; split
    swap; · exact no
    unfold Proc.online; split
    swap; · exact no
    split
    exacts [any fun _ => any fun _ => one ⟨rfl, rfl⟩, no]
  | fast k r =>
    dsimp only; split
    swap; · exact no
    unfold Proc.fast; split
    swap; · exact no
    split
    · exact no
    refine any fun _ => any fun _ => ?_
    split
    exacts [any fun _ => one ⟨rfl, rfl⟩, no]
  | sum k y =>
    dsimp only; unfold Proc.sum; split
    swap; · exact no
    split
    swap; · exact no
    refine any fun _ => ?_
    split
    swap; · exact one ⟨rfl, rfl⟩
    dsimp only
    split <;> refine any fun _ => ?_ <;> split <;> first | exact one ⟨rfl, rfl⟩ | exact any fun _ => any fun _ => one ⟨rfl, rfl⟩
  | drop => dsimp only; split; exacts [one ⟨rfl, rfl⟩, no]
  | spoil k =>
    show Leaves _ (pure _)
    cases a.memory.phases (k + 1)
    exacts [no, one ⟨rfl, rfl⟩]
  | pass => exact no

/-! ## A reply of the batch, cut -/
section Cut
variable (t : Task G) (d : ℕ) (y : Bytes)
def sumLen (d : ℕ) : ℕ := if d ≤ 1 then 0 else 48
def Short : Prop := y.length < 64 * ((taggers t d).sort (· ≤ ·)).length + sumLen d
def innerLen : ℕ := y.length - 64 * ((taggers t d).sort (· ≤ ·)).length - sumLen d
def innerOf : Bytes × Bytes := unframe (y.take (innerLen t d y))
def sumOf : Bytes := (y.drop (innerLen t d y)).take (sumLen d)
def markOf : Option Mark := if sumLen d = 0 then none else some (block 48 (sumOf t d y) 0)
def listOf : Listing G := let s := (taggers t d).sort (· ≤ ·); let row := (List.range s.length).map (block 64 (y.drop (innerLen t d y + sumLen d)))
  ⟨fun j => row.getD (s.idxOf j) 0, (innerOf t d y).1, row⟩
variable (D)
def firstOf : Input G V := match D.wire.nonces t (innerOf t d y).1, (innerOf t d y).2 with | some u, [] => .first u (listOf t d y) | _, _ => .drop
def replyOf (rid : Dig) (i : Party G) (e : Vals) (u : Stream) : Input G V :=
  match D.wire.common t d rid u (innerOf t d y).1, D.wire.own t d i e (innerOf t d y).2 with
  | some r, some x => .reply r x.1 x.2 (markOf t d y) (listOf t d y) ((innerOf t d y).2 ++ sumOf t d y)
  | _, _ => .drop
end Cut
theorem reads_reply (y) : a.reads i D l (.reply y) = if ready a.memory then pure .pass else if Short a.t a.depth y then pure .drop else
    if a.depth = 0 then pure (firstOf D a.t a.depth y) else
      (if a.depth = 2 then want (.pub (.audit a.rid (D.wire.word a.t (innerOf a.t a.depth y).1))) else pure 0) >>= fun u =>
        pure (replyOf D a.t a.depth y a.rid i (lastEntry i a.memory) u) := by
  rw [Proc.reads]
  unfold Short firstOf replyOf markOf listOf sumOf innerOf innerLen sumLen
  dsimp only
  split_ifs <;> rfl
def pureOf : Steps G (Input G V) → Input G V | .ret x => x | _ => .pass
variable (D g i l a) in
/-- The input that the process reads. -/
def readAt : Feed → Input G V
  | .reply y => if ready a.memory then .pass else if Short a.t a.depth y then .drop else if a.depth = 0 then firstOf D a.t a.depth y else
      replyOf D a.t a.depth y a.rid i (lastEntry i a.memory) (auditOn D g a.t a.depth a.rid (innerOf a.t a.depth y).1)
  | y => pureOf (a.reads i D l y)
theorem left_reads (y) : lefts g i (a.reads i D l y) s = (readAt D g i l a y, s) := by
  cases y with
  | reply y =>
    rw [reads_reply, readAt, auditOn]
    split_ifs
    · rfl
    · rfl
    · rfl
    · exact runs_then _ ((runs_want ..).trans (does_pub ..))
    · rfl
  | _ => rfl
theorem right_reads (y) : rights g ((a.reads i D l y).via (b.mock i)) σ = .pure (readAt D g i l a y, σ) := by
  cases y with
  | reply y =>
    rw [reads_reply, readAt, auditOn]
    split_ifs
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  | _ => rfl
variable (D g i a) in
/-- What an input that was read meets. -/
def Legible : Input G V → Prop
  | .first _ list => only a.t.parties list.of = spreadOn a.t.parties list.row
  | .reply r h tags sm list own => only (taggers a.t a.depth) list.of = spreadOn (taggers a.t a.depth) list.row ∧
      D.wire.common a.t a.depth a.rid (auditOn D g a.t a.depth a.rid list.common) list.common = some r ∧
      ∃ p, D.wire.own a.t a.depth i (lastEntry i a.memory) p = some (h, tags) ∧
        (a.depth ≤ 1 ∧ sm = none ∧ own = p ∨ ¬ a.depth ≤ 1 ∧ ∃ z : Bytes, z.length = 48 ∧ sm = some (block 48 z 0) ∧ own = p ++ z)
  | .online k e _ => ((a.quick k).isNone ∧ ∃ c κ s, a.memory.phases (k + 1) = some c ∧ c.wait = some κ ∧ c.log.head? = some s) ∧ ∀ c ∈ a.memory.phases (k + 1), let f := faceAt c; f.echo ≠ ∅ ∧
      (f.lists → ¬ f.spread → D.wire.unlisted f.task f.depth (D.wire.listed f (only a.t.holders e)) = only a.t.holders e)
  | _ => True
theorem legible_read (y) : Legible D g i a (readAt D g i l a y) := by
  cases y with
  | reply y =>
    rw [readAt]
    split_ifs with c₁ c₂ c₃
    · trivial
    · trivial
    · unfold firstOf; split
      · show _ = _; unfold listOf; rw [c₃]; rfl
      · trivial
    · unfold replyOf; split
      swap; · trivial
      rename_i r x e₁ e₂
      refine ⟨rfl, e₁, _, e₂, ?_⟩
      by_cases c : a.depth ≤ 1
      · exact .inl ⟨c, by simp [markOf, sumLen, c], by simp [sumOf, sumLen, c]⟩
      · refine .inr ⟨c, _, ?_, by simp [markOf, sumLen, c], rfl⟩
        simp only [Short, sumLen, if_neg c, not_lt] at c₂
        simp only [sumOf, innerLen, sumLen, if_neg c, List.length_take, List.length_drop]; omega
  | handed y => simp only [readAt, Proc.reads, pureOf, pure]; split_ifs <;> trivial
  | stop => simp only [readAt, Proc.reads, pureOf, pure]; split_ifs <;> trivial
  | sign k y =>
    simp only [readAt, Proc.reads, pureOf, pure]
    split
    · split_ifs <;> trivial
    · trivial
  | online k y =>
    simp only [readAt, Proc.reads, pureOf, pure]
    split
    · trivial
    rename_i c e
    split
    swap; · trivial
    rename_i wt hd
    split_ifs with q r u
    · trivial
    · cases D.wire.sum _ i _ _ <;> trivial
    · trivial
    split
    swap; · trivial
    split_ifs with v
    · trivial
    refine ⟨⟨by simpa using q, c, _, _, e, wt, hd⟩, fun c' m => ?_⟩
    cases e.symm.trans m
    exact ⟨u, fun v₁ v₂ => not_not.1 fun v₃ => v ⟨v₁, v₂, v₃⟩⟩
/-- Only a reply in a phase can fail in six rounds. -/
theorem falls_other {y} (n : ∀ k z, y ≠ .online k z) (c : Proc G) (w) : c.falls i D (readAt D g i l a y) w = false := by
  cases y with
  | reply y =>
    rw [readAt]
    split_ifs
    · rfl
    · rfl
    · unfold firstOf; split <;> rfl
    · unfold replyOf; split <;> rfl
  | handed y => simp only [readAt, Proc.reads, pureOf, pure]; split_ifs <;> rfl
  | stop => simp only [readAt, Proc.reads, pureOf, pure]; split_ifs <;> rfl
  | sign k y =>
    simp only [readAt, Proc.reads, pureOf, pure]
    split
    · split_ifs <;> rfl
    · rfl
  | online k y => exact (n _ _ rfl).elim
end MoulinHelped.Sealed.OnBytes.Core
