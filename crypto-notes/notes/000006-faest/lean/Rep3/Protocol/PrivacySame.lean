import Rep3.Protocol.Strings
/-! Two completed runs with the same honest messages to the corrupt party have the same nominal shares. -/
namespace Faest.Rep3.Three.Priv

/-- The steps in which `R` sends the corrupt party a padded message. -/
def Padded : Op → Prop | .input _ | .layer .. | .reshare .. => True | _ => False

abbrev hid (F : Full) (r : Nat) : Bits := F.blocks (F.c + 2) r .main

/-- The runs differ only in the honest inputs and in the shares and pads from the hidden stream. -/
structure Frame (F G : Full) : Prop where
  c : G.c = F.c
  fixed : G.fixed = F.fixed
  path : G.path = F.path
  got : G.got = F.got
  out : G.out = F.out
  known : ∀ j, j ≠ F.c + 2 → G.blocks j = F.blocks j
  rest : ∀ r u, u ≠ .main → G.blocks (F.c + 2) r u = F.blocks (F.c + 2) r u

structure Alike (F G : Full) : Prop extends Frame F G where
  right : ∀ r, Padded (F.op r) → (G.right r).toPrev (F.op r) = (F.right r).toPrev (F.op r)
  toss : ∀ r p s, F.op r = .toss p s → hid G r = hid F r
  left : ∀ r ps sh, F.op r = .layer ps sh → ∀ p ∈ ps, p.masked = true →
    unpack ps ((G.left r).toPrev (.layer ps sh)) p.name = unpack ps ((F.left r).toPrev (.layer ps sh)) p.name

def valueL (F : Full) (r : Nat) (op : Op) : Bits := (F.left r).value op ((F.right r).toNext op) (F.got (F.c + 2) r)
def valueR (F : Full) (r : Nat) (op : Op) : Bits :=
  (F.right r).value op (if (op.shows (F.c + 1)).isSome then (F.nominal r).toNext op else F.got (F.c + 1) r) ((F.left r).toPrev op)

section
variable (F : Full) (r : Nat)
theorem left_own : (F.left (r + 1)).own =
  F.hand (r + 1) (F.c + 2) ((F.left r).own.update ((F.left r).toPrev (F.op r)) (valueL F r (F.op r)) (F.op r)) := rfl
theorem left_nxt : (F.left (r + 1)).nxt = F.hand (r + 1) F.c ((F.left r).nxt.update (F.got (F.c + 2) r) (valueL F r (F.op r)) (F.op r)) := rfl
theorem right_own : (F.right (r + 1)).own =
  F.hand (r + 1) (F.c + 1) ((F.right r).own.update ((F.right r).toPrev (F.op r)) (valueR F r (F.op r)) (F.op r)) := rfl
theorem right_nxt : (F.right (r + 1)).nxt =
  F.hand (r + 1) (F.c + 2) ((F.right r).nxt.update ((F.left r).toPrev (F.op r)) (valueR F r (F.op r)) (F.op r)) := rfl
theorem drawnL : (F.left r).own.drawn .main = hid F r := rfl
theorem drawnR : (F.right r).nxt.drawn .main = hid F r := rfl

theorem right_tosses : (F.right r).own.tosses = (F.right r).nxt.tosses := by
  induction r with
  | zero => rfl
  | succ r ih => rw [right_own, right_nxt]; cases F.op r <;> simp only [Full.hand, Hand.update, ih]
end

/-- Two hidden hands agree outside their shares. -/
structure Outer (a b : Hand) : Prop where
  j : b.j = a.j
  fixed : b.fixed = a.fixed
  pad : b.drawn .pad = a.drawn .pad
  keys : b.drawn .keys = a.drawn .keys
  pub : b.state.pub = a.state.pub
  tosses : b.tosses = a.tosses
  H : b.H = a.H

structure Same (F G : Full) (r : Nat) : Prop where
  x₀ : (G.left r).nxt = (F.left r).nxt
  x₁ : (G.right r).own = (F.right r).own
  l : Outer (F.left r).own (G.left r).own
  r : Outer (F.right r).nxt (G.right r).nxt

def Announces : Op → Prop | .toss .. | .layer .. => True | _ => False

theorem update_congr (a : Hand) {op w w' v v'} (hw : Padded op → w' = w) (hv : Announces op → v' = v) :
    a.update w' v' op = a.update w v op := by
  cases op <;> (try rw [hw trivial]) <;> (try rw [hv trivial]) <;> rfl

theorem foldl_rel {α β : Type} (R : β → β → Prop) {f g : β → α → β} {l : List α} {s t} (h : R s t)
    (step : ∀ a ∈ l, ∀ s t, R s t → R (f s a) (g t a)) : R (l.foldl f s) (l.foldl g t) := by
  induction l generalizing s t with
  | nil => exact h
  | cons a l ih => exact ih (step a (.head _) _ _ h) fun b hb => step b (.tail _ hb)

theorem Outer.update {a b : Hand} (h : Outer a b) {op w w' v v'} (hv : Announces op → v' = v) :
    (b.update w' v' op).state.pub = (a.update w v op).state.pub ∧ (b.update w' v' op).tosses = (a.update w v op).tosses ∧
      (b.update w' v' op).H = (a.update w v op).H := by
  rw [update_congr b (fun _ => rfl) hv]
  cases op <;> simp only [Hand.update, h.tosses, h.H, h.keys, h.pub, State.start, State.set, and_true]
  refine foldl_rel (fun s t : State => s.pub = t.pub) h.pub fun p _ s t e => ?_
  split <;> simp only [State.publish, e]

theorem Outer.tag {a b : Hand} (h : Outer a b) : b.tag = a.tag := by unfold Hand.tag; rw [h.keys, h.H]

def Tested : Op → Prop | .toss .. | .verify _ => True | _ => False

theorem passes_congr {m n : Me} {op a b b'} (h : Tested op → n.value op = m.value op ∧ n.toNext op = m.toNext op ∧ b' = b) :
    n.passes op a b' = m.passes op a b := by
  by_cases t : Tested op
  · unfold Me.passes; rw [(h t).1, (h t).2.1, (h t).2.2]
  · cases op <;> first | exact (t trivial).elim | simp only [Me.passes]

variable {F G : Full} {r : Nat}

theorem Frame.op (h : Frame F G) (r) : G.op r = F.op r := by simp only [Full.op, h.path]
theorem Frame.agreed (h : Frame F G) : G.agreed = F.agreed := by unfold Full.agreed; simp only [h.op, h.got, h.c]
theorem Frame.hand₀ (h : Frame F G) (r s) : G.hand r G.c s = F.hand r F.c s := by
  simp only [Full.hand, h.c, h.fixed, h.known F.c (ne02 _)]
theorem Frame.hand₁ (h : Frame F G) (r s) : G.hand r (G.c + 1) s = F.hand r (F.c + 1) s := by
  simp only [Full.hand, h.c, h.fixed, h.known (F.c + 1) (ne12 _)]
theorem Frame.hand₂ (h : Frame F G) (r) {s t : Share} (e : t.state.pub = s.state.pub ∧ t.tosses = s.tosses ∧ t.H = s.H) :
    Outer (F.hand r (F.c + 2) s) (G.hand r (G.c + 2) t) := by
  rw [h.c]; exact ⟨rfl, h.fixed, h.rest r _ nofun, h.rest r _ nofun, e.1, e.2.1, e.2.2⟩

theorem Same.nominal (s : Same F G r) : G.nominal r = F.nominal r := by simp only [Full.nominal, s.x₀, s.x₁]

namespace Alike
variable (h : Alike F G)
include h

theorem masked {ps sh} (e : F.op r = .layer ps sh) :
    maskedPart ps ((G.left r).toPrev (.layer ps sh)) = maskedPart ps ((F.left r).toPrev (.layer ps sh)) :=
  pack_congr fun p hp => congrArg _ <| h.left r ps sh e p (List.mem_filter.1 hp).1 (List.mem_filter.1 hp).2

theorem right' {op} (e : F.op r = op) (p : Padded op) : (G.right r).toPrev op = (F.right r).toPrev op := by
  subst e; exact h.right r p

theorem values (s : Same F G r) (a : Announces (F.op r)) :
    valueL G r (F.op r) = valueL F r (F.op r) ∧ valueR G r (F.op r) = valueR F r (F.op r) := by
  unfold valueL valueR
  rw [s.nominal, h.got, h.c]
  cases e : F.op r with
  | layer ps sh => simp only [Me.value, Me.toNext, h.masked e, h.right' e trivial, and_self]
  | toss p k => simp only [Me.value, Me.toNext, Hand.secret, Op.shows, s.x₀, s.x₁, drawnL, drawnR, h.toss r p k e, and_self]
  | _ => rw [e] at a; exact a.elim

theorem same (r) : Same F G r := by
  induction r with
  | zero => exact ⟨h.hand₀ 0 _, h.hand₁ 0 _, h.hand₂ 0 ⟨rfl, rfl, rfl⟩, h.hand₂ 0 ⟨rfl, rfl, rfl⟩⟩
  | succ r s =>
    constructor
    · rw [left_nxt, left_nxt, h.hand₀, s.x₀, h.op, h.got, h.c, update_congr _ (fun _ => rfl) fun a => (h.values s a).1]
    · rw [right_own, right_own, h.hand₁, s.x₁, h.op, update_congr _ (h.right r) fun a => (h.values s a).2]
    · rw [left_own, left_own, h.op]; exact h.hand₂ _ (s.l.update fun a => (h.values s a).1)
    · rw [right_nxt, right_nxt, h.op]; exact h.hand₂ _ (s.r.update fun a => (h.values s a).2)

theorem tosses (r) : G.tosses r = F.tosses r := (h.same r).l.tosses

theorem errors : G.errors = F.errors := by funext r; simp only [Full.errors, (h.same r).nominal, h.got, h.c, h.op]

theorem slips (r) : G.slips r = F.slips r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Full.slips, ih, h.errors, h.op]

theorem dead (r) : G.dead r = F.dead r := by simp only [Full.dead, h.op, h.agreed, (h.same r).l.tosses]

theorem forced (r) : G.forced r = F.forced r := by simp only [Full.forced, (h.same r).nominal, h.op, h.path, h.c, h.out]

theorem tag (r) {op : Op} {i} (e : op.shows i ≠ none) : (G.left r).toPrev op = (F.left r).toPrev op := by
  have s := h.same r
  cases op with
  | toss | opening => simp only [Me.toPrev]; unfold Me.i; rw [s.l.j, s.l.tag, s.x₀]
  | _ => exact (e rfl).elim

theorem tagOk (r m) : G.tagOk r m = F.tagOk r m := by
  have s := h.same r
  unfold Full.tagOk Me.tagMatches Me.i
  rw [h.op, s.r.tag, s.x₁]
  by_cases e : (F.op r).shows (F.right r).own.j = none
  · rw [e, Option.all_none, Option.all_none]
  · rw [h.tag r e]

/-- The lines are the same if the messages of step V5 are. -/
theorem line (v : ∀ r p, F.op r = .verify p → F.dead r = false →
    (G.left r).toPrev (.verify p) = (F.left r).toPrev (.verify p) ∧ (G.right r).toPrev (.verify p) = (F.right r).toPrev (.verify p)) :
    G.line = F.line := by
  funext i r
  have s := h.same r
  unfold Full.line
  rw [h.dead, h.c]
  cases d : F.dead r
  case true => rfl
  suffices G.leftLine r = F.leftLine r ∧ G.rightLine r = F.rightLine r by rw [this.1, this.2]
  have rn : (G.right r).toNext (F.op r) = (F.right r).toNext (F.op r) := by
    cases e : F.op r with
    | layer ps sh => simp only [Me.toNext, h.right' e trivial]
    | verify p => simp only [Me.toNext, v r p e d]
    | _ => simp only [Me.toNext, Me.i, s.x₁]
  have ms : (∀ a x, F.op r ≠ .opening a x) →
      (G.left r).toNext (F.op r) = (F.left r).toNext (F.op r) ∧ (G.right r).toPrev (F.op r) = (F.right r).toPrev (F.op r) := by
    cases e : F.op r with intro no
    | layer ps sh => simp only [Me.toNext, h.masked e, h.right' e trivial, and_self]
    | input | reshare => simp only [Me.toNext, Hand.secret, s.l.pad, h.right' e trivial, and_self]
    | verify p => simp only [Me.toNext, v r p e d, and_self]
    | toss p k => simp [Me.toNext, Me.toPrev, Hand.secret, Op.shows, s.l.pad, s.r.pad, s.x₁, drawnL, drawnR, h.toss r _ _ e]
    | opening => exact (no _ _ rfl).elim
    | _ => simp [Me.toNext, Me.toPrev, Hand.secret, Op.shows, s.l.pad]
  have ts : Tested (F.op r) → (G.left r).value (F.op r) = (F.left r).value (F.op r) ∧
      (G.right r).value (F.op r) = (F.right r).value (F.op r) ∧ (G.left r).toPrev (F.op r) = (F.left r).toPrev (F.op r) := by
    cases e : F.op r with intro t
    | verify p => refine ⟨?_, ?_, (v r p e d).1⟩ <;> funext a b <;> simp only [Me.value, Me.toNext, v r p e d]
    | toss p k =>
      refine ⟨?_, ?_, h.tag r (i := 0) (by simp [Op.shows])⟩ <;> funext a b <;>
        simp only [Me.value, Hand.secret, Op.shows, s.x₀, s.x₁, drawnL, drawnR, h.toss r _ _ e]
    | _ => exact t.elim
  unfold Full.leftLine Full.rightLine Me.accepts Me.tagMatches Me.i
  rw [h.op, h.forced, h.agreed, s.nominal, h.c, s.x₀, s.x₁, s.l.pad, s.r.pad, s.l.j, rn, Line.mk.injEq, Line.mk.injEq]
  refine ⟨⟨?_, funext fun m => ?_⟩, ?_, funext fun m => ?_⟩
  · exact ite_congr rfl (fun _ => rfl) fun no => (ms fun a x e => no (by rw [e])).1
  · rw [passes_congr fun t => ⟨(ts t).1, (ms fun a x e => by rwa [e] at t).1, rfl⟩]
  · exact ite_congr rfl (fun _ => rfl) fun no => (ms fun a x e => no (by rw [e])).2
  · rw [passes_congr fun t => ⟨(ts t).2.1, rn, (ts t).2.2⟩]

theorem conclude (e : G.line = F.line) (sent) : F.seen = G.seen ∧ (F.Forged sent → G.Forged sent) ∧ (F.Miss sent → G.Miss sent) := by
  have gets : G.Gets = F.Gets := by unfold Full.Gets; simp only [h.op, h.path, h.c]
  have reach : G.reach = F.reach := by
    funext a r
    induction r with
    | zero => funext i; simp only [Full.reach, h.c]
    | succ r ih => funext i; simp only [Full.reach, ih, h.c, h.op, h.path, gets, e]
  refine ⟨?_, ?_, ?_⟩
  · unfold Full.seen Full.op; rw [reach, e, h.path, h.c]
  · simp only [Full.Forged, reach, gets, h.op, h.c, h.tagOk, h.agreed, (h.same _).nominal]; exact id
  · simp only [Full.Miss, Full.Reached, Full.Clean, reach, h.op, h.errors]; exact id

end Alike
end Faest.Rep3.Three.Priv
