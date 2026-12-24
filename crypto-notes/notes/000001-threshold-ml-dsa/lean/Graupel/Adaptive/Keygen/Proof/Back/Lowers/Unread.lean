import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Plan
/-! # The way back: the parts of the code of imitate, on two lists of shares -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Unread
open Classical Finset Function Common Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Adaptive.After (Picked picking load)
variable {E : Evaluator} {P : Setting E} {K : Picked} {f : Party → RQ} {s t u : Store E} {ρ : Type}

attribute [local irreducible] each
theorem off {ι β : Type} {i : DecidableEq ι} {f : ι → β} {a b v} (d : b ≠ a) : @update ι (fun _ => β) i f a v b = f b := update_of_ne d ..
theorem here {ι β : Type} {i : DecidableEq ι} {f : ι → β} {a v} : @update ι (fun _ => β) i f a v a = v := update_self ..
def put (f : Party → RQ) (s : Store E) : Store E := { s with share := f }
/-- No commitment is made, streams stay fixed, and the shares stay. -/
structure Calm (s t : Store E) : Prop where
  sealed : ∀ h st c, t.seals.stage h = .sealed st c → s.seals.stage h = .sealed st c
  new : ∀ h, s.seals.stage h = .new → t.seals.stage h = .new
  stream : ∀ h, (s.stream h).isSome → (t.stream h).isSome
  share : t.share = s.share
theorem Calm.of (e : t.seals.stage = s.seals.stage) (e' : t.stream = s.stream) (e'' : t.share = s.share) : Calm s t :=
  ⟨fun _ _ _ h => e ▸ h, fun _ h => e ▸ h, fun _ h => e' ▸ h, e''⟩
theorem Calm.refl (s : Store E) : Calm s s := .of rfl rfl rfl
theorem Calm.trans (a : Calm s t) (b : Calm t u) : Calm s u :=
  ⟨fun h st c e => a.sealed h st c (b.sealed h st c e), fun h e => b.new h (a.new h e), fun h e => b.stream h (a.stream h e),
    b.share.trans a.share⟩
/-- Equal replies, and states that differ in the shares alone. -/
def Alike (f : Party → RQ) (s : Store E) (r r' : ρ × Store E) : Prop := r' = (r.1, put f r.2) ∧ Calm s r.2
def Alike' (f : Party → RQ) (s : Store E) (r r' : Store E) : Prop := r' = put f r ∧ Calm s r

theorem coin (m tid L pieces) : Twin (Alike f s) (s.coin P m tid L pieces) ((put f s).coin P m tid L pieces) := by
  refine Twin.same _ ?_
  rintro (_ | _ | _)
  exacts [Twin.both _ fun _ => ⟨rfl, .refl s⟩, .pure ⟨rfl, .refl s⟩, Twin.both _ fun _ => ⟨rfl, .of rfl rfl rfl⟩]
theorem loads (e) : Twin (Alike' f s) (load K s e) (load K (put f s) e) := by
  unfold load
  rw [show (put f s).gate.value e = s.gate.value e from rfl]
  cases K e.1 <;> cases s.gate.value e
  exacts [.pure ⟨rfl, .refl s⟩, .pure ⟨rfl, .refl s⟩, Twin.both _ fun _ => ⟨rfl, .of rfl rfl rfl⟩, .pure ⟨rfl, .refl s⟩]
theorem value (e) : Twin (Alike f s) ((picking K P).value e s) ((picking K P).value e (put f s)) :=
  (loads e).bind fun _ _ ⟨e, c⟩ => e ▸ Twin.both _ fun _ => ⟨rfl, c.trans (.of rfl rfl rfl)⟩
theorem loadAll : ∀ (l : List Gate.Edge) (s : Store E), Twin (Alike' f s) (l.foldlM (load K) s) (l.foldlM (load K) (put f s))
  | [], s => .pure ⟨rfl, .refl s⟩
  | e :: l, _ => (loads e).bind fun t _ ⟨q, c⟩ => q ▸ (loadAll l t).mono fun _ _ d => ⟨d.1, c.trans d.2⟩
theorem emit (j z W) : Twin (Alike f s) ((picking K P).emit j z W s) ((picking K P).emit j z W (put f s)) :=
  (loadAll _ s).bind fun _ _ ⟨e, c⟩ => e ▸ Twin.both _ fun _ => ⟨rfl, c.trans (.of rfl rfl rfl)⟩

/-! ## Commitments -/
section
variable {Z : Type} {V : Z → Type} (k : Commit.State (seals caps Graupel.engine))
theorem opens_calm (h x) : Leaves (fun r => (∀ h st c, r.2.stage h = .sealed st c → k.stage h = .sealed st c) ∧
    ∀ h, k.stage h = .new → r.2.stage h = .new) (k.opens h x : Prog Z V _) := by
  unfold Commit.State.opens
  split
  · rename_i st c e
    refine Hop.leaves_map _ fun _ => ⟨fun h' _ _ q => ?_, fun h' q => ?_⟩ <;> by_cases d : h' = h
    · subst d; simp at q
    · exact (off d).symm.trans q
    · subst d; cases q.symm.trans e
    · exact (off d).trans q
  · exact ⟨fun _ _ _ => id, fun _ => id⟩
theorem opens_idle {h} (n : ∀ st c, k.stage h ≠ .sealed st c) (x) : (k.opens h x : Prog Z V _) = pure (none, k) := by
  unfold Commit.State.opens
  split
  exacts [absurd ‹_› (n _ _), rfl]
theorem lot_stage (h st b) : Leaves (fun r => (∀ h', h' ≠ h → r.2.stage h' = k.stage h') ∧
    (k.stage h = .new → ∀ st' c, r.2.stage h = .sealed st' c → st' = st ∧ r.1.map (·.1) = some c))
    (k.lot (unif Digest) h st b : Prog Z V _) := by
  unfold Commit.State.lot
  split
  · by_cases g : (seals caps Graupel.engine).kind st = h.1
    · rw [if_pos g]
      refine fun c _ => ⟨fun h' d => off d, fun _ _ _ q => ?_⟩
      cases here.symm.trans q
      exact ⟨rfl, rfl⟩
    · rw [if_neg g]; exact ⟨fun _ _ => rfl, fun e _ _ q => nomatch e.symm.trans q⟩
  · rename_i n
    exact ⟨fun _ _ => rfl, fun e => absurd e n⟩
end
theorem opens (h x) : Twin (Alike f s) ((fun r => (r.1.getD 0, { s with seals := r.2 })) <$> (s.seals.opens h x : Wide.Below _))
    ((fun r => (r.1.getD 0, { put f s with seals := r.2 })) <$> s.seals.opens h x) :=
  (Twin.leaves (opens_calm s.seals h x)).map fun _ _ ⟨e, c⟩ => e ▸ ⟨rfl, c.1, c.2, fun _ => id, rfl⟩
theorem bare (h j z tid) : Twin (Alike f s) ((picking K P).bare h j z tid s) ((picking K P).bare h j z tid (put f s)) :=
  Twin.same _ fun x => opens h x
/-- The share is read only if the stream is not fixed, and it counts only if the commitment waits. -/
theorem unseals (h : Handle) (y : At E) (ok : f y.j = s.share y.j ∨ (s.stream h).isSome ∨ ∀ st c, s.seals.stage h ≠ .sealed st c) :
    Twin (Alike f s) (s.unseal P h y) ((put f s).unseal P h y) := by
  unfold Store.unseal
  show Twin _ _ (Option.elim (s.stream h) (y.nonce P looked (f y.j) >>= _) _ >>= _)
  rcases ok with e | e | e
  · rw [e]; exact Twin.same _ fun x => opens h x
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 e
    rw [e]; exact opens h x
  · refine Twin.bind (S := fun _ _ => True) ?_ fun x x' _ => ?_
    · cases s.stream h
      · refine Twin.bind (S := fun _ _ => True) (Twin.same _ fun _ => Twin.same _ fun _ => .pure trivial) fun _ _ _ => ?_
        exact Twin.same _ fun _ => .pure trivial
      · exact .pure trivial
    · show Twin _ (_ <$> s.seals.opens h x) (_ <$> s.seals.opens h x')
      rw [opens_idle _ e, opens_idle _ e]; exact .pure ⟨rfl, .refl s⟩
/-- Tests change no stage, and a test of a commitment that waits fails. -/
def Tested (f : Party → RQ) (s : Store E) (r r' : ρ × Store E) : Prop := Alike f s r r' ∧ r.2.seals.stage = s.seals.stage
theorem test (st c o) : Twin (fun r r' => Tested f s r r' ∧ (r.1.isSome → ¬ s.seals.Waits st c))
    ((picking K P).test st c o s) ((picking K P).test st c o (put f s)) := by
  have : Leaves (fun r => r.2.stage = s.seals.stage ∧ (r.1.isSome → ¬ s.seals.Waits st c)) (s.seals.test sealed true st c o) := by
    unfold Commit.State.test
    split_ifs with g
    exacts [⟨rfl, nofun⟩, Hop.leaves_map _ fun _ => ⟨rfl, fun _ w => g ⟨rfl, .inl w⟩⟩]
  exact (Twin.leaves this).map fun _ _ ⟨e, c⟩ => e ▸ ⟨⟨⟨rfl, .of c.1 rfl rfl⟩, c.1⟩, c.2⟩
theorem tests (stem L o) : ∀ (l : List Party) (s : Store E),
    Twin (fun r r' => Tested f s r r' ∧ ∀ k, (r.1 k).isSome → ¬ s.seals.Waits (stem k) ((L k).getD 0))
      ((picking K P).tests stem L o l s) ((picking K P).tests stem L o l (put f s))
  | [], s => .pure ⟨⟨⟨rfl, .refl s⟩, rfl⟩, nofun⟩
  | k :: l, s => (test ..).bind fun r _ ⟨⟨⟨e, c⟩, q⟩, w⟩ => e ▸ (tests stem L o l r.2).map fun a _ ⟨⟨⟨e', c'⟩, q'⟩, w'⟩ =>
      e' ▸ ⟨⟨⟨rfl, c.trans c'⟩, q'.trans q⟩, fun j n => by
        by_cases d : j = k
        · subst d; exact w (by simpa using n)
        · simpa only [Commit.State.Waits, q] using w' j (by simpa [update_of_ne d] using n)⟩

/-! ## Sums -/
theorem total_put {m : Memory E} {x H} (h : ∀ k ∈ (m.settled x.batch x.attempt).getD ∅ \ H, f k = s.share k) :
    (put f s).total P m x H = s.total P m x H := by
  rcases x with _ | _ | _ | ⟨W, o, v', a, ct⟩
  iterate 3 simp only [Store.total]
  simp only [Store.total]
  refine congrArg₂ bind rfl (funext fun r => congrArg₂ bind (congrArg _ (funext fun k => ?_)) rfl)
  split
  · exact ite_congr rfl (fun c => congrArg (fun v => _ <$> At.nonce P looked v _) (h k c)) fun _ => rfl
  · rfl
theorem send {m : Memory E} {x} (j) (h : ∀ k ∈ (m.settled x.batch x.attempt).getD ∅ \
      (m.book.touch (Input.name P) Input.set x).honest Input.set x, f k = s.share k) :
    Twin (Alike f s) (s.send P m x j) ((put f s).send P m x j) := by
  unfold Store.send
  dsimp only
  rw [total_put h]
  exact Twin.ite (fun _ => Twin.same _ fun _ => Twin.both _ fun _ => ⟨rfl, .of rfl rfl rfl⟩)
    fun _ => Twin.same _ fun _ => Twin.both _ fun _ => ⟨rfl, .of rfl rfl rfl⟩
theorem sync {m : Memory E} {x i} (e : f i = s.share i)
    (h : ∀ k ∈ (m.settled x.batch x.attempt).getD ∅ \ (m.book.honest Input.set x).erase i, f k = s.share k) :
    Twin (Alike' f s) (s.sync P m x i) ((put f s).sync P m x i) := by
  unfold Store.sync
  dsimp only
  rw [total_put h, show (put f s).share i = s.share i from e]
  refine Twin.ite (fun _ => ?_) fun _ => Twin.ite (fun _ => ?_) fun _ => ?_ <;>
    exact Twin.same _ fun _ => Twin.both _ fun _ => ⟨rfl, .of rfl rfl rfl⟩
set_option maxRecDepth 4000 in
theorem settle (m : Memory E) (W a) : Twin (fun r r' => Alike' f s r r' ∧
      ∀ k ∈ W.t.signers \ m.book.marked, ∀ y, m.at' k W.toFixed a = some y → (r.stream y.2.1).isSome)
    (s.settle P m W a) ((put f s).settle P m W a) := by
  have e (x D j) : (put f s).toward P x D j = s.toward P x D j := rfl
  unfold Store.settle
  simp only [e]
  simp only [put]
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => ?_
  refine Twin.same _ fun _ => ?_
  refine .pure ⟨⟨rfl, fun _ _ _ => id, fun _ => id, fun h e => ?_, rfl⟩, fun k l y e => ?_⟩
  · dsimp only; split_ifs; exacts [rfl, e]
  · dsimp only; rw [dif_pos ⟨k, l, by rw [e]; rfl⟩]; rfl
end Graupel.Adaptive.Keygen.Back.Unread
