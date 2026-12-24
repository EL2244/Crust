import Refine.Nunatak.Proof.Whole.Hook
/-! # The byte game's parties on fixed tables, as functions -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 B64 PairKey hiddenKey RState RandState Seed Part toCap toCount verifierPiece
  Body View RAsk Bad Hook records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)
open nunatak (Abort)

/-! ## What the relation reads of the state -/

/-- The byte game noted a slip or a forged body. -/
def Off (u : U) : Prop := Bad u.1.1 ∨ u.2
/-- The two engine states agree on all that Joint reads. -/
structure Alike (z z' : Z) : Prop where
  (runs : z'.runs = z.runs) (kept : z'.kept = z.kept) (dropped : z'.dropped = z.dropped) (index : z'.index = z.index)
  (settled : z'.settled = z.settled) (names : z'.names = z.names)
/-- The state u shows the engine state z and signing's state st. -/
def Sees (u : U) (z : Z) (st : MState) : Prop := Alike z u.1.1 ∧ u.1.2.proto = st
theorem Alike.refl (z : Z) : Alike z z := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Alike.symm {z z' : Z} (h : Alike z z') : Alike z' z :=
  ⟨h.runs.symm, h.kept.symm, h.dropped.symm, h.index.symm, h.settled.symm, h.names.symm⟩
theorem Alike.trans {z z' z'' : Z} (h : Alike z z') (h' : Alike z' z'') : Alike z z'' :=
  ⟨h'.runs.trans h.runs, h'.kept.trans h.kept, h'.dropped.trans h.dropped, h'.index.trans h.index,
    h'.settled.trans h.settled, h'.names.trans h.names⟩
theorem Sees.refl (u : U) : Sees u u.1.1 u.1.2.proto := ⟨.refl _, rfl⟩
def bare (z : Z) : Z := { z with dealt := [], read := [], forgerKeys := [], slips := [] }
theorem Alike.bare {z z' : Z} (a : Alike z z') : bare z = bare z' := by
  obtain ⟨a, b, c, d, e, f⟩ := a
  cases z; cases z'; simp_all only [Whole.bare]
/-- A property that reads only what Alike fixes passes on. -/
theorem Alike.pass {z z' : Z} (a : Alike z z') {P : Z → Prop} (h : ∀ z, P z ↔ P (Whole.bare z)) (x : P z) : P z' :=
  (h z').2 (a.bare ▸ (h z).1 x)
section
variable {Y : Scene} {z z' : Z} (a : Alike z z')
include a
theorem Alike.ground {M link st} : Ground Y z M link st → Ground Y z' M link st :=
  a.pass (P := (Ground Y · M link st)) fun _ => by constructor <;> intro h <;> cases h <;> constructor <;> assumption
theorem Alike.ran : Runs Y z → Runs Y z' :=
  a.pass fun _ => by constructor <;> intro h <;> cases h <;> constructor <;> assumption
theorem Alike.atStage {p x w s} : AtStage Y p x z w s → AtStage Y p x z' w s :=
  a.pass (P := (AtStage Y p x · w s)) fun _ => by unfold AtStage; split <;> rfl
theorem Alike.placed {p x B} : Placed Y p x B z → Placed Y p x B z' :=
  a.pass (P := (Placed Y p x B ·)) fun z => by
    have e : Alike z (Whole.bare z) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor <;> intro h
    · have s := e.atStage h.stage; cases h; constructor <;> assumption
    · have s := e.symm.atStage h.stage; cases h; constructor <;> assumption
theorem Alike.ready {c rq sd} : z'.ready c rq sd ↔ z.ready c rq sd := by simp only [RState.ready, a.runs, a.settled]
theorem Alike.takes {p plan} : z'.takes p plan ↔ z.takes p plan := by simp only [RState.takes, a.kept, a.dropped]
end
/-- The engine state after the oracle gave rq the name sd. -/
def withName (z : Z) (rq : Request) (sd : Sid) : Z := { z with names := z.names ++ [(rq, sd)] }
/-- No other request has the name sd. -/
def Unclashed (z : Z) (rq : Request) (sd : Sid) : Prop := ∀ x ∈ z.names, x.2 = sd → x.1 = rq

/-! ## Programs that draw nothing -/

abbrev Drawless {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Prop := NoDraw p
theorem drawless_take (I : In) (P st b) : Drawless (I.take P st b) := noDraw_take I P st b
theorem drawless_next (I : In) (P st) : Drawless (I.nextBody P st) := noDraw_next I P st
theorem drawless_digests (I : In) (P) : Drawless (I.digests P) := noDraw_digests I P
theorem drawless_dealer (A rq s) (a b : Sid → Seed gfField etaMac) (x y) :
    Drawless (Nunatak.Engine.dealer A rq s a b x y) := noDraw_dealer A rq s a b x y
theorem fixed_val {α : Type} (g : Replies) {p : Nunatak.Engine.Ask gfField etaMac α} (h : Drawless p) :
    Common.fixed g p = PMF.pure (val g p) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem take_val (g : Replies) (I : In) (P st b) : val g (I.take P st b) =
    let st₁ : St := { st with theirs := st.theirs ++ [b] }
    let out := val g (I.nextBody P st₁)
    let st₂ : St := { st₁ with mine := st₁.mine ++ [out] }
    if val g (I.accepts P st b) then
      if (st₁.mine.filterMap (·.fin)) ≠ [] then (some (none, decide st₁.delivered), st₁)
      else if out = ⟨none, [], none, none, none⟩ ∧ ¬ st₂.delivered then (none, { st₁ with failed := true })
      else (some (some out, decide st₂.delivered), st₂)
    else (none, { st with failed := true }) := by
  unfold Nunatak.Engine.Inputs.take Nunatak.Engine.Inputs.send
  rw [val_bind]
  dsimp only
  split
  · split
    · rfl
    · rw [val_bind, val_bind]
      show val g (if _ then _ else _) = _
      split_ifs <;> first | rfl | contradiction
  · rfl
/-- What take returns. -/
theorem take_some {g : Replies} {I : In} {P st b out d st'} (e : val g (I.take P st b) = (some (out, d), st')) :
    st' = { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList } ∧ d = decide st'.delivered := by
  rw [take_val] at e
  dsimp only at e
  split_ifs at e <;> cases e <;> simp
theorem take_none {g : Replies} {I : In} {P st b st'} (e : val g (I.take P st b) = (none, st')) :
    st'.failed = true ∧ st'.part = st.part ∧ st'.mine = st.mine ∧ (st'.theirs = st.theirs ∨ st'.theirs = st.theirs ++ [b]) := by
  rw [take_val] at e
  dsimp only at e
  split_ifs at e <;> cases e <;> simp

/-! ## The link as functions -/

section
variable (C : Nunatak.Engine.Wire.Code gfField etaMac padLen) (gh : (y : Hash) → y.Reply) (k : B32)
  (pads : Sid → Nunatak.Engine.Wire.Pads padLen) (v : View gfField)
def wrapV (b : Body gfField) : Bytes :=
  let T := C.transcript v
  let m := C.enc v.plan v.me (Nunatak.Engine.Wire.placeAfter v.mine) b
  Nunatak.Engine.Wire.addPad (m ++ List.ofFn (gh (.mac k v.me (T ++ m))))
    (pads (gh (.name v.sid T)) v.me (Nunatak.Engine.Wire.toIndex v.mine.length))
def unwrapV (x : Bytes) : Option (Body gfField) :=
  if v.theirs.length < 1024 ∧ 32 ≤ x.length ∧ x.length ≤ padLen then
    let T := C.transcript v
    let y := Nunatak.Engine.Wire.addPad x
      (pads (gh (.name v.sid T)) (1 - v.me) (Nunatak.Engine.Wire.toIndex v.theirs.length))
    let m := y.take (x.length - 32)
    if y.drop (x.length - 32) = List.ofFn (gh (.mac k (1 - v.me) (T ++ m))) then
      C.dec v.plan (1 - v.me) (Nunatak.Engine.Wire.placeAfter v.theirs) m else none
  else none
variable {Q : Type} {R : Q → Type}
theorem wrap_eq (b) : Nunatak.Engine.Wire.wrap (Q := Q) (R := R) C (fun y => pure (gh y)) k
    (fun s i n => pure (pads s i n)) v b = pure (wrapV C gh k pads v b) := rfl
theorem unwrap_eq (x) : Nunatak.Engine.Wire.unwrap (Q := Q) (R := R) C (fun y => pure (gh y)) k
    (fun s i n => pure (pads s i n)) v x = pure (unwrapV C gh k pads v x) := by
  unfold Nunatak.Engine.Wire.unwrap unwrapV; split <;> rfl
end

namespace Scene
variable (Y : Scene)
/-- The pads and the key of the link of a batch. -/
def pads (ρ : Roles) : Sid → Nunatak.Engine.Wire.Pads padLen := fun s => (Y.C.Fw (Y.key (ρ 0)) s).2
def wrap (v : View gfField) (b : Body gfField) : Bytes :=
  wrapV (crateCode Y.h) Y.T.2 (Y.seed v.plan.roles 2 v.sid).exchangeMac (Y.pads v.plan.roles) v b
def unwrap (v : View gfField) (x : Bytes) : Option (Body gfField) :=
  unwrapV (crateCode Y.h) Y.T.2 (Y.seed v.plan.roles 2 v.sid).exchangeMac (Y.pads v.plan.roles) v x
def name' (rq : Request) : Sid := Y.T.1 (.sid rq)
/-- The ask x gives r from u, in a state that meets P, and a slip stays noted. -/
def Gives (x : (world.Q ⊕ Call gfField etaMac) ⊕ Batch.Ask) (u : U)
    (r : Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac) x) (P : U → Prop) : Prop :=
  ∃ u', Y.host x u = pure (r, u') ∧ (Off u → Off u') ∧ P u'
/-- The same after a draw of fresh bytes. -/
def Draws (x : (world.Q ⊕ Call gfField etaMac) ⊕ Batch.Ask) (u : U)
    (r : B32 → Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac) x)
    (P : B32 → U → Prop) : Prop :=
  ∃ F : B32 → U, Y.host x u = (sample (unif B32) >>= fun n => pure (r n, F n)) ∧ ∀ n, (Off u → Off (F n)) ∧ P n (F n)
/-- The dealer's message on a request. -/
def dealing (rq : Request) := val Y.T.1 (Nunatak.Engine.dealer Y.K.a.2 rq (Y.name' rq) (Y.seed rq.plan.roles 0)
  (Y.seed rq.plan.roles 1) (keyPieceAt Y.K.piece rq.plan.roles 0) (keyPieceAt Y.K.piece rq.plan.roles 1))
/-- The part x with the pad off, if its MAC holds and its tags decode. -/
def opened (I : In) (x : Got) (mac : B32) : Option Got :=
  let seed := I.seedD I.sid
  let x : Got := match x with | .inl p => .inl (p.restrict I.rq) | .inr p => .inr (p.restrict I.rq)
  let P : Got := match x with
    | .inl p => .inl ((p - seed.padOne).restrict I.rq)
    | .inr p => .inr ((p - seed.padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq)
  if mac = Y.T.1 (.mac seed.linkMac (match x with | .inl p => .one p | .inr p => .two p)) ∧ (Part.tags gfField etaMac P).isSome
  then some P else none
/-- The engine's and signing's states after run i, now r, is delivered. -/
def delivery (z : Z) (st : MState) (i : ℕ) (r : ERun) (rq : Request) (sd : Sid) : Z × MState :=
  let z₁ := (z.setRun i r).keep r (Y.inputs r rq sd)
  let R := records Y.c Y.K.a Y.K.piece (Y.seed rq.plan.roles) rq sd z₁ st
  if z₁.ready Y.c rq sd then (z₁.join rq sd R.2, R.1) else (z₁, st)
end Scene
def fresh : Nunatak.Engine.RunState gfField etaMac := ⟨none, [], [], false⟩

/-! ## The asks -/

variable (Y : Scene) (u : U)
theorem host_oracle (x : Call gfField etaMac) (h : ∀ rq, x ≠ .sid rq) :
    Y.Gives (.inl (.inr x)) u (Y.T.1 x) (Sees · u.1.1 u.1.2.proto) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l, w⟩ : ∃ l, Y.host (.inl (.inr x)) ((z, s), f) =
      pure (Y.T.1 x, ((RState.keyCheck { z with forgerKeys := l } s.hiddenKeys, s), f)) := by
    cases x with
    | sid rq => exact (h rq rfl).elim
    | digest | mac => exact ⟨_, rfl⟩
    | _ => exact ⟨z.forgerKeys, rfl⟩
  obtain ⟨l', w'⟩ := slip_fields { z with forgerKeys := l } .key ((∃ k ∈ l, k ∈ s.hiddenKeys) ∨ ¬ s.hiddenKeys.Nodup)
  exact ⟨_, w, Or.imp_left (bad_slip (z := { z with forgerKeys := l }) _ _), by
    refine ⟨?_, rfl⟩; show Alike z (RState.slip _ _ _); rw [w']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem host_sid (rq : Request) : Y.Gives (.inl (.inr (.sid rq))) u (Y.name' rq) fun u' =>
    Sees u' (withName u.1.1 rq (Y.name' rq)) u.1.2.proto ∧ (¬ Off u' → Unclashed u.1.1 rq (Y.name' rq)) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l, l', w, b, n⟩ := named_fields z rq (Y.name' rq)
  obtain ⟨k, w'⟩ := slip_fields (z.named rq (Y.name' rq)) .key
    ((∃ k ∈ (z.named rq (Y.name' rq)).forgerKeys, k ∈ s.hiddenKeys) ∨ ¬ s.hiddenKeys.Nodup)
  have m : Bad (z.named rq (Y.name' rq)) → Bad ((z.named rq (Y.name' rq)).keyCheck s.hiddenKeys) := bad_slip _ _
  refine ⟨(((z.named rq (Y.name' rq)).keyCheck s.hiddenKeys, s), f), rfl, Or.imp_left fun x => m (by rw [w]; exact b x),
    ⟨?_, rfl⟩, fun o => n (by_contra fun x => o (.inl (m (by rw [w]; exact x))))⟩
  show Alike _ (RState.slip _ _ _)
  rw [w', w]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem host_hash (y : Hash) : Y.Gives (.inr (.hash y)) u (Y.T.2 y) (Sees · u.1.1 u.1.2.proto) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  rcases y with _ | ⟨k, i, x⟩
  · exact ⟨_, rfl, id, .refl _, rfl⟩
  · obtain ⟨l', w'⟩ := slip_fields { z with forgerKeys := z.forgerKeys ++ [k] } .key
      ((∃ k' ∈ z.forgerKeys ++ [k], k' ∈ s.hiddenKeys) ∨ ¬ s.hiddenKeys.Nodup)
    exact ⟨((RState.keyCheck { z with forgerKeys := z.forgerKeys ++ [k] } s.hiddenKeys, s), f), rfl,
      Or.imp_left (bad_slip (z := { z with forgerKeys := z.forgerKeys ++ [k] }) _ _), by
      refine ⟨?_, rfl⟩; show Alike z (RState.slip _ _ _); rw [w']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem host_pass (x h) : Y.host (.inr (.pass x h)) u = (fun r => (r.1, (r.2, u.2))) <$>
    Nunatak.Engine.engine Y.hook Y.K.a.2 Y.c Y.K.piece (.inr x) u.1 := rfl
theorem host_start {m : Plan} (h : ¬ Y.c.At m.roles 1) (t : u.1.1.takes (m.roles 1) m) :
    Y.Draws (.inr (.pass (.start m) rfl)) u some fun n u' =>
      Sees u' { u.1.1 with runs := u.1.1.runs ++
        [⟨m.roles 1, 0, m, n, none, none, u.1.1.gOf (m.roles 1) m, fresh, false, none⟩] } u.1.2.proto ∧
      (¬ Off u' → ∀ r ∈ u.1.1.runs, r.own ≠ n) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  choose l w using fun n => slip_fields z .fresh (∃ r ∈ z.runs, r.own = n)
  have b (n) : Bad (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) ↔ l n ≠ [] := by rw [w]; rfl
  refine ⟨fun n => (({ z with slips := l n, read := z.read ++ m.old.map (·.1), runs := z.runs ++
    [⟨m.roles 1, 0, m, n, none, none, z.gOf (m.roles 1) m, fresh, false, none⟩] }, s), f), ?_, fun n =>
    ⟨Or.imp_left fun x => (b n).1 (bad_slip _ _ x), ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      fun o r hr e => not_slip (z := z) (fun x => o (.inl ((b n).1 x))) ⟨r, hr, e⟩⟩⟩
  erw [host_pass]
  simp only [Nunatak.Engine.engine]
  rw [if_pos ⟨h, t⟩, _root_.map_bind]
  refine congrArg _ (funext fun n => ?_)
  rw [w]; rfl
theorem host_join {m : Plan} (n₁ : B32) (h : ¬ Y.c.At m.roles 2) (t : u.1.1.takes (m.roles 2) m) :
    Y.Draws (.inr (.pass (.join m n₁) rfl)) u
      (fun n => some (n, (Y.seed m.roles 1 (Y.name' ⟨m, n₁, n⟩)).requestTag 1)) fun n u' =>
      let sd := Y.name' ⟨m, n₁, n⟩
      Sees u' { withName u.1.1 ⟨m, n₁, n⟩ sd with runs := u.1.1.runs ++
        [⟨m.roles 2, 1, m, n, some n₁, some sd, u.1.1.gOf (m.roles 2) m, fresh, false, none⟩] } u.1.2.proto ∧
      (¬ Off u' → (∀ r ∈ u.1.1.runs, r.own ≠ n) ∧ Unclashed u.1.1 ⟨m, n₁, n⟩ sd) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  choose l₀ w₀ using fun n => slip_fields z .fresh (∃ r ∈ z.runs, r.own = n)
  have b₀ (n) : Bad (z.slip .fresh (∃ r ∈ z.runs, r.own = n)) ↔ l₀ n ≠ [] := by rw [w₀]; rfl
  choose l₁ l₂ w₁ b₁ n₁' using fun n => named_fields { z with slips := l₀ n } ⟨m, n₁, n⟩ (Y.T.1 (.sid ⟨m, n₁, n⟩))
  choose a l₃ l₄ s' e b₂ p g using fun n => hook_seedsZ Y s ⟨m, n₁, n⟩ (Y.T.1 (.sid ⟨m, n₁, n⟩))
    { z with names := z.names ++ [(⟨m, n₁, n⟩, Y.T.1 (.sid ⟨m, n₁, n⟩))], read := l₁ n, slips := l₂ n }
  refine ⟨fun n => (({ z with
      names := z.names ++ [(⟨m, n₁, n⟩, Y.T.1 (.sid ⟨m, n₁, n⟩))], read := l₁ n, forgerKeys := l₃ n, slips := l₄ n
      runs := z.runs ++ [⟨m.roles 2, 1, m, n, some n₁, some (Y.name' ⟨m, n₁, n⟩), z.gOf (m.roles 2) m, fresh, false, none⟩] },
      s' n), f), ?_, fun n => ⟨Or.imp_left fun x => b₂ n (b₁ n ((b₀ n).1 (bad_slip _ _ x))), ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p n⟩,
    fun o => ⟨fun r hr x => not_slip (z := z) (fun y => o (.inl (b₂ n (b₁ n ((b₀ n).1 y))))) ⟨r, hr, x⟩,
      n₁' n (by_contra fun y => o (.inl (b₂ n y)))⟩⟩⟩
  erw [host_pass]
  simp only [Nunatak.Engine.engine]
  rw [if_pos ⟨h, t⟩, _root_.map_bind]
  refine congrArg _ (funext fun n => ?_)
  rw [hook_ora, pure_bind]
  dsimp only
  rw [w₀, w₁, e, pure_bind]
  dsimp only
  rw [(g n 1).1]; rfl
variable {u} {i : ℕ} {r : ERun} {rq : Request} {sd : Sid}
theorem host_adopt (n₂ : B32) (hr : u.1.1.runs[i]? = some r) (me : r.me = 0) (other : r.other = none) :
    let rq : Request := ⟨r.plan, r.own, n₂⟩
    Y.Gives (.inr (.pass (.adopt i n₂) rfl)) u (some ((Y.seed r.plan.roles 0 (Y.name' rq)).requestTag 0)) fun u' =>
      Sees u' ((withName u.1.1 rq (Y.name' rq)).setRun i { r with other := some n₂, sid := some (Y.name' rq) }) u.1.2.proto ∧
      (¬ Off u' → Unclashed u.1.1 rq (Y.name' rq)) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  intro rq
  obtain ⟨l₁, l₂, w₁, b₁, n₁⟩ := named_fields z rq (Y.T.1 (.sid rq))
  obtain ⟨a, l₃, l₄, s', e, b₂, p, g⟩ := hook_seedsZ Y s rq (Y.T.1 (.sid rq))
    { z with names := z.names ++ [(rq, Y.T.1 (.sid rq))], read := l₁, slips := l₂ }
  refine ⟨((RState.setRun { z with names := z.names ++ [(rq, Y.T.1 (.sid rq))], read := l₁, forgerKeys := l₃, slips := l₄ } i
    { r with other := some n₂, sid := some (Y.name' rq) }, s'), f), ?_, Or.imp_left fun x => b₂ (b₁ x),
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩, fun o => n₁ (by_contra fun y => o (.inl (b₂ y)))⟩
  erw [host_pass]
  simp only [Nunatak.Engine.engine, show z.runs[i]? = some r from hr]
  rw [if_pos ⟨me, other⟩, hook_ora, pure_bind]
  dsimp only
  rw [w₁, e, pure_bind]
  dsimp only
  rw [(g 0).1]; rfl
theorem host_deal (t₁ t₂ : B32) (h : ¬ Y.c.At rq.plan.roles 0) (ok : rq.plan.Ok) :
    Y.Gives (.inr (.pass (.deal rq t₁ t₂) rfl)) u
      (if t₁ = (Y.seed rq.plan.roles 0 (Y.name' rq)).requestTag 0 ∧ t₂ = (Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1
        then some (Y.dealing rq) else none) fun u' =>
      Sees u' (withName u.1.1 rq (Y.name' rq)) u.1.2.proto ∧ (¬ Off u' → Unclashed u.1.1 rq (Y.name' rq)) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l₁, l₂, w₁, b₁, n₁⟩ := named_fields z rq (Y.T.1 (.sid rq))
  obtain ⟨a, l₃, l₄, s', e, b₂, p, g⟩ := hook_seedsZ Y s rq (Y.T.1 (.sid rq))
    { z with names := z.names ++ [(rq, Y.T.1 (.sid rq))], read := l₁, slips := l₂ }
  obtain ⟨d, E⟩ : ∃ d, Y.host (.inr (.pass (.deal rq t₁ t₂) rfl)) ((z, s), f) = pure (if t₁ =
      (Y.seed rq.plan.roles 0 (Y.name' rq)).requestTag 0 ∧ t₂ = (Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1
      then some (Y.dealing rq) else none, (({ z with
        names := z.names ++ [(rq, Y.T.1 (.sid rq))], read := l₁, forgerKeys := l₃, slips := l₄, dealt := d }, s'), f)) := by
    erw [host_pass]
    simp only [Nunatak.Engine.engine]
    rw [if_pos ⟨h, ok⟩, hook_ora, pure_bind]
    dsimp only
    rw [w₁, e, pure_bind]
    dsimp only
    rw [local_dealer (g 0) (g 1), hook_run Y _ (noDraw_dealer _ _ _ _ _ _ _)]
    by_cases c : t₁ = (Y.seed rq.plan.roles 0 (Y.name' rq)).requestTag 0 ∧ t₂ = (Y.seed rq.plan.roles 1 (Y.name' rq)).requestTag 1
    · rw [if_pos c, if_pos (by rw [(g 0).1, (g 1).1]; exact c)]; exact ⟨_, rfl⟩
    · rw [if_neg c, if_neg (by rw [(g 0).1, (g 1).1]; exact c)]; exact ⟨_, rfl⟩
  exact ⟨_, E, Or.imp_left fun x => b₂ (b₁ x), ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩,
    fun o => n₁ (by_contra fun y => o (.inl (b₂ y)))⟩
abbrev Scene.answer := Nunatak.Engine.Wire.answer (crateCode Y.h) Y.hook (fun y => pure (Y.T.2 y))
  fun p s i j => pure ((Y.C.Fw (if hiddenKey Y.c p then Y.k p else Y.keys p) s).2 i j)
theorem answer_none (w) : Y.answer i none w = pure (none, w) := by
  unfold Scene.answer Nunatak.Engine.Wire.answer; split
  · rename_i e _; cases e
  · rfl
theorem answer_quiet (d w) : Y.answer i (some (none, d)) w = pure (some (none, d), w) := by
  unfold Scene.answer Nunatak.Engine.Wire.answer; split
  · rename_i e _; cases e
  · rfl
theorem answer_body {z : Z} {gs l b} (c d s) (hr : z.runs[i]? = some r) (hs : r.sid = some sd) (hg : r.gs = some gs)
    (hm : r.st.mine = l ++ [b]) : ∃ s', Y.answer i (some (some c, d)) (z, s) =
      pure (some (some (Y.wrap ⟨sd, r.me, r.plan, gs, l, r.st.theirs, true⟩ b), d), (z, s')) ∧ s'.proto = s.proto := by
  obtain ⟨s', e, p⟩ := hook_src Y s (r.plan.roles 0) none sd
  refine ⟨s', ?_, p⟩
  have v : (z.runs[i]?.bind Nunatak.Engine.Run.view).bind View.last =
      some (⟨sd, r.me, r.plan, gs, l, r.st.theirs, !r.st.failed && !r.done⟩, b) := by
    simp [hr, Nunatak.Engine.Run.view, hs, hg, View.last, hm]
  unfold Scene.answer Nunatak.Engine.Wire.answer
  simp only [v]
  rw [e]; rfl
theorem opened_local {A me a a' b b' g} (h : a sd = a' sd) (x mac) :
    Y.opened ⟨A, rq, sd, me, a, b, g⟩ x mac = Y.opened ⟨A, rq, sd, me, a', b', g⟩ x mac :=
  congrArg (fun σ => Y.opened ⟨A, rq, sd, me, fun _ => σ, b, g⟩ x mac) h
theorem set_get {z : Z} (hr : z.runs[i]? = some r) (r' : ERun) : (z.setRun i r').runs[i]? = some r' := by
  simp [RState.setRun, (List.getElem?_eq_some_iff.1 hr).1]
variable (hr : u.1.1.runs[i]? = some r) (hq : r.request = some rq) (hs : r.sid = some sd)
include hr hq hs
theorem host_onlineKey : Y.Gives (.inr (.pass (.onlineKey i) rfl)) u (some (Y.seed rq.plan.roles 2 sd).onlineMac)
    (Sees · u.1.1 u.1.2.proto) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨a, l₃, l₄, s', e, b₂, p, g⟩ := hook_seedsZ Y s rq sd z
  refine ⟨(({ z with forgerKeys := l₃, slips := l₄ }, s'), f), ?_, Or.imp_left b₂, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩
  erw [host_pass]
  simp only [Nunatak.Engine.engine, show z.runs[i]? = some r from hr, hq, hs]
  rw [e, pure_bind]
  dsimp only
  rw [(g 2).1]; rfl
/-- A part. E₁ answers with its first body. -/
theorem host_part (w : Waits r) (x : Got) (mac : B32) (form : match x with | .inl _ => r.me = 0 | .inr _ => r.me = 1) :
    let I := Y.inputs r rq sd
    match Y.opened I x mac with
    | none => Y.Gives (.inr (.part i x mac)) u none
        (Sees · (u.1.1.setRun i { r with st := { fresh with failed := true } }) u.1.2.proto)
    | some P =>
      let gs := val Y.T.1 (I.digests P)
      let b := val Y.T.1 (I.nextBody P ⟨some P, [], [], false⟩)
      if r.me = 0 then Y.Gives (.inr (.part i x mac)) u (some (some (Y.wrap ⟨sd, r.me, rq.plan, gs, [], [], true⟩ b), false))
        (Sees · (u.1.1.setRun i { r with st := ⟨some P, [b], [], false⟩, gs := some gs }) u.1.2.proto)
      else Y.Gives (.inr (.part i x mac)) u (some (none, false))
        (Sees · (u.1.1.setRun i { r with st := ⟨some P, [], [], false⟩, gs := some gs }) u.1.2.proto) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨a, l₃, l₄, s', e, b₂, p, g⟩ := hook_seedsZ Y s rq sd z
  have pl := plan_of_request hq
  obtain ⟨party, me, plan, own, other, sid, gOld, st, done, gs⟩ := r
  obtain ⟨rfl, rfl, rfl⟩ := w
  cases hs
  obtain rfl : plan = rq.plan := pl.symm
  have hr : z.runs[i]? = some _ := hr
  have E : ∃ bad : Prop, Nunatak.Engine.engine Y.hook Y.K.a.2 Y.c Y.K.piece (.inr (.part i x mac)) (z, s) =
      let z' : Z := RState.slip { z with forgerKeys := l₃, slips := l₄ } .part bad
      let I : In := ⟨Y.K.a.2, rq, sd, me, Y.seed rq.plan.roles (pieceOf me), Y.seed rq.plan.roles 2, gOld⟩
      match Y.opened I x mac with
      | none => pure (none, z'.setRun i ⟨party, me, rq.plan, own, other, some sd, gOld, { fresh with failed := true }, false, none⟩, s')
      | some P =>
        let b := val Y.T.1 (I.nextBody P ⟨some P, [], [], false⟩)
        if me = 0 then pure (some (some (z'.seen Y.c rq ⟨Y.K.a.2, rq, sd, me, a (pieceOf me), a 2, gOld⟩ b), false),
          z'.setRun i ⟨party, me, rq.plan, own, other, some sd, gOld, ⟨some P, [b], [], false⟩, false,
            some (val Y.T.1 (I.digests P))⟩, s')
        else pure (some (none, false), z'.setRun i ⟨party, me, rq.plan, own, other, some sd, gOld, ⟨some P, [], [], false⟩, false,
          some (val Y.T.1 (I.digests P))⟩, s') := by
    dsimp only
    rw [← opened_local Y (b := a 2) (g (pieceOf me)).1]
    simp only [Nunatak.Engine.engine, hr, hq]
    rw [if_pos ⟨trivial, by simp, by cases x <;> exact form⟩, e, pure_bind]
    unfold Scene.opened Nunatak.Engine.Run.inputs
    cases x <;>
    · dsimp only
      rw [hook_run Y _ (noDraw_ask _), pure_bind]
      apply Exists.intro
      dsimp only
      split <;> rename_i c
      · erw [if_pos c]
        rw [local_digests (b' := Y.seed rq.plan.roles 2) (g (pieceOf me)), hook_run Y _ (noDraw_digests _ _), pure_bind]
        dsimp only
        by_cases m : me.val = 0
        · rw [if_pos m]
          first | refine Eq.trans ?_ (if_pos (show me = 0 from Fin.ext m)).symm | skip
          rw [local_send (g (pieceOf me)) (g 2), hook_run Y _ (noDraw_send _ _ _), pure_bind,
            Nunatak.Engine.Inputs.send, val_bind]
          rfl
        · rw [if_neg m]
          first | exact (if_neg (show ¬ me = 0 from fun h => m (congrArg Fin.val h))).symm | exact (m (congrArg Fin.val form)).elim
      · erw [if_neg c]; rfl
  obtain ⟨bad, E⟩ := E
  obtain ⟨l, w⟩ := slip_fields { z with forgerKeys := l₃, slips := l₄ } .part bad
  have b : Bad z → l ≠ [] := fun x => by have := bad_slip (z := { z with forgerKeys := l₃, slips := l₄ }) .part bad (b₂ x); rwa [w] at this
  rw [w] at E
  have H : Y.host (.inr (.part i x mac)) ((z, s), f) = Nunatak.Engine.engine Y.hook Y.K.a.2 Y.c Y.K.piece
      (.inr (.part i x mac)) (z, s) >>= fun y => (fun r => (r.1, (r.2, f))) <$> Y.answer i y.1 y.2 := rfl
  unfold Scene.Gives Scene.inputs
  dsimp only at E ⊢
  rw [H]
  split <;> rename_i o <;> rw [o] at E <;> dsimp only at E
  · apply Exists.intro; constructor
    · rw [E, pure_bind, answer_none]; rfl
    · exact ⟨Or.imp_left b, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩
  · split <;> rename_i m
    · rw [if_pos m] at E
      rename_i P
      let I : In := ⟨Y.K.a.2, rq, sd, me, Y.seed rq.plan.roles (pieceOf me), Y.seed rq.plan.roles 2, gOld⟩
      let b₀ := val Y.T.1 (I.nextBody P ⟨some P, [], [], false⟩)
      obtain ⟨s₁, e₁, p₁⟩ := answer_body Y (l := []) (b := b₀) (RState.seen { z with forgerKeys := l₃, slips := l } Y.c rq
        ⟨Y.K.a.2, rq, sd, me, a (pieceOf me), a 2, gOld⟩ b₀) false s' (set_get (z := { z with forgerKeys := l₃, slips := l }) hr
          ⟨party, me, rq.plan, own, other, some sd, gOld, ⟨some P, [b₀], [], false⟩, false, some (val Y.T.1 (I.digests P))⟩) rfl rfl rfl
      apply Exists.intro; constructor
      · rw [E, pure_bind]; exact congrArg (fun q => (fun r => (r.1, (r.2, f))) <$> q) e₁
      · exact ⟨Or.imp_left b, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p₁.trans p⟩
    · rw [if_neg m] at E
      apply Exists.intro; constructor
      · rw [E, pure_bind, answer_quiet]; rfl
      · exact ⟨Or.imp_left b, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩
/-- A body taken. -/
theorem take_body {P} (hP : r.st.part = some P) (live : r.st.failed = false ∧ r.done = false) (b) :
    let o := val Y.T.1 ((Y.inputs r rq sd).take P r.st b)
    let r' : ERun := { r with st := o.2, done := decide (o.2.delivered ∧ ¬ o.2.failed) }
    ∃ z' s', ∃ seen : Body gfField → Body gfField, u.1.1.takeBody Y.hook Y.K.a.2 Y.c Y.K.piece i r b u.1.2 =
        pure (o.1.map fun y => (y.1.map seen, y.2), z', s') ∧ (Bad u.1.1 → Bad z') ∧ z'.runs[i]? = some r' ∧
      Sees ((z', s'), False) (if o.1 = none then if r.st.mine = [] then u.1.1.setRun i r' else (u.1.1.setRun i r').drop r.party r.plan
          else if o.2.delivered then (Y.delivery u.1.1 u.1.2.proto i r' rq sd).1 else u.1.1.setRun i r')
        (if o.1 ≠ none ∧ o.2.delivered then (Y.delivery u.1.1 u.1.2.proto i r' rq sd).2 else u.1.2.proto) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨a, l₃, l₄, s', e, b₂, p, g⟩ := hook_seedsZ Y s rq sd z
  have hr : z.runs[i]? = some r := hr
  have t : (Nunatak.Engine.Run.inputs gfField etaMac Y.K.a.2 r rq sd a).take P r.st b =
      (Y.inputs r rq sd).take P r.st b := local_take (g _) (g _) P r.st b
  unfold RState.takeBody
  simp only [hq, hs, hP]
  rw [if_pos ⟨by simp [live.1], by simp [live.2]⟩, e, pure_bind]
  dsimp only
  rw [t, hook_run Y _ (noDraw_take _ _ _ _), pure_bind]
  generalize val Y.T.1 ((Y.inputs r rq sd).take P r.st b) = o
  obtain ⟨out, st⟩ := o
  dsimp only
  generalize hz : RState.slip (RState.slip (RState.slip _ _ _) _ _) _ _ = z₁
  obtain ⟨l, rfl, bl⟩ : ∃ l, z₁ = { z with forgerKeys := l₃, slips := l } ∧ (Bad z → l ≠ []) := by
    have k (z₀ : Z) (x y) (h : ∃ l, z₀ = { z with forgerKeys := l₃, slips := l } ∧ (Bad z → l ≠ [])) :
        ∃ l, z₀.slip x y = { z with forgerKeys := l₃, slips := l } ∧ (Bad z → l ≠ []) := by
      obtain ⟨l, rfl, h⟩ := h
      obtain ⟨l', w⟩ := slip_fields { z with forgerKeys := l₃, slips := l } x y
      exact ⟨l', w, fun q => by have := bad_slip (z := { z with forgerKeys := l₃, slips := l }) x y (h q); rwa [w] at this⟩
    exact hz ▸ k _ _ _ (k _ _ _ (k _ _ _ ⟨l₄, rfl, b₂⟩))
  clear hz
  have get (r') := set_get (z := { z with forgerKeys := l₃, slips := l }) hr r'
  cases out with
  | none =>
    refine ⟨_, s', id, rfl, ?_, ?_, ?_, by simpa using p⟩ <;> (try simp only [if_true]) <;> split
    exacts [bl, bl, get _, get _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
  | some y =>
    simp only [reduceCtorEq, if_false, ne_eq, not_false_eq_true, true_and]
    by_cases d : st.delivered
    · simp only [if_pos d, Scene.delivery]
      split <;> rename_i q
      · rw [if_pos (by exact q)]
        refine ⟨_, _, _, rfl, bl, get _, ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
        · exact congrArg (fun R : MState × List ℕ => z.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) R.2)
            (p ▸ records_local Y g rfl rfl _)
        · exact congrArg Prod.fst (p ▸ records_local Y g rfl rfl _)
      · rw [if_neg (by exact q)]
        exact ⟨_, _, _, rfl, bl, get _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩
    · simp only [if_neg d]
      exact ⟨_, _, _, rfl, bl, get _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, p⟩
/-- Bytes on the link. -/
theorem host_bytes {P gs} (hP : r.st.part = some P) (hg : r.gs = some gs) (live : r.st.failed = false ∧ r.done = false)
    (x : Bytes) :
    let v : View gfField := ⟨sd, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩
    match Y.unwrap v x with
    | none => Y.Gives (.inr (.bytes i x)) u none (Sees · (u.1.1.failRun i r) u.1.2.proto)
    | some b => match val Y.T.1 ((Y.inputs r rq sd).take P r.st b) with
      | (none, st) => Y.Gives (.inr (.bytes i x)) u none fun u' =>
          let z := u.1.1.setRun i { r with st := st }
          Sees u' (if r.st.mine = [] then z else z.drop r.party r.plan) u.1.2.proto ∧
          (¬ Off u' → ¬ Y.c.At rq.plan.roles (roleOf (1 - r.me)) → Nunatak.Engine.Wire.Sent u.1.1 v b)
      | (some (out, d), st) => Y.Gives (.inr (.bytes i x)) u
          (some (out.map (Y.wrap { v with theirs := r.st.theirs ++ [b] }), d)) fun u' =>
          let r' := { r with st := st, done := d }
          (if d then Sees u' (Y.delivery u.1.1 u.1.2.proto i r' rq sd).1 (Y.delivery u.1.1 u.1.2.proto i r' rq sd).2
            else Sees u' (u.1.1.setRun i r') u.1.2.proto) ∧
          (¬ Off u' → ¬ Y.c.At rq.plan.roles (roleOf (1 - r.me)) → Nunatak.Engine.Wire.Sent u.1.1 v b) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  have pl := plan_of_request hq
  intro v
  have hv : z.runs[i]?.bind Nunatak.Engine.Run.view = some v := by
    simp [show z.runs[i]? = some r from hr, Nunatak.Engine.Run.view, hs, hg, live.1, live.2, v, pl]
  obtain ⟨s₁, e₁, p₁⟩ := hook_src Y s (rq.plan.roles 0) none sd
  have H : Y.host (.inr (.bytes i x)) ((z, s), f) = match Y.unwrap v x with
      | none => pure (none, ((z.failRun i r, s₁), f))
      | some b => z.takeBody Y.hook Y.K.a.2 Y.c Y.K.piece i r b s₁ >>= fun y => (fun r => (r.1, (r.2,
          f ∨ (¬ Y.c.At v.plan.roles (roleOf (1 - v.me)) ∧ ¬ Nunatak.Engine.Wire.Sent z v b)))) <$> Y.answer i y.1 y.2 := by
    simp only [Nunatak.Engine.Wire.host]
    rw [hv, show z.runs[i]? = some r from hr]
    dsimp only
    rw [if_pos rfl]
    erw [e₁]
    rw [pure_bind]
    erw [unwrap_eq (crateCode Y.h) Y.T.2 _ (Y.pads rq.plan.roles) v x]
    rw [pure_bind]
    have q : unwrapV (crateCode Y.h) Y.T.2 ((Y.C.Fw (Y.key (rq.plan.roles 0)) sd).1, s₁).1.exchangeMac (Y.pads rq.plan.roles) v x =
      Y.unwrap v x := rfl
    rw [q]
    cases Y.unwrap v x <;> rfl
  have bf : Bad z → Bad (z.failRun i r) := fun h => by unfold RState.failRun; dsimp only; split <;> exact h
  unfold Scene.Gives
  rw [H]
  split
  · exact ⟨_, rfl, Or.imp_left bf, .refl _, p₁⟩
  rename_i b _
  obtain ⟨z', s', seen, E, bz, hr', sz, sp⟩ := take_body Y (u := ((z, s₁), f)) hr hq hs hP live b
  dsimp only at E hr' sz sp bz
  have sent {u' : U} (e : u'.2 = (f ∨ (¬ Y.c.At v.plan.roles (roleOf (1 - v.me)) ∧ ¬ Nunatak.Engine.Wire.Sent z v b))) :
      ¬ Off u' → ¬ Y.c.At rq.plan.roles (roleOf (1 - r.me)) → Nunatak.Engine.Wire.Sent z v b :=
    fun o a => by_contra fun n => o (.inr (e ▸ .inr ⟨a, n⟩))
  dsimp only
  rw [E, pure_bind]
  split <;> rename_i o <;> rw [o] at hr' sz sp ⊢ <;> dsimp only at hr' sz sp ⊢
  · obtain ⟨fl, -⟩ := take_none o
    simp only [fl, not_true, and_false, decide_false, ← live.2, if_true, ne_eq, false_and, if_false] at sz sp
    exact ⟨((z', s'), _), by rw [Option.map_none, answer_none]; rfl, Or.imp bz Or.inl, ⟨sz, sp.trans p₁⟩, sent rfl⟩
  · rename_i out d st
    obtain ⟨hst, rfl⟩ := take_some o
    have fl : st.failed = false := by rw [hst]; exact live.1
    simp only [fl, Bool.false_eq_true, not_false_eq_true, and_true, reduceCtorEq, if_false, ne_eq, true_and] at hr' sz sp
    have S (s₂ : RandState gfField etaMac) (g : Prop) (q : s₂.proto = s'.proto) :
        if decide st.delivered = true then Sees ((z', s₂), g)
          (Y.delivery z s.proto i { r with st := st, done := decide st.delivered } rq sd).1
          (Y.delivery z s.proto i { r with st := st, done := decide st.delivered } rq sd).2
        else Sees ((z', s₂), g) (z.setRun i { r with st := st, done := decide st.delivered }) s.proto := by
      rw [p₁] at sz sp
      by_cases d : st.delivered
      · rw [if_pos d] at sz sp; rw [if_pos (decide_eq_true d)]; exact ⟨sz, q.trans sp⟩
      · rw [if_neg d] at sz sp; rw [if_neg (by simpa using d)]; exact ⟨sz, q.trans sp⟩
    cases out with
    | none =>
      exact ⟨((z', s'), _), by rw [Option.map_some, Option.map_none, answer_quiet]; rfl, Or.imp bz Or.inl, S _ _ rfl, sent rfl⟩
    | some b' =>
      obtain ⟨s₂, e₂, p₂⟩ := answer_body Y (l := r.st.mine) (b := b') (seen b') (decide st.delivered) s' hr' hs hg (by rw [hst]; rfl)
      refine ⟨((z', s₂), _), ?_, Or.imp bz Or.inl, S _ _ p₂, sent rfl⟩
      rw [Option.map_some, Option.map_some, e₂, Option.map_some, hst, ← pl]; rfl
omit hr hq hs

/-! ## Programs of a batch -/

variable {α β : Type} (B : Books) (u : U)
def semA (prog : Act α) (B : Books) (u : U) : world.Prog ((Except (Option Abort) α × Books) × U) := (prog.run.run B).serve Y.host u
def _root_.Refine.Nunatak.Batch.Books.note (B : Books) (p : Party) (f : Note → Note) : Books :=
  { B with notes := { B.notes with party := update B.notes.party p (f (B.notes.party p)) } }
def _root_.Refine.Nunatak.Batch.Books.enter (B : Books) (p : Party) (s : Option Batch.Stage) : Books :=
  Books.note { B with stage := update B.stage p s } p ({ · with working := s.map Stage.work })
theorem semA_bind (x : Act α) (f : α → Act β) : semA Y (x >>= f) B u = semA Y x B u >>= fun r => match r.1.1 with
    | .ok a => semA Y (f a) r.1.2 r.2
    | .error e => pure ((.error e, r.1.2), r.2) := by
  unfold semA
  rw [ex_bind, serve_seq]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
theorem semA_bind_ok {x : Act α} {a B' u'} (f : α → Act β) (e : semA Y x B u = pure ((.ok a, B'), u')) :
    semA Y (x >>= f) B u = semA Y (f a) B' u' := by rw [semA_bind, e]; rfl
theorem semA_bind_error {x : Act α} {a B' u'} (f : α → Act β) (e : semA Y x B u = pure ((.error a, B'), u')) :
    semA Y (x >>= f) B u = pure ((.error a, B'), u') := by rw [semA_bind, e]; rfl
theorem semA_tryCatch (x : Act α) (f : Option Abort → Act α) : semA Y (tryCatch x f) B u = semA Y x B u >>= fun r =>
    match r.1.1 with
    | .ok a => pure ((.ok a, r.1.2), r.2)
    | .error e => semA Y (f e) r.1.2 r.2 := by
  show ((x.run.run B) >>= _).serve Y.host u = _
  rw [serve_seq]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem semA_pure (a : α) : semA Y (pure a) B u = pure ((.ok a, B), u) := rfl
@[simp] theorem semA_throw (e) : semA Y (throw e : Act α) B u = pure ((.error e, B), u) := rfl
@[simp] theorem semA_refuse (e) : semA Y (refuse e : Act α) B u = pure ((.error (some e), B), u) := rfl
@[simp] theorem semA_get : semA Y (get : Act Books) B u = pure ((.ok B, B), u) := rfl
@[simp] theorem semA_modify (f : Books → Books) : semA Y (modify f : Act PUnit) B u = pure ((.ok (), f B), u) := rfl
@[simp] theorem semA_given_some (a : α) : semA Y (given (some a)) B u = pure ((.ok a, B), u) := rfl
@[simp] theorem semA_given_none : semA Y (given (none : Option α)) B u = pure ((.error none, B), u) := rfl
@[simp] theorem semA_ite (c : Prop) [Decidable c] (x y : Act α) :
    semA Y (if c then x else y) B u = if c then semA Y x B u else semA Y y B u := by split <;> rfl
@[simp] theorem semA_note (p f) : semA Y (note p f) B u = pure ((.ok (), B.note p f), u) := rfl
@[simp] theorem semA_enter (p s) : semA Y (enter p s) B u = pure ((.ok (), B.enter p s), u) := rfl
@[simp] theorem semA_see (p sid) :
    semA Y (see p sid) B u = pure ((.ok (), { B with seen := update B.seen p (B.seen p ++ [sid]) }), u) := rfl
@[simp] theorem semA_newRun : semA Y newRun B u = pure ((.ok B.runs, { B with runs := B.runs + 1 }), u) := rfl
theorem semA_asks (x : Batch.Ask) : semA Y (asks x) B u = Y.host (.inr x) u >>= fun r => pure ((.ok r.1, B), r.2) := rfl
theorem semA_nameOf (rq) : semA Y (nameOf rq) B u = Y.host (.inl (.inr (.sid rq))) u >>= fun r => pure ((.ok r.1, B), r.2) := rfl
theorem semA_holdsOld (p plan) : semA Y (holdsOld p plan) B u =
    pure (((((plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles)).map fun _ => ()).mapError some, B), u) := by
  unfold holdsOld
  rw [semA_bind_ok _ _ _ _ (semA_get ..)]
  split <;> rename_i e <;> rw [e] <;> rfl
theorem semA_outOfTurn (p) : semA Y (outOfTurn p : Act α) B u = pure ((.error (some .Order),
    (B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n).enter p none), u) := rfl
/-- A program of a batch as a move. -/
theorem serve_play (p len) (prog : Act α) : (play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u =
    if len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p then (fun r => ((some r.1.1, r.1.2), r.2)) <$> semA Y prog B u
    else pure ((none, B), u) := by
  unfold play
  split <;> rename_i e
  · rw [if_pos (show len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p from e), ← bind_pure_comp, serve_seq, ← bind_pure_comp]; rfl
  · rw [if_neg (show ¬ (len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p) from e)]; rfl

end Refine.Nunatak.Whole
