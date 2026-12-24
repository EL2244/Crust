import GyreHelped.Links.Proof.Follow.FactsLocal
/-! # One step of a process, its shadow and its ideal process

`stepProc_sim` runs a step of a process and of its shadow side by side, in signing batches and in key generation alike. `Spot`
says what it needs of the place at which the step starts, and `Outcome` what holds after it. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ}

/-- The ideal game's step of process `n`, on the whole table. -/
def Ctx.proc (X : Ctx p L κ) (mv : Engine.Move p L) (n : PId) (I : Engine.State p L) : List (List Fq) × Engine.State p L :=
  eval X.g ((Engine.procStep (Q := Empty) (R := fun _ => Unit) X.E X.sl (fun _ _ _ _ v => v) X.ω mv n I).via (oracleOf (κ := κ)))
/-- The move of the ideal game at the signal `values`, and at the signal `moved`. -/
def Step.asks (n : PId) (nm : Role p → ℕ → Fq) : Step p → Engine.Move p L
  | .deal => .deal n nm | .echo => .echo n | _ => .send n
def Step.moves (n : PId) (nm : Role p → ℕ → Fq) : Step p → Option (Engine.Move p L)
  | .take got => some (.take n nm got) | .shown o => some (.shown n o) | .pass _ => some (.pass n)
  | .lists Ls => some (.lists n Ls) | .sealed Ls _ => some (.sealed n Ls) | .toss => some (.toss n) | _ => none
theorem heard_move (I : Engine.State p L) (mv : Engine.Move p L) :
    eval X.g ((move (κ := κ) mv).serve (low X.H X.E X.sl X.ω) I) = X.ideal mv I := by
  rw [move, eval_serve, exec_call]; rfl
theorem heard_done (I : Engine.State p L) (mv : Engine.Move p L) :
    eval X.g ((done (move (κ := κ) mv)).serve (low X.H X.E X.sl X.ω) I) = ((), (X.ideal mv I).2) := by
  rw [done, move, eval_serve, exec_map, exec_call]; rfl
theorem heard_values (c : Core p) (n st nm own) (I : Engine.State p L) :
    X.heard c (.values n st nm own) I = X.proc (st.asks n nm) n I := by
  cases st <;> exact heard_move I _
theorem heard_moved (c : Core p) (n st nm mv) (I : Engine.State p L) (h : Step.moves n nm st = some mv) :
    X.heard c (.moved n st nm) I = ((), (X.proc mv n I).2) := by
  cases st <;> cases h <;> exact heard_done I _
/-- An ideal state that is reached, with true coins, after `I`. -/
structure After (X : Ctx p L κ) (I I' : Engine.State p L) : Prop where
  reached : Reached X.H X.E X.sl X.ω I'
  coins : Coins X I'
  ext : Extends I I'
theorem After.refl {I : Engine.State p L} (h : Reached X.H X.E X.sl X.ω I) (hc : Coins X I) : After X I I := ⟨h, hc, .refl _⟩
theorem After.ideal (F : Facts X) {I I' : Engine.State p L} (h : After X I I') (mv : Engine.Move p L) :
    After X I (X.ideal mv I').2 := ⟨(F.step I' mv h.reached).1, F.coins I' mv h.reached h.coins, h.ext.trans (F.step I' mv h.reached).2⟩
theorem After.asks (F : Facts X) {I I' : Engine.State p L} (h : After X I I') (n nm) (st : Step p) :
    After X I (X.proc (st.asks n nm) n I').2 := by
  cases st
  exacts [h.ideal F (.deal n nm), h.ideal F (.send n), h.ideal F (.send n), h.ideal F (.send n), h.ideal F (.echo n),
    h.ideal F (.send n), h.ideal F (.send n), h.ideal F (.send n), h.ideal F (.send n)]
theorem After.moves (F : Facts X) {I I' : Engine.State p L} (h : After X I I') {n nm} {st : Step p} {mv}
    (e : Step.moves n nm st = some mv) : After X I (X.proc mv n I').2 := by
  cases st <;> cases e
  exacts [h.ideal F (.take ..), h.ideal F (.shown ..), h.ideal F (.pass ..), h.ideal F (.lists ..), h.ideal F (.sealed ..),
    h.ideal F (.toss ..)]

/-! ## Plans of one shape -/
section Alike
variable {k : ℕ} {α α' γ : Type}
inductive Alike : Plan k Fq α → Plan k Fq α' → Prop
  | deal (a b c c') : Alike (.deal a b c) (.deal a b c')
  | «show» (v v' c c') (h : v'.length = v.length) : Alike (.show v c) (.show v' c')
  | echo (c c') : Alike (.echo c) (.echo c')
  | take (c c') : Alike (.take c) (.take c')
  | list (v v' c c') (h : v'.map (·.2) = v.map (·.2)) : Alike (.list v c) (.list v' c')
  | coin (t c c') : Alike (.coin t c) (.coin t c')
  | sealed (v v' c c') (h : v'.map (·.2) = v.map (·.2)) : Alike (.sealed v c) (.sealed v' c')
  | pass (a a') : Alike (.pass a) (.pass a')
  | stop : Alike .stop .stop
theorem alike_of_map {S : Type} {g : Fq → S} {f : α → γ} {f' : α' → γ} {c : Plan k Fq α} {c' : Plan k Fq α'}
    (h : c'.map g f' = c.map g f) : Alike c c' := by
  have deg {v v' : List (Fq × ℕ)} (e : v'.map (Prod.map g id) = v.map (Prod.map g id)) : v'.map (·.2) = v.map (·.2) := by
    simpa [Function.comp_def] using congrArg (List.map (·.2)) e
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq, Plan.deal.injEq, Plan.show.injEq, Plan.list.injEq,
    Plan.coin.injEq, Plan.sealed.injEq] at h
  · obtain ⟨rfl, rfl, -⟩ := h; exact .deal ..
  · exact .show _ _ _ _ (by simpa using congrArg List.length h.1)
  · exact .echo ..
  · exact .take ..
  · exact .list _ _ _ _ (deg h.1)
  · obtain ⟨rfl, -⟩ := h; exact .coin ..
  · exact .sealed _ _ _ _ (deg h.1)
  · exact .pass ..
  · exact .stop
end Alike

theorem hashed_coin {k : ℕ} (V : List (Input k)) (r) : Input.hashed (V ++ [.coin r]) = Input.hashed V := by simp [Input.hashed]
theorem hashed_snoc_of {k : ℕ} (V : List (Input k)) (i : Input k) (h : ¬ (i matches .coin _)) :
    Input.hashed (V ++ [i]) = Input.hashed V ++ [i] := by cases i <;> simp_all [Input.hashed]
/-- The digest after one more input. -/
theorem sim_next (O : Ops X) {k : ℕ} {w : St p L κ} (hw : Wire X w) (node : Digest → Input k → Node p)
    (mean : List (Input k) → Meaning p)
    (hnode : ∀ (c : Core p) dg W i, c.get dg = some (mean W) → c.meaning X.cap (node dg i) = some (mean (W ++ [i])))
    (V : List (Input k)) (dg : Digest) (hdg : w.c.get dg = some (mean (Input.hashed V))) (i : Input k) :
    X.Sim (if i matches .coin _ then pure dg else hash (node dg i)) (if i matches .coin _ then pure dg else hash (node dg i)) w
      fun a b w' => a = b ∧ w'.c.get a = some (mean (Input.hashed (V ++ [i]))) ∧ Wire X w' ∧ Calm ∅ w w' := by
  refine .ite Iff.rfl (fun h => .pure fun _ => ⟨rfl, ?_, hw, .refl ..⟩) fun h => (O.hash w _ hw).mono ?_
  · cases i <;> simp at h
    rw [hashed_coin]; exact hdg
  · rintro a b w' ⟨rfl, rfl, h1, h2, h3⟩
    refine ⟨rfl, ?_, h2, h3⟩
    rw [h2.current _ h1, hashed_snoc_of V i h]
    exact hnode _ _ _ _ (h3.le.get _ _ hdg)
/-- The MACs of helper `j` to the other helpers. -/
theorem sim_tags (O : Ops X) {w : St p L κ} (hw : Wire X w) (r : Run p) (j : Fin p.M) (z : Text p) (hz : w.c.runIn (.inr z) = some r) :
    X.Sim (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b z else pure 0)
      (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b z else pure 0) w fun a b w' =>
      a = b ∧ Wire X w' ∧ Calm {e | ∃ b, e = .tag r (party (.inl j)) b z} w w' :=
  (Ctx.Sim.eachOf (S := fun _ => Eq) hw fun b w' hw' k => .ite Iff.rfl
    (fun _ => (O.tag w' r _ b z hw' (k.le.runIn hz)).mono fun _ _ _ e =>
      ⟨e.1, e.2.1, e.2.2.mono (by rintro _ rfl; exact ⟨_, rfl⟩)⟩)
    fun _ => .pure fun _ => ⟨rfl, hw', .refl ..⟩).mono fun _ _ _ e => ⟨funext e.1, e.2⟩

/-! ## The step -/
section Step
variable {k : ℕ} {α : Type}
/-- The ideal game's step of a plan, on the whole table. -/
def Ctx.planned (X : Ctx p L κ) (mk : Marks p k) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sentI : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan k Fq α) (mv : Engine.Move p L) (x : Engine.Proc p k)
    (said : Log p) : List (List Fq) × Engine.Proc p k × Log p :=
  eval X.g ((stepPlan (Q := Empty) (R := fun _ => Unit) mk j cv sentI c mv x said).via (oracleOf (κ := κ)))
/-- The data of a step: the process's number and helper, the arguments of `stepProc` and of `stepPlan`, the meaning of a view,
the dealing and nonces, how the ideal state holds the process and the log (`putS` after a sealed list goes out), and what the
log gains beside an echo. -/
structure Place (p : Setup) (L : Layer.LockField) (k : ℕ) (α : Type) where
  (n : PId) (j : Fin p.M) (node : Digest → Input k → Node p) (echo : Text p) (sent : Proc p L k → Deal.Count → List (List Fq))
  (last : List (List Fq)) (c : Plan k Fq α) (mk' : Marks p k) (cv : ℕ → ℕ → Fq)
  (sentI : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (mean : List (Input k) → Meaning p) (d : Dealing p)
  (ns : Option (Fin p.M → Nonce p)) (put putS : Engine.Proc p k → Log p → Engine.State p L) (said extra : Log p)
/-- What a dealing reads of the party's own key and blind. -/
def Drew (ω : Table p L) (x y : Proc p L k) : Prop :=
  if x.rid = none ∧ x.core.dealNamed = [] then (∀ i ∈ holderOf x.core.party, y.key = ω.key x.core.run i) ∧
    ∀ a, x.core.party = .inl a → y.blind = ω.blind x.core.run a else y.key = x.key ∧ y.blind = x.blind
/-- What a step needs of the place at which it starts. -/
structure Spot (X : Ctx p L κ) (w : St p L κ) (P : Place p L k α) (x : Proc p L k) : Prop where
  wire : Wire X w
  reached : Reached X.H X.E X.sl X.ω w.I
  coins : Coins X w.I
  helper : x.core.party = .inl P.j
  good : P.j ∉ p.Ch
  up : w.Up x.core.run (.inl P.j)
  streams : TrueStreams X.ω x P.d
  dealing : x.rid = none ∧ P.d = .inr () ∨
    ∃ v t ns, x.rid = some v ∧ w.c.get v = some (.batch ⟨x.core.run, t, ns⟩ []) ∧ P.d = .inl (t, ns)
  made : ∀ n ∈ x.made, n ≤ x.core.view.length
  node : ∀ (c : Core p) dg W i, c.get dg = some (P.mean W) → c.meaning X.cap (P.node dg i) = some (P.mean (W ++ [i]))
  coin : ∀ (c : Core p) dg W t, c.get dg = some (P.mean W) → c.coin dg t = some (P.mk'.coin W t)
  dg : w.c.get x.dg = some (P.mean (Input.hashed x.core.view))
  echoRun : w.c.runIn (.inr P.echo) = some x.core.run
  sent : ∀ (y : Proc p L k) nm cnt, y.core = { x.core with dealNamed := x.core.dealNamed ++ [nm] } → y.rid = x.rid →
    TrueStreams X.ω y P.d → Drew X.ω x y → P.sent y cnt = P.sentI x.core.dealNamed.length (mask nm) cnt
  cv : ∀ a, (x.held x.core.view a).2 = P.cv a
  sealOf : if x.rid = none then ∃ f, P.mk'.sealOf = some f else P.mk'.sealOf = none
  ownSend : ∀ V v, P.mk'.ownSend V v = v
  pass : x.core.view.length ∈ x.made → (∃ c', P.c = .echo c') →
    (∀ b, b ∉ p.Ch → b ≠ P.j → .tag x.core.run (party (.inl b)) (party (.inl P.j)) P.echo ∈ w.b.made) →
    ∀ a, a ∉ p.Ch → (a, P.mk'.echo x.core.view) ∈ P.said
  sealed : ∀ f ∈ P.mk'.sealOf, ∀ (Ls : Fin p.M → List Fq), x.core.view.length ∈ x.made → (∃ v c', P.c = .sealed v c') →
    ∀ b, b ∉ p.Ch → .tag x.core.run (party (.inl b)) (party (.inl P.j)) (.sealed x.core.run x.dg (Ls b)) ∈ w.b.made →
    (b, f x.core.view (Ls b)) ∈ P.said
  I : w.I = P.put (x.ideal P.ns) P.said
  saidPut : ∀ y l, (P.put y l).said = l
  saidPutS : ∀ y l, (P.putS y l).said = l
  step : ∀ mv l, (∀ m, mv ≠ .echo m) → ((∃ m, mv = .send m) → ∀ v c', P.c = .sealed v c' → x.core.view.length ∈ x.made) →
    X.proc mv P.n (P.put (x.ideal P.ns) l) = let y := X.planned P.mk' P.j P.cv P.sentI P.c mv (x.ideal P.ns) l; (y.1, P.put y.2.1 y.2.2)
  echo : ∀ c', P.c = .echo c' → x.core.halted = false → X.proc (.echo P.n) P.n w.I =
    (P.last, P.put (x.ideal P.ns) ((P.j, P.mk'.echo x.core.view) :: (P.extra ++ P.said)))
  send : ∀ v c', P.c = .sealed v c' → x.core.halted = false → X.proc (.send P.n) P.n w.I =
    let y := X.planned P.mk' P.j P.cv P.sentI P.c (.send P.n) (x.ideal P.ns) P.said; (y.1, P.putS y.2.1 y.2.2)
/-- What holds after the step `st`, which took the process from `x` to `y` with the values `o`. -/
structure Outcome (X : Ctx p L κ) (w : St p L κ) (P : Place p L k α) (st : Step p) (x y : Proc p L k) (o : List (List Fq))
    (w' : St p L κ) : Prop where
  wire : Wire X w'
  le : w.c.Le w'.c
  starts : w'.c.starts = w.c.starts
  nonces : w'.c.nonces = w.c.nonces
  kids : w'.c.kids = w.c.kids
  ends : w'.b.ends = w.b.ends
  keeps : ∀ e ∈ w.b.made, e ∈ w'.b.made
  made : ∀ e ∈ w'.b.made, e ∈ w.b.made ∨
    (∃ b, e = .tag x.core.run (party (.inl P.j)) b P.echo ∧ (P.j, P.mk'.echo x.core.view) ∈ w'.I.said) ∨
    ∃ b v, e = .tag x.core.run (party (.inl P.j)) b (.sealed x.core.run x.dg v) ∧
      ∃ f ∈ P.mk'.sealOf, (P.j, f x.core.view v) ∈ w'.I.said
  after : After X w.I w'.I
  I : ∃ l, w'.I = (if st = .send ∧ (∃ v c', P.c = .sealed v c') ∧ x.core.halted = false then P.putS else P.put) (y.ideal P.ns) l
  same : y.core.party = x.core.party ∧ y.core.run = x.core.run ∧ y.core.task = x.core.task ∧ y.core.pk = x.core.pk ∧
    y.core.nonces = x.core.nonces ∧ y.nonce = x.nonce ∧ y.rid = x.rid ∧ y.kid = x.kid
  streams : TrueStreams X.ω y P.d
  own : y.core.dealNamed = x.core.dealNamed ∧ y.key = x.key ∧ y.blind = x.blind ∨ y.core.dealNamed ≠ [] ∧ Drew X.ω x y
  dg : w'.c.get y.dg = some (P.mean (Input.hashed y.core.view))
  short : ∀ n ∈ y.made, n ≤ y.core.view.length
  view : (y.core = x.core ∨ y.core = { x.core with halted := true }) ∧ (y.core.view.length ∈ y.made → x.core.view.length ∈ x.made ∨
      (st = .echo ∧ ∃ c', P.c = .echo c' ∧ (P.j, P.mk'.echo x.core.view) ∈ w'.I.said) ∨
      ∃ v c', P.c = .sealed v c' ∧ ∃ f ∈ P.mk'.sealOf, (P.j, f x.core.view (v.map (·.1))) ∈ w'.I.said) ∨
    ∃ i, y.core.view = x.core.view ++ [i] ∧ y.made = x.made ∧ (i = .echoed → x.core.view.length ∈ x.made ∧ (∃ c', P.c = .echo c') ∧
      ∀ b, b ∉ p.Ch → b ≠ P.j → .tag x.core.run (party (.inl b)) (party (.inl P.j)) P.echo ∈ w.b.made)
  /-- At an echo the values are `last`, and the log holds the echo and the entries beside it. -/
  echoed : st = .echo → (∃ c', P.c = .echo c') → x.core.halted = false → o = P.last ∧ y = { x with made := x.core.view.length :: x.made } ∧
    w'.I = P.put (x.ideal P.ns) ((P.j, P.mk'.echo x.core.view) :: (P.extra ++ P.said))
/-- A stretch that leaves the ends, the nonces and the names of keys alone, and makes only MACs in `T`. -/
structure Flow (T : Set ((net p L).Hidden κ)) (w w' : St p L κ) : Prop where
  le : w.c.Le w'.c
  starts : w'.c.starts = w.c.starts
  nonces : w'.c.nonces = w.c.nonces
  kids : w'.c.kids = w.c.kids
  ends : w'.b.ends = w.b.ends
  made : ∀ e ∈ w'.b.made, e ∈ w.b.made ∨ e ∈ T
  keeps : ∀ e ∈ w.b.made, e ∈ w'.b.made
theorem Calm.flow {T} {w w' : St p L κ} (h : Calm T w w') : Flow T w w' :=
  ⟨h.le, h.starts, h.nonces, h.kids, h.ends, h.made, h.keeps⟩
theorem Flow.refl (T) (w : St p L κ) : Flow T w w := (Calm.refl T w).flow
theorem Flow.at {T} {w w' : St p L κ} (h : Flow T w w') (I) : Flow T w (w'.at I) :=
  ⟨h.le, h.starts, h.nonces, h.kids, h.ends, h.made, h.keeps⟩
theorem Flow.calm {T} {a b c : St p L κ} (h : Flow ∅ a b) (h' : Calm T b c) : Flow T a c :=
  ⟨h.le.trans h'.le, h'.starts.trans h.starts, h'.nonces.trans h.nonces, h'.kids.trans h.kids, h'.ends.trans h.ends,
    fun e he => (h'.made e he).imp_left fun x => (h.made e x).resolve_right id, fun e he => h'.keeps e (h.keeps e he)⟩
theorem sim_hash (O : Ops X) {w : St p L κ} (hw : Wire X w) (node : Digest → Input k → Node p) (mean : List (Input k) → Meaning p)
    (hnode : ∀ (c : Core p) dg W i, c.get dg = some (mean W) → c.meaning X.cap (node dg i) = some (mean (W ++ [i])))
    (V : List (Input k)) (dg : Digest) (hdg : w.c.get dg = some (mean (Input.hashed V))) (i : Input k) (hi : ¬ (i matches .coin _)) :
    X.Sim (hash (node dg i)) (hash (node dg i)) w
      fun a b w' => a = b ∧ w'.c.get a = some (mean (Input.hashed (V ++ [i]))) ∧ Wire X w' ∧ Calm ∅ w w' := by
  simpa only [if_neg hi] using sim_next O hw node mean hnode V dg hdg i

variable {w w₁ : St p L κ} {P : Place p L k α} {x y : Proc p L k} {st : Step p}
/-- The result that both sides of a step reach. -/
abbrev Both (X : Ctx p L κ) (w : St p L κ) (P : Place p L k α) (st : Step p) (x : Proc p L k) (a b : Sent p × Proc p L k)
    (w' : St p L κ) : Prop := a.1 = b.1 ∧ b.2 = a.2.face ∧ Outcome X w P st x a.2 a.1.1 w'
theorem Spot.same (h : Spot X w P x) (hw : Wire X w₁) (fl : Flow ∅ w w₁) (aft : After X w.I w₁.I) {l}
    (hI : w₁.I = P.put (x.ideal P.ns) l) (o) (n1 : ¬ (st = .send ∧ (∃ v c', P.c = .sealed v c') ∧ x.core.halted = false))
    (n2 : st = .echo → (∃ c', P.c = .echo c') → x.core.halted = false → False) : Outcome X w P st x x o w₁ :=
  ⟨hw, fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps, fun e he => .inl ((fl.made e he).resolve_right id), aft,
    ⟨l, by rw [if_neg n1]; exact hI⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.streams, .inl ⟨rfl, rfl, rfl⟩,
    fl.le.get _ _ h.dg, h.made, .inl ⟨.inl rfl, .inl⟩, fun a b c => (n2 a b c).elim⟩
theorem Spot.still (h : Spot X w P x) (hw : Wire X w₁) (k : Calm ∅ w w₁)
    (n1 : ¬ (st = .send ∧ (∃ v c', P.c = .sealed v c') ∧ x.core.halted = false))
    (n2 : st = .echo → (∃ c', P.c = .echo c') → x.core.halted = false → False) :
    X.Sim (pure (([], 0), x)) (pure (([], 0), x.face)) w₁ (Both X w P st x) :=
  .pure fun _ => ⟨rfl, rfl, h.same hw k.flow (by rw [k.I]; exact .refl h.reached h.coins) (k.I.trans h.I) _ n1 n2⟩
/-- The signal that a step was taken. -/
theorem Spot.moved (O : Ops X) (F : Facts X) (h : Spot X w P x) (hw : Wire X w₁) (fl : Flow ∅ w w₁) (aft : After X w.I w₁.I) {l}
    (hI : w₁.I = P.put (x.ideal P.ns) l) {nm nm' mv} (e : st.moves P.n nm' = some mv) {y' : Proc p L k} (hy' : y' = y.face)
    (hy : (X.planned P.mk' P.j P.cv P.sentI P.c mv (x.ideal P.ns) l).2.1 = y.ideal P.ns)
    (same : y.core.party = x.core.party ∧ y.core.run = x.core.run ∧ y.core.task = x.core.task ∧ y.core.pk = x.core.pk ∧
      y.core.nonces = x.core.nonces ∧ y.nonce = x.nonce ∧ y.rid = x.rid ∧ y.kid = x.kid)
    (streams : TrueStreams X.ω y P.d) (own : y.core.dealNamed = x.core.dealNamed ∧ y.key = x.key ∧ y.blind = x.blind)
    (dg : w₁.c.get y.dg = some (P.mean (Input.hashed y.core.view))) (made : y.made = x.made)
    (view : y.core = { x.core with halted := true } ∨ ∃ i, y.core.view = x.core.view ++ [i] ∧
      (i = .echoed → x.core.view.length ∈ x.made ∧ (∃ c', P.c = .echo c') ∧
        ∀ b, b ∉ p.Ch → b ≠ P.j → .tag x.core.run (party (.inl b)) (party (.inl P.j)) P.echo ∈ w.b.made)) :
    X.Sim ((fun _ => ((([], 0) : Sent p), y)) <$> signal (.moved P.n st nm)) ((fun _ => (([], 0), y')) <$> signal (.moved P.n st nm')) w₁
      (Both X w P st x) := by
  refine .map ((O.told w₁ (.moved P.n st nm) (.moved P.n st nm') hw trivial trivial).mono ?_)
  rintro _ _ _ ⟨-, -, rfl, hw'⟩
  have n1 : (∀ m, mv ≠ .echo m) ∧ (¬ ∃ m, mv = .send m) ∧ st ≠ .send ∧ st ≠ .echo := by
    cases st <;> cases e <;> simp
  rw [heard_moved _ _ _ _ _ _ e] at hw' ⊢
  have short : ∀ n ∈ y.made, n ≤ y.core.view.length := fun n hn => by
    have := h.made n (made ▸ hn)
    rcases view with v | ⟨i, v, -⟩ <;> rw [v] <;> simp <;> omega
  refine ⟨rfl, hy', hw', fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps,
    fun e he => .inl ((fl.made e he).resolve_right id), aft.moves F e, ⟨(X.planned P.mk' P.j P.cv P.sentI P.c mv (x.ideal P.ns) l).2.2, ?_⟩, same, streams, .inl own, dg, short, ?_,
    fun a => (n1.2.2.2 a).elim⟩
  · rw [if_neg fun a => n1.2.2.1 a.1, ← hy]
    show (X.proc mv P.n w₁.I).2 = _
    rw [hI, h.step mv l n1.1 fun a => (n1.2.1 a).elim]
  · rcases view with v | ⟨i, v, u⟩
    · exact .inl ⟨.inr v, fun a => .inl (by rw [v, made] at a; exact a)⟩
    · exact .inr ⟨i, v, made, u⟩
/-- The signal for values that leaves the process as it is: a send, or a look at the process's own points. -/
theorem Spot.peek (O : Ops X) (F : Facts X) (h : Spot X w P x) (hw : Wire X w₁) (k : Calm ∅ w w₁) {nm nm' own own'}
    (e : st.asks P.n nm' = (.send P.n : Engine.Move p L)) (ok : ∀ v c', P.c = .sealed v c' → x.core.view.length ∈ x.made)
    (hy : (X.planned P.mk' P.j P.cv P.sentI P.c (.send P.n : Engine.Move p L) (x.ideal P.ns) P.said).1 = own ∧
      (X.planned P.mk' P.j P.cv P.sentI P.c (.send P.n : Engine.Move p L) (x.ideal P.ns) P.said).2.1 = x.ideal P.ns) :
    X.Sim (signal (.values P.n st nm own)) (signal (.values P.n st nm' own')) w₁ fun a b w' => a = own ∧ b = own ∧ Wire X w' ∧
      Flow ∅ w w' ∧ After X w.I w'.I ∧
      w'.I = P.put (x.ideal P.ns) (X.planned P.mk' P.j P.cv P.sentI P.c (.send P.n : Engine.Move p L) (x.ideal P.ns) P.said).2.2 := by
  refine (O.told w₁ (.values P.n st nm own) (.values P.n st nm' own') hw trivial trivial).mono ?_
  rintro a b _ ⟨ha, hb, rfl, hw'⟩
  have a : After X w.I (X.heard w₁.c (.values P.n st nm' own') w₁.I).2 := by
    rw [heard_values, k.I]; exact (After.refl h.reached h.coins).asks F ..
  refine ⟨ha, ?_, hw', k.flow.at _, a, ?_⟩
  · rw [hb, heard_values, e, k.I, h.I, h.step _ _ (by simp) fun _ => ok]; exact hy.1
  · show (X.heard w₁.c _ w₁.I).2 = _
    rw [heard_values, e, k.I, h.I, h.step _ _ (by simp) fun _ => ok]; exact congrArg (P.put · _) hy.2

theorem mask_zero : mask (0 : Role p → ℕ → Fq) = 0 := by funext b; simp [mask]
theorem getLastD_face (l : List (Role p → ℕ → Fq)) (nm) : ((l ++ [nm]).map mask).getLastD 0 = mask nm := by simp
theorem TrueStreams.congr {ω : Table p L} {d} (h : TrueStreams ω x d) (e1 : y.core.dealNamed = x.core.dealNamed)
    (e2 : y.core.takeNamed = x.core.takeNamed) (e3 : y.rid = x.rid) (e4 : y.core.run = x.core.run) (e5 : y.core.party = x.core.party) :
    TrueStreams ω y d := ⟨by rw [e1, e3, e4, e5]; exact h.out, by rw [e2, e3, e4, e5]; exact h.inn⟩
theorem Spot.prepare (O : Ops X) (h : Spot X w P x) (dealing : Bool) :
    X.Sim (prepare (fun _ => True) x dealing) (prepare Role.Bad x.face dealing) w fun y y' w' => y' = y.face ∧
      TrueStreams X.ω y P.d ∧ (∃ nm key blind, y = (if dealing then
          { x with core := { x.core with dealNamed := x.core.dealNamed ++ [nm] }, key, blind }
        else { x with core := { x.core with takeNamed := x.core.takeNamed ++ [nm] } }) ∧
        (if dealing ∧ x.rid = none ∧ x.core.dealNamed = [] then (∀ i ∈ holderOf x.core.party, key = X.ω.key x.core.run i) ∧
          ∀ a, x.core.party = .inl a → blind = X.ω.blind x.core.run a else key = x.key ∧ blind = x.blind)) ∧
      Wire X w' ∧ Calm ∅ w w' :=
  O.prepare w x dealing P.d h.wire (h.helper ▸ h.up) (h.helper ▸ h.good) (.inl (by rw [h.helper]; rfl)) h.streams h.dealing
variable {α' : Type} {sent' : Proc p L k → Deal.Count → List (List Fq)} {last' : List (List Fq)}
theorem case_deal (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {a b c} {c' : Plan k Fq α'}
    (e : P.c = .deal a b c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.deal a b c) .deal x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.deal a b c') .deal x.face) w (Both X w P .deal x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  refine (h.prepare O true).bind ?_
  rintro y _ w₁ ⟨rfl, ts, ⟨nm, key, blind, rfl, hk⟩, hw₁, k₁⟩
  simp only [if_true, true_and] at ts hk ⊢
  refine (O.told w₁ (.values P.n .deal _ _) (.values P.n .deal _ _) hw₁ trivial trivial).bind ?_
  rintro _ _ _ ⟨rfl, rfl, rfl, hw₂⟩
  have hs := h.sent { x with core := { x.core with dealNamed := x.core.dealNamed ++ [nm] }, key, blind } nm ⟨a, b⟩ rfl rfl ts hk
  have hI : X.proc (.deal P.n (mask nm)) P.n w₁.I = (P.sentI x.core.dealNamed.length (mask nm) ⟨a, b⟩, P.put
      { x.ideal P.ns with view := x.core.view ++ [.dealt], dealNamed := (x.core.dealNamed ++ [nm]).map mask,
                          counts := x.core.counts ++ [⟨a, b⟩] } P.said) := by
    rw [k₁.I, h.I, h.step _ _ (by simp) (by simp)]
    simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  have hv (c₀ own) : X.heard c₀ (.values P.n .deal (((x.core.dealNamed ++ [nm]).map mask).getLastD 0) own) w₁.I =
      X.proc (.deal P.n (mask nm)) P.n w₁.I := by rw [heard_values, getLastD_face]; rfl
  have aft : After X w.I (X.proc (.deal P.n (mask nm)) P.n w₁.I).2 := by
    rw [k₁.I]; exact (After.refl h.reached h.coins).asks F P.n (mask nm) .deal
  erw [hv] at hw₂ ⊢
  refine (sim_hash O hw₂ P.node P.mean h.node x.core.view x.dg (k₁.le.get _ _ h.dg) .dealt (by simp)).bind ?_
  rintro dg _ w₃ ⟨rfl, hdg, hw₃, k₃⟩
  have fl := (k₁.flow.at _).calm k₃
  refine .pure fun _ => ⟨by rw [hI]; exact congrArg (·, 0) hs, rfl, hw₃, fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps,
    fun e he => .inl ((fl.made e he).resolve_right id), k₃.I ▸ aft, ⟨P.said, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ts.congr rfl rfl rfl rfl rfl, .inr ⟨by simp, hk⟩, hdg, fun n hn => (h.made n hn).trans (by simp),
    .inr ⟨_, rfl, rfl, by simp⟩, by simp⟩
  rw [if_neg (by simp), k₃.I]
  exact congrArg Prod.snd hI
theorem case_take (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {c got} {c' : Plan k Fq α'}
    (e : P.c = .take c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.take c) (.take got) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.take c') (.take got) x.face) w (Both X w P (.take got) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  refine (h.prepare O false).bind ?_
  rintro y _ w₁ ⟨rfl, ts, ⟨nm, key, blind, rfl, -⟩, hw₁, k₁⟩
  simp only [Bool.false_eq_true, if_false] at ts ⊢
  refine (sim_hash O hw₁ P.node P.mean h.node x.core.view x.dg (k₁.le.get _ _ h.dg) .taken (by simp)).bind ?_
  rintro dg _ w₃ ⟨rfl, hdg, hw₃, k₃⟩
  have k := k₁.trans k₃
  refine h.moved O F hw₃ k.flow (by rw [k.I]; exact .refl h.reached h.coins) (k.I.trans h.I) rfl rfl ?_
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ts.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ hdg rfl (.inr ⟨_, rfl, by simp⟩)
  simp [Ctx.planned, stepPlan, e, Proc.face, hh]
theorem case_show (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c'}
    (e : P.c = .show v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.show v c) (.send) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.show v' c' : Plan k Fq α') (.send) x.face) w (Both X w P (.send) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  refine .map ((h.peek O F h.wire (.refl ..) rfl (by simp [e]) ⟨?_, ?_⟩).mono ?_)
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh, h.cv]
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  · rintro _ _ w' ⟨rfl, rfl, hw, fl, aft, hI⟩
    exact ⟨rfl, rfl, h.same hw fl aft hI _ (by simp [e]) (by simp)⟩
theorem case_list (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c'}
    (e : P.c = .list v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.list v c) (.send) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.list v' c' : Plan k Fq α') (.send) x.face) w (Both X w P (.send) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  refine .map ((h.peek O F h.wire (.refl ..) rfl (by simp [e]) ⟨?_, ?_⟩).mono ?_)
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  · rintro _ _ w' ⟨rfl, rfl, hw, fl, aft, hI⟩
    exact ⟨rfl, rfl, h.same hw fl aft hI _ (by simp [e]) (by simp)⟩
theorem case_shown (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c' o} (hv : v'.length = v.length)
    (e : P.c = .show v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.show v c) (.shown o) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.show v' c' : Plan k Fq α') (.shown o) x.face) w (Both X w P (.shown o) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind, hv]
  refine .ite Iff.rfl (fun ho => ?_) fun ho => ?_
  · refine (sim_hash O h.wire P.node P.mean h.node x.core.view x.dg h.dg (.shown _) (by simp)).bind ?_
    rintro dg _ w₃ ⟨rfl, hdg, hw₃, k⟩
    refine h.moved O F hw₃ k.flow (by rw [k.I]; exact .refl h.reached h.coins) (k.I.trans h.I) rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ hdg rfl (.inr ⟨_, rfl, by simp⟩)
    simp [Ctx.planned, stepPlan, e, Proc.face, hh, ho]
  · refine h.moved O F h.wire (.refl ..) (.refl h.reached h.coins) h.I rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ h.dg rfl (.inl rfl)
    simp [Ctx.planned, stepPlan, e, Proc.face, hh, ho]
theorem case_toss (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {t c c'}
    (e : P.c = .coin t c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.coin t c) (.toss) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.coin t c' : Plan k Fq α') (.toss) x.face) w (Both X w P (.toss) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  simp only [if_true, bind_assoc, pure_bind]
  refine (O.coin w x.dg t h.wire).bind ?_
  rintro r _ w₃ ⟨rfl, hr, hw₃, k⟩
  have hr := hr _ (h.coin _ _ _ t h.dg)
  refine h.moved O F hw₃ k.flow (by rw [k.I]; exact .refl h.reached h.coins) (k.I.trans h.I) rfl rfl ?_
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩
    (by rw [show Input.hashed _ = _ from hashed_coin x.core.view r]; exact k.le.get _ _ h.dg) rfl (.inr ⟨_, rfl, by simp⟩)
  simp only [Ctx.planned, stepPlan, e, Proc.face, hh, Bool.false_eq_true, if_false, via_map, eval_map, Engine.ask, via_call, hr]
  rfl
theorem case_pass (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {c c' τ}
    (e : P.c = .echo c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.echo c) (.pass τ) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.echo c' : Plan k Fq α') (.pass τ) x.face) w (Both X w P (.pass τ) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  refine .ite Iff.rfl (fun hm => ?_) fun _ => h.still h.wire (.refl ..) (by simp) (by simp)
  refine (O.tested w x.core.run (.inl P.j) (fun _ => P.echo) τ h.wire fun _ => h.echoRun).bind ?_
  rintro ok _ w₁ ⟨rfl, hok, hw₁, k₁⟩
  refine .ite Iff.rfl (fun ho => ?_) fun _ => h.still hw₁ k₁ (by simp) (by simp)
  have ev : ∀ b, b ∉ p.Ch → b ≠ P.j → .tag x.core.run (party (.inl b)) (party (.inl P.j)) P.echo ∈ w.b.made :=
    fun b hb ne => hok ho b hb (by simpa using ne)
  refine (sim_hash O hw₁ P.node P.mean h.node x.core.view x.dg (k₁.le.get _ _ h.dg) .echoed (by simp)).bind ?_
  rintro dg _ w₃ ⟨rfl, hdg, hw₃, k₃⟩
  have k := k₁.trans k₃
  refine h.moved O F hw₃ k.flow (by rw [k.I]; exact .refl h.reached h.coins) (k.I.trans h.I) rfl rfl ?_
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ hdg rfl
    (.inr ⟨_, rfl, fun _ => ⟨hm, ⟨_, e⟩, ev⟩⟩)
  have := h.pass hm ⟨_, e⟩ ev
  simp only [Ctx.planned, stepPlan, e, Proc.face, hh, Bool.false_eq_true, if_false, via_pure, eval_pure, if_pos this]
  rfl
theorem case_lists (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c' Ls} (hv : v'.map (·.2) = v.map (·.2))
    (e : P.c = .list v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.list v c) (.lists Ls) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.list v' c' : Plan k Fq α') (.lists Ls) x.face) w (Both X w P (.lists Ls) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  have hl : v'.length = v.length := by simpa using congrArg List.length hv
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind, hv, hl]
  refine (h.peek O F h.wire (.refl ..) rfl (by simp [e]) ⟨?_, ?_⟩).bind ?_
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh]
  rintro _ _ w₁ ⟨rfl, rfl, hw₁, fl, aft, hI⟩
  simp only [List.headD_cons, zip_unzip_map]
  refine .ite Iff.rfl (fun ho => ?_) fun ho => ?_
  · refine (sim_hash O hw₁ P.node P.mean h.node x.core.view x.dg (fl.le.get _ _ h.dg) (.listed _) (by simp)).bind ?_
    rintro dg _ w₃ ⟨rfl, hdg, hw₃, k⟩
    refine h.moved O F hw₃ (fl.calm k) (by rw [k.I]; exact aft) (k.I.trans hI) rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ hdg rfl (.inr ⟨_, rfl, by simp⟩)
    simp [Ctx.planned, stepPlan, e, Proc.face, hh, ho]
  · refine h.moved O F hw₁ fl aft hI rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ (fl.le.get _ _ h.dg) rfl (.inl rfl)
    simp [Ctx.planned, stepPlan, e, Proc.face, hh, ho]
theorem case_echo (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {c c'}
    (e : P.c = .echo c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.echo c) (.echo) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.echo c' : Plan k Fq α') (.echo) x.face) w (Both X w P (.echo) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  refine (O.told w (.values P.n .echo _ _) (.values P.n .echo _ _) h.wire trivial trivial).bind ?_
  rintro a b _ ⟨ha, hb, rfl, hw₁⟩
  have hI := h.echo _ e hh
  have aft : After X w.I (X.proc (.echo P.n) P.n w.I).2 := (After.refl h.reached h.coins).asks F P.n 0 .echo
  rw [heard_values] at hb hw₁ ⊢
  dsimp only [Step.asks] at hb hw₁ ⊢
  rw [hI] at hb hw₁ aft ⊢
  subst ha hb
  refine (sim_tags O hw₁ x.core.run P.j P.echo h.echoRun).bind ?_
  rintro τ _ w₂ ⟨rfl, hw₂, k⟩
  have fl := ((Flow.refl ∅ w).at _).calm k
  have sd : (P.j, P.mk'.echo x.core.view) ∈ w₂.I.said := by rw [k.I]; show _ ∈ (P.put _ _).said; rw [h.saidPut]; simp
  refine .pure fun _ => ⟨rfl, rfl, hw₂, fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps,
    fun e he => (fl.made e he).imp id fun ⟨b, hb⟩ => .inl ⟨b, hb, sd⟩, k.I ▸ aft, ⟨_, by rw [if_neg (by simp)]; exact k.I⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.streams.congr rfl rfl rfl rfl rfl, .inl ⟨rfl, rfl, rfl⟩, fl.le.get _ _ h.dg,
    fun n hn => (List.mem_cons.1 hn).elim le_of_eq (h.made n), .inl ⟨.inl rfl, fun _ => .inr (.inl ⟨rfl, _, e, sd⟩)⟩,
    fun _ _ _ => ⟨rfl, rfl, k.I⟩⟩
theorem case_seal (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c'}
    (e : P.c = .sealed v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.sealed v c) (.send) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.sealed v' c' : Plan k Fq α') (.send) x.face) w (Both X w P (.send) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  refine (O.told w (.values P.n .send _ _) (.values P.n .send _ _) h.wire trivial trivial).bind ?_
  rintro a b _ ⟨ha, hb, rfl, hw₁⟩
  have hI := h.send _ _ e hh
  have aft : After X w.I (X.proc (.send P.n) P.n w.I).2 := (After.refl h.reached h.coins).asks F P.n 0 .send
  rw [heard_values] at hb hw₁ ⊢
  dsimp only [Step.asks] at hb hw₁ ⊢
  have hs := h.sealOf
  have cond : Step.send (p := p) = .send ∧ (∃ v c', P.c = .sealed v c') ∧ x.core.halted = false := ⟨rfl, ⟨_, _, e⟩, hh⟩
  by_cases hr : x.rid = none
  · rw [if_pos hr] at hs
    obtain ⟨f, hf⟩ := hs
    have hI : X.proc (.send P.n) P.n w.I = ([v.map (·.1)], P.putS (x.ideal P.ns) ((P.j, f x.core.view (v.map (·.1))) :: P.said)) := by
      rw [hI]; simp [Ctx.planned, stepPlan, e, Proc.face, hh, hf, h.ownSend]
    rw [hI] at hb hw₁ aft ⊢
    simp only [Signal.own, if_pos hr] at ha
    subst ha hb
    rw [if_pos hr, if_pos (show x.face.rid = none from hr)]
    refine (sim_tags O hw₁ x.core.run P.j (.sealed x.core.run x.dg _) rfl).bind ?_
    rintro τ _ w₂ ⟨rfl, hw₂, k⟩
    have fl := ((Flow.refl ∅ w).at _).calm k
    have sd : (P.j, f x.core.view (v.map (·.1))) ∈ w₂.I.said := by rw [k.I]; show _ ∈ (P.putS _ _).said; rw [h.saidPutS]; simp
    exact .pure fun _ => ⟨rfl, rfl, hw₂, fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps,
      fun e he => (fl.made e he).imp id fun ⟨b, hb⟩ => .inr ⟨b, _, hb, f, hf, sd⟩, k.I ▸ aft, ⟨_, by rw [if_pos cond]; exact k.I⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.streams.congr rfl rfl rfl rfl rfl, .inl ⟨rfl, rfl, rfl⟩, fl.le.get _ _ h.dg,
      fun n hn => (List.mem_cons.1 hn).elim le_of_eq (h.made n), .inl ⟨.inl rfl, fun _ => .inr (.inr ⟨_, _, e, f, hf, sd⟩)⟩, by simp⟩
  · rw [if_neg hr] at hs
    have hI : X.proc (.send P.n) P.n w.I = ([], P.putS { x.ideal P.ns with halted := true } P.said) := by
      rw [hI]; simp [Ctx.planned, stepPlan, e, Proc.face, hh, hs]
    rw [hI] at hb hw₁ aft ⊢
    simp only [Signal.own, if_neg hr] at ha
    subst ha hb
    rw [if_neg hr, if_neg (show ¬ x.face.rid = none from hr)]
    have fl := (Flow.refl ∅ w).at (P.putS { x.ideal P.ns with halted := true } P.said)
    exact .pure fun _ => ⟨rfl, rfl, hw₁, fl.le, fl.starts, fl.nonces, fl.kids, fl.ends, fl.keeps,
      fun e he => .inl he, aft, ⟨_, by rw [if_pos cond]; rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.streams.congr rfl rfl rfl rfl rfl, .inl ⟨rfl, rfl, rfl⟩, h.dg,
      h.made, .inl ⟨.inr rfl, .inl⟩, by simp⟩
theorem case_sealed (O : Ops X) (F : Facts X) (h : Spot X w P x) (hh : x.core.halted = false) {v v' c c' Ls τ} (hv : v'.map (·.2) = v.map (·.2))
    (e : P.c = .sealed v c) : X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last (.sealed v c) (.sealed Ls τ) x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' (.sealed v' c' : Plan k Fq α') (.sealed Ls τ) x.face) w (Both X w P (.sealed Ls τ) x) := by
  have h1 : ¬ x.core.halted = true := by simp [hh]
  simp only [stepProc]
  rw [if_neg h1, if_neg (show ¬ x.face.core.halted = true from h1)]
  have hl : v'.length = v.length := by simpa using congrArg List.length hv
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind, hv, hl]
  refine .ite Iff.rfl (fun hm => ?_) fun _ => h.still h.wire (.refl ..) (by simp) (by simp)
  refine (O.tested w x.core.run (.inl P.j) (fun b => .sealed x.core.run x.dg (Ls b)) τ h.wire fun _ => rfl).bind ?_
  rintro ok _ w₀ ⟨rfl, hok, hw₀, k₀⟩
  refine .ite Iff.rfl (fun hk => ?_) fun _ => h.still hw₀ k₀ (by simp) (by simp)
  have hs := h.sealOf
  rw [if_pos hm.1] at hs
  obtain ⟨f, hf⟩ := hs
  refine (h.peek O F hw₀ k₀ rfl (fun _ _ _ => hm.2) ⟨?_, ?_⟩).bind ?_
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh, hf, h.ownSend]
  · simp [Ctx.planned, stepPlan, e, Proc.face, hh, hf]
  rintro _ _ w₁ ⟨rfl, rfl, hw₁, fl, aft, hI⟩
  have hl : (X.planned P.mk' P.j P.cv P.sentI P.c (.send P.n : Engine.Move p L) (x.ideal P.ns) P.said).2.2 =
      (P.j, f x.core.view (v.map (·.1))) :: P.said := by simp [Ctx.planned, stepPlan, e, Proc.face, hh, hf, h.ownSend]
  rw [hl] at hI
  simp only [List.headD_cons, zip_unzip_map]
  refine .ite Iff.rfl (fun ho => ?_) fun ho => ?_
  · refine (sim_hash O hw₁ P.node P.mean h.node x.core.view x.dg (fl.le.get _ _ h.dg) (.sealed _) (by simp)).bind ?_
    rintro dg _ w₃ ⟨rfl, hdg, hw₃, k⟩
    refine h.moved O F hw₃ (fl.calm k) (by rw [k.I]; exact aft) (k.I.trans hI) rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ hdg rfl (.inr ⟨_, rfl, by simp⟩)
    have all : ∀ a, a ∉ p.Ch → (a, f x.core.view (Ls a)) ∈ (P.j, f x.core.view (v.map (·.1))) :: P.said := fun a ha => by
      by_cases e' : a = P.j
      · subst e'; rw [ho.2.1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.sealed f hf Ls hm.2 ⟨_, _, e⟩ a ha (hok hk a ha (by simpa using e')))
    simp only [Ctx.planned, stepPlan, e, Proc.face, hh, Bool.false_eq_true, if_false, via_pure, eval_pure, hf, h.ownSend,
      zip_unzip_map, if_pos (And.intro ho all)]
    rfl
  · refine h.moved O F hw₁ fl aft hI rfl rfl ?_
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.streams.congr rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl⟩ (fl.le.get _ _ h.dg) rfl (.inl rfl)
    simp [Ctx.planned, stepPlan, e, Proc.face, hh, ho, hf, h.ownSend, zip_unzip_map]
set_option maxHeartbeats 800000 in
/-- **One step of a process and of its shadow.** -/
theorem stepProc_sim (O : Ops X) (F : Facts X) {α' : Type} {w : St p L κ} {P : Place p L k α} {x : Proc p L k} (h : Spot X w P x)
    (sent' : Proc p L k → Deal.Count → List (List Fq)) (last' : List (List Fq)) {c' : Plan k Fq α'} (hc : Alike P.c c') (st : Step p) :
    X.Sim (stepProc (fun _ => True) P.n P.j P.node P.echo P.sent P.last P.c st x)
      (stepProc Role.Bad P.n P.j P.node P.echo sent' last' c' st x.face) w
      fun a b w' => a.1 = b.1 ∧ b.2 = a.2.face ∧ Outcome X w P st x a.2 a.1.1 w' := by
  by_cases hh : x.core.halted = true
  · simp only [stepProc]
    rw [if_pos hh, if_pos (show x.face.core.halted = true from hh)]
    exact h.still h.wire (.refl ..) (by simp [hh]) (by simp [hh])
  have hh : x.core.halted = false := by simpa using hh
  have idle (n1 : ¬ (st = .send ∧ (∃ v c', P.c = .sealed v c') ∧ x.core.halted = false))
      (n2 : st = .echo → (∃ c', P.c = .echo c') → x.core.halted = false → False) {a b : Code p L κ (Sent p × Proc p L k)} :
      X.Sim (if x.core.halted = true then a else pure (([], 0), x)) (if x.face.core.halted = true then b else pure (([], 0), x.face)) w
        (Both X w P st x) := by
    rw [if_neg (by simp [hh]), if_neg (show ¬ x.face.core.halted = true by simpa [Proc.face] using hh)]
    exact h.still h.wire (.refl ..) n1 n2
  generalize e : P.c = c at hc
  cases hc with
  | deal => cases st with | deal => exact case_deal O F h hh e | _ => exact idle (by simp [e]) (by simp [e])
  | take => cases st with | take => exact case_take O F h hh e | _ => exact idle (by simp [e]) (by simp [e])
  | «show» _ _ _ _ hv => cases st with | send => exact case_show O F h hh e | shown => exact case_shown O F h hh hv e | _ => exact idle (by simp [e]) (by simp [e])
  | echo => cases st with | echo => exact case_echo O F h hh e | pass => exact case_pass O F h hh e | _ => exact idle (by simp [e]) (by simp [e])
  | list _ _ _ _ hv => cases st with | send => exact case_list O F h hh e | lists => exact case_lists O F h hh hv e | _ => exact idle (by simp [e]) (by simp [e])
  | coin => cases st with | toss => exact case_toss O F h hh e | _ => exact idle (by simp [e]) (by simp [e])
  | sealed _ _ _ _ hv => cases st with | send => exact case_seal O F h hh e | sealed => exact case_sealed O F h hh hv e | _ => exact idle (by simp [e]) (by simp [e])
  | pass => cases st <;> exact idle (by simp [e]) (by simp [e])
  | stop => cases st <;> exact idle (by simp [e]) (by simp [e])
end Step
end GyreHelped.Links
