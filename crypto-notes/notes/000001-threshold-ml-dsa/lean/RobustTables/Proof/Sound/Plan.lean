import RobustTables.Statement.Progress

/-! # Progress: the plan

The run is played with a record of the orders of the coordinator. Five tests on the end of this run name the lucky events. With fixed functions for all
oracles, each end at which no test holds is sound. Each test holds with a small chance. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
open scoped ENNReal
namespace Firm
variable {p : Profile} (X : Firm p)

/-! ## The coordinator, with the draw of (Z1) as one order -/
/-- One run of (Z1): the view, the position, the challenge, the signers, and the points under test. These are points of the response in the first run,
and points of places in the second one. -/
structure Check (p : Profile) where (v : View p) (i : Fin 16) (c : Chal) (S : Finset p.Party) (Z : p.Party → Vec 5 Fq) (second : Bool)
abbrev Deed := (Bytes ⊕ X.Order) ⊕ Check p
variable {X} in
abbrev Deed.Reply : X.Deed → Type := Two (Two (fun _ => Out) Order.Reply) fun _ => Salt × Vec 5 X.F
abbrev Office' := Prog X.Deed Deed.Reply
abbrev Work' := ExceptT (Event p) X.Office'
variable {X}
/-- Code with no run of (Z1). -/
def plain {α : Type} (x : X.Office α) : X.Office' α := lift (V := fun _ => Salt × Vec 5 X.F) x
def does' {α : Type} (x : X.Office' α) : X.Work' α := ExceptT.lift x
def works {α : Type} (x : X.Work α) : X.Work' α := ExceptT.mk (plain x.run)
/-- The test on the weights and the sums of a signer. -/
def Check.Ok (x : Check p) (χ : Vec 5 X.F) (j : p.Party) (y : Fin (p.T - p.f) → X.F) : Prop :=
  if x.second then y = laneSums χ (x.Z j) else ∑ s, X.emb (X.R.lanes.weight (X.R.ptsQ.x j) univ s) * y s = ∑ t, χ t * X.emb (x.Z j t)
/-- The part of a run of (Z1) after the bytes and the weights. -/
def laneRest (x : Check p) (k : p.Party → X.R.K) (s : Salt) (χ : Vec 5 X.F) : X.Office (Event p) := do
  let a : p.Party → Option (Fin (p.T - p.f) → X.F) ← order (.round x.S (.lanes x.v.list.coin x.i k s))
  let silent : Event p := { late := {j ∈ x.S | a j = none} }; let S := x.S \ silent.late; let y j := (a j).getD 0
  let e ← if ∀ t, Fits X.ptsF S (y · t) then pure {} else verdicts S fun j => .inr (.lanes x.v x.i x.c s (y j))
  pure ((silent.join e).join { named := {j ∈ S \ e.all | ¬ x.Ok χ j (y j)} })
def laneTest' (x : Check p) (k : p.Party → X.R.K) : X.Office' (Event p) := do
  let r : Salt × Vec 5 X.F ← own (A := Two (fun _ => Out) Order.Reply) (V := fun _ => Salt × Vec 5 X.F) x
  plain (laneRest x k r.1 r.2)
def rescue' (v : View p) (i : Fin 16) (c : Chal) (k : p.Party → X.R.K) (Z : p.Party → Vec 5 Fq) : X.Office' (Option (Event p × Vec 5 Fq)) := do
  let S := v.list.signers
  let e ← laneTest' ⟨v, i, c, S, Z, false⟩ k
  if e.all = ∅ then pure none else do
    let a : p.Party → Option (Vec 5 Fq) ← plain (order (.round (S \ e.all) (.places v.list.coin i k)))
    let e := e.join { late := {j ∈ S \ e.all | a j = none} }; let y j := (a j).getD 0
    let e' ← if ∀ t, Fits X.R.ptsQ (S \ e.all) (y · t) then pure {} else laneTest' ⟨v, i, c, S \ e.all, y, true⟩ k
    let e := e.join e'
    pure (some (e, fun t => ∑ s with s.val = t.val % (p.T - p.f), valueAt X.R.ptsQ (X.R.lanes.x s) (S \ e.all) (y · t)))
section
variable (k : Public) (sumOf : Name → Vec 5 Fq)
def release' (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) : List ℕ → X.Walk → X.Work' (X.Walk ⊕ Ending p)
  | [], W => pure (.inl W)
  | n :: rest, W => do
    let v := W.view; let S := v.list.signers; let i : Fin 16 := .ofNat 16 n
    let b : p.Party → (p.Party → X.R.K) × Vec 5 Fq ← works (does (each p.N fun j => order (.hash (.body v i j (W.chain j)))))
    let inner (j g : p.Party) := if g ∈ S then (m j).1.1.2.2.2 i g - (b j).1 g else 0
    let total (g : p.Party) := ∑ j ∈ S, inner j g
    let W := { W with opens := fun j => W.opens j + (0, 0, 0, 0, Pi.single i (inner j)), height := n + 1, last := W.chain }
    let no ← works (does (met v i (fun j => .seed false (total j)) fun j => (m j).2.2 i false))
    let yes ← works (does (met v i (fun j => .seed true (total j)) fun j => (m j).2.2 i true))
    if no = S then release' m rest { W with chain := fun j => ((W.chain j).1, (W.chain j).2.1, (W.chain j).2.2 ++ [total j]) }
    else if yes = S then do
      let lock : p.Party → Vec 5 Fq ← works (does (each p.N fun j => order (.hash (.lock v i j (total j)))))
      let Z j := (m j).1.2 i - (b j).2 - lock j
      let σ ← works (does (assembled k sumOf v n (Clerk.decode (R := X.R) ∅ S Z)))
      if ← works (does (accepts hashed 55 k.pk v.list.msg σ)) then do
        works (orders (.notice S (.show v.list.coin n total))); pure (.inr (.signed n W.chals.length σ))
      else match ← does' (rescue' v i (W.chals.getD n 0) total Z) with
        | none => pure (.inr (.missed n W.chals.length))
        | some (e, z) => do pure (.inr (.event e (some (n, ← works (does (assembled k sumOf v n z))))))
    else do
      works (dispute W)
      works (raise { named := if p.f < #yes then S \ yes else if p.f < #no then S \ no else ∅ })
      pure (.inr .stalled)
def rounds' (toss : Toss) : List ℕ → List Fp → X.Walk → X.Work' (Ending p)
  | [], _, _ => pure .refused
  | more :: plan, D, W => do
    let l := W.view.list; let S := l.signers; let masked := W.chals.length
    let picks ← works (does ((List.range' masked more).mapM fun i => (fun r => (i, firstAdmitted fun j => (r.2 j).2)) <$> candidates k l toss i))
    match picks.find? (·.2.isNone) with
    | some y => do works (dispute W); pure (.unpicked W.height y.1)
    | none => do
      let v : View p := ⟨l, toss, W.view.steps ++ [(D, more)]⟩
      let m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags ← works (round S (.step l.coin toss D more))
      let t (j : p.Party) : Terms X.R := (Label.step v).gather j fun _ => (m j).1.1
      let all : Terms X.R := ∑ j ∈ S, t j
      let W := { W with
        view := v, chals := W.chals ++ picks.filterMap (·.2), opens := fun j => W.opens j + spread (.step v) ((t j).1, (t j).2.1, (t j).2.2.1, 0)
        chain := fun j => (if sent v = 0 then all.1 j else (W.chain j).1,
          if sent v < done v ∧ j ∈ keepers S then (W.chain j).2.1 ++ [all.2.2.1 j] else (W.chain j).2.1, (W.chain j).2.2) }
      let fit ← if sent v < done v then works (does (met v (.ofNat 16 (sent v)) (fun j => .chain (W.chain j)) fun j => (m j).2.1)) else pure S
      if fit = S then
        match ← release' k sumOf m (List.range' (sent v) (done v - sent v)) W with
        | .inl W => rounds' toss plan ((List.range' masked more).map fun i => all.2.1 (.ofNat 16 i)) W
        | .inr e => pure e
      else do works (dispute W); works (raise { named := S \ fit }); pure .stalled
def serve' (l : Listing p) (plan : List ℕ) : X.Office' (Ending p) := do
  let r ← ExceptT.run do
    let m : p.Party → X.R.K × X.R.K ← works (round l.signers (.list l))
    let W : X.Walk := { view := { list := l }, opens := fun j => (m j, 0) }; let κ := ∑ j ∈ l.signers, m j
    if κ ∈ Set.range X.R.enc then rounds' k sumOf (invFun X.R.enc κ) (plan ++ [0]) [] W else do works (dispute W); pure .stalled
  plain (order (.notice l.signers (.close l.coin)))
  pure (match r with | .ok e => e | .error e => .event e none)
end
def session' (k : Public) (Q : ℕ) (next : Books p → Turn p) : ℕ → Books p → X.Office' (Books p)
  | 0, B => pure B
  | n + 1, B => do
    let B ← if B.Admits X Q (next B) then match next B with
        | .batch b size => B.afterBatch X b <$> plain (prepare k.1.2 b size).run
        | .list l plan => B.afterList l <$> serve' k B.sum l plan
        | .rest => pure B
      else pure B
    session' k Q next n B
def coordinator' (X : Firm p) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : X.Office' (Books p) := do
  let k : Option Public ← plain (order .key)
  k.elim (pure {}) fun k => session' k Q next n {}

/-! ## The record -/
variable (X) in
/-- The orders, and the runs of (Z1) with their bytes and the items that were made by then, the newest first. -/
abbrev Log := List ((Bytes ⊕ X.Order) ⊕ Check p × Salt × Set Item)
variable (C : Finset p.Party) (Z : X.Cheats)
/-- The network, which draws the bytes of (Z1) and keeps the record. -/
def noting : (x : X.Deed) → X.Net Z.σ × X.Log → X.Player (x.Reply × X.Net Z.σ × X.Log)
  | .inl z, (N, L) => (fun r => (r.1, r.2, .inl z :: L)) <$> network C Z z N
  | .inr x, (N, L) => do let s ← sample (unif Salt); (fun χ => ((s, χ), N, .inr (x, s, N.fixed) :: L)) <$> play (.late (.ask (.lanes x.v x.i s)))
def noted (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : X.Player (Books p × X.Net Z.σ × X.Log) :=
  (coordinator' X Q next n).serve (noting C Z) ({ own := Z.start }, [])

/-! ## The lucky events -/
variable (C' : Finset p.Party) (key : Key)
/-- The public values, from the points that were named ahead. -/
def Front.desk (F : X.Front) (key : Key) : Desk X.R := { book := { key := some key.pub }, named := F.names }
/-- The view masks positions of its list alone. -/
def Proper (v : View p) : Prop := (v.steps.map (·.2)).sum ≤ v.list.positions.length
/-- Some entry of a list meets a test. -/
def anyOf {β : Type} (l : List β) (t : β → X.Whole Prop) : X.Whole Prop := (fun r : List Prop => ∃ x ∈ r, x) <$> l.mapM t
/-- The key of the same kind that `j` holds. -/
def Keyed.right (σ : Setting X.R) (s : Secrets X.R) (v : View p) (i : Fin 16) (j : p.Party) : X.Keyed → X.Keyed
  | .chain _ => .chain (σ.chain C' v s i j)
  | .seed b _ => .seed b (if b then (σ.kit v i).accept C' (s.2 i) j else ((σ.kit v i).seeds C' (s.2 i) j).1)
/-- A false key has the tag of the true one. -/
def tagLuck (L : X.Log) (s : X.State) : X.Whole Prop := anyOf L fun
  | .inl (.inr (.late (.tag v i j k))) => lift do
    let k' := k.right C' ((s.1.desk key).setting []) (← secrets v) v i j
    pure ((Proper v ∧ i.val < v.list.positions.length) ∧ k ≠ k' ∧ (← asked (.tag v i j k) : Tag) = (← asked (.tag v i j k') : Tag))
  | _ => pure False
/-- A true key of a party outside `C⁺` was tested, though it must be shut. -/
def keyLuck (L : X.Log) (s : X.State) : X.Whole Prop := anyOf L fun
  | .inl (.inr (.late (.tag v i j k))) => let W := s.2.1; lift do
    pure ((j ∉ C' ∧ k.Right C' (W.desk.setting []) (← secrets v) v i j) ∧ v ∈ W.desk.book.called j ∧ v.steps ≠ [] ∧ Released v i ∧
      ¬ Shows C key s.2.2 v (((W.seen j v.list.coin).map (·.chals)).getD []) W.desk.book i j k)
  | _ => pure False
/-- The errors of a dispute: the sums of the true terms less those of the open elements. -/
def errors (F : X.Front) (V : Vault p) (t : Secrets X.R) (d : X.Dispute) : X.Opens :=
  below d.height (∑ j ∈ d.view.list.signers, (terms C' (F.desk key) (values key V) t d.view d.chals j - d.dl j))
/-- The errors of a dispute are not zero, and their sums under the weights are. -/
def rowLuck (L : X.Log) (s : X.State) : X.Whole Prop := anyOf L fun
  | .inl (.inr (.account S c)) => anyOf (S \ C).toList fun j => match c j with
    | .inr (.row d _ _) => lift do
      let e := errors C' key s.1 s.2.2 (← secrets d.view) d
      pure (Proper d.view ∧ e ≠ 0 ∧ dot (← asked (.weights d) : X.Weights) e = 0)
    | _ => pure False
  | _ => pure False
/-- The true points in a run of (Z1). -/
def Check.truth (x : Check p) (F : X.Front) (V : Vault p) (j : p.Party) : Vec 5 Fq := let a := (position x.v x.i).attempt
  if x.second then placesAt C' key (F.desk key) V x.v x.i x.c j
  else response C' (F.at' none) (F.at' (some (.attempt a))) (modq key.2.1) (V.nonces a).mask x.c j
/-- False points of a cheater have the sums of the true ones. -/
def laneLuck (L : X.Log) (s : X.State) : X.Whole Prop := anyOf L fun
  | .inr (x, t, made) => lift do
    let χ : Vec 5 X.F ← asked (.lanes x.v x.i t)
    pure ((∀ y ∈ .coin x.v.list.coin :: x.v.list.items, y ∈ made) ∧ x.i.val < x.v.list.positions.length ∧ ∃ j ∈ x.S ∩ C, let y := x.truth C' key s.1 s.2.2 j
      x.Z j ≠ y ∧ if x.second then laneSums χ (x.Z j) = laneSums χ y else ∑ t, χ t * X.emb (x.Z j t) = ∑ t, χ t * X.emb (y t))
  | _ => pure False
/-- Two different leaves or roots of one cheater, at one place, have one value. -/
def Clash : (z : X.Early) → z.Val → (z' : X.Early) → z'.Val → Prop
  | .leaf a j s m, d, .leaf a' j' s' m', d' => j ∈ C ∧ a = a' ∧ j = j' ∧ (s, m) ≠ (s', m') ∧ d = d'
  | .root b j l, d, .root b' j' l', d' => j ∈ C ∧ b = b' ∧ j = j' ∧ l ≠ l' ∧ d = d'
  | _, _, _, _ => False
/-- A leaf or a root that the coordinator forms has the value of another one that the cheaters have called. -/
def leafLuck (L : X.Log) (T : X.Asked) : X.Whole Prop := anyOf L fun
  | .inl (.inr (.early z)) => (fun y => ∃ z', ∃ y' ∈ T z', Clash C z y z' y') <$> early z
  | _ => pure False
/-- The five tests. -/
def lucky {σ : Type} (r : (Books p × X.Net σ × X.Log) × X.State) : Fin 5 → X.Whole Prop :=
  ![tagLuck C' key r.1.2.2 r.2, keyLuck C C' key r.1.2.2 r.2, rowLuck C C' key r.1.2.2 r.2, laneLuck C C' key r.1.2.2 r.2, leafLuck C r.1.2.2 r.1.2.1.asked]
/-- The chance of a test. -/
def chance (Q : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair) (next : Books p → Turn p) (n : ℕ) (i : Fin 5) : ℝ≥0∞ :=
  fixed (V := fun _ => Out) H (closed ν do lucky C C' key (← played C C' Q key (noted C Z Q next n)) i) True
variable (X) in
/-- Fixed functions for all oracles. -/
abbrev Fixed := (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) → Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val z
/-- The key and all items of the list are named. -/
def Front.Set (F : X.Front) (l : Listing p) : Prop := F.names none ≠ none ∧ ∀ y ∈ .coin l.coin :: l.items, F.names (some y) ≠ none
/-- A call for a tag or for the weights of a dispute comes after the items of its view are named. -/
def Front.InTime (F : X.Front) : Bytes ⊕ X.Move → Prop
  | .inr (.late (.ask (.tag v ..))) => F.Set v.list | .inr (.late (.ask (.weights d))) | .inr (.late (.judge _ (.row d ..))) => F.Set d.view.list | _ => True
/-- A run with a flag that holds while all calls came in time. -/
def timed {α : Type} (Q : ℕ) (A : X.Player α) : X.Whole (α × X.State × Prop) :=
  A.serve (fun x s => (fun r => (r.1, r.2, s.2 ∧ s.1.1.InTime x)) <$> (match x with
    | .inl z => (·, s.1) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x => move C C' Q key x s.1 :
      X.Whole (Two (fun _ => Out) Move.Reply x × X.State))) (({}, {}, {}), True)
end Firm
open Firm
namespace Sound

/-- Without the record the player is that of the claim, and the counts of calls stay. -/
def Copy : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (next : Books p → Turn p) (n : ℕ),
  (fun r => (r.1, r.2.1)) <$> noted C Z Q next n = together C Z Q next n ∧
  ∀ h h' m, (together C Z Q next n).Calls h h' m → (noted C Z Q next n).Calls h h' m
/-- With fixed functions, each end with no lucky event is sound. -/
def Steady : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (g : X.Fixed) (key : Key)
  (next : Books p → Turn p) (n : ℕ), X.Fine C C' ε → ∀ r ∈ (fixed g (played C C' Q key (noted C Z Q next n))).support,
    (∀ i, False ∈ (fixed g (lucky C C' key r i)).support) →
    ∀ m ∈ (fixed g (honestly C' key r.2.1 r.2.2.2 (r.1.1.given.map (·.attempt)))).support,
      Sound C next (fun x => g (.inl (.inl (.inl x)))) key r.1.1 r.1.2.1 r.2 m
/-- All calls come in time. -/
def Timely : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (g : X.Fixed) (key : Key)
  (next : Books p → Turn p) (n : ℕ), X.Fine C C' ε → ∀ r ∈ (fixed g (timed C C' key Q (noted C Z Q next n))).support, r.2.2
/-- On each path a list has at most two runs of (Z1). -/
def Twice : Prop := ∀ (p : Profile) (X : Firm p) (C : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (next : Books p → Turn p) (n : ℕ), X.Ok ε →
  Leaves (fun r => ∀ c : Name, (r.2.2.countP fun | .inr y => decide (y.1.v.list.coin = c) | _ => false) ≤ 2) (noted C Z Q next n)
/-- The bound on test number `i`. -/
def Rare (i : Fin 5) (b : (p : Profile) → Firm p → ℝ → ℕ → ℕ → ℝ) : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ)
  (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (noted C Z Q next n).Calls h h' m →
  chance C Z C' key Q H ν next n i ≤ .ofReal (b p X ε h' m)
def RareTag : Prop := Rare 0 fun _ _ _ h' m => (h' + 17 * m) * bits 127
def RareKey : Prop := Rare 1 fun _ _ ε h' m => (6 * h' + 34 * m) * ε
def RareRow : Prop := Rare 2 fun _ _ ε h' m => (h' + m) * ε
def RareLane : Prop := Rare 3 fun p X ε h' m => 2 * (h' + m) * ε + p.f * h' / Fintype.card X.F
def RareLeaf : Prop := Rare 4 fun _ _ _ h' _ => (h' + 1) ^ 2 * bits 511
/-- An end is sound but for the five tests. -/
def Union : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n : ℕ), X.Fine C C' ε →
  (ends C Z C' Q H ν key next n).toOuterMeasure {r | ¬ Firm.Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2} ≤ ∑ i, chance C Z C' key Q H ν next n i
/-- The parts give the claim. -/
def Join : Prop := Copy → Union → RareTag → RareKey → RareRow → RareLane → RareLeaf → Progress

end Sound
end RobustTables
