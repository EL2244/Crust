import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
import Rust.MoulinMajorityFull.Models.Types
import MoulinMajority.Proof.LinkStepReads
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def arcStream (H : Here G) (o i j : Party G) (u : Use) (h : Bool) : Option MoulinMajority.Stream :=
  if u = .online then some (X.prfOf (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)]))
  else if o ∈ H.l.task.partners H.l.party then (H.l.streamId i j u h).input.map fun y => X.gOf y.1 (H.runs o :: y.2)
  else none
def arcAt (H : Here G) (o i j : Party G) : PairStreams := fun u n =>
  ((((arcStream H o i j u false).elim 0 (drawnOf false)) n : Fp), (((arcStream H o i j u true).elim 0 (drawnOf true)) n : Fq))

theorem arc_one_ends (H : Here G) (o i j : Party G) (u : Use) (h : Bool) (l : Line) :
    EndsP X.toTables (if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
        | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2)
        | none => pure 0
      else pure 0) l (.ok ((arcStream H o i j u h).elim 0 (drawnOf h))) l := by
  unfold arcStream
  by_cases hu : u = .online
  · simp only [hu, if_true, Option.elim_some]
    exact endsP_map (endsP_query (ends_fn _ l)) _
  · simp only [hu, if_false]
    by_cases ho : o ∈ H.l.task.partners H.l.party
    · simp only [ho, if_true]
      rcases hy : (H.l.streamId i j u h).input with _ | y
      · exact endsP_pure _ _
      · simp only [Option.map_some, Option.elim_some]
        exact endsP_map (endsP_query (ends_fn _ l)) _
    · simp only [ho, if_false, Option.elim_none]
      exact endsP_pure _ _

theorem arc_ends (H : Here G) (o i j : Party G) (l : Line) : EndsP X.toTables (H.arc o i j) l (.ok (arcAt H o i j)) l := by
  have hm := endsP_mapM_quiet (X := X.toTables)
    (fun u => (fun x y n => ((x n : Fp), (y n : Fq))) <$> (if u = .online then drawnOf false <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus false)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u false).input with
        | some y => drawnOf false <$> gAt y.1 (H.runs o :: y.2)
        | none => pure 0
      else pure 0) <*> (if u = .online then drawnOf true <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus true)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u true).input with
        | some y => drawnOf true <$> gAt y.1 (H.runs o :: y.2)
        | none => pure 0
      else pure 0))
    (fun u n => ((((arcStream H o i j u false).elim 0 (drawnOf false)) n : Fp), (((arcStream H o i j u true).elim 0 (drawnOf true)) n : Fq)))
    uses l (fun u _ l => endsP_seq (endsP_map (arc_one_ends H o i j u false l) _) (arc_one_ends H o i j u true l))
  have hv : (fun u => (uses.map fun u n => ((((arcStream H o i j u false).elim 0 (drawnOf false)) n : Fp),
      (((arcStream H o i j u true).elim 0 (drawnOf true)) n : Fq))).getD (uses.idxOf u) 0) = arcAt H o i j := by
    funext u
    have hu : u ∈ (uses : List Use) := by simp [uses]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hu), List.getElem_map,
      List.getElem_idxOf]
    rfl
  unfold Here.arc
  rw [← hv]
  exact endsP_bind_ok hm (endsP_pure _ _)
omit X in
theorem le_two_mod (n : ℕ) : le 2 (n % 2 ^ 16) = le 2 n := by
  unfold le
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  apply Fin.ext
  simp only [Fin.val_ofNat]
  interval_cases i <;> omega

theorem arcStream_dealt (H : Here G) (o i j : Party G) (b h : Bool) (ho : o ∈ H.l.task.partners H.l.party) (u : Use) (w : String)
    (hu : (u = .point b ∧ w = "point") ∨ (u = .deal b ∧ w = "deal")) :
    arcStream H o i j u h = some (X.gOf w (H.runs o :: le 2 (H.l.task.number i) :: le 2 (H.l.task.number j) ::
      [text (if b then "kept" else "plain"), le 8 (modulus h)])) := by
  have hl : u ≠ .online := by rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  unfold arcStream
  simp only [hl, if_false, ho, if_true, Link.streamId, StreamId.input]
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Option.map_some, List.cons_append, List.nil_append, Fin.val_ofNat, le_two_mod]

def dealStream (t : MoulinMajority.Task G) (runs : Party G → Bytes) (me : Party G) (w : String) (i j : Party G) (more : List Bytes) : MoulinMajority.Stream :=
  X.gOf w (runs (if i = me then j else i) :: le 2 (t.number i) :: le 2 (t.number j) :: more)

def DealArcs (H : Here G) (b : Bool) : Prop := ∀ j ∈ H.l.task.partners H.l.party, ∀ u ∈ [Use.point b, Use.deal b],
  ∀ n : Fin (2 ^ 21), let w := if u = .point b then "point" else "deal"
  (H.own.streams j).1 u n = (((dealStream H.l.task H.runs H.l.party w H.l.party j [text (if b then "kept" else "plain"), le 8 (modulus false)]).draw Moulin.P n : Fp),
      ((dealStream H.l.task H.runs H.l.party w H.l.party j [text (if b then "kept" else "plain"), le 8 (modulus true)]).draw q n : Fq)) ∧
  (H.own.streams j).2 u n = (((dealStream H.l.task H.runs H.l.party w j H.l.party [text (if b then "kept" else "plain"), le 8 (modulus false)]).draw Moulin.P n : Fp),
      ((dealStream H.l.task H.runs H.l.party w j H.l.party [text (if b then "kept" else "plain"), le 8 (modulus true)]).draw q n : Fq))

def NamedArcs (H : Here G) : Prop :=
  ∀ j ∈ H.l.task.partners H.l.party, H.streams j = some (arcAt H j H.l.party j, arcAt H j j H.l.party)

theorem dealArcs_of {H : Here G} (hN : NamedArcs H) (b : Bool) : DealArcs H b := by
  intro j hj u hu n
  dsimp only
  have hw : (u = .point b ∧ (if u = .point b then "point" else "deal") = "point") ∨
      (u = .deal b ∧ (if u = .point b then "point" else "deal") = "deal") := by
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact Or.inl ⟨rfl, if_pos rfl⟩
    · rcases List.mem_cons.1 hu' with rfl | hu''
      · exact Or.inr ⟨rfl, if_neg Use.noConfusion⟩
      · exact absurd hu'' List.not_mem_nil
  have ha : (H.own.streams j) = (arcAt H j H.l.party j, arcAt H j j H.l.party) := by
    show (H.streams j).getD 0 = _
    rw [hN j hj]; rfl
  have r1 : ∀ w m, dealStream H.l.task H.runs H.l.party w H.l.party j m =
      X.gOf w (H.runs j :: le 2 (H.l.task.number H.l.party) :: le 2 (H.l.task.number j) :: m) := by
    intro w m; unfold dealStream; rw [if_pos rfl]
  have r2 : ∀ w m, dealStream H.l.task H.runs H.l.party w j H.l.party m =
      X.gOf w (H.runs j :: le 2 (H.l.task.number j) :: le 2 (H.l.task.number H.l.party) :: m) := by
    intro w m; unfold dealStream
    by_cases hjs : j = H.l.party
    · rw [if_pos hjs, hjs]
    · rw [if_neg hjs]
  rw [ha, r1, r1, r2, r2]
  dsimp only
  unfold arcAt
  rw [arcStream_dealt H j H.l.party j b false hj u _ hw, arcStream_dealt H j H.l.party j b true hj u _ hw,
    arcStream_dealt H j j H.l.party b false hj u _ hw, arcStream_dealt H j j H.l.party b true hj u _ hw]
  rw [Option.elim_some, Option.elim_some, Option.elim_some, Option.elim_some]
  unfold drawnOf
  rw [show modulus false = Moulin.P from rfl, show modulus true = q from rfl]
  exact ⟨rfl, rfl⟩

theorem namedArcs_keep {H H' : Here G} (hN : NamedArcs H) (hn : H'.streams = H.streams) (hk : H'.keys = H.keys)
    (hr : H'.runs = H.runs) (hrid : H'.l.sid = H.l.sid) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) : NamedArcs H' := by
  have e : ∀ o i j', arcAt H' o i j' = arcAt H o i j' := by
    intro o i j'; unfold arcAt arcStream Link.streamId; rw [hk, hr, hrid, ht, hs]
  intro j hj
  rw [ht, hs] at hj
  rw [hn, hN j hj, e, e, hs]

theorem arcAt_congr {H H' : Here G} (hk : H'.keys = H.keys) (hr : H'.runs = H.runs) (hrid : H'.l.sid = H.l.sid)
    (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) (o i j : Party G) : arcAt H' o i j = arcAt H o i j := by
  unfold arcAt arcStream Link.streamId; rw [hk, hr, hrid, ht, hs]

omit X in
theorem lookup_graph {α β : Type} [DecidableEq α] (f : α → β) : ∀ (xs : List α) (a : α), a ∈ xs →
    (xs.map fun b => (b, f b)).lookup a = some (f a)
  | [], _, h => absurd h List.not_mem_nil
  | b :: xs, a, h => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : a = b
    · subst e; simp
    · have : (a == b) = false := by simpa using e
      rw [this]
      exact lookup_graph f xs a ((List.mem_cons.1 h).resolve_left e)

def tailRest (y : Landing G) (H : Here G) : Run G (Broadcast G × (Party G → Vals)) := do
  let n := y.n; let x := y.x; let r := y.r
  let l := H.l; let t := l.task
  let named ← lift (if n = 0 then ((t.partyList ++ t.receiverList).erase l.party).mapM fun j =>
      (fun x y => (j, x, y)) <$> H.arc j l.party j <*> H.arc j j l.party else pure [])
  let d ← lift (if n = 1 then H.seeds.zipIdx.mapM fun (y, c) =>
      (fun v => ditherOf t.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y :: l.dither c ++ [le 2 j]) else pure [])
  let nm : Party G → Option (PairStreams × PairStreams) := if n = 0 then fun j => named.lookup j else H.streams
  let hd : Bool → Party G → Vals := t.receives n H.received (l.received x)
  let dt : ℕ → Pair := if n = 1 then fun c => d.getD c 0 else H.dither
  let wd ← lift (if n = 22 ∧ t matches .keygen _ then do
      let some u ← query (.fresh 3) | halt .source
      let key := u.read 0 64
      let sound ← query (.filled (decide (key.take 32 = List.replicate 32 0 ∨ key.drop 32 = List.replicate 32 0)))
      if sound then (fun v => wideOf v) <$> each 4 fun j => gAt "draw" [key, text "wide", le 2 j] else halt .source
    else pure H.wide)
  let tk : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1
  set ({ H with l := { l with taken := tk }, streams := nm, received := hd, dither := dt, wide := wd, past := r :: H.past } : Here G)
  pure (r, y.lst)

omit X in
theorem takeTail_rest (K : Kem) (y : Landing G) : Here.takeTail K y = (do
    let H ← get
    let H ← lift (if y.n = 0 ∧ H.bare = false then H.keyed K y.x else pure H)
    tailRest y H) := rfl

def firstState (y : Landing G) (H : Here G) : Here G :=
  let tk : ℕ := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z => (List.range H.l.live).countP fun n => (z 0 n).1 = 1
  let L := ((H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party).map fun j => (j, arcAt H j H.l.party j, arcAt H j j H.l.party)
  let nm : Party G → Option (PairStreams × PairStreams) := if y.n = 0 then fun j => L.lookup j else H.streams
  let hd : Bool → Party G → Vals := H.l.task.receives y.n H.received (H.l.received y.x)
  let dt : ℕ → Pair := if y.n = 1 then fun c => ([] : List Pair).getD c 0 else H.dither
  ({ H with l := { H.l with taken := tk }, streams := nm, received := hd, dither := dt, wide := H.wide, past := y.r :: H.past } : Here G)

theorem tailRest_first (y : Landing G) (H S : Here G) (h0 : y.n = 0) (l : Line) :
    EndsR X.toTables (tailRest y H) S l (.ok ((y.r, y.lst), firstState y H)) l := by
  unfold tailRest
  refine endsR_bind_ok (endsR_lift (endsP_ite (fun _ => endsP_mapM_quiet _
    (fun j => (j, arcAt H j H.l.party j, arcAt H j j H.l.party)) _ l
    (fun j _ l => endsP_seq (endsP_map (arc_ends H j H.l.party j l) _) (arc_ends H j j H.l.party l))) (fun h => absurd h0 h))) ?_
  refine endsR_bind_ok (endsR_lift (endsP_ite (fun h => absurd h (by omega)) (fun _ => endsP_pure _ _))) ?_
  refine endsR_bind_ok (endsR_lift (endsP_ite (fun h => absurd h.1 (by omega)) (fun _ => endsP_pure _ _))) ?_
  exact endsR_bind_ok (endsR_set _ _ l) (endsR_pure _ _ l)

theorem named_first (K : Kem) (y : Landing G) (H : Here G) (h0 : y.n = 0) (l l' : Line) (v : Broadcast G × (Party G → Vals))
    (H' : Here G) (he : exec X.toTables ((Here.takeTail K y).run H).run l = (.ok (.ok (v, H')), l')) : NamedArcs H' := by
  rw [takeTail_rest] at he
  change exec X.toTables (Run.prog (get >>= fun H => (lift (if y.n = 0 ∧ H.bare = false then H.keyed K y.x else pure H) >>=
    fun H => tailRest y H)) H) l = _ at he
  rw [exec_run_bind, (endsR_get (X := X.toTables) H l).1] at he
  dsimp only at he
  rw [exec_run_bind] at he
  rcases hk : exec X.toTables (Run.prog (lift (if y.n = 0 ∧ H.bare = false then H.keyed K y.x else pure H)) H) l with
    ⟨(e | ⟨H1, H2⟩) | _ | _, l1⟩ <;> rw [hk] at he <;> dsimp only at he
  · simp at he
  · rw [(tailRest_first y H1 H2 h0 l1).1] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨-, rfl⟩, -⟩ := he
    intro j hj
    have hj' : j ∈ (H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party := Linking.Step.partners_sub hj
    rw [arcAt_congr (H := H1) (H' := firstState y H1) rfl rfl rfl rfl rfl]
    show (if y.n = 0 then _ else H1.streams) j = some (arcAt H1 j H1.l.party j, arcAt H1 j j H1.l.party)
    rw [if_pos h0]
    exact lookup_graph (fun j => (arcAt H1 j H1.l.party j, arcAt H1 j j H1.l.party)) _ j hj'
  · simp at he
  · simp at he
end Refine.MoulinMajorityFull
