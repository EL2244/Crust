import Refine.MoulinMajorityFull.Proof.LocalRulesEnds
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

theorem ends_dec_host (L : Line) (h : Host) (ct : Bytes) (hL : L.past = [] ∧ L.host = some h ∧ L.stopped = false) :
    Ends X (call (Query.dec ct)) L (h.dec X ct) { L with made := L.made ++ [.dec (h.dec X ct)] } := by
  obtain ⟨h1, h2, h3⟩ := hL
  refine ends_dec ?_
  unfold Line.dec Line.onHost
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
def pairL (H : Here G) (y : Bytes) (h : Host) : (MoulinMajority.Field G × Party G) × Bytes → Bytes
  | ((_, j), ct) => xor64 (X.fn (.prf (List.ofFn (H.sent j).2) (label "pair")
      (encode ([H.l.task.part H.l.party, H.l.task.part j, y] ++
        (if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1])))))
    (X.fn (.prf (List.ofFn (h.dec X ct)) (label "pair")
      (encode ([H.l.task.part j, H.l.task.part H.l.party, y] ++
        (if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1])))))

def decLine (h : Host) (L : Line) (ys : List ((MoulinMajority.Field G × Party G) × Bytes)) : Line :=
  { L with made := L.made ++ ys.map fun z => .dec (h.dec X z.2) }

theorem ends_pairs (K : Kem) (H : Here G) (y : Bytes) (h : Host) :
    ∀ (ys : List ((MoulinMajority.Field G × Party G) × Bytes)) (L : Line), L.past = [] ∧ L.host = some h ∧ L.stopped = false →
      ((∀ z ∈ ys, K.ct z.2) → EndsP X (ys.mapM fun ((_, j), ct) => (do
        need (K.ct ct)
        let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
        let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c)
        let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c)
        pure (j, xor64 u v) : Prg (Party G × Bytes))) L (.ok (ys.map fun z => (z.1.2, pairL X H y h z))) (decLine X h L ys)) ∧
      (¬ (∀ z ∈ ys, K.ct z.2) → ∃ L', EndsP X (ys.mapM fun ((_, j), ct) => (do
        need (K.ct ct)
        let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
        let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c)
        let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c)
        pure (j, xor64 u v) : Prg (Party G × Bytes))) L (.error .fail) L')
  | [], L, _ => ⟨fun _ => by simpa [decLine] using endsP_pure (X := X) ([] : List (Party G × Bytes)) L, fun h => (h (by simp)).elim⟩
  | ⟨⟨fd, j⟩, ct⟩ :: zs, L, hL => by
    have ih := ends_pairs K H y h zs
    have hL₁ : ({ L with made := L.made ++ [.dec (h.dec X ct)] } : Line).past = [] ∧
        ({ L with made := L.made ++ [.dec (h.dec X ct)] } : Line).host = some h ∧
        ({ L with made := L.made ++ [.dec (h.dec X ct)] } : Line).stopped = false := hL
    have e : decLine X h L (⟨⟨fd, j⟩, ct⟩ :: zs) = decLine X h { L with made := L.made ++ [.dec (h.dec X ct)] } zs := by
      simp [decLine]
    have h1 : K.ct ct → EndsP X (do
        need (K.ct ct)
        let c := if H.l.task.number H.l.party < H.l.task.number j then [(H.sent j).1, ct] else [ct, (H.sent j).1]
        let u ← prfAt (List.ofFn (H.sent j).2) "pair" ([H.l.task.part H.l.party, H.l.task.part j, y] ++ c)
        let v ← prfAt (List.ofFn (← query (.dec ct))) "pair" ([H.l.task.part j, H.l.task.part H.l.party, y] ++ c)
        pure (j, xor64 u v) : Prg (Party G × Bytes)) L (.ok (j, pairL X H y h ((fd, j), ct)))
          { L with made := L.made ++ [.dec (h.dec X ct)] } := fun hc => by
      refine endsP_bind_ok (by have := endsP_need (X := X) (K.ct ct) .fail L; rwa [if_pos hc] at this) ?_
      refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
      refine endsP_bind_ok (endsP_query (ends_dec_host X L h ct hL)) ?_
      refine endsP_bind_ok (endsP_query (ends_fn _ _)) ?_
      exact endsP_pure _ _
    constructor
    · intro hall
      rw [List.mapM_cons, List.map_cons, e]
      exact endsP_bind_ok (h1 (hall _ List.mem_cons_self))
        (endsP_bind_ok ((ih _ hL₁).1 fun z hz => hall z (List.mem_cons_of_mem _ hz)) (endsP_pure _ _))
    · intro hn
      rw [List.mapM_cons]
      by_cases hc : K.ct ct
      · obtain ⟨L', hL'⟩ := (ih _ hL₁).2 (fun h' => hn fun z hz => by
          rcases List.mem_cons.1 hz with rfl | hz
          exacts [hc, h' z hz])
        exact ⟨L', endsP_bind_ok (h1 hc) (endsP_bind_err hL')⟩
      · refine ⟨L, endsP_bind_err (endsP_bind_err ?_)⟩
        have := endsP_need (X := X) (K.ct ct) .fail L; rwa [if_neg hc] at this

def taskPart (l : Link G) : Bytes :=
  if l.task.receivers = ∅ then l.parts.getD 3 [] else List.ofFn (X.fn (.hash (encode (label "task" :: l.parts))))
def keyedL (H : Here G) (x : Cut G) (h : Host) : Here G :=
  let keys (j : Party G) := ((x.ps.map fun z => (z.1.2, pairL X H (taskPart X H.l) h z)).lookup j).getD (H.keys j)
  let runs := (H.l.task.partners H.l.party).map fun j =>
    (j, (X.fn (.prf (keys j) (label "run") (encode (H.l.sid :: (H.l.ends j).map H.l.task.part)))).read 0 64)
  { H with keys := keys, runs := fun j => (runs.lookup j).getD [] }
theorem keyed_ends (K : Kem) (H : Here G) (x : Cut G) (h : Host) (L : Line)
    (hL : L.past = [] ∧ L.host = some h ∧ L.stopped = false) :
    ((∀ z ∈ x.ps, K.ct z.2) → EndsP X (H.keyed K x) L (.ok (keyedL X H x h)) (decLine X h L x.ps)) ∧
    (¬ (∀ z ∈ x.ps, K.ct z.2) → ∃ L', EndsP X (H.keyed K x) L (.error .fail) L') := by
  unfold Here.keyed keyedL
  dsimp only
  by_cases hn : H.l.task.receivers = ∅
  · have ht : taskPart X H.l = H.l.parts.getD 3 [] := if_pos hn
    rw [if_pos hn, ht]
    obtain ⟨hok, hno⟩ := ends_pairs X K H (H.l.parts.getD 3 []) h x.ps L hL
    constructor
    · intro hall
      refine endsP_bind_ok (endsP_pure _ _) ?_
      refine endsP_bind_ok (hok hall) ?_
      refine endsP_bind_ok (endsP_mapM_quiet _ _ _ _ fun j _ L' => endsP_map (endsP_query (ends_fn _ _)) _) ?_
      exact endsP_pure _ _
    · intro hn'
      obtain ⟨L', hL'⟩ := hno hn'
      exact ⟨L', endsP_bind_ok (endsP_pure _ _) (endsP_bind_err hL')⟩
  · have ht : taskPart X H.l = List.ofFn (X.fn (.hash (encode (label "task" :: H.l.parts)))) := if_neg hn
    rw [if_neg hn, ht]
    obtain ⟨hok, hno⟩ := ends_pairs X K H (List.ofFn (X.fn (.hash (encode (label "task" :: H.l.parts))))) h x.ps L hL
    have hy : EndsP X (hashAt "task" H.l.parts) L (.ok (List.ofFn (X.fn (.hash (encode (label "task" :: H.l.parts)))))) L :=
      endsP_map (endsP_query (ends_fn _ _)) _
    constructor
    · intro hall
      refine endsP_bind_ok hy ?_
      refine endsP_bind_ok (hok hall) ?_
      refine endsP_bind_ok (endsP_mapM_quiet _ _ _ _ fun j _ L' => endsP_map (endsP_query (ends_fn _ _)) _) ?_
      exact endsP_pure _ _
    · intro hn'
      obtain ⟨L', hL'⟩ := hno hn'
      exact ⟨L', endsP_bind_ok hy (endsP_bind_err hL')⟩
end Refine.MoulinMajorityFull
