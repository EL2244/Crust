import Refine.MoulinMajorityFull.Proof.JoinMsgForm
import Refine.MoulinMajorityFull.Proof.JoinTakeKeyL
import Refine.MoulinMajorityFull.Proof.JoinTakePre
import Refine.MoulinMajorityFull.Proof.JoinTakeRun
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Msg
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def gotW : List ((MoulinMajority.Field G × Party G) × Bytes) → ℕ → List (Party G × ℕ)
  | [], _ => []
  | y :: ys, n => (y.1.2, n) :: gotW ys (n + 1)

def k1Parts (l : Link G) (j : Party G) (ct : Bytes) : List Bytes :=
  if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
def pairW (l : Link G) (y : Bytes) (kems : List Bytes) (r : KemState G) : (MoulinMajority.Field G × Party G) × Bytes → Bytes
  | ((_, j), ct) => xor64 (X.fn (.prf (kems.getD (l.sent j).2 []) (label "pair")
      (encode ([l.task.part l.party, l.task.part j, y] ++ k1Parts l j ct))))
    (X.fn (.prf (List.ofFn (k.K.dec (k.K.gen (r.1 (k.host l.party))).2 ct)) (label "pair")
      (encode ([l.task.part j, l.task.part l.party, y] ++ k1Parts l j ct))))

theorem runW_pairStep (l : Link G) (y : Bytes) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (fd : MoulinMajority.Field G) (j : Party G) (ct : Bytes) :
    runW k X ch (do
        need' (k.K.ct ct)
        let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
        (j, ·) <$> MoulinMajority.down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
          ([l.task.part j, l.task.part l.party, y] ++ c))) : W G (Party G × ℕ)) w b f =
      if k.K.ct ct then ((some (j, b.2.1.pairs.length), w),
        (b.1, { b.2.1 with pairs := b.2.1.pairs ++ [pairW k X l y b.2.1.kems b.2.2 ((fd, j), ct)] }, b.2.2), f)
      else ((none, w), b, f) := by
  rw [runW_bind, runW_need]
  by_cases hc : k.K.ct ct
  · simp only [hc, ↓reduceIte]
    rw [runW_map]
    erw [runW_sec, safeAt_pair]
    rfl
  · simp only [hc, ↓reduceIte]

theorem runW_pairs (l : Link G) (y : Bytes) (w : Wires G) (f : Feed) :
    ∀ (ys : List ((MoulinMajority.Field G × Party G) × Bytes)) (b : GameState G × Safe G × KemState G),
      ((∀ z ∈ ys, k.K.ct z.2) → runW k X ch (ys.mapM fun ((_, j), ct) => (do
        need' (k.K.ct ct)
        let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
        (j, ·) <$> MoulinMajority.down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
          ([l.task.part j, l.task.part l.party, y] ++ c))) : W G (Party G × ℕ))) w b f =
        ((some (gotW ys b.2.1.pairs.length), w),
          (b.1, { b.2.1 with pairs := b.2.1.pairs ++ ys.map (pairW k X l y b.2.1.kems b.2.2) }, b.2.2), f)) ∧
      (¬ (∀ z ∈ ys, k.K.ct z.2) → ∃ more, runW k X ch (ys.mapM fun ((_, j), ct) => (do
        need' (k.K.ct ct)
        let c := if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
        (j, ·) <$> MoulinMajority.down (.sec (.pair (k.host l.party) ct (l.sent j).2 ([l.task.part l.party, l.task.part j, y] ++ c)
          ([l.task.part j, l.task.part l.party, y] ++ c))) : W G (Party G × ℕ))) w b f =
        ((none, w), (b.1, { b.2.1 with pairs := b.2.1.pairs ++ more }, b.2.2), f))
  | [], b => ⟨fun _ => by simp only [List.mapM_nil, List.map_nil, List.append_nil]; rfl, fun h => (h (by simp)).elim⟩
  | ⟨⟨fd, j⟩, ct⟩ :: zs, b => by
    have ih := runW_pairs l y w f zs
    constructor
    · intro hall
      rw [List.mapM_cons, runW_bind]; dsimp only
      rw [runW_pairStep k X ch l y w b f fd j ct, if_pos (hall _ List.mem_cons_self)]; dsimp only
      rw [runW_bind, (ih _).1 fun z hz => hall z (List.mem_cons_of_mem _ hz)]
      simp only [List.map_cons, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
      rfl
    · intro hn
      rw [List.mapM_cons, runW_bind]; dsimp only
      rw [runW_pairStep k X ch l y w b f fd j ct]
      by_cases hc : k.K.ct ct
      · rw [if_pos hc]; dsimp only
        rw [runW_bind]
        obtain ⟨more, hm⟩ := (ih (b.1, { b.2.1 with pairs := b.2.1.pairs ++ [pairW k X l y b.2.1.kems b.2.2 ((fd, j), ct)] }, b.2.2)).2
          (fun h => hn fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            exacts [hc, h z hz])
        refine ⟨[pairW k X l y b.2.1.kems b.2.2 ((fd, j), ct)] ++ more, ?_⟩
        rw [hm]; simp only [List.append_assoc]
      · rw [if_neg hc]
        exact ⟨[], by simp only [List.append_nil]⟩

def gotI : List (Party G) → ℕ → List (Party G × ℕ)
  | [], _ => []
  | j :: js, n => (j, n) :: gotI js (n + 1)
theorem runW_runs (kf : Party G → ℕ) (p : Party G → List Bytes) (w : Wires G) (f : Feed) :
    ∀ (js : List (Party G)) (b : GameState G × Safe G × KemState G),
      runW k X ch (js.mapM fun j => ((j, ·) <$> MoulinMajority.down (.sec (.run (kf j) (p j))) : W G (Party G × ℕ))) w b f =
        ((some (gotI js b.2.1.names.length), w), (b.1, { b.2.1 with names := (b.2.1.names ++
          js.map (fun j => (X.fn (.prf (b.2.1.pairs.getD (kf j) []) (label "run") (encode (p j)))).read 0 64)) }, b.2.2), f)
  | [], b => by simp only [List.mapM_nil, List.map_nil, List.append_nil]; rfl
  | j :: js, b => by
    rw [List.mapM_cons, runW_bind, runW_map]
    erw [runW_sec, safeAt_run]
    dsimp only
    rw [runW_bind, runW_runs kf p w f js]
    simp only [List.map_cons, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    rfl

def safeK (l : Link G) (x : Cut G) (s : Safe G) (r : KemState G) : Safe G :=
  let pairs := s.pairs ++ x.ps.map (pairW k X l (taskPart X l) s.kems r)
  let keys (j : Party G) := ((gotW x.ps s.pairs.length).lookup j).getD (l.keys j)
  { s with pairs := pairs, names := (s.names ++ (l.task.partners l.party).map fun j =>
      (X.fn (.prf (pairs.getD (keys j) []) (label "run") (encode (l.sid :: (l.ends j).map l.task.part)))).read 0 64) }
def linkK (l : Link G) (x : Cut G) (w : Wires G) (s : Safe G) : Link G :=
  let keys (j : Party G) : ℕ := ((gotW x.ps s.pairs.length).lookup j).getD (l.keys j)
  let runs (j : Party G) : ℕ := ((gotI (l.task.partners l.party) s.names.length).lookup j).getD 0
  let apart : List (Party G) :=
    (x.ps.filter fun y => ¬ ∃ b ∈ x.peerLink w y.1.2, b.parts = l.parts ∧ (b.sent l.party).1 = y.2).map (·.1.2)
  { l with keys := keys, runs := runs, apart := apart }
theorem runW_keyed (l : Link G) (x : Cut G) (s w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    ((∀ z ∈ x.ps, k.K.ct z.2) → runW k X ch (l.keyed k x s) w b f =
      ((some (linkK l x s b.2.1), w), (b.1, safeK k X l x b.2.1 b.2.2, b.2.2), f)) ∧
    (¬ (∀ z ∈ x.ps, k.K.ct z.2) → ∃ more, runW k X ch (l.keyed k x s) w b f =
      ((none, w), (b.1, { b.2.1 with pairs := b.2.1.pairs ++ more }, b.2.2), f)) := by
  unfold Link.keyed
  dsimp only
  by_cases hn : l.task.receivers = ∅
  · have ht : taskPart X l = l.parts.getD 3 [] := if_pos hn
    rw [if_pos hn]
    obtain ⟨hok, hno⟩ := runW_pairs k X ch l (l.parts.getD 3 []) w f x.ps b
    dsimp only at hok hno
    constructor
    · intro hall
      rw [runW_bind, runW_pure]; dsimp only
      rw [runW_bind, hok hall]; dsimp only
      rw [runW_bind, runW_runs k X ch _ _ w f _ _]; dsimp only
      rw [runW_pure]
      simp only [safeK, linkK]
      rw [ht]
    · intro hn'
      obtain ⟨more, hm⟩ := hno hn'
      refine ⟨more, ?_⟩
      rw [runW_bind, runW_pure]; dsimp only
      rw [runW_bind, hm]
  · have ht : taskPart X l = List.ofFn (X.fn (.hash (encode (label "task" :: l.parts)))) := if_neg hn
    rw [if_neg hn]
    obtain ⟨hok, hno⟩ := runW_pairs k X ch l (List.ofFn (X.fn (.hash (encode (label "task" :: l.parts))))) w f x.ps b
    dsimp only at hok hno
    have hh : runW k X ch (Hash "task" l.parts) w b f = ((some (List.ofFn (X.fn (.hash (encode (label "task" :: l.parts))))), w), b, f) := by
      unfold Hash; erw [runW_sec, safeAt_hash]
    constructor
    · intro hall
      rw [runW_bind, hh]; dsimp only
      rw [runW_bind, hok hall]; dsimp only
      rw [runW_bind, runW_runs k X ch _ _ w f _ _]; dsimp only
      rw [runW_pure]
      simp only [safeK, linkK]
      rw [ht]
    · intro hn'
      obtain ⟨more, hm⟩ := hno hn'
      refine ⟨more, ?_⟩
      rw [runW_bind, hh]; dsimp only
      rw [runW_bind, hm]
end Refine.MoulinMajorityFull
