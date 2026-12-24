import MoulinMajority.Witness.OnBytes.HandSec
import MoulinMajority.Witness.OnBytes.HandStep
import MoulinMajority.Witness.OnBytes.MachSStop2
import MoulinMajority.Witness.OnBytes.MachT
import MoulinMajority.Witness.OnBytes.RunScriptTight
import MoulinMajority.Witness.OnBytes.Sec
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Run.Script (Kind)
variable {S : Streams} {g : Oracles} {h : Bytes → Dig} {T : Table Tri} {wd : Sit → Vals} {l : Link Tri}
  (z : GameState Tri) (lo : (Lows kit).σ)

theorem arc_mapM {α β : Type} (tab : Wit.Tab kit) (f : α → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β) (d : α → β) :
    ∀ L : List α, (∀ a ∈ L, VWalk kit tab (z, lo) (f a) (d a) (z, lo)) → VWalk kit tab (z, lo) (L.mapM f) (L.map d) (z, lo)
  | [], _ => vwalk_ret kit tab _ _
  | a :: L, hf => by
    rw [List.mapM_cons]
    exact machs_vwalk_bind tab (hf a (List.mem_cons_self ..))
      (machs_vwalk_bind tab (arc_mapM tab f d L fun b hb => hf b (List.mem_cons_of_mem _ hb)) (vwalk_ret kit tab _ _))

theorem arc_seq {α β γ : Type} (tab : Wit.Tab kit) (f : α → β → γ) {p : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) α}
    {p' : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} {a b} (ha : VWalk kit tab (z, lo) p a (z, lo))
    (hb : VWalk kit tab (z, lo) p' b (z, lo)) : VWalk kit tab (z, lo) (f <$> p <*> p') (f a b) (z, lo) := by
  rw [seq_eq_bind_map]
  exact machs_vwalk_bind tab (machs_vwalk_map tab f ha) (machs_vwalk_map tab _ hb)

def drawnOf (b : Bool) (u : Stream) : Drawn := fun i => u.draw (modulus b) i

theorem arc_late (tab : Wit.Tab kit) (n : ℕ) (y : List Bytes) (b : Bool) : VWalk kit tab (z, lo) (safely (.onlinePad n y b))
    (drawnOf b (prfV kit tab (lo.1.pairs.getD n []) "pad" (y ++ [le 8 (modulus b)]))) (z, lo) := by
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  dsimp only [drawnOf, prfV, funAt, Function.comp]
  rfl

theorem arc_draws (tab : Wit.Tab kit) (n : ℕ) (x : StreamId) : VWalk kit tab (z, lo) (safely (.draws n x))
    (x.input.elim 0 fun y => drawnOf x.2.1 (gV kit tab y.1 (lo.1.names.getD n [] :: y.2))) (z, lo) := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> refine (PMF.mem_support_pure_iff _ _).2 ?_ <;>
    dsimp only [drawnOf, gV, funAt, Function.comp, StreamId.input, Option.elim] <;> rfl

theorem arc_number (k : Kind l.task) (j : Sit) : l.task.number j = Tri.point j := by simp [Task.number, k.new]
theorem arc_part (k : Kind l.task) (j : Sit) : l.task.part j = le 1 (Tri.point j) := by simp [Task.part, k.new, arc_number k]
theorem arc_others (k : Kind l.task) {o : Sit} : o ∈ (l.task.partyList ++ l.task.receiverList).erase l.party ↔ o ≠ l.party := by
  have e : l.task.receiverList = [] := by simp [Task.receiverList, k.new]
  rw [e, List.append_nil, List.Nodup.mem_erase_iff (l := l.task.partyList) (sort_nodup ..)]
  exact and_iff_left (k.olds o)

theorem arc_one (hP : Plain T) (hS : S.Serve T wd) (k : Kind l.task) (hr : l.sid.length = 64) {o : Sit} (ho : o ≠ l.party)
    (i j : Sit) (u : Use) (b : Bool) : VWalk kit (machTab S g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun n => side b (T i j u n)) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu, hu, arc_part k, arc_part k, ← funext fun n => hS.1 i j l.sid b n hr]
    exact arc_late z lo _ _ _ b
  · rw [if_neg hu, if_pos (by rw [Task.partners, if_pos (.inl (k.dealers _))]; exact (arc_others k).2 ho), Link.streamId, arc_number k,
      arc_number k]
    have w := arc_draws z lo (machTab S g h) (l.runs o) (u, b, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j))
    cases e : StreamId.input (u, b, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j)) with
    | some y =>
      rw [e] at w
      rw [← funext fun n => hS.2.1 i j u b (lo.1.names.getD (l.runs o) []) y n e]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (T i j u n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        simp [side, hP.2]
      rw [this]
      exact w

theorem arc_walk (hP : Plain T) (hS : S.Serve T wd) (k : Kind l.task) (hr : l.sid.length = 64) {o : Sit} (ho : o ≠ l.party)
    (i j : Sit) : VWalk kit (machTab S g h) (z, lo) (l.streamsFor o i j) (T i j) (z, lo) := by
  unfold Link.streamsFor
  refine machs_vwalk_bind _ (arc_mapM z lo _ _ (T i j) uses fun u _ => ?_) ?_
  · have e : T i j u = fun n => (((side false (T i j u n) : ℕ) : Moulin.Fp), ((side true (T i j u n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (arc_one z lo hP hS k hr ho i j u false) (arc_one z lo hP hS k hr ho i j u true)
  · have e : (fun u => (uses.map (T i j)).getD (uses.idxOf u) 0) = T i j := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _

theorem arc_lookup {β : Type} (f : Sit → β) (i : Sit) : ∀ L : List Sit,
    (L.map fun j => (j, f j)).lookup i = if i ∈ L then some (f i) else none
  | [] => by simp
  | a :: L => by
    by_cases e : i = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, arc_lookup f i L, e]

theorem arc_all (hP : Plain T) (hS : S.Serve T wd) (k : Kind l.task) (hr : l.sid.length = 64) (hn : l.n = 1) : ∃ nl,
    VWalk kit (machTab S g h) (z, lo) (stepArcs l) nl (z, lo) ∧ (fun i => nl.lookup i) = namedOf T l.party := by
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, T l.party j, T j l.party)) _ fun j hj => ?_, funext fun i => ?_⟩
  · have ho := (arc_others k).1 (List.mem_filter.1 hj).1
    exact arc_seq z lo _ _ (arc_walk z lo hP hS k hr ho _ _) (arc_walk z lo hP hS k hr ho _ _)
  · rw [arc_lookup fun j => (T l.party j, T j l.party), namedOf]
    by_cases e : i = l.party <;> simp [arc_others k, e, hn]

theorem arc_wide (hS : S.Serve T wd) (j : Sit) : ∃ lo' : (Lows kit).σ, lo'.2 = lo.2 ∧ lo'.1.names = lo.1.names ∧
    (wd j, (z, lo')) ∈ (fixed (machTab S g h) (Hop.raise (lowH kit (.inr .wideMask) (z, lo)))).support := by
  obtain ⟨v, hv⟩ := hS.2.2 j
  let u := S.gs (label "source") (encode [List.ofFn v, lo.1.hedge.1, le 8 lo.1.hedge.2])
  refine ⟨({ sourced lo.1 u with pos := 64 }, lo.2), rfl, rfl, (PMF.mem_support_bind_iff _ _ _).2 ⟨v, by simp, ?_⟩⟩
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  rw [← hv lo.1.hedge.1 (le 8 lo.1.hedge.2)]
  dsimp only [Function.comp]
  refine Prod.ext (congrArg wideOf (funext fun c => ?_)) rfl
  fin_cases c <;> rfl
end MoulinMajority.ByteMove.Run
