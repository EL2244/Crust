import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandMachSec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachArc
import MoulinMajority.Witness.ResharingOnBytes.BMachArc
/-! # The vault at this table: streams and wide masks -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.ByteMove.Hand (Tri Sit Streams Plain side namedOf tK tH)
open MoulinMajority.ByteMove.Hand.Mach (streams2 drawnOf e3 serve_pad pad_zero serve_spot spot_zero part_tK number_tK others_tK partners_tK act_tK act_tH others_tH e3_of)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (input_down)
variable {α β γ : Type} {S : Streams} {g : MoulinMajority.Oracles} {h : Bytes → Dig} {T : MoulinMajority.Table Tri} {b₂ : Fin 256} {v : Sit → Fin 4 → Stream} {l : Link six}
  (z : Stand six) (lo : (Lows kit).σ)

theorem arc_lookup (f : Party six → β) (i : Party six) : ∀ L : List (Party six),
    (L.map fun j => (j, f j)).lookup i = if i ∈ L then some (f i) else none
  | [] => by simp
  | a :: L => by
    by_cases e : i = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, arc_lookup f i L, e]
theorem arc_mapM (tab : Tab kit) (f : α → Low six β) (d : α → β) :
    ∀ L : List α, (∀ a ∈ L, VWalk kit tab (z, lo) (f a) (d a) (z, lo)) → VWalk kit tab (z, lo) (L.mapM f) (L.map d) (z, lo)
  | [], _ => vwalk_ret kit tab _ _
  | a :: L, hf => by
    rw [List.mapM_cons]
    exact vw_bind (hf a (List.mem_cons_self ..)) (vw_bind (arc_mapM tab f d L fun b hb => hf b (List.mem_cons_of_mem _ hb)) (vwalk_ret kit tab _ _))
theorem arc_seq (tab : Tab kit) (f : α → β → γ) {p : Low six α} {p' : Low six β} {a b} (ha : VWalk kit tab (z, lo) p a (z, lo))
    (hb : VWalk kit tab (z, lo) p' b (z, lo)) : VWalk kit tab (z, lo) (f <$> p <*> p') (f a b) (z, lo) := by
  rw [seq_eq_bind_map]
  exact vw_bind (vw_map f ha) (vw_map _ hb)
theorem arc_late (n : ℕ) (y : List Bytes) (b : Bool) : VWalk kit (machTab S g h) (z, lo) (safely (.onlinePad n y b))
    (drawnOf b (S.prf (label "pad") (encode (y ++ [le 8 (modulus b)])))) (z, lo) :=
  Gives.walk (x := .onlinePad n y b) ((PMF.mem_support_pure_iff _ _).2 rfl) z
theorem arc_draws (n : ℕ) (x : StreamId) : VWalk kit (machTab S g h) (z, lo) (safely (.draws n x))
    (x.input.elim 0 fun y => drawnOf x.2.1 (S.gs (label y.1) (encode (lo.1.names.getD n [] :: y.2)))) (z, lo) := by
  obtain ⟨u, b, i, j⟩ := x
  refine Gives.walk (x := .draws n (u, b, i, j)) ?_ z
  cases u <;> cases b <;> exact (PMF.mem_support_pure_iff _ _).2 rfl
/-- The run key toward o has 64 bytes and starts as the session identifier does. -/
def Lead (lo : (Lows kit).σ) (l : Link six) (o : Party six) : Prop :=
  (lo.1.names.getD (l.runs o) []).length = 64 ∧ (lo.1.names.getD (l.runs o) []).getD 0 0 = l.sid.getD 0 0
/-- One draw of the streams of a link. -/
abbrev oneArc (l : Link six) (o i j : Party six) (u : Use) (b : Bool) : Low six Drawn :=
  if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
  else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0
theorem arc_k (hP : Plain tK T) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 ≠ b₂) (ht : l.task = .keygen 0) {o : Party six} (hp : o ∈ l.task.partners l.party)
    (hm : Lead lo l o) (a c : Fin 3) (u : Use) (b : Bool) : VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (oneArc l o (e3 a) (e3 c) u b)
      (fun n => side b (T (e3 a) (e3 c) u.down n)) (z, lo) := by
  have pt (a : Fin 3) : l.task.part (e3 a) = le 1 (a.val + 1) := by rw [ht]; exact part_tK a
  have nu (a : Fin 3) : l.task.number (e3 a) = a.val + 1 := by rw [ht]; exact number_tK a
  unfold oneArc
  by_cases hu : u = .online
  · rw [if_pos hu, hu, pt, pt, show (fun n => side b (T (e3 a) (e3 c) Use.online.down n)) = _ from (funext fun n => serve_pad T b₂ a c l.sid b n hr hb).symm]
    exact arc_late z lo _ _ b
  · rw [if_neg hu, if_pos hp]
    unfold Link.streamId
    rw [nu, nu]
    have w := arc_draws (S := streams2 T b₂ v) (g := g) (h := h) z lo (l.runs o) (u, b, .ofNat _ (a.val + 1), .ofNat _ (c.val + 1))
    cases e : StreamId.input (u, b, .ofNat _ (a.val + 1), .ofNat _ (c.val + 1)) with
    | some y =>
      rw [e] at w
      rw [show (fun n => side b (T (e3 a) (e3 c) u.down n)) = _ from
        (funext fun n => serve_spot T b₂ v a c u.down b _ hm.1 (hm.2 ▸ hb) y n ((input_down ..).symm.trans e)).symm]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (T (e3 a) (e3 c) u.down n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        exact (congrArg ZMod.val (hP.2 _ _ _ n)).trans ZMod.val_zero
      rw [this]
      exact w
theorem arc_h (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 = b₂) {o : Party six} (hm : o ∈ l.task.partners l.party → Lead lo l o) (i j : Party six) (u : Use) (b : Bool) :
    VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (oneArc l o i j u b) (fun _ => 0) (z, lo) := by
  unfold oneArc
  by_cases hu : u = .online
  · rw [if_pos hu, show (fun _ : Fin (2 ^ 21) => (0 : ℕ)) = _ from (funext fun n => pad_zero T b₂ l.sid hr hb (l.task.part i) (l.task.part j) b n).symm]
    exact arc_late z lo _ _ b
  · rw [if_neg hu]
    by_cases hp : o ∈ l.task.partners l.party
    · rw [if_pos hp]
      unfold Link.streamId
      generalize (Fin.ofNat _ (l.task.number i) : Fin (2 ^ 16)) = i'
      generalize (Fin.ofNat _ (l.task.number j) : Fin (2 ^ 16)) = j'
      have w := arc_draws (S := streams2 T b₂ v) (g := g) (h := h) z lo (l.runs o) (u, b, i', j')
      cases e : StreamId.input (u, b, i', j') with
      | some y =>
        rw [e] at w
        rw [show (fun _ : Fin (2 ^ 21) => (0 : ℕ)) = _ from (funext fun n =>
          spot_zero T b₂ v _ (hm hp).1 ((hm hp).2.trans hb) (x := (u.down, b, i', j')) ((input_down ..).symm.trans e) n).symm]
        exact w
      | none => rw [e] at w; exact w
    · rw [if_neg hp]; exact vwalk_ret kit _ _ _
theorem arc_walk_of {o i j : Party six} (A : PairStreams) (one : ∀ u b, VWalk kit (machTab S g h) (z, lo) (oneArc l o i j u b) (fun n => side b (A u n)) (z, lo)) :
    VWalk kit (machTab S g h) (z, lo) (l.streamsFor o i j) A (z, lo) := by
  unfold Link.streamsFor
  refine vw_bind (arc_mapM z lo _ _ A uses fun u _ => ?_) ?_
  · have e : A u = fun n => (((side false (A u n) : ℕ) : Moulin.Fp), ((side true (A u n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (one u false) (one u true)
  · have e : (fun u => (uses.map A).getD (uses.idxOf u) 0) = A := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _
/-- The streams that the vault names at a first reply. -/
def stepArcs (l : Link six) : Low six (List (Party six × PairStreams × PairStreams)) :=
  (l.others.filter fun j => l.n = 1 ∧ (¬ false = true ∨ j ∈ l.apart)).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party
theorem arc_none (hn : l.n ≠ 1) : VWalk kit (machTab S g h) (z, lo) (stepArcs l) [] (z, lo) := by
  unfold stepArcs
  simp only [hn, false_and, decide_false, List.filter_false]
  exact vwalk_ret kit _ _ _
theorem arc_all_k (hP : Plain tK T) (ht : l.task = .keygen 0) (hs : l.party ∈ Tri.members 0) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 ≠ b₂) (h1 : l.n = 1)
    (hm : ∀ o ∈ l.task.partners l.party, Lead lo l o) : ∃ nl, VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = fun i => (namedOf tK T l.party i).map upPair := by
  have oth {o : Party six} : o ∈ l.others ↔ o ∈ Tri.members 0 ∧ o ≠ l.party := by rw [Link.others, ht]; exact others_tK
  have walk (o) (ho : o ∈ l.others) (i j : Sit) (hi : i ∈ Tri.members 0) (hj : j ∈ Tri.members 0) :
      VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (l.streamsFor o i j) (fun u => T i j u.down) (z, lo) := by
    have hp : o ∈ l.task.partners l.party := by rw [ht]; exact partners_tK hs (others_tK.2 (oth.1 ho))
    rw [← e3_of hi, ← e3_of hj]
    exact arc_walk_of z lo _ fun u b => arc_k z lo hP hr hb ht hp (hm o hp) _ _ u b
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, upPair (T l.party j, T j l.party))) _ fun j hj => ?_, funext fun i => ?_⟩
  · have ho := (List.mem_filter.1 hj).1
    exact arc_seq z lo _ _ (walk j ho _ _ hs (oth.1 ho).1) (walk j ho _ _ (oth.1 ho).1 hs)
  · refine (arc_lookup (fun j : Party six => upPair (T l.party j, T j l.party)) i _).trans ?_
    unfold namedOf
    rw [act_tK]
    by_cases e : i ∈ Tri.members 0 ∧ i ≠ l.party
    · erw [if_pos e, if_pos (List.mem_filter.2 ⟨oth.2 e, by simp [h1]⟩)]; rfl
    · erw [if_neg e, if_neg fun m => e (oth.1 (List.mem_filter.1 m).1)]; rfl
theorem arc_all_h {key : MoulinMajority.KeyInfo} (ht : l.task = upT (G := six) (tH key)) (hr : l.sid.length = 64) (hb : l.sid.getD 0 0 = b₂) (h1 : l.n = 1)
    (hm : ∀ o ∈ l.task.partners l.party, Lead lo l o) : ∃ nl, VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = fun i => (namedOf (tH key) 0 l.party i).map upPair := by
  have oth {o : Party six} : o ∈ l.others ↔ o ≠ l.party := by rw [Link.others, ht]; exact others_tH key
  have walk (o i j : Party six) : VWalk kit (machTab (streams2 T b₂ v) g h) (z, lo) (l.streamsFor o i j) 0 (z, lo) := by
    refine arc_walk_of z lo _ fun u b => ?_
    have : (fun n => side b ((0 : PairStreams) u n)) = fun _ => 0 := by funext n; cases b <;> rfl
    rw [this]
    exact arc_h z lo hr hb (hm o) i j u b
  refine ⟨_, arc_mapM z lo _ _ (fun j => (j, (0 : PairStreams), (0 : PairStreams))) _ fun j _ => arc_seq z lo _ _ (walk j _ _) (walk j _ _), funext fun i => ?_⟩
  refine (arc_lookup (fun _ : Party six => ((0 : PairStreams), (0 : PairStreams))) i _).trans ?_
  unfold namedOf
  rw [act_tH]
  by_cases e : i ≠ l.party
  · erw [if_pos (List.mem_filter.2 ⟨oth.2 e, by simp [h1]⟩), if_pos ⟨mem_univ _, e⟩]; rfl
  · erw [if_neg fun m => e (oth.1 (List.mem_filter.1 m).1), if_neg fun c : _ ∧ _ => e c.2]; rfl
theorem vault_step (r p e) (he : l.runBelow = .inl e) (h2 : l.seeds = []) : Vault.answer false (.step l r p) = stepArcs l >>= fun nl =>
    l.wide.elim (bare (.reply e r { p with named := (nl.lookup ·) } 0 0)) fun x => safely (.wide x) >>= fun v =>
      bare (.reply e r { p with named := (nl.lookup ·) } 0 v) := by
  simp only [Vault.answer, he, Sum.elim_inl]
  refine congrArg _ (funext fun nl => ?_)
  by_cases c : l.n = 2 ∧ ¬ false = true
  · rw [if_pos c, h2]; cases l.wide <;> rfl
  · rw [if_neg c]; cases l.wide <;> rfl
theorem arc_wide (x : ℕ) : VWalk kit (machTab S g h) (z, lo) (safely (.wide x))
    (MoulinMajority.wideOf fun c => S.gs (label "draw") (encode [lo.1.names.getD x [], text "wide", le 2 c])) (z, lo) := by
  refine Gives.walk (x := .wide x) ((PMF.mem_support_pure_iff _ _).2 ?_) z
  refine Prod.ext (Prod.ext (congrArg MoulinMajority.wideOf (funext fun c => ?_)) rfl) rfl
  fin_cases c <;> rfl
theorem arc_audit (l : Link six) (b : Message six) : VWalk kit (machTab S g h) (z, lo) (Vault.answer false (.audit l b))
    ((l.audited.sort (· ≤ ·)).map fun c => lo.1.names.getD (l.seeds.getD c 0) []).flatten (z, lo) :=
  vw_map List.flatten (arc_mapM z lo _ _ _ _ fun _ _ => Gives.walk (x := .disclose _ _) ((PMF.mem_support_pure_iff _ _).2 rfl) z)
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
