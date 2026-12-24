import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachSec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachCore
import MoulinMajority.Witness.OnBytes.MachArc
/-! # The vault at this table: streams, wide masks and steps -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.Adaptive.Witness (three three_members)
open MoulinMajority.ByteMove.Run (Tri Streams Plain side namedOf drawnOf)
variable {α β γ : Type} {S : Streams} {g : MoulinMajority.Oracles} {h : Bytes → Dig} {T : MoulinMajority.Table Tri} {wd : MoulinMajority.ByteMove.Run.Sit → Vals} {l : Link three}
  (z : Stand three) (lo : (Lows kit).σ)

theorem arc_lookup (f : Party three → β) (i : Party three) : ∀ L : List (Party three),
    (L.map fun j => (j, f j)).lookup i = if i ∈ L then some (f i) else none
  | [] => by simp
  | a :: L => by
    by_cases e : i = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, arc_lookup f i L, e]
theorem arc_mapM (tab : Tab kit) (f : α → Low three β) (d : α → β) :
    ∀ L : List α, (∀ a ∈ L, VWalk kit tab (z, lo) (f a) (d a) (z, lo)) → VWalk kit tab (z, lo) (L.mapM f) (L.map d) (z, lo)
  | [], _ => vwalk_ret kit tab _ _
  | a :: L, hf => by
    rw [List.mapM_cons]
    exact vw_bind (hf a (List.mem_cons_self ..)) (vw_bind (arc_mapM tab f d L fun b hb => hf b (List.mem_cons_of_mem _ hb)) (vwalk_ret kit tab _ _))
theorem arc_seq (tab : Tab kit) (f : α → β → γ) {p : Low three α} {p' : Low three β} {a b} (ha : VWalk kit tab (z, lo) p a (z, lo))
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
theorem input_down (u : Use) (b : Bool) (i j) : StreamId.input (u, b, i, j) = MoulinMajority.StreamId.input (u.down, b, i, j) := by
  cases u <;> cases b <;> rfl
section
variable (k : l.task = .keygen 0)
include k
theorem arc_new : l.task.receivers = ∅ := by rw [k]; rfl
theorem arc_number (j : Party three) : l.task.number j = three.point j := by rw [Task.number, arc_new k, if_neg (notMem_empty _)]
theorem arc_part (j : Party three) : l.task.part j = le 1 (three.point j) := by rw [Task.part, if_pos (arc_new k), arc_number k]
theorem arc_olds (j : Party three) : j ∈ l.task.partyList := by simp [Task.partyList, k, Task.parties, three_members]
theorem arc_others {o : Party three} : o ∈ l.others ↔ o ≠ l.party := by
  have e : l.task.receiverList = [] := by simp [Task.receiverList, arc_new k]
  rw [Link.others, e, List.append_nil, List.Nodup.mem_erase_iff (l := l.task.partyList) (sort_nodup ..)]
  exact and_iff_left (arc_olds k o)
theorem arc_dealers (j : Party three) : j ∈ l.task.dealers := by
  have := MoulinMajority.ByteMove.Run.Script.Kind.dealers (t := .keygen 0) (.inl rfl) j
  rw [k]; exact this
variable (hP : Plain T) (hS : S.Serve T wd) (hr : l.sid.length = 64)
include hP hS hr
theorem arc_one {o : Party three} (ho : o ≠ l.party) (i j : Party three) (u : Use) (b : Bool) : VWalk kit (machTab S g h) (z, lo)
      (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
        else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0)
      (fun n => side b (T i j u.down n)) (z, lo) := by
  by_cases hu : u = .online
  · rw [if_pos hu, hu, arc_part k, arc_part k, show (fun n => side b (T i j Use.online.down n)) = _ from (funext fun n => hS.1 i j l.sid b n hr).symm]
    exact arc_late z lo _ _ b
  · rw [if_neg hu, if_pos (by rw [Task.partners, if_pos (.inl (arc_dealers k _))]; exact (arc_others k).2 ho)]
    unfold Link.streamId
    rw [arc_number k, arc_number k]
    have w := arc_draws (S := S) (g := g) (h := h) z lo (l.runs o) (u, b, .ofNat _ (three.point i), .ofNat _ (three.point j))
    cases e : StreamId.input (u, b, .ofNat _ (three.point i), .ofNat _ (three.point j)) with
    | some y =>
      rw [e] at w
      rw [show (fun n => side b (T i j u.down n)) = _ from
        (funext fun n => hS.2.1 i j u.down b (lo.1.names.getD (l.runs o) []) y n ((input_down ..).symm.trans e)).symm]
      exact w
    | none =>
      rw [e] at w
      have : (fun n => side b (T i j u.down n)) = (0 : Drawn) := by
        funext n
        cases u <;> cases b <;> first | exact absurd rfl hu | cases e
        exact (congrArg ZMod.val (hP.2 i j _ n)).trans ZMod.val_zero
      rw [this]
      exact w
theorem arc_walk {o : Party three} (ho : o ≠ l.party) (i j : Party three) :
    VWalk kit (machTab S g h) (z, lo) (l.streamsFor o i j) (fun u => T i j u.down) (z, lo) := by
  unfold Link.streamsFor
  refine vw_bind (arc_mapM z lo _ _ (fun u => T i j u.down) uses fun u _ => ?_) ?_
  · have e : T i j u.down = fun n => (((side false (T i j u.down n) : ℕ) : Moulin.Fp), ((side true (T i j u.down n) : ℕ) : Fq)) := by
      funext n
      simp [side]
    rw [e]
    exact arc_seq z lo _ _ (arc_one (g := g) (h := h) z lo k hP hS hr ho i j u false) (arc_one (g := g) (h := h) z lo k hP hS hr ho i j u true)
  · have e : (fun u => (uses.map fun u : Use => T i j u.down).getD (uses.idxOf u) 0) = fun u => T i j u.down := by
      funext u
      have : uses.idxOf u < uses.length := List.idxOf_lt_length_iff.2 (by simp [uses])
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [e]
    exact vwalk_ret kit _ _ _
end
/-- The streams that the vault names at a first reply. -/
def stepArcs (l : Link three) : Low three (List (Party three × PairStreams × PairStreams)) :=
  (l.others.filter fun j => l.n = 1 ∧ (¬ false = true ∨ j ∈ l.apart)).mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party
theorem arc_all (k : l.task = .keygen 0) (hP : Plain T) (hS : S.Serve T wd) (hr : l.sid.length = 64) : ∃ nl,
    VWalk kit (machTab S g h) (z, lo) (stepArcs l) nl (z, lo) ∧
      (fun i => nl.lookup i) = fun i => ((if l.n = 1 then namedOf T l.party else fun _ => none) i).map upPair := by
  by_cases hn : l.n = 1
  · refine ⟨_, arc_mapM z lo _ _ (fun j => (j, upPair (T l.party j, T j l.party))) _ fun j hj => ?_, funext fun i => ?_⟩
    · have ho := (arc_others k).1 (List.mem_filter.1 hj).1
      exact arc_seq z lo _ _ (arc_walk z lo k hP hS hr ho _ _) (arc_walk z lo k hP hS hr ho _ _)
    · refine (arc_lookup (fun j : Party three => upPair (T l.party j, T j l.party)) i _).trans ?_
      rw [if_pos hn]
      show _ = Option.map upPair (if i = l.party then none else _)
      by_cases e : i = l.party <;> simp [arc_others k, e, hn]
  · refine ⟨[], ?_, by rw [if_neg hn]; rfl⟩
    unfold stepArcs
    simp only [hn, false_and, decide_false, List.filter_false]
    exact vwalk_ret kit _ _ _
theorem vault_step (r p e) (he : l.runBelow = .inl e) (h2 : l.n = 2 → l.seeds = []) : Vault.answer false (.step l r p) = stepArcs l >>= fun nl =>
    l.wide.elim (bare (.reply e r { p with named := (nl.lookup ·) } 0 0)) fun x => safely (.wide x) >>= fun v =>
      bare (.reply e r { p with named := (nl.lookup ·) } 0 v) := by
  simp only [Vault.answer, he, Sum.elim_inl]
  refine congrArg _ (funext fun nl => ?_)
  by_cases c : l.n = 2 ∧ ¬ false = true
  · rw [if_pos c, h2 c.1]; cases l.wide <;> rfl
  · rw [if_neg c]; cases l.wide <;> rfl
theorem arc_wide (x : ℕ) : VWalk kit (machTab S g h) (z, lo) (safely (.wide x))
    (MoulinMajority.wideOf fun c => S.gs (label "draw") (encode [lo.1.names.getD x [], text "wide", le 2 c])) (z, lo) := by
  refine Gives.walk (x := .wide x) ((PMF.mem_support_pure_iff _ _).2 ?_) z
  refine Prod.ext (Prod.ext (congrArg MoulinMajority.wideOf (funext fun c => ?_)) rfl) rfl
  fin_cases c <;> rfl
variable (z₀ z₁ : MoulinMajority.GameState Tri)
theorem corrupt_none : @Setup.corrupt (Bad.of (standOf z₀).fallen) three = ∅ := corrupt_copy _
theorem bare_early {c r p d v y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.reply c r p d v).answer z₀)).support) :
    VWalk kit (machTab S g h) (standOf z₀, lo) (bare (.reply c (MoulinMajority.Broadcast.up (C := ∅) r) (MoulinMajority.Private.up (C := ∅) p) d v))
      (MoulinMajority.Response.up (C := ∅) y) (standOf z₁, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standOf z₁, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standOf z₀).fallen
  show _ ∈ (fixed g (_ <$> replyEarly _ _ _ _ _ _ _)).support
  rw [fixed_map, show (standOf z₀).w = MoulinMajority.World.up (C := ∅) z₀.1 from rfl, show (standOf z₀).s = MoulinMajority.State.up (C := ∅) z₀.2 from rfl,
    (like_early (corrupt_none z₀) c r p d v z₀).fixed g, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩
theorem bare_late {c r p y} (u : (y, z₁) ∈ (fixed g ((MoulinMajority.StepCall.next c r p).answer z₀)).support) :
    VWalk kit (machTab S g h) (standOf z₀, lo) (bare (.next c (MoulinMajority.Broadcast.up (C := ∅) r) (MoulinMajority.Private.up (C := ∅) p)))
      (MoulinMajority.Response.up (C := ∅) y) (standOf z₁, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standOf z₁, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standOf z₀).fallen
  have a := (like_late (corrupt_none z₀) c r p z₀).fixed g
  rw [fixed_map] at a
  obtain ⟨x, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (a.symm ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, u, rfl⟩ : _ ∈ (PMF.map _ _).support)
  show _ ∈ (fixed g (_ <$> replyLate _ _ _ _)).support
  rw [fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨x, m, ?_⟩
  simp only [upGame, Prod.mk.injEq] at e
  simp only [standOf, e.1, e.2.1, e.2.2]
theorem bare_start {j b} (u : MoulinMajority.Approvals.Does g (.start j (.keygen 0)) z₀ (.sent b) z₁) :
    VWalk kit (machTab S g h) (standOf z₀, lo) (bare (.move (.start j (.keygen 0)))) (.sent (MoulinMajority.Message.up (C := ∅) b)) (standOf z₁, lo) := by
  refine vwalk_ask kit _ (y := .inl _) (st' := (standOf z₁, lo)) (lowH_bare_point kit _ _ _ lo _ _ ?_) (vwalk_ret kit _ _ _)
  let _ := Bad.of (standOf z₀).fallen
  show _ ∈ (fixed g (_ <$> (begin μ₁ j (.keygen 0) (standOf z₀).w).run (standOf z₀).s)).support
  rw [fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, like_start (corrupt_none z₀) j (.keygen 0) z₀.1 z₀.2 g u, rfl⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Run
