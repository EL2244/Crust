import Refine.MoulinMajorityFull.Proof.CoordinatorRoundFeed
import Moulin.Proof.Chain.GateInst
import MoulinMajority.Proof.AlgShiftBase
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Lifted
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch)
open MoulinMajority.Linking MoulinMajority.Linking.Keep
variable {G : Setup} {α β O : Type} {X : Tables} {log : List Point} {t : MoulinMajority.Task G} {b : Board G} {j : Party G}
  {Q : List Point → α → β → Prop} {q : ByteBlame.Coordinator G β} {m : Party G → ByteBlame.Parts G}

def Part (X : Tables) (log : List Point) (m : Party G → ByteBlame.Parts G) (P : Party G → Prop) (L L' : Log G) : Prop := ∃ d : Party G → Bytes,
  (∀ j, P j → Hashed X log (untagged (m j)) (d j)) ∧ L' = { L with
    sent := L.sent.modify (L.sent.length - 1) fun y j => if P j then some (d j) else y j }
theorem part_none {P : Party G → Prop} (h : ∀ j, ¬ P j) (L : Log G) : Part X log m P L L :=
  ⟨fun _ => [], fun j u => (h j u).elim, by simp only [h, if_false]; exact congrArg (fun x => { L with sent := x }) (List.modify_id ..).symm⟩
theorem Part.note {P P' : Party G → Prop} {L L' : Log G} {z l} (h : Part X log m P L L') (hl : log <:+ l)
    (hz : Hashed X l (untagged (m j)) z) (e : ∀ i, P' i ↔ P i ∨ i = j) : Part X l m P' L (L'.note j z) := by
  obtain ⟨d, h1, rfl⟩ := h
  refine ⟨Function.update d j z, fun i u => ?_, ?_⟩
  · by_cases c : i = j
    · subst c; rwa [Function.update_self]
    · rw [Function.update_of_ne c]; exact Hashed.mono (h1 i (((e i).1 u).resolve_right c)) hl
  · simp only [Log.note, List.length_modify, List.modify_modify_eq]
    congr 2
    funext y i
    by_cases c : i = j <;> simp [c, e]
theorem hashing (lg : Option (Log G)) (j : Party G) (y : Bytes) : ∃ z l, Runs X (lg.mapM fun L => L.note j <$> compute (longHash y) : Mo _).run l
    (some (lg.map (·.note j z))) ∧ (lg.isSome → Hashed X (l ++ log) y z) := by
  obtain ⟨z, hz⟩ := long_computes X y
  cases lg with
  | none => exact ⟨z, _, runs_pure _, nofun⟩
  | some L => exact ⟨z, _, runs_bind (runs_map (runs_compute hz)) (runs_pure _), fun _ => ⟨hz, List.subset_append_left _ _⟩⟩
theorem Part.same {P P' : Party G → Prop} {L L' : Log G} (h : Part X log m P L L') (e : ∀ i, P' i ↔ P i) : Part X log m P' L L' := by
  rwa [show P' = P from funext fun i => propext (e i)]
theorem logging (c : Prop) (lg : Option (Log G)) (j : Party G) (y : Bytes) : ∃ z l, Runs X (if c then lg.mapM fun L => L.note j <$> compute (longHash y)
    else pure lg : Mo _).run l (some (if c then lg.map (·.note j z) else lg)) ∧ (c → lg.isSome → Hashed X (l ++ log) y z) := by
  by_cases h : c
  · obtain ⟨z, l, run, hz⟩ := hashing (X := X) (log := log) lg j y
    exact ⟨z, l, by simpa only [if_pos h] using run, fun _ => hz⟩
  · exact ⟨[], [], by simp only [if_neg h]; exact runs_pure _, fun u => (h u).elim⟩
variable (K : Kem) (out : Turn → Session G → Option O) (d : Party G → Bytes)
theorem feed_landing (ht : Apart t) {k : List Took × Session G → Host G α} (hk : ∀ ys s, k (.waits :: ys, s) = k (ys, s)) (s₀ : Session G)
    (e : s₀.t = t) (A : Party G → Prop) : ∀ (L : List (Party G)) {F : Round G} {lg log}, L ≠ [] → L.Nodup →
    (∀ j ∈ L, j ∈ t.parties ∧ (A j ↔ b.Awaits t j) ∧ F.taken j = false ∧ b.parts t j (d j) = some (m j)) → F.b = b →
    (∀ j ∈ t.parties, j ∉ L → F.taken j = true ∧ F.m j = m j) → Option.Rel (Part X log m fun i => A i ∧ i ∉ L) s₀.log lg →
    (∀ log' F' lg', log <:+ log' → F'.b = b → (∀ j ∈ t.parties, F'.m j = m j) → Option.Rel (Part X log' m A) s₀.log lg' →
      Trk X log' (ofModel (Session.land { s₀ with log := lg', round := none } F') >>= fun y => k ([y.1], y.2)) q Q) →
    Trk X log (feed ofModel (Session.calls K out).take (L.map fun j => (G.point j, d j)) { s₀ with log := lg, round := some F } >>= k) q Q
  | [], _, _, _, n, _, _, _, _, _, _ => (n rfl).elim
  | j :: L, F, lg, log, _, nd, hL, hb, rest, hl, u => by
    obtain ⟨hj, hA, tk, pe⟩ := hL j List.mem_cons_self
    have nj := (List.nodup_cons.1 nd).1
    obtain ⟨z, l, run, hz⟩ := logging (X := X) (log := log) (b.Awaits t j) lg j (untagged (m j))
    let F' : Round G := { F with got := Function.update F.got j (some (m j)), taken := Function.update F.taken j true }
    have rest' : ∀ i ∈ t.parties, i ∉ L → F'.taken i = true ∧ F'.m i = m i := fun i a a' => by
      by_cases c : i = j
      · simp [F', Round.m, c]
      · simpa [F', Round.m, c] using rest i a (by simp [c, a'])
    have hl' : Option.Rel (Part X (l ++ log) m fun i => A i ∧ i ∉ L) s₀.log (if b.Awaits t j then lg.map (·.note j z) else lg) := by
      generalize s₀.log = o at hl
      cases hl with
      | none => split_ifs <;> exact .none
      | some h =>
        split_ifs with aw
        · exact .some (h.note (List.suffix_append _ _) (hz aw rfl) fun i => by by_cases c : i = j <;> simp [c, hA, aw, nj])
        · obtain ⟨dd, h1, h2⟩ := h.same (P' := fun i => A i ∧ i ∉ L) fun i => by by_cases c : i = j <;> simp [c, hA, aw]
          exact .some ⟨dd, fun i u => Hashed.mono (h1 i u) (List.suffix_append _ _), h2⟩
    rw [List.map_cons, feed_cons]
    have : (Session.calls K out).take { s₀ with log := lg, round := some F } (G.point j) (d j) =
        (if b.Awaits t j then lg.mapM fun L => L.note j <$> compute (longHash (untagged (m j))) else pure lg) >>= fun log => if F'.owing t = [] then
          Session.land { s₀ with log := log, round := none } F' else pure (.waits, { s₀ with log := log, round := some F' }) := by
      subst e hb
      simp only [Session.calls]
      rw [party_point ht (s := { s₀ with log := lg, round := some F }) rfl hj]
      simp only [Option.elim_some, Session.take, Round.take, tk, pe, Bool.false_eq_true, if_false, Option.map_some, F']
    rw [this]
    refine call_then run ?_
    cases L with
    | nil =>
      rw [if_pos (show F'.owing t = [] from List.filter_eq_nil_iff.2 fun i a => by simp [(rest' i (mem_olds.1 a) List.not_mem_nil).1])]
      exact u _ F' _ (List.suffix_append _ _) hb (fun i a => (rest' i a List.not_mem_nil).2) (by simpa using hl')
    | cons i L =>
      have step : ∀ a ∈ i :: L, a ∈ t.parties ∧ (A a ↔ b.Awaits t a) ∧ F'.taken a = false ∧ b.parts t a (d a) = some (m a) := fun a c => by
        obtain ⟨a1, a2, a3, a4⟩ := hL a (List.mem_cons_of_mem _ c)
        have ne : a ≠ j := fun x => nj (x ▸ c)
        exact ⟨a1, a2, by simp [F', ne, a3], a4⟩
      rw [if_neg fun c => by simpa [(step i List.mem_cons_self).2.2.1] using owing_nil c (step i List.mem_cons_self).1]
      refine call_pure ?_
      simp only [hk]
      exact feed_landing ht hk s₀ e A (i :: L) (List.cons_ne_nil _ _) nd.of_cons step hb rest' hl' fun log' F'' lg' a =>
        u log' F'' lg' ((List.suffix_append _ _).trans a)

theorem read_congr {m' : Party G → ByteBlame.Parts G} (h : ∀ j ∈ t.parties, m' j = m j) : b.read t m' = b.read t m := by
  funext j s
  rw [Board.read, Board.read, through_congr' G.point (fun a u => by rw [h a u])]
theorem outputs_congr {f g : Party G → Vals} (h : ∀ j ∈ t.parties, f j = g j) : outputs t f = outputs t g :=
  funext fun _ => sum_congr rfl fun j u => by rw [h j u]
theorem land_congr {l : Link G} (hb : Batch l.task) {s : Session G} (e : s.t = l.task) {F F' : Round G} (hF : F'.b = F.b)
    (on : F.b.fields = l.fields) (h : ∀ j ∈ l.task.parties, F'.m j = F.m j) : s.land F' = s.land F := by
  have sub {f n} (u : (f, n) ∈ F.b.fields.zipIdx) {j} (c : j ∈ f.senders l.task) : F'.m j = F.m j :=
    h j (Road.senders_old hb (on ▸ List.fst_mem_of_mem_zipIdx u) c)
  have rd := read_congr (b := F.b) h
  have gv : F.b.gives l.task F'.m = F.b.gives l.task F.m := by
    funext d j
    rw [Board.gives, Board.gives, rd, outputs_congr fun a u => by rw [h a u]]
  have cv : coverSums l.task F'.m = coverSums l.task F.m := by
    unfold coverSums
    congr 2; funext x
    rw [outputs_congr fun a u => by rw [h a u]]
  have olds (g : ByteBlame.Parts G → Bytes) : (l.task.partyList.map fun j => g (F'.m j)) = l.task.partyList.map fun j => g (F.m j) :=
    List.map_congr_left fun j c => by rw [h j (mem_olds.1 c)]
  have a : F.b.cargo l.task F'.m = F.b.cargo l.task F.m := by
    unfold Board.cargo Board.common Board.held
    refine congrArg₂ Cargo.mk ?_ ?_
    · refine List.flatMap_congr fun ⟨f, n⟩ u => ?_
      cases f <;> dsimp only <;> first | (rw [rd]; done) | rfl | exact List.flatMap_congr fun j c => by rw [pieceAt, pieceAt, sub u c] | skip
      exact congrArg (fun x => MoulinMajority.pack _ (List.sum x)) (List.map_congr_left fun j c => by rw [pieceAt, pieceAt, sub u c])
    · refine List.map_congr_left fun ⟨f, n⟩ u => ?_
      replace u := List.mem_of_mem_filter u
      cases f <;> dsimp only <;> first | (rw [rd, cv]; done) | rfl | exact olds fun p => (p[n]?.elim [] (·.2)).flatten | exact olds fun p => (p[n]?.elim [] (·.2)).headD [] | skip
      split_ifs
      · exact congrArg (fun x => [MoulinMajority.pack _ (List.sum x)]) (List.map_congr_left fun j c => by rw [pieceAt, pieceAt, sub u c])
      · exact olds fun p => (p[n]?.elim [] (·.2)).flatten
  have c (j keep) : F.b.own l.task F'.m j keep = F.b.own l.task F.m j keep := List.flatMap_congr fun ⟨f, n⟩ u => by
    refine if_congr Iff.rfl (List.flatMap_congr fun i c => ?_) rfl
    by_cases pk : ∃ n, f = .packed n
    · obtain ⟨_, rfl⟩ := pk; simp only [gv]
    replace c := ((Road.mem_sources fun n e => pk ⟨n, e⟩).1 c).1
    cases f <;> first | exact (pk ⟨_, rfl⟩).elim | simp only [pieceAt, sub u c]
  simp only [Session.land, hF, e, a, c, Board.Squared, rd]

abbrev blames (t : MoulinMajority.Task G) (j : Party G) (d : Bytes) : Option (Party G) := (t.partyList.erase j).find? fun i => d = le 1 (G.point i)
theorem blamed_eq {l : Link G} (hb : Batch l.task) (U : MoulinMajority.Task G) (j d) : complainedOf l j d U.partyList = blames U j d := by
  have new : l.task.receivers = ∅ := by obtain ⟨-, h⟩ := hb; revert h; cases l.task <;> simp [Task.receivers]
  simp [complainedOf, blames, Task.number, new]
theorem blames_one {i} {z : Bytes} (h : blames t j z = some i) : z.length = 1 ∧ i ∈ t.parties ∧ i ≠ j := by
  have a := List.mem_of_find?_eq_some h
  refine ⟨by rw [show z = le 1 (G.point i) by simpa using List.find?_some h]; simp [le], mem_olds.1 (List.mem_of_mem_erase a), ?_⟩
  rintro rfl
  exact (Finset.sort_nodup ..).not_mem_erase a
def paired (j i : Party G) : ℕ × ℕ := (min (G.point j) (G.point i), max (G.point j) (G.point i))
theorem fold_blame : ∀ (L : List (Party G)) (y : Told), L.foldl (fun y j => blame t j (d j) y) y = { y with
    blamed := y.blamed ++ (L.filter fun j => blames t j (d j) = none).map G.point
    disputes := y.disputes ++ L.filterMap fun j => (blames t j (d j)).map (paired j) }
  | [], y => by simp
  | j :: L, y => by
    rw [List.foldl_cons, fold_blame L, blame, List.filter_cons, List.filterMap_cons]
    rcases e : blames t j (d j) with _ | i <;> simp only [blames] at e <;> simp [e, paired]
theorem rel_filterMap {ι κ κ' : Type} {R : κ → κ' → Prop} {f : ι → Option κ} {g : ι → Option κ'} :
    ∀ L : List ι, (∀ i ∈ L, Option.Rel R (f i) (g i)) → List.Forall₂ R (L.filterMap f) (L.filterMap g)
  | [], _ => .nil
  | i :: L, h => by
    have := h i List.mem_cons_self
    have ih := rel_filterMap L fun a c => h a (List.mem_cons_of_mem _ c)
    rw [List.filterMap_cons, List.filterMap_cons]
    generalize f i = x, g i = x' at this
    cases this
    exacts [.cons ‹_› ih, ih]
theorem paired_is (ht : Apart t) (hj : j ∈ t.parties) {i} {z : Bytes} (h : blames t j z = some i) :
    (paired j i).1 < (paired j i).2 ∧ ({j, i} : Finset (Party G)).image G.point = {(paired j i).1, (paired j i).2} := by
  obtain ⟨-, a, c⟩ := blames_one h
  have ne : G.point i ≠ G.point j := fun e => c (ht a hj e)
  simp only [paired, image_insert, image_singleton]
  rcases lt_or_gt_of_ne ne with e | e
  · rw [min_eq_right e.le, max_eq_left e.le]; exact ⟨e, pair_comm _ _⟩
  · rw [min_eq_left e.le, max_eq_right e.le]; exact ⟨e, rfl⟩
end Refine.MoulinMajorityFull.Coordinator.Lifted
