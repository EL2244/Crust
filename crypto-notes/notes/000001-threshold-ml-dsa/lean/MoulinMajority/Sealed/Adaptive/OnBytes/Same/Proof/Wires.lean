import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Fields
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Steps
/-! # The formats of a setting match those of its static setting -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V : Type}

theorem up_linkAt (t : MoulinMajority.Task (G.static C)) (d i) : linkAt t.up d i = upLink (MoulinMajority.Sealed.OnBytes.linkAt t d i) := by
  simp only [linkAt, MoulinMajority.Sealed.OnBytes.linkAt, upLink, up_slots, up_afterCommit, apply_ite MoulinMajority.Task.up]; rfl
theorem up_linkOf (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) (i) : linkOf f.up i = upLink (MoulinMajority.Sealed.OnBytes.linkOf f i) := by
  simp only [linkOf, MoulinMajority.Sealed.OnBytes.linkOf, up_faceDepth, apply_ite upLink]
  generalize f.depth = e
  obtain ⟨t, past, s, _, _, _⟩ := f
  refine ite_congr (by simp [MoulinMajority.Sealed.OnBytes.Face.up]) (fun _ => ?_) fun _ => ?_
  · have e₁ : ((past.map MoulinMajority.Broadcast.up).getD e {}).request = (past.getD e {}).request :=
      congrArg (·.request) (List.getD_map (l := past) (d := {}) MoulinMajority.Broadcast.up)
    have e₂ : ((past.map MoulinMajority.Broadcast.up).headD {}).list = (past.headD {}).list := by cases past <;> rfl
    simp only [MoulinMajority.Sealed.OnBytes.Face.up, e₁, e₂, up_parties, up_f]
    cases s <;> rfl
  · simp only [MoulinMajority.Sealed.OnBytes.Face.up, List.length_map]; rfl
theorem zip_up {A A' B D : Type} (u : A → A') (l : List (A × D)) (p : List B) :
    (l.map fun x => (u x.1, x.2)).zip p = (l.zip p).map fun y => ((u y.1.1, y.1.2), y.2) := List.zip_map_left
theorem up_commonCut (t : MoulinMajority.Task (G.static C)) (fs y) : commonCut t.up (fs.map upField) y = (MoulinMajority.Sealed.OnBytes.commonCut t fs y).map upCut := by
  simp only [commonCut, MoulinMajority.Sealed.OnBytes.commonCut, List.flatMap_map, up_senders, up_common, List.map_flatMap, List.map_map, Option.map_map, comp_def, upCut, List.map_nil, ← zip_up]
theorem up_ownCut (l : MoulinMajority.Link (G.static C)) (y) : ownCut (upLink l) y = (MoulinMajority.Sealed.OnBytes.ownCut l y).map upCut := by
  simp only [ownCut, MoulinMajority.Sealed.OnBytes.ownCut, up_fields, List.flatMap_map, show (upLink l).task = l.task.up from rfl, show (upLink l).party = l.party from rfl, up_sources, up_pieceAt,
    List.map_flatMap, List.map_map, Option.map_map, comp_def, upCut, List.map_nil, ← zip_up]
theorem up_cut (l : MoulinMajority.Link (G.static C)) (y z) : (upLink l).cut y z = (l.cut y z).map upCut := by
  simp only [MoulinMajority.Adaptive.OnBytes.Link.cut, MoulinMajority.Link.cut, up_fields, List.flatMap_map, show (upLink l).task = l.task.up from rfl, show (upLink l).party = l.party from rfl,
    up_senders, up_common, up_sources, up_pieceAt, List.map_flatMap, List.map_map, comp_def]
  cases cutBy _ y
  · rfl
  cases cutBy _ z
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, upCut, ← zip_up, List.map_flatMap, List.map_map, comp_def]
theorem up_tagIn (x : MoulinMajority.Cut (G.static C)) : tagIn (upCut x) = MoulinMajority.Sealed.OnBytes.tagIn x := by
  funext j
  have z {A B : Type} (o o' : Option A) (u : A → B) (v : B → MoulinMajority.Sessions.Mac) (v' : A → MoulinMajority.Sessions.Mac) (e : o = o') (e' : ∀ y, v (u y) = v' y) :
      (o.map u).elim 0 v = o'.elim 0 v' := by subst e; cases o; exacts [rfl, e' _]
  simp only [tagIn, MoulinMajority.Sealed.OnBytes.tagIn, upCut, List.find?_map]
  refine z _ _ _ _ _ (congrArg (List.find? · x.ps) (funext fun y => ?_)) fun y => rfl
  obtain ⟨⟨f, p⟩, z⟩ := y
  cases f <;> rfl
theorem served_iff (s : Stream) : ∀ k m n, Served s k m n ↔ MoulinMajority.Sealed.OnBytes.Served s k m n
  | 0, _, _ => .rfl
  | k + 1, _, _ => and_congr .rfl (served_iff s k ..)
theorem up_served : Served = MoulinMajority.Sealed.OnBytes.Served := by funext s k m n; exact propext (served_iff ..)
theorem up_roundAt (t : MoulinMajority.Task (G.static C)) (d) : roundAt t.up d = ((MoulinMajority.Sealed.OnBytes.roundAt t d).1.up, (MoulinMajority.Sealed.OnBytes.roundAt t d).2.map upField) := by
  simp only [roundAt, MoulinMajority.Sealed.OnBytes.roundAt, up_slots, up_afterCommit, ← apply_ite MoulinMajority.Task.up, up_round]
theorem up_list (t : MoulinMajority.Task (G.static C)) (x : MoulinMajority.Cut (G.static C)) (j) :
    ((upCut x).listed j).elim 0 (fun y => unpack (y.1.entry t.up j) y.2) = (x.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2 := by
  rw [up_listed]
  cases x.listed j
  exacts [rfl, congrArg (unpack · _) (up_fieldEntry ..)]
theorem up_commonAt (t : MoulinMajority.Task (G.static C)) (d rid u y) : commonAt t.up d rid u y = (MoulinMajority.Sealed.OnBytes.commonAt t d rid u y).map (·.up) := by
  unfold commonAt MoulinMajority.Sealed.OnBytes.commonAt
  rw [up_served]
  simp only [up_roundAt, up_commonCut, Option.map_map, up_audits, up_candidates]
  congr 1
  funext x
  simp only [comp_def, up_list, up_cutBytes, up_cutWord, MoulinMajority.Broadcast.up]
  rw [up_find x (fun | .sum _ f => some f | _ => none) _ fun f => by cases f <;> rfl,
    up_find x (fun | .image n => some (true, n) | .clear n => some (false, n) | _ => none) _ fun f => by cases f <;> rfl]
  congr <;> funext f <;> cases f <;> rfl
theorem up_body (l : MoulinMajority.Link (G.static C)) (b : MoulinMajority.Message (G.static C)) (octets tags) : body (upLink l) b.up octets tags = MoulinMajority.Sealed.OnBytes.body l b octets tags := by
  simp only [body, MoulinMajority.Sealed.OnBytes.body, up_fields, List.filter_map, List.flatMap_map, comp_def, show (upLink l).task = l.task.up from rfl, show (upLink l).party = l.party from rfl,
    up_senders, up_targets, up_fieldEntry, up_dealForm, up_packing]
  congr 1
  funext f
  cases f <;> rfl
theorem up_taggedAt (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) : taggedAt f.up = MoulinMajority.Sealed.OnBytes.taggedAt f := by
  funext j e
  simp only [taggedAt, MoulinMajority.Sealed.OnBytes.taggedAt, up_linkOf, up_fields, List.findSome?_map]
  congr 2
  funext x
  cases x with
  | echo n a b u v => exact congrArg (fun w => some (_, pack w e)) (up_fieldEntry _ (.echo n a b u v) j)
  | batched n u => exact congrArg (fun w : MoulinMajority.Form × ℕ => some (_, pack w.1 e)) (up_piece _ (.batched n u))
  | _ => rfl
theorem up_entriesAt (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) : entriesAt f.up = MoulinMajority.Sealed.OnBytes.entriesAt f := by
  funext i e y z
  unfold entriesAt MoulinMajority.Sealed.OnBytes.entriesAt
  rw [up_linkOf]
  generalize MoulinMajority.Sealed.OnBytes.linkOf f i = l
  let l₀ : MoulinMajority.Link (G.static C) := { l with last := { entry := fun _ => e } }
  show (if (upLink l₀).fields.any _ then none else ((upLink l₀).cut y z).map fun x => (if f.spread then (upLink l₀).received x false else
    fun j => (x.listed j).elim 0 fun y => unpack (y.1.entry l₀.task.up j) y.2, tagIn x)) = if l₀.fields.any _ then none else (l₀.cut y z).map _
  rw [up_fields, up_cut, List.any_map, Option.map_map]
  refine ite_congr (congrArg (· = true) (congrArg _ (funext fun x => by cases x <;> rfl))) (fun _ => rfl) fun _ => congrArg (Option.map · _) (funext fun x => ?_)
  simp only [comp_def, up_list, up_tagIn, show (upLink l₀).received (upCut x) false = l₀.received x false from funext fun j => up_received l₀ x j false]
  rfl
variable (N : Setting G V) (driver : MoulinMajority.Sessions.Driver (G.static C) V)
theorem up_settingTask (pub parts) : N.task (pub.map (·.up)) parts = ((N.static C driver).task pub parts).map (·.up) := by
  unfold Setting.task MoulinMajority.Sealed.OnBytes.Setting.task
  split
  swap
  · split
    · rename_i n; exact (n _ _ _ _ _ _ _ rfl).elim
    · rfl
  simp only [List.find?_map, Option.bind_map, Option.map_bind, comp_def, apply_ite (Option.map _)]
  refine congrArg (Option.bind _) (funext fun key => ite_congr rfl (fun _ => ?_) fun _ => rfl)
  split
  iterate 2 rename_i e; simp only [e]; split_ifs <;> rfl
  split
  · rename_i e n _; exact (n _ _ e rfl).elim
  · rename_i e _ n; exact (n _ _ _ _ e rfl).elim
  · rfl
theorem wires_match : WiresMatch (N.static C driver).wire N.wire where
  code t i past y := by
    have z {n n' : ℕ} {y y' : Bytes} (e : n = n') (e' : y = y') : (List.ofFn fun k : Fin n => y.getD k 0) = List.ofFn fun k : Fin n' => y'.getD k 0 := by subst e e'; rfl
    refine z ?_ ?_
    · simp only [Setting.wire, MoulinMajority.Sealed.OnBytes.Setting.wire, up_linkAt, List.length_map, up_audits]
      exact congrArg (fun y : Bytes => min y.length _) (up_body _ {} ..)
    · rw [up_linkAt, List.length_map]; exact up_body ..
  task := up_settingTask N driver
  nonces t := funext fun y => by
    show (commonCut t.up (([.nonces] : List (MoulinMajority.Field (G.static C))).map upField) y).map _ = (MoulinMajority.Sealed.OnBytes.commonCut t [.nonces] y).map _
    rw [up_commonCut, Option.map_map]
    exact congrArg (Option.map · _) (funext₂ fun x j => congrArg (block 64 · 0) (up_cutBytes x j))
  word t := funext fun y => by
    show (commonCut t.up (roundAt t.up 2).2 y).elim [] _ = (MoulinMajority.Sealed.OnBytes.commonCut t (MoulinMajority.Sealed.OnBytes.roundAt t 2).2 y).elim [] _
    rw [up_roundAt, up_commonCut]
    cases MoulinMajority.Sealed.OnBytes.commonCut t _ y
    exacts [rfl, up_cutWord _]
  common := up_commonAt
  own t := by
    funext d i e y
    let l₀ : MoulinMajority.Link (G.static C) := { MoulinMajority.Sealed.OnBytes.linkAt t d i with last := { entry := fun _ => e } }
    have : ({ linkAt t.up d i with last := { entry := fun _ => e } } : Link G) = upLink l₀ := by rw [up_linkAt]; rfl
    show (ownCut { linkAt t.up d i with last := { entry := fun _ => e } } y).map (fun x =>
      (({ linkAt t.up d i with last := { entry := fun _ => e } } : Link G).received x, tagIn x)) = (MoulinMajority.Sealed.OnBytes.ownCut l₀ y).map fun x => (l₀.received x, MoulinMajority.Sealed.OnBytes.tagIn x)
    rw [this, up_ownCut, Option.map_map]
    exact congrArg (Option.map · _) (funext fun x => Prod.ext (funext₂ fun b j => up_received l₀ x j b) (up_tagIn x))
  tagged := up_taggedAt
  untagged := rfl
  entries := up_entriesAt
  listed f := funext fun x => by
    simp only [Setting.wire, MoulinMajority.Sealed.OnBytes.Setting.wire, up_linkOf, up_fields, List.flatMap_map, show f.up.task = f.task.up from rfl, up_partyList]
    exact congrArg (List.flatMap · _) (funext fun j => congrArg (List.flatMap · _) (funext fun y => congrArg (pack · _) (up_fieldEntry ..)))
  unlisted t := by simp only [Setting.wire, MoulinMajority.Sealed.OnBytes.Setting.wire, up_parties, up_partyList]
  dealt f i b := funext fun o => (congrArg (body · _ _ _) (up_linkOf f i)).trans (up_body ..)
  clear f i b := funext fun o => (congrArg (body · _ _ _) (up_linkOf f i)).trans (up_body ..)
theorem static_matches : Matches (N.static C driver).form N.form := ⟨fun _ => rfl, wires_match N driver⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
