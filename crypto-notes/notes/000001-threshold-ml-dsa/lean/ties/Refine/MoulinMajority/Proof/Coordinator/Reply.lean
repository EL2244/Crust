import Refine.MoulinMajority.Proof.Coordinator.Relay
import Refine.MoulinMajority.Statement.Coordinator
open MoulinMajority MoulinMajority.ByteBlame
/-! # The reply -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {m : Party G → ByteBlame.Parts G} {f : MoulinMajority.Field G} {n : ℕ} {j : Party G}

/-- What field number n adds to the common part and to the part of party j. -/
def commonAt (l : Link G) (m : Party G → ByteBlame.Parts G) (word : Common.Bytes) (x : MoulinMajority.Field G × ℕ) : Common.Bytes := match x.1 with
  | .sum s F => MoulinMajority.pack F (s.map fun j => MoulinMajority.unpack F (entryOf (m j) x.2)).sum
  | .word _ | .image _ | .clear _ => word
  | f => if isListed f then (f.senders l.task).flatMap fun j => entryOf (m j) x.2 else []
def ownAt (l : Link G) (m : Party G → ByteBlame.Parts G) (given : Bool → Party G → Vals) (j : Party G) (x : MoulinMajority.Field G × ℕ) : Common.Bytes := match x.1 with
  | .packed e => givenTo l given j e
  | f => handedBy l.task f m x.2 (f.senders l.task) j
theorem mem_zipIdx {x : MoulinMajority.Field G × ℕ} (h : x ∈ l.fields.zipIdx) : l.fields[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 h
theorem head_listed (h : Parted l j (m j)) (hf : l.fields[n]? = some f) (hj : j ∈ f.senders l.task) (hl : isListed f ∨ isValued f) :
    ((m j)[n]?.elim [] (·.2)).headD [] = entryOf (m j) n := by
  by_cases hv : isValued f
  · exact (h.entry_values hf hj hv).2
  · obtain ⟨y, e, a⟩ := h.at hf
    cases f <;> simp [isListed, isValued] at hl hv
    simp only [formK, sentForm, hj, not_true, if_false] at a
    cases a with | cons a r => cases r; simp [entryOf, e, entryPart, isTagged]
theorem formedAll_parts (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) (word given) :
    (formedAll l m word given).common = l.fields.zipIdx.flatMap (commonAt l m word) ∧
      ∀ j, (formedAll l m word given).own j = l.fields.zipIdx.flatMap (ownAt l m given j) := by
  refine ⟨List.flatMap_congr fun x hx => ?_, fun j => List.flatMap_congr fun x hx => ?_⟩
  · obtain ⟨f, n⟩ := x
    have hf := mem_zipIdx hx
    have s := (ok.senders f (List.mem_of_getElem? hf)).2
    have e (hl : isListed f ∨ isValued f) : ∀ j ∈ f.senders l.task, ((m j)[n]?.elim [] (·.2)).headD [] = entryOf (m j) n :=
      fun j hj => head_listed (hm j (s hj)) hf hj hl
    cases f <;> first
      | rfl
      | exact List.flatMap_congr (e (.inl rfl))
      | exact congrArg (fun x => MoulinMajority.pack _ (List.sum x)) (List.map_congr_left fun j hj => by rw [e (.inr rfl) j hj])
  · obtain ⟨f, n⟩ := x
    cases f <;> first | rfl | simp [ownAt, Field.sources]
theorem givenTo_fits (l : Link G) (given j e) : FitsPiece ((Field.packed e).pieceAt l.task j) (givenTo l given j e) := by
  have key : ∀ (V : List (Bool × Bool × ℕ)) (c : Bool × Bool × ℕ → ℕ) (y : Bool × Bool × ℕ → Vals), ∃ v,
      V.flatMap (fun x => MoulinMajority.pack [(x.2.1, c x)] (y x)) = MoulinMajority.pack (V.map fun x => (x.2.1, c x)) v := by
    intro V c y
    induction V with
    | nil => exact ⟨0, rfl⟩
    | cons x V ih =>
      obtain ⟨v, e⟩ := ih
      refine ⟨cat (span (x.2.1, c x)) (y x) v, ?_⟩
      rw [List.flatMap_cons, e, List.map_cons]
      refine Eq.trans ?_ (pack_append [(x.2.1, c x)] _ _).symm
      congr 1
      · exact Byte.pack_congr _ _ _ (fun i hi => by simp_all [cat, Form.span]) fun i hi => by simp_all [cat, Form.span]
      · congr 1; funext k; simp [skip, cat, Form.span]
  obtain ⟨v, e'⟩ := key (vectors l.task e) (fun x => (gotAt l.task j e x).length) fun x y => given x.1 j ((gotAt l.task j e x).getD y 0)
  exact ⟨v, [], by rw [List.append_nil]; exact e', rfl⟩
/-- Each part of field n fits its form. -/
theorem commonAt_fits (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) (hf : l.fields[n]? = some f) :
    ∃ q, q.flatten = commonAt l m word (f, n) ∧ List.Forall₂ FitsPiece (f.common l.task) q ∧
      (isListed f → q = (f.senders l.task).map fun j => entryOf (m j) n) ∧ (isWord f → q = [word]) := by
  have hm' := List.mem_of_getElem? hf
  have s := (ok.senders f hm').2
  have lst (hl : isListed f) (φ : Party G → Form × ℕ) (e : ∀ j ∈ f.senders l.task, entryPart f (formK l j f) = [φ j]) :
      List.Forall₂ FitsPiece ((f.senders l.task).map φ) ((f.senders l.task).map fun j => entryOf (m j) n) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j hj
    obtain ⟨y, ey, a⟩ := (hm j (s hj)).at hf
    have b := (Forall₂.entryPart (f := f) a).1
    rw [e j hj] at b
    simp only [entryOf, ey, Option.elim]
    generalize entryPart f y = q at b
    cases b with | cons b r => cases r; simpa using b
  have wd (hr : routeOf f = .Word) {x} (e : f.common l.task = [x]) : List.Forall₂ FitsPiece (f.common l.task) [word] :=
    e ▸ .cons (hw f hm' hr x (by simp [e])) .nil
  cases f
  case nonces => exact ⟨_, List.flatMap_def.symm, lst rfl _ fun j hj => by simp [entryPart, isTagged, formK, sentForm, hj], fun _ => rfl, nofun⟩
  case list => exact ⟨_, List.flatMap_def.symm, lst rfl _ fun j hj => entryPart_valued rfl hj, fun _ => rfl, nofun⟩
  case echo => exact ⟨_, List.flatMap_def.symm, lst rfl _ fun j hj => entryPart_valued rfl hj, fun _ => rfl, nofun⟩
  case sum s' F => exact ⟨[commonAt l m word (.sum s' F, n)], by simp, .cons ⟨_, [], (List.append_nil _).symm, rfl⟩ .nil, nofun, nofun⟩
  case word | image | clear => exact ⟨[word], by simp [commonAt], wd rfl rfl, nofun, fun _ => rfl⟩
  all_goals exact ⟨[], rfl, .nil, nofun, nofun⟩
theorem ownAt_fits (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) (given j) (hf : l.fields[n]? = some f) :
    ∃ q, q.flatten = ownAt l m given j (f, n) ∧ List.Forall₂ FitsPiece ((f.sources l.task j).map (f.pieceAt l.task ·)) q := by
  by_cases hp : ∃ e, f = .packed e
  · obtain ⟨e, rfl⟩ := hp
    exact ⟨[_], by simp [ownAt], .cons (givenTo_fits l given j e) .nil⟩
  have s := (ok.senders f (List.mem_of_getElem? hf)).2
  have e1 : f.sources l.task j = (f.senders l.task).filter (j ∈ f.targets l.task ·) := by cases f <;> first | rfl | exact absurd ⟨_, rfl⟩ hp
  have e2 : ownAt l m given j (f, n) = handedBy l.task f m n (f.senders l.task) j := by cases f <;> first | rfl | exact absurd ⟨_, rfl⟩ hp
  have e3 (i) : f.pieceAt l.task i = f.piece l.task := by cases f <;> first | rfl | exact absurd ⟨_, rfl⟩ hp
  refine ⟨_, List.flatMap_def.symm.trans e2.symm, ?_⟩
  rw [e1, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i hi
  obtain ⟨a, b⟩ := List.mem_filter.1 hi
  exact e3 i ▸ pieceFor_size (hm i (s a)) hf a (by simpa using b)
theorem sizeOf'_map_le {α : Type} (L : List α) (φ : α → Form × ℕ) {b : ℕ} (h : ∀ x ∈ L, (φ x).1.size + (φ x).2 ≤ b) : sizeOf' (L.map φ) ≤ b * L.length := by
  induction L with
  | nil => simp [sizeOf']
  | cons x L ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [sizeOf', List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *; omega
theorem common_le (ok : RoundOk l) (hf : f ∈ l.fields) : sizeOf' (f.common l.task) ≤ 2 ^ 40 := by
  have sl := senders_le ok hf
  have sm := fun j => (ok.small f hf j).2.1
  have lst (e : f.common l.task = (f.senders l.task).map fun j => (f.entry l.task j, 0)) (hv : isValued f) (hv' : ∀ j, valueForm l.task j f = f.entry l.task j) :
      sizeOf' (f.common l.task) ≤ 2 ^ 40 := by
    have := sizeOf'_map_le (f.senders l.task) (fun j => (f.entry l.task j, 0)) (b := 2 ^ 32) fun j _ => by
      have := sm j; rwa [shape_valued hv, hv', shapeSize_inl] at this
    rw [e]; omega
  cases f
  case nonces =>
    have := sizeOf'_map_le (l.task.partyList ++ l.task.receiverList) (fun _ => (([], 64) : Form × ℕ)) (b := 64) fun _ _ => le_rfl
    exact this.trans (by simp only [Field.senders] at sl; omega)
  case list | echo => exact lst rfl rfl fun _ => rfl
  case sum => have := sm l.party; simp only [entryShape, shapeSize_inl] at this; simp only [Field.common, sizeOf']; simp; omega
  case word | image | clear => have := sm l.party; simp [entryShape, shapeSize, Field.common, sizeOf', Form.size] at this ⊢; omega
  all_goals simp [Field.common, sizeOf']
theorem own_le (ok : RoundOk l) (hf : f ∈ l.fields) (j) : sizeOf' ((f.sources l.task j).map (f.pieceAt l.task ·)) ≤ 2 ^ 40 := by
  have sl := senders_le ok hf
  have := sizeOf'_map_le (f.sources l.task j) (f.pieceAt l.task ·) (b := 2 ^ 32) fun i _ => (ok.small f hf i).2.2.2
  have : (f.sources l.task j).length ≤ 256 := by
    unfold Field.sources; split
    exacts [by simp, (List.length_filter_le ..).trans sl]
  omega
theorem flatMap_le {α : Type} {L : List α} {g : α → Common.Bytes} {b : ℕ} (h : ∀ x ∈ L, (g x).length ≤ b) : (L.flatMap g).length ≤ b * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have := ih fun y hy => h y (by simp [hy])
    have := h x (by simp)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem commonAt_le (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) {x} (hx : x ∈ l.fields.zipIdx) :
    (commonAt l m word x).length ≤ 2 ^ 40 := by
  obtain ⟨q, e, a, -⟩ := commonAt_fits ok hm hw (mem_zipIdx hx)
  rw [← e, fits_size a]; exact common_le ok (List.mem_of_getElem? (mem_zipIdx hx))
theorem ownAt_le (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) (given j) {x} (hx : x ∈ l.fields.zipIdx) :
    (ownAt l m given j x).length ≤ 2 ^ 40 := by
  obtain ⟨q, e, a⟩ := ownAt_fits ok hm given j (mem_zipIdx hx)
  rw [← e, fits_size a]; exact own_le ok (List.mem_of_getElem? (mem_zipIdx hx)) j
/-- The loop that appends each given piece. -/
theorem give_loop (s : Sound l.task) {pieces : Slice (alloc.vec.Vec U8)} {ψ : Party G → Common.Bytes} (hp : owned pieces.val = l.task.partyList.map ψ) (hn : l.task.receivers = ∅)
    {ps : alloc.vec.Vec (alloc.vec.Vec U8)} {φ} (h : Rows l.task ps.val φ) (hb : ∀ j ∈ partyList l.task, (φ j).length + (ψ j).length ≤ 2 ^ 60) :
    wire.reply_loop0_loop0 ⟨0#usize, pieces.len⟩ pieces ps ⦃ r => Rows l.task r.val fun j => φ j ++ ψ j ⦄ := by
  have hw := s.max
  have so : partyList l.task = l.task.partyList := by simp [partyList, Task.receiverList, hn]
  have len : pieces.val.length = (partyList l.task).length := by simpa [owned, so] using congrArg List.length hp
  unfold wire.reply_loop0_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => Rows l.task v.val fun j => φ j ++ if j ∈ (partyList l.task).take k then ψ j else [])
    _ 0#usize pieces.len _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' v hk ek hv
    have hk' : k.val < (partyList l.task).length := by simpa [← len] using hk
    have hj := List.getElem_mem hk'
    obtain ⟨pj, ev⟩ := hv.at hj
    have pk := s.placeOf_at hk'
    rw [if_neg (not_mem_take s.nodup hk'), List.append_nil] at ev
    simp only [pk] at pj ev
    have eg : bytes (pieces.val[k.val]'(len ▸ hk')).val = ψ (partyList l.task)[k.val] := by
      have := congrArg (·[k.val]?) hp
      simpa [owned, ← so, hk', len ▸ hk'] using this
    simp only [wire.reply_loop0_loop0.body, ek, bind_tc_ok]
    step as ⟨a, back, ea, eb⟩
    step as ⟨y, ey⟩
    refine spec_bind (extend_spec a y.deref ?_) fun a2 e2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := hb _ hj
      rw [deref_val, ← bytes_length, ← bytes_length y.val, ea, ey, ev, eg]; omega
    have := hv.set s hj a2
    rw [pk] at this
    rw [show (back a2).val = v.val.set k.val a2 by simp [eb]]
    refine this.congr fun j _ => ?_
    simp only [Function.update_apply, mem_take_succ hk']
    by_cases x : j = (partyList l.task)[k.val]
    · rw [if_pos x, if_pos (.inr x), e2, deref_val, bytes_append, ea, ey, ev, eg, x]
    · rw [if_neg x]; simp only [x, or_false]
  · intro it it' v ek hv
    simp only [wire.reply_loop0_loop0.body, ek, bind_tc_ok]
    rw [show pieces.len.val = (partyList l.task).length by simpa using len, List.take_length] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv.congr fun j hj => by rw [if_pos hj]⟩
/-- reply forms the model's reply. words holds the word if the round has a field for it, and pieces what a packed field gives. -/
theorem reply_spec (ok : RoundOk l) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) {g : group.Group} (hg : GroupIs g l.task)
    {cuts : Slice wire.Cut} (hc : CutsAre l cuts.val m) {words pieces : Slice (alloc.vec.Vec U8)} {word : Common.Bytes} {given : Bool → Party G → Vals}
    (hw : (∃ f ∈ l.fields, routeOf f = .Word) → owned words.val = [word] ∧ WordFits l word)
    (hp : ∀ e, .packed e ∈ l.fields → l.task.receivers = ∅ ∧ owned pieces.val = l.task.partyList.map fun j => givenTo l given j e) :
    wire.reply fields g cuts words pieces ⦃ r => ReplyIs l.task r (formedAll l m word given) ⦄ := by
  have mx := ok.sound.max
  have few := ok.few
  have hm := hc.parted
  have wf : WordFits l word := fun f a b => (hw ⟨f, a, b⟩).2 f a b
  obtain ⟨c1, c2⟩ := formedAll_parts ok hm word given
  unfold wire.reply wire.reply_loop0
  refine spec_bind hg.size_spec fun sz esz => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ sz (vec_clone _)) fun p0 e0 => ?_
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
      bytes s.1.val = (l.fields.zipIdx.take k).flatMap (commonAt l m word) ∧
      Rows l.task s.2.1.val (fun j => (l.fields.zipIdx.take k).flatMap (ownAt l m given j)) ∧ s.2.2.val = ((l.fields.take k).filter isWord).length)
    (fun r => bytes r.1.val = l.fields.zipIdx.flatMap (commonAt l m word) ∧ Rows l.task r.2.val fun j => l.fields.zipIdx.flatMap (ownAt l m given j))
    0#usize fields.len _ (by simp) ⟨rfl, ?_, rfl⟩ ?_ ?_) fun ⟨a, b⟩ h =>
      (spec_ok _).2 ⟨h.1.trans c1.symm, show Rows l.task b.val _ from h.2.congr fun j _ => (c2 j).symm⟩
  · simp only [Rows, e0.1, esz, List.map_replicate]
    exact (List.map_const' ..).symm
  · rintro k it it' ⟨o, ps, wd⟩ hk ek ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk' : k.val < l.fields.length := by simpa [← hf.length_eq] using hk
    have ef := List.getElem?_eq_getElem hk'
    obtain ⟨q, hc'⟩ := forall₂_at hf ef
    generalize l.fields[k.val] = f at ef hc'
    have hm' := List.mem_of_getElem? ef
    have z1 : l.fields.zipIdx.take (k.val + 1) = l.fields.zipIdx.take k.val ++ [(f, k.val)] := by
      rw [List.take_add_one, List.getElem?_zipIdx, ef]; simp
    have z2 : l.fields.take (k.val + 1) = l.fields.take k.val ++ [f] := by rw [List.take_add_one, ef]; rfl
    have sub := List.take_subset k.val l.fields.zipIdx
    have tk : (l.fields.zipIdx.take k.val).length ≤ 8 := by simp; omega
    have lo : o.val.length ≤ 2 ^ 43 := by
      have := flatMap_le (g := commonAt l m word) fun x hx => commonAt_le ok hm wf (sub hx)
      rw [← bytes_length, h1]; omega
    have lp (j) : ((l.fields.zipIdx.take k.val).flatMap (ownAt l m given j)).length ≤ 2 ^ 43 := by
      have := flatMap_le (g := ownAt l m given j) fun x hx => ownAt_le ok hm given j (sub hx)
      omega
    have hx : (f, k.val) ∈ l.fields.zipIdx := List.mem_zipIdx_iff_getElem?.2 ef
    have fin {o1 : alloc.vec.Vec U8} {ps1 : alloc.vec.Vec (alloc.vec.Vec U8)} {wd1 : Usize} (a : Common.Bytes) (b : Party G → Common.Bytes) (e1 : bytes o1.val = bytes o.val ++ a)
        (e2 : Rows l.task ps1.val fun j => (l.fields.zipIdx.take k.val).flatMap (ownAt l m given j) ++ b j)
        (e3 : wd1.val = wd.val + if isWord f then 1 else 0)
        (e4 : a ++ (if isListed f then (f.senders l.task).flatMap fun j => entryOf (m j) k.val else []) = commonAt l m word (f, k.val))
        (e5 : ∀ j, b j ++ handedBy l.task f m k.val (f.senders l.task) j = ownAt l m given j (f, k.val)) :
        (do let (common2, s1) ← wire.relay fields.val[k.val] g cuts k o1 ps1.slice
            Result.ok (cont (it', common2, (⟨s1⟩ : alloc.vec.Vec _), wd1)) : Result (ControlFlow _ (alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ bytes s'.1.val = (l.fields.zipIdx.take (k.val + 1)).flatMap (commonAt l m word) ∧
            Rows l.task s'.2.1.val (fun j => (l.fields.zipIdx.take (k.val + 1)).flatMap (ownAt l m given j)) ∧
            s'.2.2.val = ((l.fields.take (k.val + 1)).filter isWord).length ⦄ := by
      have b1 := commonAt_le ok hm wf hx
      refine spec_bind (wire_relay_spec ok ef hc' hg hc rfl o1 ?_ (ps := ps1.slice) e2 fun j _ => ?_) fun ⟨o2, s2⟩ ⟨r1, r2⟩ => ?_
      · rw [← e4, List.length_append] at b1
        rw [← bytes_length, e1, List.length_append, bytes_length]; omega
      · have b2 := ownAt_le ok hm given j hx
        have := lp j
        rw [← e5, List.length_append] at b2
        rw [List.length_append]; omega
      refine (spec_ok _).2 ⟨_, rfl, ?_, r2.congr fun j _ => ?_, ?_⟩
      · rw [r1, e1, h1, z1, List.flatMap_append, List.append_assoc, e4]; simp
      · rw [z1, List.flatMap_append, List.append_assoc, e5]; simp
      · rw [z2, List.filter_append, List.length_append, ← h3]; dsimp only; rw [e3]; cases x : isWord f <;> simp [x]
    simp only [wire.reply_loop0.body, ek, bind_tc_ok]
    step as ⟨c, ec⟩
    subst ec
    simp only [route_eq, bind_tc_ok, hc'.route, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have plain := h2.congr (ψ := fun j => (l.fields.zipIdx.take k.val).flatMap (ownAt l m given j) ++ []) fun j _ => (List.append_nil _).symm
    have wordcase (hr : routeOf f = .Word) (iw : isWord f) (e4 : commonAt l m word (f, k.val) = word) (nl : isListed f = false)
        (e5 : ∀ j, handedBy l.task f m k.val (f.senders l.task) j = ownAt l m given j (f, k.val)) : (do
          let v ← words.index_usize wd
          let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o v.deref
          let word1 ← wd + 1#usize
          let (common2, s1) ← wire.relay fields.val[k.val] g cuts k common1 ps.slice
          Result.ok (cont (it', common2, (⟨s1⟩ : alloc.vec.Vec _), word1)) : Result (ControlFlow _ (alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)))) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ bytes s'.1.val = (l.fields.zipIdx.take (k.val + 1)).flatMap (commonAt l m word) ∧
            Rows l.task s'.2.1.val (fun j => (l.fields.zipIdx.take (k.val + 1)).flatMap (ownAt l m given j)) ∧
            s'.2.2.val = ((l.fields.take (k.val + 1)).filter isWord).length ⦄ := by
      obtain ⟨w1, -⟩ := hw ⟨f, hm', hr⟩
      have w0 : wd.val = 0 := by
        rw [h3, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro f' hf'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
        have hi' : i < k.val ∧ i < l.fields.length := by simp at hi; omega
        rw [List.getElem_take, once_first (once_told ok).2 ef iw hi'.1 (List.getElem?_eq_getElem hi'.2)]; simp
      have wl : words.val.length = 1 := by simpa [owned] using congrArg List.length w1
      have b1 := commonAt_le ok hm wf hx
      step as ⟨v, ev⟩
      have ev : bytes v.val = word := by
        have := congrArg (·[0]?) w1
        simpa [owned, ev, w0, wl] using this
      refine spec_bind (extend_spec o v.deref (by rw [deref_val, ← bytes_length v.val, ev, ← e4]; omega)) fun o1 e1 => ?_
      step as ⟨w', ew⟩
      exact fin word (fun _ => []) (by rw [e1, bytes_append, deref_val, ev]) plain (by simp [ew, iw]) (by simp [nl, e4]) e5
    cases f <;> simp only [routeOf, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
    case sum s M =>
      refine spec_bind (write_sum_spec ok ef hc' hc rfl o (by omega)) fun o1 e1 => ?_
      exact fin _ (fun _ => []) e1 plain rfl (List.append_nil _) fun _ => rfl
    case word | image | clear => exact wordcase rfl rfl rfl rfl fun _ => rfl
    case packed e =>
      refine spec_bind (give_loop ok.sound (hp e hm').2 (hp e hm').1 h2 fun j _ => ?_) fun ps1 e1 => ?_
      · have := lp j
        have := ownAt_le ok hm given j hx
        simp only [ownAt] at this; omega
      exact fin [] _ (List.append_nil _).symm e1 rfl rfl fun j => by simp [ownAt, handedBy, Field.targets]
    all_goals exact fin [] (fun _ => []) (List.append_nil _).symm plain rfl rfl fun _ => rfl
  · rintro it it' ⟨o, ps, wd⟩ ek ⟨h1, h2, -⟩
    simp only [wire.reply_loop0.body, ek, bind_tc_ok]
    rw [show fields.len.val = l.fields.zipIdx.length by simpa using hf.length_eq, List.take_length] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem view_ext {a b : ByteBlame.View G} (h1 : a.common = b.common) (h2 : a.own = b.own) (h3 : a.said = b.said) : a = b := by
  cases a; cases b; simp_all
theorem formedAll_eq (h : ∀ s t, Field.ciphertexts s t ∉ l.fields) (word given) : formedAll l m word given = ByteBlame.formReply l m word given := by
  refine view_ext rfl (funext fun j => ?_) rfl
  refine List.flatMap_congr fun ⟨f, n⟩ hx => ?_
  cases f <;> first | rfl | exact absurd (List.mem_of_getElem? (mem_zipIdx hx)) (h _ _)
theorem mem_tail {α : Type} {L : List (List α)} {n : ℕ} {x : α} (h : x ∈ L.getD (n + 1) []) : ∃ y ∈ L.tail, x ∈ y := by
  cases L with
  | nil => cases h
  | cons a L =>
    by_cases c : n < L.length
    · exact ⟨L[n], List.getElem_mem c, by simpa [c] using h⟩
    · rw [List.getD_cons_succ, List.getD_eq_default _ _ (by omega)] at h; cases h
theorem formedAll_keying (h : l.task.attempts = 0) (s : Sound l.task) (hz : l.attempts = 0) (given) : formedAll l m [] given = formedK l m := by
  have e : l.fields = l.task.rounds.getD l.n [] := if_pos hz
  have key : ∀ n, ∀ f ∈ l.task.rounds.getD n [], (∀ e, f ≠ .packed e) ∧ (n ≠ 0 → ∀ s t, f ≠ .ciphertexts s t) ∧ (n = 0 → f = .nonces ∨ ∃ s t, f = .ciphertexts s t) := by
    intro n f hf
    have ne := mt s.attempts_ne.2 (not_not.2 h)
    rcases et : l.task with ρ | ⟨S, key, K, k, w⟩ | ⟨S, key, ρ⟩ <;> rw [et] at hf ne
    on_goal 2 => exact absurd (by unfold kindOf; dsimp only; split <;> simp) ne
    all_goals
      rcases n with _ | n
      · simp [Task.rounds] at hf; rcases hf with rfl | rfl | rfl <;> simp
      · obtain ⟨fs, h1, h2⟩ := mem_tail hf
        have all : ∀ fs ∈ l.task.rounds.tail, ∀ f ∈ fs, (∀ e, f ≠ .packed e) ∧ ∀ s t, f ≠ .ciphertexts s t := by
          rw [et]
          simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons,
            List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ne_eq, reduceCtorEq, not_false_eq_true]
        exact ⟨(all fs (et ▸ h1) f h2).1, fun _ => (all fs (et ▸ h1) f h2).2, nofun⟩
  unfold formedK
  split
  · rename_i h0
    rw [formedAll_eq fun s t x => (key _ _ (e ▸ x)).2.1 h0 s t rfl]
    refine view_ext rfl (funext fun j => ?_) rfl
    refine List.flatMap_congr fun ⟨f, n⟩ hx => ?_
    cases f <;> first | rfl | exact absurd rfl ((key _ _ (e ▸ List.mem_of_getElem? (mem_zipIdx hx))).1 _)
  · rename_i h0
    refine view_ext rfl (funext fun j => ?_) rfl
    refine List.flatMap_congr fun ⟨f, n⟩ hx => ?_
    rcases (key _ _ (e ▸ List.mem_of_getElem? (mem_zipIdx hx))).2.2 (not_not.1 h0) with rfl | ⟨s, t, rfl⟩
    · simp [Field.sources, Field.targets]
    · rfl
/-- The common part of a reply has fewer than 2 ^ 32 bytes. -/
def Short (l : Link G) : Prop := sizeOf' (l.fields.flatMap (·.common l.task)) < 2 ^ 32
theorem fits_fields {ψ : MoulinMajority.Field G → List (Form × ℕ)} {g : MoulinMajority.Field G × ℕ → Common.Bytes}
    (h : ∀ x ∈ l.fields.zipIdx, ∃ q, q.flatten = g x ∧ List.Forall₂ FitsPiece (ψ x.1) q) :
    (cutBy (l.fields.flatMap ψ) (l.fields.zipIdx.flatMap g)).isSome ∧ (l.fields.zipIdx.flatMap g).length = sizeOf' (l.fields.flatMap ψ) ∧
      l.fields.map (fun f => sizeOf' (ψ f)) = (l.fields.zipIdx.map g).map List.length := by
  have e : l.fields = l.fields.zipIdx.map (·.1) := (List.zipIdx_map_fst ..).symm
  have key : ∀ L : List (MoulinMajority.Field G × ℕ), (∀ x ∈ L, ∃ q, q.flatten = g x ∧ List.Forall₂ FitsPiece (ψ x.1) q) →
      ∃ q, q.flatten = L.flatMap g ∧ List.Forall₂ FitsPiece ((L.map (·.1)).flatMap ψ) q := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons x L ih =>
      obtain ⟨q, a, b⟩ := hL x (by simp)
      obtain ⟨q', a', b'⟩ := ih fun y hy => hL y (by simp [hy])
      exact ⟨q ++ q', by simp [a, a'], List.rel_append b b'⟩
  obtain ⟨q, a, b⟩ := key _ h
  rw [← e] at b
  refine ⟨by rw [cutBy_iff.2 ⟨a, b⟩]; rfl, by rw [← a, fits_size b], ?_⟩
  conv_lhs => rw [e]
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨q, a, b⟩ := h x hx
  simp only [Function.comp, ← a, fits_size b]
theorem common_fits (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) :
    ∀ x ∈ l.fields.zipIdx, ∃ q, q.flatten = commonAt l m word x ∧ List.Forall₂ FitsPiece (x.1.common l.task) q := fun x hx =>
  have ⟨q, a, b, _⟩ := commonAt_fits ok hm hw (mem_zipIdx hx); ⟨q, a, b⟩
/-- The reply fits the forms at each party. -/
theorem formed_cuts (ok : RoundOk l) (sh : Short l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) (given)
    (j : Party G) : let v := formedAll l m word given
    (({ l with party := j } : Link G).cut v.common (v.own j)).isSome ∧ v.common.length < 2 ^ 32 ∧ (v.own j).length < 2 ^ 48 := by
  obtain ⟨c1, c2⟩ := formedAll_parts ok hm word given
  obtain ⟨a1, a2, -⟩ := fits_fields (common_fits ok hm hw)
  obtain ⟨b1, -⟩ := fits_fields (l := l) (ψ := fun f => (f.sources l.task j).map (f.pieceAt l.task ·)) fun _ hx => ownAt_fits ok hm given j (mem_zipIdx hx)
  have := flatMap_le (g := ownAt l m given j) fun x hx => ownAt_le ok hm given j hx
  have few := ok.few
  dsimp only
  rw [c1, c2]
  exact ⟨(cut_isSome _ _ _).2 ⟨a1, b1⟩, a2 ▸ sh, by rw [List.length_zipIdx] at this; omega⟩
theorem common_slice (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) (given)
    (hf : l.fields[n]? = some f) : sliceAt (commonSizes l) n (formedAll l m word given).common = commonAt l m word (f, n) := by
  rw [(formedAll_parts ok hm word given).1, commonSizes, (fits_fields (common_fits ok hm hw)).2.2, List.flatMap_def, sliceAt_flatten,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hf]
  simp
theorem flatMap_inj {α : Type} {a b : α → Common.Bytes} : ∀ {L : List α}, (∀ x ∈ L, (a x).length = (b x).length) → L.flatMap a = L.flatMap b →
    ∀ x ∈ L, a x = b x
  | [], _, _, _, h => nomatch h
  | y :: L, hl, e, x, hx => by
    obtain ⟨e1, e2⟩ := List.append_inj e (hl y (by simp))
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [e1, flatMap_inj (fun z hz => hl z (by simp [hz])) e2 x hx]
/-- The listed entries of the reply are those of the messages. -/
theorem formed_bytes (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) {given p x}
    (hx : l.cut (formedAll l m word given).common p = some x) {n : ℕ} {f : MoulinMajority.Field G} (hf : l.fields[n]? = some f) (hl : isListed f)
    {j : Party G} (hj : j ∈ f.senders l.task) : x.bytes j = entryOf (m j) n := by
  have hm' := List.mem_of_getElem? hf
  have e := (listed_slice ok hx hf hl).symm.trans (common_slice ok hm hw given hf)
  have e' : commonAt l m word (f, n) = (f.senders l.task).flatMap fun j => entryOf (m j) n := by cases f <;> first | rfl | simp [isListed] at hl
  refine flatMap_inj (fun i hi => ?_) (e.trans e') j hj
  rw [bytes_size ok hx hm' hl hi, ((hm i ((ok.senders f hm').2 hi)).entry_size hf).1]
  by_cases hv : isValued f
  · rw [entryPart_valued hv hi, shape_valued hv, shapeSize_inl]; simp [sizeOf']
  · cases f <;> simp [isListed, isValued] at hl hv
    simp [entryPart, isTagged, formK, sentForm, hi, sizeOf', Form.size, entryShape, shapeSize]
theorem formed_word (ok : RoundOk l) (hm : ∀ j ∈ partyList l.task, Parted l j (m j)) {word : Common.Bytes} (hw : WordFits l word) {given p x}
    (hx : l.cut (formedAll l m word given).common p = some x) {n : ℕ} (hf : .word n ∈ l.fields) : x.word = word := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hf
  exact (word_slice ok hx hk).1.symm.trans (common_slice ok hm hw given hk)
theorem integer_le4 {n : ℕ} (h : n < 2 ^ 32) : integer (Rust.le 4 n) = n := by
  have : ∀ y : Common.Bytes, integer y = number y := fun y => by
    induction y with
    | nil => rfl
    | cons a y ih => rw [number_cons, ← ih]; simp [integer]
  rw [this, number_le, Nat.mod_eq_of_lt (by omega)]
theorem unframe_le {a b : Common.Bytes} (h : a.length < 2 ^ 32) : unframe (Rust.le 4 a.length ++ a ++ b) = (a, b) := by
  unfold unframe
  rw [List.append_assoc, List.take_left' (le_length ..), List.drop_left' (le_length ..), integer_le4 h, List.take_left, List.drop_left]
theorem shared_bytes (out : wire.Reply) (h : out.common.val.length < 2 ^ 32) (hw : Usize.max = 2 ^ 64 - 1) :
    out.shared ⦃ r => bytes r.val = Rust.le 4 out.common.val.length ++ bytes out.common.val ⦄ := by
  unfold wire.Reply.shared
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun v ev => ?_
  have lv : v.val.length = 4 := by rw [ev]; simp
  refine spec_mono (extend_spec v _ (by rw [deref_val]; omega)) fun r er => ?_
  rw [er, bytes_append, deref_val, ev, to_slice_val, u32_to_le]
  congr 2
  simp only [UScalar.cast_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  exact Nat.mod_eq_of_lt h
theorem shared_spec (out : wire.Reply) (h : out.common.val.length < 2 ^ 32) (hw : Usize.max = 2 ^ 64 - 1) :
    out.shared ⦃ r => unframe (bytes r.val) = (bytes out.common.val, []) ⦄ :=
  spec_mono (shared_bytes out h hw) fun r e => by rw [e, ← bytes_length, ← List.append_nil (_ ++ _), unframe_le (by simpa using h)]
theorem to_spec (out : wire.Reply) (j : Usize) (hj : j.val < out.private.val.length) (h : out.common.val.length < 2 ^ 32)
    (hp : out.private.val[j.val].val.length < 2 ^ 60) (hw : Usize.max = 2 ^ 64 - 1) :
    out.to j ⦃ r => unframe (bytes r.val) = (bytes out.common.val, bytes out.private.val[j.val].val) ⦄ := by
  unfold wire.Reply.to
  refine spec_bind (shared_bytes out h hw) fun v ev => ?_
  step as ⟨p, ep⟩
  refine spec_mono (extend_spec v _ ?_) fun r er => ?_
  · rw [deref_val, ← bytes_length, ev, ep]; simp; omega
  · rw [er, bytes_append, ev, deref_val, ep, ← bytes_length, unframe_le (by simpa using h)]
theorem reply_clone (out : wire.Reply) : wire.Reply.Insts.CoreCloneClone.clone out = .ok out := by
  have : alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8) out.private = .ok out.private := by
    obtain ⟨⟨s⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU8) out.private.slice
      fun x _ => vec_clone x)
    exact e
  simp only [wire.Reply.Insts.CoreCloneClone.clone, vec_clone, this, bind_tc_ok]
end Refine.Moulin.Coordinator
