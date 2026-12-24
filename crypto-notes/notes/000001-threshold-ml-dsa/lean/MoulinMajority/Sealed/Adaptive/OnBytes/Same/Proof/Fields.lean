import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Statement
import MoulinMajority.Adaptive.Witness.Tie.Packed
/-! # Fields, links and parsed replies, plain and packed -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} 

def upField : MoulinMajority.Field (G.static C) → Field G
  | .nonces => .nonces | .ciphertexts a b => .ciphertexts a b | .deal b => .deal b | .sum a f => .sum a f | .list f => .list f
  | .echo n a b f m => .echo n a b f m | .batched n x => .batched n x | .toCoordinator a f => .toCoordinator a f | .octets a => .octets a
  | .word n => .word n | .image n => .image n | .packed n => .packed n | .clear n => .clear n
def upLink (l : MoulinMajority.Link (G.static C)) : Link G :=
  ⟨l.party, l.task.up, l.parts, l.runBelow, l.first, l.keys, l.nonce, l.sid, l.digest, l.ditherSalt, l.seeds, l.sent, l.runs, l.apart,
    l.n, l.start, l.attempts, l.live, l.taken, l.last.up, l.audited, l.isOpen, l.picks, none, none⟩
def upCut (x : MoulinMajority.Cut (G.static C)) : Cut G := ⟨x.cs.map fun y => ((upField y.1.1, y.1.2), y.2), x.ps.map fun y => ((upField y.1.1, y.1.2), y.2)⟩
section
variable (t : MoulinMajority.Task (G.static C)) (f : MoulinMajority.Field (G.static C)) (i : Party G)
theorem up_partyList : t.up.partyList = t.partyList := by cases t <;> rfl
theorem up_receiverList : t.up.receiverList = t.receiverList := by cases t <;> rfl
theorem up_groups (n) : t.up.groups n = t.groups n := by cases t <;> rfl
theorem up_openedIn (n) : Packed.openedIn t.up n = MoulinMajority.Packed.openedIn t n := by
  simp only [Packed.openedIn, Packed.up_ahead, Packed.up_zeroed, Packed.up_attemptGroups]; rfl
theorem up_senders : (upField f).senders t.up = f.senders t := by cases t <;> cases f <;> rfl
theorem up_targets : (upField f).targets t.up i = f.targets t i := by
  cases t <;> cases f <;> first | rfl | (rename_i d; cases d <;> rfl)
theorem up_dealForm (d) : MoulinMajority.Adaptive.OnBytes.dealForm t.up d = MoulinMajority.dealForm t d := by
  simp only [MoulinMajority.Adaptive.OnBytes.dealForm, up_plan, up_count, up_width]; rfl
theorem up_fieldEntry : (upField f).entry t.up i = f.entry t i := by
  cases f <;> simp only [upField, MoulinMajority.Adaptive.OnBytes.Field.entry, MoulinMajority.Field.entry, up_slots, up_dealers, Packed.up_holders]
theorem up_piece : (upField f).piece t.up = f.piece t := by
  cases f <;> simp only [upField, MoulinMajority.Adaptive.OnBytes.Field.piece, MoulinMajority.Field.piece, up_dealForm, up_groups]
theorem up_sources : (upField f).sources t.up i = f.sources t i := by
  simp only [MoulinMajority.Adaptive.OnBytes.Field.sources, MoulinMajority.Field.sources, up_senders, up_targets]
  cases f <;> rfl
theorem up_vectors (n) : MoulinMajority.Adaptive.OnBytes.vectors t.up n = MoulinMajority.vectors t n := by
  simp only [MoulinMajority.Adaptive.OnBytes.vectors, Packed.up_gives, Packed.up_count]; rfl
theorem up_toldAt (x) : MoulinMajority.Adaptive.OnBytes.toldAt t.up i x = MoulinMajority.toldAt t i x := by
  simp only [MoulinMajority.Adaptive.OnBytes.toldAt, Packed.up_holders, Packed.up_width, Packed.up_toldParties]; rfl
theorem up_gotAt (n x) : MoulinMajority.Adaptive.OnBytes.gotAt t.up i n x = MoulinMajority.gotAt t i n x := by
  simp only [MoulinMajority.Adaptive.OnBytes.gotAt, Packed.up_holders, Packed.up_width, Packed.up_openParties, up_f]; rfl
theorem up_packing (n) (b : MoulinMajority.Message (G.static C)) : MoulinMajority.Adaptive.OnBytes.packing t.up i n b.up = MoulinMajority.packing t i n b := by
  simp only [MoulinMajority.Adaptive.OnBytes.packing, up_openedIn, up_vectors, up_toldAt, up_slots, Packed.up_coverDealings]; rfl
theorem up_placed (n y b) : MoulinMajority.Adaptive.OnBytes.placed t.up i n y b = MoulinMajority.placed t i n y b := by
  simp only [MoulinMajority.Adaptive.OnBytes.placed, up_vectors, up_gotAt]; rfl
theorem up_pieceAt : (upField f).pieceAt t.up i = f.pieceAt t i := by
  cases f with
  | packed n => simp only [upField, MoulinMajority.Adaptive.OnBytes.Field.pieceAt, MoulinMajority.Field.pieceAt, up_vectors, up_gotAt]
  | deal d => exact up_piece t (.deal d)
  | batched n x => exact up_piece t (.batched n x)
  | _ => rfl
theorem up_common : (upField f).common t.up = f.common t := by
  cases f with
  | nonces => simp only [upField, MoulinMajority.Adaptive.OnBytes.Field.common, MoulinMajority.Field.common, up_partyList, up_receiverList]
  | list x => exact congrArg (List.map _) (up_senders t (.list x))
  | echo n a b x y => exact List.map_congr_left fun j _ => congrArg (·, 0) (up_fieldEntry t (.echo n a b x y) j)
  | _ => rfl
theorem up_online (n live taken) : MoulinMajority.Adaptive.OnBytes.onlineRounds t.up n live taken = (MoulinMajority.onlineRounds t n live taken).map (List.map upField) := by cases t <;> rfl
theorem up_rounds : t.up.rounds = t.rounds.map (List.map upField) := by
  rcases t with _ | ⟨S, k, K, _ | n, w⟩ | _
  iterate 2 rfl
  swap; · rfl
  have e := up_openedIn (C := C) (.batch S k ⟨K, n + 1, w⟩) 11
  have e₁ := Packed.up_planK1 (C := C) (.batch S k ⟨K, n + 1, w⟩)
  have e₂ := Packed.up_planK2 (C := C) (.batch S k ⟨K, n + 1, w⟩)
  simp only [MoulinMajority.Task.up] at e e₁ e₂
  simp only [MoulinMajority.Task.up, Task.rounds, MoulinMajority.Task.rounds, e, e₁, e₂]
  rfl
theorem up_round (n) : t.up.rounds.getD n [] = (t.rounds.getD n []).map upField := by
  rw [up_rounds]; exact List.getD_map (l := t.rounds) (d := []) (List.map upField)
end
variable (l : MoulinMajority.Link (G.static C)) (x : MoulinMajority.Cut (G.static C)) (j : Party G)
theorem up_fields : (upLink l).fields = l.fields.map upField := by
  unfold MoulinMajority.Adaptive.OnBytes.Link.fields MoulinMajority.Link.fields
  show (if l.attempts = 0 then l.task.up.rounds.getD l.n [] else (MoulinMajority.Adaptive.OnBytes.onlineRounds l.task.up l.attempts l.live l.taken).getD (l.n - l.start) []) = _
  rw [up_round, up_online, apply_ite (List.map upField)]
  exact ite_congr rfl (fun _ => rfl) fun _ => List.getD_map (l := MoulinMajority.onlineRounds ..) (d := []) (List.map upField)
theorem up_listed : (upCut x).listed j = (x.listed j).map fun y => (upField y.1, y.2) := by
  simp only [MoulinMajority.Adaptive.OnBytes.Cut.listed, MoulinMajority.Cut.listed, upCut, List.find?_map, Option.map_map, comp_def]
  congr 2
  funext y
  obtain ⟨⟨f, p⟩, z⟩ := y
  cases f <;> rfl
theorem up_cutBytes : (upCut x).bytes j = x.bytes j := by
  simp only [MoulinMajority.Adaptive.OnBytes.Cut.bytes, MoulinMajority.Cut.bytes, up_listed]; cases x.listed j <;> rfl
theorem up_find {β : Type} (p : MoulinMajority.Field (G.static C) → Option β) (p' : Field G → Option β) (e : ∀ f, p' (upField f) = p f) : (upCut x).find p' = x.find p := by
  simp only [MoulinMajority.Adaptive.OnBytes.Cut.find, MoulinMajority.Cut.find, upCut, List.findSome?_map, comp_def, e]
theorem up_cutWord : (upCut x).word = x.word := by
  unfold MoulinMajority.Adaptive.OnBytes.Cut.word MoulinMajority.Cut.word
  rw [up_find x _ _ fun f => ?_]
  cases f <;> rfl
theorem up_received (b) : (upLink l).received (upCut x) b j = l.received x b j := by
  unfold MoulinMajority.Adaptive.OnBytes.Link.received MoulinMajority.Link.received
  refine ite_congr (congrArg (· ≠ 0) (up_slots l.task)) (fun _ => ?_) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ?_
  · simp only [upCut, List.findSome?_map]
    congr 2
    funext ⟨⟨f, p⟩, z⟩
    cases f with
    | packed n => exact congrArg some (up_placed l.task l.party n z b)
    | _ => rfl
  · have e (f : MoulinMajority.Field (G.static C)) : upField f = .deal b ↔ f = .deal b := by cases f <;> simp [upField]
    have z {A B : Type} (o o' : Option A) (u : A → B) (v : B → Vals) (v' : A → Vals) (e : o = o') (e' : ∀ y, v (u y) = v' y) :
        (o.map u).elim 0 v = o'.elim 0 v' := by subst e; cases o; exacts [rfl, e' _]
    simp only [upCut, List.find?_map]
    refine z _ _ _ _ _ (congrArg (List.find? · x.ps) (funext fun y => ?_)) fun y => congrArg (fun u : MoulinMajority.Form × ℕ => unpack u.1 y.2) (up_piece l.task y.1.1)
    simp only [comp_def, e]
    obtain ⟨⟨f, p⟩, z⟩ := y
    cases f <;> rfl
end MoulinMajority.Adaptive.Sealed.OnBytes
