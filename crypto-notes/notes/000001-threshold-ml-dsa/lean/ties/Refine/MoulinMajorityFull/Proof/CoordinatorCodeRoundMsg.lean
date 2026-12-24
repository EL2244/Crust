import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundSums
open Common _root_.Rust MoulinMajority MoulinMajority.ByteBlame
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M M' : Round G} {b : Board G} {p : ByteBlame.Parts G} {d : Bytes} {k : ℕ}

def piece (p : ByteBlame.Parts G) (k : ℕ) : List Bytes := p[k]?.elim [] (·.2)
def before (p : ByteBlame.Parts G) (k : ℕ) : Bytes := ((p.take k).flatMap (·.2)).flatten
structure Msg (b : Board G) (t : MoulinMajority.Task G) (j : Party G) (d : Bytes) (p : ByteBlame.Parts G) : Prop where
  (fields : p.map (·.1) = b.fields) (fills : ∀ x ∈ p, List.Forall₂ Fills (sentForm (bareLink t b.n j) j x.1) x.2)
  (flat : (p.flatMap (·.2)).flatten = d)
theorem split_back {form : MoulinMajority.Field G → List (Form × ℕ)} : ∀ (F : List (MoulinMajority.Field G)) (q : List Bytes), q.length = (F.flatMap form).length →
    (Road.split (fun f => (form f).length) F q).flatMap (·.2) = q
  | [], q, h => (List.length_eq_zero_iff.1 h).symm
  | f :: F, q, h => by
    rw [Road.split, List.flatMap_cons, split_back F _ (by simp at h ⊢; omega), List.take_append_drop]
theorem parts_eq : b.parts t j d = (cutBy (b.fields.flatMap (sentForm (bareLink t b.n j) j)) d).map
    (Road.split (fun f => (sentForm (bareLink t b.n j) j f).length) b.fields) :=
  congrArg (Option.map · _) (funext fun q => (Road.fold_split _ _ [] q).trans (List.nil_append _))
theorem msg_of (h : b.parts t j d = some p) : Msg b t j d p := by
  rw [parts_eq, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨a, e⟩ := fills_of_cut hq
  obtain ⟨u, w⟩ := Road.split_fits _ q a
  exact ⟨u, w, by rw [split_back _ _ a.length_eq.symm, e]⟩
theorem Msg.length (h : Msg b t j d p) : p.length = b.fields.length := by rw [← h.fields, List.length_map]
theorem Msg.at (h : Msg b t j d p) (e : b.fields[k]? = some f) : List.Forall₂ Fills (sentForm (bareLink t b.n j) j f) (piece p k) := by
  rw [← h.fields, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨x, e, rfl⟩ := e
  rw [piece, e]; exact h.fills x (List.mem_of_getElem? e)
theorem before_succ (h : k < p.length) : before p (k + 1) = before p k ++ (piece p k).flatten := by
  rw [before, before, piece, List.take_add_one, List.getElem?_eq_getElem h, List.flatMap_append, List.flatten_append]
  exact congrArg (_ ++ List.flatten ·) (List.append_nil _)
theorem Msg.split (h : Msg b t j d p) (k : ℕ) : ∃ e, d = before p k ++ e := by
  refine ⟨((p.drop k).flatMap (·.2)).flatten, ?_⟩
  rw [before, ← List.flatten_append, ← List.flatMap_append, List.take_append_drop, h.flat]
theorem Msg.slice (h : Msg b t j d p) (hk : k < p.length) {m : ℕ} (hm : m ≤ (piece p k).flatten.length) :
    (before p k).length + m ≤ d.length ∧ d.slice (before p k).length ((before p k).length + m) = (piece p k).flatten.take m := by
  obtain ⟨e, rfl⟩ := h.split (k + 1)
  rw [before_succ hk, List.slice, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_append_of_le_length hm]
  exact ⟨by simp only [List.length_append]; omega, rfl⟩
theorem form_off (h : j ∉ f.senders t) : sentForm (bareLink t n j) j f = [] := if_pos h
def onForm (t : MoulinMajority.Task G) (n : ℕ) (j : Party G) (f : MoulinMajority.Field G) : List (Form × ℕ) := let tags := (f.targets t j).map fun _ => ([], 32)
  match f with
  | .nonces => [([], 64)] | .sum _ x | .toCoordinator _ x => [(x, 0)] | .batched _ x => ([x], 0) :: tags
  | .deal _ => (f.targets t j).map fun _ => f.piece t
  | .octets _ => if n = 0 then .replicate t.candidates ([], 192) else if n = 1 then (t.partners j).map fun _ => ([], 192)
      else .replicate t.audits ([], 64)
  | .packed e => (packing t j e {}).map fun x => ([x.1], 0)
  | _ => (f.entry t j, 0) :: tags
theorem form_on (h : j ∈ f.senders t) : sentForm (bareLink t n j) j f = onForm t n j f := by
  refine (if_neg (not_not.2 h)).trans ?_; cases f <;> rfl
theorem unpack_nil : ∀ x : Form, MoulinMajority.unpack x [] = 0
  | [] => rfl
  | y :: l => by funext i; simp [MoulinMajority.unpack, cat, unpack_nil l, integer]
theorem repack {x y} (h : Fills (x, 0) y) : y = MoulinMajority.pack x (MoulinMajority.unpack x y) := by
  obtain ⟨v, rfl⟩ := h.values; rw [Byte.unpack_pack, Byte.pack_cut]
theorem spans_senders (h : QuorumFits c t) (e : Stands t n kept fl f) : ∃ r, c.places fl.from = ok r ∧ Spans t r (f.senders t) := by
  obtain ⟨r, a, s⟩ := spec_imp_exists (Out.places h fl.from); exact ⟨r, a, e.is.1 ▸ s⟩
theorem senders_sub (h : QuorumFits c t) (e : Stands t n kept fl f) : (f.senders t).Sublist t.partyList := by
  obtain ⟨r, -, -, -, s⟩ := spans_senders h e
  rw [s]; exact (List.drop_sublist _ _).trans (List.take_sublist _ _)
theorem sum_update {s : List (Party G)} {g g' : Party G → Vals} (nd : s.Nodup) (hj : j ∈ s) (z : g j = 0) (e : ∀ i, i ≠ j → g' i = g i) :
    (s.map g').sum = (s.map g).sum + g' j := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hj
  have n := List.nodup_append.1 nd
  have ea : a.map g' = a.map g := List.map_congr_left fun i m => e i fun u => n.2.2 i m j (by simp) u
  have eb : b.map g' = b.map g := List.map_congr_left fun i m => e i fun u => (List.nodup_cons.1 n.2.1).1 (u ▸ m)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, ea, eb, z]; abel

structure Gets (M M' : Round G) (j : Party G) (p : ByteBlame.Parts G) : Prop where
  (b : M'.b = M.b) (old : M.m j = []) (new : M'.m = Function.update M.m j p)
  (got : M'.got = Function.update M.got j (some p))
theorem Gets.piece (u : Gets M M' j p) (i k) : pieceAt M'.m i k = if i = j then Cf.piece p k else pieceAt M.m i k := by
  rw [pieceAt, u.new]; split_ifs with e
  · subst e; simp [Cf.piece]
  · rw [Function.update_of_ne e]; rfl
theorem Gets.none (u : Gets M M' j p) (k) : pieceAt M.m j k = [] := by simp [pieceAt, u.old]
theorem gathered_skip (u : Gets M M' j p) (z : piece p k = []) {g} (h : GatheredIs t M k g f) (q : ∀ m, f ≠ .packed m) : GatheredIs t M' k g f := by
  have e (i) : pieceAt M'.m i k = pieceAt M.m i k := by rw [u.piece]; split_ifs with a; exacts [by rw [a, u.none, z], rfl]
  cases f <;> first | exact (q _ rfl).elim | simpa only [GatheredIs, e, u.b] using h
theorem gathered_take (h : QuorumFits c t) (e : Stands t M.b.n M.b.summed fl f) (u : Gets M M' j p) {pl} (hp : At t pl j) (hj : j ∈ f.senders t)
    (w : List.Forall₂ Fills (sentForm (bareLink t M.b.n j) j f) (piece p k)) {g} (hg : GatheredIs t M k g f) (y : Slice U8)
    (hy : bytes y.val = (piece p k).flatten) (q : ∀ m, f ≠ .packed m) : Gathered.take g fl pl y ⦃ g' => GatheredIs t M' k g' f ⦄ := by
  have sums {s x} (hs : f.senders t = s) (w : List.Forall₂ Fills [(x, 0)] (piece p k)) (vx : VecsAre fl.entry x) (four : Short 4 fl.entry.val)
      (hg : ∃ v, g = .Sums v ∧ SumsAre v.val x (s.map fun j => MoulinMajority.unpack x ((pieceAt M.m j k).headD [])).sum) :
      Gathered.take g fl pl y ⦃ g' => ∃ v, g' = .Sums v ∧ SumsAre v.val x (s.map fun j => MoulinMajority.unpack x ((pieceAt M'.m j k).headD [])).sum ⦄ := by
    obtain ⟨v, rfl, hv⟩ := hg
    obtain ⟨z, ez, fz⟩ : ∃ z, piece p k = [z] ∧ Fills (x, 0) z := by
      generalize piece p k = q at w; cases w with | cons a b => cases b; exact ⟨_, rfl, a⟩
    rw [sum_update (g := fun j => MoulinMajority.unpack x ((pieceAt M.m j k).headD [])) (hs ▸ (senders_sub h e).nodup olds_nodup) (hs ▸ hj)
      (by simp [u.none, unpack_nil]) fun i ne => by simp [u.piece, ne]]
    simp only [u.piece, if_true, ez, List.headD_cons]
    exact take_sums h.wide vx four v hv pl y (by rw [hy, ez, List.flatten_singleton]; exact repack fz)
  have entries (hg : ∃ v, g = .Entries v ∧ owned v.val = t.partyList.map fun j => (pieceAt M.m j k).flatten) :
      Gathered.take g fl pl y ⦃ g' => ∃ v, g' = .Entries v ∧ owned v.val = t.partyList.map fun j => (pieceAt M'.m j k).flatten ⦄ := by
    obtain ⟨v, rfl, hv⟩ := hg
    have l : v.val.length = t.partyList.length := by simpa [owned] using congrArg List.length hv
    have := at_lt hp
    simp only [Gathered.take, alloc.vec.Vec.index_mut_slice_index]
    step with Code.to_vec_spec as ⟨z, ez⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, owned, List.map_set, ez, hy, ← owned, hv]
    refine List.ext_getElem (by simp) fun a h1 h2 => ?_
    have ha : a < t.partyList.length := by simpa using h2
    simp only [List.getElem_set, List.getElem_map, u.piece]
    have : t.partyList[a] = j ↔ pl.val = a := by rw [← at_idx hp]; exact ⟨fun e => e ▸ olds_nodup.idxOf_getElem _ ha, fun e => by subst e; simp⟩
    simp only [this]; split_ifs <;> rfl
  have v := e.is.2.2
  rw [form_on hj] at w
  cases f <;> simp only [GatheredIs, u.b, onForm] at hg ⊢ v w
  case sum s x => exact sums rfl w v.2.1 e.four hg
  case toCoordinator s x => split at hg <;> rename_i u <;> simp only [u, if_true, Bool.false_eq_true, if_false]
                            exacts [sums rfl w v.2.1 e.four hg, entries hg]
  case word => cases hj
  case image => cases hj
  case packed => exact (q _ rfl).elim
  all_goals exact entries hg
end Refine.MoulinMajorityFull.Coordinator.Cf
