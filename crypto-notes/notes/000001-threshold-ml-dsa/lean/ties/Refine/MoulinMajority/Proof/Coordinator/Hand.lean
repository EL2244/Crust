import Refine.MoulinMajority.Proof.Coordinator.Message
import Refine.MoulinMajority.Proof.Coordinator.Sum
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # What a reply lists and hands on -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {l : Link G} {f : MoulinMajority.Field G} {c : wire.Field} {g : group.Group} {n : ℕ} {i j : Party G} {p : ByteBlame.Parts G}

/-- The private parts hold φ, by place. -/
def Rows (t : MoulinMajority.Task G) (ps : List (alloc.vec.Vec U8)) (φ : Party G → Bytes) : Prop := ps.map (bytes ·.val) = (partyList t).map φ
theorem Rows.length {t : MoulinMajority.Task G} {ps φ} (h : Rows t ps φ) : ps.length = (partyList t).length := by simpa using congrArg List.length h
theorem Rows.at {t : MoulinMajority.Task G} {ps φ} (h : Rows t ps φ) (hj : j ∈ partyList t) : ∃ hp : placeOf t j < ps.length, bytes ps[placeOf t j].val = φ j := by
  have hp := placeOf_lt hj
  refine ⟨h.length ▸ hp, ?_⟩
  have := congrArg (·[placeOf t j]?) h
  simpa [h.length ▸ hp, party_at hj] using this
theorem Rows.set {t : MoulinMajority.Task G} {ps φ} (s : Sound t) (h : Rows t ps φ) (_ : j ∈ partyList t) (v : alloc.vec.Vec U8) :
    Rows t (ps.set (placeOf t j) v) (Function.update φ j (bytes v.val)) := by
  unfold Rows at *
  rw [List.map_set, h]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < (partyList t).length := by simpa using h2
  rw [List.getElem_set, List.getElem_map, List.getElem_map, Function.update_apply]
  by_cases e : placeOf t j = k
  · subst e; rw [if_pos rfl, if_pos (show (partyList t)[placeOf t j] = j from List.getElem_idxOf _)]
  · rw [if_neg e, if_neg fun x => e (by rw [← x, s.placeOf_at])]
theorem Rows.congr {t : MoulinMajority.Task G} {ps φ ψ} (h : Rows t ps φ) (e : ∀ j ∈ partyList t, φ j = ψ j) : Rows t ps ψ := Eq.trans h (List.map_congr_left e)
/-- What party j gets of party i's message p in field n. -/
def pieceFor (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (p : ByteBlame.Parts G) (n : ℕ) (i j : Party G) : Bytes :=
  let y := p[n]?.elim [] (·.2); let k := (f.targets t i).idxOf j
  match f with
  | .deal _ | .ciphertexts .. => y.getD k [] | .echo .. => y.getD (k + 1) []
  | .batched .. => MoulinMajority.pack (f.piece t).1 (codeword t.f p.toCoordinator (G.point j)) ++ y.getD (k + 1) [] | _ => []
theorem flatten_block : ∀ {q : List Bytes} {s : ℕ}, (∀ y ∈ q, y.length = s) → ∀ k, (q.flatten.drop (s * k)).take s = q.getD k []
  | [], _, _, _ => by simp
  | a :: q, s, h, 0 => by simp [List.take_left' (h a (by simp))]
  | a :: q, s, h, k + 1 => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a (by simp)), flatten_block fun y hy => h y (by simp [hy])]
    rfl
theorem fits_replicate {x : Form × ℕ} {k : ℕ} {q : List Bytes} (h : List.Forall₂ FitsPiece (List.replicate k x) q) :
    q.length = k ∧ ∀ y ∈ q, FitsPiece x y := by
  refine ⟨by simpa using h.length_eq.symm, fun y hy => ?_⟩
  obtain ⟨z, hz, a⟩ := forall₂_left h.flip y hy
  rwa [List.eq_of_mem_replicate hz] at a
/-- The tags of a message, one by one. -/
theorem Parted.tags (h : Parted l i p) (hf : l.fields[n]? = some f) (ht : isTagged f) (hi : i ∈ f.senders l.task) :
    (tagsOf p n).length = 32 * (f.targets l.task i).length ∧ ∀ k, ((tagsOf p n).drop (32 * k)).take 32 = (p[n]?.elim [] (·.2)).getD (k + 1) [] ∧
      (k < (f.targets l.task i).length → ((p[n]?.elim [] (·.2)).getD (k + 1) []).length = 32) := by
  obtain ⟨y, e, a⟩ := h.at hf
  have b := (Forall₂.entryPart (f := f) a).2
  rw [tagPart_eq, if_pos ⟨ht, hi⟩] at b
  obtain ⟨b1, b2⟩ := fits_replicate b
  have b3 : ∀ z ∈ tagPart f y, z.length = 32 := fun z hz => (b2 z hz).length
  have e1 : ∀ k, (tagPart f y).getD k [] = y.getD (k + 1) [] := fun k => by simp [tagPart, ht]
  simp only [tagsOf, e, Option.elim]
  refine ⟨by rw [fits_size b, sizeOf'_replicate], fun k => ⟨by rw [flatten_block b3, e1], fun hk => ?_⟩⟩
  rw [← e1, List.getD_eq_getElem _ _ (b1 ▸ hk)]; exact b3 _ (List.getElem_mem _)
theorem formK_hand (hr : routeOf f = .Hand) (hi : i ∈ f.senders l.task) : formK l i f = List.replicate (f.targets l.task i).length (f.piece l.task) ∧
    ¬ isTagged f ∧ ∀ j, shapeSize (entryShape l.task l.n j f) = (f.piece l.task).1.size + (f.piece l.task).2 := by
  cases f <;> first | (simp [routeOf] at hr; done) | skip
  · exact ⟨by simp [formK, hi, List.map_const', Field.piece], by simp [isTagged], fun _ => rfl⟩
  · exact ⟨by simp [formK, sentForm, hi, List.map_const'], by simp [isTagged], fun _ => shapeSize_inl _⟩
/-- The pieces of a field that is handed on, one by one. -/
theorem Parted.hands (h : Parted l i p) (hf : l.fields[n]? = some f) (hr : routeOf f = .Hand) (hi : i ∈ f.senders l.task) :
    let s := (f.piece l.task).1.size + (f.piece l.task).2
    (entryOf p n).length = s * (f.targets l.task i).length ∧ ∀ k, ((entryOf p n).drop (s * k)).take s = (p[n]?.elim [] (·.2)).getD k [] ∧
      (k < (f.targets l.task i).length → FitsPiece (f.piece l.task) ((p[n]?.elim [] (·.2)).getD k [])) := by
  obtain ⟨y, e, a⟩ := h.at hf
  obtain ⟨e1, e2, -⟩ := formK_hand hr hi
  rw [e1] at a
  obtain ⟨b1, b2⟩ := fits_replicate a
  simp only [entryOf, e, Option.elim, entryPart, e2, Bool.false_eq_true, if_false]
  refine ⟨by rw [fits_size a]; simp [sizeOf', Nat.mul_comm], fun k => ⟨flatten_block (fun z hz => (b2 z hz).length) k, fun hk => ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (b1 ▸ hk)]; exact b2 _ (List.getElem_mem _)
/-- The first field that q picks, where one field at most can be picked. -/
theorem Parted.values (h : Parted l i p) (hf : l.fields[n]? = some f) {q : MoulinMajority.Field G → Option Form} {F : Form} (hq : q f = some F)
    (first : ∀ k < n, ∀ f' ∈ l.fields[k]?, q f' = none) : p.values q = MoulinMajority.unpack F ((p[n]?.elim [] (·.2)).headD []) := by
  obtain ⟨y, e, -⟩ := h.at hf
  obtain ⟨hn, e'⟩ := List.getElem?_eq_some_iff.1 e
  unfold Parts.values
  rw [(List.findSome?_eq_some_iff (b := MoulinMajority.unpack F (y.headD []))).2 ⟨p.take n, (f, y), p.drop (n + 1),
    by rw [← e', ← List.drop_eq_getElem_cons hn, List.take_append_drop], by simp [hq], fun x hx => ?_⟩, e]
  · rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < n ∧ k < p.length := by simp at hk; omega
    obtain ⟨z, ez, -⟩ := h.at (List.getElem?_eq_getElem (h.length ▸ hk'.2))
    rw [List.getElem_take, (List.getElem?_eq_some_iff.1 ez).2, first k hk'.1 _ (List.getElem?_eq_getElem _)]; rfl
theorem once_first {α : Type} {q : α → Bool} {fs : List α} (h : (fs.filter q).length ≤ 1) {n k : ℕ} {a b : α} (ha : fs[n]? = some a) (qa : q a)
    (hk : k < n) (hb : b ∈ fs[k]?) : q b = false := by
  by_contra qb
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have : List.Sublist [fs[k], fs[n]] fs := by
    conv_rhs => rw [← List.take_append_drop n fs, List.drop_eq_getElem_cons hn]
    refine List.Sublist.append (l₁ := [fs[k]]) (List.singleton_sublist.2 ?_) (r₁ := [fs[n]]) (List.singleton_sublist.2 List.mem_cons_self)
    exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩
  have := (this.filter q).length_le
  simp [qa, (Bool.not_eq_false _).mp qb] at this
  omega
def isTold : MoulinMajority.Field G → Bool | .toCoordinator .. | .batched .. => true | _ => false
def isWord : MoulinMajority.Field G → Bool | .word _ | .image _ | .clear _ => true | _ => false
theorem once_told (ok : RoundOk l) : (l.fields.filter isTold).length ≤ 1 ∧ (l.fields.filter isWord).length ≤ 1 := by
  have := ok.once
  simp only [List.forall_mem_cons] at this
  obtain ⟨-, -, -, -, -, -, -, a, b, -⟩ := this
  exact ⟨by rwa [List.filter_congr fun f _ => by cases f <;> rfl], by rwa [List.filter_congr fun f _ => by cases f <;> rfl]⟩
/-- The told values of a message are the entry of its told or spread field. -/
theorem Parted.told (ok : RoundOk l) (h : Parted l i p) (hf : l.fields[n]? = some f) (ht : isTold f) (hi : i ∈ f.senders l.task) :
    p.toCoordinator = MoulinMajority.unpack (valueForm l.task i f) (entryOf p n) := by
  have hv : isValued f := by cases f <;> simp_all [isValued, isTold]
  rw [← (h.entry_values hf hi hv).2]
  refine h.values hf (by cases f <;> simp_all [valueForm, isTold]) fun k hk f' hf' => ?_
  have := once_first (once_told ok).1 hf ht hk hf'
  cases f' <;> simp_all [isTold]
theorem pieceFor_size (h : Parted l i p) (hf : l.fields[n]? = some f) (hi : i ∈ f.senders l.task) (hj : j ∈ f.targets l.task i) :
    FitsPiece (f.piece l.task) (pieceFor l.task f p n i j) := by
  have hk := List.idxOf_lt_length_of_mem hj
  cases f <;> first | (simp [Field.targets] at hj; done) | skip
  · exact ((h.hands hf rfl hi).2 _).2 hk
  · exact ((h.hands hf rfl hi).2 _).2 hk
  · exact ⟨0, _, rfl, ((h.tags hf rfl hi).2 _).2 hk⟩
  · exact ⟨_, _, rfl, ((h.tags hf rfl hi).2 _).2 hk⟩
theorem piece_le (ok : RoundOk l) (hf : f ∈ l.fields) (hp : ∀ e, f ≠ .packed e) : (f.piece l.task).1.size + (f.piece l.task).2 ≤ 2 ^ 32 := by
  have := (ok.small f hf l.party).2.2.2
  cases f <;> first | exact this | exact absurd rfl (hp _)
theorem not_mem_take {α : Type} {L : List α} (h : L.Nodup) {r : ℕ} (hr : r < L.length) : L[r] ∉ L.take r := fun x => by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem x
  rw [List.getElem_take] at e
  have := (List.Nodup.getElem_inj_iff h).1 e
  simp at hk; omega
theorem mem_take_succ {α : Type} {L : List α} {r : ℕ} (hr : r < L.length) {x : α} : x ∈ L.take (r + 1) ↔ x ∈ L.take r ∨ x = L[r] := by
  rw [List.take_succ_eq_append_getElem hr, List.mem_append, List.mem_singleton]
theorem shapes_len {vs : Slice pack.Vector} {s : List Shape} (hw : Usize.max = 2 ^ 64 - 1) (h : ShapesAre vs.val s) (hs : shapeSize s ≤ 2 ^ 56) :
    pack.len vs ⦃ r => r.val = shapeSize s ⦄ := by
  have pl : ∀ v ∈ vs.val, Plain v := fun v hv => by
    obtain ⟨x, -, a⟩ := forall₂_left h v hv
    cases x
    exacts [.inl ⟨_, a⟩, .inr ⟨_, a⟩]
  have e := (formsAre_self pl).lenAll.symm.trans (shapes_size h)
  exact e ▸ (formsAre_self pl).len_spec (by omega)
/-- hand appends to each receiver of party i its piece. -/
theorem hand_spec (ok : RoundOk l) (hf : l.fields[n]? = some f) (hc : FieldIs l c f) (hg : GroupIs g l.task) (hh : isTagged f ∨ routeOf f = .Hand)
    (hi : i ∈ f.senders l.task) {cut : wire.Cut} (hm : MsgIs l i cut p) {nn ii : Usize} (en : nn.val = n) (ei : ii.val = placeOf l.task i)
    {ps : Slice (alloc.vec.Vec U8)} {φ} (h : Rows l.task ps.val φ) (hb : ∀ j ∈ partyList l.task, (φ j).length ≤ 2 ^ 50) :
    wire.hand c g cut nn ii ps ⦃ r => Rows l.task r.val fun j => φ j ++ if j ∈ f.targets l.task i then pieceFor l.task f p n i j else [] ⦄ := by
  have hw := ok.sound.max
  have few := ok.few
  have hm' := List.mem_of_getElem? hf
  have hn := (List.getElem?_eq_some_iff.1 hf).1
  have hi' := (ok.senders f hm').2 hi
  obtain ⟨tn, ts, -⟩ := ok.targets f hm' i
  have tl := targets_le ok hm' i
  have np : ∀ e, f ≠ .packed e := by rintro e rfl; simp [isTagged, routeOf] at hh
  have pl := piece_le ok hm' np
  obtain ⟨p1, eto⟩ := forall₂_place hc.targets hi'
  have s0 : 0 < (partyList l.task).length := List.length_pos_of_mem hi'
  obtain ⟨p0, e0⟩ := forall₂_at hc.entry (List.getElem?_eq_getElem s0)
  have o1 := ok.sound.olds_pos
  have o2 := ok.sound.olds_le
  have o3 := hg.old_length
  unfold wire.hand
  step as ⟨to', eto'⟩
  have eto : nats to'.val = placesOf l.task (f.targets l.task i) := by rw [eto']; simpa only [ei] using eto
  step as ⟨i1, e1⟩
  refine spec_bind (hm.entry_spec hn (by omega)) fun en' hen => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (hm.tags_spec hn (by omega)) fun tg htg => ?_
  rw [route_eq, bind_tc_ok, hc.route]
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec U8) => ∃ w, w ≤ 2 ^ 32 ∧ r.val.length = w * l.task.partyList.length ∧ (isTagged f → ∀ j ∈ f.targets l.task i,
    w * (placeOf l.task j + 1) ≤ r.val.length ∧ pieceFor l.task f p n i j = ((bytes r.val).drop (w * placeOf l.task j)).take w ++
      (p[n]?.elim [] (·.2)).getD ((f.targets l.task i).idxOf j + 1) [])) ?_ fun rows ⟨w, w1, w2, w3⟩ => ?_
  · split
    · rename_i hs
      obtain ⟨s, x, rfl⟩ : ∃ s x, f = .batched s x := by cases f <;> simp [routeOf] at hs; exact ⟨_, _, rfl⟩
      obtain ⟨⟨z, ez⟩, -⟩ := hm.1.entry_values hf hi rfl
      refine spec_mono (field_spread_spec ok hm' hc hg (hen.trans ez)) fun r hr => ?_
      have all : ∀ y ∈ l.task.partyList.map fun j => MoulinMajority.pack [(x.1, l.task.groups x.2)] (codeword l.task.f (MoulinMajority.cut (span x) z) (G.point j)),
          y.length = Form.size [(x.1, l.task.groups x.2)] := by
        intro y hy; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact Byte.pack_length _ _
      have ln : r.val.length = Form.size [(x.1, l.task.groups x.2)] * l.task.partyList.length := by
        rw [← bytes_length, hr, List.length_flatMap, List.map_congr_left fun j _ => Byte.pack_length _ _]; simp [Nat.mul_comm]
      refine ⟨_, by simp only [Field.piece] at pl; omega, ln, fun _ j hj => ?_⟩
      have hj' : j ∈ l.task.partyList := List.mem_of_mem_erase hj
      have so : partyList l.task = l.task.partyList := by simp [partyList, Task.receiverList, (ok.spread s x hm').1]
      have pj : placeOf l.task j < l.task.partyList.length := so ▸ placeOf_lt (so ▸ hj')
      refine ⟨ln ▸ Nat.mul_le_mul_left _ pj, ?_⟩
      rw [hr, List.flatMap_def, flatten_block all, List.getD_eq_getElem _ _ (by simpa using pj), List.getElem_map,
        show l.task.partyList[placeOf l.task j] = j by simp only [placeOf, so]; exact List.getElem_idxOf _]
      simp only [pieceFor, Field.piece]
      rw [hm.1.told ok hf rfl hi, ez, Byte.unpack_pack]; simp [valueForm, Form.span]
    · rename_i hs
      refine (spec_ok _).2 ⟨0, by simp, by simp, fun ht j _ => ⟨by simp, ?_⟩⟩
      cases f <;> first | (simp [isTagged] at ht; done) | (simp [routeOf] at hs; done) | simp [pieceFor]
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨row, erow⟩
  have erow : row.val = w := by rw [erow]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, w2, o3]; exact Nat.mul_div_cancel _ (by omega)
  step as ⟨v1, ev1⟩
  have sm := (ok.small f hm' (partyList l.task)[0]).2.1
  refine spec_bind (shapes_len hw (vs := v1.deref) (by rw [deref_val, ev1]; exact e0) (by omega)) fun piece hpiece => ?_
  unfold wire.hand_loop
  refine index_loop _ (fun r (s : Slice (alloc.vec.Vec U8)) => Rows l.task s.val fun j => φ j ++
    if j ∈ (f.targets l.task i).take r then pieceFor l.task f p n i j else []) _ 0#usize to'.len _ (by simp) (by simpa using h) ?_ ?_
  · intro r it it' s hr er hs
    obtain ⟨hr', ej⟩ := place_at eto (by simpa using hr)
    have hj := List.getElem_mem hr'
    have ix : (f.targets l.task i).idxOf (f.targets l.task i)[r.val] = r.val := tn.idxOf_getElem _ _
    have nj := not_mem_take tn hr'
    obtain ⟨pj, ev⟩ := hs.at (ts hj)
    rw [if_neg nj, List.append_nil] at ev
    have fin (s' : List (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) (e : s' = s.val.set (placeOf l.task (f.targets l.task i)[r.val]) v)
        (ev' : bytes v.val = φ (f.targets l.task i)[r.val] ++ pieceFor l.task f p n i (f.targets l.task i)[r.val]) : Rows l.task s' fun j => φ j ++
          if j ∈ (f.targets l.task i).take (r.val + 1) then pieceFor l.task f p n i j else [] := by
      rw [e]
      refine (hs.set ok.sound (ts hj) v).congr fun j _ => ?_
      simp only [Function.update_apply, mem_take_succ hr']
      by_cases x : j = (f.targets l.task i)[r.val]
      · rw [if_pos x, ev', if_pos (.inr x), x]
      · rw [if_neg x]; simp only [x, or_false]
    have bj := hb _ (ts hj)
    have lv : s.val[placeOf l.task (f.targets l.task i)[r.val]].val.length ≤ 2 ^ 50 := by rwa [← bytes_length, ev]
    have pl' := placeOf_lt (ts hj)
    have sz := ok.sound.size_le
    simp only [wire.hand_loop.body, er, bind_tc_ok, route_eq]
    step as ⟨jj, ejj⟩
    have ejj : jj.val = placeOf l.task (f.targets l.task i)[r.val] := ejj ▸ ej
    split
    · rename_i hs'
      have hs' : routeOf f = .Hand := by simpa using hs'
      obtain ⟨a1, a2⟩ := hm.1.hands hf hs' hi
      rw [(formK_hand hs' hi).2.2] at hpiece
      rw [← hpiece] at a1 a2 pl
      have le : en'.val.length = piece.val * (f.targets l.task i).length := by rw [← a1, ← hen, bytes_length]
      have m1 : piece.val * (r.val + 1) ≤ piece.val * (f.targets l.task i).length := Nat.mul_le_mul_left _ hr'
      have m2 : piece.val * (f.targets l.task i).length ≤ 2 ^ 32 * 256 := Nat.mul_le_mul pl tl
      have m3 : piece.val * (r.val + 1) = piece.val * r.val + piece.val := Nat.mul_succ ..
      step as ⟨v, back, ev1, eb⟩
      step as ⟨a, ea⟩
      step as ⟨b, eb'⟩
      step as ⟨d, ed⟩
      step as ⟨y, ey, ey'⟩
      have lv' : v.val.length ≤ 2 ^ 50 := by simp only [ev1, ejj]; exact lv
      have ly : y.val.length = d.val - a.val := ey'
      refine spec_bind (extend_spec v y (by rw [ed, eb'] at ly; omega)) fun v2 ev2 => ?_
      refine (spec_ok _).2 ⟨_, rfl, fin _ v2 (by simp [eb, ejj]) ?_⟩
      rw [ev2, bytes_append, ev1, ey, List.slice, bytes_take, bytes_drop, hen, show d.val - a.val = piece.val by rw [ed, eb', ea]; omega, ea, (a2 _).1]
      simp only [ejj, ev]
      cases f <;> first | (simp [routeOf] at hs'; done) | simp only [pieceFor, ix]
    · rename_i hs'
      have ht : isTagged f := hh.resolve_right (by simpa using hs')
      obtain ⟨a1, a2⟩ := hm.1.tags hf ht hi
      obtain ⟨b1, b2⟩ := w3 ht _ hj
      have le : tg.val.length = 32 * (f.targets l.task i).length := by rw [← a1, ← htg, bytes_length]
      have m2 : w * l.task.partyList.length ≤ 2 ^ 32 * 128 := Nat.mul_le_mul w1 o2
      have m3 : w * (jj.val + 1) = w * jj.val + w := Nat.mul_succ ..
      rw [← ejj] at b1 b2
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show wire.TAG = 32#usize by unfold wire.TAG; rfl]
      step as ⟨v, back, ev1, eb⟩
      step as ⟨a, ea⟩
      step as ⟨b, eb'⟩
      step as ⟨d, ed⟩
      rw [erow] at ea ed
      step as ⟨y, ey, ey'⟩
      have lv' : v.val.length ≤ 2 ^ 50 := by simp only [ev1, ejj]; exact lv
      have ly : y.val.length = d.val - a.val := ey'
      rw [ed, eb'] at ly
      refine spec_bind (extend_spec v y (by omega)) fun v2 ev2 => ?_
      refine spec_bind (Slice.index_mut_usize_spec (back v2) jj (by simpa [eb, ejj] using pj)) fun ⟨v3, back2⟩ ⟨ev3, eb2⟩ => ?_
      rw [uncurry_apply_pair]
      step as ⟨a', ea'⟩
      step as ⟨b', eb''⟩
      step as ⟨d', ed'⟩
      step as ⟨y', ey2, ey2'⟩
      have ev3 : v3 = v2 := by simp [ev3, eb]
      have ly2 : y'.val.length = d'.val - a'.val := ey2'
      refine spec_bind (extend_spec v3 y' (by rw [ev3, ev2, List.length_append]; omega)) fun v4 ev4 => ?_
      refine (spec_ok _).2 ⟨_, rfl, fin _ v4 (by simp [eb, eb2, ejj]) ?_⟩
      rw [ev4, ev3, ev2, bytes_append, bytes_append, ev1, ey, ey2, List.slice, List.slice, bytes_take, bytes_drop, bytes_take, bytes_drop, htg,
        show d.val - a.val = w by rw [ed, eb', ea]; omega, show d'.val - a'.val = 32 by omega, ea, show a'.val = 32 * r.val by omega, (a2 _).1, b2, ix,
        List.append_assoc]
      simp only [ejj, ev]
  · intro it it' s er hs
    simp only [wire.hand_loop.body, er, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show to'.len.val = (f.targets l.task i).length by simpa [placesOf] using congrArg List.length eto, List.take_length] at hs
end Refine.Moulin.Coordinator
