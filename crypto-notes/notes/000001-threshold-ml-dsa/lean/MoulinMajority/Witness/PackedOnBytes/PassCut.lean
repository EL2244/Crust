import MoulinMajority.Proof.Packed.LinkBPlaced
import MoulinMajority.Witness.PackedOnBytes.PassHub
import MoulinMajority.Witness.PackedOnBytes.ReachZWalkHeard
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Byte
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit sumSet commonOf privateOf listed sumOf listOf at' zeros)
open MoulinMajority.ByteMove.PkWit.R5.Walk (csAt pieceAt cutOf bytesAt lone First)
open MoulinMajority.ByteBlame.Road (cut_zip zip_keys isList)

variable (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes) (x : Vals)
  (given : Bool → Sit → Vals)
def csAtP : Field Tri → List ((Field Tri × Option Sit × Form × ℕ) × Bytes)
  | f@(.clear c) => [((f, none, [(false, c)], 0), pack [(false, c)] x)]
  | f => csAt t b ν f
def pieceAtP (i : Sit) : Field Tri → Sit → Bytes
  | .packed n, _ => hubPiece t i n given
  | f, j => pieceAt t b ct i f j
def cutP (i : Sit) : Cut Tri := ⟨(F.flatMap (csAtP t b ν x)).map fun y => ((y.1.1, y.1.2.1), y.2),
  F.flatMap fun f => (f.sources t i).map fun j => ((f, j), pieceAtP t b ct given i f j)⟩
variable {t F b ν ct x given}
theorem cs_keysP : (F.flatMap fun f => (((f.senders t).map some ++ [none]).zip (f.common t)).map (f, ·)) =
    (F.flatMap (csAtP t b ν x)).map (·.1) := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun f _ => ?_
  cases f <;> simp only [csAtP, csAt, Field.common, Field.senders, zip_keys, List.map_map, List.zip_nil_right, List.map_nil] <;> try rfl
  rename_i s _ _; cases s <;> simp
theorem common_eqP : commonP t F b ν x = ((F.flatMap (csAtP t b ν x)).map (·.2)).flatten := by
  rw [List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  unfold commonP
  refine List.flatMap_congr fun f _ => ?_
  cases f <;> simp [csAtP, csAt, commonOf, List.flatMap_def, Function.comp_def, Field.senders]
theorem private_eqP (i : Sit) : privateP t F b ct given i = ((cutP t F b ν ct x given i).ps.map (·.2)).flatten := by
  rw [cutP, List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  unfold privateP
  refine List.flatMap_congr fun f _ => ?_
  simp only [Function.comp_def, List.map_map, ← List.flatMap_def]
  cases f
  case packed n => simp [Field.sources, pieceAtP]
  all_goals simp only [privateOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
theorem mem_psP {i y} : y ∈ (cutP t F b ν ct x given i).ps ↔
    y.1.1 ∈ F ∧ y.1.2 ∈ y.1.1.sources t i ∧ y.2 = pieceAtP t b ct given i y.1.1 y.1.2 := by
  simp only [cutP, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, a, _, c, e⟩ => by subst e; exact ⟨a, c, rfl⟩, fun ⟨a, c, e⟩ => ⟨_, a, _, c, Prod.ext rfl e.symm⟩⟩
theorem hubPiece_form (t : Task Tri) (given : Bool → Sit → Vals) (i : Sit) (n : ℕ) :
    ByteBlame.Road.Fills (((Field.packed n).pieceAt t i).1, 0) (hubPiece t i n given) := by
  obtain ⟨v, hv⟩ := given_form t i n (fun d => given d i)
  refine ⟨v, [], ?_, rfl⟩
  rw [List.append_nil, ← hv, givenParts, hubPiece, List.flatMap_def]
theorem cut_eqP {l : Link Tri} (e : l.task = t) (e' : l.fields = F) (hν : ∀ j, (ν j).length = 64)
    (hc : ∀ a a' j, Field.ciphertexts a a' ∈ F → j ∈ (Field.ciphertexts a a').sources t l.party → (ct j l.party).length = 1568) :
    l.cut (commonP t F b ν x) (privateP t F b ct given l.party) = some (cutP t F b ν ct x given l.party) := by
  obtain ⟨a, a'⟩ := cut_zip (F.flatMap (csAtP t b ν x)) (fun x : Field Tri × Option Sit × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1)) (by
    intro y u
    obtain ⟨f, -, u⟩ := List.mem_flatMap.1 u
    cases f <;> simp only [csAtP, csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u
    case nonces => obtain ⟨j, -, rfl⟩ := u; exact ⟨0, _, rfl, hν j⟩
    case word => rw [u]; exact ⟨0, _, rfl, by simp⟩
    case sum => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case image => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case clear => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    all_goals obtain ⟨j, -, rfl⟩ := u; exact ⟨_, [], (List.append_nil _).symm, rfl⟩)
  obtain ⟨c, d⟩ := cut_zip (cutP t F b ν ct x given l.party).ps (fun x : Field Tri × Sit => x.1.pieceAt t x.2) id (by
    rintro ⟨⟨f, j⟩, y⟩ u
    obtain ⟨m, v, y'⟩ := mem_psP.1 u
    dsimp only at m v y' ⊢; subst y'
    cases f
    case ciphertexts => exact ⟨0, _, rfl, hc _ _ j m v⟩
    case deal => exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case echo => exact ⟨0, _, rfl, by simp [Field.pieceAt, Field.piece]⟩
    case batched => exact ⟨_, _, rfl, by simp [zeros, Field.pieceAt, Field.piece]⟩
    case packed n =>
      obtain rfl : j = l.party := by simpa [Field.sources] using v
      exact hubPiece_form t given l.party n
    all_goals exact ⟨0, _, rfl, rfl⟩)
  have k : (F.flatMap fun f => (f.sources t l.party).map (f, ·)) = (cutP t F b ν ct x given l.party).ps.map (·.1) := by
    rw [cutP, List.map_flatMap]; simp only [List.map_map, Function.comp_def]
  simp only [Link.cut, e, e', cs_keysP (b := b) (ν := ν) (x := x), k, common_eqP, private_eqP (ν := ν) (x := x), a, c,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, a']
  simpa [cutP] using d
def loneP (t : Task Tri) (b : Sit → Message Tri) (x : Vals) : Field Tri → Option Bytes
  | .clear c => some (pack [(false, c)] x)
  | f => lone t b f
theorem listed_eqP (i j : Sit) : (cutP t F b ν ct x given i).listed j =
    (F.find? fun f => isList f ∧ j ∈ f.senders t).map fun f => (f, bytesAt t b ν f j) := by
  simp only [Cut.listed, cutP]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.map_append, List.find?_append, Option.map_or, ih, List.find?_cons]
    cases f <;> simp only [csAtP, csAt, List.map_map, List.map_nil, List.map_cons, List.find?_nil, List.find?_cons, isList] <;>
      first | (rw [R5.Walk.find_seats _ _ _ j (by intro i; simp)]; split_ifs with u <;> simp [u, bytesAt]) | simp
theorem find_eqP {β : Type} (i : Sit) (p : Field Tri → Option β) (u : ∀ f, loneP t b x f = none → p f = none) :
    (cutP t F b ν ct x given i).find p = F.findSome? fun f => (p f).bind fun y => (loneP t b x f).map (y, ·) := by
  simp only [Cut.find, cutP]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.map_append, List.findSome?_append, ih, List.findSome?_cons]
    generalize List.findSome? _ F = rest
    have one : ((csAtP t b ν x f).map fun y => ((y.1.1, y.1.2.1), y.2)).findSome? (fun y => (p y.1.1).map (·, y.2)) =
        (p f).bind fun y => (loneP t b x f).map (y, ·) := by
      have := u f
      cases f <;> simp only [csAtP, csAt, loneP, lone, List.map_map, List.map_nil, List.map_cons, List.findSome?_nil,
        List.findSome?_cons, true_imp_iff] at this ⊢
      all_goals first | (simp [this]; done) | (cases p _ <;> simp)
    rw [one]; cases (p f).bind _ <;> rfl
theorem heard_eqP {l : Link Tri} {w : Wires Tri} {i rid first} (e : l.task = t) (er : l.sid = rid)
    (u : match first with
      | some f => l.n = 1 ∧ First t F ∧ ∀ j, ∃ l' ∈ w.links.find? fun x => x.party = j ∧ ν j = x.nonce, l'.first = f j
      | none => l.n ≠ 1 ∧ Field.nonces ∉ F) :
    l.common (cutP t F b ν ct x given i) w 0 (commonP t F b ν x) = heardP t F b ν x rid first := by
  have late (v : Field.nonces ∉ F) (j) : (cutP t F b ν ct x given i).listed j =
      (listed t F j).map fun f => (f, pack (f.entry t j) ((b j).entry j)) := by
    rw [listed_eqP, R5.Walk.listed_late v]
    rcases y : listed t F j with _ | f
    · rfl
    have := List.mem_of_find?_eq_some y
    cases f <;> first | exact (v this).elim | rfl
  have first' (v : First t F) (j) : (cutP t F b ν ct x given i).listed j = some (.nonces, ν j) ∧ listed t F j = none := by
    obtain ⟨⟨R, rfl, v'⟩, w'⟩ := v
    refine ⟨by rw [listed_eqP, List.find?_cons_of_pos (by simpa [isList, Field.senders] using w' j)]; rfl,
      List.find?_eq_none.2 fun f m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have := v' f m; cases f <;> simp_all [isList]
  have aud : (audited 0 t.audits (List.range t.candidates) 0).1 = range t.audits := by
    rw [R5.Walk.audited_zero _ _ _ (by simp [Task.candidates]), List.take_range, min_eq_left (by simp [Task.candidates])]; ext; simp
  simp only [Link.common, heardP, e, er, aud, R5.Walk.nth_zero]
  congr 1
  · rw [find_eqP _ _ fun f => by cases f <;> simp [loneP, lone], sumOf]
    clear u late first'
    induction F with
    | nil => rfl
    | cons f F ih => rw [List.findSome?_cons, List.findSome?_cons]; cases f <;> first | exact ih | simp [loneP, lone, R5.Walk.unpack_pack']
  · rw [find_eqP _ _ fun f => by cases f <;> simp [loneP, lone], clearOf]
    clear u late first'
    induction F with
    | nil => rfl
    | cons f F ih =>
      rw [List.findSome?_cons, List.findSome?_cons]
      cases f <;> first | exact ih | simp only [loneP, lone, Option.map_some, Option.bind_some, Option.elim]
      all_goals (simp only [R5.Walk.unpack_pack']; funext k; simp [cut, Form.span, span])
  · funext j
    cases first with
    | some f => rw [(first' u.2.1 j).1, listOf, (first' u.2.1 j).2]; rfl
    | none => rw [late u.2, listOf]; cases listed t F j <;> simp [R5.Walk.unpack_pack']
  · funext j
    cases first with
    | some f =>
      obtain ⟨l', y, z⟩ := u.2.2 j
      have : (cutP t F b ν ct x given i).peerLink w j = some l' := by
        simpa only [Cut.peerLink, Cut.bytes, (first' u.2.1 j).1, Option.elim] using Option.mem_def.1 y
      rw [if_pos ⟨u.1, Finset.notMem_empty j⟩, this]
      exact congrArg Sum.inl z
    | none => simp only [u.1, false_and, if_false, Cut.bytes, late u.2, Option.elim]; cases listed t F j <;> rfl
  · funext g n; simp
theorem handed_eqP {l : Link Tri} (e : l.task = t) (hk : t.slots ≠ 0) :
    l.received (cutP t F b ν ct x given l.party) = gotAll t F given l.party := by
  funext d j
  simp only [Link.received, e, hk, ne_eq, not_false_eq_true, if_true, gotAll, cutP]
  congr 1
  clear j
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases f
    case packed n => simp [Field.sources, pieceAtP]
    all_goals
      rw [List.findSome?_eq_none_iff.2 (by intro y m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl)]
      rfl
end MoulinMajority.ByteMove.PkWit.Pass
