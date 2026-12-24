import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.Plan
/-! # The move beside a corrupt member: WalkCut -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Walk
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Walk hiding First Shape audits_plain bytesAt cands_plain common_eq csAt cs_keys cutOf cut_eq find_eq find_seats handed_eq heard_eq listed_eq listed_first listed_late lone mem_act mem_ps pieceAt private_eq ps_find shape sort0 sort1 spreads st
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteBlame.Road (zip_keys cut_zip isList)
variable (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes)
def bytesAt (f : Field Tri) (j : Sit) : Bytes := match f with | .nonces => ν j | f => pack (f.entry t j) ((b j).entry j)
def lone : Field Tri → Option Bytes
  | .sum s x => some (pack x (∑ j ∈ s.toFinset, (b j).sum)) | .word c => some (zeros c) | .image c => some (pack [(true, c)] 0)
  | .clear c => some (pack [(false, c)] 0) | _ => none
def csAt : Field Tri → List ((Field Tri × Option Sit × Form × ℕ) × Bytes)
  | f@(.sum s x) => [((f, s.head?, x, 0), pack x (∑ j ∈ s.toFinset, (b j).sum))]
  | .nonces => ((Field.nonces (G := Tri)).senders t).map fun j => ((.nonces, some j, [], 64), ν j)
  | f@(.list _) | f@(.echo ..) => (f.senders t).map fun j => ((f, some j, f.entry t j, 0), pack (f.entry t j) ((b j).entry j))
  | f@(.word c) => [((f, none, [], c), zeros c)]
  | f@(.image c) => [((f, none, [(true, c)], 0), pack [(true, c)] 0)]
  | f@(.clear c) => [((f, none, [(false, c)], 0), pack [(false, c)] 0)]
  | _ => []
def pieceAt (i : Sit) (f : Field Tri) (j : Sit) : Bytes := match f with
  | .ciphertexts .. => ct j i | .deal d => pack (dealForm t d) ((b j).deal d i) | .echo .. => zeros 32
  | .batched .. => pack (f.piece t).1 ((b j).entry i) ++ zeros 32 | .packed _ => pack (f.pieceAt t j).1 0 | _ => []
def cutOf (i : Sit) : Cut Tri := ⟨(F.flatMap (csAt t b ν)).map fun y => ((y.1.1, y.1.2.1), y.2),
  F.flatMap fun f => (f.sources t i).map fun j => ((f, j), pieceAt t b ct i f j)⟩
variable {t F b ν ct}
theorem cs_keys : (F.flatMap fun f => (((f.senders t).map some ++ [none]).zip (f.common t)).map (f, ·)) =
    (F.flatMap (csAt t b ν)).map (·.1) := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun f _ => ?_
  cases f <;> simp only [csAt, Field.common, Field.senders, zip_keys, List.map_map, List.zip_nil_right, List.map_nil] <;> try rfl
  rename_i s _ _; cases s <;> simp
theorem common_eq : commonOf t F b ν = ((F.flatMap (csAt t b ν)).map (·.2)).flatten := by
  rw [List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun f _ => ?_
  cases f <;> simp [csAt, List.flatMap_def, Function.comp_def, Field.senders]
theorem private_eq (i : Sit) : privateOf t F b ct i = ((cutOf t F b ν ct i).ps.map (·.2)).flatten := by
  rw [cutOf, List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun f _ => ?_
  simp only [Function.comp_def, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun j _ => ?_
  cases f <;> rfl
theorem mem_ps {i y} : y ∈ (cutOf t F b ν ct i).ps ↔ y.1.1 ∈ F ∧ y.1.2 ∈ y.1.1.sources t i ∧ y.2 = pieceAt t b ct i y.1.1 y.1.2 := by
  simp only [cutOf, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, a, _, c, e⟩ => by subst e; exact ⟨a, c, rfl⟩, fun ⟨a, c, e⟩ => ⟨_, a, _, c, Prod.ext rfl e.symm⟩⟩
theorem cut_eq {l : Link Tri} (e : l.task = t) (e' : l.fields = F) (hν : ∀ j, (ν j).length = 64)
    (hc : ∀ a a' j, Field.ciphertexts a a' ∈ F → j ∈ (Field.ciphertexts a a').sources t l.party → (ct j l.party).length = 1568) :
    l.cut (commonOf t F b ν) (privateOf t F b ct l.party) = some (cutOf t F b ν ct l.party) := by
  obtain ⟨a, a'⟩ := cut_zip (F.flatMap (csAt t b ν)) (fun x : Field Tri × Option Sit × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1)) (by
    intro y u
    obtain ⟨f, -, u⟩ := List.mem_flatMap.1 u
    cases f <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u
    case nonces => obtain ⟨j, -, rfl⟩ := u; exact ⟨0, _, rfl, hν j⟩
    case word => rw [u]; exact ⟨0, _, rfl, by simp⟩
    case sum => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case image => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case clear => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    all_goals obtain ⟨j, -, rfl⟩ := u; exact ⟨_, [], (List.append_nil _).symm, rfl⟩)
  obtain ⟨c, d⟩ := cut_zip (cutOf t F b ν ct l.party).ps (fun x : Field Tri × Sit => x.1.pieceAt t x.2) id (by
    rintro ⟨⟨f, j⟩, y⟩ u
    obtain ⟨m, v, y'⟩ := mem_ps.1 u
    dsimp only at m v y' ⊢; subst y'
    cases f
    case ciphertexts => exact ⟨0, _, rfl, hc _ _ j m v⟩
    case deal => exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case echo => exact ⟨0, _, rfl, by simp [Field.pieceAt, Field.piece]⟩
    case batched => exact ⟨_, _, rfl, by simp [zeros, Field.pieceAt, Field.piece]⟩
    case packed => exact ⟨0, [], (List.append_nil _).symm, rfl⟩
    all_goals exact ⟨0, _, rfl, rfl⟩)
  have k : (F.flatMap fun f => (f.sources t l.party).map (f, ·)) = (cutOf t F b ν ct l.party).ps.map (·.1) := by
    rw [cutOf, List.map_flatMap]; simp only [List.map_map, Function.comp_def]
  simp only [Link.cut, e, e', cs_keys (b := b) (ν := ν), k, common_eq, private_eq (ν := ν), a, c, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, a']
  simpa [cutOf] using d
theorem find_seats {κ : Type} (L : List Sit) (w : Sit → κ) (p : κ → Bool) (j : Sit) (u : ∀ i, p (w i) = decide (i = j)) :
    (L.map w).find? p = if j ∈ L then some (w j) else none := by
  induction L with
  | nil => rfl
  | cons i L ih => by_cases e : i = j <;> simp [u, e, ih, Ne.symm, eq_comm]
theorem listed_eq (i j : Sit) : (cutOf t F b ν ct i).listed j =
    (F.find? fun f => isList f ∧ j ∈ f.senders t).map fun f => (f, bytesAt t b ν f j) := by
  simp only [Cut.listed, cutOf]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.map_append, List.find?_append, Option.map_or, ih, List.find?_cons]
    cases f <;> simp only [csAt, List.map_map, List.map_nil, List.map_cons, List.find?_nil, List.find?_cons, isList] <;>
      first | (rw [find_seats _ _ _ j (by intro i; simp)]; split_ifs with u <;> simp [u, bytesAt]) | simp
theorem find_eq {β : Type} (i : Sit) (p : Field Tri → Option β) (u : ∀ f, lone b f = none → p f = none) :
    (cutOf t F b ν ct i).find p = F.findSome? fun f => (p f).bind fun y => (lone b f).map (y, ·) := by
  simp only [Cut.find, cutOf]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.map_append, List.findSome?_append, ih, List.findSome?_cons]
    generalize List.findSome? _ F = rest
    have one : ((csAt t b ν f).map fun y => ((y.1.1, y.1.2.1), y.2)).findSome? (fun y => (p y.1.1).map (·, y.2)) =
        (p f).bind fun y => (lone b f).map (y, ·) := by
      have := u f
      cases f <;> simp only [csAt, lone, List.map_map, List.map_nil, List.map_cons, List.findSome?_nil, List.findSome?_cons, true_imp_iff] at this ⊢
      all_goals first | (simp [this]; done) | (cases p _ <;> simp)
    rw [one]; cases (p f).bind _ <;> rfl
theorem ps_find {i j : Sit} (p : Field Tri → Prop) {q : (Field Tri × Sit) × Bytes → Bool} {q' : Field Tri → Bool} {x} (hx : F.find? q' = x)
    (hq : ∀ f i y, q ((f, i), y) ↔ i = j ∧ p f) (hq' : ∀ f, q' f ↔ j ∈ f.sources t i ∧ p f) :
    (cutOf t F b ν ct i).ps.find? q = x.map fun f => ((f, j), pieceAt t b ct i f j) := by
  subst hx
  simp only [cutOf]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.find?_append, List.find?_cons, ih]
    by_cases w : p f
    · rw [find_seats _ _ _ j (by intro i; rw [Bool.eq_iff_iff]; simp [hq, w])]
      by_cases m : j ∈ f.sources t i
      · simp [m, (hq' f).2 ⟨m, w⟩]
      · simp [m, Bool.eq_false_iff.2 (mt (hq' f).1 fun u => m u.1)]
    · rw [List.find?_eq_none.2 (by simp [hq, w])]; simp [Bool.eq_false_iff.2 (mt (hq' f).1 fun u => w u.2)]
def spreads : Field Tri → Prop | .batched .. => True | _ => False
theorem handed_eq {l : Link Tri} (e : l.task = t) (e' : l.last = b l.party) (hk : t.slots = 0) :
    l.received (cutOf t F b ν ct l.party) = handOf t F b l.party := by
  funext d j
  simp only [Link.received, handOf, e, e', hk, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs with v
  · rw [v]
  generalize w : List.find? _ F = x
  rw [ps_find (j := j) (fun f => spreads f ∨ f = .deal d) w (fun f _ _ => by cases f <;> simp [spreads]) fun f => by cases f <;> simp [spreads]]
  rcases x with _ | f
  · rfl
  have w := List.find?_some w
  rcases (of_decide_eq_true w).2 with w | rfl
  · cases f <;> simp at w
    simp [pieceAt, unpack_append, unpack_pack']
  · simp [pieceAt, Field.piece, unpack_pack']
end MoulinHelped.Moved.ByteMove.Hand.Walk
