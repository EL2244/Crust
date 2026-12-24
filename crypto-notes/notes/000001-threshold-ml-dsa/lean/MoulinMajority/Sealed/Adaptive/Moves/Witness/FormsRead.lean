import MoulinMajority.Sealed.Adaptive.Moves.Witness.FormsRoute
import MoulinMajority.Proof.CallFormCut
/-! # How a party reads a reply -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Byte
open MoulinMajority.ByteBlame.Road (zip_keys cut_zip)
variable {G : Setup} {K : MoulinMajority.Kem} {d : ℕ} {i j : Party G}

/-! ## The pieces of a reply -/
section
variable (t : Task G) (F : List (Field G)) (b : Party G → Message G) (ν : Party G → Dig) (c : Party G → Ct) (τ : Party G → Party G → Mac)
def isList : Field G → Bool | .nonces | .list _ | .echo .. => true | _ => false
def bytesAt (f : Field G) (j : Party G) : Bytes := match f with | .nonces => List.ofFn (ν j) | f => pack (f.entry t j) ((b j).entry j)
def lone : Field G → Option Bytes
  | .sum s x => some (pack x (∑ j ∈ s.toFinset, (b j).sum)) | .word n => some (List.replicate n 0) | .image n => some (pack [(true, n)] 0)
  | .clear n => some (pack [(false, n)] 0) | _ => none
def csAt : Field G → List ((Field G × Option (Party G) × MoulinMajority.Form × ℕ) × Bytes)
  | f@(.sum s x) => [((f, s.head?, x, 0), pack x (∑ j ∈ s.toFinset, (b j).sum))]
  | .nonces => ((Adaptive.OnBytes.Field.nonces (G := G)).senders t).map fun j => ((.nonces, some j, [], 64), List.ofFn (ν j))
  | f@(.list _) | f@(.echo ..) => (f.senders t).map fun j => ((f, some j, f.entry t j, 0), pack (f.entry t j) ((b j).entry j))
  | f@(.word n) => [((f, none, [], n), List.replicate n 0)]
  | f@(.image n) => [((f, none, [(true, n)], 0), pack [(true, n)] 0)]
  | f@(.clear n) => [((f, none, [(false, n)], 0), pack [(false, n)] 0)]
  | _ => []
def pieceOf (i : Party G) (f : Field G) (j : Party G) : Bytes := match f with
  | .ciphertexts .. => List.ofFn (c j) | .deal e => pack (dealForm t e) ((b j).deal e i) | .echo .. => List.ofFn (τ j i)
  | .batched .. => pack (f.piece t).1 ((b j).entry i) ++ List.ofFn (τ j i) | .packed _ => pack (f.pieceAt t j).1 0 | _ => []
def csOf : Cut G := ⟨(F.flatMap (csAt t b ν)).map fun y => ((y.1.1, y.1.2.1), y.2), []⟩
def psOf (i : Party G) : Cut G := ⟨[], F.flatMap fun f => (f.sources t i).map fun j => ((f, j), pieceOf t b c τ i f j)⟩
end
variable {t : Task G} {F : List (Field G)} {b : Party G → Message G} {ν : Party G → Dig} {c : Party G → Ct} {τ : Party G → Party G → Mac}
theorem cs_keys : (F.flatMap fun f => (((f.senders t).map some ++ [none]).zip (f.common t)).map (f, ·)) = (F.flatMap (csAt t b ν)).map (·.1) := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun f _ => ?_
  cases f <;> simp only [csAt, Adaptive.OnBytes.Field.common, Adaptive.OnBytes.Field.senders, zip_keys, List.map_map, List.zip_nil_right, List.map_nil] <;> try rfl
  rename_i s _ _; cases s <;> simp
theorem common_cut : commonCut t F (F.flatMap fun f => ((csAt t b ν f).map (·.2)).flatten) = some (csOf t F b ν) := by
  obtain ⟨a, a'⟩ := cut_zip (F.flatMap (csAt t b ν)) (fun x : Field G × Option (Party G) × MoulinMajority.Form × ℕ => x.2.2) (fun x => (x.1, x.2.1)) (by
    intro y u
    obtain ⟨f, -, u⟩ := List.mem_flatMap.1 u
    cases f <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u
    case nonces => obtain ⟨j, -, rfl⟩ := u; exact ⟨0, List.ofFn (ν j), rfl, List.length_ofFn⟩
    case word => rw [u]; exact ⟨0, _, rfl, List.length_replicate⟩
    case sum => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case image => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case clear => rw [u]; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    all_goals obtain ⟨j, -, rfl⟩ := u; exact ⟨_, [], (List.append_nil _).symm, rfl⟩)
  have e : (F.flatMap fun f => ((csAt t b ν f).map (·.2)).flatten) = ((F.flatMap (csAt t b ν)).map (·.2)).flatten := by
    rw [List.map_flatMap, List.flatMap_def (l := F) (f := fun f => (csAt t b ν f).map _), List.flatten_flatten, List.map_map, ← List.flatMap_def]; rfl
  simp only [commonCut, cs_keys (b := b) (ν := ν), e, a, Option.map_some, a', csOf]
theorem mem_ps {y} : y ∈ (psOf t F b c τ i).ps ↔ y.1.1 ∈ F ∧ y.1.2 ∈ y.1.1.sources t i ∧ y.2 = pieceOf t b c τ i y.1.1 y.1.2 := by
  simp only [psOf, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, a, _, c, e⟩ => by subst e; exact ⟨a, c, rfl⟩, fun ⟨a, c, e⟩ => ⟨_, a, _, c, Prod.ext rfl e.symm⟩⟩
theorem own_cut {l : Link G} (e : l.task = t) (e' : l.fields = F) (e'' : l.party = i) :
    ownCut l (F.flatMap fun f => (f.sources t i).flatMap (pieceOf t b c τ i f)) = some (psOf t F b c τ i) := by
  obtain ⟨a, a'⟩ := cut_zip (psOf t F b c τ i).ps (fun x : Field G × Party G => x.1.pieceAt t x.2) id (by
    rintro ⟨⟨f, j⟩, y⟩ u
    obtain ⟨m, v, y'⟩ := mem_ps.1 u
    dsimp only at m v y' ⊢; subst y'
    cases f
    case ciphertexts => exact ⟨0, List.ofFn (c j), (List.nil_append _).symm, List.length_ofFn⟩
    case deal => exact ⟨_, [], (List.append_nil _).symm, rfl⟩
    case echo => exact ⟨0, List.ofFn (τ j i), rfl, List.length_ofFn⟩
    case batched => exact ⟨_, List.ofFn (τ j i), rfl, List.length_ofFn⟩
    case packed => exact ⟨0, [], (List.append_nil _).symm, rfl⟩
    all_goals exact ⟨0, _, rfl, rfl⟩)
  have k : (F.flatMap fun f => (f.sources t i).map (f, ·)) = (psOf t F b c τ i).ps.map (·.1) := by
    rw [psOf, List.map_flatMap]; simp only [List.map_map, Function.comp_def]
  have u : (F.flatMap fun f => (f.sources t i).flatMap (pieceOf t b c τ i f)) = ((psOf t F b c τ i).ps.map (·.2)).flatten := by
    rw [psOf, List.map_flatMap, List.flatMap_def (l := F) (f := fun f => List.map _ _), List.flatten_flatten, List.map_map, ← List.flatMap_def]
    exact List.flatMap_congr fun f _ => by simp only [Function.comp_def, List.map_map, ← List.flatMap_def]
  simp only [ownCut, e, e', e'', k, u, a, Option.map_some]
  exact congrArg (fun p => some (⟨[], p⟩ : Cut G)) (show _ = (psOf t F b c τ i).ps by simpa using a')
theorem find_seats {κ : Type} (L : List (Party G)) (w : Party G → κ) (p : κ → Bool) (j : Party G) (u : ∀ i, p (w i) = decide (i = j)) :
    (L.map w).find? p = if j ∈ L then some (w j) else none := by
  induction L with
  | nil => rfl
  | cons i L ih => by_cases e : i = j <;> simp [u, e, ih, Ne.symm, eq_comm]
theorem listed_eq (j : Party G) : (csOf t F b ν).listed j = (F.find? fun f => isList f ∧ j ∈ f.senders t).map fun f => (f, bytesAt t b ν f j) := by
  simp only [Adaptive.OnBytes.Cut.listed, csOf]
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, List.map_append, List.find?_append, Option.map_or, ih, List.find?_cons]
    cases f <;> simp only [csAt, List.map_map, List.map_nil, List.map_cons, List.find?_nil, List.find?_cons, isList] <;>
      first | (rw [find_seats _ _ _ j (by intro i; simp)]; split_ifs with u <;> simp [u, bytesAt]) | simp
theorem find_eq {β : Type} (p : Field G → Option β) (u : ∀ f, lone b f = none → p f = none) :
    (csOf t F b ν).find p = F.findSome? fun f => (p f).bind fun y => (lone b f).map (y, ·) := by
  simp only [Adaptive.OnBytes.Cut.find, csOf]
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
theorem ps_find (p : Field G → Prop) {q : (Field G × Party G) × Bytes → Bool} {q' : Field G → Bool} {x} (hx : F.find? q' = x)
    (hq : ∀ f i y, q ((f, i), y) ↔ i = j ∧ p f) (hq' : ∀ f, q' f ↔ j ∈ f.sources t i ∧ p f) :
    (psOf t F b c τ i).ps.find? q = x.map fun f => ((f, j), pieceOf t b c τ i f j) := by
  subst hx
  simp only [psOf]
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
theorem unpack_pack' (f v) : unpack f (pack f v) = cut (MoulinMajority.Form.span f) v := unpack_pack f v
def spreads : Field G → Prop | .batched .. => True | _ => False
theorem handed_eq {l : Link G} (e : l.task = t) (e' : l.last.entry i = (b i).entry i) (e'' : l.party = i) (hk : t.slots = 0) : l.received (psOf t F b c τ i) = handOf t F b i := by
  funext x j
  simp only [Adaptive.OnBytes.Link.received, handOf, e, e'', hk, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs with v
  · rw [v, e']
  generalize w : List.find? _ F = y
  rw [ps_find (j := j) (fun f => spreads f ∨ f = .deal x) w (fun f _ _ => by cases f <;> simp [spreads]) fun f => by cases f <;> simp [spreads]]
  rcases y with _ | f
  · rfl
  have w := List.find?_some w
  rcases (of_decide_eq_true w).2 with w | rfl
  · cases f <;> simp at w
    simp only [pieceOf, Option.map_some, Option.elim_some, unpack_append, unpack_pack', reduceCtorEq, if_false]
  · simp only [pieceOf, Adaptive.OnBytes.Field.piece, Option.map_some, Option.elim_some, unpack_pack', if_true]
theorem block_all {n : ℕ} (x : Fin n → Fin 256) : block n (List.ofFn x) 0 = x := funext fun k => by
  rw [block, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem tag_eq (k : Kind t) (pos : 1 ≤ d) (mi : i ∈ tagging t (d + 1)) (mj : j ∈ (echoAt t d).erase i) : tagIn (psOf t (fieldsAt t d) b c τ i) j = τ j i := by
  obtain ⟨f, mf, tg, s⟩ := mem_echo (mem_of_mem_erase mj)
  obtain ⟨-, fine, one⟩ := fields_fine k pos
  have fn := fine f mf
  have src : j ∈ f.sources t i := (mem_sources (by rintro _ rfl; exact fn)).2 ⟨s, by
    have ne := (ne_of_mem_erase mj).symm
    cases f <;> first | exact tg.elim | skip
    exacts [(List.mem_erase_of_ne ne).2 (fn.2.2.2.2.2.1 i mi), (List.mem_erase_of_ne ne).2 (mem_olds.2 (fn.2.2.1 ▸ mi))]⟩
  unfold tagIn
  obtain ⟨f', e⟩ : ∃ f', (fieldsAt t d).find? (fun f => decide (j ∈ f.sources t i ∧ Tags f)) = some f' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨f, mf, decide_eq_true ⟨src, tg⟩⟩)
  obtain rfl : f' = f := one _ (List.mem_of_find?_eq_some e) _ mf (by have := List.find?_some e; exact (of_decide_eq_true this).2) tg
  rw [ps_find (j := j) Tags e (fun f _ _ => by cases f <;> simp [Tags]) fun _ => decide_eq_true_iff, Option.map_some, Option.elim_some]
  cases f' <;> first | exact tg.elim | skip
  · simp only [pieceOf, List.length_ofFn, Nat.sub_self, List.drop_zero, block_all]
  · simp only [pieceOf, List.length_append, List.length_ofFn, Nat.add_sub_cancel, List.drop_left, block_all]

/-! ## The frame -/
theorem row_back (l : List Dig) : (List.range l.length).map (block 64 (l.flatMap List.ofFn)) = l := by
  refine List.ext_getElem (by simp) fun n u v => ?_
  rw [List.getElem_map, List.getElem_range]
  clear u
  induction l generalizing n with
  | nil => cases v
  | cons a l ih =>
    funext x
    rw [List.flatMap_cons, block]
    rcases n with _ | n
    · rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, show 64 * (n + 1) + x - 64 = 64 * n + x by omega]
      exact congrFun (ih n (by simpa using v)) x
theorem framed {u p s : Bytes} (row : List Dig) (h : u.length < 2 ^ 32) : let y := le 4 u.length ++ u ++ (p ++ s) ++ row.flatMap List.ofFn; let n := y.length - 64 * row.length - s.length
    ¬ y.length < 64 * row.length + s.length ∧ unframe (y.take n) = (u, p) ∧ (y.drop n).take s.length = s ∧ y.drop (n + s.length) = row.flatMap List.ofFn := by
  intro y n
  have y' : y = (le 4 u.length ++ u ++ p) ++ (s ++ row.flatMap List.ofFn) := by simp only [y, List.append_assoc]
  have l : y.length = (le 4 u.length ++ u ++ p).length + s.length + 64 * row.length := by
    rw [y', List.length_append, List.length_append (as := s), flat_length, Nat.add_assoc]
  have e : n = (le 4 u.length ++ u ++ p).length := by omega
  have t : y.take n = le 4 u.length ++ u ++ p := by rw [e, y']; exact List.take_left
  have d : y.drop n = s ++ row.flatMap List.ofFn := by rw [e, y']; exact List.drop_left
  refine ⟨by omega, ?_, by rw [d]; exact List.take_left, by rw [← List.drop_drop, d]; exact List.drop_left⟩
  have a : (le 4 u.length ++ u ++ p).take 4 = le 4 u.length := by rw [List.append_assoc]; exact List.take_left' (le_length ..)
  have b : (le 4 u.length ++ u ++ p).drop 4 = u ++ p := by rw [List.append_assoc]; exact List.drop_left' (le_length ..)
  rw [t, unframe, a, b, integer_le, Nat.mod_eq_of_lt (by simpa using h), List.take_left, List.drop_left]

/-! ## The two kinds of reply -/
theorem bare_kind (k : Kind t) : Kind (bare t) := by
  obtain rfl | ⟨key, h, rfl⟩ := k
  exacts [.inl rfl, .inr ⟨⟨0, 0, key.committee, 0, 0⟩, h, rfl⟩]
theorem mate_source (k : Kind t) (mi : i ∈ everyone t) (mj : j ∈ mates i t) : ∃ f ∈ fieldsAt t 0, j ∈ f.sources t i := by
  obtain rfl | ⟨key, -, rfl⟩ := k
  · exact ⟨.ciphertexts (born G).partyList (born G).partyList, by simp [fieldsAt, Task.rounds], (mem_sources (by rintro _ ⟨⟩)).2 ⟨mem_olds.2 (mem_of_mem_erase mj),
      (List.mem_erase_of_ne (ne_of_mem_erase mj).symm).2 (mem_olds.2 ((mem_union.1 mi).resolve_right (notMem_empty _)))⟩⟩
  have ne : i ≠ j := by
    rintro rfl
    unfold mates at mj; dsimp only at mj; split_ifs at mj with u
    exacts [notMem_erase _ _ mj, u mj]
  by_cases v : j ∈ (handed G key).receivers
  · exact ⟨.ciphertexts (handed G key).receiverList ((handed G key).partyList ++ (handed G key).receiverList), by simp [fieldsAt, Task.rounds],
      (mem_sources (by rintro _ ⟨⟩)).2 ⟨mem_news.2 v, (List.mem_erase_of_ne ne).2 (mem_both.2 mi)⟩⟩
  · unfold mates at mj; dsimp only at mj; split_ifs at mj with u
    swap; · exact (v mj).elim
    exact ⟨.ciphertexts (handed G key).partyList (handed G key).receiverList, by simp [fieldsAt, Task.rounds],
      (mem_sources (by rintro _ ⟨⟩)).2 ⟨mem_olds.2 ((mem_union.1 (mem_of_mem_erase mj)).resolve_right v), (List.mem_erase_of_ne ne).2 (mem_news.2 u)⟩⟩
theorem first_short (hG : Ready G) (k : Kind t) : (fieldsAt t 0).length ≤ 3 ∧ ∀ f ∈ fieldsAt t 0, (f.sources t i).length ≤ 256 := by
  have o : t.partyList.length ≤ 256 := short_list hG.1 k (sort_nodup ..) fun _ m => mem_both.1 (List.mem_append_left _ m)
  have w : t.receiverList.length ≤ 256 := short_list hG.1 k (sort_nodup ..) fun _ m => mem_both.1 (List.mem_append_right _ m)
  have a : (t.partyList ++ t.receiverList).length ≤ 256 := short_list hG.1 k (both_nodup k) fun _ => mem_both.1
  obtain rfl | ⟨key, -, rfl⟩ := k <;> refine ⟨by simp [fieldsAt, Task.rounds], fun f m => ?_⟩ <;> simp only [fieldsAt, Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at m
  · rcases m with rfl | rfl
    exacts [(List.length_filter_le ..).trans a, (List.length_filter_le ..).trans o]
  · rcases m with rfl | rfl | rfl
    exacts [(List.length_filter_le ..).trans a, (List.length_filter_le ..).trans o, (List.length_filter_le ..).trans w]
/-- The reply to round 1, with the nonces ν and the ciphertexts c for party i. -/
theorem reads_first (hG : Ready G) (k : Kind t) {a : Seat G} (ht : a.proc.t = t) (hd : a.proc.depth = 0) (mi : i ∈ everyone t) (ν : Party G → Dig) (c : Party G → Ct) {row : List Dig}
    (hr : row.length = #(everyone t)) : let common := ((placed t (everyone t)).map fun j => List.ofFn (ν j)).flatten
    let own := (fieldsAt t 0).flatMap fun f => (f.sources t i).flatMap fun j => List.ofFn (c j)
    common.length < 2 ^ 32 ∧ own.length < 2 ^ 63 ∧ ∃ u cts list, a.reads (gear K G) i (.reply (le 4 common.length ++ common ++ own ++ row.flatMap List.ofFn)) = pure (.greet u cts list own) ∧
      (gear K G).cts (bare t) i own = some cts ∧ (∀ j ∈ everyone t, u j = ν j) ∧ (∀ j ∈ mates i t, cts j = c j) ∧ list.common = common ∧ list.row = row ∧
      list i = row.getD ((placed t (everyone t)).idxOf i) 0 := by
  intro common own
  have few := all_few hG.1 k
  have short : common.length < 2 ^ 32 := by
    have : common.length = 64 * #(everyone t) := by
      rw [← length_placed (t := t), ← List.length_map ν, ← flat_length, List.flatMap_def, List.map_map]; rfl
    omega
  have c₁ : (gear K G).nonces t common = some fun j => block 64 ((csOf t [.nonces] (fun _ => {}) ν).bytes j) 0 := by
    have e : common = [Adaptive.OnBytes.Field.nonces].flatMap fun f => ((csAt t (fun _ => {}) ν f).map (·.2)).flatten := by
      simp only [common, placed_all k, List.flatMap_singleton, csAt, List.map_map]; rfl
    show (commonCut t [.nonces] common).map _ = _
    rw [e, common_cut]; rfl
  have same : fieldsAt (bare t) 0 = fieldsAt t 0 ∧ ∀ f ∈ fieldsAt t 0, f.sources (bare t) i = f.sources t i := by
    refine ⟨by obtain rfl | ⟨_, -, rfl⟩ := k <;> rfl, fun f m => ?_⟩
    obtain rfl | ⟨_, _, rfl⟩ := first_fields k f m
    · obtain rfl | ⟨_, -, rfl⟩ := k <;> rfl
    · rfl
  let x := psOf (bare t) (fieldsAt t 0) (fun _ => {}) c (fun _ _ => 0) i
  have c₂ : (gear K G).cts (bare t) i own = some fun j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0 := by
    have e : own = (fieldsAt t 0).flatMap fun f => (f.sources (bare t) i).flatMap (pieceOf (bare t) (fun _ => {}) c (fun _ _ => 0) i f) := List.flatMap_congr fun f m => by
      rw [same.2 f m]
      obtain rfl | ⟨_, _, rfl⟩ := first_fields k f m
      · exact List.flatMap_congr fun j u => absurd ((mem_sources (by rintro _ ⟨⟩)).1 u).2 List.not_mem_nil
      · rfl
    show (ownCut (linkAt (bare t) 0 i) own).map _ = _
    rw [link_eq (bare_kind k), e, own_cut (l := plainLink (bare t) 0 i) (t := bare t) (i := i) rfl same.1 rfl]; rfl
  obtain ⟨f₁, f₂, -, f₄⟩ := framed (p := own) (s := []) row short
  refine ⟨short, (flat_le (c := 256 * 1568) (first_short (i := i) hG k).1 fun f m => flat_le ((first_short hG k).2 f m) fun _ _ => List.length_ofFn.le).trans_lt (by norm_num),
    fun j => block 64 ((csOf t [.nonces] (fun _ => {}) ν).bytes j) 0, _, ⟨fun j => row.getD ((placed t (everyone t)).idxOf j) 0, common, row⟩, ?_, c₂, fun j m => ?_, fun j m => ?_, rfl, rfl, rfl⟩
  · unfold Seat.reads
    refine (if_neg (show NotBatch a.proc.t from ht ▸ not_batch k)).trans ?_
    simp only [ht, hd, Nat.zero_le, if_true, List.length_nil, List.append_nil, length_placed, ← hr] at f₁ f₂ f₄ ⊢
    rw [if_neg f₁, f₂, f₄]
    simp only [c₁, c₂, row_back]
  · dsimp only
    rw [Adaptive.OnBytes.Cut.bytes, listed_eq, List.find?_cons_of_pos (by simpa [isList, Adaptive.OnBytes.Field.senders, -List.mem_append] using mem_both.2 m)]
    exact block_all _
  · obtain ⟨f, mf, s⟩ := mate_source k mi m
    obtain ⟨f', e⟩ : ∃ f', (fieldsAt t 0).find? (fun f => decide (j ∈ f.sources (bare t) i ∧ True)) = some f' :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨f, mf, decide_eq_true ⟨same.2 f mf ▸ s, trivial⟩⟩)
    rw [ps_find (j := j) (fun _ => True) e (fun _ _ _ => by simp) fun _ => decide_eq_true_iff]
    obtain rfl | ⟨_, _, rfl⟩ := first_fields k f' (List.mem_of_find?_eq_some e)
    · have := List.find?_some e
      exact absurd ((mem_sources (by rintro _ ⟨⟩)).1 (of_decide_eq_true this).1).2 List.not_mem_nil
    · simp only [Option.map_some, Option.elim_some, pieceOf, block_all]
theorem read_common (k : Kind t) (pos : 1 ≤ d) (rid) : ∃ r, (gear K G).common t d rid 0 (commonOf t d b) = some r ∧ Carries t d b r := by
  have fine := (fields_fine k pos).2.1
  have R : roundAt t d = (t, fieldsAt t d) := by simp [roundAt, plain k]
  have e : commonOf t d b = (fieldsAt t d).flatMap fun f => ((csAt t b 0 f).map (·.2)).flatten := List.flatMap_congr fun f m => by
    have := fine f m
    cases f <;> first | exact this.elim | simp [csAt, List.flatMap_def, Function.comp_def]
  have z : t.audits = 0 := by obtain rfl | ⟨_, -, rfl⟩ := k <;> rfl
  show ∃ r, commonAt t d _ 0 _ = some r ∧ _
  unfold commonAt; rw [R]; dsimp only; rw [e, common_cut, Option.map_some]
  refine ⟨_, rfl, ?_, funext fun j => ?_, by dsimp only; rw [z]; exact ite_self _, rfl⟩ <;> dsimp only
  · rw [find_eq _ fun f => by cases f <;> simp [lone], sumOf]
    induction fieldsAt t d with
    | nil => rfl
    | cons f F ih => rw [List.findSome?_cons, List.findSome?_cons]; cases f <;> first | exact ih | simp [lone, unpack_pack']
  · rw [listed_eq, listOf, show List.find? _ (fieldsAt t d) = listedBy t (fieldsAt t d) j from List.find?_congr fun f m => by
      have := fine f m
      cases f <;> first | exact this.elim | simp [isList]]
    rcases u : listedBy t (fieldsAt t d) j with _ | f
    · rfl
    have := fine f (List.mem_of_find?_eq_some u)
    cases f <;> first | exact this.elim | exact unpack_pack ..
/-- A later reply, with the sum σ. -/
theorem reads_later (hG : Ready G) (k : Kind t) (pos : 1 ≤ d) (_le : d ≤ lastOf t) {a : Seat G} (ht : a.proc.t = t) (hd : a.proc.depth = d) (mi : i ∈ tagging t (d + 1))
    (hl : lastEntry i a.proc.memory = (b i).entry i) (σ : Mark) {row : List Dig} (hr : row.length = #(everyone t)) :
    let common := commonOf t d b; let own := privateOf t d b τ i ++ if d = 1 then [] else List.ofFn σ
    ∃ r τ' list, a.reads (gear K G) i (.reply (le 4 common.length ++ common ++ own ++ row.flatMap List.ofFn)) =
        pure (.layer (.reply r (handOf t (fieldsAt t d) b i) τ' (if d = 1 then none else some σ) list own)) ∧
      Carries t d b r ∧ (∀ j ∈ (echoAt t d).erase i, τ' j = τ j i) ∧ list.common = common ∧ list.row = row ∧ list i = row.getD ((placed t (everyone t)).idxOf i) 0 := by
  intro common own
  have fine := (fields_fine k pos).2.1
  obtain ⟨r, cr, car⟩ := read_common (K := K) (b := b) k pos a.proc.rid
  let x := psOf t (fieldsAt t d) b 0 τ i
  have ow : (gear K G).own t d i ((b i).entry i) (privateOf t d b τ i) = some (handOf t (fieldsAt t d) b i, tagIn x) := by
    have e : privateOf t d b τ i = (fieldsAt t d).flatMap fun f => (f.sources t i).flatMap (pieceOf t b 0 τ i f) := List.flatMap_congr fun f m => by
      have := fine f m
      cases f <;> first | exact this.elim | rfl
    show (let l : Link G := { linkAt t d i with last := { entry := fun _ => (b i).entry i } }; (ownCut l _).map fun x => (l.received x, tagIn x)) = _
    rw [link_eq k]
    show (ownCut (plainLink t d i { entry := fun _ => (b i).entry i }) _).map (fun x => ((plainLink t d i { entry := fun _ => (b i).entry i }).received x, tagIn x)) = _
    rw [e, own_cut (t := t) (F := fieldsAt t d) (i := i) rfl rfl rfl, Option.map_some, handed_eq (t := t) (i := i) rfl rfl rfl (plain k)]
  let s : Bytes := if d = 1 then [] else List.ofFn σ
  have sl : s.length = if d ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> first | rfl | omega
  obtain ⟨f₁, f₂, f₃, f₄⟩ := framed (p := privateOf t d b τ i) (s := s) row (sizes (τ := τ) (i := i) hG k).1
  refine ⟨r, tagIn x, ⟨fun j => row.getD ((placed t (everyone t)).idxOf j) 0, common, row⟩, ?_, car, fun j m => tag_eq k pos mi m, rfl, rfl, rfl⟩
  unfold Seat.reads
  refine (if_neg (show NotBatch a.proc.t from ht ▸ not_batch k)).trans ?_
  simp only [ht, hd, hl, length_placed, ← hr, ← sl]
  rw [if_neg f₁, f₂, f₃, f₄, if_neg (show d ≠ 0 by omega)]
  simp only [cr, ow, row_back]
  congr 3
  by_cases v : d = 1
  · rw [if_pos (by rw [sl, if_pos v.le]), if_pos v]
  · rw [if_neg (by rw [sl, if_neg (by omega)]; decide), if_neg v]; simp only [s, if_neg v, block_all]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms
