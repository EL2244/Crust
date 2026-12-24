import MoulinHelped.Proof.CallFormParts
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Byte
variable {G : Setup} {l l' : Link G} {t : Task G} {i j : Party G} {f f' : Field G} {m : Party G → Parts G} {word : Bytes} {n : ℕ}
  {given : Bool → Party G → Vals}

def Formal (t : Task G) : Field G → Prop
  | .ciphertexts .. => False
  | .sum s _ | .toCoordinator s _ | .octets s => s ⊆ t.partyList
  | .echo _ a b .. => a = t.partyList ∧ b ⊆ t.partyList ∧ b.Nodup
  | _ => True
def isList : Field G → Bool | .nonces | .list _ | .echo .. => true | _ => false
theorem isList_iff : isList f ↔ Pure.Lists f := by cases f <;> simp [isList, Pure.Lists]
theorem batch_news (hb : Batch t) : t.receiverList = [] := by
  obtain ⟨-, h⟩ := hb; cases t <;> simp [Task.receiverList, Task.receivers] at h ⊢
theorem rounders_olds : t.rounders.sort (· ≤ ·) ⊆ t.partyList := fun _ h =>
  mem_olds.2 (t.holders_subset ((mem_sort _).1 (List.take_subset _ _ (List.mem_toFinset.1 ((mem_sort _).1 h)))))
theorem keepers_olds : t.signers.sort (· ≤ ·) ⊆ t.partyList := fun j h => by
  have u := (mem_sort _).1 h
  refine mem_olds.2 ?_
  cases t with
  | batch S key K => exact (Finset.mem_filter.1 u).1
  | _ => simp [Task.signers] at u

theorem batch_plain (hb : Batch l.task) (h : f ∈ l.fields) : Formal l.task f := by
  have d := dealers_sub (t := l.task); have r := rounders_olds (t := l.task); have kp := keepers_olds (t := l.task)
  have w : dealtTo l.task true ⊆ l.task.partyList := fun _ u => mem_olds.2 (l.task.holders_subset ((mem_sort _).1 u))
  have o : l.task.partyList.Nodup := sort_nodup ..
  have w₁ : (dealtTo l.task true).Nodup := sort_nodup ..
  obtain ⟨S, key, ⟨K, k, w', T⟩, e⟩ : ∃ S key K, l.task = .batch S key K := by
    obtain ⟨-, h⟩ := hb; revert h; cases l.task <;> simp
  revert f
  unfold Link.fields; split_ifs
  · refine Keep.mem_getD (P := fun F => ∀ {f}, f ∈ F → Formal l.task f) ?_ (by simp)
    rw [e] at d r w o w₁ ⊢
    cases k
    · simp [Task.rounds, checkRounds, Formal, d, r, o]
    · simp [Task.rounds, Formal, d, r, w, w₁]
  · exact Keep.mem_getD (P := fun F => ∀ {f}, f ∈ F → Formal l.task f) (by simp [fastRounds, Formal, kp]) (by simp)
  · exact Keep.mem_getD (P := fun F => ∀ {f}, f ∈ F → Formal l.task f) (by simp [onlineRounds, Formal, o]) (by simp)

theorem one_list (h : f ∈ l.fields) (h' : f' ∈ l.fields) (u : Pure.Lists f) (u' : Pure.Lists f') : f = f' := by
  have c : l.fields.countP isList ≤ 1 := by
    have a : l.task.rounds.all (fun F => (F.countP isList).ble 1) = true := by rcases l.task with _ | ⟨S, key, K, _ | k, w, T⟩ | _ <;> rfl
    have b : (onlineRounds l.task l.attempts l.live l.taken).all (fun F => (F.countP isList).ble 1) = true := rfl
    have b' : (fastRounds l.task l.attempts l.live).all (fun F => (F.countP isList).ble 1) = true := rfl
    unfold Link.fields; split_ifs
    · exact Keep.mem_getD (P := fun F => F.countP isList ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 a F m)) (by simp)
    · exact Keep.mem_getD (P := fun F => F.countP isList ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 b' F m)) (by simp)
    · exact Keep.mem_getD (P := fun F => F.countP isList ≤ 1) (fun F m => Nat.le_of_ble_eq_true (List.all_eq_true.1 b F m)) (by simp)
  exact Option.some.inj ((find_one c h (isList_iff.2 u)).symm.trans (find_one c h' (isList_iff.2 u')))

theorem senders_old (hb : Batch l.task) (h : f ∈ l.fields) (u : j ∈ f.senders l.task) : j ∈ l.task.parties := by
  have p := batch_plain hb h
  refine mem_olds.1 ?_
  cases f <;> first | exact p.elim | exact dealers_sub u | exact p u | exact p.1 ▸ u | exact u | cases u | skip
  simpa [Field.senders, batch_news hb] using u
theorem not_target (hb : Batch l.task) (h : f ∈ l.fields) : i ∉ f.targets l.task i := by
  have p := batch_plain hb h
  have no : i ∉ l.task.partyList.erase i := (Finset.sort_nodup ..).not_mem_erase
  cases f <;> first | exact p.elim | exact no | exact List.not_mem_nil | skip
  · exact fun u => (of_decide_eq_true (List.mem_filter.1 u).2).2.2.1 rfl
  · exact p.2.2.not_mem_erase

variable (l m word given)
def atN (j : Party G) (n : ℕ) : List Bytes := (m j)[n]?.elim [] (·.2)
def csAt : Field G × ℕ → List ((Field G × Option (Party G) × Form × ℕ) × Bytes)
  | (f@(.sum s x), n) => [((f, s.head?, x, 0), pack x (s.map fun j => unpack x ((atN m j n).headD [])).sum)]
  | (.nonces, n) => ((Field.nonces (G := G)).senders l.task).map fun j => ((.nonces, some j, [], 64), (atN m j n).headD [])
  | (f@(.list _), n) | (f@(.echo ..), n) => (f.senders l.task).map fun j => ((f, some j, f.entry l.task j, 0), (atN m j n).headD [])
  | (f@(.word c), _) => [((f, none, [], c), word)]
  | (f@(.image c), _) => [((f, none, [(true, c)], 0), word)]
  | (f@(.clear c), _) => [((f, none, [(false, c)], 0), word)]
  | _ => []
def pieceAt (j : Party G) (f : Field G) (n : ℕ) (i : Party G) : Bytes := let k := (f.targets l.task i).idxOf j
  match f with
  | .deal _ => (atN m i n).getD k [] | .echo .. => (atN m i n).getD (k + 1) []
  | .packed e => (vectors l.task e).flatMap fun x => let g := gotAt l.task j e x; pack [(x.2.1, g.length)] fun y => given x.1 j (g.getD y 0)
  | .batched .. => pack (f.piece l.task).1 (codeword l.task.f (m i).toCoordinator (G.point j)) ++ (atN m i n).getD (k + 1) [] | _ => []
def csOf' : List ((Field G × Option (Party G)) × Bytes) := (l.fields.zipIdx.flatMap (csAt l m word)).map fun y => ((y.1.1, y.1.2.1), y.2)
def psOf (j : Party G) : List ((Field G × Party G) × Bytes) :=
  l.fields.zipIdx.flatMap fun y => (y.1.sources l.task j).map fun i => ((y.1, i), pieceAt l m given j y.1 y.2 i)
variable {l m word given}
theorem zip_keys {ι κ : Type} (L : List ι) (w : ι → κ) : (L.map some ++ [none]).zip (L.map w) = L.map fun j => (some j, w j) := by
  induction L <;> simp_all
theorem flatMap_idx {ι κ : Type} (L : List ι) (w : ι → List κ) : L.flatMap w = L.zipIdx.flatMap fun y => w y.1 := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 L, List.flatMap_map]
theorem cs_keys' : (l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)) =
    (l.fields.zipIdx.flatMap (csAt l m word)).map (·.1) := by
  rw [flatMap_idx, List.map_flatMap]
  refine List.flatMap_congr fun ⟨f, n⟩ _ => ?_
  cases f <;> simp only [csAt, Field.common, Field.senders, zip_keys, List.map_map, List.zip_nil_right, List.map_nil] <;> try rfl
  rename_i s _ _; cases s <;> simp
theorem common_eq : (formReply l m word given).common = ((l.fields.zipIdx.flatMap (csAt l m word)).map (·.2)).flatten := by
  rw [List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun ⟨f, n⟩ _ => ?_
  cases f <;> simp [csAt, atN, List.flatMap_def, Function.comp_def]
theorem formed_own : (formReply l m word given).own j = ((psOf l m given j).map (·.2)).flatten := by
  rw [psOf, List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun ⟨f, n⟩ _ => ?_
  simp only [Function.comp_def, List.map_map, ← List.flatMap_def]
  rfl
theorem ps_keys : (l.fields.flatMap fun f => (f.sources l.task j).map (f, ·)) = (psOf l m given j).map (·.1) := by
  rw [flatMap_idx, psOf, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem Fitted.formed (h : Fitted l m) (u : j ∈ l.task.parties) : Formed l j (m j) :=
  (h j).elim (fun ⟨_, e⟩ => formed_of_parts e) fun e => (e.1 u).elim
theorem Formed.at (h : Formed l j (m j)) (e : (f, n) ∈ l.fields.zipIdx) : (f, atN m j n) ∈ m j := by
  have e' : ((m j).map (·.1))[n]? = some f := h.1 ▸ List.mk_mem_zipIdx_iff_getElem?.1 e
  rw [List.getElem?_map, Option.map_eq_some_iff] at e'
  obtain ⟨⟨_, x⟩, u, rfl⟩ := e'
  rw [atN, u]; exact List.mem_of_getElem? u
theorem at_fits (hb : Batch l.task) (h : Fitted l m) (e : (f, n) ∈ l.fields.zipIdx) (u : j ∈ f.senders l.task) :
    List.Forall₂ Fills (sentForm l j f) (atN m j n) :=
  let F := h.formed (senders_old hb (List.fst_mem_of_mem_zipIdx e) u); F.2 _ (F.at e)
theorem fits_getD {ι : Type} [BEq ι] [LawfulBEq ι] {R : ι → Bytes → Prop} {L : List ι} {x : List Bytes} (h : List.Forall₂ R L x) {a : ι} (u : a ∈ L) :
    R a (x.getD (L.idxOf a) []) := by
  have k := List.idxOf_lt_length_of_mem u
  have := h.get k (h.length_eq ▸ k)
  rw [List.getD_eq_getElem _ _ (h.length_eq ▸ k)]
  simpa using this
theorem cs_fit (hb : Batch l.task) (h : Fitted l m) (w : WordFits l word) : ∀ y ∈ l.fields.zipIdx.flatMap (csAt l m word), Fills y.1.2.2 y.2 := by
  intro y u
  obtain ⟨⟨f, n⟩, e, u⟩ := List.mem_flatMap.1 u
  have head (j) (c : j ∈ f.senders l.task) {a L} (v : sentForm l j f = a :: L) : Fills a ((atN m j n).headD []) := by
    have := at_fits hb h e c
    rw [v] at this; generalize atN m j n = x at this; cases this; assumption
  cases f <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u
  case sum => rw [u]; exact fills_pack ..
  case word => rw [u]; exact fills_bytes (w.1 _ (List.fst_mem_of_mem_zipIdx e))
  case image => rw [u]; obtain ⟨v, rfl⟩ := w.2.1 _ (List.fst_mem_of_mem_zipIdx e); exact fills_pack ..
  case clear => rw [u]; obtain ⟨v, rfl⟩ := w.2.2 _ (List.fst_mem_of_mem_zipIdx e); exact fills_pack ..
  all_goals obtain ⟨j, c, rfl⟩ := u; exact head j c (if_neg (not_not.2 c))
theorem mem_psOf {e} : e ∈ psOf l m given j ↔ ∃ n, (e.1.1, n) ∈ l.fields.zipIdx ∧ e.1.2 ∈ e.1.1.sources l.task j ∧
    e.2 = pieceAt l m given j e.1.1 n e.1.2 := by
  simp only [psOf, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨⟨_, n⟩, a, _, b, c⟩ => by subst c; exact ⟨n, a, b, rfl⟩, fun ⟨n, a, b, d⟩ => ⟨_, a, _, b, Prod.ext rfl d.symm⟩⟩
theorem mem_sources (h : ∀ n, f ≠ .packed n) : i ∈ f.sources t j ↔ i ∈ f.senders t ∧ j ∈ f.targets t i := by
  cases f <;> first | exact (h _ rfl).elim | simp [Field.sources]
theorem pack_vectors {ι : Type} (L : List ι) (form : ι → Bool × ℕ) (v : ι → Vals) :
    ∃ u, (L.flatMap fun x => pack [form x] (v x)) = pack (L.map form) u := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons x L ih =>
    obtain ⟨u, e⟩ := ih
    refine ⟨cat (span (form x)) (v x) u, ?_⟩
    rw [List.flatMap_cons, e, List.map_cons, show ∀ w, pack (form x :: L.map form) w = pack [form x] w ++ pack (L.map form) (skip (span (form x)) w)
      from fun _ => by simp [pack]]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine pack_congr [form x] _ _ (fun i h => ?_) fun i h => ?_ <;> rw [span_one] at h <;> simp only [cat, if_pos h]
    · congr 1; funext i; simp [skip, cat]
theorem ps_fit (hb : Batch l.task) (h : Fitted l m) : ∀ y ∈ psOf l m given j, Fills (y.1.1.pieceAt l.task y.1.2) y.2 := by
  rintro ⟨⟨f, i⟩, y⟩ u
  obtain ⟨n, e, c, y'⟩ := mem_psOf.1 u
  dsimp only at e c y' ⊢; subst y'
  by_cases pk : ∃ n, f = .packed n
  · obtain ⟨_, rfl⟩ := pk
    obtain rfl := List.mem_singleton.1 c
    obtain ⟨u, e⟩ := pack_vectors (vectors l.task _) (fun x => (x.2.1, (gotAt l.task i _ x).length)) _
    exact ⟨u, [], e.trans (List.append_nil _).symm, rfl⟩
  obtain ⟨c, a⟩ := (mem_sources fun n e => pk ⟨n, e⟩).1 c
  have v := at_fits hb h e c
  have p := batch_plain hb (List.fst_mem_of_mem_zipIdx e)
  unfold sentForm at v; dsimp only at v; rw [if_neg (not_not.2 c)] at v
  cases f <;> first | exact p.elim | exact (List.not_mem_nil a).elim | skip
  · exact fits_getD (List.forall₂_map_left_iff.1 v) a
  all_goals simp only [pieceAt]; generalize atN m i n = x at v; cases v; rename_i v
  · exact fits_getD (List.forall₂_map_left_iff.1 v) a
  · exact ⟨_, _, rfl, (fits_getD (List.forall₂_map_left_iff.1 v) a).bytes⟩
theorem cut_zip {κ κ' : Type} (L : List (κ × Bytes)) (form : κ → Form × ℕ) (key : κ → κ') (h : ∀ y ∈ L, Fills (form y.1) y.2) :
    cutBy ((L.map (·.1)).map form) (L.map (·.2)).flatten = some (L.map (·.2)) ∧
      ((L.map (·.1)).map key).zip (L.map (·.2)) = L.map fun y => (key y.1, y.2) := by
  refine ⟨cut_complete _ _ ?_, by rw [List.map_map, List.zip_map']; rfl⟩
  rw [List.map_map]
  exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 h))
theorem cut_formed (hb : Batch l.task) (h : Fitted l m) (w : WordFits l word) (t : l'.task = l.task) (F : l'.fields = l.fields) :
    l'.cut (formReply l m word given).common ((formReply l m word given).own l'.party) = some ⟨csOf' l m word, psOf l m given l'.party⟩ := by
  obtain ⟨a, b⟩ := cut_zip _ (fun x : Field G × Option (Party G) × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1)) (cs_fit hb h w)
  obtain ⟨c, d⟩ := cut_zip _ (fun x : Field G × Party G => x.1.pieceAt l.task x.2) id (ps_fit (j := l'.party) (given := given) hb h)
  simp only [Link.cut, t, F, cs_keys' (m := m) (word := word), ps_keys (m := m) (given := given), common_eq, formed_own, a, c, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, b, csOf']
  simpa using d
end MoulinHelped.ByteBlame.Road
