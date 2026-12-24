import MoulinMajority.Sealed.Adaptive.Moves.Witness.FormsBase
/-! # How the network cuts the messages, and the sizes of all parts -/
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
open MoulinMajority.Check (ceilDiv)
variable {G : Setup} {K : MoulinMajority.Kem} {t : Task G} {d : ℕ} {i j : Party G} {b : Party G → Message G} {τ : Party G → Party G → Mac}

/-! ## Pieces -/
theorem look_key {κ β : Type} [BEq κ] [LawfulBEq κ] (v : κ → β) {a : κ} : ∀ {l : List κ}, a ∈ l → (l.zip (l.map v)).lookup a = some (v a)
  | c :: l, m => by
    by_cases u : a = c
    · subst u; simp
    · rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne u]; exact look_key v ((List.mem_cons.1 m).resolve_left u)
variable (t) in
/-- The bytes of a piece of the message x of j with the tags y. -/
def valAt (j : Party G) (x : Message G) (y : Party G → Mac) : Field G × Option (Party G) → Bytes
  | (.deal e, some i) => pack (dealForm t e) (x.deal e i)
  | (_, some i) => List.ofFn (y i)
  | (.sum _ u, none) => pack u x.sum
  | (.batched _ u, none) => pack [u] x.toCoordinator
  | (f, none) => pack (f.entry t j) (x.entry j)
theorem list_targets (x) : (Adaptive.OnBytes.Field.list x : Field G).targets t j = [] := rfl
theorem body_slots (k : Kind t) (pos : 1 ≤ d) (x : Message G) (o y) : body (linkAt t d j) x o y = (((slots t d j).map (·.1)).map (valAt t j x y)).flatten := by
  rw [link_eq k, slots, List.map_map, List.map_flatMap, List.flatMap_def, List.flatten_flatten, List.map_map, ← List.flatMap_def]
  refine List.flatMap_congr fun f m => ?_
  have := (fields_fine k pos).2.1 f (List.mem_of_mem_filter m)
  cases f <;> first | exact this.elim | simp [plainLink, valAt, List.flatMap_def, Function.comp_def, list_targets]
theorem slots_fill (k : Kind t) (pos : 1 ≤ d) (x : Message G) (y) : ∀ s ∈ slots t d j, ∃ v e, valAt t j x y s.1 = pack s.2.1 v ++ e ∧ e.length = s.2.2 := by
  intro s m
  obtain ⟨f, mf, m⟩ := List.mem_flatMap.1 m
  have := (fields_fine k pos).2.1 f (List.mem_of_mem_filter mf)
  cases f <;> first | exact this.elim | skip
  all_goals simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at m
  · obtain ⟨_, -, rfl⟩ := m; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
  · subst m; exact ⟨_, [], (List.append_nil _).symm, rfl⟩
  all_goals
    obtain rfl | ⟨_, -, rfl⟩ := m
    exacts [⟨_, [], (List.append_nil _).symm, rfl⟩, ⟨0, List.ofFn (y _), rfl, List.length_ofFn⟩]
theorem piece_eq (k : Kind t) (pos : 1 ≤ d) {m : Party G → Bytes} {x y} (hm : m j = body (linkAt t d j) x [] y) {f o} (h : (f, o) ∈ (slots t d j).map (·.1)) :
    piece t d m j f o = valAt t j x y (f, o) := by
  unfold piece; dsimp only
  rw [hm, body_slots k pos, cut_complete _ _ (by
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact slots_fill k pos x y), Option.getD_some, look_key _ h]; rfl
theorem key_none {f} (m : f ∈ fieldsAt t d) (s : j ∈ f.senders t) (h : ∀ e, f ≠ .deal e) : (f, none) ∈ (slots t d j).map (·.1) := by
  rw [slots, List.map_flatMap]
  refine List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨m, decide_eq_true s⟩, ?_⟩
  cases f <;> first | exact (h _ rfl).elim | exact .head _
theorem key_some {f} (m : f ∈ fieldsAt t d) (s : j ∈ f.senders t) (h : i ∈ f.targets t j) : (f, some i) ∈ (slots t d j).map (·.1) := by
  rw [slots, List.map_flatMap]
  refine List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨m, decide_eq_true s⟩, ?_⟩
  cases f <;> first | exact absurd h List.not_mem_nil | simp [h]
/-- The network forms the parts of a reply from the bodies of the messages. -/
theorem routes (_hG : Ready G) (k : Kind t) (pos : 1 ≤ d) (_le : d ≤ lastOf t) {m : Party G → Bytes} (hm : ∀ j ∈ tagging t d, m j = body (linkAt t d j) (b j) [] (τ j)) (c : Coded t d b) :
    commonIn t d m = commonOf t d b ∧ ∀ i, ownIn t d m i = privateOf t d b τ i := by
  have fine := (fields_fine k pos).2.1
  have at' {f j o} (mf : f ∈ fieldsAt t d) (s : j ∈ f.senders t) (h : (f, o) ∈ (slots t d j).map (·.1)) : piece t d m j f o = valAt t j (b j) (τ j) (f, o) :=
    piece_eq k pos (hm j (((fine f mf).senders k).2 j s)) h
  refine ⟨List.flatMap_congr fun f mf => ?_, fun i => List.flatMap_congr fun f mf => List.flatMap_congr fun j mj => ?_⟩
  · cases f <;> first | rfl | skip
    · rename_i s x
      dsimp only
      rw [sum_congr (s₁ := s.toFinset) rfl fun j u => (congrArg (unpack x) (at' mf (List.mem_toFinset.1 u) (key_none mf (List.mem_toFinset.1 u) nofun))).trans (unpack_pack ..), ← pack_cut x (∑ j ∈ _, (b j).sum),
        ← cutL_apply, map_sum]; rfl
    all_goals exact List.flatMap_congr fun j u => at' mf u (key_none mf u nofun)
  · have fn := fine f mf
    obtain ⟨s, u⟩ := (mem_sources (by rintro _ rfl; exact fn)).1 mj
    have e := at' mf s (key_some mf s u)
    cases f <;> first | exact absurd u List.not_mem_nil | exact fn.elim | exact e | skip
    rename_i name x
    dsimp only
    rw [e, at' mf s (key_none mf s nofun), c name x mf j (mem_olds.1 s) i (mem_olds.1 (List.mem_of_mem_erase u))]
    exact congrArg (fun v => pack _ (codeword _ v _) ++ _) (unpack_pack ..)

/-! ## Sizes -/
theorem flat_le {ι : Type} {l : List ι} {g : ι → Bytes} {n c : ℕ} (hl : l.length ≤ n) (h : ∀ a ∈ l, (g a).length ≤ c) : (l.flatMap g).length ≤ n * c := by
  refine le_trans ?_ (Nat.mul_le_mul_right c hl)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x m => h x (.tail _ m); have := h a (.head _)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem deal_size (k : Kind t) (e) : MoulinMajority.Form.size (dealForm t e) ≤ 2 ^ 21 := by
  have a := ceil_le (t.plan.count t e).1 t.width; have a' := ceil_le (t.plan.count t e).2 t.width
  have c : (t.plan.count t e).1 ≤ 2 ^ 18 ∧ (t.plan.count t e).2 ≤ 2 ^ 12 := by
    obtain rfl | ⟨key, -, rfl⟩ := k
    · obtain ⟨k1, k2⟩ : (born G).plan.k1 ≤ 2 ^ 12 ∧ (born G).plan.k2 ≤ 2 ^ 12 := folds 0
      cases e
      · exact ⟨show 30984 + 6151 + 32 + 16 * (born G).plan.k1 + 16 * (born G).plan.k2 ≤ _ by omega, show 16 ≤ _ by omega⟩
      · exact ⟨show 10147 + 8 ≤ _ by omega, show 1301 + 16 ≤ _ by omega⟩
    · cases e
      exacts [⟨show 32 ≤ _ by omega, show 64 ≤ _ by omega⟩, ⟨show 2960 ≤ _ by omega, show 1312 ≤ _ by omega⟩]
  simp only [Adaptive.OnBytes.dealForm, MoulinMajority.Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true, Bool.false_eq_true, if_false]
  omega
theorem entry_size {f} (h : Fine t d f) : MoulinMajority.Form.size (f.entry t j) ≤ 2 ^ 14 := by
  cases f <;> first | exact Nat.zero_le _ | exact h.2 | skip
  have := h.2.2.2.2.2.2
  simp only [Adaptive.OnBytes.Field.entry, MoulinMajority.Form.size, List.map_append, List.sum_append] at this ⊢
  split_ifs <;> simp <;> omega
theorem one_size {x : Bool × ℕ} {n} (h : n ≤ 2 ^ 11) : MoulinMajority.Form.size [(x.1, n)] ≤ 2 ^ 14 := by
  simp only [MoulinMajority.Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split_ifs <;> omega
theorem senders_le (hG : Ready G) (k : Kind t) {f} (h : Fine t d f) : (f.senders t).length ≤ 256 :=
  short_list hG.1 k (h.senders k).1 fun j m => (tagging_sub k).2.1 ((h.senders k).2 j m)
theorem sizes (hG : Ready G) (k : Kind t) : (commonOf t d b).length < 2 ^ 32 ∧ (privateOf t d b τ i).length < 2 ^ 63 := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · refine ⟨(flat_le (n := 3) (c := 0) ?_ fun f m => ?_).trans_lt (by norm_num), (flat_le (n := 3) (c := 0) ?_ fun f m => ?_).trans_lt (by norm_num)⟩
    · obtain rfl | ⟨_, -, rfl⟩ := k <;> simp [fieldsAt, Task.rounds]
    · obtain rfl | ⟨_, _, rfl⟩ := first_fields k f m <;> rfl
    · obtain rfl | ⟨_, -, rfl⟩ := k <;> simp [fieldsAt, Task.rounds]
    · obtain rfl | ⟨_, _, rfl⟩ := first_fields k f m <;> simp
  obtain ⟨two, fine, -⟩ := fields_fine k pos
  refine ⟨(flat_le (c := 256 * 2 ^ 14) two fun f m => ?_).trans_lt (by norm_num), (flat_le (c := 256 * 2 ^ 21) two fun f m => ?_).trans_lt (by norm_num)⟩ <;> have fn := fine f m
  · cases f <;> first | exact Nat.zero_le _ | skip
    · exact (pack_length ..).trans_le (fn.2.2.trans (by norm_num))
    all_goals exact flat_le (senders_le hG k fn) fun j _ => (pack_length ..).trans_le (entry_size fn)
  · refine flat_le (le_trans ?_ (senders_le hG k fn)) fun j _ => ?_
    · cases f <;> first | exact fn.elim | exact List.length_filter_le ..
    cases f <;> first | exact Nat.zero_le _ | skip
    · exact (pack_length ..).trans_le (deal_size k _)
    · exact List.length_ofFn.trans_le (by norm_num)
    · rename_i x _
      have := one_size (x := x) ((ceil_le x.2 (t.f + 1)).trans fn.2.2.2)
      rw [List.length_append, pack_length, List.length_ofFn]
      exact (Nat.add_le_add_right this _).trans (by norm_num)
theorem val_length (x x' : Message G) (y y') (s) : (valAt t j x y s).length = (valAt t j x' y' s).length := by
  rcases s with ⟨f, _ | i⟩ <;> cases f <;> simp only [valAt, pack_length _ _, List.length_ofFn]
theorem body_short (hG : Ready G) (k : Kind t) (two : 2 ≤ d) (x : Message G) (o y) : (body (linkAt t d i) x o y).length ≤ 2 ^ 21 := by
  obtain ⟨few, fine, -⟩ := fields_fine k (show 1 ≤ d by omega)
  rw [link_eq k]
  refine (flat_le (c := 2 ^ 20) ((List.length_filter_le ..).trans few) fun f m => ?_).trans (by norm_num)
  have fn := fine f (List.mem_of_mem_filter m)
  have tags {l : List (Party G)} (n : l.Nodup) (h : ∀ j ∈ l, j ∈ everyone t) : ((l.erase i).flatMap fun j => List.ofFn (y j)).length ≤ 256 * 32 :=
    flat_le ((List.length_erase_le).trans (short_list hG.1 k n h)) fun _ _ => List.length_ofFn.le
  cases f <;> first | exact fn.elim | skip
  · exact absurd fn (by show d ≠ 1; omega)
  · exact (pack_length ..).trans_le (fn.2.2.trans (by norm_num))
  · exact (pack_length ..).trans_le ((entry_size fn).trans (by norm_num))
  · rw [List.length_append, pack_length]
    exact (Nat.add_le_add (entry_size fn) (tags fn.2.2.1 fn.2.2.2.2.1)).trans (by norm_num)
  · rename_i u
    rw [List.length_append, pack_length]
    exact (Nat.add_le_add (one_size (x := u) fn.2.2.2) (tags (sort_nodup ..) fun j m => mem_union_left _ (mem_olds.1 m))).trans (by norm_num)
/-- The bytes of a sealed message are its body. -/
theorem bytes_body (hG : Ready G) (k : Kind t) (two : 2 ≤ d) {a : Proc G} (ht : a.t = t) (hd : a.past.length + 1 = d) (x : Message G) (y : Party G → Mac) :
    a.bytes i (formOf (gear K G)) x 0 y = body (linkAt t d i) x [] y := by
  subst ht hd
  have pos : 1 ≤ a.past.length + 1 := by omega
  have same (x' : Message G) (o y') : (body (linkAt a.t (a.past.length + 1) i) x' o y').length = (body (linkAt a.t (a.past.length + 1) i) x [] y).length := by
    simp only [body_slots k pos, List.length_flatten, List.map_map, Function.comp_def, val_length x' x y' y]
  have e (o) : body (linkAt a.t (a.past.length + 1) i) { x with seeds := fun _ => none } o y = body (linkAt a.t (a.past.length + 1) i) x [] y := by
    rw [body_slots k pos, body_slots k pos]; rfl
  have sz : (formOf (gear K G)).wire.size a.t i a.past = (body (linkAt a.t (a.past.length + 1) i) x [] y).length :=
    (congrArg (min · _) (same ..)).trans (min_eq_left ((body_short hG k two ..).trans (by norm_num)))
  refine List.ext_getElem (List.length_ofFn.trans sz) fun n u v => ?_
  simp only [Proc.bytes, List.getElem_ofFn]
  exact (congrArg (List.getD · n 0) (e _)).trans (List.getD_eq_getElem _ _ v)
theorem link_quiet {f : Face G} (q : ∀ r ∈ f.past, r.request.1 = []) (j) : linkOf f j = plainLink f.task f.past.length j := by
  have : f.depth = f.past.length := List.findIdx_eq_length.2 fun r m => by simp [q r m]
  simp [linkOf, this, plainLink]
theorem dealt_body (k : Kind t) {f : Face G} (ht : f.task = t) (hd : f.past.length = 1) (q : ∀ r ∈ f.past, r.request.1 = []) (x : Message G) :
    (gear K G).dealt f i x [] = body (linkAt t 1 i) x [] 0 := by
  show body (linkOf f i) x [] 0 = _
  rw [link_quiet q, link_eq k, ht, hd]
/-- What a tag covers depends on the task and the number of replies alone. -/
theorem said_congr {f f' : Face G} (ht : f.task = f'.task) (hd : f.past.length = f'.past.length) (q : ∀ r ∈ f.past, r.request.1 = []) (q' : ∀ r ∈ f'.past, r.request.1 = []) (j e) :
    (gear K G).said f j e = (gear K G).said f' j e := by
  have : (gear K G).tagged f j e = (gear K G).tagged f' j e := by
    show taggedAt f j e = taggedAt f' j e
    unfold taggedAt; rw [link_quiet q, link_quiet q', ht, hd]
  unfold Wire.said; rw [this]

/-! ## Sealed words -/
theorem block_flat {ι : Type} [BEq ι] [LawfulBEq ι] {n : ℕ} (μ : ι → Fin n → Fin 256) (r : Bytes) {a : ι} : ∀ {l : List ι}, a ∈ l → block n ((l.map μ).flatMap List.ofFn ++ r) (l.idxOf a) = μ a
  | c :: l, m => by
    funext x
    rw [List.map_cons, List.flatMap_cons, List.append_assoc]
    by_cases u : c = a
    · subst u
      rw [List.idxOf_cons_self, block, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · rw [List.idxOf_cons_ne _ u, block, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn, Nat.mul_succ]; omega), List.length_ofFn,
        show n * (l.idxOf a).succ + x - n = n * l.idxOf a + x by rw [Nat.mul_succ]; omega]
      exact congrFun (block_flat μ r ((List.mem_cons.1 m).resolve_left (Ne.symm u))) x
theorem flat_length {n : ℕ} (l : List (Fin n → Fin 256)) : (l.flatMap List.ofFn).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; ring
theorem mem_beside {s : Finset (Party G)} : j ∈ (placed t s).filter (· ≠ i) ↔ j ∈ s.erase i := by rw [List.mem_filter, mem_placed, decide_eq_true_eq, mem_erase, and_comm]
theorem beside_length {s : Finset (Party G)} : ((placed t s).filter (· ≠ i)).length = #(s.erase i) := by
  rw [← List.toFinset_card_of_nodup ((placed_nodup t s).filter _)]; exact congrArg card (ext fun _ => List.mem_toFinset.trans mem_beside)
theorem others_beside {s : Finset (Party G)} (h : t.receivers = ∅) : others s i = (placed t s).filter (· ≠ i) := by
  rw [placed_batch h]
  refine ((List.perm_ext_iff_of_nodup (sort_nodup ..) ((sort_nodup ..).filter _)).2 fun j => ?_).eq_of_pairwise' (pairwise_sort _ (· ≤ ·)) ((pairwise_sort _ (· ≤ ·)).filter _)
  rw [mem_sort, ← placed_batch h, mem_beside]
/-- The bytes of a sealed word. -/
theorem word_cut (_hG : Ready G) (k : Kind t) {e : Desk G} {p} {a : Seat G} (ha : e.procs p = some a) (ht : a.proc.t = t) (hd : a.proc.depth = d) (mi : i ∈ tagging t d) (μ : Party G → Mark)
    {hs : List Dig} {last : Bool} (hl : hs.length = if last then #((tagging t d).erase i) else 0) (c : Bytes) (f : Face G) :
    ∃ w, printed i (formOf (gear K G)) f (e.byPlace i p (.sealed ((others (tagging t d) i).map μ, hs, c))) = .octets w ∧
      (∀ j ∈ (tagging t d).erase i, block 48 w (((placed t (tagging t d)).filter (· ≠ i)).idxOf j) = μ j) ∧ w.drop ((if last then 112 else 48) * (#(tagging t d) - 1)) = c := by
  obtain ⟨hs', len, pl⟩ : ∃ hs' : List Dig, hs'.length = hs.length ∧ e.byPlace i p (.sealed ((others (tagging t d) i).map μ, hs, c)) = .sealed (((placed t (tagging t d)).filter (· ≠ i)).map μ, hs', c) := by
    simp only [Desk.byPlace, ha, Option.elim_some, ht, hd]
    obtain rfl | ⟨key, -, rfl⟩ := k
    · exact ⟨hs, rfl, (if_neg nofun).trans (by rw [others_beside (t := born G) rfl])⟩
    refine ⟨_, ?_, (if_pos rfl).trans (congrArg (fun l => Word.sealed (l, _, c)) (List.map_congr_left fun j m => ?_))⟩
    · split_ifs with u
      · rw [u]
      · rw [List.length_map, beside_length, hl]
        cases last
        exacts [(u (List.length_eq_zero_iff.1 hl)).elim, rfl]
    · have : (others (tagging (handed G key) d) i).idxOf j < (others (tagging (handed G key) d) i).length := List.idxOf_lt_length_of_mem ((mem_sort _).2 (mem_beside.1 m))
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]
  refine ⟨_, by rw [pl]; rfl, fun j m => by rw [List.append_assoc]; exact block_flat μ _ (mem_beside.2 m), List.drop_left' ?_⟩
  rw [List.length_append, flat_length, flat_length, List.length_map, beside_length, len, hl, card_erase_of_mem mi]
  cases last
  · simp
  · simp only [if_true]; omega
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Forms
