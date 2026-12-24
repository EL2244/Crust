import Caller.Relay
/-! For witnesses: sheets that are written field by field, and keys. -/
namespace Threshold.Caller
open Lang CCode

def put (s : Bytes) (o : Nat) (b : Bytes) : Bytes := s.take o ++ b ++ s.drop (o + b.length)
def oct (b : Bytes) : Octets := b.map (Fin.ofNat 256)
theorem oct_nat {b : Bytes} (h : ∀ v ∈ b, v < 256) : (oct b).nat = b := by
  rw [oct, Octets.nat, List.map_map]; exact (List.map_congr_left fun v m => Nat.mod_eq_of_lt (h v m)).trans (List.map_id _)
theorem length_put {s b : Bytes} {o : Nat} (h : o + b.length ≤ s.length) : (put s o b).length = s.length := by simp [put]; omega
theorem put_bytes {s b : Bytes} {o : Nat} (h : ∀ v ∈ s, v < 256) (k : ∀ v ∈ b, v < 256) : ∀ v ∈ put s o b, v < 256 := fun v m => by
  simp only [put, List.mem_append] at m
  exact m.elim (·.elim (fun m => h v (List.mem_of_mem_take m)) (k v)) fun m => h v (List.mem_of_mem_drop m)
theorem get_put {s b : Bytes} {o : Nat} (h : o + b.length ≤ s.length) (i : Nat) : (put s o b)[i]? = if o ≤ i ∧ i < o + b.length then b[i - o]? else s[i]? := by
  have : (s.take o).length = o := by simp; omega
  simp only [put, List.getElem?_append, List.length_append, this, List.getElem?_take, List.getElem?_drop]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)
/-- Fields, of which later ones are written over earlier ones, on n zeros. -/
def sheet (n : Nat) (l : List (Nat × Bytes)) : Bytes := l.foldr (fun f s => put s f.1 f.2) (List.replicate n 0)
def Room (n : Nat) (l : List (Nat × Bytes)) : Prop := ∀ f ∈ l, f.1 + f.2.length ≤ n
theorem length_sheet {n l} (h : Room n l) : (sheet n l).length = n := by
  induction l with
  | nil => exact List.length_replicate
  | cons f l ih =>
    have := ih fun g m => h g (List.mem_cons_of_mem _ m)
    exact (length_put (Nat.le_trans (h f List.mem_cons_self) (Nat.le_of_eq this.symm))).trans this
theorem sheet_bytes {n l} (h : ∀ f ∈ l, ∀ v ∈ f.2, v < 256) : ∀ v ∈ sheet n l, v < 256 := by
  induction l with
  | nil => intro v m; rw [(List.mem_replicate.1 m).2]; decide
  | cons f l ih => exact put_bytes (ih fun g m => h g (List.mem_cons_of_mem _ m)) (h f List.mem_cons_self)
theorem cut_skip {n l o k} {f : Nat × Bytes} (h : Room n (f :: l)) (a : o + k ≤ f.1 ∨ f.1 + f.2.length ≤ o) : cut (sheet n (f :: l)) o k = cut (sheet n l) o k := by
  refine List.ext_getElem? fun i => ?_
  simp only [cut, List.getElem?_take, List.getElem?_drop]
  split
  · exact (get_put (Nat.le_trans (h f List.mem_cons_self) (Nat.le_of_eq (length_sheet fun g m => h g (List.mem_cons_of_mem _ m)).symm)) _).trans (if_neg (by omega))
  · rfl
theorem cut_hit {n l o k} {f : Nat × Bytes} (h : Room n (f :: l)) (a : f.1 ≤ o ∧ o + k ≤ f.1 + f.2.length) : cut (sheet n (f :: l)) o k = cut f.2 (o - f.1) k := by
  refine List.ext_getElem? fun i => ?_
  simp only [cut, List.getElem?_take, List.getElem?_drop]
  split
  · exact ((get_put (Nat.le_trans (h f List.mem_cons_self) (Nat.le_of_eq (length_sheet fun g m => h g (List.mem_cons_of_mem _ m)).symm)) _).trans (if_pos (by omega))).trans (by congr 1; omega)
  · rfl
theorem cut_blank {n o k : Nat} (a : o + k ≤ n) : cut (sheet n []) o k = List.replicate k 0 := by
  simp only [cut, sheet, List.foldr_nil, List.drop_replicate, List.take_replicate]; congr 1; omega
/-- The field at a place: the first of the list that holds it, or zeros. -/
def field (l : List (Nat × Bytes)) (o k : Nat) : Bytes := match l with
  | [] => List.replicate k 0
  | f :: l => if f.1 ≤ o ∧ o + k ≤ f.1 + f.2.length then cut f.2 (o - f.1) k else field l o k
def Clear (l : List (Nat × Nat)) (o k : Nat) : Prop := ∀ f ∈ l, (f.1 ≤ o ∧ o + k ≤ f.1 + f.2) ∨ o + k ≤ f.1 ∨ f.1 + f.2 ≤ o
theorem cut_sheet {n l o k} (h : Room n l) (a : o + k ≤ n) (c : Clear (l.map fun f => (f.1, f.2.length)) o k) : cut (sheet n l) o k = field l o k := by
  induction l with
  | nil => exact cut_blank a
  | cons f l ih =>
    unfold field; split
    · next y => exact cut_hit h y
    · next y => exact (cut_skip h ((c _ List.mem_cons_self).resolve_left y)).trans (ih (fun g m => h g (List.mem_cons_of_mem _ m)) fun g m => c g (List.mem_cons_of_mem _ m))
theorem byte_cut (s : Bytes) (o : Nat) : s.getD o 0 = (cut s o 1).getD 0 0 := (getD_cut (i := 0) (n := 1) (by decide)).symm
/-- A file as it stands on the sheet. -/
def filed (b : Bytes) : Bytes := le 8 (b.length + 1) ++ b
theorem file_of {s b : Bytes} {o max : Nat} (h : cut s o (8 + b.length) = filed b) (l : b.length ≤ max) (m : max < 2 ^ 32) : file s o max = some b := by
  have a : cut s o 8 = le 8 (b.length + 1) := by rw [← Nat.add_zero o, ← cut_cut (n := 8 + b.length) (by omega), h]; exact List.take_left' length_le
  have c : cut s (o + 8) b.length = b := by rw [← cut_cut (n := 8 + b.length) (by omega), h, cut, filed, List.drop_left' length_le, List.take_length]
  simp only [file, a, num_le (show b.length + 1 < 256 ^ 8 by omega), Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_pos l, c]
def key (v : Nat) : Bytes := List.replicate EK v
theorem key_ok {v : Nat} (h : v ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) : KeyOk (key v) := by
  have c : ∀ b < (EK - 32) / 48, ∀ j < 32, coeff (key v) (32 * b + j) = num [v, v, v] / 4096 ^ (j % 2) % 4096 := fun b hb j hj => by
    have : EK - 32 + 32 = EK := by decide
    rw [coeff, key, cut, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega), show (32 * b + j) % 2 = j % 2 by omega]; rfl
  have d : ∀ v ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], ∀ i < 2, num [v, v, v] / 4096 ^ i % 4096 < 3329 ∧ num [v, v, v] / 4096 ^ i % 4096 ≠ 0 := by decide
  exact ⟨List.length_replicate, fun b hb => ⟨fun j hj => c b hb j hj ▸ (d v h _ (by omega)).1, 0, by decide, c b hb 0 (by decide) ▸ (d v h _ (by omega)).2⟩⟩
theorem key_bytes {v : Nat} (h : v < 256) : ∀ x ∈ key v, x < 256 := fun x m => by rw [(List.mem_replicate.1 m).2]; exact h
theorem keys_flat {l : List Nat} : keys (l.map key).flatten l.length = l.map key := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [keys, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.flatten_cons]
    refine List.cons_eq_cons.2 ⟨List.take_left' List.length_replicate, Eq.trans (List.map_congr_left fun i _ => ?_) ih⟩
    rw [Function.comp, Nat.mul_succ, Nat.add_comm, ← cut_drop, List.drop_left' (show (key v).length = EK from List.length_replicate)]
theorem keys_apart {l : List Nat} (h : l.Nodup) : (l.map key).Nodup :=
  List.Pairwise.map _ (fun a b n e => n (List.replicate_inj.1 e |>.2.resolve_left (by decide))) h
theorem whole {b : Bytes} {k : Nat} (h : b.length = k) : cut b 0 k = b := List.take_of_length_le (Nat.le_of_eq h)
theorem bytes_le (n x : Nat) : ∀ v ∈ le n x, v < 256 := fun v m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by decide)
theorem zeros_bytes (n : Nat) : ∀ v ∈ List.replicate n 0, v < 256 := fun v m => by rw [(List.mem_replicate.1 m).2]; decide
theorem append_bytes {a b : Bytes} (h : ∀ v ∈ a, v < 256) (k : ∀ v ∈ b, v < 256) : ∀ v ∈ a ++ b, v < 256 := fun v m => (List.mem_append.1 m).elim (h v) (k v)
theorem keys_bytes {l : List Nat} (h : ∀ v ∈ l, v < 256) : ∀ v ∈ (l.map key).flatten, v < 256 := fun v m => by
  obtain ⟨_, a, b⟩ := List.mem_flatten.1 m
  obtain ⟨u, c, rfl⟩ := List.mem_map.1 a
  exact key_bytes (h u c) v b
theorem length_keys' (l : List Nat) : (l.map key).flatten.length = EK * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih, key, List.length_replicate, List.length_cons, Nat.mul_succ, Nat.add_comm]
/-- A file in all of its room. -/
def pad (max : Nat) (b : Bytes) : Bytes := filed b ++ List.replicate (max - b.length) 0
theorem length_pad {max : Nat} {b : Bytes} (h : b.length ≤ max) : (pad max b).length = 8 + max := by
  simp only [pad, filed, List.length_append, length_le, List.length_replicate]; omega
theorem pad_bytes {max : Nat} {b : Bytes} (h : ∀ v ∈ b, v < 256) : ∀ v ∈ pad max b, v < 256 := append_bytes (append_bytes (bytes_le _ _) h) (zeros_bytes _)
theorem file_pad {s b : Bytes} {o max : Nat} (h : cut s o (8 + max) = pad max b) (l : b.length ≤ max) (m : max < 2 ^ 32) : file s o max = some b :=
  file_of (by rw [← Nat.add_zero o, ← cut_cut (n := 8 + max) (by omega), h]; exact List.take_left' (by simp only [filed, List.length_append, length_le])) l m
theorem apart_self {n : Named} {m : Bytes} : n.Apart n m := fun p h _ => by
  generalize n.hashed m = l at h
  induction l with
  | nil => cases h
  | cons a l ih => exact (List.mem_cons.1 h).elim (fun e => by rw [e]) ih
theorem elim_file {p : Prop} [Decidable p] (k : Option Bytes) (a b : Bytes) :
    ((if p then some (a, b) else none).elim [] fun y : Bytes × Bytes => sealed k (y.1 ++ y.2)) = if p then sealed k (a ++ b) else [] := by split <;> rfl
def Small (b : Bytes) : Prop := b.length < 2 ^ 32 ∧ ∀ v ∈ b, v < 256

/-- What a witness writes on the sheet: number, state of the slot, hash of the naming, yes, head of the frame, both namings and descriptions. -/
structure Plan where
  (d live : Nat) (th yes head t r t' r' : Bytes)
structure Plan.Ok (P : Plan) : Prop where
  size : P.d < 256 ^ 8 ∧ P.live < 256 ∧ P.th.length = 64 ∧ P.yes.length = 64 ∧ P.head.length = 26 ∧ P.t.length ≤ 32768 ∧ P.r.length ≤ DESC ∧ P.t'.length ≤ 32768 ∧
    P.r'.length ≤ DESC
  bytes : ∀ b ∈ [P.th, P.yes, P.head, P.t, P.r, P.t', P.r'], ∀ v ∈ b, v < 256
def Plan.fields (P : Plan) : List (Nat × Bytes) := [(32, le 8 P.d), (42, [P.live, 2, 4]), (48, le 8 (2 * 10 ^ 9)), (56, le 8 1), (64, P.th), (128, P.yes), (336, P.head),
  (oBound, pad 128 (sealed none (word P.t P.r))), (oBound2, pad 128 (sealed none (word P.t' P.r'))), (oText, pad 32768 P.t), (oText2, pad 32768 P.t'),
  (oDesc, pad DESC P.r), (oDesc2, pad DESC P.r')]
def spots : List (Nat × Nat) := [(32, 8), (42, 3), (48, 8), (56, 8), (64, 64), (128, 64), (336, 26), (oBound, 8 + 128), (oBound2, 8 + 128), (oText, 8 + 32768),
  (oText2, 8 + 32768), (oDesc, 8 + DESC), (oDesc2, 8 + DESC)]
def Plan.pub (P : Plan) : Bytes := sheet SHEET P.fields
theorem length_bound (t r : Bytes) : (sealed none (word t r)).length = 128 := by simp [sealed, word, length_sha3, length_closing]
macro "room" : tactic => `(tactic| (unfold Clear; decide +kernel))
macro "pick" : tactic => `(tactic| ((repeat rw [if_neg (by decide +kernel)]); (try rw [if_pos (by decide +kernel)]); try rw [Nat.sub_self]))
/-- What the sheet of a plan holds. -/
structure Plan.Reads (P : Plan) (s : Bytes) : Prop where
  small : s.length = SHEET ∧ Small s
  mark : cut s 0 ML = List.replicate ML 0
  number : cut s 32 8 = le 8 P.d
  bytes : s.getD 40 0 = 0 ∧ s.getD 42 0 = P.live ∧ s.getD 43 0 = 2 ∧ s.getD 44 0 = 4
  clock : num (cut s 48 8) = 2 * 10 ^ 9 ∧ num (cut s 56 8) = 1
  hashes : cut s 64 64 = P.th ∧ cut s 128 64 = P.yes
  head : cut s 336 26 = P.head
  slot : cut s 368 16 = List.replicate 16 0 ∧ cut s 448 PK = List.replicate PK 0
  period : file s oPeriod 72 = none
  bound : file s oBound 128 = some (sealed none (word P.t P.r)) ∧ file s oBound2 128 = some (sealed none (word P.t' P.r'))
  files : file s oText 32768 = some P.t ∧ file s oDesc DESC = some P.r ∧ file s oText2 32768 = some P.t' ∧ file s oDesc2 DESC = some P.r'
theorem Plan.reads {P : Plan} (h : P.Ok) : P.Reads P.pub := by
  obtain ⟨⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩, b⟩ := h
  simp only [List.forall_mem_cons] at b
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := b
  have l1 := length_pad (Nat.le_of_eq (length_bound P.t P.r))
  have l2 := length_pad (Nat.le_of_eq (length_bound P.t' P.r'))
  have sh : P.fields.map (fun f => (f.1, f.2.length)) = spots := by
    simp only [Plan.fields, spots, List.map_cons, List.map_nil, length_le, z3, z4, z5, l1, l2, length_pad z6, length_pad z7, length_pad z8, length_pad z9,
      List.length_cons, List.length_nil]
  have room : Room SHEET P.fields := fun f m => by
    have : ∀ g ∈ P.fields.map (fun f => (f.1, f.2.length)), g.1 + g.2 ≤ SHEET := by rw [sh]; decide +kernel
    exact this _ (List.mem_map_of_mem m)
  have r : ∀ o k, field P.fields o k = field P.fields o k := fun _ _ => rfl
  conv at r => enter [o, k, 2]; simp only [Plan.fields, field, length_le, z3, z4, z5, l1, l2, length_pad z6, length_pad z7, length_pad z8, length_pad z9,
    List.length_cons, List.length_nil]
  have s : ∀ o k, o + k ≤ SHEET ∧ Clear spots o k → cut P.pub o k = _ := fun o k c => (cut_sheet room c.1 (sh ▸ c.2)).trans (r o k)
  have sb : ∀ t r, ∀ v ∈ sealed none (word t r), v < 256 := fun t r => (sealed_ok (b := word t r) rfl (sha3_bytes _) (by rw [length_bound]; decide)).2
  have byte : ∀ o x, cut P.pub o 1 = [x] → P.pub.getD o 0 = x := fun o x e => by rw [byte_cut, e]; rfl
  have len := length_sheet room
  refine ⟨⟨len, by rw [Plan.pub, len]; decide +kernel, sheet_bytes ?_⟩, (s 0 ML (by room)).trans (by pick), (s 32 8 (by room)).trans (by pick; exact whole length_le),
    ⟨byte _ _ ((s 40 1 (by room)).trans (by pick; rfl)), byte _ _ ((s 42 1 (by room)).trans (by pick; rfl)), byte _ _ ((s 43 1 (by room)).trans (by pick; rfl)),
      byte _ _ ((s 44 1 (by room)).trans (by pick; rfl))⟩,
    ⟨(congrArg num (s 48 8 (by room))).trans (by pick; decide +kernel), (congrArg num (s 56 8 (by room))).trans (by pick; decide +kernel)⟩,
    ⟨(s 64 64 (by room)).trans (by pick; exact whole z3), (s 128 64 (by room)).trans (by pick; exact whole z4)⟩, (s 336 26 (by room)).trans (by pick; exact whole z5),
    ⟨(s 368 16 (by room)).trans (by pick), (s 448 PK (by room)).trans (by pick)⟩, ?_,
    ⟨file_pad ((s oBound _ (by room)).trans (by pick; exact whole l1)) (Nat.le_of_eq (length_bound ..)) (by decide),
      file_pad ((s oBound2 _ (by room)).trans (by pick; exact whole l2)) (Nat.le_of_eq (length_bound ..)) (by decide)⟩,
    file_pad ((s oText _ (by room)).trans (by pick; exact whole (length_pad z6))) z6 (by decide),
    file_pad ((s oDesc _ (by room)).trans (by pick; exact whole (length_pad z7))) z7 (by decide +kernel),
    file_pad ((s oText2 _ (by room)).trans (by pick; exact whole (length_pad z8))) z8 (by decide),
    file_pad ((s oDesc2 _ (by room)).trans (by pick; exact whole (length_pad z9))) z9 (by decide +kernel)⟩
  · simp only [Plan.fields, List.forall_mem_cons]
    exact ⟨bytes_le _ _, ⟨z2, by decide, by decide, nofun⟩, bytes_le _ _, bytes_le _ _, b1, b2, b3, pad_bytes (sb _ _), pad_bytes (sb _ _), pad_bytes b4, pad_bytes b6,
      pad_bytes b5, pad_bytes b7, nofun⟩
  · have z : cut P.pub oPeriod 8 = List.replicate 8 0 := (s oPeriod 8 (by room)).trans (by pick)
    simp only [file, z]; rfl
end Threshold.Caller
