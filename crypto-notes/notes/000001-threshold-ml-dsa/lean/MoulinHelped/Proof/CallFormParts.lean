import MoulinHelped.Proof.CallSteps
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Byte
variable {G : Setup} {g : Fix'} {s : HiddenStore G} {l l' : Link G} {b : Message G} {p : Parts G} {j : Party G}

def Fills (x : Form × ℕ) (y : Bytes) : Prop := ∃ v e, y = pack x.1 v ++ e ∧ e.length = x.2
theorem fills_pack (f : Form) (v : MoulinMajority.Vals) : Fills (f, 0) (pack f v) := ⟨v, [], (List.append_nil _).symm, rfl⟩
theorem fills_bytes {n : ℕ} {y : Bytes} (h : y.length = n) : Fills ([], n) y := ⟨0, y, rfl, h⟩
theorem Fills.bytes {n : ℕ} {y : Bytes} (h : Fills ([], n) y) : y.length = n := by obtain ⟨v, e, rfl, h⟩ := h; exact h
theorem Fills.values {f : Form} {y : Bytes} (h : Fills (f, 0) y) : ∃ v, y = pack f v := by
  obtain ⟨v, e, rfl, h⟩ := h; exact ⟨v, by rw [List.length_eq_zero_iff.1 h, List.append_nil]⟩
def Formed (l : Link G) (j : Party G) (p : Parts G) : Prop :=
  p.map (·.1) = l.fields ∧ ∀ x ∈ p, List.Forall₂ Fills (sentForm l j x.1) x.2

def split (n : Field G → ℕ) : List (Field G) → List Bytes → Parts G
  | [], _ => []
  | f :: F, q => (f, q.take (n f)) :: split n F (q.drop (n f))
theorem fold_split (n : Field G → ℕ) (F : List (Field G)) : ∀ (o : Parts G) (q : List Bytes),
    (F.foldl (fun (x : Parts G × List Bytes) f => (x.1 ++ [(f, x.2.take (n f))], x.2.drop (n f))) (o, q)).1 = o ++ split n F q := by
  induction F with
  | nil => intro o q; simp [split]
  | cons f F ih => intro o q; rw [List.foldl_cons, ih, split]; simp
theorem parts_eq (d : Bytes) : parts l j d =
    (cutBy (l.fields.flatMap (sentForm l j)) d).map (split (fun f => (sentForm l j f).length) l.fields) :=
  congrArg (Option.map · _) (funext fun q => (fold_split _ _ [] q).trans (List.nil_append _))
variable {form : Field G → List (Form × ℕ)}
theorem split_fits (F : List (Field G)) : ∀ q, List.Forall₂ Fills (F.flatMap form) q →
    (split (fun f => (form f).length) F q).map (·.1) = F ∧ ∀ x ∈ split (fun f => (form f).length) F q, List.Forall₂ Fills (form x.1) x.2 := by
  induction F with
  | nil => intro q _; simp [split]
  | cons f F ih =>
    intro q h
    rw [List.flatMap_cons] at h
    have h1 := List.forall₂_take (form f).length h
    have h2 := List.forall₂_drop (form f).length h
    rw [List.take_left] at h1; rw [List.drop_left] at h2
    obtain ⟨a, c⟩ := ih _ h2
    exact ⟨by rw [split, List.map_cons, a], fun x m => (List.mem_cons.1 m).elim (· ▸ h1) (c x)⟩
theorem split_flat (p : Parts G) (h : ∀ x ∈ p, List.Forall₂ Fills (form x.1) x.2) :
    split (fun f => (form f).length) (p.map (·.1)) (p.flatMap (·.2)) = p ∧
      List.Forall₂ Fills ((p.map (·.1)).flatMap form) (p.flatMap (·.2)) := by
  induction p with
  | nil => simp [split]
  | cons x p ih =>
    obtain ⟨a, c⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    have u := h x List.mem_cons_self
    simp only [List.map_cons, List.flatMap_cons, split]
    exact ⟨by rw [List.take_left' u.length_eq.symm, List.drop_left' u.length_eq.symm, a], List.rel_append u c⟩
theorem formed_of_parts {d : Bytes} (h : parts l j d = some p) : Formed l j p := by
  rw [parts_eq, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  refine split_fits _ q ((cut_sound _ _ _ hq).2.imp fun x y u => ⟨_, _, u.2, ?_⟩)
  rw [List.length_drop, u.1]; omega
theorem parts_of_formed (h : Formed l j p) : parts l j (flat p) = some p := by
  obtain ⟨a, c⟩ := split_flat p h.2
  rw [h.1] at a c
  rw [parts_eq, flat, cut_complete _ _ c, Option.map_some, a]

theorem sum_ne_one : ∀ {L : List ℕ}, (∀ n ∈ L, n ≠ 1) → L.sum ≠ 1
  | [], _ => by simp
  | n :: L, h => by
    have := sum_ne_one (L := L) fun x m => h x (List.mem_cons_of_mem _ m)
    have := h n List.mem_cons_self
    rw [List.sum_cons]; omega
theorem size_ne_one (f : Form) : f.size ≠ 1 := sum_ne_one fun n m => by
  obtain ⟨⟨h, c⟩, -, rfl⟩ := List.mem_map.1 m
  cases h <;> simp only [width] <;> simp <;> omega
theorem tails (f : Field G) : ∀ x ∈ sentForm l j f, x.2 ≠ 1 := by
  intro x m
  cases f <;> simp only [sentForm] at m <;> split_ifs at m <;> simp [Field.piece] at m <;> aesop
theorem Formed.length (h : Formed l j p) : (flat p).length ≠ 1 := by
  rw [flat, List.length_flatten]
  refine sum_ne_one fun n m => ?_
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨x, mx, my⟩ := List.mem_flatMap.1 m'
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 my
  have u := h.2 x mx
  obtain ⟨v, e, e1, e2⟩ := u.get (u.length_eq ▸ hk) hk
  have a := tails x.1 _ (List.get_mem _ ⟨k, u.length_eq ▸ hk⟩)
  have c := size_ne_one ((sentForm l j x.1).get ⟨k, u.length_eq ▸ hk⟩).1
  rw [show x.2[k] = _ from e1, List.length_append, pack_length, e2]
  omega

theorem fills_map {ι : Type} {R : ι → Bytes → Prop} {L : List ι} {x : List Bytes} {w : Form × ℕ} (h : List.Forall₂ R L x)
    (u : ∀ i y, R i y → Fills w y) : List.Forall₂ Fills (L.map fun _ => w) x := List.forall₂_map_left_iff.2 (h.imp u)
theorem read_size (u : Stream) (a n : ℕ) : (u.read a n).length = n := by simp [Stream.read]
theorem packing_forms (t : Task G) (i : Party G) (n : ℕ) (b b' : Message G) :
    ((packing t i n b).map fun x => ([x.1], 0) : List (Form × ℕ)) = (packing t i n b').map fun x => ([x.1], 0) := by
  unfold packing; split_ifs <;> simp [Function.comp_def]
theorem Wrote.piece (h : Wrote g s l b p) {f x} (m : (f, x) ∈ p) (c : l.party ∈ f.senders l.task) : Piece g s l b f x :=
  (if_pos c).mp (h.2 _ m)
theorem Wrote.formed (h : Wrote g s l b p) : Formed l l.party p := ⟨h.1, fun x m => by
  have u := h.2 x m
  obtain ⟨f, x⟩ := x
  unfold sentForm
  dsimp only at u ⊢
  by_cases c : l.party ∈ f.senders l.task
  swap
  · rw [if_neg c] at u; rw [if_pos c, u]; exact .nil
  rw [if_pos c] at u; rw [if_neg (not_not.2 c)]
  have brief {n w y z} (v : Briefed g s n w y z) : Fills ([], 192) z := by obtain ⟨_, -, rfl⟩ := v; exact fills_bytes (read_size ..)
  cases f with
  | nonces => rw [u.1]; exact .cons (fills_bytes u.2) .nil
  | deal d => rw [show x = _ from u]; exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => fills_pack ..))
  | sum _ f | toCoordinator _ f | list f => rw [show x = _ from u]; exact .cons (fills_pack ..) .nil
  | packed n =>
    dsimp only; rw [show x = _ from u, packing_forms l.task l.party n {} b]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => fills_pack ..))
  | echo name a c f more | batched name y =>
    obtain ⟨τ, rfl, v⟩ := u; exact .cons (fills_pack ..) (fills_map v fun _ _ w => fills_bytes w.1)
  | octets R =>
    simp only [Piece] at u ⊢
    split_ifs at u ⊢
    · have := fills_map u.2 fun _ _ => brief
      rwa [List.map_const', List.length_zipIdx, u.1] at this
    · exact fills_map u fun _ _ => brief
    · have := fills_map u.2 fun _ _ w => fills_bytes w.1
      rwa [List.map_const', length_sort, u.1] at this
  | _ => exact u.elim⟩
theorem Formed.congr (h : Formed l' j p) (t : l'.task = l.task) (n : l'.n = l.n) (F : l'.fields = l.fields) : Formed l j p :=
  ⟨h.1.trans F, fun x m => by have := h.2 x m; unfold sentForm at this ⊢; rwa [t, n] at this⟩
theorem parses : Parses := fun _ _ _ _ _ _ _ _ _ t n F _ h =>
  ⟨parts_of_formed (h.formed.congr t n F), h.formed.length⟩
theorem one_part {f : Field G} (h : p.map (·.1) = [f]) : ∃ x, p = [(f, x)] := by
  obtain ⟨⟨_, x⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h; exact ⟨x, rfl⟩
theorem span_one (y : Bool × ℕ) : Form.span [y] = span y := by simp [Form.span]
theorem points : Points := fun G g s l b p _ _ old h => by
  have old' := mem_olds.2 old
  refine ⟨fun name y e => ?_, fun f e => ?_, fun name to' f e => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := one_part (h.1.trans e) <;> have u := h.piece (List.mem_singleton_self _) old'
  · obtain ⟨τ, rfl, -⟩ := u; rw [← span_one]; exact unpack_pack ..
  · rw [show x = _ from u]; exact unpack_pack ..
  · obtain ⟨τ, rfl, -⟩ := u
    have : (Field.echo name l.task.partyList to' f [] : Field G).entry l.task l.party = f := by simp [Field.entry]
    exact (unpack_pack ..).trans (by rw [this])
end MoulinHelped.ByteBlame.Road
