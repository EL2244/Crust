import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCountField
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPureField
import MoulinMajority.Adaptive.Static.Proof.AlgSeats
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeAll
/-! # A party parses no long reply -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (ceilDiv)
open MoulinMajority.Adaptive.OnBytes.Linking.Count (seats_le dealers_le card_on Fit fit_flights)
variable {G : Setup} {t : Task G} {β : Type}

/-- The number of bytes of a list of forms. -/
def bytes (L : List (Form × ℕ)) : ℕ := (L.map fun x => x.1.size + x.2).sum
theorem bytes_map {l : List β} {f : β → Form × ℕ} {n b : ℕ} (hl : l.length ≤ n) (h : ∀ x ∈ l, (f x).1.size + (f x).2 ≤ b) : bytes (l.map f) ≤ n * b := by
  rw [bytes, List.map_map]
  exact (List.sum_le_card_nsmul _ b (by simpa using h)).trans (by rw [List.length_map]; exact Nat.mul_le_mul_right _ hl)
theorem bytes_flat {g : β → List (Form × ℕ)} {b : ℕ} : ∀ {l : List β}, (∀ x ∈ l, bytes (g x) ≤ b) → bytes (l.flatMap g) ≤ l.length * b
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have := bytes_flat (l := l) fun y m => h y (List.mem_cons_of_mem _ m); have := h x List.mem_cons_self
    simp only [bytes, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul] at *; omega
theorem bytes_zip : ∀ (a : List β) (L : List (Form × ℕ)), bytes ((a.zip L).map (·.2)) ≤ bytes L
  | [], _ | _ :: _, [] => Nat.zero_le _
  | _ :: a, _ :: L => Nat.add_le_add_left (bytes_zip a L) _
theorem groups_le (n : ℕ) : t.groups n ≤ n := letI := Bad.of (G := G) ∅; Packed.per_le_self n _ (Nat.succ_pos _)

/-- Bounds on the forms of a field, where those of echoes and batched openings grow with w. -/
def Light (t : Task G) (w : ℕ) : Field G → Prop
  | .sum _ f => f.size ≤ 2 ^ 26 | .list f => f.size ≤ 2 ^ 18 | .echo _ _ _ f more => f.size + more.size ≤ w * 2 ^ 18 | .batched _ x => t.groups x.2 ≤ w * 2 ^ 16
  | .word n | .image n | .clear n => n ≤ 2 ^ 20 | .deal _ => t.slots = 0 | .packed _ => t.slots ≠ 0 | _ => True
theorem lengths_le (ht : t.Ok) : t.plan.k1 + t.plan.k2 ≤ 3880 := by
  let _ := Bad.of (G := G) ∅
  refine (t.plan.k_le ?_ ?_).1 <;> rcases t with _ | ⟨_, _, K, _, _⟩ | _ <;> first | exact of_decide_eq_true rfl | (have := ht.2.2.2.1; have := ht.2.2.2.2.1; simp only [Task.plan]; omega)
theorem light_rounds (hG : G.Fit) (ht : t.Ok) : ∀ F ∈ t.rounds, ∀ f ∈ F, Light t 1 f := by
  let _ := Bad.of (G := G) ∅
  have g1 := groups_le (t := t) 1536; have g2 := groups_le (t := t) 2816; have k := lengths_le ht
  have p (h : t.slots ≠ 0) : (Packed.plan t).k1 + (Packed.plan t).k2 ≤ 3880 ∧ t.slots * Packed.openedIn t 11 ≤ 2 ^ 20 := by
    have S := Packed.sizes G t ⟨hG, ht, h⟩
    exact ⟨S.check.2.2.2, (Nat.mul_le_mul S.sizes.2.2.1 ((Packed.shown_11 t).trans_le (Nat.mul_le_mul_left _ S.units.2.2.2.1))).trans (by norm_num)⟩
  have sum (a) (l : List ℕ) : (a :: l).sum = a + l.sum := List.sum_cons
  rcases t with _ | ⟨_, _, K, _ | s, _⟩ | _
  all_goals
    try have := ht.2.2.2.2.1
    try replace p : _ ∧ (s + 1) * _ ≤ _ := p (Nat.succ_ne_zero _)
    simp only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, Light,
      Task.slots, Form.size, MoulinMajority.width, sum, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, Bool.false_eq_true, if_true,
      if_false, ne_eq, Nat.succ_ne_zero, not_false_eq_true]
    omega
theorem form_le (h : Bool) (n : ℕ) : (n * MoulinMajority.width h + 7) / 8 ≤ 6 * n + 1 := by cases h <;> simp only [MoulinMajority.width] <;> simp <;> omega
theorem deal_le (hG : G.Fit) (ht : t.Ok) (b : Bool) : t.dealers.length * (dealForm t b).size ≤ 2 ^ 26 := by
  let _ := Bad.of (G := G) ∅
  have d := dealers_ge hG ht
  have s := (dealers_le (t := t)).trans ((length_sort _).le.trans ((card_le_card ht.1).trans (card_on hG _)))
  have one (c : ℕ) : t.dealers.length * ceilDiv c t.width ≤ 2 * (c + 128) :=
    (Nat.mul_le_mul_right _ (show _ ≤ 2 * t.width by unfold Task.width; omega)).trans (by
      have := Packed.mul_per_le c t.width; rw [mul_assoc]; unfold Task.width at *; omega)
  have c : (t.plan.count t b).1 + (t.plan.count t b).2 ≤ 2 ^ 22 := by
    have := lengths_le ht
    rcases t with _ | ⟨_, _, K, _, _⟩ | _ <;> cases b <;> (try have := ht.2.2.2.2.1) <;> simp only [Plan.count, if_true, Bool.false_eq_true, if_false] <;>
      simp only [Task.plan] at * <;> omega
  have x := one (t.plan.count t b).1; have y := one (t.plan.count t b).2
  have u := form_le false (ceilDiv (t.plan.count t b).1 t.width); have v := form_le true (ceilDiv (t.plan.count t b).2 t.width)
  simp only [dealForm, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith
theorem packed_le (hG : G.Fit) (ht : t.Ok) (h : t.slots ≠ 0) (j : Party G) (n : ℕ) : ((Field.packed n).pieceAt t j).1.size ≤ 2 ^ 26 := by
  let _ := Bad.of (G := G) ∅
  have S := (Packed.sizes G t ⟨hG, ht, h⟩).counts
  have gives (b) : Packed.gives t b n ≤ 2 ^ 22 := (Nat.le_add_left ..).trans ((Packed.place_succ t b n).ge.trans
    ((Packed.place_mono t b (le_max_left _ 11)).trans ((Packed.place_late t b (le_max_right ..)).trans_le (S.2.2.2.2.2.2 b))))
  have got (x : Bool × Bool × ℕ) : ((gotAt t j n x).length * MoulinMajority.width x.2.1 + 7) / 8 ≤ 6 * x.2.2 + 1 := by
    have := form_le x.2.1 (gotAt t j n x).length; have := (List.length_filter_le ..).trans List.length_range.le (a := (gotAt t j n x).length); omega
  have a := got (false, false, Packed.gives t false n); have b := got (true, false, Packed.gives t true n)
  have c := got (true, true, if n = 2 then (Packed.count t true).2 else 0)
  have := gives false; have := gives true
  simp only [Field.pieceAt, vectors, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  split_ifs at c ⊢ <;> omega
theorem field_le (hG : G.Fit) (ht : t.Ok) (j : Party G) {f : Field G} {w : ℕ} (hw : 1 ≤ w) (u : Fit f) (v : Light t w f) :
    bytes (f.common t) ≤ w * 2 ^ 26 ∧ bytes ((f.sources t j).map (f.pieceAt t)) ≤ w * 2 ^ 26 := by
  have up {n : ℕ} (h : n ≤ 2 ^ 26) : n ≤ w * 2 ^ 26 := by omega
  have s := seats_le (t := t) hG ht.1
  have d := dealers_le (t := t)
  have o : t.partyList.length ≤ 256 := by rw [List.length_append] at s; omega
  have src {f : Field G} (h : ∀ n, f ≠ .packed n) : (f.sources t j).length ≤ (f.senders t).length := by
    cases f <;> first | exact List.length_filter_le .. | exact absurd rfl (h _)
  have none {f : Field G} (h : ∀ i, f.pieceAt t i = ([], 0)) : bytes ((f.sources t j).map (f.pieceAt t)) ≤ w * 2 ^ 26 :=
    (bytes_map (b := 0) le_rfl fun i _ => by rw [h]; rfl).trans (Nat.zero_le _)
  cases f with
  | nonces => exact ⟨(bytes_map (b := 64) s fun _ _ => le_rfl).trans (by omega), none fun _ => rfl⟩
  | ciphertexts => exact ⟨Nat.zero_le _, (bytes_map (b := 1568) ((src (by simp)).trans u.1) fun _ _ => le_rfl).trans (by omega)⟩
  | deal b => exact ⟨Nat.zero_le _, (bytes_map (src (by simp)) fun _ _ => le_rfl).trans (up (deal_le hG ht b))⟩
  | sum => exact ⟨up v, none fun _ => rfl⟩
  | list => exact ⟨(bytes_map (b := 2 ^ 18) (d.trans o) fun _ _ => v).trans (by omega), none fun _ => rfl⟩
  | echo _ _ _ a b =>
    refine ⟨(bytes_map (b := w * 2 ^ 18) u.1 fun i _ => le_trans ?_ v).trans (by omega),
      (bytes_map (b := 32) ((src (by simp)).trans u.1) fun _ _ => le_rfl).trans (by omega)⟩
    simp only [Field.entry, Form.size, List.map_append, List.sum_append]; split_ifs <;> simp
  | batched _ x =>
    refine ⟨Nat.zero_le _, (bytes_map (b := w * 2 ^ 19) ((src (by simp)).trans ((length_sort _).le.trans ((card_le_card ht.1).trans (card_on hG _))))
      fun _ _ => ?_).trans (by omega)⟩
    have := form_le x.1 (t.groups x.2)
    simp only [Field.pieceAt, Field.piece, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Light] at *; omega
  | packed n => exact ⟨Nat.zero_le _, up (packed_le hG ht v j n)⟩
  | toCoordinator | octets => exact ⟨Nat.zero_le _, none fun _ => rfl⟩
  | word | image | clear =>
    refine ⟨?_, none fun _ => rfl⟩
    simp only [Field.common, bytes, Form.size, MoulinMajority.width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Light, if_true, Bool.false_eq_true, if_false] at *
    omega
theorem parsed : Parsed := fun G l u v hG ht ha hl hk h => by
  have s := seats_le (t := l.task) hG ht.1
  let P (w : ℕ) (F : List (Field G)) := F.length * w ≤ 4 ∧ ∀ f ∈ F, Fit f ∧ Light l.task w f
  have get {w} {L : List (List (Field G))} (n) (h : ∀ F ∈ L, P w F) : P w (L.getD n []) := by
    rw [List.getD]; rcases e : L[n]? with _ | F
    exacts [by simp [P], h F (List.mem_of_getElem? e)]
  obtain ⟨w, hw, len, fields⟩ : ∃ w, 1 ≤ w ∧ P w l.fields := by
    unfold Link.fields; split_ifs
    · exact ⟨1, le_rfl, get _ fun F m => ⟨(mul_one _).trans_le (fit_flights s F m).1, fun f e => ⟨(fit_flights s F m).2 f e, light_rounds hG ht F m f e⟩⟩⟩
    · refine ⟨4, by decide, get _ ?_⟩
      let _ := Bad.of (G := G) ∅
      have := (Nat.mul_le_mul_right _ (Nat.succ_le_succ (f_bounds hG ht).1)).trans (Packed.mul_per_le (1536 * l.attempts) (l.task.f + 1))
      have := (f_bounds hG ht).2.trans_eq (length_sort (· ≤ ·)).symm
      change _ ≤ l.task.partyList.length at this
      rw [List.length_append] at s
      simp only [P, onlineRounds, List.forall_mem_cons, List.not_mem_nil, Fit, Light, Task.groups, Form.size, MoulinMajority.width, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, Bool.false_eq_true, if_true, if_false]
      omega
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, List.map_flatMap, List.map_map] at e
  obtain ⟨_, a, _, b, -⟩ := e
  have a := (Linking.Pure.cut_length a).trans_le (bytes_flat fun f m => (bytes_zip ..).trans (field_le hG ht l.party hw (fields f m).1 (fields f m).2).1)
  have b := (Linking.Pure.cut_length b).trans_le (bytes_flat fun f m => (field_le hG ht l.party hw (fields f m).1 (fields f m).2).2)
  rw [← mul_assoc] at a b
  omega
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
