import MoulinHelped.Counted.Proof.Programs.ByteRep
import MoulinHelped.Counted.Proof.Programs.SeatParts
import MoulinHelped.Proof.LinkCountField
import MoulinHelped.Proof.LinkKeepField
open Common MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Linking
variable {G : Setup} {t : Task G} {l : Link G} {j : Party G} {x : Cut G} {f : Field G}

def Neat (t : Task G) : Field G → Prop
  | .ciphertexts a b => a ⊆ seats t ∧ b ⊆ seats t
  | .echo _ a b f g => a ⊆ seats t ∧ b ⊆ seats t ∧ f.size + g.size ≤ 2 ^ 18
  | .list f => f.size ≤ 2 ^ 18 | .sum a _ | .toCoordinator a _ | .octets a => a ⊆ seats t | .word n => n ≤ 64 | .packed _ => t.slots ≠ 0
  | .batched _ x => x.2 ≤ 2 ^ 16 | _ => True
def routed : Field G → Bool | .ciphertexts .. | .deal _ | .echo .. | .batched .. | .packed _ => true | _ => false
def octets : Field G → Bool | .octets _ => true | _ => false
def lists : Field G → Bool | .nonces | .list _ | .echo .. => true | _ => false
def NeatAll (t : Task G) (F : List (Field G)) : Prop :=
  (∀ f ∈ F, Neat t f) ∧ F.countP routed ≤ 2 ∧ F.countP octets ≤ 1 ∧ F.countP lists ≤ 1 ∧ F.length ≤ 4
theorem groups_le (n : ℕ) : t.groups n ≤ n := by
  unfold Task.groups MoulinMajority.Check.ceilDiv
  rcases n with _ | n
  · simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.add_mul, Nat.mul_add]; omega)
theorem olds_sub : t.partyList ⊆ seats t := List.subset_append_left _ _
theorem news_sub : t.receiverList ⊆ seats t := List.subset_append_right _ _
theorem dealers_sub : t.dealers ⊆ seats t := List.Subset.trans Keep.dealers_sub olds_sub
theorem rounders_sub : t.rounders.sort (· ≤ ·) ⊆ seats t := fun _ h => olds_sub ((mem_sort _).2 (Programs.rounders_sub t ((mem_sort _).1 h)))
theorem holders_sub : dealtTo t true ⊆ seats t := fun _ h => olds_sub ((mem_sort _).2 (Programs.holders_sub t ((mem_sort _).1 h)))
theorem signers_sub : t.signers.sort (· ≤ ·) ⊆ seats t := fun _ h => olds_sub ((mem_sort _).2 (Programs.signers_sub t ((mem_sort _).1 h)))
theorem neat_flights : ∀ F ∈ t.rounds, NeatAll t F := by
  have hO := olds_sub (t := t); have hN := news_sub (t := t); have hD := dealers_sub (t := t); have hR := rounders_sub (t := t)
  have hW := holders_sub (t := t)
  have hF : t.partyList.filter (· ∉ t.signers) ⊆ seats t := List.Subset.trans (List.filter_subset_self _) hO
  have hA : t.partyList ++ t.receiverList ⊆ seats t := List.Subset.refl _
  have g1 := groups_le (t := t) 1536; have g2 := groups_le (t := t) 2816
  rcases t with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> simp only [Task.rounds, checkRounds, tagTestRounds, List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil,
    hW, hF, Task.k_batch, ne_eq, Nat.succ_ne_zero, not_false_eq_true, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, NeatAll, Neat, hO, hN, hD, hR, hA, and_self, IsEmpty.forall_iff, implies_true, and_true, true_and, Form.size,
    width, List.sum_cons, List.sum_nil, List.countP_cons, List.countP_nil, routed, octets, lists, List.length_cons, List.length_nil, Bool.false_eq_true, if_true, if_false] <;>
    omega
structure Fine (l : Link G) : Prop where
  (ok : l.task.Ok) (tries : l.attempts ≤ 32) (live : l.live ≤ 32) (zero : l.n = 0 → l.attempts = 0)
  (seat : l.task.slots ≠ 0 → l.party ∈ seats l.task)
theorem neat_fields (h : Fine l) : NeatAll l.task l.fields := by
  have e : NeatAll l.task [] := by simp [NeatAll]
  unfold Link.fields; split_ifs
  · exact Keep.mem_getD neat_flights e
  · refine Keep.mem_getD ?_ e
    have hK := signers_sub (t := l.task)
    simp [fastRounds, NeatAll, Neat, hK, routed, octets, lists]
  · refine Keep.mem_getD ?_ e
    have hO := olds_sub (t := l.task); have g := groups_le (t := l.task) (1536 * l.attempts); have := h.tries; have := h.live
    simp only [onlineRounds, List.forall_mem_cons, List.not_mem_nil, NeatAll, Neat, hO, and_self, IsEmpty.forall_iff, implies_true, and_true,
      true_and, Form.size, width, List.sum_cons, List.sum_nil, List.countP_cons, List.countP_nil, routed, octets, lists, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, Bool.false_eq_true, if_true, if_false]
    omega
def names : List String := ["dealt", "omega", "T", "stored", "gate", "locked", "loaded", "held", "coin", "tag key", "tag gap", "tag test",
  "sign", "w listed", "gv", "acc"]
theorem names_apart : ∀ y ∈ names, text y = text "locked" → y = "locked" := by decide +kernel
def Told : Field G → Prop | .echo y .. => y ∈ names | _ => True
theorem told_fields : ∀ f ∈ l.fields, Told f := by
  unfold Link.fields; split_ifs
  · refine Keep.mem_getD (P := fun F => ∀ f ∈ F, Told f) ?_ (by simp)
    rcases l.task with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> simp [Task.rounds, checkRounds, tagTestRounds, Told, names]
  · exact Keep.mem_getD (P := fun F => ∀ f ∈ F, Told f) (by simp [fastRounds, Told]) (by simp)
  · exact Keep.mem_getD (P := fun F => ∀ f ∈ F, Told f) (by simp [onlineRounds, Told, names]) (by simp)
theorem senders_sub (h : Neat t f) : f.senders t ⊆ seats t := by
  cases f <;> first | exact List.Subset.refl _ | exact dealers_sub | exact olds_sub | exact List.nil_subset _ | exact h.1 | exact h
theorem seats_sub (b : Bool) : t.dealtTo b ⊆ seats t := by
  unfold Task.dealtTo; split_ifs
  exacts [olds_sub, news_sub, dealers_sub]
theorem targets_sub (h : Neat t f) (i : Party G) : f.targets t i ⊆ seats t := by
  cases f <;> first
    | exact List.nil_subset _ | exact List.Subset.trans List.erase_subset h.2 | exact List.Subset.trans List.erase_subset h.2.1
    | exact List.Subset.trans List.erase_subset olds_sub | exact List.Subset.trans (List.filter_subset_self _) (seats_sub _)
theorem form_append (f g : Form) : Form.size (f ++ g) = f.size + g.size := by simp [Form.size]
theorem entry_le (h : Neat t f) : (f.entry t j).size ≤ 2 ^ 18 := by
  cases f <;> simp only [Field.entry, Neat] at h ⊢ <;> first | exact h | (simp [Form.size]; done) | skip
  rw [form_append]; generalize (if t.slots = 0 then t.dealers else dealtTo t true) = D; split_ifs
  exacts [h.2.2, by have := h.2.2; simp only [Form.size, List.map_nil, List.sum_nil] at *; omega]
theorem flat_routed {F : List (Field G)} {α : Type} {g : Field G → List α} (h : ∀ f ∈ F, (g f).length ≤ 256)
    (e : ∀ f, routed f = false → g f = []) : (F.flatMap g).length ≤ F.countP routed * 256 := by
  induction F with
  | nil => simp
  | cons f F ih =>
    have := ih fun y m => h y (by simp [m]); have := h f (by simp); have := e f
    rw [List.flatMap_cons, List.length_append, List.countP_cons]
    cases c : routed f <;> simp_all <;> omega
theorem targets_nil (e : routed f = false) : f.targets t j = [] := by cases f <;> first | rfl | cases e

theorem tries_le (h : t.Ok) : t.attempts ≤ 32 := by
  cases t <;> first | exact Nat.zero_le _ | exact h.2.2.2.2.1
theorem senders_le (ok : G.Ok) (h : Fine l) (m : f ∈ l.fields) : (f.senders l.task).length ≤ 256 :=
  Count.senders_le (l := { l with seeds := [], audited := ∅ }) ⟨Keep.all_length ok h.ok, (tries_le h.ok).trans (by decide), by simp, by simp⟩ m
theorem ps_few (ok : G.Ok) (h : Fine l) : (l.fields.flatMap fun f => (f.sources l.task l.party).map fun y => (f, y)).length ≤ 512 := by
  refine (flat_routed (fun f m => ?_) fun f e => ?_).trans (by have := (neat_fields h).2.1; omega)
  · rw [List.length_map]; unfold Field.sources; split
    exacts [by simp, (List.length_filter_le ..).trans (senders_le ok h m)]
  · have : f.sources l.task l.party = (f.senders l.task).filter (l.party ∈ f.targets l.task ·) := by cases f <;> first | rfl | cases e
    simp [this, targets_nil e]
theorem targets_few (ok : G.Ok) (h : Fine l) (p : Field G → Bool) : ((l.fields.filter p).flatMap fun f => f.targets l.task l.party).length ≤ 512 := by
  refine (flat_routed (fun f m => ?_) fun f e => targets_nil e).trans (by
    have := (neat_fields h).2.1; have := (List.filter_sublist (p := p) (l := l.fields)).countP_le (p := routed); omega)
  exact Count.targets_le (l := { l with seeds := [], audited := ∅ }) ⟨Keep.all_length ok h.ok, (tries_le h.ok).trans (by decide), by simp, by simp⟩
    (List.mem_of_mem_filter m) _
theorem cs_few (ok : G.Ok) (h : Fine l) :
    (l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map fun y => (f, y)).length ≤ 260 := by
  have key : ∀ F : List (Field G), (∀ f ∈ F, (f.senders l.task).length ≤ 256) → (F.flatMap fun f =>
      (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map fun y => (f, y)).length ≤ F.countP lists * 256 + F.length := fun F => by
    induction F with
    | nil => simp
    | cons f F ih =>
      intro e; have := ih fun y m => e y (by simp [m]); have := e f (by simp)
      rw [List.flatMap_cons, List.length_append, List.countP_cons, List.length_cons, List.length_map, List.length_zip]
      cases f <;> simp [lists, Field.common, Field.senders] at * <;> omega
  have := key _ fun f m => senders_le ok h m; have := (neat_fields h).2.2.2; omega
structure Cuts (l : Link G) (x : Cut G) : Prop where
  listed : ∀ j y, x.listed j = some y → j ∈ seats l.task ∧ octets y.1 = false ∧ y.2.length ≤ 2 ^ 18 ∧ (l.n = 0 → y.2.length ≤ 64) ∧ Neat l.task y.1
  word : x.word.length ≤ 64
  ps : ∀ z ∈ x.ps, z.1.2 ∈ seats l.task ∧ (l.n = 0 → z.2.length = 1568) ∧ (∀ y a b f g, z.1.1 = .echo y a b f g → z.2.length = 32) ∧
    Neat l.task z.1.1
  few : x.ps.length ≤ 512
theorem cuts (ok : G.Ok) (h : Fine l) {common private' : Bytes} (e : l.cut common private' = some x) : Cuts l x := by
  obtain ⟨c, p, p'⟩ := Keep.cut_parts e
  have N := neat_fields h
  have A := Keep.all_length ok h.ok
  refine ⟨fun j y u => ?_, ?_, fun z m => ?_, ?_⟩
  · have m := Keep.listed_mem u
    obtain ⟨mf, w, mw, len⟩ := Keep.cs_parts c _ m
    have n := N.1 _ mf
    have s : j ∈ y.1.senders l.task := by
      have := List.mem_map_of_mem (f := (·.1)) m
      rw [Keep.cs_keys c] at this
      obtain ⟨f', -, q⟩ := List.mem_flatMap.1 this
      obtain ⟨z, q, e'⟩ := List.mem_map.1 q
      obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 e'
      simpa [show z.1 = some j from e'] using (List.of_mem_zip (a := z.1) (b := z.2) q).1
    have ns : ¬ y.1 matches .sum .. := by
      simp only [Cut.listed, Option.map_eq_some_iff] at u
      obtain ⟨z, u, rfl⟩ := u
      have := List.find?_some u; simp only [decide_eq_true_eq] at this; exact this.2
    refine ⟨senders_sub n s, ?_, ?_, fun n0 => ?_, n⟩
    · obtain ⟨f, b⟩ := y; cases f <;> first | rfl | simp [Field.common] at mw
    · obtain ⟨f, b⟩ := y
      cases f <;> simp only [Field.common, List.mem_map, List.not_mem_nil, Field.senders] at mw s ns len ⊢
      · obtain ⟨_, -, rfl⟩ := mw; simp [len, Form.size]
      · simp at ns
      · obtain ⟨i, -, rfl⟩ := mw; exact len.trans_le (entry_le (j := i) n)
      · obtain ⟨i, -, rfl⟩ := mw; exact len.trans_le (entry_le (j := i) n)
    · have := Keep.first_listed (j := j) ((Keep.no_tag_first n0 (h.zero n0)).1 ▸ c)
      split_ifs at this
      · obtain ⟨b, e₁, e₂⟩ := this; rw [u] at e₁; cases e₁; exact e₂.le
      · rw [u] at this; cases this
  · unfold Cut.word Cut.find
    rcases u : x.cs.findSome? _ with _ | y
    · simp
    · obtain ⟨z, m, u⟩ := List.exists_of_findSome?_eq_some u
      obtain ⟨mf, w, mw, len⟩ := Keep.cs_parts c _ m
      have n := N.1 _ mf
      obtain ⟨⟨f, s⟩, b⟩ := z
      cases f <;> simp only [Option.map_none, reduceCtorEq] at u
      cases u; simp only [Field.common, List.mem_singleton, Neat] at mw n; subst mw
      simpa [len, Form.size] using n
  · have := List.mem_map_of_mem (f := (·.1)) m
    rw [p] at this
    obtain ⟨f', mf, q⟩ := List.mem_flatMap.1 this
    obtain ⟨i, q, e'⟩ := List.mem_map.1 q
    have len := p' z m
    rw [← e'] at len ⊢
    refine ⟨?_, fun n0 => ?_, fun _ _ _ _ _ e => by simpa [show f' = _ from e, Field.pieceAt, Field.piece, Form.size] using len, N.1 _ mf⟩
    · have n := N.1 _ mf
      cases f' <;> first | exact senders_sub n (List.mem_of_mem_filter q) | exact List.mem_singleton.1 q ▸ h.seat n | cases q
    rw [(Keep.no_tag_first n0 (h.zero n0)).1] at mf
    have tg : l.party ∈ f'.targets l.task i := by
      revert mf; rcases l.task with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] <;> intro mf <;> casesm* _ ∨ _ <;> subst_vars <;> exact of_decide_eq_true (List.mem_filter.1 q).2
    revert len tg mf; rcases l.task with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro len mf tg <;> casesm* _ ∨ _ <;> subst_vars <;> simp_all [Field.pieceAt, Field.piece, Form.size, Field.targets]
  · have := congrArg List.length p
    rw [List.length_map] at this; rw [this]
    exact ps_few ok h
end MoulinHelped.Counted.Programs.Wire
