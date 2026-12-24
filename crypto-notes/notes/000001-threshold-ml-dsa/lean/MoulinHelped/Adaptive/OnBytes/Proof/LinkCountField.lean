-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCountField`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountBase
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open MoulinHelped.Adaptive.Packed
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Count
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {l : Link G} {t : Task G}
local instance : Bad := ⟨fun _ => False⟩

theorem card_on (ok : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using ok.1 j) (ok.2 ρ).1.injOn
  simpa using this
theorem seats_le (ok : G.Fit) {ρ} (h : t.parties ⊆ G.members ρ) : (t.partyList ++ t.receiverList).length ≤ 256 := by
  have a : #t.parties ≤ 128 := (card_le_card h).trans (card_on ok _)
  have b : #t.receivers ≤ 128 := by cases t <;> first | exact card_on ok _ | simp [Task.receivers]
  simp only [Task.partyList, Task.receiverList, List.length_append, length_sort]; omega
theorem holders_le : (t.holders.sort (· ≤ ·)).length ≤ t.partyList.length := by
  rw [Task.partyList, length_sort, length_sort]; exact card_le_card t.holders_subset
theorem keepers_le : #t.signers ≤ t.partyList.length := by
  rw [Task.partyList, length_sort]
  cases t <;> first | exact card_le_card (filter_subset ..) | exact Nat.zero_le _
theorem dealers_le : t.dealers.length ≤ t.partyList.length := by
  cases t <;> first | exact (List.length_take_le' _ _).trans holders_le | exact le_rfl
theorem partners_le (h : (t.partyList ++ t.receiverList).length ≤ 256) (i : Party G) : (t.partners i).length ≤ 256 := by
  have := dealers_le (t := t); rw [List.length_append] at h
  unfold Task.partners; split_ifs <;> refine List.length_erase_le.trans ?_ <;> (try rw [List.length_append]) <;> omega
def Fit : Field G → Prop
  | .ciphertexts a b | .echo _ a b .. => a.length ≤ 256 ∧ b.length ≤ 256 | .sum a _ | .toCoordinator a _ | .octets a => a.length ≤ 256 | _ => True
theorem fit_flights (h : (t.partyList ++ t.receiverList).length ≤ 256) : ∀ F ∈ t.rounds, F.length ≤ 4 ∧ ∀ f ∈ F, Fit f := by
  have hO : t.partyList.length ≤ 256 := by rw [List.length_append] at h; omega
  have hN : t.receiverList.length ≤ 256 := by rw [List.length_append] at h; omega
  have hD : t.dealers.length ≤ 256 := dealers_le.trans hO
  have hR : (t.rounders.sort (· ≤ ·)).length ≤ 256 := by
    rw [length_sort]; exact (List.toFinset_card_le _).trans ((List.length_take_le' _ _).trans (holders_le.trans hO))
  have hH : (t.partyList.filter (· ∉ t.signers)).length ≤ 256 := (List.length_filter_le ..).trans hO
  have hW : (dealtTo t true).length ≤ 256 := by
    simp only [dealtTo, if_true, length_sort, Task.partyList] at hO ⊢; exact (card_le_card t.holders_subset).trans hO
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;>
    simp only [Task.rounds, checkRounds, tagTestRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, List.length_cons, List.length_nil, Fit, hO, hN, hD, hR, hW, hH, h, and_self, IsEmpty.forall_iff, implies_true, and_true] <;>
    omega
theorem fit_fields (h : Small l) : l.fields.length ≤ 4 ∧ ∀ f ∈ l.fields, Fit f := by
  have hO : l.task.partyList.length ≤ 256 := by have := h.1; rw [List.length_append] at this; omega
  have w : ∀ F ∈ onlineRounds l.task l.attempts l.live l.taken, F.length ≤ 4 ∧ ∀ f ∈ F, Fit f := by
    simp only [onlineRounds, List.forall_mem_cons, List.not_mem_nil, List.length_cons, List.length_nil, Fit, hO, and_self, IsEmpty.forall_iff,
      implies_true, and_true]; omega
  have hK : (l.task.signers.sort (· ≤ ·)).length ≤ 256 := by rw [length_sort]; exact keepers_le.trans hO
  have b : ∀ F ∈ fastRounds l.task l.attempts l.live, F.length ≤ 4 ∧ ∀ f ∈ F, Fit f := by
    simp only [fastRounds, List.forall_mem_cons, List.not_mem_nil, List.length_cons, List.length_nil, Fit, hK, and_self, IsEmpty.forall_iff,
      implies_true, and_true]; omega
  have get {L : List (List (Field G))} (u : ∀ F ∈ L, F.length ≤ 4 ∧ ∀ f ∈ F, Fit f) (n) :
      (L.getD n []).length ≤ 4 ∧ ∀ f ∈ L.getD n [], Fit f := by
    rw [List.getD]; rcases e : L[n]? with _ | F
    exacts [by simp, u F (List.mem_of_getElem? e)]
  unfold Link.fields; split_ifs
  exacts [get (fit_flights h.1) _, get b _, get w _]
theorem senders_le (h : Small l) {f} (m : f ∈ l.fields) : (f.senders l.task).length ≤ 256 := by
  have u := (fit_fields h).2 f m; have a := h.1; have d := dealers_le (t := l.task); rw [List.length_append] at a
  cases f <;> simp only [Field.senders, Fit, List.length_append, List.length_nil] at u ⊢ <;> omega
theorem targets_le (h : Small l) {f} (m : f ∈ l.fields) (i : Party G) : (f.targets l.task i).length ≤ 256 := by
  have u := (fit_fields h).2 f m; have a := h.1; have d := dealers_le (t := l.task); rw [List.length_append] at a
  cases f <;> simp only [Field.targets, Fit, List.length_nil] at u ⊢ <;> try omega
  · exact List.length_erase_le.trans u.2
  · refine (List.length_filter_le ..).trans ?_
    simp only [Task.partyList, Task.receiverList, length_sort] at a d
    unfold Task.dealtTo; split_ifs <;> (try rw [length_sort]) <;> omega
  · exact List.length_erase_le.trans u.2
  · exact List.length_erase_le.trans (by omega)
theorem flat_le {α β : Type} {L : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ L, (f x).length ≤ n) : (L.flatMap f).length ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x (by simp); have := ih fun y m => h y (by simp [m]); omega
theorem cut_le (h : Small l) {common private' x} (e : l.cut common private' = some x) : x.ps.length ≤ 1024 := by
  simp only [Link.cut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨c, -, p, -, rfl⟩ := e
  refine (List.length_zip.trans_le (min_le_left ..)).trans ((flat_le (n := 256) fun f m => ?_).trans ?_)
  · rw [List.length_map]; unfold Field.sources; split
    exacts [by simp, (List.length_filter_le ..).trans (senders_le h m)]
  · have := (fit_fields h).1; omega
theorem audits_le (h : t.attempts ≤ 255) : t.audits ≤ 255 ∧ t.candidates ≤ 510 := by unfold Task.candidates Task.audits; split_ifs <;> omega
theorem Small.turn (h : Small l) (e : l.task = t) (c : Prop) [Decidable c] : Small (if c then { l with task := t.afterCommit, n := 17 } else l) := by
  subst e; split_ifs
  · refine ⟨?_, by simpa using h.2.1, h.2.2⟩
    have := h.1; have := card_le_card l.task.holders_subset
    simp only [Task.partyList, Task.receiverList, List.length_append, length_sort, Task.after_old, Task.after_new] at *; omega
  · exact h
theorem j_loop {ι α : Type} {f : ι → W G α} {L : List ι} {A B C : ℕ} (n b c : ℕ) (len : L.length ≤ n) (h : ∀ i ∈ L, J (f i) 0 b c)
    (lb : n * b ≤ B := by omega) (lc : n * c ≤ C := by omega) : J (L.mapM f) A B C :=
  (j_mapM L n len h).mono (fun _ _ => trivial) (Nat.zero_le _) lb lc
theorem j_entry (h : Small l) (b : Message G) (f : Field G) : J (l.entry b f) 0 510 1 := by
  unfold Link.entry
  split <;> try exact j_pure
  split
  · exact j_map (j_loop 510 1 0 (by simpa using h.2.2.1) fun _ _ => j_plain)
  · exact j_map (j_loop 256 1 0 (partners_le h.1 _) fun _ _ => j_plain)
  · exact (j_named h).mono
theorem j_message (h : Small l) (b : Message G) : J (l.message b) 0 3064 4 := by
  refine j_map (j_loop 4 766 1 ((List.length_filter_le ..).trans (fit_fields h).1) fun f m => ?_)
  have m := List.mem_of_mem_filter m
  refine j_then (j_entry h b f) fun x _ => ?_
  cases f <;> first | exact j_pure | exact j_map (j_loop 256 1 0 (targets_le h m _) fun _ _ => j_plain)
theorem j_put (h : Small l) (c : ℕ) (y : Response G) : J (l.put c y) 0 3064 4 := by
  cases y <;> first | exact j_modify (fun s i => inv_set (by exact h) c s i) (j_message h _) | exact j_modify (fun s i => inv_set (by exact h) c s i) j_pure
theorem j_spoiled {x : Cut G} (n : x.ps.length ≤ 1024) : J (l.spoiled x) 0 1024 0 := by
  refine j_map (j_filterM _ 1024 n ?_)
  rintro ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact j_pure | exact j_map j_plain
theorem j_keyed (h : Small l) {x : Cut G} (n : x.ps.length ≤ 1024) (s : Wires G) :
    J (l.keyed k x s) 0 1281 0 fun l' => Small l' ∧ l'.task = l.task := by
  unfold Link.keyed
  refine j_ite (a := 0) (b := 1) (c := 0) (P := fun _ => True) (by split_ifs; exacts [j_pure, j_hash _ _]) fun y _ => j_need fun _ => ?_
  refine j_then (j_mapM (b := 1) (c := 0) _ 1024 n ?_) fun got _ =>
    j_then (j_mapM (b := 1) (c := 0) _ 256 (partners_le h.1 _) fun _ _ => j_map j_plain) fun _ _ => j_pure ⟨h, rfl⟩
  rintro ⟨⟨f, j⟩, ct⟩ -
  exact j_need fun _ => j_map j_plain
theorem j_keyHash (key : KeyInfo) : J (keyHash (G := G) key) 1 2 0 :=
  j_then j_ora fun _ _ => j_then (j_hash _ _) fun _ _ => (j_hash _ _).mono
end MoulinHelped.Adaptive.OnBytes.Linking.Count
