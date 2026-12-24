import MoulinMajority.Counted.Proof.Coordinator.GateTab
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open MoulinMajority.Approvals (Report Grant Trace)
variable {G : Setup} {A B C D Y : Type} {L : List (Grant G)} {g : Grant G} {h : Party G} {name new y m : Bytes} {joins : Bool}

def put4 (f : A → B → C → D → Y) (a : A) (b : B) (c : C) (d : D) (x : Y) : A → B → C → D → Y :=
  update f a (update (f a) b (update (f a b) c (update (f a b c) d x)))
theorem put4_apply (f : A → B → C → D → Y) (a b c d x a' b' c' d') :
    put4 f a b c d x a' b' c' d' = if a' = a ∧ b' = b ∧ c' = c ∧ d' = d then x else f a' b' c' d' := by
  by_cases a' = a <;> by_cases b' = b <;> by_cases c' = c <;> by_cases d' = d <;> simp [put4, *]

theorem find_eq : (L.find? fun g => g.host = h ∧ g.joins = joins ∧ g.r.name = name ∧ g.new = new) = (grants L h name new joins).head? := by
  rw [grants, List.head?_filter]; rfl
theorem grants_push (n : ℕ) : grants (.replicate n g ++ L) =
    put4 (grants L) g.host g.r.name g.new g.joins (.replicate n g ++ grants L g.host g.r.name g.new g.joins) := by
  funext h name new joins
  rw [put4_apply, grants, List.filter_append, List.filter_replicate]
  by_cases e : h = g.host ∧ name = g.r.name ∧ new = g.new ∧ joins = g.joins
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; simp [picks, grants]
  · rw [if_neg e, if_neg (by simp only [picks, decide_eq_true_eq]; tauto)]; rfl
theorem grants_erase (e : (grants L h name new joins).head? = some g) :
    grants (L.erase g) = put4 (grants L) h name new joins (grants L h name new joins).tail := by
  have p : picks h name new joins g := List.of_mem_filter (List.mem_of_head? e)
  simp only [picks, decide_eq_true_eq] at p
  funext h' name' new' joins'
  rw [put4_apply, grants, ← List.erase_filter]
  split_ifs with q
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := q
    rw [← grants]; obtain ⟨t, e⟩ := List.head?_eq_some_iff.1 e; simp [e]
  · refine List.erase_of_not_mem fun u => q ?_
    have := List.of_mem_filter u; simp only [picks, decide_eq_true_eq] at this; grind
theorem grants_key : grants (L.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ y)) =
    update (grants L) h (update (grants L h) [] (update (fun _ _ => []) y (grants L h [] y))) := by
  funext h' name new joins
  rw [grants, List.filter_filter]
  by_cases e : h' = h ∧ name = [] ∧ new ≠ y
  · obtain ⟨rfl, rfl, e⟩ := e
    simp only [update_self, update_of_ne e, List.filter_eq_nil_iff, picks]; grind
  · have : update (grants L) h (update (grants L h) [] (update (fun _ _ => []) y (grants L h [] y))) h' name new joins =
        grants L h' name new joins := by
      by_cases h' = h <;> by_cases name = [] <;> by_cases new = y <;> simp_all
    rw [this]; exact List.filter_congr fun g _ => by simp only [picks]; grind
theorem grants_restart : grants (L.filter (·.host ≠ h)) = update (grants L) h fun _ _ _ => [] := by
  funext h' name new joins
  rw [grants, List.filter_filter]
  by_cases e : h' = h
  · subst e; simp only [update_self, List.filter_eq_nil_iff, picks]; grind
  · rw [update_of_ne e]; exact List.filter_congr fun g _ => by simp only [picks]; grind

variable {K : List (Party G × Bytes × Bytes)}
theorem okays_cons : okays ((h, name, m) :: K) = put4 (okays K) h (m.take 1 = [255]) m name True := by
  funext h' p m' name'
  rw [put4_apply]; simp only [okays, List.mem_cons, Prod.mk.injEq, eq_iff_iff]; grind
theorem okays_withdraw : okays (K.filter fun x => ¬ (x.1 = h ∧ (x.2.2 = m ∨ m = [255] ∧ x.2.2.take 1 = m))) =
    update (okays K) h (update (okays K h) (m.take 1 = [255])
      (if m = [255] then fun _ _ => False else update (okays K h (m.take 1 = [255])) m fun _ => False)) := by
  funext h' p m' name
  by_cases e : m = [255]
  · subst e
    by_cases h' = h <;> by_cases p <;> by_cases q : m' = [255] <;> simp_all [okays]
  · by_cases h' = h <;> by_cases q : p = (m.take 1 = [255]) <;> by_cases m' = m <;> simp_all [okays]
theorem okays_restart : okays (K.filter (·.1 ≠ h)) = update (okays K) h fun _ _ _ => False := by
  funext h' p m name
  by_cases h' = h <;> simp_all [okays]

variable (k : Kit G) {T : List (Trace G)} {τ τ' : Trace G} {off : ℕ → Bool} {cut : Party G → ℕ} {c : ℕ}
theorem read_cons (s : Approvals.Hosts G) (e : Party G × Report) : (fun x : Party G × Bytes => Approvals.Hosts.read k { s with disk := e :: s.disk } x.1 x.2) =
    update (fun x => s.read k x.1 x.2) (k.host e.1, e.2.committee) (some e) := by
  funext x
  simp only [Approvals.Hosts.read, List.find?_cons, update_apply]
  split_ifs with q
  · simp [q]
  · rw [decide_eq_false fun g => q (Prod.ext g.1.symm g.2.symm)]
theorem get_push : (fun i : ℕ => (T ++ [τ])[i]?) = update (fun i : ℕ => T[i]?) T.length (some τ) := by
  funext z; rw [update_apply]
  rcases lt_trichotomy z T.length with q | q | q
  · simp [List.getElem?_append_left q, q.ne]
  · simp [q]
  · rw [if_neg q.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le]
theorem get_set (e : T[c]? = some τ) : (fun i : ℕ => (T.set c τ')[i]?) = update (fun i : ℕ => T[i]?) c (some τ') := by
  have lt : c < T.length := (List.getElem?_eq_some_iff.1 e).1
  funext z; rw [update_apply, List.getElem?_set]
  by_cases q : z = c
  · simp [q, lt]
  · simp [q, Ne.symm q]
variable {k}
theorem Lives.push (H : Lives k T off cut) (e : τ.live) : Lives k (T ++ [τ]) off cut := by
  refine ⟨fun c x u => ?_, fun c u => H.2.1 c (by simp at u; omega), fun h => (H.2.2 h).trans (by simp)⟩
  have := congrFun (get_push (T := T) (τ := τ)) c
  simp only [update_apply, u] at this
  split_ifs at this with q
  · cases this; simp [e, q, H.2.1, H.2.2]
  · exact H.1 c x this.symm
theorem Lives.set (H : Lives k T off cut) (e : T[c]? = some τ) (s : τ'.party = τ.party) (l : τ'.live = τ.live) :
    Lives k (T.set c τ') off cut := by
  refine ⟨fun i x u => ?_, by simpa using H.2.1, by simpa using H.2.2⟩
  have := congrFun (get_set (τ' := τ') e) i
  simp only [update_apply, u] at this
  split_ifs at this with q
  · cases this; rw [s, l, q]; exact H.1 c τ e
  · exact H.1 i x this.symm
theorem Lives.kill (H : Lives k T off cut) (e : T[c]? = some τ) : Lives k (T.set c { τ with live := false }) (update off c true) cut := by
  have lt : c < T.length := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun i x u => ?_, fun i u => ?_, by simpa using H.2.2⟩
  · have := congrFun (get_set (τ' := { τ with live := false }) e) i
    simp only [update_apply, u] at this ⊢
    split_ifs at this ⊢ with q
    · cases this; simp
    · exact H.1 i x this.symm
  · rw [List.length_set] at u; rw [update_of_ne (by omega)]; exact H.2.1 i u
theorem Lives.restart (H : Lives k T off cut) :
    Lives k (T.map fun τ => { τ with live := τ.live && k.host τ.party ≠ h }) off (update cut h T.length) := by
  refine ⟨fun i x u => ?_, by simpa using H.2.1, fun j => by rw [update_apply, List.length_map]; split_ifs; exacts [le_rfl, H.2.2 j]⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at u
  obtain ⟨y, u, rfl⟩ := u
  have lt : i < T.length := (List.getElem?_eq_some_iff.1 u).1
  have := H.1 i y u
  simp only [update_apply]; split_ifs with q <;> simp [q, this]; omega
end MoulinMajority.Counted.Cheaters.Gate
