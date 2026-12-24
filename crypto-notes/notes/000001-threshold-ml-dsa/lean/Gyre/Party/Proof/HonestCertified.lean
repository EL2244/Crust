import Gyre.Party.Proof.Outputs
/-! # The keys of the coordinator come with certificates of distinct parties -/
noncomputable section
namespace Gyre.Party
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}

/-- What a step leaves of the list of members and of a side round. -/
def roll (c : Lead) : List ℕ × Side × Answers × List ℕ × Task := (c.members, c.side, c.held, c.lacking, c.task)
theorem roll_foldl {α : Type} (f : Lead → α → Lead) (hf : ∀ c x, roll (f c x) = roll c) : ∀ (l : List α) (c : Lead), roll (l.foldl f c) = roll c
  | [], _ => rfl
  | x :: l, c => (roll_foldl f hf l _).trans (hf c x)
theorem roll_missed (c : Lead) (a i) : roll (c.missed a i) = roll c := by unfold Lead.missed; split_ifs <;> rfl
theorem roll_object (c : Lead) (a) : roll (c.object O a) = roll c := by
  unfold Lead.object; split_ifs
  · rfl
  · refine roll_foldl _ (fun d x => ?_) _ _
    dsimp only
    split
    · split_ifs <;> rfl
    · rfl
theorem roll_enter (c : Lead) (P) : roll (c.enter H E P) = roll c := by
  unfold Lead.enter; split
  · rfl
  · split_ifs <;> rfl
  · rfl
theorem roll_announce (c : Lead) (k) : roll (c.announce O k).2 = roll c := by
  simp only [Lead.announce]; cases k c.sums <;> simp only [] <;> split_ifs <;> rfl
theorem roll_relay (c : Lead) (a n) {f : Lead → Lead} (hf : ∀ d, roll (f d) = roll d) (m) : roll (c.relay O a n f m).2 = roll c := by
  simp only [Lead.relay]; split_ifs
  · rfl
  · exact hf _
theorem roll_opening {c : Lead} {a n o own d} (e : c.opening O dec a n = some (o, own, d)) : roll d = roll c := by
  simp only [Lead.opening, Lead.decoded, Option.map_map, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at e
  obtain ⟨g, -, -, -, rfl⟩ := e
  rfl
/-- The last step keeps the side round, and keeps the members or takes some of those that answered. -/
theorem roll_dispatch (c : Lead) (a : Answers) : let d := (dispatch H E O Ends dec assemble c a).2
    (d.side = c.side ∧ d.task = c.task) ∧ (d.members = c.members ∨ d.members.Sublist (a.map (·.1))) := by
  suffices h : roll (dispatch H E O Ends dec assemble c a).2 = roll c ∨ ((dispatch H E O Ends dec assemble c a).2.side = c.side ∧
      (dispatch H E O Ends dec assemble c a).2.task = c.task) ∧
      (dispatch H E O Ends dec assemble c a).2.members.Sublist (a.map (·.1)) from
    h.elim (fun h => ⟨⟨congrArg (·.2.1) h, congrArg (·.2.2.2.2) h⟩, .inl (congrArg (·.1) h)⟩) fun h => ⟨h.1, .inr h.2⟩
  unfold dispatch
  split
  · unfold Lead.dealt; dsimp only; split_ifs
    · exact .inl rfl
    all_goals exact .inr ⟨⟨rfl, rfl⟩, List.filter_sublist.map _⟩
  all_goals left
  · have := fun (p : ℕ × ℕ → Bool) => roll_foldl (fun (d : Lead) (y : ℕ × ℕ) => if p y = true then d else d.missed a y.2)
      (fun d y => by split_ifs; exacts [rfl, roll_missed ..]) c.objections c
    simp only [Lead.answered]; split_ifs <;> exact this _
  · exact roll_relay _ _ _ (fun _ => rfl) _
  · have := fun l => roll_foldl (fun (d : Lead) (x : ℕ × Option (Bytes × Dealing)) => if x.2.isSome then d else d.missed a x.1)
      (fun d y => by split_ifs; exacts [rfl, roll_missed ..]) l c
    simp only [Lead.replay]; split_ifs <;> exact this _
  · simp only [Lead.parts]
    split_ifs <;> first | exact roll_object .. | exact (roll_announce ..).trans (roll_object ..)
  · dsimp only
    split_ifs <;> first | (obtain ⟨s, b, e | e⟩ := strike_form c <;> rw [e] <;> rfl) | exact roll_object .. | (refine (roll_relay _ _ _ (fun d => ?_) _).trans (roll_object ..); exact roll_enter ..)
  · simp only [Lead.shares]
    split
    · split_ifs <;> rfl
    · next e =>
      have := roll_opening e
      split <;> (try split_ifs) <;> first | exact this | exact (roll_enter ..).trans this
  · split_ifs
    · rfl
    · simp only [Lead.signature, Lead.decoded]
      cases dec _ _ _
      · rfl
      · simp only [Option.map_some, Option.elim]; split <;> rfl
  · simp only [Lead.stored]; split_ifs <;> rfl
  · rfl
/-- Each party that is asked gives an answer, a lack, or neither. -/
theorem sort_apart (c : Lead) (r : List (ℕ × Option Bytes)) (nd : (r.map (·.1)).Nodup) : let y := c.sort O r
    (y.1.map (·.1) ++ y.2.lacking).Nodup ∧ (∀ i ∈ y.1.map (·.1), i ∈ r.map (·.1)) ∧
      y.2.members = c.members ∧ y.2.side = c.side ∧ y.2.held = c.held := by
  unfold Lead.sort
  generalize hF : (fun (x : Answers × Lead) (y : ℕ × Option Bytes) => _) = F
  have back : ∀ (d : Lead) i b, roll (d.back i b) = roll d := fun d i b => by unfold Lead.back; split_ifs <;> rfl
  have one : ∀ a (d : Lead) i b, let y := F (a, d) (i, b); y.2.members = d.members ∧ y.2.side = d.side ∧ y.2.held = d.held ∧
      ((y.1 = a ∧ y.2.lacking = d.lacking) ∨ (y.1 = a ∧ y.2.lacking = d.lacking ++ [i]) ∨ ∃ b, y.1 = a ++ [(i, b)] ∧ y.2.lacking = d.lacking) := by
    intro a d i b
    rw [← hF]
    dsimp only
    generalize hD : (if d.away.getD (d.place i) false = true then d else { d with sent := d.sent.set (d.place i) (d.log.length - 1 + 1) }) = D
    have e : roll D = roll d := by rw [← hD]; split_ifs <;> rfl
    have e' := (back D i (b.getD [])).trans e
    simp only [roll, Prod.mk.injEq] at e e'
    split_ifs <;> simp [Lead.hush, Lead.name, Lead.leave, e, e']
  have all : ∀ (l : List (ℕ × Option Bytes)) a (d : Lead), (a.map (·.1) ++ d.lacking ++ l.map (·.1)).Nodup → let y := l.foldl F (a, d)
      (y.1.map (·.1) ++ y.2.lacking).Nodup ∧ (∀ i ∈ y.1.map (·.1), i ∈ a.map (·.1) ∨ i ∈ l.map (·.1)) ∧
        y.2.members = d.members ∧ y.2.side = d.side ∧ y.2.held = d.held := by
    intro l
    induction l with
    | nil => exact fun a d h => ⟨by simpa using h, fun _ h => .inl h, rfl, rfl, rfl⟩
    | cons x l ih =>
      intro a d h
      obtain ⟨h1, h2, h3, h4⟩ := one a d x.1 x.2
      rw [List.foldl_cons]
      generalize F (a, d) x = y at *
      obtain ⟨g1, g2, g3, g4, g5⟩ := ih y.1 y.2 (by
        rcases h4 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨b, e, e'⟩ <;> rw [e, e']
        · exact h.sublist (by simp)
        · simpa using h
        · exact (List.Perm.nodup_iff (by simp [List.perm_append_left_iff])).1 h)
      refine ⟨g1, fun i hi => ?_, g3.trans h1, g4.trans h2, g5.trans h3⟩
      refine (g2 i hi).elim (fun g => ?_) fun g => .inr (List.mem_cons_of_mem _ g)
      rcases h4 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨b, e, -⟩ <;> rw [e] at g
      · exact .inl g
      · exact .inl g
      · rw [List.map_append, List.mem_append] at g
        exact g.imp_right fun g => List.mem_cons.2 (.inl (by simpa using g))
  obtain ⟨g1, g2, g3⟩ := all r [] { c with lacking := [] } (by simpa using nd)
  exact ⟨g1, fun i hi => by simpa using g2 i hi, g3⟩
theorem roll_attested (c : Lead) (r) : let y := c.attested O r
    (y.2.members = c.members ∧ y.2.held = c.held ∧ y.2.lacking = c.lacking ∧ y.2.task = c.task) ∧ ∀ s ps σs, y.1 ≠ .key s ps σs := by
  simp only [Lead.attested]
  generalize hd : List.foldl _ c _ = d
  have : roll d = roll c := hd ▸ roll_foldl _ (fun d y => by split_ifs <;> rfl) _ _
  simp only [roll, Prod.mk.injEq] at this
  split_ifs <;> exact ⟨⟨this.1, this.2.2.1, this.2.2.2⟩, by simp [Lead.fail]⟩
/-- The members are distinct parties of the record, and in a side round those that answered are apart from those that lacked. -/
def Apart (c : Lead) : Prop := (c.members.Nodup ∧ ∀ i ∈ c.members, i ∈ c.task.who.all) ∧
  (c.side ≠ .none → (c.held.map (·.1) ++ c.lacking).Nodup ∧ ∀ i ∈ c.held.map (·.1), i ∈ c.task.who.all)
/-- The forms of a step. -/
theorem incoming_apart {c : Lead} (h : Apart c) (r) {y} (hy : c.incoming O H E Ends dec assemble r = y) :
    (Apart y.2 ∧ ∀ s ps σs, y.1 ≠ .key s ps σs) ∨ ∃ d a, y = dispatch H E O Ends dec assemble d a ∧ d.task = c.task ∧ d.side = .none ∧
      (d.members.Nodup ∧ ∀ i ∈ d.members, i ∈ c.task.who.all) ∧ (a.map (·.1)).Nodup ∧ ∀ i ∈ a.map (·.1), i ∈ c.task.who.all := by
  unfold Lead.incoming at hy
  split_ifs at hy with h1 h2 h3
  iterate 3 subst hy; rotate_left
  rotate_left
  · exact .inl ⟨h, by simp⟩
  · exact .inl ⟨h, by simp⟩
  · obtain ⟨e, ne⟩ := roll_attested (O := O) c (c.served.map fun i => (i, ((r.filter (·.1 = i)).findSome? (·.2)).filter (· ≠ [])))
    refine .inl ⟨⟨by erw [e.1, e.2.2.2]; exact h.1, fun _ => ?_⟩, ne⟩
    erw [e.2.1, e.2.2.1, e.2.2.2]; exact h.2 (by cases e : c.side <;> simp_all)
  · extract_lets replies at hy
    have sv : c.served.Nodup ∧ (c.side = .again → ∀ i ∈ c.served, i ∈ c.lacking) := by
      rw [Lead.served, if_neg h3]
      exact ⟨h.1.1.filter _, fun e i hi => by have := (List.mem_filter.1 hi).2; simp [e] at this; exact this.1⟩
    have rp : replies.map (·.1) = c.served := by simp [replies, Function.comp_def]
    have t := (same_sort O c replies).task
    have sm : ∀ i ∈ c.served, i ∈ c.task.who.all := fun i hi => h.1.2 i (by rw [Lead.served, if_neg h3] at hi; exact (List.mem_filter.1 hi).1)
    obtain ⟨s1, s2, s3, s4, s5⟩ := sort_apart (O := O) c replies (rp ▸ sv.1)
    split at hy
    next a d e =>
    simp only [e] at t s1 s2 s3 s4 s5
    split_ifs at hy with g1 g2 <;> subst hy
    · exact .inl ⟨⟨by erw [s3, t]; exact h.1, fun _ => ⟨s1, fun i hi => t ▸ sm i (rp ▸ s2 i hi)⟩⟩, by simp⟩
    · have ag : c.side = .again := by rw [← s4]; revert g2; cases d.side <;> simp
      refine .inr ⟨{ d.name d.lacking with held := [], side := .none }, d.held.merge a fun x y => x.1 < y.1, rfl, t, rfl, s3 ▸ h.1, ?_, fun i hi => ?_⟩
      swap
      · rw [((List.merge_perm_append ..).map _).mem_iff, List.map_append, s5, List.mem_append] at hi
        exact hi.elim ((h.2 (by simp [ag])).2 i) fun hi => sm i (rp ▸ s2 i hi)
      rw [((List.merge_perm_append ..).map _).nodup_iff, List.map_append, s5]
      have := List.nodup_append.1 (h.2 (by simp [ag])).1
      exact List.nodup_append.2 ⟨this.1, (List.nodup_append.1 s1).1, fun i hi j hj => this.2.2 i hi j (sv.2 ag j (rp ▸ s2 j hj))⟩
    · exact .inr ⟨d, a, rfl, t, by rw [← s4] at h3; revert g2 h3; cases d.side <;> simp, s3 ▸ h.1, (List.nodup_append.1 s1).1,
        fun i hi => sm i (rp ▸ s2 i hi)⟩
theorem apart_reaches {c ms} (h : Reaches O H E Ends dec assemble c ms) : Apart c := by
  induction h with
  | lead x book hellos c e =>
    simp only [lead, Option.bind_eq_bind] at e
    split_ifs at e
    · obtain ⟨B, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      exact ⟨⟨((List.nodup_range' ..).filter _).sublist (List.take_sublist ..), fun i hi => (List.mem_filter.1 (List.mem_of_mem_take hi)).1⟩,
        fun h => absurd rfl h⟩
    · simp at e
  | incoming r _ ih =>
    rcases incoming_apart (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) ih r rfl with h | ⟨d, a, e, t, h1, h2, h3⟩
    · exact h.1
    · obtain ⟨g1, g2⟩ := roll_dispatch (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) d a
      rw [e]
      refine ⟨?_, fun x => absurd (g1.1.trans h1) x⟩
      rw [g1.2, t]
      exact g2.elim (· ▸ h2) fun g => ⟨h3.1.sublist g, fun i hi => h3.2 i (g.subset hi)⟩
  | sign m ps as _ _ ih =>
    unfold Lead.sign; split
    · dsimp only; split_ifs <;> exact ih
    · exact ih
theorem certifies : Certifies O H E Ends dec assemble := by
  intro c ms r s ps σs h e
  rcases incoming_apart (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) (apart_reaches h) r rfl with
    h | ⟨d, a, e', t, -, -, nd, ins⟩
  · exact absurd e (h.2 _ _ _)
  rw [e'] at e
  unfold dispatch at e
  split at e
  case h_9 =>
    simp only [Lead.stored, t] at e
    split_ifs at e <;> cases e
    · refine ⟨by rw [List.length_map]; exact not_lt.1 ‹¬ _ < _›, nd.sublist (List.filter_sublist.map _),
        fun i hi => ins i ((List.filter_sublist.map _).subset hi), ?_⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun x hx => (of_decide_eq_true (List.mem_filter.1 hx).2).2
  all_goals exfalso; revert e
  · unfold Lead.dealt; dsimp only; split_ifs <;> simp [Lead.send, Lead.fail]
  · simp only [Lead.answered]; split_ifs <;> simp [Lead.send, Lead.fail]
  · simp only [Lead.relay]; split_ifs <;> simp [Lead.send, Lead.fail]
  · simp [Lead.replay, Lead.fail]
  · have : ∀ (c : Lead) k, (c.announce O k).1 = .next := fun c k => by
      simp only [Lead.announce]; cases k c.sums <;> simp only [] <;> split_ifs <;> rfl
    simp only [Lead.parts]; split_ifs <;> first | (rw [this]; exact fun e => nomatch e) | exact fun e => nomatch e
  · simp only [Lead.relay]
    split_ifs <;> first | (obtain ⟨s, b, e | e⟩ := strike_form d <;> rw [e] <;> exact fun e => nomatch e) | exact fun e => nomatch e
  · simp only [Lead.shares]; split
    · split_ifs <;> exact fun e => nomatch e
    · split <;> (try split_ifs) <;> exact fun e => nomatch e
  · split_ifs
    · simp only [Lead.given]; split_ifs <;> exact fun e => nomatch e
    · simp only [Lead.signature]
      cases d.decoded dec a 10 _ 0
      · exact fun e => nomatch e
      · simp only [Option.elim]; split <;> exact fun e => nomatch e
  · exact fun e => nomatch e
end Gyre.Party
