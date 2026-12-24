import Rime.Mldsa87.Proof.Stamped.CountWorks
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type}

theorem leaves_any {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_ite {P : α → Prop} {b : Prop} [Decidable b] {p p' : Prog Q R α} (h : b → Leaves P p) (h' : ¬ b → Leaves P p') :
    Leaves P (if b then p else p') := by split_ifs with e <;> [exact h e; exact h' e]
theorem leaves_elim {P : α → Prop} {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Leaves P p) (h' : ∀ b, Leaves P (f b)) :
    Leaves P (o.elim p f) := by cases o <;> [exact h; exact h' _]
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem commits_append (i : Fin ρ.n) (ns : List (Note (Gs ρ W))) (l) :
    commits (ns.map (i, ·) ++ l) = ns.countP (· matches .commit) + commits l := by
  simp only [commits, List.countP_append, List.countP_map]; rfl
theorem encard_update {X Y : Type} [DecidableEq X] (t : X → Option Y) (p v) : {x | update t p v x ≠ none}.encard ≤ {x | t x ≠ none}.encard + 1 := by
  refine le_trans (Set.encard_le_encard (t := insert p {x | t x ≠ none}) fun x hx => ?_) (Set.encard_insert_le _ _)
  by_cases e : x = p
  · exact Or.inl e
  · exact Or.inr (by simpa [update_of_ne e] using hx)
theorem foldl_filled {X Y : Type} [DecidableEq X] (l : List (X × Y)) (t : X → Option Y) {x : X}
    (h : l.foldl (fun (t : X → Option Y) p => update t p.1 (some p.2)) t x ≠ none) : t x ≠ none ∨ x ∈ l.map (·.1) := by
  induction l generalizing t with
  | nil => exact .inl h
  | cons p l ih =>
    rcases ih _ h with e | e
    · by_cases c : x = p.1
      · exact .inr (c ▸ List.mem_cons_self)
      · exact .inl (by simpa only [update_of_ne c] using e)
    · exact .inr (List.mem_cons_of_mem _ e)
theorem point_update {P : Plan ρ W} {gid pads x n} (h : P.point gid pads = some x) (e : pads n = none) (v) :
    P.point gid (update pads n v) = some x := by
  simp only [Plan.point, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
  have same : ∀ j ∈ P.S.1, (P.slot j).elim (update pads n v) some = (P.slot j).elim pads some := fun j hj => by
    have := h.1 j hj
    cases c : P.slot j with
    | inr d => rfl
    | inl m =>
      rw [c] at this
      exact update_of_ne (fun q => by rw [q, Sum.elim_inl, e] at this; cases this) _ _
  refine ⟨fun j hj => same j hj ▸ h.1 j hj, h.2 ▸ ?_⟩
  congr 1; funext j; rw [same j j.2]

abbrev Links (ρ : Row) (W : World ρ.n) := Fin ρ.n × ℕ × ℕ → Link ρ W
structure Capped (G : Option (Group (Gs ρ W))) (links : Links ρ W) (c : ℕ) (b : Book ρ W) : Prop where
  link : ∀ x a, (links x).other = some (a, none) →
    a.n.val < c ∧ b.pads a.n = none ∧ ∀ y a', (links y).other = some (a', none) → a'.n = a.n → y = x
  pads : ∀ n, b.pads n ≠ none → n.val < c
  cells : {p | b.cells p ≠ none}.encard ≤ {n | b.pads n ≠ none}.encard
  plans : (b.plans.map (·.n)).Nodup
  stamps : ∀ x, b.stamps x ≠ none → ∃ g ∈ G, ∃ P ∈ b.plans, P.point g.gid b.pads = some x
variable {G : Option (Group (Gs ρ W))} {links : Links ρ W} {c c' : ℕ} {b : Book ρ W} {x : Fin ρ.n × ℕ × ℕ} {l : Link ρ W}
theorem Capped.same (h : Capped G links c b) (le : c ≤ c') (w : ∀ a, l.other = some (a, none) → (links x).other = some (a, none)) :
    Capped G (update links x l) c' b := by
  have old : ∀ y a, (update links x l y).other = some (a, none) → (links y).other = some (a, none) := fun y a e => by
    by_cases q : y = x
    · subst q; rw [update_self] at e; exact w a e
    · rwa [update_of_ne q] at e
  exact ⟨fun y a e => let ⟨a1, a2, a3⟩ := h.link y a (old y a e); ⟨a1.trans_le le, a2, fun z a' e' => a3 z a' (old z a' e')⟩,
    fun n e => (h.pads n e).trans_le le, h.cells, h.plans, h.stamps⟩
theorem Capped.new (h : Capped G links c b) {a} (e : l.other = some (a, none)) (n : a.n.val = c) (made) :
    Capped G (update links x l) (c + 1) { b with made := made } := by
  refine ⟨fun y a' e' => ?_, fun n e => (h.pads n e).trans (by omega), h.cells, h.plans, h.stamps⟩
  have each : ∀ y a', (update links x l y).other = some (a', none) → y = x ∧ a' = a ∨ (links y).other = some (a', none) := fun y a' e' => by
    by_cases q : y = x
    · subst q; rw [update_self, e] at e'; exact .inl ⟨rfl, by simpa using e'.symm⟩
    · exact .inr (by rwa [update_of_ne q] at e')
  rcases each y a' e' with ⟨rfl, rfl⟩ | o
  · refine ⟨by omega, by_contra fun q => by have := h.pads _ q; omega, fun z a'' e'' q => ?_⟩
    rcases each z a'' e'' with ⟨r, -⟩ | o
    · exact r
    · have := (h.link z a'' o).1; rw [q] at this; omega
  · obtain ⟨a1, a2, a3⟩ := h.link y a' o
    refine ⟨by omega, a2, fun z a'' e'' q => ?_⟩
    rcases each z a'' e'' with ⟨-, rfl⟩ | o'
    · rw [← q] at a1; omega
    · exact a3 z a'' o' q
theorem Capped.plan (h : Capped G links c b) {P : Plan ρ W} (n : P.n ∉ b.plans.map (·.n)) :
    Capped G links c { b with plans := P :: b.plans } :=
  ⟨h.link, h.pads, h.cells, List.nodup_cons.2 ⟨n, h.plans⟩, fun x e =>
    let ⟨g, a, P', m, q⟩ := h.stamps x e; ⟨g, a, P', List.mem_cons_of_mem _ m, q⟩⟩
theorem Capped.bound {g : Group (Gs ρ W)} (h : Capped (some g) links c b) {a a' y} (e : (links x).other = some (a, none))
    (n : a'.n = a.n) (e' : l.other = some (a', some y)) (i) : Capped (some g) (update links x l) c (b.bound g.gid i a') := by
  obtain ⟨a1, a2, a3⟩ := h.link x a e
  rw [← n] at a1 a2
  refine ⟨fun z o q => ?_, fun m q => ?_, ?_, h.plans, fun z q => ?_⟩
  · have ne : z ≠ x := fun r => by rw [r, update_self, e'] at q; cases q
    rw [update_of_ne ne] at q
    obtain ⟨b1, b2, b3⟩ := h.link z o q
    refine ⟨b1, (update_of_ne (fun r => ne (a3 z o q (r.trans n))) _ _).trans b2, fun w o' q' r => ?_⟩
    have ne' : w ≠ x := fun r => by rw [r, update_self, e'] at q'; cases q'
    exact b3 w o' (by rwa [update_of_ne ne'] at q') r
  · by_cases r : m = a'.n
    · exact r ▸ a1
    · exact h.pads m (by rwa [show (b.bound g.gid i a').pads m = b.pads m from update_of_ne r _ _] at q)
  · refine (encard_update _ _ _).trans ((add_le_add_left h.cells _).trans (le_of_eq ?_))
    rw [← Set.encard_insert_of_notMem (a := a'.n) (by simpa using a2)]
    congr 1; ext m
    by_cases r : m = a'.n <;> simp [Book.bound, r]
  · rcases foldl_filled _ _ q with o | o
    · obtain ⟨g', m, P, m', r⟩ := h.stamps z o
      exact ⟨g', m, P, m', point_update r a2 _⟩
    · obtain ⟨⟨z', D⟩, m, rfl⟩ := List.mem_map.1 o
      obtain ⟨P, m', r⟩ := List.mem_filterMap.1 m
      split_ifs at r
      obtain ⟨w, r, q⟩ := Option.map_eq_some_iff.1 r
      exact ⟨g, rfl, P, m', r.trans (congrArg (some ·.1) q)⟩
theorem Capped.small (h : Capped G links c b) : b.Small := by
  have len : b.plans.length ≤ W.qC := by simpa using h.plans.length_le_card
  refine ⟨h.cells.trans ?_, ?_, len⟩
  · exact (Set.encard_le_card).trans (by simp)
  · cases G with
    | none => rw [show {x | b.stamps x ≠ none} = ∅ from Set.eq_empty_of_forall_notMem fun x e => by simpa using h.stamps x e]; simp
    | some g =>
      have sub : {x | b.stamps x ≠ none} ⊆ (b.plans.filterMap (·.point g.gid b.pads)).toFinset := fun x e => by
        obtain ⟨_, m', P, m, r⟩ := h.stamps x e
        obtain rfl := Option.some.inj m'
        exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨P, m, r⟩)
      refine (Set.encard_le_encard sub).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (List.toFinset_card_le _).trans ((List.length_filterMap_le ..).trans len)
def _root_.Rime.Mldsa87.Share.Above.Capped (s : Above ρ W) : Prop := Cnt.Capped s.group s.links (commits s.log) s.book
def Done {γ : Type} (s : Above ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (r : (γ × Link ρ W × List (Note (Gs ρ W))) × Above ρ W) : Prop :=
  r.2.group = s.group ∧ Capped s.group (update s.links (i, l) r.1.2.1) (commits (r.1.2.2.map (i, ·) ++ s.log)) r.2.book
theorem capped_request {s : Above ρ W} (h : s.Capped) {g} (hg : s.group = some g) (i k room q l) :
    Leaves (Done s i l) (request g i k s room q (s.links (i, l))) := by
  have any (ns : List (Note (Gs ρ W))) {l' : Link ρ W} (w : ∀ a, l'.other = some (a, none) → (s.links (i, l)).other = some (a, none)) :
      s.group = s.group ∧ Capped s.group (update s.links (i, l) l') (commits (ns.map (i, ·) ++ s.log)) s.book :=
    ⟨rfl, Capped.same h (by rw [commits_append]; omega) w⟩
  have same (ns) := any ns (l' := s.links (i, l)) fun _ e => e
  have gone (ns) := any ns (l' := { s.links (i, l) with other := none }) fun _ e => nomatch e
  cases q with
  | offer =>
    rw [request]
    exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => any _ fun _ e => e) fun _ => same _
  | commit u salt S =>
    rw [request]
    split_ifs
    · refine leaves_any _ fun _ => leaves_elim (any _ fun _ e => e) fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        leaves_any _ fun _ => ⟨rfl, ?_⟩
      rw [commits_append, add_comm]
      exact Capped.new h rfl rfl _
    · exact same _
  | bind u cms total =>
    rw [request]
    split
    · next a e =>
      refine leaves_ite (fun _ => leaves_ite (fun _ => ?_) fun _ => gone _) fun _ => same _
      extract_lets jp
      have hj : ∀ b, Capped s.group s.links (commits s.log) b → Leaves (Done s i l) (jp b) := fun b hb =>
        leaves_any _ fun _ => leaves_any _ fun _ => ⟨rfl, by rw [hg] at hb ⊢; refine hb.bound (y := ⟨cms, total⟩) e ?_ ?_ i <;> rfl⟩
      exact leaves_ite (fun o => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        hj _ (Capped.plan h o.2)) fun _ => hj _ h
    · exact same _
  | sign u sd ctr ctx M =>
    rw [request]
    split
    · refine leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ =>
          leaves_any _ fun _ => leaves_any _ fun _ => leaves_elim (gone _) fun _ => leaves_elim (gone _) fun _ =>
            leaves_any _ fun _ => leaves_any _ fun _ => gone _) fun _ => gone _) fun _ => gone _) fun _ => gone _) fun _ => same _
    · exact same _
theorem capped_host (C' : PieceSet (Gs ρ W)) (x) {s : Above ρ W} (h : s.Capped) : Leaves (fun r => r.2.Capped) (host C' x s) := by
  cases x with
  | request i l free x =>
    rw [host]
    split
    · next g k hg _ => exact leaves_bind (capped_request h hg i k _ x l) fun r hr => by show Capped r.2.group _ _ _; exact hr.1 ▸ hr.2
    · exact h
  | deal img => exact leaves_map _ fun r => by cases r <;> exact h
  | load i E k => exact leaves_map _ fun r => by cases r <;> exact h
  | name gid vs =>
    show Above.Capped _
    split
    · split_ifs with e
      · exact ⟨h.link, h.pads, h.cells, h.plans, fun x q => by simpa [e.1] using h.stamps x q⟩
      · exact h
    · exact h
  | _ => exact leaves_map _ fun _ => h
theorem calls_host {c : Box.Call ρ W ⊕ Low ρ W → Bool} {w : ℕ} (C' : PieceSet (Gs ρ W)) (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) w)
    (hr : ∀ g i k s room x l, Law.Calls c (request g i k s room x l) w) (x s) (o : ¬ isOra x) : Law.Calls c (host C' x s) w := by
  cases x with
  | s x => exact absurd rfl o
  | f y => exact absurd rfl o
  | request i l free x =>
    rw [host]
    split
    · exact Law.calls_map.2 (hr ..)
    · exact calls_pure _
  | name gid vs => exact calls_pure _
  | _ => exact Law.calls_map.2 (hb _ (by simp [Box.Call.isOra]))
theorem steps_toBox {c : Box.Call ρ W ⊕ Low ρ W → Bool} {w : ℕ} (C' : PieceSet (Gs ρ W)) (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) w)
    (hr : ∀ g i k s room x l, Law.Calls c (request g i k s room x l) w)
    (hl : ∀ b k msg, Law.Calls c (Stamped.muOf (hashes below true true b) k msg) w) : (toBox C').Steps isOra c Above.Capped w where
  first i := spends_of (P := fun y : _ × Above ρ W => y.2.Capped) (Law.calls_map.2 (calls_sample _))
    (leaves_map _ fun _ => ⟨fun _ _ e => (nomatch e), fun _ e => (e rfl).elim, by simp [Book.empty], List.nodup_nil, fun _ e => (e rfl).elim⟩)
  host x s o h := spends_of (P := fun y : _ × Above ρ W => y.2.Capped) (calls_host C' hb hr x s o) (capped_host C' x h)
  last _ _ _ := Law.calls_map.2 (calls_elim (calls_pure _) fun _ => hl ..)
theorem weigh_below' (z : Low ρ W) (k : ℕ) : Weigh Box.Call.isOra k (below z) (max k 1) := by
  cases z <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
theorem _root_.Rime.Mldsa87.Share.shape : Shape := by
  refine ⟨⟨2, by decide⟩, fun ρ W C' => ?_⟩
  have w := work_ge ρ
  have no {c : Box.Call ρ W ⊕ Low ρ W → Bool} (e : ∀ x, c (.inl x) = x.isOra) (x) (o : ¬ x.isOra) : Law.Calls c (box x) 0 :=
    calls_call _ (by rw [e]; simp [o])
  have all {c : Box.Call ρ W ⊕ Low ρ W → Bool} (e : ∀ x, c (.inl x) = x.isOra) : (toBox C').Steps isOra c Above.Capped (work ρ) :=
    steps_toBox C' (fun x o => Law.calls_mono (no e x o) (Nat.zero_le _)) (calls_request (no e)) fun b k msg =>
      Law.calls_mono (calls_muOf (calls_hashes calls_below true true b) k msg) (by omega)
  refine ⟨⟨fun s x o => ?_, fun t x k o => ?_⟩, Above.Capped, fun s h => Capped.small h, all fun _ => rfl, all fun _ => rfl,
    steps_toBox C' (fun x _ => calls_one _) told_request fun b k msg =>
      Law.calls_mono (calls_muOf (calls_none told_below b).2.1 k msg) (by omega)⟩
  · cases x <;> first | rfl | cases o
  · have one (z : Low ρ W) : Weigh Box.Call.isOra k (below z) (profile k) := weigh_mono (weigh_below' z k) (by unfold profile; omega)
    have pick {γ δ : Type} {o : Option δ} {p : U ρ W γ} {f : δ → U ρ W γ} (h : Weigh Box.Call.isOra k p (profile k))
        (h' : ∀ P, Weigh Box.Call.isOra k (f P) (profile k)) : Weigh Box.Call.isOra k (o.elim p f) (profile k) := by
      cases o; exacts [h, h' _]
    cases x with
    | s x =>
      cases x <;> simp only [ans, reads] <;> try exact one _
      · cases t.cells _ with
        | none => exact weigh_mono (n := 1 + 1) (weigh_bind (weigh_side _ le_rfl) fun _ => weigh_map _ (weigh_side _ le_rfl)) (le_max_right _ _)
        | some v => trivial
      · exact pick (one _) fun _ => trivial
      all_goals exact pick (one _) fun _ => one _
    | f y =>
      exact pick (one _) fun _ => weigh_mono (n := 1 + k) (weigh_bind (weigh_side _ le_rfl) fun _ => weigh_map _ (weigh_below rfl le_rfl))
        (by unfold profile; omega)
    | _ => cases o
end Rime.Mldsa87.Share.Cnt
