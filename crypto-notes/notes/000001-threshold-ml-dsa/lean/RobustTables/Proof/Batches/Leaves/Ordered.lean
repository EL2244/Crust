import RobustTables.Proof.Batches.Leaves.OrderedMoves

/-! # The order of acts: locks, the taking of results, and the whole caller -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open RobustTables.Ahead (Ends)
open RobustTables.Ahead.Keeps (ends_then ends_map ends_ite ends_elim ends_via ends_lift ends_step taken)
open Firm Common.Prog

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {ε : ℝ}

/-! ## Leaves of a request -/
section Names
variable {o : Request F} {rid : F.Dg} {j : p.Party} {a : Name}
theorem mem_leaves : a ∈ o.leaves Y rid j ↔ (∃ i : F.Index, i.val < o.nonces ∧ Y.name rid o.crew i = a) ∧ j ∈ members a := by
  simp [Request.leaves]
theorem nodup_leaves (h : Y.Ok) : (o.leaves Y rid j).Nodup :=
  (((List.nodup_finRange _).filter _).map fun _ _ e => (h.names _ _ _ _ _ _ e).2.2).filter _
theorem batch_leaf (J : Joined Y E X ε) (c : p.T ≤ #o.crew) (h : a ∈ o.leaves Y rid j) : Y.batch (.attempt a) = Y.lot rid o.crew := by
  obtain ⟨⟨i, -, rfl⟩, -⟩ := mem_leaves.1 h
  exact ((J.fine.ok.items _).2 _).1 (((J.names.lots rid _ c).2 _).2 ⟨i, .inl rfl⟩)
theorem learn_leaf (h : a ∈ o.leaves Y rid j) (m m' : Mine F) (out : (F.setting C C').Result) :
    learn Y m rid o.crew out (some (.attempt a)) = learn Y m' rid o.crew out (some (.attempt a)) := by
  obtain ⟨⟨i, -, rfl⟩, -⟩ := mem_leaves.1 h
  have : ∃ b, Y.At rid o.crew b (.attempt (Y.name rid o.crew i)) := ⟨i, .inl rfl⟩
  simp only [learn, dif_pos this]
theorem leaf_of_makes (h : o.Makes Y rid (.attempt a)) (m : j ∈ members a) : a ∈ o.leaves Y rid j := by
  obtain ⟨i, e, l⟩ := h
  rcases e with e | e | e <;> cases e
  exact mem_leaves.2 ⟨⟨i, l, rfl⟩, m⟩
end Names

/-! ## Acts on a list of attempts -/
section Lists
variable {β : Type} {j : p.Party} {pre post : Name → Phase (Mat × Named F.R)}
/-- The listed attempts have their new phases, and all other phases stay. -/
def After (j : p.Party) (l : List Name) (post : Name → Phase (Mat × Named F.R)) (G G' : Phases F) : Prop :=
  (∀ a ∈ l, G' (j, a) = post a) ∧ ∀ i, (∀ a ∈ l, i ≠ (j, a)) → G' i = G i
theorem After.one {a} {G : Phases F} {d : DecidableEq (p.Party × Name)} : After j [a] post G (@update _ _ d G (j, a) (post a)) :=
  ⟨fun b hb => by cases List.mem_singleton.1 hb; exact update_self .., fun i hi => update_of_ne (hi a List.mem_cons_self) ..⟩
theorem After.cons {a l} {G G₁ G' : Phases F} (n : a ∉ l) (e : After j [a] post G G₁) (h : After j l post G₁ G') : After j (a :: l) post G G' := by
  refine ⟨fun b hb => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · rw [h.2 _ fun c hc e => n (by cases e; exact hc), e.1 b List.mem_cons_self]
    · exact h.1 b hb
  · rw [h.2 i fun c hc => hi c (List.mem_cons_of_mem _ hc), e.2 i fun c hc => by cases List.mem_singleton.1 hc; exact hi a List.mem_cons_self]
theorem After.tail {a l} {G G₁ : Phases F} (n : a ∉ l) (e : After j [a] post G G₁) (h : ∀ b ∈ a :: l, G (j, b) = pre b) : ∀ b ∈ l, G₁ (j, b) = pre b :=
  fun b hb => by
  rw [e.2 _ fun c hc u => n (by cases List.mem_singleton.1 hc; cases u; exact hb), h b (List.mem_cons_of_mem _ hb)]
theorem orderly_mapM {f : Name → Ops Y β} (step : ∀ a (G : Phases F), G (j, a) = pre a → Orderly (f a) G fun _ G' => After j [a] post G G')
    {l : List Name} (n : l.Nodup) {G : Phases F} (h : ∀ a ∈ l, G (j, a) = pre a) : Orderly (l.mapM f) G fun _ G' => After j l post G G' := by
  induction l generalizing G with
  | nil => exact ⟨nofun, fun _ _ => rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 n
    exact Orderly.bind ((step a G (h a List.mem_cons_self)).mono fun _ _ e => Orderly.bind ((ih n₂ (e.tail n₁ h)).mono fun _ _ u => e.cons n₁ u))
theorem orderly_forM {f : Name → Ops Y Unit} (step : ∀ a (G : Phases F), G (j, a) = pre a → Orderly (f a) G fun _ G' => After j [a] post G G')
    {l : List Name} (n : l.Nodup) {G : Phases F} (h : ∀ a ∈ l, G (j, a) = pre a) : Orderly (l.forM f) G fun _ G' => After j l post G G' := by
  induction l generalizing G with
  | nil => exact ⟨nofun, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 n
    exact Orderly.bind (q := f a) ((step a G (h a List.mem_cons_self)).mono fun _ _ e => (ih n₂ (e.tail n₁ h)).mono fun _ _ u => e.cons n₁ u)
end Lists

variable {key : Key} {s : Home Y} {w : World E} {G : Phases F} (N : ℕ)
/-- The lock. -/
theorem orderly_locking (J : Joined Y E X ε) (i : Inv key s w G) {j n rid o} (r : s.runs j n = some (rid, o)) (f : s.front.stage j (Y.lot rid o.crew) = .fresh)
    (h : Shut w j n) : Orderly (locking key s w j n rid o) G fun u G' => Inv key u.2 w G' := by
  have c := (i.runs _ _ _ _ r).1
  have nd : (o.leaves Y rid j).Nodup := nodup_leaves J.names
  let v (a : Name) : Mat × Named F.R := (key.1.2, (peeked w j n).elim (s.mine j) (learn Y (s.mine j) rid o.crew) (some (.attempt a)))
  have new : ∀ a ∈ o.leaves Y rid j, G (j, a) = .fresh := fun a ha => i.fresh j a ((batch_leaf J c ha).symm ▸ f)
  refine Orderly.bind ((orderly_forM (f := fun a => op (.note (j, a) (v a))) (pre := fun _ => .fresh) (post := fun a => .noted (v a))
    (fun a G e => ⟨e, fun _ => show After j [a] _ G (next (.inl (.note (j, a) (v a))) G) by rw [next]; exact After.one (post := fun a => .noted (v a))⟩) nd new).mono fun _ G₁ e₁ => ?_)
  refine Orderly.bind ((orderly_mapM (f := fun a => op (.leaf (j, a))) (pre := fun a => .noted (v a)) (post := fun a => .rooted (v a))
    (fun a G e => ⟨⟨_, e⟩, fun _ => ?_⟩) nd e₁.1).mono fun _ G₂ e₂ => ?_)
  · show After j [a] _ G (next (.inl (.leaf (j, a))) G)
    rw [next, e]; exact After.one (post := fun a => .rooted (v a))
  have off (l a) (x : ¬ (l = j ∧ Y.batch (.attempt a) = Y.lot rid o.crew)) : G₂ (l, a) = G (l, a) := by
    have : ∀ b ∈ o.leaves Y rid j, (l, a) ≠ (j, b) := fun b hb e => by cases e; exact x ⟨rfl, batch_leaf J c hb⟩
    rw [e₂.2 _ this, e₁.2 _ this]
  refine Orderly.bind ((Orderly.quiet (calls_party _ 0) (Ends.all _) G₂).mono fun _ _ e => ?_)
  obtain ⟨-, rfl⟩ := e
  refine ⟨i.salts, i.runs, fun l a x => ?_, fun l b x => ?_, fun l a x y => ?_, i.marks, fun l b x => ?_⟩
  · have x : (s.front.move j (Y.lot rid o.crew) .locked).stage l _ = _ := x
    rw [stage_move] at x; split_ifs at x with u
    rw [off l a u]; exact i.fresh l a x
  · have x : (s.front.move j (Y.lot rid o.crew) .locked).stage l _ = _ := x
    show ∃ rid' o', s.runs l (update s.under j (update (s.under j) (Y.lot rid o.crew) n) l b) = some (rid', o') ∧ _ ∧
      Shut w l (update s.under j (update (s.under j) (Y.lot rid o.crew) n) l b) ∧
      ∀ out, peeked w l (update s.under j (update (s.under j) (Y.lot rid o.crew) n) l b) = some out → _
    by_cases u : l = j ∧ b = Y.lot rid o.crew
    · obtain ⟨rfl, rfl⟩ := u
      rw [update_self, update_self]
      refine ⟨rid, o, r, rfl, h, fun out e a ha m => ?_⟩
      rw [e₂.1 a ha]
      simp only [v, e, Option.elim, learn_leaf ha (s.mine l) m]
    · rw [stage_move, if_neg u] at x
      have : update s.under j (update (s.under j) (Y.lot rid o.crew) n) l b = s.under l b := by
        by_cases z : l = j
        · subst z; rw [update_self, update_of_ne fun y => u ⟨rfl, y⟩]
        · rw [update_of_ne z]
      rw [this]
      obtain ⟨rid', o', y₁, y₂, y₃, y₄⟩ := i.locked l b x
      refine ⟨rid', o', y₁, y₂, y₃, fun out e a ha m => ?_⟩
      rw [off l a (by rwa [batch_leaf J (i.runs _ _ _ _ y₁).1 ha, y₂])]
      exact y₄ out e a ha m
  · have t := i.taken l a x y
    rw [off l a fun u => ?_, t]
    obtain ⟨rfl, u⟩ := u
    rw [i.fresh l a (u.symm ▸ f)] at t; cases t
  · have x : (s.front.move j (Y.lot rid o.crew) .locked).stage l _ = _ := x
    rw [stage_move] at x; split_ifs at x
    exact i.passed l b x
/-- The taking of a result. -/
theorem orderly_taking (J : Joined Y E X ε) (i : Inv key s w G) {j rid o out} (r : s.runs j (s.under j (Y.lot rid o.crew)) = some (rid, o))
    (f : s.front.stage j (Y.lot rid o.crew) = .locked) (h : peeked w j (s.under j (Y.lot rid o.crew)) = some out) :
    Orderly ((o.leaves Y rid j).forM fun a => op (Y := Y) (.take (j, a) (key.1.2, learn Y (s.mine j) rid o.crew out (some (.attempt a))))) G fun _ G' =>
      Inv key { s with
        front := s.front.move j (Y.lot rid o.crew) .ready, mine := update s.mine j (learn Y (s.mine j) rid o.crew out)
        has := update s.has j (s.has j ∪ {y | o.Makes Y rid y})
        takers := update s.takers (Y.lot rid o.crew) (insert j (s.takers (Y.lot rid o.crew))) } w G' := by
  have c := (i.runs _ _ _ _ r).1
  obtain ⟨rid', o', y₁, -, -, y₄⟩ := i.locked j _ f
  cases r.symm.trans y₁
  refine (orderly_forM (f := fun a => op (.take (j, a) (key.1.2, learn Y (s.mine j) rid o.crew out (some (.attempt a)))))
    (pre := fun a => .rooted (key.1.2, learn Y (s.mine j) rid o.crew out (some (.attempt a)))) (post := fun _ => .taken)
    (fun a G e => ⟨e, fun _ => show After j [a] _ G (next (.inl (.take (j, a) _)) G) by rw [next]; exact After.one (post := fun _ => .taken)⟩) (nodup_leaves J.names) fun a ha => y₄ out h a ha _).mono fun _ G' e => ?_
  have off (l a) (x : ¬ (l = j ∧ Y.batch (.attempt a) = Y.lot rid o.crew)) : G' (l, a) = G (l, a) :=
    e.2 _ fun b hb u => by cases u; exact x ⟨rfl, batch_leaf J c hb⟩
  have more (l y) (x : y ∈ s.has l) : y ∈ update s.has j (s.has j ∪ {y | o.Makes Y rid y}) l := by
    by_cases z : l = j
    · subst z; rw [update_self]; exact .inl x
    · rwa [update_of_ne z]
  refine ⟨i.salts, i.runs, fun l a x => ?_, fun l b x => ?_, fun l a x y => ?_, fun l a x => more l _ (i.marks l a x), fun l b x => ?_⟩
  · have x : (s.front.move j (Y.lot rid o.crew) .ready).stage l _ = _ := x
    rw [stage_move] at x; split_ifs at x with u
    rw [off l a u]; exact i.fresh l a x
  · have x : (s.front.move j (Y.lot rid o.crew) .ready).stage l _ = _ := x
    rw [stage_move] at x; split_ifs at x with u
    obtain ⟨rid', o', y₁, y₂, y₃, y₄⟩ := i.locked l b x
    refine ⟨rid', o', y₁, y₂, y₃, fun out e a ha m => ?_⟩
    rw [off l a (by rwa [batch_leaf J (i.runs _ _ _ _ y₁).1 ha, y₂])]
    exact y₄ out e a ha m
  · by_cases u : l = j ∧ a ∈ o.leaves Y rid j
    · obtain ⟨rfl, u⟩ := u; exact e.1 a u
    · rw [e.2 _ fun b hb z => u (by cases z; exact ⟨rfl, hb⟩)]
      refine i.taken l a ?_ y
      have x : Item.attempt a ∈ update s.has j (s.has j ∪ {y | o.Makes Y rid y}) l := x
      by_cases z : l = j
      · subst z; rw [update_self] at x
        exact x.elim id fun v => (u ⟨rfl, leaf_of_makes v y⟩).elim
      · rwa [update_of_ne z] at x
  · have x : (s.front.move j (Y.lot rid o.crew) .ready).stage l _ = _ := x
    rw [stage_move] at x; split_ifs at x
    obtain ⟨K, u, v⟩ := i.passed l b x
    exact ⟨K, u, fun a ha => more l _ (v a ha)⟩

/-! ## The moves -/
theorem fits_of_request {t o} (h : X.request t = some o) : p.T ≤ #o.crew := by
  simp only [Rules.request, Option.filter_eq_some_iff, decide_eq_true_eq] at h
  exact h.2.2.1
variable {Sound : World E → Prop}
theorem orderly_turning (J : Joined Y E X ε) (hash : ∀ z w, Sound w → ∀ r ∈ (engine E X.profile (.inl z) w).support, Sound r.2 ∧ r.2.1 = w.1)
    (ask : ∀ a w, Sound w → ∀ r ∈ (engine E X.profile (.inr a) w).support, Sound r.2 ∧ Kept w r.2 ∧ Says a w r.1 r.2)
    (υ) (x : Turn Y E) (S : Sound w) (i : Inv key s w G) : Orderly (turning X N key υ x (s, w)) G fun r G' => Sound r.2.2 ∧ Inv key r.2.1 r.2.2 G' := by
  cases x <;> simp only [turning, turn]
  case hash z =>
    intro r hr
    obtain ⟨a, b⟩ := hash z w S r hr
    refine ⟨a, i.kept ⟨fun j n e => ?_, fun j n e => ⟨?_, ?_⟩⟩ (by rw [b])⟩
    · rwa [Runs, b]
    · rwa [Shut, b]
    · rw [peeked, peeked, b]
  case key named =>
    split_ifs
    · exact ⟨S, i⟩
    all_goals exact ⟨S, i.soft .same⟩
  case fix k marks beside =>
    split_ifs
    · exact ⟨S, i⟩
    · intro r hr
      obtain ⟨a, b, c⟩ := ask _ w S r hr
      exact ⟨a, (i.kept b (c.still nofun)).soft .same⟩
  case read => exact ⟨S, i⟩
  case draw j =>
    split_ifs
    · exact ⟨S, i⟩
    · rintro ⟨g, w'⟩ hr
      obtain ⟨a, b, c⟩ := ask _ w S _ hr
      have d := c.drawn j rfl
      refine ⟨a, ?_⟩
      have lock (l c) (e : s.front.stage l c = .locked) : ∃ rid o, s.runs l (s.under l c) = some (rid, o) ∧ Y.lot rid o.crew = c ∧ Shut w' l (s.under l c) ∧
          ∀ out, peeked w' l (s.under l c) = some out → ∀ a ∈ o.leaves Y rid l, ∀ m,
            G (l, a) = .rooted (key.1.2, learn Y m rid o.crew out (some (.attempt a))) := by
        obtain ⟨rid, o, x, y, z, u⟩ := i.locked l c e
        exact ⟨rid, o, x, y, (b.shut _ _ z).1, by rw [(b.shut _ _ z).2]; exact u⟩
      rcases g with _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
      case salt.some =>
        exact ⟨by rw [d, ← i.salts], fun l n rid o e => ⟨(i.runs l n rid o e).1, b.runs _ _ (i.runs l n rid o e).2⟩, i.fresh, lock, i.taken, i.marks, i.passed⟩
      all_goals exact i.kept b d
  case start j t =>
    split_ifs
    · rintro ⟨g, w'⟩ hr
      obtain ⟨a, b, c⟩ := ask _ w S _ hr
      have i' := i.kept b (c.still nofun)
      refine ⟨a, ?_⟩
      rcases e : X.request t with _ | o
      · cases g <;> exact i'
      rcases g with _ | _ | _ | _ | ⟨rid, h⟩ | _ | _ | _ | _ | _ | _ | _ | _
      case started =>
        obtain ⟨d₁, d₂⟩ := c.started j _ _ rid h rfl rfl
        rw [← i.salts] at d₁ d₂
        have old (l n y) (u : s.runs l n = some y) : update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) l n = some y := by
          by_cases z : l = j
          · subst z; rw [update_self, update_of_ne fun v : n = s.salts l => d₁ (v ▸ (i.runs l n y.1 y.2 u).2), u]
          · rwa [update_of_ne z]
        refine ⟨i'.salts, fun l n rid' o' u => ?_, i.fresh, fun l c u => ?_, i.taken, i.marks, i.passed⟩
        · have u : update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) l n = some (rid', o') := u
          by_cases z : l = j
          · subst z; rw [update_self] at u
            by_cases v : n = s.salts l
            · subst v; rw [update_self] at u; cases u; exact ⟨fits_of_request e, d₂⟩
            · rw [update_of_ne v] at u; exact i'.runs _ _ _ _ u
          · rw [update_of_ne z] at u; exact i'.runs _ _ _ _ u
        · obtain ⟨rid', o', y₁, y⟩ := i'.locked l c u
          exact ⟨rid', o', old _ _ _ y₁, y⟩
      all_goals exact i'
    · exact ⟨S, i⟩
  case post j n z =>
    rintro ⟨g, w'⟩ hr
    obtain ⟨a, b, c⟩ := ask _ w S _ hr
    have i' := i.kept b (c.still fun l => by cases z <;> nofun)
    rcases e : s.runs j n with _ | ⟨rid, o⟩
    · cases g <;> exact ⟨a, i'⟩
    rcases g with _ | _ | _ | _ | _ | _ | _ | _ | y | _ | _ | _ | _
    case locked =>
      show Orderly (if s.front.stage j (Y.lot rid o.crew) = .fresh then _ else _) G _
      split_ifs with f
      · obtain ⟨l, m, v, d, h⟩ := c.locked y rfl
        have : l = j ∧ m = n := by cases z <;> cases d; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := this
        exact Orderly.map ((orderly_locking J i' e f h).mono fun _ _ u => ⟨a, u⟩)
      · exact ⟨a, i'⟩
    all_goals exact ⟨a, i'⟩
  case collect j n =>
    rcases e : s.runs j n with _ | ⟨rid, o⟩
    · exact ⟨S, i⟩
    simp only [Option.elim]
    split_ifs with f
    · rintro ⟨g, w'⟩ hr
      obtain ⟨a, b, c⟩ := ask _ w S _ hr
      have i' := i.kept b (c.still nofun)
      obtain ⟨f, rfl⟩ := f
      rcases g with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | out⟩
      case result.some =>
        obtain ⟨rid', o', y₁, -, y₃, -⟩ := i.locked j _ f
        have h := (b.shut _ _ y₃).2.trans (c.result j _ out rfl rfl)
        exact Orderly.bind (q := List.forM _ _) ((orderly_taking J i' e f h).mono fun _ _ u => ⟨a, u⟩)
      all_goals exact ⟨a, i'⟩
    · exact ⟨S, i⟩
  case cover a =>
    split_ifs
    · exact ⟨trivial, fun _ => ⟨S, i⟩⟩
    · exact ⟨S, i⟩
  case move x =>
    split_ifs with h
    · exact Orderly.map ((orderly_moving N i x h).mono fun _ _ u => ⟨S, u⟩)
    · exact ⟨S, i⟩

theorem ordered_of (h : Steady) : Ordered := by
  intro p F Y C C' E X N ν P ε J
  obtain ⟨Sound, start, hash, ask⟩ := h _ E X.profile
  intro w₀ h₀ key _ w _ υ _
  refine Orderly.bind (q := (P w).serve (beside X N key υ) ({}, w₀))
    ((Orderly.serve (Inv := fun (s : Home Y × World E) G => Sound s.2 ∧ Inv key s.1 s.2 G) ?_ (P w) ⟨(start w₀ h₀).1, ?_⟩).mono fun r G _ => ?_)
  · rintro (z | x) ⟨s, w⟩ G ⟨S, i⟩
    · exact ⟨trivial, fun _ => ⟨S, i⟩⟩
    · exact orderly_turning N J hash ask υ x S i
  · exact ⟨(start w₀ h₀).2.symm, nofun, fun _ _ _ => rfl, nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩
  · exact (Orderly.quiet (calls_via (fun z => calls_hashed z 0) _ 0) (Ends.all _) G).mono fun _ _ _ => trivial

end RobustTables.Batch.Leaves
