import SeedEngine.Proof.Game.SwapKeeps
/-! Calls of honest parties. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {s : Vault G}

theorem Inv.tablesAt (hs : Inv X M s) (ω : Omega G) : Tables (plug s ω).F :=
  ⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩

theorem put_mem {t : G.Store} (ht : ∀ k l y, t k l = some y → y.1 ∈ (G.kind k).W) (k l v y) :
    ∀ k' l' y', t.put k l v y k' l' = some y' → y'.1 ∈ (G.kind k').W := by
  intro k' l' y' h
  unfold Store.put at h
  split_ifs at h with c
  · by_cases e : k' = k
    · subst e
      rw [update_self] at h
      by_cases e' : l' = l
      · subst e'
        rw [update_self] at h
        cases h; exact c.2.1
      · rw [update_of_ne e'] at h; exact ht _ _ _ h
    · rw [update_of_ne e] at h; exact ht _ _ _ h
  · exact ht _ _ _ h

theorem step_store (k l v y) : Step X M (.inl (.inl (.store k l v y))) :=
  step_user _ (fun _ h => nomatch h) fun _ hs _ _ _ _ => ⟨rfl,
    Follows.of_records hs ⟨hs.tables.salt, put_mem hs.tables.store k l v y, hs.tables.made, hs.tables.went⟩ (fun _ => rfl) rfl⟩

theorem step_give (i n y) : Step X M (.inl (.inl (.give i n y))) :=
  step_user _ (fun _ h => nomatch h) fun _ hs _ _ _ _ => ⟨rfl,
    Follows.of_records hs ⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩ (fun _ => rfl) rfl⟩

theorem step_result (i n) : Step X M (.inl (.inl (.result i n))) :=
  step_user _ (fun _ h => nomatch h) fun _ hs ω _ _ _ => ⟨rfl, Follows.of_records hs (hs.tablesAt ω) (fun _ => rfl) rfl⟩

theorem step_peek (hX : X.Ok M) (i n late) : Step X M (.inl (.inl (.peek i n late))) := by
  refine step_user _ (fun _ h => nomatch h) fun s hs ω ω' hl hr =>
    ⟨?_, Follows.of_records hs (hs.tablesAt ω) (fun _ => rfl) rfl⟩
  simp only [user, map_pure, blank]
  refine congrArg pure (Prod.ext ?_ rfl)
  show (s.F.went i n).bind _ = (s.F.went i n).bind _
  cases e : s.F.went i n with
  | none => rfl
  | some y =>
    obtain ⟨B, hB, hP⟩ := hs.tables.went i n y e
    have k := hs.kept _ _ hB
    simp only [Option.bind_some]
    cases late with
    | false =>
      simp only [Bool.false_eq_true, if_false, ← hP]
      exact congrArg some (((k.good hX).unread.1 _ _ (k.values _) (k.alike (hl _ _ hB).1 (hr _ _ hB).1)).2.2.2.2 i)
    | true =>
      simp only [if_true]
      by_cases c : ∃ B, s.F.records y.2 = some B ∧ B.first.isSome
      · rw [if_pos (by exact c), if_pos (by exact c), ← hP]
        obtain ⟨B', hB', f⟩ := c
        obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
        exact congrArg some (k.late f ω ω' hl hr i)
      · rw [if_neg (by exact c), if_neg (by exact c)]

theorem step_draw (i) : Step X M (.inl (.inl (.draw i))) := by
  rintro ⟨s, T⟩ hs hl hr
  refine Linked.static hl hr fun ω ω' _ _ _ => ?_
  by_cases c : i ∉ G.corrupt ∧ s.F.known.isSome
  · have e (mode ω) : pubHost X M mode ω (.inl (.inl (.draw i))) (s, T) = (tape' X (.salt (s.F.store.at none)) T).map fun r =>
        (some r.1, plug { s with F := { s.F with
          count := update s.F.count i (s.F.count i + 1), salt := update s.F.salt i (some r.1)
          stood := update s.F.stood i s.F.store } } blankΩ, r.2) := by
      simp only [pubHost, vault₀]
      rw [if_pos (by exact c), lawWith_map, lawWith_call, PMF.map_comp]
      rfl
    rw [e, e]
    refine ⟨rfl, fun r h => ?_⟩
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine Follows.keeps hs (Follows.of_records hs ⟨fun j hj => ?_, hs.tables.store, hs.tables.made, hs.tables.went⟩
      (fun _ => rfl) rfl)
    by_cases k : j = i
    · exact k ▸ c
    · exact hs.tables.salt j (by simpa [update_of_ne k] using hj)
  · have e (mode ω) : pubHost X M mode ω (.inl (.inl (.draw i))) (s, T) = .pure (none, plug { s with F := s.F } blankΩ, T) := by
      simp only [pubHost, vault₀]
      rw [if_neg (by exact c), lawWith_pure, PMF.pure_map]
      rfl
    rw [e, e]
    refine ⟨rfl, fun r h => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact Follows.keeps hs (Follows.of_records hs hs.tables (fun _ => rfl) rfl)

/-- The state after a call of an honest party. -/
def after (M : G.Program → G.Matching) (s : Vault G) (F : G.Func) : Vault G :=
  { s with F := F, pin := fun rid => (s.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid)) }

theorem after_eq (hs : Inv X M s) {F : G.Func} (h : Follows M s F) (ω : Omega G) :
    plug (after M (plug s ω) F) blankΩ = plug { s with F := F } blankΩ := by
  have e : (fun rid => (s.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid))) = s.pin := by
    funext rid
    cases k : s.F.records rid with
    | none => rw [h.empty rid k, (hs.empty rid k).1]; rfl
    | some B =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs.kept rid B k).pin
      rw [ha]; rfl
  show plug { s with F := F, pin := fun rid => (s.pin rid).or _ } blankΩ = _
  rw [e]

/-- An answer with no draw that shows nothing new. -/
theorem link_pure {A : Type} (hs : Inv X M s) (hl : ∃ ω, Left M (plug s ω)) (hr : ∃ ω, Right M (plug s ω)) (T T' : Tape G)
    (ok : Omega G → Prop) (o : Omega G → A × G.Func) (h : ∀ ω ω', blank (o ω) = blank (o ω') ∧ Follows M s (o ω).2) :
    Link X M (s, T) ok (fun ω => .pure ((o ω).1, plug (after M (plug s ω) (o ω).2) blankΩ, T'))
      fun ω => .pure ((o ω).1, plug (after M (plug s ω) (o ω).2) blankΩ, T') := by
  refine Linked.static hl hr fun ω ω' _ _ _ => ⟨?_, fun r k => ?_⟩
  · rw [after_eq hs (h ω ω').2, after_eq hs (h ω' ω).2]
    exact congrArg (fun b : A × G.Func => PMF.pure (b.1, ({ s with F := b.2, side := blankΩ.2 } : Vault G), T')) (h ω ω').1
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 k
    rw [after_eq hs (h ω ω').2]
    exact Follows.keeps hs (h ω ω').2

/-- The record of a new name. -/
def fresh (F : G.Func) (x : G.Name) (y : G.Request) : G.Record :=
  ⟨x, y, fun k c => ((y.prog.reads k c).bind fun _ => ((F.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    F.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩

/-- The functionality after `i` has joined the record `B`. -/
def joins (F : G.Func) (i : G.H) (priv : G.Priv) (rid : G.Dg) (B : G.Record) : G.Func :=
  { F with
    salt := update F.salt i none
    records := update F.records rid (some { B with priv := update B.priv i (some priv) })
    stand := put F.stand i (F.count i) (.joined rid) }

/-- The result of a start, given the digest of the name. -/
def started (F : G.Func) (i : G.H) (x : G.Name) (y : G.Request) (priv : G.Priv) (rid : G.Dg) : Option (G.Dg × ℕ) × G.Func :=
  if ((F.records rid).getD (fresh F x y)).x = x ∧ ((F.records rid).getD (fresh F x y)).priv i = none then
    (some (rid, F.count i), joins F i priv rid ((F.records rid).getD (fresh F x y)))
  else (none, { F with salt := update F.salt i none })

theorem pub_user (c : G.User) (hc : ∀ i, c ≠ .draw i) (mode : Bool) (ω : Omega G) (T : Tape G) :
    pubHost X M mode ω (.inl (.inl c)) (s, T) = (lawWith (tape' X) (lift (user X c (plug s ω).F)) T).map fun r =>
      (r.1.1, plug (after M (plug s ω) r.1.2) blankΩ, r.2) := by
  cases c with
  | draw i => exact absurd rfl (hc i)
  | _ => simp only [pubHost, vault₀]; rw [lawWith_map, PMF.map_comp]; rfl

theorem salt_less {F : G.Func} (i j : G.H) (h : (update F.salt i none j).isSome) : (F.salt j).isSome := by
  by_cases k : j = i
  · subst k; simp at h
  · rwa [update_of_ne k] at h

theorem fresh_values {F : G.Func} (hF : Tables F) (x : G.Name) (y : G.Request) (t) : y.prog.Values ((fresh F x y).hand t) := by
  refine ⟨fun k c => ⟨?_, rfl⟩, fun k l => ?_⟩
  · show (((y.prog.reads k c).bind fun _ => ((F.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0) ∈ _
    cases y.prog.reads k c with
    | none => exact zero_mem _
    | some a =>
      cases e : F.made (y.source k c).1 with
      | none => exact zero_mem _
      | some o =>
        cases e' : o k (y.source k c).2 with
        | none => simp only [Option.bind_some, e']; exact zero_mem _
        | some u => simp only [Option.bind_some, e']; exact hF.made _ _ _ _ _ e e'
  · show F.store.at none k l ∈ _
    unfold Store.at
    cases e : F.store k l with
    | none => exact zero_mem _
    | some u => exact hF.store _ _ _ e

/-- The hidden stream of the program under one name. -/
def hidLens (rid : G.Dg) : Lens (Omega G) G.Stream where
  get ω := ω.1 rid
  set ω a := (update ω.1 rid a, ω.2)
  get_set ω a := update_self rid a ω.1
  set_get ω := by simp
  set_set ω a b := by simp

theorem streams_set {k} (hk : s.F.known = some k) {rid rid' : G.Dg} (h : rid' ≠ rid) (ω : Omega G) (a : G.Stream)
    {P : G.Program} : (plug s ((hidLens rid).set ω a)).F.streams P rid' = (plug s ω).F.streams P rid' := by
  rw [plug_streams hk, plug_streams hk]
  show pick (update ω.1 rid a rid') _ = _
  rw [update_of_ne h]

section New
variable {rid : G.Dg} {i : G.H} {x : G.Name} {y : G.Request} {priv : G.Priv}

/-- The public state after the first start on a name, with the pin `ρ`. -/
def pinned (s : Vault G) (i : G.H) (x : G.Name) (y : G.Request) (priv : G.Priv) (rid : G.Dg) (ρ : G.Rest) : Vault G :=
  plug { s with F := joins s.F i priv rid (fresh s.F x y), pin := update s.pin rid (some ρ) } blankΩ

variable (s i x y priv) in
theorem records_self (ρ : G.Rest) : (pinned s i x y priv rid ρ).F.records rid =
    some { fresh s.F x y with priv := update (fresh s.F x y).priv i (some priv) } := update_self rid _ s.F.records
variable (s i x y priv) in
theorem records_ne {r : G.Dg} (h : r ≠ rid) (ρ : G.Rest) : (pinned s i x y priv rid ρ).F.records r = s.F.records r :=
  update_of_ne h _ s.F.records
variable (s i x y priv) in
theorem pin_self (ρ : G.Rest) : (pinned s i x y priv rid ρ).pin rid = some ρ := update_self rid _ s.pin
variable (s i x y priv) in
theorem pin_ne {r : G.Dg} (h : r ≠ rid) (ρ : G.Rest) : (pinned s i x y priv rid ρ).pin r = s.pin r := update_of_ne h _ s.pin

theorem left_pinned (hs : Inv X M s) (h : s.F.records rid = none) (ρ : G.Rest) (ω : Omega G) :
    Left M (plug (pinned s i x y priv rid ρ) ω) ↔ Left M (plug s ω) ∧ (M y.prog).rest ((plug s ω).F.streams y.prog rid) = ρ := by
  obtain ⟨-, h2, -, h4⟩ := hs.empty rid h
  refine ⟨fun k => ⟨fun r B hB => ?_, ?_⟩, fun ⟨k, e⟩ r B hB => ?_⟩
  · have ne : r ≠ rid := fun e => by rw [e] at hB; exact nomatch h.symm.trans hB
    have := k r B ((records_ne s i x y priv ne ρ).trans hB)
    exact ⟨this.1.trans (pin_ne s i x y priv ne ρ), this.2⟩
  · exact Option.some.inj ((k rid _ (records_self s i x y priv ρ)).1.trans (pin_self s i x y priv ρ))
  · by_cases ne : r = rid
    · subst ne
      obtain rfl := Option.some.inj ((records_self s i x y priv ρ).symm.trans hB)
      exact ⟨(congrArg some e).trans (pin_self s i x y priv ρ).symm, fun y l _ a => (nomatch (h2 y).symm.trans a),
        fun a b => nomatch h4.symm.trans b⟩
    · have := k r B ((records_ne s i x y priv ne ρ).symm.trans hB)
      exact ⟨this.1.trans (pin_ne s i x y priv ne ρ).symm, this.2⟩

theorem right_pinned (hs : Inv X M s) (h : s.F.records rid = none) (ρ : G.Rest) (ω : Omega G) :
    Right M (plug (pinned s i x y priv rid ρ) ω) ↔ Right M (plug s ω) ∧ (M y.prog).rest ((plug s ω).F.streams y.prog rid) = ρ := by
  obtain ⟨-, -, h3, -⟩ := hs.empty rid h
  refine ⟨fun k => ⟨fun r B hB => ?_, ?_⟩, fun ⟨k, e⟩ r B hB => ?_⟩
  · have ne : r ≠ rid := fun e => by rw [e] at hB; exact nomatch h.symm.trans hB
    have := k r B ((records_ne s i x y priv ne ρ).trans hB)
    exact ⟨this.1.trans (pin_ne s i x y priv ne ρ), this.2⟩
  · exact Option.some.inj ((k rid _ (records_self s i x y priv ρ)).1.trans (pin_self s i x y priv ρ))
  · by_cases ne : r = rid
    · subst ne
      obtain rfl := Option.some.inj ((records_self s i x y priv ρ).symm.trans hB)
      exact ⟨(congrArg some e).trans (pin_self s i x y priv ρ).symm, fun p _ _ a => absurd a (h3 p)⟩
    · have := k r B ((records_ne s i x y priv ne ρ).symm.trans hB)
      exact ⟨this.1.trans (pin_ne s i x y priv ne ρ).symm, this.2⟩

theorem inv_pinned (hs : Inv X M s) (h : s.F.records rid = none) (hk : s.F.known.isSome) (hy : X.parse x = some y)
    (ρ : G.Rest) : Inv X M (pinned s i x y priv rid ρ) := by
  obtain ⟨-, h2, h3, h4⟩ := hs.empty rid h
  refine ⟨⟨fun j hj => hs.tables.salt j (salt_less i j hj), hs.tables.store, hs.tables.made, fun j n u hu => ?_⟩,
    fun r hr => ?_, fun r B hB => ?_⟩
  · obtain ⟨B, hB, e⟩ := hs.tables.went j n u hu
    have ne : u.2 ≠ rid := fun e => by rw [e] at hB; exact nomatch h.symm.trans hB
    exact ⟨B, (records_ne s i x y priv ne ρ).trans hB, e⟩
  · have ne : r ≠ rid := fun e => by subst e; exact nomatch (records_self s i x y priv ρ).symm.trans hr
    have := hs.empty r ((records_ne s i x y priv ne ρ).symm.trans hr)
    exact ⟨(pin_ne s i x y priv ne ρ).trans this.1, this.2⟩
  · by_cases ne : r = rid
    · subst ne
      obtain rfl := Option.some.inj ((records_self s i x y priv ρ).symm.trans hB)
      refine ⟨hk, hy, fresh_values hs.tables x y, ?_, fun _ a => (nomatch a), fun a => a.elim,
        fun y l a => (nomatch (h2 y).symm.trans a), fun p a => absurd a (h3 p), fun a => ?_, fun a => nomatch a⟩
      · rw [pin_self]; rfl
      · change (s.opened r).isSome at a
        rw [h4] at a; exact nomatch a
    · have k := hs.kept r B ((records_ne s i x y priv ne ρ).symm.trans hB)
      refine ⟨k.known, k.parse, k.values, ?_, k.own, k.spoiled, k.log, k.asked, k.opened, fun a ω ω' b c j => ?_⟩
      · rw [pin_ne s i x y priv ne]; exact k.pin
      · exact k.late a ω ω' ((left_pinned hs h ρ ω).1 b).1 ((right_pinned hs h ρ ω').1 c).1 j

theorem after_new (hs : Inv X M s) (h : s.F.records rid = none) (ω : Omega G) :
    plug (after M (plug s ω) (joins (plug s ω).F i priv rid (fresh s.F x y))) blankΩ =
      pinned s i x y priv rid ((M y.prog).rest ((plug s ω).F.streams y.prog rid)) := by
  have e : (after M (plug s ω) (joins (plug s ω).F i priv rid (fresh s.F x y))).pin =
      update s.pin rid (some ((M y.prog).rest ((plug s ω).F.streams y.prog rid))) := by
    funext r
    show (s.pin r).or ((update s.F.records rid _ r).map _) = _
    by_cases ne : r = rid
    · subst ne
      rw [update_self, update_self, (hs.empty r h).1]; rfl
    · rw [update_of_ne ne, update_of_ne ne]
      cases k : s.F.records r with
      | none => rw [(hs.empty r k).1]; rfl
      | some B =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs.kept r B k).pin
        rw [ha]; rfl
  unfold pinned
  rw [← e]; rfl

theorem link_new {A : Type} (a : A) (hs : Inv X M s) (hl : ∃ ω, Left M (plug s ω)) (hr : ∃ ω, Right M (plug s ω))
    (h : s.F.records rid = none) (hk : s.F.known.isSome) (hy : X.parse x = some y) (T T' : Tape G) (ok : Omega G → Prop) :
    Link X M (s, T) ok (fun ω => .pure (a, pinned s i x y priv rid ((M y.prog).rest ((plug s ω).F.streams y.prog rid)), T'))
      fun ω => .pure (a, pinned s i x y priv rid ((M y.prog).rest ((plug s ω).F.streams y.prog rid)), T') := by
  obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 hk
  have law {L : Omega G → Prop} (ne : ∃ ω, L ω) (keeps : ∀ ω a, L ω → L ((hidLens rid).set ω a)) :
      (among L).map (fun ω => (M y.prog).rest ((plug s ω).F.streams y.prog rid)) =
        (unif G.Stream).map fun a => (M y.prog).rest (pick a (k y.prog rid)) := by
    rw [← (hidLens rid).law ne keeps, PMF.map_comp]
    congr 1; funext ω
    rw [plug_streams hk']; rfl
  have ne {r B} (hB : s.F.records r = some B) : r ≠ rid := fun e => by rw [e] at hB; exact nomatch h.symm.trans hB
  refine Linked.draws hl hr (Draws.shows hl _ (law hl fun ω a c r B hB => ?_)) (Draws.shows hr _ (law hr fun ω a c r B hB => ?_))
    (fun ρ => .pure (a, pinned s i x y priv rid ρ, T')) (fun ω _ _ => by rw [PMF.pure_bind]) (fun ω _ => by rw [PMF.pure_bind])
    fun ρ _ r k => ?_
  · have := c r B hB
    unfold Vault.world at this ⊢
    rw [streams_set hk' (ne hB)]
    exact this
  · have := c r B hB
    rw [streams_set hk' (ne hB)]
    exact this
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 k
    exact ⟨inv_pinned hs h hk hy ρ, funext fun ω => propext (left_pinned hs h ρ ω), funext fun ω => propext (right_pinned hs h ρ ω)⟩
end New

theorem step_start (i x priv) : Step X M (.inl (.inl (.start i x priv))) := by
  rintro ⟨s, T⟩ hs hl hr
  have still : Link X M (s, T) (fun ω => Fair M (plug s ω) (.inl (.inl (.start i x priv))))
      (fun ω => .pure ((none : Option (G.Dg × ℕ)), plug (after M (plug s ω) (plug s ω).F) blankΩ, T))
      fun ω => .pure ((none : Option (G.Dg × ℕ)), plug (after M (plug s ω) (plug s ω).F) blankΩ, T) :=
    link_pure hs hl hr T T _ (fun ω => (none, (plug s ω).F)) fun ω _ =>
      ⟨rfl, Follows.of_records hs (hs.tablesAt ω) (fun _ => rfl) rfl⟩
  simp only [pub_user (.start i x priv) fun _ h => nomatch h]
  cases hy : X.parse x with
  | none =>
    simp only [user, hy, lift, via_pure, lawWith_pure, PMF.pure_map]
    exact still
  | some y =>
    by_cases c : y.Fits i (s.F.salt i) priv
        (fun g k o => if s.F.holds i g then ((s.F.made g).bind (· k o)).bind (·.1) else none) (s.F.stood i)
    · have hi := hs.tables.salt i (by rw [c.2.1]; rfl)
      have e (ω : Omega G) : ((lawWith (tape' X) (lift (user X (.start i x priv) (plug s ω).F)) T).map fun r =>
          (r.1.1, plug (after M (plug s ω) r.1.2) blankΩ, r.2)) = (tape' X (.hash (.name x)) T).bind fun t =>
            .pure ((started (plug s ω).F i x y priv t.1).1,
              plug (after M (plug s ω) (started (plug s ω).F i x y priv t.1).2) blankΩ, t.2) := by
        have : user X (.start i x priv) (plug s ω).F =
            call (Hash.name x) >>= fun rid => pure (started (plug s ω).F i x y priv rid) := by
          simp only [user, hy]
          rw [if_pos (by exact c)]
          rfl
        rw [this]
        show PMF.map _ ((tape' X (.hash (.name x)) T).bind fun t => .pure (started (plug s ω).F i x y priv t.1, t.2)) = _
        rw [PMF.map_bind]
        simp only [PMF.pure_map]
      refine Linked.bind hl hr (tape' X (.hash (.name x)) T) (fun ω _ _ => e ω) (fun ω _ => e ω) fun t _ => ?_
      cases hB : s.F.records t.1 with
      | none =>
        have e' (ω : Omega G) : started (plug s ω).F i x y priv t.1 =
            (some (t.1, s.F.count i), joins (plug s ω).F i priv t.1 (fresh s.F x y)) := by
          unfold started
          rw [show (plug s ω).F.records t.1 = none from hB]
          exact if_pos ⟨rfl, rfl⟩
        simp only [e', after_new hs hB]
        exact link_new _ hs hl hr hB hi.2 hy T t.2 _
      | some B =>
        have k := hs.kept _ _ hB
        refine link_pure hs hl hr T t.2 _ (fun ω => started (plug s ω).F i x y priv t.1) fun ω ω' => ?_
        unfold started
        rw [show (plug s ω).F.records t.1 = some B from hB, show (plug s ω').F.records t.1 = some B from hB]
        simp only [Option.getD_some]
        split_ifs with d
        · refine ⟨rfl, Follows.of_note (B' := { B with priv := update B.priv i (some priv) }) hs
            (Tables.of_note (B' := { B with priv := update B.priv i (some priv) }) (hs.tablesAt ω) hB rfl rfl (salt_less i) rfl rfl rfl hs.tables.made)
            rfl hB rfl ⟨rfl, rfl, rfl, rfl, fun j => ?_, le_rfl, fun _ _ => rfl, k.own, id, k.spoiled, k.late⟩⟩
          have hq : B.req = y := Option.some.inj (k.parse.symm.trans (d.1 ▸ hy))
          have := j i (hq ▸ c.1) hi.1
          rw [d.2] at this
          exact nomatch this
        · exact ⟨rfl, Follows.of_records hs ⟨fun j hj => hs.tables.salt j (salt_less i j hj), hs.tables.store, hs.tables.made,
            hs.tables.went⟩ (fun _ => rfl) rfl⟩
    · have e (ω : Omega G) : user X (.start i x priv) (plug s ω).F = pure (none, (plug s ω).F) := by
        simp only [user, hy]
        rw [if_neg (by exact c)]
      simp only [e, lift, via_pure, lawWith_pure, PMF.pure_map]
      exact still

theorem step_usr (ok : G.Ok) (hX : X.Ok M) (c : G.User) : Step X M (.inl (.inl c)) := by
  cases c with
  | store k l v y => exact step_store k l v y
  | draw i => exact step_draw i
  | start i x priv => exact step_start i x priv
  | give i n y => exact step_give i n y
  | result i n => exact step_result i n
  | peek i n late => exact step_peek hX i n late

end SeedEngine.Proof.Game.Swap
