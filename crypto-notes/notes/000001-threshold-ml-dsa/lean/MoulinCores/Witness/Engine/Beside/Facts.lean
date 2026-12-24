import MoulinCores.Witness.Engine.Beside.Point

/-! # Facts on the programs of a batch, for any corrupt set -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open Circuits MoulinCores.Witness
open SeedEngine.Proof.Honest (paddedOf padded_eq world msgOf sums more msg_free entryAt Hits mean_meets)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {c : p.Crew} {write : ℕ → (F.setting C C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key} {k : Program} {m : ℕ} {g g₁ : F.Dg}
  {hid : (F.setting C C').Table} {w : p.Party → F.Index → Vec 6 Fq}

theorem reads_none (salt L k' x) : ((order (F := F) c k g₁ salt).program' (C := C) (C' := C') L).reads k' x = none := by
  cases k' <;> first | exact x.elim | exact ite_self _
theorem slot_core (o : F.Order) (a i) : (o.coreWire (C := C) (C' := C') a i).slot = default := by
  unfold Order.coreWire
  split_ifs
  exacts [slot_total fun w hw => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hw; rfl, rfl]
theorem mix_self {G : Setting} [G.Chosen] (t : G.Table) : t.mix t = t := by
  have pk {β : Type} (f : G.Sets → β) : pick (f G.plus) f = f := funext fun U => by unfold pick; split_ifs with e; exacts [by rw [e], rfl]
  simp only [Table.mix, pk, ite_self]
theorem at_plus (hC : C ⊆ C'.1) {j} (hj : j ∈ C) (key : Key) : (keyStore F C C' key).at (some j) = 0 := by
  funext k' l
  cases k' with
  | short n =>
    by_cases e : n.val = 16
    · rw [Store.at, keyStore, if_pos e]
      exact (Proof.fills _ _ F.short.pts _ (F.short.isSlot l.1) C'.1 _ 0).2.1 j (hC hj)
    · rw [Store.at, keyStore, if_neg e]; rfl
  | low | high => rfl
  | _ => exact l.elim
/-- A corrupt party's points of the key do not read the key. -/
theorem at_corrupt (hC : C ⊆ C'.1) {j} (hj : j ∈ C) : (keyStore F C C' key).at (some j) = (keyStore F C C' (key.1, 0)).at (some j) :=
  (at_plus hC hj _).trans (at_plus hC hj _).symm
theorem needs_isSome (bare : F.tagged = false) {o : F.Order} {L : F.Layout C C'} (k' l) (h : (o.program' L).needs k' l) :
    (keyStore F C C' key k' l).isSome := by
  cases k' with
  | short n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
  | low | high => exact absurd h.1 (by simp [bare])
  | _ => exact l.elim

variable (X c write lead back key k g w) in
/-- The batch with its secrets. -/
abbrev truePlan := plan X c k g key.2.1 (blank F C C') w write lead (back k)
theorem fits_plan (bare : F.tagged = false) (most : 0 < F.most) (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g))
    (rd : ∀ P r y, X.read P r (write r y) = some y) (bk : ReadsBack X c write lead back) : (truePlan X c write lead back key k g w).Fits X.profile := by
  refine ⟨fun ν _ => (if_pos most).trans (by rw [lay]; rfl), reads_none _ _, fun _ _ => trivial, fun k' l h => ?_, fun k' l v y h => ?_,
    fun r y _ _ _ => rd .., bk k g⟩
  · cases k' with
    | short n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | low | high => exact absurd h.1 (by simp [bare])
    | _ => exact l.elim
  · cases k' with
    | short n =>
      simp only [Honest.plan] at h
      split_ifs at h
      cases h
      exact ⟨⟨_, rfl⟩, shares_fill _ _⟩
    | low | high => cases h
    | _ => exact l.elim
theorem lasting_plan : (truePlan X c write lead back key k g w).lasting = keyStore F C C' key := by
  funext k' l; cases k' <;> rfl
theorem post_plan (n rid mc) : Post.post (plan X c k g 0 (blank F C C') 0 write lead (back k)).prog (plan X c k g 0 (blank F C C') 0 write lead (back k)).gather write n () rid mc =
    Post.post (truePlan X c write lead back key k g w).prog (truePlan X c write lead back key k g w).gather (truePlan X c write lead back key k g w).write n () rid mc :=
  congrArg (fun z => Post.post _ z write n () rid mc) (gather_congr rfl rfl rfl)
theorem hand_plan (a) : (truePlan X c write lead back key k g w).hand (pick (G := F.setting C C') a fun _ => (default, 0)) = handOf key a := by
  unfold Plan.hand handOf
  congr 1
  funext k' l
  cases k' with
  | short n => simp only [Store.at, Honest.plan]; split_ifs <;> rfl
  | low | high => rfl
  | _ => exact l.elim
theorem values_hand (P : (F.setting C C').Program) (rd : ∀ k' x, P.reads k' x = none) (a) : P.Values (handOf key a) :=
  ⟨fun k' x => ⟨zero_mem _, by rw [rd]; rfl⟩, fun k' l => by
    cases k' with
    | short n => show (if n.val = 16 then _ else _) ∈ _; split_ifs; exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
theorem untargeted (bare : F.tagged = false) {o : F.Order} {L : F.Layout C C'} (x) : (o.program' L).target x = none := by
  by_contra z
  unfold Program.target at z
  split at z
  · next e => exact not_loose bare x ⟨_, _, _, e⟩
  · exact z rfl
theorem view_plan (bare : F.tagged = false) (a) : (truePlan X c write lead back key k g w).prog.inView a = a := funext fun x => if_pos (untargeted bare x)
theorem follows_facts (bare : F.tagged = false) {t a r} (h : (truePlan X c write lead back key k g w).Follows t a r) (x) (hx : (truePlan X c write lead back key k g w).prog.round x ≤ r) :
    let u := truePlan X c write lead back key k g w
    (u.prog.Checked x ∨ (∃ j v, u.prog.role x = .input j v) → a x = u.prog.truth (u.hand t) w a x) ∧
      (u.prog.IsSum (.prog x) → ∃ m, a x = rule F C' x m) := by
  obtain ⟨d, -, h⟩ := h
  replace h := h x hx
  rw [view_plan bare] at h
  refine ⟨?_, fun ⟨_, _, _, _, _, _, e₁, e₂⟩ => ?_⟩
  · rintro ((⟨_, _, e⟩ | ⟨_, _, _, e⟩) | ⟨_, _, e⟩) <;> rw [e] at h <;> exact h
  · cases e₁; rw [e₂] at h; exact ⟨_, h.2⟩
theorem true_of_facts {o : F.Order} {L : F.Layout C C'} {h e M} (ok : F.Ok) (gd : (o.program' L).Good M X.profile) (hV : (o.program' L).Values h)
    (f : ∀ x, ((o.program' L).Checked x ∨ (∃ j v, (o.program' L).role x = .input j v) → e x = (o.program' L).truth h w e x) ∧
      ((o.program' L).IsSum (.prog x) → ∃ m, e x = rule F C' x m)) : Full (o.program' L) h w e := by
  have st (j) : (o.program' L).Stands h w e j := fun x v r => (f x).1 (.inr ⟨j, v, r⟩)
  exact ⟨⟨hV, fun x hx => (f x).1 (.inl hx), fun j _ _ => ⟨trivial, st j⟩, fun cl j φ hc => gd.meets h w e cl j φ hV hc trivial (st j) j φ hc,
    fun _ => gap_zero ok fun j _ => st j, fun r _ _ => tests_hold ok hV r (fun x _ z => (f x).1 (.inl z)) fun x _ => (f x).2⟩, st⟩
/-- The replies of honest code form a true run in which all inputs stand. -/
theorem true_of_follows (bare : F.tagged = false) (ok : F.Ok) {M} (gd : (truePlan X c write lead back key k g w).prog.Good M X.profile) {a e}
    (h : (truePlan X c write lead back key k g w).Follows (pick (G := F.setting C C') a fun _ => (default, 0)) e (truePlan X c write lead back key k g w).prog.depth) :
    Full (truePlan X c write lead back key k g w).prog (handOf key a) w e :=
  true_of_facts ok gd (values_hand _ (reads_none _ _) a) fun x => by
    have := follows_facts bare h x (Depth.unloose gd.shape (not_loose bare x))
    dsimp only at this
    rwa [hand_plan] at this
theorem not_refused (bare : F.tagged = false) (ok : F.Ok) {M} (gd : (truePlan X c write lead back key k g w).prog.Good M X.profile) (a e) :
    ¬ (truePlan X c write lead back key k g w).Refused (pick (G := F.setting C C') a fun _ => (default, 0)) e := by
  rintro (⟨r, -, -, h, bad⟩ | ⟨h, l, bad⟩)
  · refine bad (tests_hold (w := w) ok (values_hand (key := key) _ (reads_none _ _) a) r (fun x hx z => ?_) fun x hx => (follows_facts bare h x hx).2)
    have := (follows_facts bare h x hx).1 (.inl z)
    rwa [hand_plan] at this
  · rw [view_plan bare, hand_plan] at bad
    exact bad ((true_of_follows bare ok gd h).1.2.2.2.2.1 l)

variable (X c write lead back key g hid) in
/-- The term of a signer with no noise. -/
def bare (rid : F.Dg) (a₀ : F.Index) (j : p.Party) : Vec 6 Fq :=
  paddedOf (truePlan X c write lead back key .attempts g 0) hid (fun _ => g) ⟨rid, List.replicate (F.wait (order (F := F) c .attempts g fun _ => g).Fresh) (⟨0, 0, 0, 0⟩, rid)⟩ 0 j (.prog (.terms a₀))
theorem padded_terms (pad : hid.pad = 0) {a₀ : F.Index} (ha : a₀.val = 0) {j} (hj : j ∈ p.signers c) (ν a) (v : (F.setting C C').View)
    (hv : v.len + 1 = (order (F := F) c .attempts g fun _ => g).sends) :
    paddedOf (truePlan X c write lead back key .attempts g w) hid ν v a j (.prog (.terms a₀)) = bare X c write lead back key g hid v.rid a₀ j + w j a₀ := by
  let o := order (F := F) c .attempts g fun _ => g
  have has : o.Has .attempts a₀ := ⟨rfl, by simp [o, Honest.order, ha]⟩
  have ro := role_terms (L := X.layout o) has
  have one (w ν' a) (v' : (F.setting C C').View) (hv : v'.len + 1 = o.sends) (e : v'.rid = v.rid) :
      paddedOf (truePlan X c write lead back key .attempts g w) hid ν' v' a j (.prog (.terms a₀)) =
      (o.program' (X.layout o)).term (some j) (world (truePlan X c write lead back key .attempts g 0) hid ν v j) [] (.prog (.terms a₀)) +
        o.ownTerm a₀ j ((o.program' (X.layout o)).own j (world (truePlan X c write lead back key .attempts g 0) hid ν v j).toHand (w j)) := by
    have hw : world (truePlan X c write lead back key .attempts g w) hid ν' v' j = world (truePlan X c write lead back key .attempts g 0) hid ν v j := by
      simp only [world, Live.world, Plan.live, e]; rfl
    have wh : (o.program' (X.layout o)).when (.prog (.terms a₀)) = v'.len + 1 := by
      simp only [Program.when, ro, hv]; exact round_uses (x := .terms a₀) has
    have se : j ∈ (o.program' (X.layout o)).senders (.prog (.terms a₀)) := by simp only [Program.senders, ro]; exact hj
    rw [padded_eq]
    refine (if_pos ⟨wh, se⟩).trans ?_
    rw [hw]
    refine congrArg₂ (· + ·) ((congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)) (privately_terms has ..)
    · show (o.program' (X.layout o)).term _ _ _ _ = _
      simp only [Program.term, ro, Program.linear, List.map_map]
      refine congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_))
      have d : Deaf ((o.coreWire (C := C) (C' := C') a₀ i).map fun _ => Order.place i) := fun e => by
        simp only [Wire.map, (all_coreWire (o := o) deaf_closed (fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩) a₀ i
          (fun z => (z ⟨has, rfl⟩).elim)).1 e, implies_true, and_self]
      simp only [Function.comp, d.wire _ _ _ (Program.before _ _ _)]
    · refine (if_neg (by rintro ⟨_, ⟨⟩⟩)).trans (sum_eq_zero fun l _ => ?_)
      rw [Proof.Honest.tab_pad]
      simp [Table.mix, pad, Honest.plan, blank, SeedEngine.signed]
  rw [one w ν a v hv rfl, bare, one 0 _ 0 ⟨v.rid, List.replicate _ _⟩ (congrArg (· + 1) List.length_replicate) rfl, ownTerm_own, ownTerm_own, Pi.zero_apply, Pi.zero_apply, zero_add]
  exact (add_left_comm ..).trans (add_comm ..)

/-- Names by programs, a chain that keeps its digest, and coins off the nodes. -/
theorem exists_mail (J : Joined X m) (hm : 16 ≤ m) (most : 0 < F.most) (g : Fin 3 ↪ F.Dg) (a : Program → F.Sources × F.Values) :
    ∃ (hash : (z : (F.setting C C').Hash) → Hash.Ans _ z) (hid : (F.setting C C').Table) (num : Program → Fin 3),
      num .kits = 0 ∧ num .nonces = 1 ∧ num .attempts = 2 ∧ (∀ k g' salt, hash (.name (.inl (order c k g' salt))) = g (num k)) ∧
      (∀ k, hid.src (g (num k)) C' = a k) ∧ hid.pad = 0 ∧ (∀ r d e, (hash (.chain r d e)).1 = d) ∧
      ∀ k, Misses X c hash k (g 1) (g (num k)) := by
  have fair (k) : ((order c k (g 1) fun _ => g 1).program' (X.layout (order c k (g 1) fun _ => g 1))).Fair :=
    (J.rules (order c k (g 1) fun _ => g 1) most).2.2.2.2.2.2.2.2.2.2
  have off (r : (F.setting C C').Rg) : ∃ x : ((F.setting C C').ring r).Λ, ¬ Meets ((F.setting C C').ring r).node x := by
    by_contra! all
    have := mean_meets (fair .kits) 0 r
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have k : (16 : ENNReal) ≤ residues ((F.setting C C').ring r).Λ := by exact_mod_cast hm.trans (J.fields.2 r)
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (k r) : ∃ u, (X.layout (order c k (g 1) fun _ => g 1)).coins r u = fun r => (0, x r) := by
    have all : (fun r => (0, x r)) ∈ (unif (F.setting C C').Coins).support := PMF.mem_support_uniformOfFintype _
    rw [← (fair k).1 r] at all
    exact ((PMF.mem_support_map_iff ..).1 all).imp fun _ h => h.2
  choose u hu using onto
  let num : Program → Fin 3 | .kits => 0 | .nonces => 1 | .attempts => 2
  have inj : Injective (g ∘ num) := g.injective.comp fun k k' h => by cases k <;> cases k' <;> first | rfl | cases h
  exact ⟨fun | .name (.inl o) => g (num o.program) | .chain r d _ => (d, u (extend (g ∘ num) id (fun _ => .kits) d) r) | z => (Setting.Hash.law _ z).support_nonempty.some,
    { blank F C C' with src d _ := extend (g ∘ num) a (fun _ => a .kits) d }, num, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun k => inj.extend_apply a (fun _ => a .kits) k, rfl, fun _ _ _ => rfl, fun k r _ ⟨i, _, _, _, z⟩ => hx i (by
      dsimp only at z
      rwa [show extend (g ∘ num) id (fun _ => Program.kits) (g (num k)) = k from inj.extend_apply id _ k, hu] at z)⟩

end MoulinCores.Run.Mixed
