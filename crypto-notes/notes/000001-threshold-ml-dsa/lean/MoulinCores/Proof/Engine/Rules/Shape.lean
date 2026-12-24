import MoulinCores.Proof.Engine.Wired
import MoulinCores.Proof.Circuits.Bits
import MoulinCores.Proof.Lift.Basics

/-! # The three programs have their shape, honest dealers meet their claims, and gaps are known -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

section Placed
variable {b : Prop}
theorem placed_family' (s : F.Position) (k : Kind p.Party F.Position) (S : Sets p.Party p.f → Prop) (g : F.Sources → k.W) :
    (o.program' L).Placed b (Wire.family (G := F.setting C C') s S fun t => g t.1) := placed_family _ _ _ _
theorem placed_held' {s} (x owner) : (o.program' L).Placed b (held s x owner) := placed_held _ _ _ _ _
theorem address_some {a i} (hx : o.Has .attempts a) (hn : ¬ o.New a (p.slot i)) (part) :
    ∃ y, o.address (C := C) (C' := C') a i part = some y ∧ y.slot = if part.isSome then o.bitSlot a i else default := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun z => hn ⟨hx, z⟩
  exact ⟨_, by rw [address, if_pos hx, hy]; rfl, rfl⟩
theorem placed_coreWire {a} (hx : o.Has .attempts a) (i) : In (G := F.setting C C') default ((o.program' L).Placed b) (o.coreWire a i) :=
  all_coreWire (closed_placed _ b) placed_family' a i fun hn => let ⟨_, e, s⟩ := address_some hx hn none; placed_carry _ e s
theorem placed_makeWire (a : F.Index) (g v) : In (G := F.setting C C') (F.groupSlot a g) ((o.program' L).Placed b) (o.makeWire a g v) :=
  all_makeWire (T := (o.program' L).Placed b) a g v (fun _ _ => placed_held' _ _) fun _ _ => placed_held' _ _
theorem placed_carryWire {a} (hx : o.Has .attempts a) (i v) :
    In (G := F.setting C C') (o.bitSlot a i) ((o.program' L).Placed b) (o.carryWire a i v) :=
  all_carryWire (closed_placed _ b) placed_family' a i v (fun _ v => placed_makeWire _ _ v)
    (fun hn n => let ⟨_, e, s⟩ := address_some hx hn (some n); placed_carry _ e s) fun _ _ => placed_held' _ _
theorem placed_addWire (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) ((o.program' L).Placed b) (addWire a v) :=
  all_addWire (closed_placed _ b) placed_family' a v (fun _ => placed_held' _ _) fun _ _ => placed_held' _ _
end Placed
/-- The wires of a kept or open place are placed, and lie in the slot of the place. -/
theorem form_in {x S φ} (h : (o.program' L).role x = .kept S φ ∨ ∃ how, (o.program' L).role x = .opened S φ how) :
    φ.All (In (G := F.setting C C') (o.slot x) ((o.program' L).Placed ((o.program' L).Sealed ∧ ¬ (o.program' L).Opens x .fixed))) := by
  have hx : Uses o x := uses_of_role (L := L) fun z => by rcases h with h | ⟨_, h⟩ <;> cases z.symm.trans h
  have cl {b} := closed_placed (o.program' L) b
  cases x with
  | input c i => rw [role_input hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | terms a => rw [role_terms hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | void a j => rw [role_void hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | tagLow a j => rw [role_tagLow hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | tagTop a j => rw [role_tagTop hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | make a g x =>
    rw [role_make hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_makeWire a g v
  | carry a i x =>
    rw [role_carry hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_carryWire hx i v
  | gate a i x =>
    rw [role_gate hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => all_gateWire placed_family' a i v fun _ _ => placed_held' _ _
  | square a i b => rw [role_square hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw placed_family' _ _ _)
  | sign a i => rw [role_sign hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw placed_family' _ _ _)
  | lifted a i b =>
    have φ := (cl (b := (o.program' L).Sealed ∧ ¬ (o.program' L).Opens (.lifted a i b) .fixed)).quad (φ := F.nonce.out b) (π := fun _ => ())
      (fun _ => rfl) (Quad.reads_all _) fun v _ => all_gateWire placed_family' a i v fun _ _ => placed_held' _ _
    rw [role_lifted hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact ⟨φ.1, fun w hw => (List.mem_cons.1 hw).elim (· ▸ all_draw placed_family' _ _ _) (φ.2 w)⟩
  | cover a c =>
    rw [role_cover hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_coverForm cl placed_family' a c (fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) fun _ =>
      placed_last _ ⟨sealed, fun z => nomatch (opens_fixed.1 z).2⟩ ⟨hx.1, rfl⟩
  | toss a x =>
    rw [role_toss hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => all_tossWire placed_family' a v fun _ _ => placed_held' _ _
  | root a b => rw [role_root hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw placed_family' _ _ _)
  | difference a =>
    rw [role_difference hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_differenceForm cl placed_family' a fun _ _ => rfl
  | add a x =>
    rw [role_add hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_addWire a v
theorem packs_of {x b} (hc : (o.program' L).Checked x) (hr : (o.program' L).round x = (o.program' L).when (.bundle b)) :
    (o.program' L).Packs x b := by
  unfold Program.Packs
  rcases hc with ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩
  · have := all_right (form_in (.inl e)); rw [e]; exact ⟨hr, this⟩
  · have := all_right (form_in (.inr ⟨how, e⟩)); rw [e]; exact ⟨hr, this⟩
theorem checks_bit : (o.program' L).Checks .bit := ⟨.two, rfl⟩
theorem checks_short (h : L.Has (.more false)) (n) : (o.program' L).Checks (.short n) := ⟨.more false, congrArg Option.isSome (if_pos h)⟩
theorem checks_long (h : L.Has (.more true)) (n) : (o.program' L).Checks (.long n) := ⟨.more true, congrArg Option.isSome (if_pos h)⟩

variable (hF : F.Ok)
include hF
theorem round_mem' {x} (hx : Uses o x) : 1 ≤ o.round x ∧ o.round x ≤ o.depth := by
  have c := hF.circuits
  unfold Order.depth
  cases x with
  | input c _ => have := make_le_ready hx; rw [hx.1.1]; simp only [Order.round]; omega
  | make _ _ x => have := c.1.layered.1 x; have := make_le_ready hx; rw [hx.1.1]; simp only [Order.round]; omega
  | terms => have := sends_pos (o := o); have := sends_le_ready (o := o); rw [hx.1]; simp only [Order.round]; omega
  | void => have := sends_pos (o := o); have := sends_le_ready (o := o); rw [hx.1.1]; simp only [Order.round]; omega
  | carry _ _ x => have := c.1.layered.2 x; rw [hx.1]; simp only [Order.round]; omega
  | gate _ _ x => have := c.2.1.1 x; rw [hx.1]; simp only [Order.round]; omega
  | toss _ x => have := c.2.2.1 x; rw [hx.1]; simp only [Order.round]; omega
  | add _ x => have := c.2.2.2.1 x; rw [hx.1]; simp only [Order.round]; omega
  | square | sign | lifted | cover | root | difference => rw [hx.1]; simp only [Order.round]; omega
  | tagLow | tagTop => exact ⟨Nat.succ_pos _, tag_le_depth hx⟩
theorem fitted (hp : p.Ok)
    (panel : ∀ x S φ, ((o.program' L).role x = .kept S φ ∨ (∃ how, (o.program' L).role x = .opened S φ how) ∨ ∃ v, (o.program' L).role x = .loose S φ v) →
      (o.program' L).Panel S φ) (short : o.program = .nonces → L.Has (.more false)) (long : o.program = .kits → L.Has (.more true)) (x) :
    (o.program' L).Fitted x := by
  unfold Program.Fitted
  by_cases hx : Uses o x
  swap
  · rw [role_idle hx]; exact round_idle hx
  have r : 1 ≤ (o.program' L).round x := (round_mem' hF hx).1.trans_eq (round_uses hx).symm
  have kept {x S φ} (e : (o.program' L).role x = .kept S φ) := And.intro (panel _ _ _ (.inl e)) (all_left (form_in (.inl e)))
  have opened {x S φ how} (e : (o.program' L).role x = .opened S φ how) := And.intro (panel _ _ _ (.inr (.inl ⟨_, e⟩))) (all_left (form_in (.inr ⟨_, e⟩)))
  cases x with
  | input c i => rw [role_input hx]; exact ⟨r, (hF.roles o.crew).2.2.1 _ _ _ _⟩
  | make a g x => have := kept (role_make (x := x) hx); rw [role_make hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | terms a =>
    rw [role_terms hx]
    exact ⟨r, (hF.roles o.crew).1, List.forall_mem_map.2 fun i _ => placed_map _ (placed_coreWire hx i).1 _,
      fun _ => hp.sizes.1.trans_eq (hp.sizes.2.2 o.crew).symm⟩
  | void a j => rw [role_void hx]; exact ⟨r, (hF.roles o.crew).1 hx.2⟩
  | carry a i x => have := kept (role_carry (i := i) (x := x) hx); rw [role_carry hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | gate a i x => have := kept (role_gate (i := i) (x := x) hx); rw [role_gate hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | square a i b => have := opened (role_square (i := i) (b := b) hx); rw [role_square hx]; exact ⟨r, this.1, this.2, checks_short (short hx.1) _⟩
  | sign a i => have := opened (role_sign (i := i) hx); rw [role_sign hx]; exact ⟨r, this.1, this.2, checks_short (short hx.1) _⟩
  | lifted a i b => have := opened (role_lifted (i := i) (b := b) hx); rw [role_lifted hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | cover a c => have := opened (role_cover (c := c) hx); rw [role_cover hx]; exact ⟨r, this.1, this.2, checks_short (short hx.1) _⟩
  | toss a x => have := kept (role_toss (x := x) hx); rw [role_toss hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | root a b => have := opened (role_root (b := b) hx); rw [role_root hx]; exact ⟨r, this.1, this.2, checks_long (long hx.1) _⟩
  | difference a => have := opened (role_difference hx); rw [role_difference hx]; exact ⟨r, this.1, this.2, checks_long (long hx.1) _⟩
  | add a x => have := kept (role_add (x := x) hx); rw [role_add hx]; exact ⟨r, this.1, this.2, checks_bit⟩
  | tagLow a v =>
    have := panel _ _ _ (.inr (.inr ⟨_, role_tagLow hx⟩))
    rw [role_tagLow hx]
    exact ⟨r, this, all_lowForm (closed_placed _ _) a v (placed_coreWire hx.2.1) fun _ => placed_last _ trivial ⟨hx.1, hx.2.1.1⟩,
      fun j e => (hF.roles o.crew).1 (Option.some.inj e ▸ hx.2.2)⟩
  | tagTop a v =>
    have := panel _ _ _ (.inr (.inr ⟨_, role_tagTop hx⟩))
    rw [role_tagTop hx]
    exact ⟨r, this, all_topForm (closed_placed _ _) a v (fun i b => (closed_placed _ _).lin (fun _ => rfl) (Lin.reads_all _) fun y _ =>
      placed_carryWire hx.2.1 i y) fun _ => placed_last _ trivial ⟨hx.1, hx.2.1.1⟩, fun j e => (hF.roles o.crew).1 (Option.some.inj e ▸ hx.2.2)⟩

omit hF in
theorem placed_out (s y u) (hu : (o.program' L).out s y = some u) : (o.program' L).Placed False u.wire ∧ u.knows = ∅ := by
  have cl := closed_placed (o.program' L) False
  change o.out s y = some u at hu
  rcases s with _ | _ | _ | n | _ | _ | _ | _
  · rcases y with ⟨a, i, n⟩ | ⟨a, i, b⟩ | ⟨a, c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu <;> refine ⟨?_, rfl⟩
    · exact (placed_carryWire hx.1 i (.inl (.inl n))).1
    · exact (cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_carryWire hx i v).1
    · exact (cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_addWire a v).1
  · rcases y with ⟨_ | _, a, i⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu <;> refine ⟨?_, rfl⟩
    · exact (placed_coreWire hx.1 i).1
    · exact (cl.plus (placed_coreWire hx i) (cl.const fun _ => rfl)).1
  · exact y.elim
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu
    split_ifs at hu with hx
    cases hu
    obtain ⟨n, hn⟩ := n
    obtain rfl : n = 16 := hx.2
    exact ⟨(all_nonceWire cl placed_family' a i fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩).1, rfl⟩
  · exact y.elim
  · rcases y with ⟨a, _ | c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu <;> refine ⟨?_, rfl⟩
    · exact (all_draw placed_family' _ .wide (·.mask a)).1
    · exact (cl.plus (all_draw placed_family' _ .wide _) (cl.const fun _ => rfl)).1
  all_goals
    obtain ⟨a, v⟩ := y
    simp only [Order.out] at hu
    split_ifs at hu with hx
    cases hu
    exact ⟨placed_mask _ _ _ _, rfl⟩
theorem card_numbers (j) : #((o.program' L).numbers j) ≤ 2 ^ 20 := by
  refine le_trans ?_ hF.sizes.2
  have : #((o.program' L).numbers j) ≤ #(univ : Finset (F.Index × Fin F.e.groups)) :=
    card_le_card_of_injOn (fun c => (c.1, c.2.1)) (fun _ _ => mem_univ _) fun c hc c' hc' e => by
      obtain ⟨a, g, d⟩ := c; obtain ⟨a', g', d'⟩ := c'
      cases e
      obtain rfl : d = d' := (F.dealer o.crew o.turn a g).injective ((mem_filter.1 hc).2.2.trans (mem_filter.1 hc').2.2.symm)
      rfl
  simpa using this

variable {X : F.Rules C C'}
/-- What `Rules.Ok` says of one program. -/
def LaidOut (X : F.Rules C C') (o : F.Order) (P : (F.setting C C').Program) : Prop :=
  (∀ x S φ, (P.role x = .kept S φ ∨ (∃ how, P.role x = .opened S φ how) ∨ ∃ v, P.role x = .loose S φ v) → P.Panel S φ) ∧
  (P.wide ⊆ P.preparers ∧ 2 * p.f + 1 ≤ #P.wide) ∧ (P.narrow ⊆ P.preparers ∧ p.f + 1 ≤ #P.narrow) ∧
  (∀ j ∈ P.dealers, P.layers j ≤ F.deep ∧ (∀ x l, P.leafAt j x = some l → P.Uses j l) ∧
    ∀ l, P.Uses j l → ∃! x, x.length = P.layers j ∧ P.leafAt j x = some l) ∧
  (P.lines.Nodup ∧ ∀ l, l ∈ P.lines) ∧
  (∀ c, (P.blocks c).length ≤ F.top ∧ (∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧ (P.Folds c → c ∈ X.profile.rowed)) ∧
  (∀ c o W v s, if P.Folds c then ∀ i ≤ (P.entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * p.f + 1 ≤ #P.preparers) ∧ P.Separates ∧
  (∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) ∧
  (∀ R, P.rings = some R → (∀ c, P.Tests c → c ∈ R) ∧ (o.program = .nonces → .more false ∈ R) ∧ (o.program = .kits → .more true ∈ R)) ∧ P.Fair
/-- **The shape.** -/
theorem shape (hp : p.Ok) (hX : LaidOut X o (o.program' L)) : (o.program' L).Shape X.profile where
  preparers := ⟨subset_rfl, (hF.roles o.crew).2.1⟩
  places x := ⟨fitted hF hp hX.1 (fun e R h => (hX.2.2.2.2.2.2.2.2.2.1 R h).2.1 e) (fun e R h => (hX.2.2.2.2.2.2.2.2.2.1 R h).2.2 e) x, by
    by_cases hx : Uses o x
    exacts [((round_uses hx).trans_le (round_mem' hF hx).2).trans_eq (Depth.span_eq L).symm, (round_idle hx).trans_le (Nat.zero_le _)]⟩
  depth := by
    have := sends_pos (o := o); have := sends_le_ready (o := o)
    by_cases h : o.program = .attempts
    · have := Depth.sends L h; omega
    · rw [Depth.other L h]; unfold Order.depth; split <;> omega
  claims c j φ hc := by
    by_cases hx : o.New c.1.1 (F.home c.1.2.1)
    · cases (if_pos hx).symm.trans hc
      exact ⟨(hF.roles o.crew).2.2.1 _ _ _ _, all_and
        (all_left ((closed_placed _ False).quad (s := F.groupSlot c.1.1 c.1.2.1) (w := o.inputWire c.1) (π := fun _ => ()) (fun _ => rfl) (Quad.reads_all _) fun _ _ => ⟨placed_held' _ _, rfl⟩))
        (all_left ((closed_known _ _).quad (s := F.groupSlot c.1.1 c.1.2.1) (w := o.inputWire c.1) (π := fun _ => ()) (fun _ => rfl) (Quad.reads_all _) fun _ _ => ⟨known_held _ _ _ _, rfl⟩)), checks_bit⟩
    · cases (if_neg hx).symm.trans hc
  outputs s y u hu := ⟨(placed_out s y u hu).1, fun j hj => by rw [(placed_out s y u hu).2] at hj; cases hj⟩
  link hl := by
    obtain ⟨j, hj⟩ := hl
    obtain ⟨c, hc, -⟩ := mem_image.1 hj
    exact ⟨le_rfl, Depth.five L (mem_filter.1 hc).2, mem_insert_self _ _, fun _ => mem_univ _⟩
  dealers j hj := by
    obtain ⟨c, -, rfl⟩ := mem_image.1 hj
    refine ⟨(hF.roles o.crew).2.2.1 _ _ _ _, card_numbers hF _, (hX.2.2.2.1 _ hj).1, fun l hl => ⟨Proof.gamma.1, fun i =>
      ⟨placed_held' _ _, ?_⟩⟩, (hX.2.2.2.1 _ hj).2⟩
    rw [← (mem_filter.1 hl).2.2]; exact known_held _ _ _ _
  sides := by
    rintro ⟨u, c⟩
    change (o.program' L).Placed _ (if o.New c.1 (F.home c.2.1) then o.dealtWire c else total default [])
    split_ifs
    exacts [placed_known _ _ _ _, ((closed_placed _ _).total fun _ h => absurd h List.not_mem_nil).1]
  wide := hX.2.1
  narrow := hX.2.2.1
  rowed s c h := by
    rcases s with _ | _ | _ | n | _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;>
      first | (simp [Rules.profile]; done) | cases h
  lines := hX.2.2.2.2.1
  blocks := hX.2.2.2.2.2.1
  folds := hX.2.2.2.2.2.2.1
  packs x b h := let ⟨s, c, r⟩ := hX.2.2.2.2.2.2.2.2.1 x b h; ⟨s, packs_of c r⟩
  rings R h := let t := (hX.2.2.2.2.2.2.2.2.2.1 R h).1; ⟨⟨.two, t _ (.inl ⟨.bit, rfl⟩)⟩, subset_univ _, t⟩
  fair := hX.2.2.2.2.2.2.2.2.2.2
  late x h _ := by
    by_cases hx : Uses o x
    · rw [round_uses hx] at h
      by_cases ha : o.program = .attempts
      · have := Depth.ready L ha; have c := hF.circuits
        refine loose_iff.2 ⟨hx, ?_⟩
        cases x with
        | tagLow | tagTop => rfl
        | input => have := make_le_ready hx; simp only [Order.round] at h; omega
        | make _ _ x => have := c.1.layered.1 x; have := make_le_ready hx; simp only [Order.round] at h; omega
        | terms | void => have := sends_le_ready (o := o); simp only [Order.round] at h; omega
        | carry _ _ x => have := c.1.layered.2 x; simp only [Order.round] at h; omega
        | _ => cases ha.symm.trans hx.1
      · exact absurd ((round_mem' hF hx).2.trans_eq (Depth.other L ha).symm) (not_le.2 h)
    · rw [round_idle hx] at h; cases h

/-! ## Claims and ties -/
omit hF in
/-- An input that stands holds the bit of an honest dealer. -/
theorem inputBit_stands {h : (F.setting C C').Hand} {x e c r} (hx : o.New c.1 (F.home c.2.1)) (hs : (o.program' L).Stands h x e (o.dealer c))
    (hr : 1 < r) : inputBit o h.t ((o.program' L).before r e) c = spell (larger (part h.t (o.dealer c) (·.1.xi c))) := funext fun i => by
  rw [inputBit, before_uses (x := .input c i) hx hr, hs _ _ (role_input hx), truth_inputAt h x e hx]
  exact add_sub_cancel _ _
theorem meets : (o.program' L).Meets := fun h x e c j φ _ hc _ hs => by
  refine (holds_iff e h c).2 fun hx => ?_
  cases (if_pos hx).symm.trans hc
  rw [inputBit_stands hx hs (Nat.lt_succ_of_le ((by decide : 1 ≤ 5).trans (Depth.five L hx)))]
  exact (hF.circuits.1.claims _).2 ⟨_, rfl⟩ _
omit hF in
theorem gamma_spell (B : Word) : ∑ i, gammaWeight i * (spell B (.inl i)).val = tie B := by
  have v (b : Bit) : (decide (b = 1)).toNat = b.val := by revert b; decide
  have n : ∑ i : Fin 23, 2 ^ i.val * (decide (bitAt B i = 1)).toNat = B.val := by
    simp only [v]; exact number_bitAt B.2
  have := Proof.gamma_eq fun i => decide (bitAt B i = 1)
  rw [n] at this
  simp only [v] at this
  exact this
omit hF in
theorem part_known {β : Type} [AddCommMonoid β] {j} (hj : j ∈ C'.1) (t : Sets p.Party p.f → F.Sources × F.Values) (g : _ → β) :
    part (fun U => (known (G := F.setting C C') t U).getD (default, 0)) j g = part t j g :=
  sum_congr rfl fun U hU => by
    have : U ≠ C' := fun e => (mem_filter.1 hU).2 (e ▸ hj)
    exact congrArg (fun y : Option (F.Sources × F.Values) => g (y.getD _)) (if_neg this)
theorem gaps (hC : C ⊆ C'.1) : (o.program' L).Gaps (Frame.matching (o.program' L)) := fun _ h x y e _ hs _ => funext fun ⟨u, c⟩ => by
  change _ = if ∃ j ∈ C'.1, c ∈ (o.program' L).numbers j then (o.program' L).gap _ e ⟨u, c⟩ else 0
  split_ifs with hc
  · obtain ⟨j, hj, hc⟩ := hc
    rw [← (mem_filter.1 hc).2.2] at hj
    rw [gap_eq, gap_eq]
    simp only [inputBit, part_known hj]
  · rw [gap_eq]
    split_ifs with hx
    · rw [inputBit_stands hx (hs _ ((hF.roles o.crew).2.2.1 _ _ _ _) fun z => hc ⟨_, hC z, mem_filter.2 ⟨mem_univ _, hx, rfl⟩⟩).2 Nat.one_lt_two,
        gamma_spell, (encodes.1 _).1, ZMod.natCast_zmod_val, sub_self]
    · rfl

end MoulinCores.Run.Wired
