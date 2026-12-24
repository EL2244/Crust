import MoulinCores.Proof.Engine.Wired
import MoulinCores.Proof.Engine.Values
import MoulinCores.Proof.Engine.Relation

/-! # Tags: their replies, their masks, and what does not read them -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
namespace Tags
open Wired
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## All wires beside the tags, for a property that sources, other masks, carried wires and the key meet -/
section Any
variable {T : {k : Kind p.Party F.Position} → (F.setting C C').Wire k → Prop} (cl : Closed (G := F.setting C C') id T)
  (hd : ∀ (s : F.Position) (k : Kind p.Party F.Position) (S : Sets p.Party p.f → Prop) (g : F.Sources → k.W),
    T (Wire.family (G := F.setting C C') s S fun t => g t.1))
  (hh : ∀ s x owner, cls x ≠ .loose → T (held s x owner)) (hc : ∀ slot s c, T (Wire.carry (G := F.setting C C') slot s c))
include hh in
theorem any_make (a : F.Index) (g v) : In (G := F.setting C C') (F.groupSlot a g) T (o.makeWire a g v) :=
  all_makeWire (T := T) a g v (fun _ _ => hh _ _ _ nofun) fun _ _ => hh _ _ _ nofun
include cl hd hh hc
theorem any_carry (a : F.Index) (i v) : In (G := F.setting C C') (o.bitSlot a i) T (o.carryWire a i v) :=
  all_carryWire cl hd a i v (fun _ v => any_make hh _ _ v) (fun _ _ => hc _ _ _) fun _ _ => hh _ _ _ nofun
theorem any_top (a : F.Index) (i b) : In (G := F.setting C C') (o.bitSlot a i) T (o.topWire a i b) :=
  cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => any_carry cl hd hh hc a i v
omit hh in
theorem any_core (a : F.Index) (i) : In (G := F.setting C C') default T (o.coreWire a i) := all_coreWire cl hd a i fun _ => hc _ _ _
omit hc in
theorem any_add (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) T (addWire a v) :=
  all_addWire cl hd a v (fun _ => hh _ _ _ nofun) fun _ _ => hh _ _ _ nofun
theorem any_form (hl : ∀ l, T (Wire.last (G := F.setting C C') (.short ⟨16, by omega⟩) l)) {x S φ}
    (h : (o.program' L).role x = .kept S φ ∨ ∃ how, (o.program' L).role x = .opened S φ how) : φ.All T := by
  have hx : Uses o x := uses_of_role (L := L) fun z => by rcases h with h | ⟨_, h⟩ <;> cases z.symm.trans h
  cases x with
  | input c i => rw [role_input hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | terms a => rw [role_terms hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | void a j => rw [role_void hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | tagLow a j => rw [role_tagLow hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | tagTop a j => rw [role_tagTop hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
  | make a g x =>
    rw [role_make hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => any_make hh a g v)
  | carry a i x =>
    rw [role_carry hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => any_carry cl hd hh hc a i v)
  | gate a i x =>
    rw [role_gate hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => all_gateWire hd a i v fun _ _ => hh _ _ _ nofun)
  | square a i b => rw [role_square hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw hd _ _ _).1
  | sign a i => rw [role_sign hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw hd _ _ _).1
  | lifted a i b =>
    have φ := all_left (cl.quad (φ := F.nonce.out b) (π := fun _ => ()) (fun _ => rfl) (Quad.reads_all _) fun v _ =>
      all_gateWire hd a i v fun _ _ => hh _ _ _ nofun)
    rw [role_lifted hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact ⟨φ.1, fun w hw => (List.mem_cons.1 hw).elim (· ▸ (all_draw hd _ _ _).1) (φ.2 w)⟩
  | cover a c =>
    rw [role_cover hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (all_coverForm cl hd a c (fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) hl)
  | toss a x =>
    rw [role_toss hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => all_tossWire hd a v fun _ _ => hh _ _ _ nofun)
  | root a b => rw [role_root hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (all_draw hd _ _ _).1
  | difference a =>
    rw [role_difference hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (all_differenceForm cl hd a fun _ _ => rfl)
  | add a x =>
    rw [role_add hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact all_left (cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => any_add cl hd hh a v)
theorem any_out (s y u) (h₁ : s ≠ .low) (h₂ : s ≠ .high) (hu : o.out s y = some u) : T u.wire := by
  rcases s with _ | _ | _ | n | _ | _ | _ | _
  · rcases y with ⟨a, i, n⟩ | ⟨a, i, b⟩ | ⟨a, c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
    · exact (any_carry cl hd hh hc a i (.inl (.inl n))).1
    · exact (any_top cl hd hh hc a i b).1
    · exact (cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => any_add cl hd hh a v).1
  · rcases y with ⟨_ | _, a, i⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
    · exact (any_core cl hd hc a i).1
    · exact (cl.plus (any_core cl hd hc a i) (cl.const fun _ => rfl)).1
  · exact y.elim
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu
    split_ifs at hu with hx
    cases hu
    obtain ⟨n, hn⟩ := n
    obtain rfl : n = 16 := hx.2
    exact (all_nonceWire cl hd a i fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩).1
  · exact y.elim
  · rcases y with ⟨a, _ | c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
    · exact (all_draw hd _ .wide (·.mask a)).1
    · exact (cl.plus (all_draw hd _ .wide _) (cl.const fun _ => rfl)).1
  exacts [absurd rfl h₁, absurd rfl h₂]
end Any

/-! ## Two hands, or two lists of replies, that give a wire one value -/
section Same
variable {G : Setting} [G.Chosen] (P : G.Program) (h h' : G.Hand) (e e' : G.Replies)
def Same {k : Kind G.H G.σ} (w : G.Wire k) : Prop := P.wire w none h e = P.wire w none h' e'
variable {e e'}
theorem closed_same {view : G.Replies → G.Replies} (hv : view e = view e') : Closed view (Same P h h' e e') :=
  ⟨fun _ _ => by rw [Same, wire_public, wire_public, hv], fun a b _ => by rw [Same, wire_add_none, wire_add_none, a, b],
    fun _ _ a => by rw [Same, wire_map, wire_map, hv, a]⟩
end Same
variable {h h' : (F.setting C C').Hand} (P : (F.setting C C').Program) {e e' : F.Values}
theorem same_family (hs : ∀ U, (h.t U).1 = (h'.t U).1) (s : F.Position) (k : Kind p.Party F.Position) (S : Sets p.Party p.f → Prop) (g : F.Sources → k.W) :
    Same P h h' e e' (Wire.family (G := F.setting C C') s S fun t => g t.1) := by
  rw [Same, wire_family_none, wire_family_none]; exact sum_congr rfl fun U _ => by rw [hs]
theorem same_held {x : F.Spot} (hm : ∀ U, (h.t U).2 x = (h'.t U).2 x) (he : e x = e' x) (s owner) : Same P h h' e e' (held s x owner) := by
  rw [Same, held, wire_held, wire_held, he]
  cases owner
  · rw [wire_mask_none, wire_mask_none]; exact congrArg (· + _) (sum_congr rfl fun U _ => by rw [hm])
  · rw [wire_mask_some_none, wire_mask_some_none]; exact congrArg (· + _) (sum_congr rfl fun U _ => by rw [hm])
theorem same_carry (hc : h.car = h'.car) (slot s c) : Same P h h' e e' (Wire.carry (G := F.setting C C') slot s c) := by
  rw [Same, wire_carry, wire_carry, hc]

/-- The bits of `W` read no reply from the round of the tags on. -/
theorem top_prior (hF : F.Ok) {a v} (hx : o.Tags a v) (h : (F.setting C C').Hand) (e : F.Values) (i b) :
    P.wire (o.topWire a i b) none h (prior o L (.tagTop a v) e) = P.wire (o.topWire a i b) none h e := by
  have cl := closed_same P h h (e := prior o L (.tagTop a v) e) (e' := e) (view := prior o L (.tagTop a v)) (before_before (o.program' L) le_rfl e)
  have hh {x s owner} (u : Uses o x) (r : o.round x < o.round (.tagTop a v)) : Same P h h (prior o L (.tagTop a v) e) e (held s x owner) :=
    same_held P (fun _ => rfl) (before_uses u r e) _ _
  have d := sends_le_ready (o := o)
  refine (cl.lin (fun e => ?_) (Lin.reads_all _) fun y _ => all_carryWire cl (same_family P fun _ => rfl) a i y (fun n y => all_makeWire _ _ y
    (fun _ _ => hh (new_home hF n) ?_) fun z _ => hh (new_home hF n) ?_) (fun _ _ => same_carry P rfl _ _ _) fun z _ => hh (x := .carry a i z) hx.2.1 ?_).1
  · unfold reply; rw [prior, before_uses (x := .terms a) hx.2.1 (by simp only [Order.round]; omega)]
  · have := make_le_ready n; simp only [Order.round]; omega
  · have := make_le_ready n; have := (hF.circuits.1.layered.1 z).2.1; simp only [Order.round]; omega
  · have := (hF.circuits.1.layered.2 z).2.1; simp only [Order.round]; omega
variable (h) (x : p.Party → F.Index → Vec 6 Fq) (e) {a : F.Index} {v : p.Party}
theorem truth_low (hx : o.Tags a v) : (o.program' L).truth h x e (.tagLow a v) =
    ∑ m, h.las .low (v, m) * ∑ i, F.sumLow m i * F.embQ ((o.program' L).wire (o.coreWire a i) none h e) - ∑ U, (h.t U).2 (.tagLow a v) := by
  rw [truth_tagLow x e h hx, ← funext (wire_coreWire (o := o) (o.program' L) h e a)]; rfl
theorem truth_top (hF : F.Ok) (hx : o.Tags a v) : (o.program' L).truth h x e (.tagTop a v) = ∑ s, ∑ m, h.las .high (s, v, m) *
    ∑ y : Place × Fin 4 with o.bitSlot a y.1 = s, F.sumTop m y * F.embE ((o.program' L).wire (o.topWire a y.1 y.2) none h e) -
      ∑ U, (h.t U).2 (.tagTop a v) := by
  rw [truth_tagTop x e h hx]; simp only [top_prior _ hF hx]; rfl
theorem by_slots {R ι σ μ : Type} [CommRing R] [Fintype ι] [Fintype σ] [Fintype μ] (slot : ι → σ) (K : σ → μ → R) (g : μ → ι → R) :
    ∑ s, ∑ m, K s m * ∑ y with slot y = s, g m y = ∑ y, ∑ m, K (slot y) m * g m y := by
  simp only [mul_sum]
  rw [sum_congr rfl fun s _ => sum_comm, ← sum_fiberwise (g := slot) univ]
  exact sum_congr rfl fun s _ => sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
theorem tag_cases {y} (hy : (o.program' L).Loose y) : ∃ a v, o.Tags a v ∧ (y = .tagLow a v ∨ y = .tagTop a v) := by
  obtain ⟨u, c⟩ := loose_iff.1 hy
  cases y <;> first | exact ⟨_, _, u, .inl rfl⟩ | exact ⟨_, _, u, .inr rfl⟩ | cases c

/-! ## Hands that differ in tags alone -/
section Untagged
variable {h} (u : Over.Untagged h h')
include u
theorem masks_eq {y : F.Spot} (hy : cls y ≠ .loose) (U) : (h.t U).2 y = (h'.t U).2 y :=
  u.masks U y (by cases y <;> first | exact id | exact absurd rfl hy)
theorem held_eq (e : F.Values) (s y owner) (hy : cls y ≠ .loose) : Same P h h' e e (held s y owner) := same_held P (masks_eq u hy) rfl _ _
theorem part_eq {β : Type} [AddCommMonoid β] (j) (g : F.Sources → β) : part h.t j (g ·.1) = part h'.t j (g ·.1) :=
  sum_congr rfl fun U _ => congrArg g (u.sources U)
theorem truth_eq (y) (hy : ¬ (o.program' L).Loose y) : (o.program' L).truth h x e y = (o.program' L).truth h' x e y := by
  have form {S φ} (r : (o.program' L).role y = .kept S φ ∨ ∃ how, (o.program' L).role y = .opened S φ how) (e) :
      (o.program' L).form φ 1 none h e = (o.program' L).form φ 1 none h' e :=
    form_exact (any_form (closed_same _ h h' rfl) (same_family _ u.sources) (held_eq _ u e) (same_carry _ u.car)
      (fun l => by rw [Same, wire_last, wire_last, u.las]) r)
  rcases r : (o.program' L).role y with _ | ⟨j, w⟩ | _ | ⟨S, φ⟩ | ⟨S, φ, how⟩ | _ | _
  case input =>
    have k := uses_of_role (o := o) (L := L) (x := y) (by rw [r]; nofun)
    have c := class_role (L := L) k
    rw [r] at c
    cases y <;> try cases c
    rename_i c i
    rw [truth_inputAt h x e k, truth_inputAt h' x e k, part_eq u _ (·.xi _)]
    exact congrArg _ (sum_congr rfl fun U _ => masks_eq (y := .input c i) u nofun U)
  case kept =>
    have c := class_role (L := L) (uses_of_role (o := o) (L := L) (x := y) (by rw [r]; nofun))
    rw [r] at c
    rw [truth_kept r, truth_kept r, form (.inl r)]
    exact congrArg _ (sum_congr rfl fun U _ => masks_eq u (by rw [← Option.some.inj c]; nofun) U)
  case opened => rw [truth_opened r, truth_opened r, form (.inr ⟨_, r⟩)]
  case loose => exact (hy ⟨_, _, _, r⟩).elim
  all_goals simp only [Program.truth, r]
theorem run_eq' (named r) : (o.program' L).run h x named r = (o.program' L).run h' x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext y
    rw [run_succ, run_succ, ih]
    refine ite_congr rfl (fun _ => ite_congr rfl (fun f => truth_eq _ x u y fun ⟨_, _, _, z⟩ => ?_) fun _ => rfl) fun _ => rfl
    simp only [Program.Formed, z] at f
theorem core_eq (a i) : coreValue o h.t h.car a i = coreValue o h'.t h'.car a i :=
  ite_congr rfl (fun _ => sum_congr rfl fun _ _ => congrArg _ (part_eq u _ (·.xi _))) fun _ => by rw [u.car]
theorem input_eq (c) : inputBit o h.t e c = inputBit o h'.t e c :=
  funext fun i => congrArg (· + _) (sum_congr rfl fun U _ => masks_eq (y := .input c i) u nofun U)
end Untagged
end Tags
open Tags Wired
variable [Draws]

theorem valuesTags : ValuesTags := by
  intro p F C C' X o hF P
  refine ⟨Values.loose_tagging, fun a v hx y hy => ?_, fun h x e a v hx => ⟨truth_low h e x hx, truth_top h e x hF hx⟩, fun h x e a v χ hx k k' => ⟨?_, ?_⟩,
    fun h x e y hy z z' => ?_, fun h e a v => ⟨?_, ?_⟩, fun h h' u => ⟨fun x e y => truth_eq e x u y, fun x => run_eq' x u, fun e y => ?_,
      fun j w e y => funext fun z => ?_, fun e c => ?_, fun e => funext fun ⟨_, c⟩ => ?_, fun e s n w a b hw => ?_, fun hl x e y hy => ?_⟩⟩
  · have d := sends_le_ready (o := o)
    have r : P.round y = o.ready + F.core.carry.depth + 1 := by rcases hy with rfl | rfl <;> exact round_uses (by exact hx)
    refine ⟨?_, r, r ▸ tag_le_depth hx, by omega⟩
    rcases hy with rfl | rfl <;> unfold Program.target
    exacts [by rw [role_tagLow hx], by rw [role_tagTop hx]]
  · rw [truth_low h e x hx]
    refine congrArg (· - _) ?_
    simp only [k, (hF.tags hx.1).1, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  · rw [truth_top h e x hF hx, by_slots (fun y : Place × Fin 4 => o.bitSlot a y.1) fun s m => h.las .high (s, v, m)]
    simp only [k', (hF.tags hx.1).2, sum_mul, mul_assoc]; rfl
  · obtain ⟨a, v, hx, rfl | rfl⟩ := tag_cases hy
    · rw [truth_low h e x hx]; simp only [z, zero_mul, sum_const_zero, zero_sub]
    · rw [truth_top h e x hF hx]; simp only [z', zero_mul, sum_const_zero, zero_sub]
  · simp only [Order.out]; split_ifs
    exacts [congrArg some (wire_mask_none P h e _ _), rfl]
  · simp only [Order.out]; split_ifs
    exacts [congrArg some (wire_mask_none P h e _ _), rfl]
  · by_cases k : ∃ S a ws c b, P.role y = .sum S a ws c b
    · obtain ⟨S, a, ws, c, b, k⟩ := k
      have w := uses_of_role (o := o) (L := X.layout o) (x := y) (by rw [k]; nofun)
      have := class_role (L := X.layout o) w
      rw [k] at this
      cases b <;> cases y <;> try cases this
      rw [summed_terms e h w, summed_terms e h' w, funext (core_eq u _)]
    · unfold Program.summed
      split
      exacts [(k ⟨_, _, _, _, _, ‹_›⟩).elim, rfl]
  · by_cases k : ∃ S a ws c b, P.role z = .sum S a ws c b
    · obtain ⟨S, a, ws, c, b, k⟩ := k
      have w := uses_of_role (o := o) (L := X.layout o) (x := z) (by rw [k]; nofun)
      have := class_role (L := X.layout o) w
      rw [k] at this
      cases b <;> cases z <;> try cases this
      rename_i n
      have d (l i b) := part_eq u j (·.dither n l i b)
      rw [privately_terms w, privately_terms w, ownTerm_own, ownTerm_own]
      simp only [d]
    · unfold Program.privately
      split
      exacts [(k ⟨_, _, _, _, _, ‹_›⟩).elim, rfl]
  · rw [holds_iff, holds_iff, input_eq _ u]
  · rw [gap_eq, gap_eq, input_eq _ u, part_eq u _ (·.xi c)]
  · exact any_out (closed_same P h h' rfl) (same_family P u.sources) (held_eq P u e) (same_carry P u.car) s n w a b hw
  · obtain ⟨a, v, hx, rfl | rfl⟩ := tag_cases hy
    · rw [truth_tagLow x e h hx, truth_tagLow x e h' hx, hl, funext (core_eq u a)]
      exact (sub_add_cancel _ _).trans (sub_add_cancel _ _).symm
    · have t (i b) : P.wire (o.topWire a i b) none h e = P.wire (o.topWire a i b) none h' e :=
        (any_top (closed_same P h h' rfl) (same_family P u.sources) (held_eq P u e) (same_carry P u.car) a i b).1
      rw [truth_top h e x hF hx, truth_top h' e x hF hx, hl, sub_add_cancel, sub_add_cancel]
      simp only [show ∀ i b, (o.program' (X.layout o)).wire (o.topWire a i b) none h e = _ from t]; rfl

theorem valuesLoose : ValuesLoose := by
  intro p F C C' X o s₁ h x named r g _ P _
  obtain ⟨-, -, t, -, -, -, u⟩ := valuesTags p F C C' X o g.frame
  refine ⟨fun t' n => ?_, fun a v hx _ => ⟨?_, ?_⟩⟩
  · intro h'
    obtain ⟨-, a, -, -, -, -, b, c⟩ := u h' h ⟨fun U => (n U).1, fun U y k => (n U).2 y fun z => by
      obtain ⟨_, _, -, rfl | rfl⟩ := tag_cases z <;> exact k trivial, rfl, rfl, fun _ _ => rfl⟩
    rw [a x named r]
    exact ⟨fun _ _ => rfl, b _, c rfl x _⟩
  · rw [(t h x _ a v hx).1, sub_add_cancel]
  · rw [(t h x _ a v hx).2, sub_add_cancel, by_slots (fun y : Place × Fin 4 => o.bitSlot a y.1) fun s m => h.las .high (s, v, m)]

end MoulinCores.Run
