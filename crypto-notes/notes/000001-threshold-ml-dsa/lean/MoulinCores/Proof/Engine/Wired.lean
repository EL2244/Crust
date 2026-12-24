import MoulinCores.Proof.Engine.Wired.Truth
import SeedEngine.Proof.PlainBuilt

/-! # The three programs are wired -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order

/-! ## A property of wires that sums, constants and factors keep -/
section Closed
variable {G : Setting} [G.Chosen] {Pub V : Type} {view : G.Replies → G.Replies} {s : G.σ}
/-- The property `T` holds for constants and is kept by sums in one slot and by maps, if these read the replies through `view`. -/
structure Closed (view : G.Replies → G.Replies) (T : {k : Kind G.H G.σ} → G.Wire k → Prop) : Prop where
  pub : ∀ {k : Kind G.H G.σ} (s) (c : G.Replies → k.W), T (.public' s fun e => c (view e))
  add : ∀ {k : Kind G.H G.σ} {w w' : G.Wire k}, T w → T w' → w.slot = w'.slot → T (w.add w')
  map : ∀ {k k' : Kind G.H G.σ} {w : G.Wire k} (m : G.Replies → k.Map k'), (∀ e, (m e).Respects) → T w → T (w.map fun e => m (view e))
/-- The wire meets `T` and lies in the slot `s`. -/
def In (s : G.σ) (T : {k : Kind G.H G.σ} → G.Wire k → Prop) {k : Kind G.H G.σ} (w : G.Wire k) : Prop := T w ∧ w.slot = s
variable {T : {k : Kind G.H G.σ} → G.Wire k → Prop} (hT : Closed view T) {k k' : Kind G.H G.σ}
theorem all_left {φ : G.Form k} (h : φ.All (In s T)) : φ.All T :=
  ⟨fun t ht => ⟨(h.1 t ht).1.1, (h.1 t ht).2.1.1, (h.1 t ht).2.2⟩, fun w hw => (h.2 w hw).1⟩
theorem all_right {φ : G.Form k} (h : φ.All (In s T)) : φ.All (·.slot = s) :=
  ⟨fun t ht => ⟨(h.1 t ht).1.2, (h.1 t ht).2.1.2, (h.1 t ht).2.2⟩, fun w hw => (h.2 w hw).2⟩
include hT
theorem Closed.plus {w w' : G.Wire k} (a : In s T w) (b : In s T w') : In s T (w.add w') := ⟨hT.add a.1 b.1 (a.2.trans b.2.symm), a.2⟩
theorem Closed.const {c : G.Replies → k.V} (hc : ∀ e, c (view e) = c e) : In s T (const s k c) := by
  have := hT.pub s fun e => val k (c e)
  simp only [hc] at this; exact ⟨this, rfl⟩
theorem Closed.times (hk : k.Respects) {c : G.Replies → k.V} (hc : ∀ e, c (view e) = c e) {w : G.Wire k} (hw : In s T w) : In s T (times c w) := by
  have := hT.map (fun e => Kind.Map.times k (val k (c e))) (fun e y hy z => by
    have := hk y hy _ (k.up_mem (c e)) z; rwa [mul_comm] at this) hw.1
  simp only [hc] at this; exact ⟨this, hw.2⟩
theorem Closed.fixed {m : k.Map k'} (hm : m.Respects) {w : G.Wire k} (hw : In s T w) : In s T (w.map fun _ => m) :=
  ⟨hT.map (fun _ => m) (fun _ => hm) hw.1, hw.2⟩
theorem Closed.total {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, In s T w) : In s T (total s ws) := by
  induction ws with
  | nil => exact ⟨hT.pub s fun _ => 0, rfl⟩
  | cons w ws ih => exact hT.plus (hw w (by simp)) (ih fun y hy => hw y (by simp [hy]))
theorem Closed.lin {l : Lin Pub V} {π : G.Replies → Pub} (hπ : ∀ e, π (view e) = π e) {w : V → G.Wire G.bits} {R : V → Prop} (hl : l.Reads R)
    (hw : ∀ v, R v → In s T (w v)) : In s T (lin s l π w) := by
  refine hT.total fun y hy => ?_
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hT.const fun e => by rw [hπ]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact hT.times (respects_of_exact bits_exact) (fun e => by rw [hπ]) (hw _ (hl t ht))
theorem Closed.quad {φ : Quad Pub V} {π : G.Replies → Pub} (hπ : ∀ e, π (view e) = π e) {w : V → G.Wire G.bits} {R : V → Prop}
    (hφ : φ.Reads R) (hw : ∀ v, R v → In s T (w v)) : (quad s φ π w).All (In s T) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact ⟨hT.lin hπ (hφ.1 t ht).1 hw, hT.lin hπ (hφ.1 t ht).2 hw, rfl⟩
  · cases List.mem_singleton.1 hy; exact hT.lin hπ hφ.2 hw
omit hT
theorem all_squared {T : G.Wire k → Prop} {w : G.Wire k} (hw : T w) : (squared w).All T :=
  ⟨fun _ hy => by cases List.mem_singleton.1 hy; exact ⟨hw, hw, rfl⟩, fun _ hy => by cases List.mem_singleton.1 hy; exact hw⟩
variable (P : G.Program)
theorem closed_built (L : G.Layout) (A B) : Closed view (P.Built L view A B) :=
  ⟨fun _ c => .public' _ c, fun a b c => .add a b c, fun m hm a => .map m hm a⟩
theorem closed_placed (b : Prop) : Closed id (P.Placed b) :=
  ⟨fun _ _ => placed_public P _ _, fun a b c => placed_add P a b c, fun _ _ a => placed_map P a _⟩
theorem closed_known (j : G.H) : Closed id (P.Known j) := ⟨fun _ _ => known_public P _ _, fun a b _ => known_add P a b, fun _ _ a => known_map P a _⟩
theorem closed_true : Closed (G := G) id (fun _ => True) := ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
end Closed

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
theorem bitSlot_new {a : F.Index} {i} (hx : o.New a (p.slot i)) : o.bitSlot a i = F.groupSlot a (F.e.seat i).1 := by rw [bitSlot, hx.2]; rfl

/-! ## The written wires, for any such property -/
section Written
variable {view : F.Values → F.Values} {T : {k : Kind p.Party F.Position} → (F.setting C C').Wire k → Prop} (hT : Closed (G := F.setting C C') view T)
  (hd : ∀ (s : F.Position) (k : Kind p.Party F.Position) (S : Sets p.Party p.f → Prop) (g : F.Sources → k.W),
    T (Wire.family (G := F.setting C C') s S fun t => g t.1))
include hd in
theorem all_draw (s k g) : In (G := F.setting C C') s T (draw (C := C) (C' := C') s k g) := ⟨hd _ _ _ fun t => val _ (g t), rfl⟩
include hd in
theorem all_known (s k j) (g : F.Sources → (F.kind k).V) :
    In (G := F.setting C C') s T (Wire.known (G := F.setting C C') (k := F.kind k) s j fun t => val _ (g t.1)) :=
  ⟨hd _ _ _ fun t => val _ (g t), rfl⟩
include hT hd
theorem all_coreWire (a : F.Index) (i) (hc : ¬ o.New a (p.slot i) → T (Wire.carry (G := F.setting C C') default .residue (a, i))) :
    In (G := F.setting C C') default T (o.coreWire a i) := by
  unfold coreWire
  split_ifs with hx
  · refine hT.total fun y hy => ?_
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    exact hT.times (k := F.kind .residue) (respects_of_exact fun _ _ z => z) (fun _ => rfl) (all_known hd _ .residue _ (·.xi _))
  · exact ⟨hc hx, rfl⟩
omit hd in
theorem all_liftedBit {s} {n : ℕ} {w : Words p.Party F.Position n} {m} {y : (F.setting C C').Wire (w.kind m)} (hy : In (G := F.setting C C') s T y) {θ}
    (hθ : ∀ e, θ (view e) = θ e) : In (G := F.setting C C') s T (liftedBit y θ) :=
  hT.times (words_respects w m) (fun e => by rw [hθ]) (hT.plus hy (hy.2 ▸ hT.const fun e => by rw [hθ]))
theorem all_nonceWire (a : F.Index) (i) (hv : ∀ e, view e (.sign a i) = e (.sign a i) ∧ ∀ b, view e (.square a i b) = e (.square a i b) ∧
    view e (.lifted a i b) = e (.lifted a i b)) : In (G := F.setting C C') (F.nonceSlot a) T (nonceWire a i ⟨16, by omega⟩) := by
  refine hT.total fun y hy => ?_
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hT.fixed (scale_respects _ _ _ (Dvd.intro_left _ rfl)) (all_liftedBit hT (all_draw hd _ _ _) fun e => (hv e).1)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    refine hT.fixed (scale_respects _ _ _ (by simpa using two_dvd 16 b (by omega) 1)) (hT.plus (hT.const fun e => ?_)
      (hT.times (words_respects _ _) (fun e => ?_) (all_liftedBit hT (all_draw hd _ _ _) fun e => ((hv e).2 b).1)))
    all_goals simp only [((hv e).2 b).2]
theorem all_coverForm (a : F.Index) (c) (hv : ∀ e i, view e (.sign a i) = e (.sign a i) ∧ ∀ b, view e (.square a i b) = e (.square a i b) ∧
    view e (.lifted a i b) = e (.lifted a i b)) (hl : ∀ l, T (Wire.last (G := F.setting C C') (.short ⟨16, by omega⟩) l)) :
    (coverForm a c).All (In (G := F.setting C C') (F.nonceSlot a) T) := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [coverForm, List.forall_mem_map]
    exact fun i _ => ⟨all_nonceWire hT hd a i (hv · i), hT.times (words_respects _ _) (fun _ => rfl) ⟨hl _, rfl⟩, rfl⟩
  · cases List.mem_singleton.1 hy; exact hT.times (words_respects _ _) (fun _ => rfl) (all_draw hd _ _ _)
theorem all_differenceForm (a : F.Index) (hv : ∀ e b, view e (.root a b) = e (.root a b)) :
    (differenceForm a).All (In (G := F.setting C C') (F.kitSlot a) T) := by
  refine ⟨nofun, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact all_draw hd _ _ _
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact hT.fixed (scale_respects _ _ _ (by simpa using two_dvd 40 b (by omega) (-1))) (all_liftedBit hT (all_draw hd _ _ _) (hv · b))
omit hT in
theorem all_gateWire (a : F.Index) (i v) (hg : ∀ x, v = .inr x → T (held (F.nonceSlot a) (.gate a i x) none)) :
    In (G := F.setting C C') (F.nonceSlot a) T (gateWire a i v) := by
  rcases v with (_ | b) | x
  exacts [all_draw hd _ .bit fun t => parity (n := 16) (t.sign a i), all_draw hd _ .bit (·.bits a i b), ⟨hg x rfl, rfl⟩]
omit hT in
theorem all_tossWire (a : F.Index) (v) (hg : ∀ x, v = .inr x → T (held (F.kitSlot a) (.toss a x) none)) :
    In (G := F.setting C C') (F.kitSlot a) T (tossWire a v) := by
  rcases v with b | x
  exacts [all_draw hd _ .bit (·.coin a b), ⟨hg x rfl, rfl⟩]
theorem all_addWire (a : F.Index) (v) (ht : ∀ x, T (held (F.kitSlot a) (.toss a x) none)) (hg : ∀ x, v = .inr x → T (held (F.kitSlot a) (.add a x) none)) :
    In (G := F.setting C C') (F.kitSlot a) T (addWire a v) := by
  rcases v with (b | b) | x
  exacts [all_draw hd _ .bit fun t => parity (t.beta a b), hT.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => all_tossWire hd a v fun x _ => ht x,
    ⟨hg x rfl, rfl⟩]
omit hT hd in
theorem all_makeWire (a : F.Index) (g v) (hi : ∀ d i, T (o.inputWire (a, g, d) i)) (hg : ∀ x, v = .inr x → T (held (F.groupSlot a g) (.make a g x) none)) :
    In (G := F.setting C C') (F.groupSlot a g) T (o.makeWire a g v) := by
  rcases v with y | x
  exacts [⟨hi _ _, rfl⟩, ⟨hg x rfl, rfl⟩]
theorem all_carryWire (a : F.Index) (i v) (hm : o.New a (p.slot i) → ∀ v, In (G := F.setting C C') (F.groupSlot a (F.e.seat i).1) T (o.makeWire a (F.e.seat i).1 v))
    (hc : ¬ o.New a (p.slot i) → ∀ n, T (Wire.carry (G := F.setting C C') (o.bitSlot a i) .bit (a, i, n)))
    (hg : ∀ x, v = .inr x → T (held (o.bitSlot a i) (.carry a i x) none)) : In (G := F.setting C C') (o.bitSlot a i) T (o.carryWire a i v) := by
  rcases v with (n | y) | x
  · change In (G := F.setting C C') _ T (o.keptWire a i n)
    unfold keptWire
    split_ifs with hx
    exacts [hT.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => bitSlot_new hx ▸ hm hx v, ⟨hc hx n, rfl⟩]
  exacts [all_known hd _ .bit _ (·.dither a y.1 i y.2), ⟨hg x rfl, rfl⟩]
omit hd in
theorem all_lowForm (a : F.Index) (v) (hc : ∀ i, In (G := F.setting C C') default T (o.coreWire a i))
    (hl : ∀ l, T (Wire.last (G := F.setting C C') .low l)) : (o.lowForm a v).All T := by
  refine ⟨?_, nofun⟩
  simp only [lowForm, List.forall_mem_map]
  refine fun m _ => (fun y => ⟨hl _, y.1, y.2.symm⟩) (hT.total (s := default) fun y hy => ?_)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact hT.fixed (map_respects_of_exact (fun _ _ z => z) _) (hc i)
omit hd in
theorem all_topForm (a : F.Index) (v) (hc : ∀ i b, In (G := F.setting C C') (o.bitSlot a i) T (o.topWire a i b))
    (hl : ∀ l, T (Wire.last (G := F.setting C C') .high l)) : (o.topForm a v).All T := by
  refine ⟨?_, nofun⟩
  simp only [topForm, List.forall_mem_map]
  refine fun m _ => (fun y => ⟨hl _, y.1, y.2.symm⟩) (hT.total (s := m.1) ?_)
  simp only [List.forall_mem_map, mem_toList, mem_filter]
  exact fun i hi => hi.2 ▸ hT.fixed (map_respects_of_exact (bits_exact (G := F.setting C C')) _) (hc i.1 i.2)
end Written

/-! ## The layout of streams -/
variable (o L) in
/-- The sources of a stream, with the positions that mask no place. -/
def layout : (F.setting C C').Layout :=
  ⟨F.Sources × F.Values, fun t => (t.1, fun x => if (o.program' L).Masked x then 0 else t.2 x), .refl _⟩
theorem laid : (o.program' L).Laid (layout o L) := by
  refine ⟨fun a b e m => Prod.ext (congrArg (fun y : F.Sources × F.Values => y.1) e :) (funext fun x => ?_), fun a m =>
    ⟨(a.1, fun x => if (o.program' L).Masked x then m x else a.2 x), Prod.ext rfl (funext fun x => ?_), fun x hx => if_pos hx⟩⟩
  · by_cases hx : (o.program' L).Masked x
    · exact m x hx
    · exact (if_neg hx).symm.trans ((congrFun (congrArg (fun y : F.Sources × F.Values => y.2) e :) x).trans (if_neg hx))
  · change (if _ then _ else if _ then _ else _) = if _ then _ else _
    split_ifs <;> rfl
theorem code_mine {β : Type} [AddCommMonoid β] (g : F.Sources → β) : (layout o L).Code (mine · g) := fun _ _ t t' e =>
  sum_congr rfl fun U _ => by
    have := e U
    change (t U).elim 0 _ = (t' U).elim 0 _
    cases a : t U <;> cases b : t' U <;> rw [a, b] at this
    · cases this
    · cases this
    · exact (congrArg (fun y : Option (F.Sources × F.Values) => y.elim 0 (g ·.1)) this :)

section Built
variable {view : F.Values → F.Values} {A B : F.Spot → Prop}
theorem built_family (s : F.Position) (k : Kind p.Party F.Position) (S : Sets p.Party p.f → Prop) (g : F.Sources → k.W) :
    (o.program' L).Built (layout o L) view A B (Wire.family (G := F.setting C C') s S fun t => g t.1) :=
  Program.Built.family (L := layout o L) s S fun y : F.Sources × F.Values => g y.1
theorem built_input {c} (hx : o.New c.1 (F.home c.2.1)) (i) (hA : A (.input c i)) :
    (o.program' L).Built (layout o L) view A B (o.inputWire c i) := .input hA (role_input hx)
end Built

variable (hF : F.Ok)
include hF
theorem new_home {a i} (hx : o.New a (p.slot i)) : o.New a (F.home (F.e.seat i).1) := hF.engine.2.2 i ▸ hx
/-- The wires against `J`, if the gates that they name lie in `A`. -/
theorem built_carryWire {A B : F.Spot → Prop} {a i} (hx : o.Has .attempts a) (v) (hm : ∀ y, Uses o y → o.round y ≤ o.ready → A y)
    (hg : ∀ x, v = .inr x → A (.carry a i x)) :
    In (G := F.setting C C') (o.bitSlot a i) ((o.program' L).Built (layout o L) (o.program' L).pub A B) (o.carryWire a i v) :=
  all_carryWire (closed_built _ _ _ _) built_family a i v
    (fun n v => all_makeWire _ _ v (fun _ _ => built_input (new_home hF n) _ (hm _ (new_home hF n) (sends_pos.trans sends_le_ready))) fun x _ =>
      .kept (hm _ (new_home hF n) (by have := (hF.circuits.1.layered.1 x).2.1; have := make_le_ready n; simp only [Order.round]; omega)) (role_make (new_home hF n)))
    (fun _ _ => .carry _ _ _) fun x e => .kept (hg x e) (role_carry hx)
theorem built_addWire {A B : F.Spot → Prop} {a : F.Index} (hx : o.Has .kits a) (v) (hm : ∀ y, Uses o y → o.round y ≤ F.kit.toss.depth → A y)
    (hg : ∀ x, v = .inr x → A (.add a x)) :
    In (G := F.setting C C') (F.kitSlot a) ((o.program' L).Built (layout o L) (o.program' L).pub A B) (addWire a v) :=
  all_addWire (closed_built _ _ _ _) built_family a v (fun x => .kept (hm _ hx (hF.circuits.2.2.1 x).2.1) (role_toss hx))
    fun x e => .kept (hg x e) (role_add hx)
omit hF in
theorem pub_nonce {a} (hx : o.Has .nonces a) (e i) : (o.program' L).pub e (.sign a i) = e (.sign a i) ∧
    ∀ b, (o.program' L).pub e (.square a i b) = e (.square a i b) ∧ (o.program' L).pub e (.lifted a i b) = e (.lifted a i b) :=
  ⟨pub_uses (x := .sign a i) hx ⟨nofun, nofun, nofun⟩ e, fun b =>
    ⟨pub_uses (x := .square a i b) hx ⟨nofun, nofun, nofun⟩ e, pub_uses (x := .lifted a i b) hx ⟨nofun, nofun, nofun⟩ e⟩⟩
omit hF in
theorem pub_reply {a} (hx : o.Has .attempts a) (i e) : reply a ((o.program' L).pub e) i = reply a e i := by
  unfold reply; rw [pub_uses (x := .terms a) hx ⟨nofun, nofun, nofun⟩ e]
omit hF in
theorem lt_round {x y} (hx : Uses o x) (hy : Uses o y) (h : o.round x < o.round y) : (o.program' L).round x < (o.program' L).round y := by
  rwa [round_uses hx, round_uses hy]

theorem wiredAt (x) : (o.program' L).WiredAt (layout o L) x := by
  unfold Program.WiredAt
  by_cases hx : Uses o x
  swap
  · rw [role_idle hx]; trivial
  have cl {A B} := closed_built (view := (o.program' L).pub) (o.program' L) (layout o L) A B
  cases x with
  | input c i => rw [role_input hx]; exact fun a b t t' e => congrArg (fun y _ => spell (larger y) i) (code_mine (·.xi c) a b t t' e)
  | make a g x =>
    rw [role_make hx]
    have l := hF.circuits.1.layered.1 x
    refine all_left (cl.quad (fun _ => rfl) l.2.2 fun v hv => all_makeWire _ _ v (fun d y => built_input (c := (a, g, d)) hx _ (lt_round (x := .input (a, g, d) y) hx hx ?_))
      fun y e => .kept (lt_round hx hx ?_) (role_make hx))
    · simp only [Order.round]; omega
    · subst e; exact Nat.add_lt_add_left hv 1
  | terms a =>
    rw [role_terms hx]
    refine ⟨fun j a b t t' e => ?_, fun w hw => ?_⟩
    · have (g : F.Sources → Bit) : mine (C := C) (C' := C') ⟨t, a, b⟩ g = mine ⟨t', a, b⟩ g := code_mine (o := o) (L := L) g a b t t' e
      simp only [ownTerm, this]
    · revert w
      exact List.forall_mem_map.2 fun i _ => ((closed_built _ _ _ _).fixed (map_respects_of_exact (fun _ _ z => z) _)
        (all_coreWire (closed_built _ _ _ _) built_family a i fun _ => .carry _ _ _)).1
  | void a j => rw [role_void hx]; exact fun _ _ _ _ _ => rfl
  | carry a i x =>
    rw [role_carry hx]
    have l := hF.circuits.1.layered.2 x
    refine all_left (cl.quad (pub_reply hx i) l.2.2 fun v hv => built_carryWire hF hx v (fun y hy hr => lt_round hy hx ?_) fun y e => lt_round hx hx ?_)
    · refine hr.trans_lt ?_; simp only [Order.round]; omega
    · subst e; exact Nat.add_lt_add_left hv _
  | gate a i x =>
    rw [role_gate hx]
    exact all_left (cl.quad (fun _ => rfl) (hF.circuits.2.1.1 x).2.2 fun v hv => all_gateWire built_family a i v fun y e =>
      .kept (lt_round hx hx (by subst e; exact hv)) (role_gate hx))
  | square a i b => rw [role_square hx]; exact all_squared (all_draw built_family _ _ _).1
  | sign a i => rw [role_sign hx]; exact all_squared (all_draw built_family _ _ _).1
  | lifted a i b =>
    rw [role_lifted hx]
    have := all_left <| (cl (A := ((o.program' L).round · < (o.program' L).round (.lifted a i b))) (B := fun _ => False)).quad (φ := F.nonce.out b)
      (π := fun _ => ()) (fun _ => rfl) (Quad.reads_all _) fun v _ => all_gateWire built_family a i v fun y _ =>
        .kept (lt_round hx hx (Nat.lt_succ_of_le (hF.circuits.2.1.1 y).2.1)) (role_gate hx)
    exact ⟨this.1, fun w hw => (List.mem_cons.1 hw).elim (· ▸ (all_draw built_family _ _ _).1) (this.2 w)⟩
  | cover a c => rw [role_cover hx]; exact all_left (all_coverForm cl built_family a c (pub_nonce hx) fun _ => .last _ _)
  | toss a x =>
    rw [role_toss hx]
    exact all_left (cl.quad (fun _ => rfl) (hF.circuits.2.2.1 x).2.2 fun v hv => all_tossWire built_family a v fun y e =>
      .kept (lt_round hx hx (by subst e; exact hv)) (role_toss hx))
  | root a b => rw [role_root hx]; exact all_squared (all_draw built_family _ _ _).1
  | difference a =>
    rw [role_difference hx]; exact all_left (all_differenceForm cl built_family a fun e b => pub_uses (x := .root a b) hx ⟨nofun, nofun, nofun⟩ e)
  | add a x =>
    rw [role_add hx]
    have l := hF.circuits.2.2.2.1 x
    refine all_left (cl.quad (pub_uses (x := .difference a) hx ⟨nofun, nofun, nofun⟩) l.2.2 fun v hv =>
      built_addWire hF hx v (fun y hy hr => lt_round hy hx ?_) fun y e => lt_round hx hx ?_)
    · refine hr.trans_lt ?_; simp only [Order.round]; omega
    · subst e; exact Nat.add_lt_add_left hv _
  | tagLow a v =>
    rw [role_tagLow hx]
    exact ⟨all_lowForm cl a v (fun i => all_coreWire cl built_family a i fun _ => .carry _ _ _) fun _ => .last _ _,
      fun _ => respects_of_exact fun _ _ z => z⟩
  | tagTop a v =>
    rw [role_tagTop hx]
    refine ⟨all_topForm cl a v (fun i b => cl.lin (pub_reply hx.2.1 i) (Lin.reads_all _) fun y _ => built_carryWire hF hx.2.1 y
      (fun z hz hr => lt_round hz hx ?_) fun z _ => lt_round (x := .carry a i z) hx.2.1 hx ?_) fun _ => .last _ _, fun _ => respects_of_exact fun _ _ z => z⟩
    · refine hr.trans_lt ?_; simp only [Order.round]; omega
    · have := (hF.circuits.1.layered.2 z).2.1; simp only [Order.round]; omega

omit hF in
theorem five_le {a b} (hx : o.New a b) : 5 ≤ o.depth := by
  unfold Order.depth; rw [hx.1.1]; exact (if_pos (fresh_of hx)).ge.trans (le_max_left _ _)
/-- **The programs are wired.** -/
theorem wired : (o.program' L).Wired (layout o L) where
  laid := laid
  places := wiredAt hF
  claims c j φ hc := by
    by_cases hx : o.New c.1.1 (F.home c.1.2.1)
    · cases (if_pos hx).symm.trans hc
      exact all_left ((closed_built _ _ ((o.program' L).round · < (o.program' L).depth + 1) _).quad (π := fun _ => ()) (fun _ => rfl) (Quad.reads_all _)
        fun v _ => ⟨built_input hx v ((round_uses (x := .input c.1 v) hx).trans_lt (Nat.lt_succ_of_le ((by decide : 1 ≤ 5).trans (Depth.five L hx)))), rfl⟩)
    · cases (if_neg hx).symm.trans hc
  bits j _ c hc i := built_input (mem_filter.1 hc).2.1 _ ((round_uses (x := .input c (.inl i)) (mem_filter.1 hc).2.1).trans_lt Nat.one_lt_two)
  sides := by
    rintro ⟨u, c⟩
    change (o.program' L).Until _ _ (if o.New c.1 (F.home c.2.1) then o.dealtWire c else total default [])
    split_ifs
    exacts [(all_known built_family _ .residue _ (·.xi c)).1, ((closed_built _ _ _ _).total fun _ h => absurd h List.not_mem_nil).1]
  outputs s y u hu := by
    have cl := closed_built (view := (o.program' L).pub) (o.program' L) (layout o L) (fun _ => True) fun _ => True
    have core (a i) := all_coreWire (o := o) cl built_family a i fun _ => .carry _ _ _
    change o.out s y = some u at hu
    rcases s with _ | _ | _ | n | _ | _ | _ | _
    · refine ⟨?_, bits_exact (G := F.setting C C')⟩
      rcases y with ⟨a, i, n⟩ | ⟨a, i, b⟩ | ⟨a, c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
      · exact (built_carryWire hF hx.1 (.inl (.inl n)) (fun _ _ _ => trivial) fun _ _ => trivial).1
      · exact (cl.lin (pub_reply hx i) (Lin.reads_all _) fun v _ => built_carryWire hF hx v (fun _ _ _ => trivial) fun _ _ => trivial).1
      · exact (cl.lin (pub_uses (x := .difference a) hx ⟨nofun, nofun, nofun⟩) (Lin.reads_all _) fun v _ =>
          built_addWire hF hx v (fun _ _ _ => trivial) fun _ _ => trivial).1
    · refine ⟨?_, fun _ _ z => z⟩
      rcases y with ⟨_ | _, a, i⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
      · exact (core a i).1
      · exact (cl.plus (core a i) (cl.const fun e => by unfold sumOfCells; simp only [pub_reply hx])).1
    · exact y.elim
    · obtain ⟨a, i⟩ := y
      simp only [Order.out] at hu
      split_ifs at hu with hx
      cases hu
      obtain ⟨n, hn⟩ := n
      obtain rfl : n = 16 := hx.2
      exact ⟨(all_nonceWire cl built_family a i (pub_nonce hx.1 · i)).1, words_exact _ _ rfl⟩
    · exact y.elim
    · refine ⟨?_, fun _ _ z => z⟩
      rcases y with ⟨a, _ | c⟩ <;> simp only [Order.out] at hu <;> split_ifs at hu with hx <;> cases hu
      · exact (all_draw built_family _ .wide (·.mask a)).1
      · exact (cl.plus (all_draw built_family _ .wide _) (cl.const fun e => by rw [pub_uses (x := .cover a c) hx ⟨nofun, nofun, nofun⟩])).1
    all_goals
      refine ⟨?_, fun _ _ z => z⟩
      obtain ⟨a, v⟩ := y
      simp only [Order.out] at hu
      split_ifs at hu with hx
      cases hu
    exacts [.loose trivial (role_tagLow hx), .loose trivial (role_tagTop hx)]
  early _ _ _ _ := rfl
  late _ t t' e := funext fun U => by
    have := congrArg (Option.map fun y : F.Sources × F.Values => y.1.pool) (e U)
    exact (Option.map_map _ (layout o L).src _).symm.trans (this.trans (Option.map_map ..))

end MoulinCores.Run.Wired
