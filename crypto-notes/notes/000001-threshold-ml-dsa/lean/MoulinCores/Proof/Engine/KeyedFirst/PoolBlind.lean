import MoulinCores.Statement.Engine.Programs

/-! # A part of the streams that no program reads -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinCores.Run.Unseen
open Common Finset Function Classical SeedEngine SeedEngine.Setting Setting.Program Circuits
section General
variable {G : Setting} [G.Chosen] (ρ : G.Stream → G.Stream → Prop) {k k' : Kind G.H G.σ}
/-- The wire has one piece on related streams. -/
structure Blind (w : G.Wire k) : Prop where eq : ∀ U a b x e, ρ a b → w.piece U a x e = w.piece U b x e
def Blinds (φ : G.Form k) : Prop := (∀ t ∈ φ.prods, Blind ρ t.1 ∧ Blind ρ t.2) ∧ ∀ w ∈ φ.lin, Blind ρ w
/-- What two parties know differs in related streams alone. -/
def Near (x y : G.Own) : Prop := x.vals = y.vals ∧ x.priv = y.priv ∧ ∀ U, x.t U = none ∧ y.t U = none ∨ ∃ a b, x.t U = some a ∧ y.t U = some b ∧ ρ a b
/-- The program tells related streams apart by late reads alone. -/
structure Ignores (P : G.Program) : Prop where
  mask : ∀ p a b, ρ a b → P.mask p a = P.mask p b
  input : ∀ p j v, P.role p = .input j v → ∀ x y, Near ρ x y → v x = v y
  note : ∀ p j v, P.role p = .note j v → ∀ x y, Near ρ x y → v x = v y
  form : ∀ p S φ, P.role p = .kept S φ ∨ (∃ how, P.role p = .opened S φ how) ∨ (∃ v, P.role p = .loose S φ v) → Blinds ρ φ
  sum : ∀ p S a ws c b, P.role p = .sum S a ws c b → (∀ j x y, Near ρ x y → a j x = a j y) ∧ ∀ w ∈ ws, Blind ρ w
  claim : ∀ c j φ, P.claim c = some (j, φ) → Blinds ρ φ
  out : ∀ s n u, P.out s n = some u → Blind ρ u.wire
  bit : ∀ j l i, Blind ρ (P.bit j l i)
  side : ∀ ι, Blind ρ (P.side ι)
  early : ∀ j t t', P.early j t = P.early j t'
  sealed : P.Sealed
variable {ρ} {P : G.Program} {t t' : G.Sets → G.Stream} (o : ∀ U, ρ (t U) (t' U)) {x : G.Vals} {car : G.Cars} {las : G.Lass}
include o
theorem wire_eq {w : G.Wire k} (hw : Blind ρ w) (j e) : P.wire w j ⟨t, x, car, las⟩ e = P.wire w j ⟨t', x, car, las⟩ e := by
  simp only [Program.wire, fun U => hw.eq U _ _ (P.within U.1 x) e (o U)]
theorem linear_eq {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, Blind ρ w) (c j e) : P.linear ws c j ⟨t, x, car, las⟩ e = P.linear ws c j ⟨t', x, car, las⟩ e :=
  congrArg List.sum (List.map_congr_left fun w m => by rw [wire_eq o (hw w m)])
theorem form_eq {φ : G.Form k} (hw : Blinds ρ φ) (c j e) : P.form φ c j ⟨t, x, car, las⟩ e = P.form φ c j ⟨t', x, car, las⟩ e := by
  rw [Program.form, Program.form, linear_eq o hw.2]
  exact congrArg (List.sum · + _) (List.map_congr_left fun y m => by rw [wire_eq o (hw.1 y m).1, wire_eq o (hw.1 y m).2])
theorem own_near (j y) : Near ρ (P.own j ⟨t, x, car, las⟩ y) (P.own j ⟨t', x, car, las⟩ y) := ⟨rfl, rfl, fun U => by
  simp only [Program.own, Program.held]
  split
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, o U⟩]⟩
variable (W : Ignores ρ P)
include W
theorem masked_eq (p j) : P.masked p j ⟨t, x, car, las⟩ = P.masked p j ⟨t', x, car, las⟩ := by
  simp only [Program.masked, fun U => W.mask p _ _ (o U)]
theorem truth_eq (y e p) : P.truth ⟨t, x, car, las⟩ y e p = P.truth ⟨t', x, car, las⟩ y e p := by
  unfold truth
  rw [masked_eq o W]
  split
  · next e' => rw [W.input _ _ _ e' _ _ (own_near o ..)]
  · next e' => rw [form_eq o (W.form _ _ _ (.inl e'))]
  · next e' => rw [form_eq o (W.form _ _ _ (.inr (.inl ⟨_, e'⟩)))]
  · next e' => rw [form_eq o (W.form _ _ _ (.inr (.inr ⟨_, e'⟩)))]
  · rfl
theorem run_eq (y named r) : P.run ⟨t, x, car, las⟩ y named r = P.run ⟨t', x, car, las⟩ y named r := by
  induction r with
  | zero => rfl
  | succ r ih => funext p; simp only [Program.run, ih, truth_eq o W]
theorem summed_eq (e p) : P.summed ⟨t, x, car, las⟩ e p = P.summed ⟨t', x, car, las⟩ e p := by
  unfold summed
  split
  · next e' => rw [linear_eq o (W.sum _ _ _ _ _ _ e').2]
  · rfl
theorem privately_eq (j z e y p) : P.privately j (P.own j ⟨t, x, car, las⟩ z) e y p = P.privately j (P.own j ⟨t', x, car, las⟩ z) e y p := by
  unfold privately
  split
  · next e' => rw [(W.sum _ _ _ _ _ _ e').1 j _ _ (own_near o ..)]
  · rfl
theorem holds_eq (e c) : P.Holds ⟨t, x, car, las⟩ e c ↔ P.Holds ⟨t', x, car, las⟩ e c := forall₃_congr fun j φ hφ => by rw [form_eq o (W.claim c j φ hφ)]
theorem gap_eq (e) : P.gap ⟨t, x, car, las⟩ e = P.gap ⟨t', x, car, las⟩ e := funext fun ι => by
  simp only [Program.gap, Program.num, wire_eq o (W.side ι), fun j l i => wire_eq (P := P) (x := x) (car := car) (las := las) o (W.bit j l i)]
omit W
variable {B : G.Record} (V : Ignores ρ B.req.prog)
include V
theorem record_run (x) : B.run t x = B.run t' x := run_eq o V _ _ _
theorem record_truth (x y p) : B.req.prog.truth (B.hand t) y (B.run t x) p = B.req.prog.truth (B.hand t') y (B.run t' x) p := by
  rw [record_run o V]; exact truth_eq o V _ _ _
theorem record_enter (x i r e y offset u) : B.enter t x i r e y offset u = B.enter t' x i r e y offset u := by
  have a : B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y = B.req.prog.privately i (B.req.prog.own i (B.hand t') x) e y :=
    funext (privately_eq o V i x e y)
  have s (e p) : B.req.prog.summed (B.hand t) e p = B.req.prog.summed (B.hand t') e p := summed_eq o V e p
  have d (a) : B.shownTerms t x i r a offset u = B.shownTerms t' x i r a offset u := funext fun p => by simp only [Record.shownTerms, record_run o V, s]
  unfold Record.enter
  simp only [a, d]
  have i₁ (p) : B.req.prog.truth (B.hand t) (fun _ => x) e p = B.req.prog.truth (B.hand t') (fun _ => x) e p := truth_eq o V _ _ _
  have i₂ (p j v) (e' : B.req.prog.role p = .note j v) : v (B.req.prog.own i (B.hand t) x) = v (B.req.prog.own i (B.hand t') x) :=
    V.note _ _ _ e' _ _ (own_near o ..)
  refine Prod.ext (funext fun p => ?_) ?_
  · rcases e' : B.req.prog.role p with _ | _ | _ | _ | _ | _ | _ <;> simp only [e'] <;> first | rfl | rw [i₁] | rw [i₂ _ _ _ e']
  · dsimp only
    congr 1
    funext p
    rcases e' : B.req.prog.role p with _ | _ | _ | _ | _ | _ | _ <;> simp only <;> first | rfl | rw [i₁] | rw [i₂ _ _ _ e']
theorem record_allows (x e) : B.Allows t x e ↔ B.Allows t' x e := by
  have h (e c) : B.req.prog.Holds (B.hand t) e c ↔ B.req.prog.Holds (B.hand t') e c := holds_eq o V e c
  have g (e) : B.req.prog.gap (B.hand t) e = B.req.prog.gap (B.hand t') e := gap_eq o V e
  unfold Record.Allows
  simp only [record_run o V, h, g]
theorem record_outputs (x rid) : B.outputs t x rid = B.outputs t' x rid := funext₂ fun s n => by
  unfold Record.outputs
  rcases hu : B.req.prog.out s n with _ | u
  · rfl
  · simp only [Option.map_some, record_run o V, Record.hand, wire_eq o (V.out _ _ _ hu)]
theorem record_result (x rid i g got y) : B.result t x rid i g got y = B.result t' x rid i g got y := by
  unfold Record.result
  simp only [record_run o V]
  congr 1
  funext s n
  rcases hu : B.req.prog.out s n with _ | u
  · rfl
  · simp only [Option.map_some, Record.hand, wire_eq o (V.out _ _ _ hu)]
omit o V

/-! ## Written wires -/
theorem Blind.add {w w' : G.Wire k} (a : Blind ρ w) (b : Blind ρ w') : Blind ρ (w.add w') :=
  ⟨fun U s s' x e h => congrArg₂ (· + ·) (a.eq U s s' x e h) (b.eq U s s' x e h)⟩
theorem Blind.map {w : G.Wire k} (a : Blind ρ w) (m : G.Replies → k.Map k') : Blind ρ (w.map m) := ⟨fun U s s' x e h => congrArg _ (a.eq U s s' x e h)⟩
theorem blind_const (s c) : Blind ρ (const s k c) := ⟨fun _ _ _ _ _ _ => rfl⟩
theorem Blind.times {w : G.Wire k} (a : Blind ρ w) (c) : Blind ρ (times c w) := a.map _
theorem blind_total {s} {ws : List (G.Wire k)} (h : ∀ w ∈ ws, Blind ρ w) : Blind ρ (total s ws) := by
  induction ws with
  | nil => exact ⟨fun _ _ _ _ _ _ => rfl⟩
  | cons w ws ih => exact (h w (by simp)).add (ih fun y hy => h y (by simp [hy]))
theorem blind_family {s S} {g : G.Stream → k.W} (h : ∀ a b, ρ a b → g a = g b) : Blind ρ (Wire.family s S g) := ⟨fun U a b _ _ e => by
  show ((if S U then g a else 0 : k.W) : k.P) = (if S U then g b else 0 : k.W)
  rw [h a b e]⟩
theorem blind_lin {Pub V : Type} {s} {l : Lin Pub V} {π} {w : V → G.Wire G.bits} (h : ∀ v, Blind ρ (w v)) : Blind ρ (lin s l π w) :=
  blind_total fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact blind_const _ _
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
      exact (h _).times _
theorem blind_quad {Pub V : Type} {s} {φ : Quad Pub V} {π} {w : V → G.Wire G.bits} (h : ∀ v, Blind ρ (w v)) : Blinds ρ (quad s φ π w) :=
  ⟨fun y hy => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy; exact ⟨blind_lin h, blind_lin h⟩,
    fun y hy => by cases List.mem_singleton.1 hy; exact blind_lin h⟩
theorem blind_squared {w : G.Wire k} (h : Blind ρ w) : Blinds ρ (squared w) :=
  ⟨fun _ hy => by cases List.mem_singleton.1 hy; exact ⟨h, h⟩, fun _ hy => by cases List.mem_singleton.1 hy; exact h⟩
theorem blind_none {w : G.Wire k} (h : w.piece = 0) : Blind ρ w := ⟨fun _ _ _ _ _ _ => by rw [h]; rfl⟩
theorem blind_last (s l) : Blind ρ (Wire.last s l) := blind_none rfl
end General

/-! ## The three programs -/
open Run.Frame Run.Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
/-- The stream with another part `pool`. -/
abbrev withPool (a : F.Sources × F.Values) (π : F.Pool) : F.Sources × F.Values := ({ a.1 with pool := π }, a.2)
variable (F C C') in
/-- The streams differ in the part `pool` alone. -/
def Pooled (a b : (F.setting C C').Stream) : Prop := ∃ π, b = withPool a π
/-- The function ignores this part. -/
def Free {β : Type} (g : F.Sources → β) : Prop := ∀ a π, g { a with pool := π } = g a
theorem b_draw {s k g} (h : Free g) : Blind (Pooled F C C') (draw (C := C) (C' := C') s k g) :=
  blind_family (by rintro a _ ⟨π, rfl⟩; exact congrArg (val _) (h _ _).symm)
theorem b_mask {s k x} (g : F.Values → (F.kind k).V) : Blind (Pooled F C C') (Wire.mask (G := F.setting C C') (k := F.kind k) s x fun t => g t.2) :=
  blind_family (by rintro a _ ⟨π, rfl⟩; rfl)
theorem b_held (s x j) : Blind (Pooled F C C') (held (C := C) (C' := C') s x j) := (b_mask (· x)).add (blind_none rfl)
theorem b_lifted {n : ℕ} {w : Words p.Party F.Position n} {m} {y : (F.setting C C').Wire (w.kind m)} (h : Blind (Pooled F C C') y) (θ) :
    Blind (Pooled F C C') (liftedBit y θ) := (h.add (blind_const _ _)).times _
theorem mine_eq {β : Type} [AddCommMonoid β] {x y : (F.setting C C').Own} (h : Near (Pooled F C C') x y) {g : F.Sources → β} (hg : Free g) :
    mine x g = mine y g := sum_congr rfl fun U _ => by
  rcases h.2.2 U with ⟨a, b⟩ | ⟨_, _, a, b, π, rfl⟩ <;> rw [a, b]
  exact (hg _ _).symm
theorem b_dealt (c) : Blind (Pooled F C C') (o.dealtWire c) := blind_family (by rintro a _ ⟨π, rfl⟩; rfl)
theorem b_make (a g v) : Blind (Pooled F C C') (o.makeWire a g v) := by cases v <;> exact b_held ..
theorem b_core (a i) : Blind (Pooled F C C') (o.coreWire a i) := by
  unfold coreWire; split
  · exact blind_total fun y hy => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy; exact (b_dealt _).times _
  · exact blind_none rfl
theorem b_kept (a i n) : Blind (Pooled F C C') (o.keptWire a i n) := by
  unfold keptWire; split
  exacts [blind_lin (b_make _ _), blind_none rfl]
theorem b_carry (a i v) : Blind (Pooled F C C') (o.carryWire a i v) := by
  rcases v with (n | y) | x
  exacts [b_kept .., blind_family (by rintro a _ ⟨π, rfl⟩; rfl), b_held ..]
theorem b_top (a i b) : Blind (Pooled F C C') (o.topWire a i b) := blind_lin (b_carry _ _)
theorem b_gate (a : F.Index) (i v) : Blind (Pooled F C C') (gateWire (C := C) (C' := C') a i v) := by
  rcases v with (_ | b) | x
  exacts [b_draw (k := .bit) (g := fun t => parity (n := 16) (t.sign a i)) fun _ _ => rfl, b_draw (k := .bit) (g := (·.bits a i b)) fun _ _ => rfl, b_held ..]
theorem b_nonce (a : F.Index) (i n) : Blind (Pooled F C C') (nonceWire (C := C) (C' := C') a i n) := blind_total fun y hy => by
  rcases List.mem_cons.1 hy with rfl | hy
  · exact (b_lifted (b_draw fun _ _ => rfl) _).map _
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact ((blind_const _ _).add ((b_lifted (b_draw fun _ _ => rfl) _).times _)).map _
theorem b_toss (a : F.Index) (v) : Blind (Pooled F C C') (tossWire (C := C) (C' := C') a v) := by
  rcases v with b | x
  exacts [b_draw (k := .bit) (g := (·.coin a b)) fun _ _ => rfl, b_held ..]
theorem b_add (a : F.Index) (v) : Blind (Pooled F C C') (addWire (C := C) (C' := C') a v) := by
  rcases v with (b | b) | x
  exacts [b_draw (k := .bit) (g := fun t => parity (t.beta a b)) fun _ _ => rfl, blind_lin (b_toss _), b_held ..]
theorem b_form (x S φ) (h : o.role L x = .kept S φ ∨ (∃ how, o.role L x = .opened S φ how) ∨ ∃ v, o.role L x = .loose S φ v) : Blinds (Pooled F C C') φ := by
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases x <;> simp only [Order.role] at h <;> split_ifs at h <;> cases h
  · exact blind_quad (b_make _ _)
  · exact blind_quad (b_carry _ _)
  · exact blind_quad (b_gate _ _)
  · exact blind_quad (b_toss _)
  · exact blind_quad (b_add _)
  · exact blind_squared (b_draw fun _ _ => rfl)
  · exact blind_squared (b_draw fun _ _ => rfl)
  · exact ⟨(blind_quad (b_gate _ _)).1, List.forall_mem_cons.2 ⟨b_draw fun _ _ => rfl, (blind_quad (b_gate _ _)).2⟩⟩
  · refine ⟨?_, fun y hy => ?_⟩
    · simp only [coverForm, List.forall_mem_map]
      exact fun i _ => ⟨b_nonce .., (blind_last _ _).times _⟩
    · cases List.mem_singleton.1 hy; exact (b_draw fun _ _ => rfl).times _
  · exact blind_squared (b_draw fun _ _ => rfl)
  · refine ⟨nofun, List.forall_mem_cons.2 ⟨b_draw fun _ _ => rfl, fun y hy => ?_⟩⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact (b_lifted (b_draw fun _ _ => rfl) _).map _
  · refine ⟨?_, nofun⟩
    simp only [lowForm, List.forall_mem_map]
    refine fun m _ => ⟨blind_last _ _, blind_total ?_⟩
    simp only [List.forall_mem_map]
    exact fun i _ => (b_core ..).map _
  · refine ⟨fun y hy => ?_, nofun⟩
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨blind_last _ _, blind_total fun z hz => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact (b_top ..).map _⟩
/-- **No program reads the part `pool` but in a late read.** -/
theorem ignores : Ignores (Pooled F C C') (o.program' L) where
  mask _ a _ := by rintro ⟨π, rfl⟩; rfl
  input x j v h y z n := by
    change o.role L x = _ at h
    cases x <;> simp only [Order.role] at h <;> split_ifs at h <;> cases h
    rename_i c i _
    funext e; exact congrArg (fun v => spell (larger v) i) (mine_eq n (g := (·.xi c)) fun _ _ => rfl)
  note x j v h y z n := by
    change o.role L x = _ at h
    cases x <;> simp only [Order.role] at h <;> split_ifs at h <;> cases h
    rfl
  form := b_form
  sum x S a ws c b h := by
    change o.role L x = _ at h
    cases x <;> simp only [Order.role] at h <;> split_ifs at h <;> cases h
    refine ⟨fun j y z n => ?_, fun w hw => ?_⟩
    · funext e' y'
      have e (d h i b) : Frame.mine y (·.dither d h i b) = Frame.mine z (·.dither d h i b) := mine_eq n fun _ _ => rfl
      simp only [ownTerm, n.2.1, e]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
      exact (b_core ..).map _
  claim c j φ h := by
    change ite _ _ _ = _ at h
    split_ifs at h; cases h
    exact blind_quad fun _ => b_held ..
  out s n u h := by
    change o.out s n = _ at h
    unfold Order.out at h
    split at h <;> split_ifs at h <;> cases h
    exacts [b_kept .., b_top .., blind_lin (b_add _), b_core .., (b_core ..).add (blind_const _ _), b_nonce .., (b_draw fun _ _ => rfl).add (blind_const _ _),
      b_draw (k := .wide) (g := (·.mask _)) fun _ _ => rfl, b_mask (k := .low) (· (.tagLow _ _)), b_mask (k := .high) (· (.tagTop _ _))]
  bit _ _ _ := b_held ..
  side c := by
    change Blind _ (ite _ _ _)
    split
    exacts [b_dealt _, blind_none rfl]
  early _ _ _ := rfl
  sealed x := by
    rw [show (o.program' L).role x = o.role L x from rfl]
    cases x <;> simp only [Order.role] <;> split_ifs <;> trivial

end MoulinCores.Run.Unseen
