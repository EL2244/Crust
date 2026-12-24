import MoulinCores.Proof.Engine.First.Tags

/-! # Small facts on the hosts and the relation -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {α β γ : Type} {key : Key}

/-! ## Runs under the oracles -/
/-- The distribution of a run under the random oracles. -/
abbrev law (c : O F C C' α) (T : Tab (ZV F C C')) : PMF (α × Tab (ZV F C C')) := lawWith (ro ν) c T
/-- What one move must give. -/
def Next₂ (N : Counts) (X : F.Rules C C') (key : Key) (a : (α × Left F C C') × Tab (ZV F C C')) (b : (α × Right F C C') × Tab (ZV F C C')) :
    Prop := a.1.1 = b.1.1 ∧ Rel N X key (a.1.2, a.2) (b.1.2, b.2)
theorem agree_of {x : F.Turn (F.setting C C').Adv} (h : ∀ s f c W V y T, Rel N X key ((s, f), T) ((c, W, V, y), T) →
    Coupled (Next₂ N X key) 1 0 (law (lateLeft N X key x (s, f)) T) (law (served N key (lateMove N X) x (c, W, V, y)) T)) :
    Agree N X key x := by
  rintro ⟨⟨s, f⟩, T⟩ ⟨⟨c, W, V, y⟩, T'⟩ R
  obtain rfl : T = T' := R.tables
  exact Coupled.map (h s f c W V y T R)
/-- The table keeps its values. -/
def Grows (T T' : Tab (ZV F C C')) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.refl (T : Tab (ZV F C C')) : Grows T T := fun _ _ h => h
theorem Grows.trans {T T' T'' : Tab (ZV F C C')} (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z v h => b z v (a z v h)
theorem ro_keeps {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r} (hr : r ∈ (ro ν z T).support) :
    (∀ z v, T z = some v → r.2 z = some v) ∧ r.2 z = some r.1 := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    refine ⟨fun z' v' e => ?_, by dsimp only; rw [update_self]⟩
    dsimp only
    rwa [update_of_ne (by rintro rfl; simp [h] at e)]
  · rw [ro_some ν h, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨fun _ _ e => e, h⟩
theorem ro_grows {z : Z F C C'} {T : Tab (ZV F C C')} {r} (hr : r ∈ (ro ν z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := ro_keeps hr
theorem law_grows (c : O F C C' α) {T : Tab (ZV F C C')} : ∀ r ∈ (law c T).support, Grows T r.2 :=
  lawWith_inv (h := ro ν) (Inv := Grows T) (fun _ _ a _ hr => a.trans (ro_grows hr).1) c (.refl T)
theorem Sound.grow {s₁ f} {T T' : Tab (ZV F C C')} (h : Sound X s₁ f T) (g : Grows T T') : Sound X s₁ f T' :=
  { h with request := fun rid B e => let ⟨o, a, b, c, d, t, u⟩ := h.request rid B e; ⟨o, a, b, c, d, g _ _ t, u⟩ }
theorem Rel.grow {l r} {T T' : Tab (ZV F C C')} (h : Rel N X key (l, T) (r, T)) (g : Grows T T') : Rel N X key (l, T') (r, T') :=
  { h with tables := rfl, sound := h.sound.grow g, copy := h.copy.grow g }
theorem law_pure (a : α) (T : Tab (ZV F C C')) : law (pure a : O F C C' α) T = .pure (a, T) := rfl
theorem law_bind (c : O F C C' α) (k : α → O F C C' β) (T) : law (c >>= k) T = (law c T).bind fun r => law (k r.1) r.2 := lawWith_seq ..
theorem law_map (g : α → β) (c : O F C C' α) (T) : law (g <$> c) T = (law c T).map fun r => (g r.1, r.2) := lawWith_map ..
theorem law_sample (μ : PMF α) (T : Tab (ZV F C C')) : law (sample μ : O F C C' α) T = μ.map (·, T) := rfl
theorem law_sample_bind (μ : PMF α) (k : α → O F C C' β) (T) : law (sample μ >>= k) T = μ.bind fun a => law (k a) T := rfl
/-- One piece of code on both sides, followed by coupled code. -/
theorem coupled_same {R : β × Tab (ZV F C C') → γ × Tab (ZV F C C') → Prop} (c : O F C C' α) {k : α → O F C C' β} {k' : α → O F C C' γ} {T}
    (h : ∀ r ∈ (law c T).support, Grows T r.2 → Coupled R 1 0 (law (k r.1) r.2) (law (k' r.1) r.2)) :
    Coupled R 1 0 (law (c >>= k) T) (law (c >>= k') T) := by
  rw [law_bind, law_bind]; exact coupled_binds _ fun r hr => h r hr (law_grows c r hr)
theorem coupled_same_map {R : β × Tab (ZV F C C') → γ × Tab (ZV F C C') → Prop} (c : O F C C' α) {g : α → β} {g' : α → γ} {T}
    (h : ∀ r ∈ (law c T).support, Grows T r.2 → R (g r.1, r.2) (g' r.1, r.2)) : Coupled R 1 0 (law (g <$> c) T) (law (g' <$> c) T) := by
  rw [law_map, law_map]; exact coupled_maps _ fun r hr => h r hr (law_grows c r hr)

/-! ## Ports -/
section Ports
variable {Q : Type} {A : Q → Type}
@[simp] theorem port_pure (a : α) : port (F := F) (pure a : Prog Q A α) = pure a := rfl
@[simp] theorem port_bind (c : Prog Q A α) (k : α → Prog Q A β) : port (F := F) (c >>= k) = port c >>= fun a => port (k a) := via_bind ..
@[simp] theorem port_map (g : α → β) (c : Prog Q A α) : port (F := F) (g <$> c) = g <$> port c := via_map ..
@[simp] theorem port_sample (μ : PMF α) : port (F := F) (sample μ : Prog Q A α) = sample μ := rfl
theorem port_ite (P : Prop) [Decidable P] (c c' : Prog Q A α) : port (F := F) (if P then c else c') = if P then port c else port c' :=
  apply_ite ..
end Ports
/-- A call of the engine's hash. -/
def engineHash (z : (F.setting C C').Hash) : O F C C' (Hash.Ans _ z) := call (R := ZV F C C') (.inl (.inl z))
theorem port_call (z : (F.setting C C').Hash) : port (F := F) (call z : Prog _ (Hash.Ans _) _) = engineHash z := via_call ..
theorem law_engineHash (z : (F.setting C C').Hash) (T) : law (engineHash z) T = ro ν (.inl (.inl z)) T := lawWith_call ..
/-- Code that calls `H` and the oracles after the message. -/
def outer {Q : Type} {A : Q → Type} (c : With (R := F.rings) Bytes (fun _ => Out) α) : F.Code Q A α :=
  c.via fun | .inl z => hashed z | .inr z => look z

/-! ## The left side -/
section Left
variable (f : (F.setting C C').Func)
@[simp] theorem serveRuns_pure (a : α) : serveRuns X (pure a) f = pure (a, f) := rfl
@[simp] theorem serveRuns_bind (c) (k : α → F.Code _ _ β) : serveRuns X (c >>= k) f = serveRuns X c f >>= fun r => serveRuns X (k r.1) r.2 :=
  serve_seq ..
@[simp] theorem serveRuns_map (g : α → β) (c) : serveRuns X (g <$> c) f = (fun r => (g r.1, r.2)) <$> serveRuns X c f := serve_map ..
@[simp] theorem serveRuns_sample (μ : PMF α) : serveRuns X (sample μ) f = (·, f) <$> sample μ := rfl
theorem serveRuns_ite (P : Prop) [Decidable P] (c c' : F.Code _ _ α) :
    serveRuns X (if P then c else c') f = if P then serveRuns X c f else serveRuns X c' f := by split_ifs <;> rfl
@[simp] theorem serveRuns_hashed (z : Bytes) : serveRuns X (hashed z) f = (·, f) <$> hashed z := serve_call ..
@[simp] theorem serveRuns_look (z : Wire.Table F.rings) : serveRuns X (look z) f = (·, f) <$> look z := serve_call ..
theorem serveRuns_user (u : (F.setting C C').User) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inl u))) f = port (user X.profile u f) := by
  rw [port, via_call]; exact serve_call ..
theorem serveRuns_adversary (z : (F.setting C C').Adv) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inr z))) f = port (adv X z f) := by
  rw [port, via_call]; exact serve_call ..
theorem serveRuns_outer (c : With (R := F.rings) Bytes (fun _ => Out) α) : serveRuns X (outer c) f = (·, f) <$> outer c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [outer, via_bind, via_sample, serveRuns_bind, serveRuns_sample, _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih]
  | hc x k ih =>
    rcases x with x | x <;>
      (simp only [outer, via_bind, via_call, serveRuns_bind, serveRuns_hashed, serveRuns_look, _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih])
/-- A step of the book whose ideal steps are refused. -/
def refused {Q : Type} {A : Q → Type} (c : MoulinCores.Code p α) : F.Code Q A α := c.via fun | .inl z => hashed z | .inr z => pure z.refuse
theorem serveRuns_refused (c : MoulinCores.Code p α) : serveRuns X (refused c) f = (·, f) <$> refused c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [refused, via_bind, via_sample, serveRuns_bind, serveRuns_sample, _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih]
  | hc x k ih =>
    rcases x with x | x <;>
      (simp only [refused, via_bind, via_call, serveRuns_bind, serveRuns_hashed, pure_bind, _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih])
/-- A call of the adversary's side other than an entry. -/
theorem left_engine (z : (F.setting C C').Adv) (hz : ∀ j m e o, z ≠ .enter j m e o) (s : F.Home C C') :
    left N X key (.engine z) (s, f) = (fun r => (r.1, s, r.2)) <$> port (adv X z f) := by
  have : (F.runPorts C C').pass z = call (R := Both.Ans _) (Sum.inr z) := by cases z <;> first | rfl | exact (hz _ _ _ _ rfl).elim
  simp only [left, turnWith, Frame.turn, this, serveRuns_map, Functor.map_map]
  exact congrArg _ (serveRuns_adversary f z)
theorem left_enter (j m e o) (s : F.Home C C') : left N X key (.engine (.enter j m e o)) (s, f) =
    (fun r => (r.1, s, r.2)) <$> port (adversary X.matching (.enter j m e o) { f with entry := put f.entry j m (some fun _ => ()) }) := by
  have : (F.runPorts C C').pass (.enter j m e o) = call (R := Both.Ans _) (Sum.inl (User.give (G := F.setting C C') j m fun _ => ())) >>= fun _ =>
    call (R := Both.Ans _) (Sum.inr (Adv.enter (G := F.setting C C') j m e o)) := rfl
  simp only [left, turnWith, Frame.turn, this, port_bind, serveRuns_map, serveRuns_bind, Functor.map_map]
  erw [serveRuns_user]
  exact congrArg _ (serveRuns_adversary _ _)
end Left

/-! ## The right side -/
section Right
variable (w : Wire.State (R := F.rings))
@[simp] theorem serveWire_pure (a : α) : serveWire (C := C) (C' := C') N key (pure a) w = pure (a, w) := rfl
@[simp] theorem serveWire_bind (c : F.Relay C C' α) (k : α → F.Relay C C' β) :
    serveWire N key (c >>= k) w = serveWire N key c w >>= fun r => serveWire N key (k r.1) r.2 := serve_seq ..
@[simp] theorem serveWire_map (g : α → β) (c : F.Relay C C' α) :
    serveWire N key (g <$> c) w = (fun r => (g r.1, r.2)) <$> serveWire N key c w := serve_map ..
@[simp] theorem serveWire_sample (μ : PMF α) : serveWire (C := C) (C' := C') N key (sample μ) w = (·, w) <$> sample μ := rfl
theorem serveWire_ite (P : Prop) [Decidable P] (c c' : F.Relay C C' α) :
    serveWire N key (if P then c else c') w = if P then serveWire N key c w else serveWire N key c' w := by split_ifs <;> rfl
@[simp] theorem serveWire_hash (z : Bytes) : serveWire (C := C) (C' := C') N key (relay (.inl z)) w = (·, w) <$> hashed z := serve_call ..
theorem serveWire_move (x : Wire.Move F.rings) : serveWire (C := C) (C' := C') N key (relay (.inr x)) w = outer (Draws.move C C'.1 N key x w) :=
  serve_call ..
theorem serveWire_inner (c : Prog (F.setting C C').Hash (Hash.Ans _) α) : serveWire N key (inner c) w = (·, w) <$> port c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih =>
    simp only [Frame.inner, via_bind, via_sample, serveWire_bind, serveWire_sample, port_bind, port_sample, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
  | hc x k ih =>
    have e : serveWire N key (call (R := Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _)) (.inr x) : F.Relay C C' _) w = (·, w) <$> port (call x) :=
      serve_call ..
    simp only [Frame.inner, via_bind, via_call, serveWire_bind, e, port_bind, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
/-- The translator's own copy of a step of the book. -/
theorem serveWire_refused (c : MoulinCores.Code p α) : serveWire (C := C) (C' := C') N key
    (c.via fun | .inl z => relay (.inl z) | .inr z => pure z.refuse) w = (·, w) <$> refused c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [refused, via_bind, via_sample, serveWire_bind, serveWire_sample, _root_.map_bind, bind_map_left] at ih ⊢; simp only [ih]
  | hc x k ih =>
    rcases x with x | x
    · simp only [refused, via_bind, via_call, serveWire_bind, _root_.map_bind] at ih ⊢
      erw [serveWire_hash]
      simp only [bind_map_left, ih]
    · exact ih _
end Right
/-- The noise that the game records at an entry. -/
def yAfter (x : MoulinCores.Call p) (V V' : Vault p) (y : Name → p.Party → Vec 5 Fq) : Name → p.Party → Vec 5 Fq := match x with
  | .act n (.enter i j ..) => update y (n, i) (update (y (n, i)) j (y (n, i) j + modq ((V'.tries (n, i)).noise.1 - (V.tries (n, i)).noise.1)))
  | _ => y
theorem yAfter_same (x : MoulinCores.Call p) (V : Vault p) (y) : yAfter x V V y = y := by
  unfold yAfter; split
  · have : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
    simp [this]
  · rfl
/-- A call whose step of the book calls nothing, and that sends no message. -/
theorem ideal_pure {x : MoulinCores.Call p} {named} {W : Desk F.rings} {V y r B} (ha : W.Admits N x)
    (h : Book.step C N x W.book = pure (r, B)) (hn : (W.note named (unmarked _) B x r).2 = none) (hx : NoEntry x := by trivial) :
    serveWire (C := C) (C' := C') N key (ideal' x named) (W, V, y) = pure (r, (W.note named (unmarked _) B x r).1, V, y) := by
  have e := yAfter_same x V y
  rw [ideal', serveWire_map, serveWire_move, Draws.other _ _ _ _ _ _ _ _ hx, Wire.move, if_pos ha, h]
  rcases hW : W.note named (unmarked _) B x r with ⟨W', o⟩
  rw [hW] at hn; subst hn
  simp only [serve_pure, pure_bind, hW, Option.bind_none, outer, via_pure, map_pure]
  refine congrArg (fun y => (pure (r, W', V, y) : O F C C' _)) (Eq.trans ?_ e)
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> rfl
/-- A call whose step of the book makes one ideal step ahead of the message, and that sends no message. -/
theorem ideal_vault {x : MoulinCores.Call p} {named} {W : Desk F.rings} {V y} {z : Ask p} {g : z.Reply → x.Reply × Book p} (ha : W.Admits N x)
    (h : Book.step C N x W.book = g <$> vault z) (hz : Ask.Ahead z) (hn : ∀ a, (W.note named (unmarked _) (g a).2 x (g a).1).2 = none)
    (hx : NoEntry x := by trivial) :
    serveWire (C := C) (C' := C') N key (ideal' x named) (W, V, y) = (fun a : z.Reply × Vault p =>
      ((g a.1).1, (W.note named (unmarked _) (g a.1).2 x (g a.1).1).1, a.2, yAfter x V a.2 y)) <$> sample (Vault.answer key z V) := by
  rw [ideal', serveWire_map, serveWire_move, Draws.other _ _ _ _ _ _ _ _ hx, Wire.move, if_pos ha, h]
  simp only [serve_map, vault, serve_call, if_pos hz, bind_map_left, outer, via_bind, via_sample, _root_.map_bind]
  rw [← bind_pure_comp]
  refine congrArg _ (funext fun a => ?_)
  have := hn a.1
  rcases hW : W.note named (unmarked _) (g a.1).2 x (g a.1).1 with ⟨W', o⟩
  rw [hW] at this; subst this
  simp only [Option.bind_none, via_pure, map_pure]
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> rfl
/-- An entry with no move. -/
theorem ideal_enter {n i j E} {W : Desk F.rings} {V y} {g : Vec 6 Fq → Option (Vec 6 Fq) × Book p}
    (h : Book.step C N (.act n (.enter i j E 0)) W.book = g <$> vault (.enter (n, i) j E 0)) :
    serveWire (C := C) (C' := C') N key (ideal' (.act n (.enter i j E 0))) (W, V, y) = (fun a : Vec 6 Fq × Vault p =>
      ((g a.1).1, { W with book := (g a.1).2 }, a.2, noted y (n, i) j V a.2)) <$> sample (Vault.sampled (Draws.law p) key (.enter (n, i) j E 0) V) := by
  rw [ideal', serveWire_map, serveWire_move, Draws.enter, moveWith, h]
  simp only [serve_map, vault, serve_call, sampling, outer, via_map, via_sample, Functor.map_map]

/-! ## Names -/
theorem At.unique {s : F.Home C C'} {f name n o rid B o' rid' B'} (a : At s f name n o rid B) (b : At s f name n o' rid' B') :
    o = o' ∧ rid = rid' ∧ B = B' := by
  obtain rfl : rid = rid' := Option.some.inj (a.2.1.symm.trans b.2.1)
  exact ⟨Option.some.inj (a.1.symm.trans b.1), rfl, Option.some.inj (a.2.2.1.symm.trans b.2.2.1)⟩
/-- A request has one name. -/
theorem Sound.one_name {s₁ f T rid rid' B B'} (h : Sound X s₁ f T) (a : f.records rid = some B) (b : f.records rid' = some B')
    (e : B.x = B'.x) : rid = rid' := by
  obtain ⟨-, -, -, -, -, t, -⟩ := h.request rid B a
  obtain ⟨-, -, -, -, -, t', -⟩ := h.request rid' B' b
  rw [e] at t; exact Option.some.inj (t.symm.trans t')
theorem Names.number {s : F.Home C C'} {f name n o} (h : Names N s f name) (e : s.orders[n]? = some o) : s.number o = n := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact h.orders.1.idxOf_getElem n hn
/-- The record of a listed request stands at its number. -/
theorem Names.at {s : F.Home C C'} {f name s₁ T rid B o} (h : Names N s f name) (hs : Sound X s₁ f T) (ho : o ∈ s.orders)
    (a : f.records rid = some B) (e : B.x = .inl o) : At s f name (s.number o) o rid B := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem ho
  obtain ⟨rid', B', b⟩ := h.named n o hn
  obtain rfl := hs.one_name a b.2.2.1 (e.trans b.2.2.2.symm)
  obtain rfl := Option.some.inj (a.symm.trans b.2.2.1)
  rwa [h.number hn]
/-- One name has one number. -/
theorem At.number {s : F.Home C C'} {f name n n' o o' rid B B'} (h : Names N s f name) (a : At s f name n o rid B)
    (b : At s f name n' o' rid B') : n = n' := by
  obtain rfl := Option.some.inj (a.2.2.1.symm.trans b.2.2.1)
  obtain rfl := Sum.inl.inj (a.2.2.2.symm.trans b.2.2.2)
  exact (h.number a.1).symm.trans (h.number b.1)
theorem Names.request_at {s : F.Home C C'} {f name} {n : ℕ} {o} (h : Names N s f name) (e : s.orders[n]? = some o) :
    ∃ r, s.desk.book.requests[n]? = some r :=
  ⟨_, List.getElem?_eq_getElem (h.orders.2 ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
theorem Twin.record {s₁} {f f' : (F.setting C C').Func} (h : Twin s₁ f f') {rid B} (e : f.records rid = some B) :
    ∃ B', f'.records rid = some B' ∧ RecRel B B' := by
  have := h.records rid
  rw [e] at this
  generalize f'.records rid = o at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem Twin.record_none {s₁} {f f' : (F.setting C C').Func} (h : Twin s₁ f f') {rid} (e : f.records rid = none) : f'.records rid = none := by
  have := h.records rid
  rw [e] at this
  generalize f'.records rid = o at this
  cases this; rfl
theorem RecRel.joined {B B' : (F.setting C C').Record} (h : RecRel B B') : B.Joined ↔ B'.Joined := by
  simp only [Record.Joined, h.req, h.priv, Option.isSome_map]
theorem StandRel.refl (a : (F.setting C C').Stand) : StandRel a a := by cases a <;> simp [StandRel]
/-- A state other than a pass stands on both sides. -/
theorem StandRel.eq {a b : (F.setting C C').Stand} (h : StandRel a b) (n : (∀ o, a ≠ .passed o) ∨ ∀ o, b ≠ .passed o) : a = b := by
  cases a <;> cases b <;> simp_all [StandRel]
/-! ## Fitted streams -/
section Fit
variable {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {rid : F.Dg} {B : (F.setting C C').Record}
theorem run_loose {G : Setting} [G.Chosen] (P : G.Program) (h h' x named) {y} (l : P.Loose y) : ∀ r, P.run h' x named r y = P.run h x named r y
  | 0 => rfl
  | r + 1 => by
    have n : ¬ P.Formed y := by obtain ⟨_, _, _, e⟩ := l; simp [Program.Formed, e]
    simp only [Program.run, if_neg n, run_loose P h h' x named l r]
/-- A run does not read the masks of loose places. -/
theorem Sound.run_near (vl : ValuesLoose) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) {t t' : F.Streams}
    (n : Near B.req.prog t t') (x) : B.run t' x = B.run t x ∧
    (∀ k m, k ≠ .low → k ≠ .high → B.outputs t' x rid k m = B.outputs t x rid k m) ∧
    ∀ y, B.req.prog.Loose y → B.req.prog.truth (B.hand t') (B.privs x) (B.run t' x) y + ∑ U, (t' U).2 y =
      B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) y + ∑ U, (t U).2 y := by
  obtain ⟨o, -, b, q, -, -, fair, -⟩ := S.request rid B e
  have fair := fair t
  have hh : B.hand t' = { B.hand t with t := t' } := rfl
  unfold Record.outputs Record.run
  rw [hh]
  have ht : (B.hand t).t = t := rfl
  generalize B.hand t = h at fair ht
  subst ht
  rw [q] at fair n ⊢
  obtain ⟨u, v, w⟩ := (vl p F C C' X o s₁ h (B.privs x) B.named B.stage G b fair).1 t' n
  refine ⟨funext fun y => (Classical.em _).elim (fun l => run_loose _ _ _ _ _ l _) (u y), fun k m a c => ?_, w⟩
  change (o.out k m).map _ = (o.out k m).map _
  rcases z : o.out k m with _ | d
  · rfl
  · exact congrArg (fun y => some (_, y)) (v k m d a c z)
theorem Sound.outputs_fit (vl : ValuesLoose) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (t x) {k} (m) (a : k ≠ .low := by nofun)
    (c : k ≠ .high := by nofun) : B.outputs (fit t B rid) x rid k m = B.outputs t x rid k m := (S.run_near vl G e (near_fit t B rid) x).2.1 k m a c
/-- A pass on fitted streams gives the same, but for the masks. -/
theorem Sound.result_fit (vl : ValuesLoose) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (t x j g got y) :
    (B.result (fit t B rid) x rid j g got y).shown = (B.result t x rid j g got y).shown ∧
    ∀ k m, k ≠ .low → k ≠ .high → (B.result (fit t B rid) x rid j g got y).held k m = (B.result t x rid j g got y).held k m := by
  obtain ⟨u, v, -⟩ := S.run_near vl G e (near_fit t B rid) x
  refine ⟨congrArg (B.req.prog.showing j · got) u, fun k m a c => ?_⟩
  · have := v k m a c
    simp only [Record.outputs, Record.result] at this ⊢
    rcases z : B.req.prog.out k m with _ | d
    · rfl
    · rw [z] at this
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at this ⊢
      rw [this]
end Fit
@[simp] theorem graft_key (B B' : Book p) : (graft B B').key = B.key := rfl
@[simp] theorem graft_requests (B B' : Book p) : (graft B B').requests = B.requests := rfl
@[simp] theorem graft_status (B B' : Book p) : (graft B B').status = B.status := rfl
@[simp] theorem graft_held (B B' : Book p) : (graft B B').held = B.held := rfl
@[simp] theorem graft_phase (B B' : Book p) : (graft B B').phase = B.phase := rfl
@[simp] theorem graft_rounded (B B' : Book p) : (graft B B').rounded = B.rounded := rfl
theorem graft_graft (B B' B'' : Book p) : graft B (graft B' B'') = graft B B'' := rfl
end Over

end MoulinCores.Run
