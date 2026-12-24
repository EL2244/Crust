import OutsideTables.Proof.Wire.Ends.Macs.Tools
import OutsideTables.Proof.Use.Local

/-! # A Take passes on commitments that were not sent only by a guess of a MAC -/
noncomputable section
namespace OutsideTables.Wire.Ends.Macs
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Blur coupled_maps coupled_binds)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β σ : Type} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}

/-! ## Code that reads no MAC -/
def macCell (b : Name) (a : p.Helper) (j : p.Holder) (s : Sealed p) : U R := .inr (.inr (.mac b a j s))
def NoMac (z : U R) : Prop := ∀ b a j s, z ≠ macCell b a j s
def Other (z : Bytes ⊕ Table R) : Prop := ∀ b a j s, z ≠ .inr (.mac b a j s)
abbrev Wired (R : Rings p) := With R Bytes fun _ => Out
theorem tables_bind (c : Wired R α) (f : α → Wired R β) : tables (c >>= f) = tables c >>= fun a => tables (f a) := via_bind ..
theorem tables_map (c : Wired R α) (f : α → β) : tables (f <$> c) = f <$> tables c := via_map ..
theorem tables_mac (b a j s) : tables (R := R) (look (.mac b a j s)) = call (R := UV R) (macCell b a j s) := by
  simp only [tables, look, via_call, cells, cellOf, mine]; rfl
theorem tables_does {Φ : α → Prop} {c : Wired R α} (h : Does Other Φ c) : Does NoMac Φ (tables c) := h.via fun z hz => by
  rcases z with z | z
  · exact .call fun _ _ _ _ => nofun
  · cases z with
    | mac b a j s => exact (hz b a j s rfl).elim
    | _ => exact ⟨fun _ _ _ _ => nofun, fun _ => trivial⟩
theorem pure_does (a : α) : Does Other (fun _ => True) (pure a : Wired R α) := trivial
theorem mac_does {P : U R → Prop} {b a j s} (h : P (macCell b a j s)) : Does P (fun _ => True) (tables (R := R) (look (.mac b a j s))) := tables_mac (R := R) b a j s ▸ .call h
theorem look_does {z : Table R} (h : ∀ b a j s, z ≠ .mac b a j s := by intro _ _ _ _ e; cases e) : Does Other (fun _ => True) (look z : Wired R _) :=
  .call fun b a j s e => h b a j s (Sum.inr.inj e)
variable (Cs) in
/-- Nobody has handed off, and the book has made moves. -/
def Grows (W W' : Desk R) : Prop := W'.handed = W.handed ∧ (W.book.Local Cs → W.book.Stays Cs W'.book ∧ W'.book.Local Cs)
theorem Grows.refl (W : Desk R) : Grows Cs W W := ⟨rfl, fun h => h.next (Q := 0) (G := fun _ => True) (.quiet .same)⟩
theorem Grows.trans {W W' W'' : Desk R} (a : Grows Cs W W') (b : Grows Cs W' W'') : Grows Cs W W'' :=
  ⟨b.1.trans a.1, fun h => ⟨(a.2 h).1.trans (b.2 (a.2 h).2).1, (b.2 (a.2 h).2).2⟩⟩
theorem booked_does (gate x) (s : Desk R × Vault p) : Does Other (fun r => Grows Cs s.1 r.2.1) (Wire.booked C Cs cap key gate x s) := by
  refine .map (.serve (fun z V => ?_) (Book.step_next gate x s.1.book) _) fun r h => ⟨rfl, fun l => l.next h⟩
  rcases z with z | z
  · exact .map (.call fun _ _ _ _ => nofun) fun _ _ => trivial
  · exact .ite (fun _ => .sample _) fun _ => trivial
theorem send_does (j l) : Does Other (fun _ => True) (send C Cs j l : Wired R _) := by
  unfold send; repeat' first | exact look_does | exact trivial | exact Does.sample _ | refine Does.each fun _ => ?_ | refine Does.ite (fun _ => ?_) fun _ => ?_ | refine Does.seq ?_ fun _ => ?_
theorem sending_does (x e) (s : Desk R × Vault p) : Does Other (fun r => Grows Cs s.1 r.2.1) (Wire.sending C Cs cap key x e s) := by
  refine (booked_does True x s).bind fun r h => ?_
  dsimp only
  rcases sends r.2.1.book e x r.1 with _ | y
  exacts [h, .map (send_does ..) fun _ _ => h]
theorem points_does (V ν b a) : Does Other (fun _ => True) (points C' key V ν b a : Wired R _) := by
  unfold points; repeat' first | exact look_does | exact trivial | exact Does.sample _ | refine Does.each fun _ => ?_ | refine Does.ite (fun _ => ?_) fun _ => ?_ | refine Does.seq ?_ fun _ => ?_
theorem gift_does (m ν M a S n y) : Does Other (fun _ => True) (gift C Cs m ν M a S n y : Wired R _) := by
  unfold gift; repeat' first | exact look_does | exact trivial | exact Does.sample _ | refine Does.each fun _ => ?_ | refine Does.ite (fun _ => ?_) fun _ => ?_ | refine Does.seq ?_ fun _ => ?_
theorem sealing_does (ν a S n) : Does Other (fun _ => True) (sealing Cs ν a S n : Wired R _) := by
  unfold sealing; repeat' first | exact look_does | exact trivial | exact Does.sample _ | refine Does.each fun _ => ?_ | refine Does.ite (fun _ => ?_) fun _ => ?_ | refine Does.seq ?_ fun _ => ?_
theorem rows_does {z : Home p} (f : Streams R → β) : Does Other (fun _ => True) (f <$> look (.rows z) : Wired R _) := Does.map look_does fun _ _ => trivial
theorem move_does {x : Move R} (h : ∀ a b ν, x ≠ .hand a b ν) (h' : ∀ j b w c m, x ≠ .take j b w c m) (s : Desk R × Vault p) :
    Does Other (fun r => Grows Cs s.1 r.2.1) (move C C' Cs cap key x s) := by
  cases x with
  | hand => exact (h _ _ _ rfl).elim
  | take => exact (h' _ _ _ _ _ rfl).elim
  | oracle z => exact .map look_does fun _ _ => .refl _
  | key named =>
    refine (booked_does True .key s).bind fun r h => ?_
    show Grows Cs s.1 (if _ then _ else _)
    split_ifs; exacts [h, h]
  | enrol a S => exact .ite (fun _ => (points_does ..).seq fun _ => .map (rows_does _) fun _ _ => .refl _) fun _ => .refl _
  | seeds j n e =>
    refine Does.seq ?_ fun ok => booked_does (C := C) (Cs := Cs) (cap := cap) (key := key) ok (.seeds j n e) s
    unfold seedsHold; rcases s.1.book.lists j n with _ | o
    exacts [trivial, .map (.each fun _ => look_does) fun _ _ => trivial]
  | answer j n i e => exact .map (sending_does ..) fun _ h => h
  | «show» j n i b κ =>
    refine Does.seq ?_ fun ok => booked_does (C := C) (Cs := Cs) (cap := cap) (key := key) ok (.show j n i b) s
    unfold tokensHold; rcases s.1.shown j n i b with _ | o
    exacts [trivial, .map (.each fun _ => look_does) fun _ _ => trivial]
  | call x => exact .ite (fun _ => sending_does ..) fun _ => .refl _
/-- A hand-off draws the MACs on its own commitments alone. -/
theorem hand_cells {m ν M a noise b x} {T : Tab (UV R)} {r} (hr : r ∈ (lawWith (ro (law R)) (tables (hand C Cs m ν M a noise b x)) T).support) (b' a' j s) :
    r.2 (macCell b' a' j s) = T (macCell b' a' j s) ∨ b' = b ∧ a' = a ∧ s = r.1.sealed := by
  simp only [hand, tables_bind] at hr
  obtain ⟨g, hg, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨k, hk, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have n : ¬ NoMac (macCell (R := R) b' a' j s) := fun h => h _ _ _ _ rfl
  have e₁ := (Does.run (Φ := fun _ => True) (tables_does <| .each fun _ => .ite (fun _ => (Does.sample _).seq fun _ => gift_does ..) fun _ => pure_does _) hg).2 _ n
  have e₂ := (Does.run (Φ := fun _ => True) (tables_does <| .each fun _ => .ite (fun _ => rows_does _) fun _ => pure_does _) hk).2 _ n
  have e₃ := (Does.run (Φ := fun _ => True) (tables_does <| .each fun _ => .ite (fun _ => sealing_does ..) fun _ => pure_does _) hc).2 _ n
  refine or_iff_not_imp_right.2 fun ne => ?_
  rw [← e₁, ← e₂, ← e₃]
  rw [tables, via_each] at hu
  refine ((Does.each (P := (· ≠ macCell b' a' j s)) fun i => ?_).run hu).2 _ (not_not.2 rfl)
  split_ifs
  · exact mac_does fun e => ne (by cases e; exact ⟨rfl, rfl, rfl⟩)
  · trivial

/-! ## Takes that cannot go on read no MAC -/
/-- The batch is live at the signer. -/
def Live (W : Desk R) (j : p.Holder) (b : Name) : Prop := b ∈ W.book.live j ∧ W.book.key ≠ none
theorem booked_dead {s : Desk R × Vault p} {j b} (h : ¬ Live s.1 j b) (gate w c) :
    Wire.booked C Cs cap key gate (.take j b w c) s = Wire.booked C Cs cap key False (.take j b w c) s := by
  suffices Book.step C Cs cap gate (.take j b w c) s.1.book = Book.step C Cs cap False (.take j b w c) s.1.book by simp only [Wire.booked, this]
  unfold Book.step
  rcases e : s.1.book.key with _ | k
  · rfl
  · simp only [Book.act, if_neg fun a => h ⟨a, by simp [e]⟩]
theorem booked_live {s : Desk R × Vault p} {j b} (h : Live s.1 j b) (gate w c) : tables (Wire.booked C Cs cap key gate (.take j b w c) s) =
    pure (if gate then (True, { s.1 with book := s.1.book.taken j b w c }, s.2) else (False, { s.1 with book := s.1.book.dropped j b }, s.2)) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 h.2
  have : Book.step C Cs cap gate (.take j b w c) s.1.book = pure (if gate then (True, s.1.book.taken j b w c) else (False, s.1.book.dropped j b)) := by
    unfold Book.step; rw [e]; dsimp only [Book.act]; rw [if_pos h.1]; rfl
  rw [Wire.booked, this]
  split_ifs <;> rfl
variable (C C' Cs cap key)
def wire' : (x : Move R) → Desk R × Vault p → Low R (x.Reply × Desk R × Vault p)
  | .take j b w c m, s => if Live s.1 j b then wireMove C C' Cs cap key (.take j b w c m) s else tables (Wire.booked C Cs cap key False (.take j b w c) s)
  | x, s => wireMove C C' Cs cap key x s
def strict' : (x : Move R) → State R → Low R (x.Reply × State R)
  | .take j b w c m, s => if Live s.desk j b then strictMove C C' Cs cap key (.take j b w c m) s else
      (fun r : Prop × Desk R × Vault p => (r.1, { s with desk := r.2.1, vault := r.2.2 })) <$>
        tables (Wire.booked C Cs cap key False (.take j b w c) (s.desk, s.vault))
  | x, s => strictMove C C' Cs cap key x s
theorem blur_wire (x s) : Blur (law R) (wireMove C C' Cs cap key x s) (wire' C C' Cs cap key x s) := by
  cases x with
  | take j b w c m =>
    simp only [wire']; split_ifs with h
    · exact .refl _
    · simp only [wireMove, move, tables_bind, booked_dead h]; exact .drop _ _
  | _ => exact .refl _
theorem blur_strict (x s) : Blur (law R) (strictMove C C' Cs cap key x s) (strict' C C' Cs cap key x s) := by
  cases x with
  | take j b w c m =>
    simp only [strict']; split_ifs with h
    · exact .refl _
    · simp only [strictMove, booked_dead (s := (s.desk, s.vault)) h]; exact .drop _ _
  | _ => exact .refl _
variable {C C' Cs cap key}
theorem chance_blur {E : Event p α} {P' : Player R α} {k k' : Key → (x : Move R) → σ → Low R (x.Reply × σ)} {s view}
    (h : ∀ key x s, Blur (law R) (k key x s) (k' key x s)) : chance (whole E P' k s view) = chance (whole E P' k' s view) := by
  have b : Blur (law R) (whole E P' k s view) (whole E P' k' s view) := .right _ fun key => .left (.serve (k := hostOf (k key)) (k' := hostOf (k' key)) (fun x s => by
    rcases x with z | x
    exacts [.refl _, h key x s]) P' s) _
  simpa only [bind_pure, chance] using congrArg (· True) (b _ pure fun _ => none)
theorem chance_whole (E : Event p α) (P' : Player R α) (k : Key → (x : Move R) → σ → Low R (x.Reply × σ)) (s view) : chance (whole E P' k s view) =
    mean (ideal Stock.key) fun key => mean (lawWith (under (ro (law R)) (hostOf (k key))) P' (s, fun _ => none)) fun r =>
      lazy (law R) (ending E key r.1 (view r.2.1)) r.2.2 True := by
  rw [chance, whole, Blur.lazy_seq, bind_true, mean_lawWith_sample]
  refine mean_congr _ fun key _ => ?_
  rw [Blur.lazy_seq, bind_true, mean_lawWith_serve]

/-! ## The coupling -/
variable (C Cs) in
/-- A MAC of an honest helper was drawn on commitments that it sent, or for a batch that the signer does not take again. -/
structure Sound (s : State R) (T : Tab (UV R)) : Prop where
  loc : s.desk.book.Local Cs
  given : ∀ a b, s.given b a ≠ none → (a, b) ∈ s.desk.handed
  macs : ∀ b a j c, a ∉ C → T (macCell b a j c) ≠ none → s.given b a = some c ∨ s.desk.book.Past Cs j b ∧ b ∉ s.desk.book.live j
variable (C Cs) in
def Rel (u : (Desk R × Vault p) × Tab (UV R)) (t : State R × Tab (UV R)) : Prop := u = ((t.1.desk, t.1.vault), t.2) ∧ Sound C Cs t.1 t.2
theorem Sound.grows {s : State R} {T T'} (h : Sound C Cs s T) {W V} (g : Grows Cs s.desk W)
    (e : ∀ b a j c, a ∉ C → T' (macCell b a j c) = T (macCell b a j c) ∨ W.book.Past Cs j b ∧ b ∉ W.book.live j) :
    Sound C Cs { s with desk := W, vault := V } T' :=
  ⟨(g.2 h.loc).2, fun a b x => g.1 ▸ h.given a b x, fun b a j c ha x => (e b a j c ha).elim
    (fun y => (h.macs b a j c ha (y ▸ x)).imp id fun z => ⟨(g.2 h.loc).1.past _ _ z.1, ((g.2 h.loc).1.gone _ _ z.1 z.2).1⟩) .inr⟩
theorem plain {s : State R} {T} (h : Sound C Cs s T) {c : Wired R (β × Desk R × Vault p)} (d : Does Other (fun r => Grows Cs s.desk r.2.1) c) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs r.2 r'.2) 1 0 ((lawWith (ro (law R)) (tables c) T).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (ro (law R)) ((fun r => (r.1, ({ s with desk := r.2.1, vault := r.2.2 } : State R))) <$> tables c) T).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [lawWith_map, PMF.map_comp]
  exact coupled_maps _ fun r hr => ⟨rfl, rfl, h.grows ((tables_does d).run hr).1 fun b a j c _ =>
    .inl (((tables_does d).run hr).2 _ fun n => n _ _ _ _ rfl)⟩
theorem step_plain {s : State R} {T} (h : Sound C Cs s T) {x : Move R} (a : ∀ a b ν, x ≠ .hand a b ν) (b : ∀ j b w c m, x ≠ .take j b w c m) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs r.2 r'.2) 1 0 (under (ro (law R)) (wire' C C' Cs cap key) x ((s.desk, s.vault), T))
      (under (ro (law R)) (strict' C C' Cs cap key) x (s, T)) := by
  have := plain h (move_does (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) a b (s.desk, s.vault))
  cases x with
  | hand => exact (a _ _ _ rfl).elim
  | take => exact (b _ _ _ _ _ rfl).elim
  | _ => exact this
theorem step_hand {s : State R} {T} (h : Sound C Cs s T) (a b ν) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs r.2 r'.2) 1 0
    (under (ro (law R)) (wire' C C' Cs cap key) (.hand a b ν) ((s.desk, s.vault), T)) (under (ro (law R)) (strict' C C' Cs cap key) (.hand a b ν) (s, T)) := by
  simp only [under, wire', strict', strictMove, lawWith_map, PMF.map_comp]
  refine coupled_maps _ fun r hr => ⟨rfl, rfl, ?_⟩
  simp only [wireMove, move] at hr
  have same (e : r = ((none, s.desk, s.vault), T)) : Sound C Cs ⟨r.1.2.1, r.1.2.2, s.noise, r.1.1.elim s.given fun u =>
      update s.given b (update (s.given b) a (some u.sealed))⟩ r.2 := by rw [e]; exact h
  rcases ho : s.desk.book.orders b with _ | x
  · rw [ho] at hr; exact same (mem_lawWith_pure.1 hr)
  rw [ho, Option.elim] at hr
  split_ifs at hr with ready
  swap; · exact same (mem_lawWith_pure.1 hr)
  rw [tables_bind] at hr
  obtain ⟨⟨⟨W, V⟩, T₁⟩, h₁, hr⟩ := mem_lawWith_seq.1 hr
  have d₁ := (tables_does (Does.foldlM (Φ := fun t : Desk R × Vault p => Grows Cs s.desk t.1)
    (fun t i g => .map (booked_does ..) fun _ g' => g.trans g') _ (.refl _))).run h₁
  have n (b a j c) : ¬ NoMac (macCell (R := R) b a j c) := fun n => n _ _ _ _ rfl
  dsimp only at hr d₁
  split_ifs at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact h.grows (W := { W with named := _ }) d₁.1 fun _ _ _ _ _ => .inl (d₁.2 _ (n _ _ _ _))
  rw [tables_bind] at hr
  obtain ⟨m, h₂, hr⟩ := mem_lawWith_seq.1 hr
  rw [tables_map] at hr
  obtain ⟨u, h₃, rfl⟩ := mem_lawWith_map.1 hr
  have g := d₁.1.2 h.loc
  have fresh : s.given b a = none := by_contra fun x => ready.2.2.2.1 (h.given a b x)
  refine ⟨g.2, fun a' b' x => ?_, fun b' a' j c ha x => ?_⟩ <;> dsimp only [comp_apply, Option.elim_some] at x ⊢
  · by_cases e : (a', b') = (a, b)
    · exact .inl e
    · refine .inr (d₁.1.1 ▸ h.given a' b' ?_)
      by_cases e' : b' = b
      · subst e'; rwa [update_self, update_of_ne fun y => e (by rw [y])] at x
      · rwa [update_of_ne e'] at x
  · rcases hand_cells h₃ b' a' j c with y | ⟨rfl, rfl, rfl⟩
    · rw [y, ((tables_does (points_does ..)).run h₂).2 _ (n _ _ _ _), d₁.2 _ (n _ _ _ _)] at x
      refine (h.macs b' a' j c ha x).imp (fun z => ?_) fun z => ⟨g.1.past _ _ z.1, (g.1.gone _ _ z.1 z.2).1⟩
      by_cases e' : b' = b
      · subst e'; rwa [update_self, update_of_ne fun y => by rw [y, fresh] at z; cases z]
      · rwa [update_of_ne e']
    · exact .inl (by simp)
theorem macs_eq {W : Desk R} {b x} (ho : W.book.orders b = some x) (j c m) : tables (macsHold C W j b c m) =
    (fun g => m = ∑ a, g a) <$> each p.M fun a => if a ∈ C then pure 0 else tables (R := R) (look (.mac b a j (own c b x a))) := by
  rw [macsHold, ho, Option.elim, tables_map, tables, via_each]
  exact congrArg _ (congrArg _ (funext fun a => via_ite ..))
theorem law_mac (b a j s) : law R (macCell b a j s) = unif Word := by simp only [law, macCell, Cell.law, Own.law]
theorem macs_guess {W : Desk R} {b x} (ho : W.book.orders b = some x) {j c a} (ha : a ∉ C) {T : Tab (UV R)} (e : T (macCell b a j (own c b x a)) = none) (m) :
    mean (lawWith (ro (law R)) (tables (macsHold C W j b c m)) T) (fun r => ind r.1) ≤ (Fintype.card Word : ℝ≥0∞)⁻¹ := by
  rw [macs_eq ho, mean_lawWith_map]
  refine guess (W := Word) (z₀ := macCell b a j (own c b x a)) _ a (fun T e => ⟨fun w => w, ?_⟩) (fun i ne => ?_) T e m
  · rw [if_neg ha, tables_mac, ← law_mac (R := R) b a j (own c b x a)]; exact (lawWith_call ..).trans (ro_none _ e)
  · split_ifs
    · trivial
    · exact mac_does fun e => ne (by cases e; rfl)
theorem step_take {s : State R} {T} (h : Sound C Cs s T) (j b w c m) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs r.2 r'.2) 1
    (Fintype.card Word : ℝ≥0∞)⁻¹ (under (ro (law R)) (wire' C C' Cs cap key) (.take j b w c m) ((s.desk, s.vault), T))
    (under (ro (law R)) (strict' C C' Cs cap key) (.take j b w c m) (s, T)) := by
  simp only [under, wire', strict']
  split_ifs with live
  swap; · exact (plain h (booked_does (C := C) (Cs := Cs) (cap := cap) (key := key) False (.take j b w c) (s.desk, s.vault))).mono (fun _ _ r => r) le_rfl zero_le
  obtain ⟨x, ho, hx⟩ := h.loc.live j b live.1
  simp only [wireMove, move, strictMove, tables_bind, booked_live (s := (s.desk, s.vault)) live, lawWith_seq, PMF.map_bind, map_pure, lawWith_pure,
    PMF.pure_map]
  have cells {r} (hr : r ∈ (lawWith (ro (law R)) (tables (macsHold C s.desk j b c m)) T).support) (b' a' j' c') (ne : ¬ (b' = b ∧ j' = j)) :
      r.2 (macCell b' a' j' c') = T (macCell b' a' j' c') := by
    rw [macs_eq ho] at hr
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
    refine ((Does.each (P := (· ≠ macCell b' a' j' c')) fun i => ?_).run hu).2 _ (not_not.2 rfl)
    split_ifs
    · trivial
    · exact mac_does fun e => ne (by cases e; exact ⟨rfl, rfl⟩)
  refine coupled_unless _ (fun r => r.1 ∧ ¬ ∀ x ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b x a)) ?_ fun r hr good => ?_
  · by_cases all : ∀ x ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b x a)
    · exact (mean_le _ fun _ _ => (ind_neg fun e => e.2 all).le).trans zero_le
    obtain ⟨a, ha, ne⟩ : ∃ a ∉ C, s.given b a ≠ some (own c b x a) := by simpa [ho] using all
    have fresh : T (macCell b a j (own c b x a)) = none := by_contra fun e => (h.macs _ _ _ _ ha e).elim ne fun z => z.2 live.1
    exact (mean_ind_mono _ fun _ _ e => e.1).trans (macs_guess ho ha fresh m)
  · have same : (r.1 ∧ ∀ x ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b x a)) ↔ r.1 := ⟨And.left, fun y => ⟨y, by_contra fun z => good ⟨y, z⟩⟩⟩
    have after {B : Book p} (q : Book.Quiet Cs (fun _ => True) s.desk.book B) (gone : b ∉ B.live j) :
        Sound C Cs { s with desk := { s.desk with book := B }, vault := s.vault } r.2 :=
      h.grows ⟨rfl, fun l => l.next (Q := 0) (.quiet q)⟩ fun b' a' j' c' _ => by
        by_cases e : b' = b ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := e; exact .inr ⟨(q.stays h.loc).past _ _ ⟨x, ho, hx⟩, gone⟩
        · exact .inl (cells hr _ _ _ _ e)
    simp only [same]
    split_ifs
    · exact .pure ⟨rfl, rfl, after (.take live.1 trivial) (by simp [Book.taken, Book.dropped, Book.setMarks])⟩
    · exact .pure ⟨rfl, rfl, after .drop (by simp [Book.dropped])⟩

theorem _root_.OutsideTables.Wire.Ends.stepMacs : StepMacs := fun p R C C' Cs cap ε ε' α E P' h g m u fine calls => by
  have small : (Fintype.card Word : ℝ≥0∞)⁻¹ ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal fine.rings.large.2.2.1)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, Nat.cast_pow,
      ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  rw [wireGame, strictGame, chance_blur (blur_wire C C' Cs cap), chance_blur (blur_strict C C' Cs cap), chance_whole, chance_whole, ← mean_add_const]
  refine mean_mono _ fun key _ => ?_
  have c := coupled_calls (Inv := Rel C Cs) (δ := .ofReal ε) (h := under (ro (law R)) (hostOf (wire' C C' Cs cap key)))
    (h' := under (ro (law R)) (hostOf (strict' C C' Cs cap key))) (fun x u t e => ?_) calls.2.2.2 (s := (({}, {}), fun _ => none)) (t := ({}, fun _ => none))
    ⟨rfl, Book.Local.first, fun _ _ e => (e rfl).elim, fun _ _ _ _ _ e => (e rfl).elim⟩
  · simpa only [one_mul] using c _ _ (fun _ => PMF.coe_le_one _ _) fun r r' e => by rw [e.1, e.2.1]
  obtain ⟨s, T⟩ := t
  obtain ⟨rfl, i⟩ := e
  rcases x with z | x
  · simp only [under, hostOf, lawWith_map, PMF.map_comp]
    refine (coupled_maps _ fun r hr => ⟨rfl, rfl, i.grows (.refl _) fun _ _ _ _ _ => .inl ?_⟩).mono (fun _ _ r => r) le_rfl zero_le
    exact ((Does.call (P := NoMac) fun _ _ _ _ e => by cases e).run hr).2 _ fun n => n _ _ _ _ rfl
  · by_cases a : ∃ a b ν, x = .hand a b ν
    · obtain ⟨a, b, ν, rfl⟩ := a; exact (step_hand i a b ν).mono (fun _ _ r => r) le_rfl zero_le
    by_cases b : ∃ j b w c m, x = .take j b w c m
    · obtain ⟨j, b, w, c, m, rfl⟩ := b; exact (step_take i j b w c m).mono (fun _ _ r => r) le_rfl (by simpa using small)
    exact (step_plain (C' := C') (cap := cap) (key := key) (x := x) i (fun _ _ _ e => a ⟨_, _, _, e⟩) fun _ _ _ _ _ e => b ⟨_, _, _, _, _, e⟩).mono
      (fun _ _ r => r) le_rfl zero_le

end OutsideTables.Wire.Ends.Macs
