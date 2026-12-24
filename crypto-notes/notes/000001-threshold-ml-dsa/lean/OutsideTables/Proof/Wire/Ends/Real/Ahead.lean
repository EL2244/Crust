import OutsideTables.Proof.Wire.Ends.Real.Board

/-! # The noises of an attempt may be drawn when it is committed -/
noncomputable section
namespace OutsideTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp Split)
open MoulinTables.Wire.Ends.Real (fill fill_congr)
open MoulinCores (coupled_binds coupled_maps)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : (z : U R) → UV R z) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

def lateLoop (ν : Named R) (b : Name) : List ℕ → Book p × List Name → Book p × List Name
  | [], u => u
  | i :: l, u => lateLoop ν b l (if Counts C cap (ν.split C' (nameOf b i)) (nameOf b i) u.1 then (counted u.1 (nameOf b i), nameOf b i :: u.2) else u)
def names (b : Name) (x : Order p) : List Name := (List.range x.attempts).map (nameOf b)
/-- The state with other noises. -/
def State.noised (s : State R) (y : Name → p.Helper → Pair) : State R := { s with noise := y }
/-- Each helper draws as it hands off. The values and the list of committed attempts are noted. -/
def late : (x : Move R) → State R × List Name → PMF (x.Reply × State R × List Name)
  | .hand a b ν, u => (u.1.desk.book.orders b).elim (.pure (none, u)) fun x => if u.1.desk.Ready C a b x then
      let ν := u.1.desk.naming b ν; let v := lateLoop C C' cap ν b (List.range x.attempts) (u.1.desk.book, u.2)
      let t := (u.1.after v.1 u.1.vault).naming b ν
      if ∀ i < x.attempts, nameOf b i ∈ t.desk.book.committed then (drawAll (noiseOf C C' t) a (names b x) t.noise).bind fun y =>
        (gives g C C' Cs key a b x ν (State.noised t y)).map fun r => (r.1, r.2, v.2)
      else .pure (none, t, v.2)
    else .pure (none, u)
  | x, u => (strict g C C' Cs cap key x u.1).map fun r => (r.1, r.2, u.2)
/-- The noises that were not yet sent are drawn. -/
def complete (u : State R × List Name) : PMF (State R) :=
  (fill (pend (noiseOf C C' u.1) (fun n a => (a, n.unpair.1) ∈ u.1.desk.handed) u.1.noise) u.1.noise u.2).map (State.noised u.1)
def Listed (u : State R × List Name) : Prop := (∃ y B, Inv C Cs cap key (State.noised u.1 y) B ∧ B.set = fun _ => none) ∧ u.2.Nodup ∧
  ∀ n, n ∈ u.2 ↔ n ∈ u.1.desk.book.committed

variable {g C C' Cs cap key} {s : State R}
theorem late_other {x : Move R} (hx : ∀ a b ν, x ≠ .hand a b ν) (u) :
    late g C C' Cs cap key x u = (strict g C C' Cs cap key x u.1).map fun r => (r.1, r.2, u.2) := by cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
theorem soon_other {x : Move R} (hx : ∀ a b ν, x ≠ .hand a b ν) (s) : soon g C C' Cs cap key x s = strict g C C' Cs cap key x s := by
  cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
theorem strict_noise (x : Move R) (y) :
    strict g C C' Cs cap key x (State.noised s y) = (strict g C C' Cs cap key x s).map fun r => (r.1, State.noised r.2 y) := by
  cases x <;> simp only [strict, strictMove, fixed_map, fixed_bind, PMF.map_comp, PMF.map_bind] <;> rfl
theorem mem_names {b : Name} {x : Order p} {n} : n ∈ names b x ↔ ∃ i < x.attempts, nameOf b i = n := by simp [names]
theorem names_nodup (b : Name) (x : Order p) : (names b x).Nodup := List.nodup_range.map fun _ _ e => (Nat.pair_eq_pair.1 e).2
theorem naming_naming (t : State R) (W : Desk R) (b ν) (h : t.desk.key = W.key) : (t.naming b (W.naming b ν)).desk.naming b = W.naming b ν := by
  simp only [State.naming, Desk.naming, update_self, Option.getD_some, h]
theorem fixed_loop (ν : Named R) (b) (l : List ℕ) (W : Desk R) (V L) : fixed (beside' (hashOf g) (tv g)) (l.foldlM (fun s i => (·.2) <$>
    Wire.booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)) =
      .pure ({ W with book := (lateLoop C C' cap ν b l (W.book, L)).1 }, V) := by
  induction l generalizing W L with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldlM_cons, fixed_bind, fixed_map, fixed_booked, stepped_commit, PMF.pure_map, PMF.pure_map, PMF.pure_bind, lateLoop]
    split_ifs <;> exact ih ..

/-- The game, and the game that notes its noises. -/
theorem strict_late (x : Move R) (y L) : Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = State.noised r.2 r'.2.1.noise) 1 0
    (strict g C C' Cs cap key x s) (late g C C' Cs cap key x (State.noised s y, L)) := by
  by_cases hx : ∀ a b ν, x ≠ .hand a b ν
  · rw [late_other hx, strict_noise, PMF.map_comp, ← PMF.map_id (strict ..), PMF.map_comp]
    exact coupled_maps _ fun _ _ => ⟨rfl, rfl⟩
  push Not at hx
  obtain ⟨a, b, ν, rfl⟩ := hx
  simp only [strict, strictMove, wireMove, move, late, fixed_map, fixed_tables, show (State.noised s y).desk = s.desk from rfl]
  rcases e : s.desk.book.orders b with _ | x
  · simp only [Option.elim, fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl⟩
  simp only [Option.elim]
  by_cases rd : s.desk.Ready C a b x
  swap
  · simp only [if_neg rd, fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl⟩
  simp only [if_pos rd, fixed_bind]
  erw [fixed_loop (L := L), PMF.pure_bind]
  set ν := s.desk.naming b ν
  set v := lateLoop C C' cap ν b (List.range x.attempts) (s.desk.book, L)
  by_cases all : ∀ k < x.attempts, nameOf b k ∈ v.1.committed
  swap
  · erw [if_neg all, if_neg all]; simp only [fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl⟩
  erw [if_pos all, if_pos all]
  set t := ((State.noised s y).after v.1 (State.noised s y).vault).naming b ν
  have nm : t.desk.naming b = ν := naming_naming _ s.desk b _ rfl
  simp only [fixed_bind, fixed_points, PMF.pure_bind, fixed_map, fixed_hand, PMF.map_comp, gives]
  rw [draw_first (Φ := handOf (tv g) C Cs _ ν _ a b x) (law := noiseOf C C' t) (a := a) (y := t.noise) (names_nodup b x) (fun ν n hn => by
    obtain ⟨i, hi, rfl⟩ := mem_names.1 hn; exact hand_first rd.2.2.1.2.1 ν hi) (fun n hn => by
    obtain ⟨i, hi, rfl⟩ := mem_names.1 hn
    rw [pointsOf, noise_eq, noiseOf, if_neg rd.1, Nat.unpair_pair, nm]; rfl), PMF.map_bind]
  refine coupled_binds _ fun w _ => ?_
  rw [hand_congr (noise' := fun n => pure (w n a)) rfl (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun i hi => if_pos (mem_names.2 ⟨i, hi, rfl⟩)]
  exact coupled_maps _ fun _ _ => ⟨rfl, rfl⟩

/-! ## What the moves keep -/
theorem loop_list {ν : Named R} {b} (l : List ℕ) (u : Book p × List Name) (h : u.2.Nodup ∧ ∀ n, n ∈ u.2 ↔ n ∈ u.1.committed) :
    (lateLoop C C' cap ν b l u).2.Nodup ∧ ∀ n, n ∈ (lateLoop C C' cap ν b l u).2 ↔ n ∈ (lateLoop C C' cap ν b l u).1.committed := by
  induction l generalizing u with
  | nil => exact h
  | cons i l ih =>
    refine ih _ ?_
    split_ifs with c
    · exact ⟨List.nodup_cons.2 ⟨fun m => c.2.2.1 ((h.2 _).1 m), h.1⟩, fun n => by simp [counted, h.2]⟩
    · exact h
theorem loop_some {ν : Named R} {b} (l : List ℕ) (t : State R) (L) :
    ∃ y, State.noised (t.after (lateLoop C C' cap ν b l (t.desk.book, L)).1 t.vault) y ∈ (soonLoop C C' cap ν b l t).support := by
  induction l generalizing t L with
  | nil => exact ⟨t.noise, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | cons i l ih =>
    rw [lateLoop, soonLoop, soonStep]
    split_ifs with c
    · obtain ⟨z, hz⟩ := (noises C (ν.split C' (nameOf b i)) (nameOf b i) (t.vault.items.nonces (nameOf b i)).x).support_nonempty
      obtain ⟨y, hy⟩ := ih { t.after (counted t.desk.book (nameOf b i)) t.vault with noise := update t.noise (nameOf b i) z } (nameOf b i :: L)
      exact ⟨y, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, hy⟩⟩
    · rw [PMF.pure_bind]; exact ih t L
variable (K : Keeps (R := R) C Cs cap key (hashOf g))
include K
theorem other_keeps {x : Move R} (hx : ∀ a b ν, x ≠ .hand a b ν) {u} (h : Listed C Cs cap key u) {r} (hr : r ∈ (strict g C C' Cs cap key x u.1).support) :
    Listed C Cs cap key (r.2, u.2) ∧ Still C C' u.1 r.2 := by
  obtain ⟨⟨y, B, i, z⟩, n, l⟩ := h
  have m (y) : (r.1, State.noised r.2 y) ∈ (strict g C C' Cs cap key x (State.noised u.1 y)).support :=
    strict_noise x y ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  obtain ⟨c, -, ⟨e, i', z'⟩, st⟩ := coupled_support (other K i z x hx) (m y)
  have : r.2.noise = u.1.noise := by
    have e := strict_noise (g := g) (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) (s := u.1) x u.1.noise
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ hr :)
    rfl
  exact ⟨⟨⟨y, _, i', z'⟩, n, fun k => (l k).trans (by rw [show r.2.desk.book.committed = _ from st.2.1]; rfl)⟩, st.1, st.2.1, this, st.2.2.2⟩
/-- The facts on a hand-off that both claims below read. -/
theorem hand_facts {u : State R × List Name} (h : Listed C Cs cap key u) {a b x} (ν : Named R) (e : u.1.desk.book.orders b = some x)
    (rd : u.1.desk.Ready C a b x) : let ν := u.1.desk.naming b ν; let v := lateLoop C C' cap ν b (List.range x.attempts) (u.1.desk.book, u.2)
    let t := (u.1.after v.1 u.1.vault).naming b ν
    Listed C Cs cap key (t, v.2) ∧ (∀ n ∈ v.2, n.unpair.1 = b → n ∈ names b x) ∧
      ((∀ i < x.attempts, nameOf b i ∈ v.1.committed) → ∀ y c, Listed C Cs cap key ((State.noised t y).gave a b (some c), v.2)) := by
  obtain ⟨⟨y₀, B, i, z⟩, n⟩ := h
  intro ν' v t
  obtain ⟨y, hy⟩ := loop_some (C := C) (C' := C') (cap := cap) (ν := ν') (b := b) (List.range x.attempts) (State.noised u.1 y₀) u.2
  have m := loop_mid K _ (fun k => List.mem_range.1) (K.mid _ B b x i) _ hy
  obtain ⟨i', -, go⟩ := K.hand _ _ B a b x ν i e rd m
  have l := loop_list (C := C) (C' := C') (cap := cap) (ν := ν') (b := b) (List.range x.attempts) (u.1.desk.book, u.2) n
  refine ⟨⟨⟨y, B, i', z⟩, l⟩, fun k hk kb => ?_, fun all y' c => ⟨⟨y, _, (go all).2 c, ?_⟩, l⟩⟩
  · have has : x.Has b (.attempt k) := (m.new k ((l.2 k).1 hk)).elim (fun o => by
      obtain ⟨x', hx', o⟩ := (i.1.committed k o).2.2
      rw [kb] at hx' o; cases e.symm.trans hx'; exact o) id
    exact mem_names.2 ⟨k.unpair.2, has.2, by rw [← kb]; exact Nat.pair_unpair k⟩
  · unfold gave Board.withJob; split_ifs <;> exact z
theorem late_keeps (x : Move R) (u) (h : Listed C Cs cap key u) : ∀ r ∈ (late g C C' Cs cap key x u).support, Listed C Cs cap key r.2 := fun r hr => by
  by_cases hx : ∀ a b ν, x ≠ .hand a b ν
  · rw [late_other hx] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (other_keeps K hx h hw).1
  push Not at hx
  obtain ⟨a, b, ν, rfl⟩ := hx
  simp only [late] at hr
  rcases e : u.1.desk.book.orders b with _ | x
  · rw [e] at hr; rwa [(PMF.mem_support_pure_iff ..).1 hr]
  simp only [e, Option.elim] at hr
  by_cases rd : u.1.desk.Ready C a b x
  swap
  · rw [if_neg rd] at hr; rwa [(PMF.mem_support_pure_iff ..).1 hr]
  obtain ⟨f₁, -, f₂⟩ := hand_facts (C' := C') K h ν e rd
  rw [if_pos rd] at hr
  split_ifs at hr with all
  · obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact f₂ all y _
  · rwa [(PMF.mem_support_pure_iff ..).1 hr]

/-! ## From late to early draws -/
omit K in
theorem loop_fill {ν : Named R} {b law S y} (l : List ℕ) (B : Book p) (L) (hS : ∀ i ∈ l, ∀ a, S (nameOf b i) a → nameOf b i ∈ B.committed)
    (hl : ∀ i a, law (nameOf b i) a = if a ∈ C then pure 0 else (ν.split C' (nameOf b i)).noise (nameOf b i) (s.vault.items.nonces (nameOf b i)).x a) :
    (fill (pend law S y) y (lateLoop C C' cap ν b l (B, L)).2).map (State.noised (s.after (lateLoop C C' cap ν b l (B, L)).1 s.vault)) =
      (fill (pend law S y) y L).bind fun w => soonLoop C C' cap ν b l (State.noised (s.after B s.vault) w) := by
  induction l generalizing B L with
  | nil => exact (PMF.bind_pure_comp ..).symm
  | cons i l ih =>
    simp only [lateLoop, soonLoop, soonStep]
    by_cases c : Counts C cap (ν.split C' (nameOf b i)) (nameOf b i) B
    · have : pend law S y (nameOf b i) = noises C (ν.split C' (nameOf b i)) (nameOf b i) (s.vault.items.nonces (nameOf b i)).x :=
        congrArg _ (funext fun a => by rw [if_neg fun u => c.2.2.1 (hS i List.mem_cons_self a u), hl])
      erw [if_pos c, ih (counted B (nameOf b i)) _ fun k hk a u => Set.mem_insert_of_mem _ (hS k (List.mem_cons_of_mem _ hk) a u)]
      rw [MoulinTables.Wire.Ends.Real.fill, PMF.bind_bind, this]
      refine congrArg _ (funext fun w => ?_)
      erw [if_pos c]
      rw [PMF.bind_map, PMF.bind_map]; rfl
    · erw [if_neg c, ih _ _ fun k hk => hS k (List.mem_cons_of_mem _ hk)]
      refine congrArg _ (funext fun w => ?_)
      erw [if_neg c, PMF.pure_bind]
theorem late_step (x : Move R) (u) (h : Listed C Cs cap key u) (F : _ → ℝ≥0∞) :
    mean (late g C C' Cs cap key x u) (fun r => mean (complete C C' r.2) fun t => F (r.1, t)) =
      mean (complete C C' u) fun t => mean (soon g C C' Cs cap key x t) F := by
  by_cases hx : ∀ a b ν, x ≠ .hand a b ν
  · simp only [late_other hx, soon_other hx, complete, mean_map, strict_noise]
    rw [mean_comm]
    refine mean_congr _ fun r hr => ?_
    have st := (other_keeps K hx h hr).2
    rw [st.1, st.2.2.1, fill_congr (ν' := pend (noiseOf C C' u.1) (fun n a => (a, n.unpair.1) ∈ u.1.desk.handed) u.1.noise)
      fun n hn => by simp only [pend, st.2.2.2 n ((h.2.2 n).1 hn)]]
  push Not at hx
  obtain ⟨a, b, ν, rfl⟩ := hx
  obtain ⟨s, L⟩ := u
  simp only [late, soon, complete, mean_map, show ∀ y, (State.noised s y).desk = s.desk from fun _ => rfl]
  rcases e : s.desk.book.orders b with _ | x
  · simp only [Option.elim, mean_pure]
  simp only [Option.elim]
  by_cases rd : s.desk.Ready C a b x
  swap
  · simp only [if_neg rd, mean_pure]
  obtain ⟨f₁, f₂, -⟩ := hand_facts (C' := C') K h ν e rd
  obtain ⟨⟨y₀, B, i, -⟩, -, l⟩ := h
  simp only [if_pos rd, mean_bind]
  dsimp only at f₁ f₂ i l
  set ν' := s.desk.naming b ν
  set v := lateLoop C C' cap ν' b (List.range x.attempts) (s.desk.book, L)
  set t := (s.after v.1 s.vault).naming b ν'
  have nm : t.desk.naming b = ν' := naming_naming _ s.desk b _ rfl
  set S := fun (n : Name) (c : p.Helper) => (c, n.unpair.1) ∈ s.desk.handed
  have old : fill (pend (noiseOf C C' s) S s.noise) s.noise L = fill (pend (noiseOf C C' t) S s.noise) s.noise L := fill_congr fun n hn => by
    have : t.desk.naming n.unpair.1 = s.desk.naming n.unpair.1 := by
      by_cases u : n.unpair.1 = b
      · obtain ⟨ν₀, h₀⟩ := Option.ne_none_iff_exists'.1 (i.1.committed n ((l n).1 hn)).2.1
        rw [u] at h₀ ⊢
        rw [nm]
        simp only [ν', Desk.naming, show s.desk.named b = some ν₀ from h₀, Option.getD_some]
      · simp only [t, State.naming, Desk.naming, update_of_ne u]; rfl
    simp only [pend, noiseOf, this]; rfl
  have lp := loop_fill (C := C) (C' := C') (cap := cap) (s := s) (ν := ν') (b := b) (law := noiseOf C C' t) (S := S) (y := s.noise) (List.range x.attempts)
    s.desk.book L (fun k hk c u => by
      obtain ⟨-, -, x', hx', -, o, -⟩ := i.1.handed c b (by simp only [S, Nat.unpair_pair] at u; exact u)
      cases e.symm.trans hx'
      exact o _ ⟨by simp [batch, named], by simpa [named] using hk⟩)
    fun k c => by rw [noiseOf, Nat.unpair_pair, nm]; rfl
  rw [old, ← mean_bind]
  erw [← lp]
  rw [mean_map]
  by_cases all : ∀ k < x.attempts, nameOf b k ∈ v.1.committed
  swap
  · erw [if_neg all, mean_pure]
    exact mean_congr _ fun w _ => by erw [if_neg all, mean_pure]; rfl
  erw [if_pos all]
  rw [← fill_all (a := a) f₁.2.1 (names_nodup b x) fun n hn => by
    obtain ⟨k, hk, rfl⟩ := mem_names.1 hn
    exact ⟨(f₁.2.2 _).2 (all k hk), by simpa [S] using rd.2.2.2.1⟩, mean_bind, mean_bind]
  refine mean_congr _ fun y _ => ?_
  simp only [gives, mean_map]
  refine (mean_comm _ (fill (pend (noiseOf C C' t) (fun n c => (c, n.unpair.1) ∈ insert (a, b) s.desk.handed) y) y v.2) _).trans ?_
  rw [fill_congr (ν' := pend (noiseOf C C' t) (fun m c => S m c ∨ m ∈ names b x ∧ c = a) y) fun n hn => ?_]
  · refine mean_congr _ fun w hw => ?_
    erw [if_pos all, mean_map]
    rw [hand_congr (noise' := fun n => pure (w n a)) rfl (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun k hk => by
      rw [fill_kept hw f₁.2.1 (.inr ⟨mem_names.2 ⟨k, hk, rfl⟩, rfl⟩)]; rfl]
    rfl
  · suffices ∀ c, (c, n.unpair.1) ∈ insert (a, b) s.desk.handed ↔ S n c ∨ n ∈ names b x ∧ c = a by simp only [pend, this]; congr!
    intro c
    rw [Set.mem_insert_iff, Prod.mk.injEq, or_comm, and_comm]
    refine or_congr_right (and_congr_left fun _ => ⟨f₂ n hn, fun m => ?_⟩)
    obtain ⟨k, -, rfl⟩ := mem_names.1 m
    simp

end OutsideTables.Wire.Ends.Real
