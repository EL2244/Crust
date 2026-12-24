import Rime.BoundSessions.Proof.KeyGeneration.RoleBase
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Late)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Core Cq MakeOk Sub Tags core cp_next cp_weak cq_weak earlyHost fresh madeBox put_ne put_self sentBox tabled tag val_bind yes)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple.One
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} (e : Tags G)
def Plain : Addr T → Prop | .inr (.draw _ _ .role) => False | .inr (.deal ..) => False | .inr (.sigma _) => False | _ => True
structure Tied (c : Core G) (W W' : Tab (Below T)) : Prop where
  inv : ∀ m, (c.made m).isSome → m < G.W.qRun ∧ c.pid.isSome
  plain : ∀ z, Plain z → W z = W' z
  role : ∀ m V, c.pid = some V → (c.made m).isSome → W (.inr (.draw m V .role)) = W' (.inr (.sigma m))
  unread : ∀ m, c.made m = none → (∀ V, W (.inr (.draw m V .role)) = none) ∧ W' (.inr (.sigma m)) = none
abbrev Rel (c : Core G) : Tab (Below T) → State' T Unit → Prop := Lift' id (fun _ => True) seen' (fun _ => True) (Tied c)
theorem ties_plain {c : Core G} {z : Addr T} (p : Plain z) : Ties (Tied c) (Tied c) z z id := fun W W' r => by
  have a (m V) : Sum.inr (Cell.draw m V .role) ≠ z := fun i => by subst i; exact p
  have b (m) : Sum.inr (Cell.sigma m) ≠ z := fun i => by subst i; exact p
  refine ⟨by simp [r.plain z p], fun _ => r, fun _ v => ⟨r.inv, fun y q => ?_, fun m V i j => ?_, fun m i => ?_⟩⟩
  · by_cases i : y = z
    · subst i; simp
    · rw [put_ne i, put_ne i, r.plain y q]
  · rw [put_ne (a _ _), put_ne (b _)]; exact r.role m V i j
  · exact ⟨fun V => (put_ne (a _ _) ..).trans ((r.unread m i).1 V), (put_ne (b _) ..).trans (r.unread m i).2⟩
theorem ties_role {c : Core G} {m V} (i : c.pid = some V) (j : (c.made m).isSome) :
    Ties (T := T) (Tied c) (Tied c) (.inr (.draw m V .role)) (.inr (.sigma m)) id := fun W W' r => by
  refine ⟨by simp [r.role m V i j], fun _ => r, fun _ v => ⟨r.inv, fun y q => ?_, fun m' V' i' j' => ?_, fun m' i' => ?_⟩⟩
  · rw [put_ne (fun i => by subst i; exact q), put_ne (fun i => by subst i; exact q), r.plain y q]
  · obtain rfl : V' = V := by simpa [i] using i'.symm
    by_cases k : m' = m
    · subst k; exact (put_self ..).trans (put_self W' (.inr (.sigma m')) v).symm
    · rw [put_ne (by simp [k]), put_ne (by simp [k])]; exact r.role m' V' i' j'
  · have k : m' ≠ m := fun k => by simp [← k, i'] at j
    exact ⟨fun V => by rw [put_ne (by simp [k])]; exact (r.unread m' i').1 V, by rw [put_ne (by simp [k])]; exact (r.unread m' i').2⟩
abbrev right' (b : Bool) : Host T (State' T Unit) := early Deal.law (routes e b)
theorem cq_side (b : Bool) (c : Core G) {z : Addr T} (a : Aside z) (n : Bare z) (p : Plain z) :
    Cq (tabled (lawOf T)) (right' e b) (Rel c) (fun _ => Rel c) (call z) (call z) := fun t t' F F' r k => by
  obtain ⟨U, u, K⟩ := t'
  rw [through_side _ (routes_side e b a)]
  exact reads_le (reads_tabled z) (reads_side (fun _ _ _ _ => trivial) n) (PMF.map_id _) (ties_plain p) r k
theorem cq_base (b : Bool) (c : Core G) {z : Ora T} (n : Aside (.inl z : Addr T)) :
    Cq (tabled (lawOf T)) (right' e b) (Rel c) (fun _ => Rel c) (base z) (base z) :=
  cq_side e b c (z := .inl z) n (by rcases z with x | _ | _ | _ <;> first | trivial | cases x <;> trivial) trivial
theorem cq_pub (c : Core G) (z : Ora T) : Cq (tabled (lawOf T)) (right' e true) (Rel c) (fun _ => Rel c) (base z) (base z) := by
  rcases base_cases z with ⟨d, x, rfl⟩ | a
  · intro t ⟨U, u, K⟩ F F' r k
    refine le_trans ?_ (through_box _ (ρ := asking) (z := .inl (.h (.dealDraw d x))) (x := .ask d x) id (id_map _).symm).ge
    refine le_trans (reads_le (reads_tabled _) (reads_base (fun _ _ _ _ => trivial) d x) (PMF.map_id _) (ties_plain trivial) r k) ?_
    simp only [earlyHost, val_ask, val_ret]; rfl
  · exact cq_base e true c a
variable (s : Box' T)
theorem draw_even (m V) {x : DrawName G} (n : x ≠ .role) :
    Even (tabled (lawOf T)) (right' e false) (Rel (core s)) (drawOf 2 s m V x) (drawOf 2 s m V x) := fun _ _ k =>
  cp_got k fun _ _ => cp_up (cq_side e false _ (z := .inr (.draw m V x)) (by cases x <;> trivial) trivial (by cases x <;> trivial))
theorem deal_even (m x) : Even (tabled (lawOf T)) (right' e false) (Rel (core s)) (dealOf 2 s m x) (dealOf 2 s m x) := fun D N k => by
  have u : dealOf 2 s m x = got s.pid >>= fun V => got (s.made m) >>= fun _ =>
      up (cell (.draw m V .role) >>= fun d => base (.h (.dealDraw d x))) := by
    simp only [dealOf, drawOf, up, OptionT.lift_bind, LawfulMonad.bind_assoc]; rfl
  rw [u]
  refine cp_got k fun V i => cp_got k fun _ j => cp_up fun t ⟨U, u, K⟩ F F' r k => ?_
  have j' : ((core s).made m).isSome := by simp [core, j]
  have l := (r.2.2.inv m j').1
  rw [val_bind, val_bind]
  refine le_trans ?_ (through_pure _ (ρ := tagged e) (z := .inr (.draw m V .role)) rfl).ge
  refine le_trans ?_ (through_box _ (ρ := tagged e) (z := .inl (.h (.dealDraw (tag e m) x))) (x := .eval ⟨m, l⟩ x trivial) id (tagged_deal e l x)).ge
  refine le_trans (reads_le (reads_tabled (.inr (.draw m V .role))) (reads_name (fun _ _ _ _ => trivial) l) (PMF.map_id (unif Dig)) (ties_role i j') r
    (F' := fun n => inBox (.base n x) F') fun v _ _ r =>
      reads_le (reads_tabled _) (reads_base (fun _ _ _ _ => trivial) v x) (PMF.map_id _) (ties_plain trivial) r k) ?_
  simp only [earlyHost, val_ask, val_ret]; rfl
theorem atoms : Atoms C' ld 2 2 (tabled (lawOf T)) (right' e false) (Rel (core s)) s where
  low := by omega
  low' := by omega
  base _ n := cq_base e false _ (aside_base n)
  seed m := deal_even e s m _
  coin _ _ k := cp_got k fun m _ => deal_even e s m .coin _ _ k
  root a _ _ k := cp_next (starOf_even a _ _ k) fun m => deal_even e s m .root _ _ k
  kem m _ _ k := cp_got k fun V _ => cp_map' (draw_even e s m V (x := .kem) (by simp) _ _ k)
  si V _ _ _ k := cp_next (starOf_even ld _ _ k) fun m => deal_even e s m (.opening V) _ _ k
theorem same {c c' : Core G} (a : c'.pid = c.pid) (b : c'.made = c.made) : Sub (Rel (T := T) c) (Rel c') := fun _ _ r =>
  ⟨trivial, trivial, by rw [a, b]; exact r.2.2.inv, r.2.2.plain, by rw [a, b]; exact r.2.2.role, by rw [b]; exact r.2.2.unread⟩
theorem made {m i pid mine r} (g : MakeOk s m i pid mine) : Sub (Rel (T := T) (core s)) (Rel (core (madeBox s m i pid mine r))) := fun _ _ a => by
  obtain ⟨-, -, t⟩ := a
  refine ⟨trivial, trivial, fun n j => ⟨?_, rfl⟩, t.plain, fun n V i j => ?_, fun n j => t.unread n ?_⟩
  · by_cases k : n = m
    · exact k ▸ g.2.1
    · exact (t.inv n (by simpa [core, madeBox, k] using j)).1
  · by_cases k : n = m
    · subst k; rw [(t.unread n g.1).1, (t.unread n g.1).2]
    · have j' : ((core s).made n).isSome := by simpa [core, madeBox, k] using j
      obtain ⟨p, q⟩ := Option.isSome_iff_exists.1 (t.inv n j').2
      exact t.role n V (q.trans (congrArg some ((g.2.2.2.1 p q).trans (Option.some.inj i)))) j'
  · by_cases k : n = m
    · simp [core, madeBox, k] at j
    · simpa [core, madeBox, k] using j
theorem goes {α : Type} {p : Act T α} {c c' : Core G} (a : Even (tabled (lawOf T)) (right' e false) (Rel c) p p) (b : Sub (Rel (T := T) c) (Rel c')) :
    Goes (tabled (lawOf T)) (right' e false) (Rel c) (Rel c') p p := cp_weak (a _ _ yes) (fun _ _ r => r) fun _ => b
theorem moves (x : Op T) (n : ¬ x.isOra) : Moves C' ld 2 2 (tabled (lawOf T)) (right' e false) Rel s x := by
  have At (s : Box' T) := atoms (C' := C') (ld := ld) e s
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, Op.isOra, not_true_eq_false] at p n
  case own i x => exact moves_own fun _ => cq_weak (cq_side e false _ (z := .inr (.seed i x)) trivial trivial trivial) (fun _ _ r => r) fun _ => same (by cases x <;> rfl) (by cases x <;> rfl)
  case make => exact moves_make (by omega) (by omega) fun g r => cp_sub (made s g) (draw_even e _ _ _ (by simp) _ _ yes)
  case draw => exact moves_draw (draw_even e s _ _ (by simp) _ _ yes) fun _ _ _ => goes e (draw_even e s _ _ (by simp)) (same rfl rfl)
  case deal m x =>
    refine moves_deal At fun _ _ => ?_
    by_cases l : Late C' x <;> simp only [l, if_true, if_false]
    · exact ⟨same rfl rfl, deal_even e { s with past := m :: s.past } m x _ _ yes⟩
    · exact ⟨fun _ _ r => r, deal_even e s m x _ _ yes⟩
  case ek => exact moves_ek At fun _ _ => same rfl rfl
  case dec => exact moves_dec At (same rfl rfl)
  case star => exact moves_star fun _ _ _ => same rfl rfl
  case send a j V _ =>
    exact moves_send At fun ms ek _ _ _ _ _ => cp_weak (draw_even e s (ms a) V (x := .m (number j) ek) (by simp) _ _ yes) (fun _ _ r => r)
      fun _ _ _ r y => same (c := core s) (c' := core (sentBox s a j y)) rfl rfl _ _ r
  case image V _ => exact moves_image At fun _ => goes e (fun _ _ k => cp_next (starOf_even ld _ _ k) fun m => deal_even e s m (.opening V) _ _ k) (same rfl rfl)
  case close => exact moves_close (by omega) (by omega) fun _ => same rfl rfl
theorem worth_le' (c : Win) (B : Caller T) : worth₂ C' ld c 2 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B ≤
    worth₂ C' ld c 2 (right' e true) (right' e false) (fun _ => none, (), fun _ => none) B := by
  have := worth_le c (C' := C') (ld := ld) (lv := 2) (lv' := 2) (h := tabled (lawOf T)) (k := tabled (lawOf T)) (h' := right' e true) (k' := right' e false)
    (fun _ => True) (fun _ _ => trivial) (fun s => Rel (core s)) (fun _ => 0) (t₀ := fun _ => none) (t₀' := (fun _ => none, (), fun _ => none)) (d := 0)
    (fun x => ⟨⟨trivial, trivial, fun m j => by simp [core, fresh] at j, fun z _ => (seen_empty z).symm, fun m V i => by simp [core, fresh] at i,
      fun m _ => ⟨fun _ => rfl, seen_empty _⟩⟩, le_rfl⟩)
    (fun s z => by rw [ask_low C' ld (by omega)]; exact cq_pub e _ z) (fun s y => cq_pub e _ _)
    (fun s x n _ _ => stays_of (cp_weak (moves e s x n) (fun _ _ r => r) fun _ _ _ r => ⟨r, le_rfl⟩)) B
  rwa [add_zero] at this
end Rime.BoundSessions.Keygen.Couple.One
