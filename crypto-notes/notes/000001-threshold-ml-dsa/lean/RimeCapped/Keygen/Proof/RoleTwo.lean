import RimeCapped.Keygen.Proof.RoleStep
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Couple.Two
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} (e : Tags G)
abbrev St (T : Signer G) := State' T (List (Fin G.W.qRun × Dig))
abbrev Empty' (u : St T) : Prop := u.2.1 = []
abbrev Rel (C' : PieceSet G) (ld : Party G) (c : Core G) : St T → Tab (Below T) → Prop := Lift' seen' Empty' id (fun _ => True) (Tied C' ld c)
abbrev left' (b : Bool) : Host T (St T) := late Deal.law (routes e b)
theorem keep : ∀ u u' : St T, Empty' u → u'.2.1 = u.2.1 → Empty' u' := fun _ _ a b => b.trans a
theorem sub {c c' : Core G} (a : ∀ W W' : Tab (Below T), Tied C' ld c W W' → Tied C' ld c' W W') : Sub (Rel (T := T) C' ld c) (Rel C' ld c') :=
  fun _ _ r => ⟨r.1, trivial, a _ _ r.2.2⟩
theorem val_side (b : Bool) {c c' : Core G} {z z' : Addr T} (a : Aside z) (n : Bare z) {f} (law : (lawOf T z).map f = lawOf T z')
    (p : Ties (Tied C' ld c) (Tied C' ld c') z z' f) {t t' F F'} (r : Rel C' ld c t t') (k : ∀ v u u', Rel C' ld c' u u' → F v u ≤ F' (f v) u') :
    val (left' e b) F (call z) t ≤ val (tabled (lawOf T)) F' (call z') t' := by
  obtain ⟨U, u, K⟩ := t
  rw [through_side _ (routes_side e b a)]
  exact reads_le (reads_side keep n) (reads_tabled z') law p r k
theorem cq_side (b : Bool) (c : Core G) {z : Addr T} (a : Aside z) (n : Bare z) (p : Plain C' ld c z) (l : ¬ Left C' ld c z) (r : ¬ Right c z) :
    Cq (left' e b) (tabled (lawOf T)) (Rel C' ld c) (fun _ => Rel C' ld c) (call z) (call z) := fun _ _ _ _ i k =>
  val_side e b a n (PMF.map_id _) (ties (.plain z p) (fun _ => .rfl) l r) i k
theorem cq_base (b : Bool) (c : Core G) {z : Ora T} (n : Aside (.inl z : Addr T)) :
    Cq (left' e b) (tabled (lawOf T)) (Rel C' ld c) (fun _ => Rel C' ld c) (base z) (base z) :=
  cq_side e b c (z := .inl z) n (by rcases z with x | _ | _ | _ <;> first | trivial | cases x <;> trivial) trivial id id
theorem cq_pub (c : Core G) (z : Ora T) : Cq (left' e true) (tabled (lawOf T)) (Rel C' ld c) (fun _ => Rel C' ld c) (base z) (base z) := by
  rcases base_cases z with ⟨d, x, rfl⟩ | a
  · intro ⟨U, u, K⟩ t F F' r k
    obtain rfl : u = [] := r.1
    refine (through_box _ (ρ := asking) (z := .inl (.h (.dealDraw d x))) (x := .ask d x) id (id_map _).symm).le.trans ?_
    refine le_trans ?_ (reads_le (reads_base keep d x) (reads_tabled _) (PMF.map_id _) (ties (.plain _ trivial) (fun _ => .rfl) id id) r k)
    simp only [lateHost, lateGen, List.find?_nil, val_ask, val_ret]; rfl
  · exact cq_base e true c a
variable (s : Box' T)
theorem got_some {α : Type} (a : α) : got (T := T) (some a) = pure a := rfl
theorem deal_to {D N} {c : Core G} {m} {x : Deal G} (z : Cell G) {f : x.Ans → z.Ans} {g : z.Ans → x.Ans} (fg : ∀ v, g (f v) = v)
    (law : x.law.map f = z.law) (pid : c.pid = s.pid) (made : c.made = s.made) (md : (s.made m).isSome)
    (p : Ties (T := T) (Tied C' ld c) (Tied C' ld c) (.inr (.deal m x)) (.inr z) f) :
    Cp (left' e false) (tabled (lawOf T)) D N (Rel C' ld c) (fun _ => Rel C' ld c) (dealOf 2 s m x) (up (g <$> cell z)) := by
  refine cp_of (c := Sane c) (fun _ _ r => r.2.2.sane) fun sane => ?_
  obtain ⟨l, hp⟩ := sane.made m (made ▸ md)
  obtain ⟨V, hp⟩ := Option.isSome_iff_exists.1 (pid ▸ hp)
  obtain ⟨i, hm⟩ := Option.isSome_iff_exists.1 md
  have u : dealOf 2 s m x = up (cell (.draw m V .role) >>= fun d => base (.h (.dealDraw d x))) := by
    simp only [dealOf, drawOf, up, OptionT.lift_bind, hp, hm, got_some, pure_bind]; rfl
  rw [u]
  refine cp_up fun ⟨U, u, K⟩ t' F F' r k => ?_
  obtain rfl : u = [] := r.1
  rw [val_bind, val_map]
  refine (through_pure _ (ρ := tagged e) (z := .inr (.draw m V .role)) rfl).le.trans ?_
  refine (through_box _ (ρ := tagged e) (z := .inl (.h (.dealDraw (tag e m) x))) (x := .eval ⟨m, l⟩ x trivial) id (tagged_deal e l x)).le.trans ?_
  refine le_trans ?_ (reads_le (reads_own keep l x) (reads_tabled (.inr z)) law p r (F := F) fun v u u' r => (fg v).symm ▸ k v u u' r)
  simp only [lateHost, lateGen, val_ask, val_ret]; rfl
theorem deal_cp {D N} (n : ∀ t t', Rel C' ld (core s) t t' → N t t') {m} {x : Deal G} (p : Plain (T := T) C' ld (core s) (.inr (.deal m x)))
    (l : (s.made m).isSome → ¬ Left (T := T) C' ld (core s) (.inr (.deal m x))) :
    Cp (left' e false) (tabled (lawOf T)) D N (Rel C' ld (core s)) (fun _ => Rel C' ld (core s)) (dealOf 2 s m x) (dealOf 3 s m x) := by
  cases hm : s.made m with
  | none =>
    have a : dealOf 3 s m x = failure := by simp only [dealOf, hm]; rfl
    have b : dealOf 2 s m x = failure := by simp only [dealOf, drawOf, hm]; cases s.pid <;> rfl
    rw [a, b]; exact cp_fail n
  | some i =>
    have a : dealOf 3 s m x = up (id <$> cell (.deal m x)) := by simp only [dealOf, hm, id_map]; rfl
    rw [a]
    exact deal_to e s (.deal m x) (f := id) (fun _ => rfl) (PMF.map_id _) rfl rfl (by simp [hm])
      (ties (.plain _ p) (fun _ => .rfl) (l (by simp [hm])) id)
theorem draw_cp {D N} (c : Core G) (n : ∀ t t', Rel C' ld c t t' → N t t') {m V} {x : DrawName G} (p : Plain (T := T) C' ld c (.inr (.draw m V x)))
    (l : ¬ Left (T := T) C' ld c (.inr (.draw m V x))) :
    Cp (left' e false) (tabled (lawOf T)) D N (Rel C' ld c) (fun _ => Rel C' ld c) (drawOf 2 s m V x) (drawOf 3 s m V x) :=
  cp_got n fun _ _ => cp_up (cq_side e false c (z := .inr (.draw m V x)) (by cases x <;> trivial) trivial p l id)
theorem si_cp {D N} {c : Core G} {ms V} (pid : c.pid = s.pid) (made : c.made = s.made) (a : Honest ld) (b : c.star = some ms)
    (i : c.image = some V) (md : (s.made (ms ld)).isSome) :
    Cp (left' e false) (tabled (lawOf T)) D N (Rel C' ld c) (fun _ => Rel C' ld c) (dealOf 2 s (ms ld) (.opening V)) (up (cell .si)) := by
  have := deal_to (C' := C') e s (D := D) (N := N) (x := .opening V) .si (f := id) (g := id) (fun _ => rfl) (PMF.map_id _) pid made md
    (ties (.si ms V b a i) (fun _ => .rfl) (by simp [Left, b, i]) (by simp [Right, i]))
  rwa [id_map] at this
theorem atoms : Atoms C' ld 2 3 (left' e false) (tabled (lawOf T)) (Rel C' ld (core s)) s where
  low := by omega
  low' := by omega
  base _ n := cq_base e false _ (aside_base n)
  seed ms i j md D N _ := by
    have := deal_to (C' := C') e s (D := D) (N := N) (x := .seed C') .hidden (f := id) (g := id) (fun _ => rfl) (PMF.map_id _) rfl rfl md
      (ties (C' := C') (ld := ld) (c := core s) (.seed ms j i) (fun _ => .rfl) (by simp [Left, core, j]) (by simp [Right, core, j]))
    rwa [id_map] at this
  coin D N k := cp_got k fun m i => cp_of (c := Sane (core s)) (fun _ _ r => r.2.2.sane) fun sane => by
    have md := sane.mine m i
    have := deal_to (C' := C') e s (D := D) (N := N) (x := .coin) .coin (f := id) (g := id) (fun _ => rfl) (PMF.map_id _) rfl rfl md
      (ties (ld := ld) (.coin m i) (fun _ => .rfl) (fun h => by rw [show (core s).made m = none from h] at md; simp at md) (by simp [Right, core, i]))
    rwa [id_map] at this
  root a D N k := cp_starOf k fun ms i j md => by
    have := deal_to (C' := C') e s (D := D) (N := N) (x := .root) (.root a) (f := id) (g := id) (fun _ => rfl) (PMF.map_id _) rfl rfl md
      (ties (ld := ld) (c := core s) (.root ms a j i) (fun _ => .rfl) (by simp [Left, core, j]) (by simp [Right, core, j]))
    rwa [id_map] at this
  kem m D N k := cp_got k fun V i => cp_map' (cp_of (c := Sane (core s)) (fun _ _ r => r.2.2.sane) fun sane => by
    obtain ⟨y, hm⟩ := Option.isSome_iff_exists.1 (show (s.made m).isSome from sane.kem m V i)
    have u : drawOf 2 s m V .kem = up (cell (.draw m V .kem)) := by simp only [drawOf, hm]; rfl
    rw [u]
    exact cp_up fun _ _ _ _ r k => val_side e false (z := .inr (.draw m V .kem)) (z' := .inr (.kem m)) trivial trivial (f := id)
      (PMF.map_id (unif Dig)) (ties (.kem m V i) (fun _ => .rfl) (by simp [Left, core, i]) (by simp [Right, core, i])) r k)
  si V i _ _ k := cp_starOf k fun ms a b md => si_cp e s rfl rfl a b i md
theorem grow {c c' : Core G} (pid : c'.pid = c.pid := by rfl) (made : c'.made = c.made := by rfl) (mine : c'.mine = c.mine := by rfl)
    (star : c'.star = c.star := by rfl) (kem : c'.kem = c.kem := by rfl) (image : c'.image = c.image := by rfl)
    (past : ∀ m, m ∉ c'.past → m ∉ c.past := by simp_all [core]) (sent : ∀ a j, ¬ c'.sent a j → ¬ c.sent a j := by exact fun _ _ => id) :
    Sub (Rel (T := T) C' ld c) (Rel C' ld c') := sub fun _ _ r => r.same pid made mine star kem image past sent
theorem send_cp {a j V ms ek} (ha : Honest a) (hj : Honest j) (st : s.star = some ms) (md : (s.made (ms a)).isSome) (n : s.sent a j = none) :
    Goes (left' e false) (tabled (lawOf T)) (Rel C' ld (core s)) (fun t t' => ∀ y, Rel C' ld (core (sentBox s a j y)) t t')
      (drawOf 2 s (ms a) V (.m (number j) ek)) (up (cell (.enc a j))) := by
  obtain ⟨y, hm⟩ := Option.isSome_iff_exists.1 md
  have u : drawOf 2 s (ms a) V (.m (number j) ek) = up (cell (.draw (ms a) V (.m (number j) ek))) := by simp only [drawOf, hm]; rfl
  rw [u]
  let c' : Core G := { core s with sent := fun a' j' => (a' = a ∧ j' = j) ∨ (core s).sent a' j' }
  have same (y) : core (sentBox s a j y) = c' := by
    simp only [core, sentBox, c']; congr; funext a' j'
    by_cases i : a' = a
    · subst i; by_cases k : j' = j <;> simp [k]
    · simp [i]
  refine cp_up fun _ _ _ _ r k => val_side e false (c := core s) (c' := c') (z := .inr (.draw (ms a) V (.m (number j) ek))) (z' := .inr (.enc a j)) trivial trivial
    (f := id) (PMF.map_id (unif Key)) (burns (c := core s) (.inr ⟨ms, a, j, st, ha, hj, rfl, rfl, by simp [core, n]⟩) (by simp [Right, core, n])
      (fun _ _ r => r.same rfl rfl rfl rfl rfl rfl (fun _ => id) (by simp [c'])) (fun y y' l => ?_) (fun sane h => ?_) (by simp [Right, c']))
    r fun v u u' r => k v u u' fun y => same y ▸ r
  · cases l with
    | plain _ p => exact ⟨fun i => by subst i; exact p ms a j st ha hj rfl rfl, fun i => by subst i; exact p⟩
    | _ => simp
  · rcases h with h | ⟨ms', a', b, i, ha', hb, k, l, o⟩
    · simp [c', core, st] at h
    · obtain rfl : ms = ms' := by simpa [c', core, st] using i
      obtain rfl := sane.inj i ha' ha k
      obtain rfl : b = j := Fin.ext (by simpa [number] using l)
      simp [c'] at o
theorem moves (x : Op T) (n : ¬ x.isOra) : Moves C' ld 2 3 (left' e false) (tabled (lawOf T)) (Rel C' ld) s x := by
  have At (s : Box' T) := atoms (C' := C') (ld := ld) e s
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, Op.isOra, not_true_eq_false] at p n
  case own i x =>
    refine moves_own fun _ => cq_weak (cq_side e false _ (z := .inr (.seed i x)) trivial trivial trivial id id) (fun _ _ r => r) fun _ => ?_
    cases x <;> exact grow (past := fun _ => id)
  case make => exact moves_make (by omega) (by omega) fun g r => cp_sub (sub fun _ _ t => t.made g) (draw_cp e _ _ yes trivial id)
  case draw m _ _ =>
    exact moves_draw (draw_cp e s _ yes trivial id) fun j _ g => cp_sub grow (draw_cp e s _ yes (fun ms a b i => g ms i a b)
      fun h => h.elim (by simp) fun ⟨ms, a, b, i, j, k, l, o, _⟩ => g ms i a b j k l o)
  case deal m x =>
    refine moves_deal fun g g' => ?_
    by_cases l : Late C' x <;> simp only [l, if_true, if_false]
    · refine ⟨grow, deal_cp e { s with past := m :: s.past } yes ?_ fun _ => ?_⟩
      · cases x
        exacts [g rfl, fun ms a i j k => (g' ms i a j k l).2 rfl, fun ms i j _ k => (g' ms i ld j k l).1 rfl, fun ms i j k => (g' ms i ld j k l).1 rfl]
      · cases x
        exacts [l.elim, by simp [Left, core], by simp [Left, core], fun h => h.elim (by simp [core]) fun ⟨_, ms, i, j, k⟩ => (g' ms i ld j k l).1 rfl]
    · refine ⟨fun _ _ r => r, deal_cp e s yes ?_ fun md => ?_⟩
      · cases x
        exacts [g rfl, (l trivial).elim, fun _ _ _ k => (l k).elim, (l trivial).elim]
      · cases x
        exacts [fun h => by rw [show s.made m = none from h] at md; simp at md, (l trivial).elim, fun k => l k.1, (l trivial).elim]
  case ek => exact moves_ek At fun a b => sub fun _ _ r => r.ek a b
  case dec => exact moves_dec At grow
  case star => exact moves_star fun a _ b => sub fun _ _ r => r.star a b
  case send => exact moves_send At fun _ _ a b c d f => send_cp e s a b c d f
  case image V _ =>
    exact moves_image At fun i => cp_starOf yes fun ms a b md =>
      cp_sub (sub fun _ _ r => r.image (by simp [core, i]) b) (si_cp e s rfl rfl a b rfl md)
  case close => exact moves_close (by omega) (by omega) fun _ => grow (past := fun _ => id)
theorem worth_le' (c : Win T) (B : Caller T) : worth₂ C' ld c 2 (left' e true) (left' e false) (fun _ => none, [], fun _ => none) B ≤
    worth₂ C' ld c 3 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B := by
  have := worth_le c (C' := C') (ld := ld) (lv := 2) (lv' := 3) (h' := tabled (lawOf T)) (k' := tabled (lawOf T)) (h := left' e true) (k := left' e false)
    (fun _ => True) (fun _ _ => trivial) (fun s => Rel C' ld (core s)) (fun _ => 0) (t₀' := fun _ => none) (t₀ := (fun _ => none, [], fun _ => none)) (d := 0)
    (fun x => ⟨⟨rfl, trivial, tied_fresh x _⟩, le_rfl⟩)
    (fun s z => by rw [ask_low C' ld (by omega), ask_low C' ld (by omega)]; exact cq_pub e _ z) (fun s y => cq_pub e _ _)
    (fun s x n _ _ => stays_of (cp_weak (moves e s x n) (fun _ _ r => r) fun _ _ _ r => ⟨r, le_rfl⟩)) B
  rwa [add_zero] at this
end RimeCapped.Keygen.Hops.Couple.Two
