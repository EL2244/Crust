import RangeKeys.Proof.FewRankQuantum
import RangeKeys.Statement.ListsQuantum
import RangeKeys.Proof.ListsCount
import RangeKeys.Proof.ListsEuf
import RangeKeys.Proof.ListsTop
import RangeKeys.Proof.FullQuantum
/-! # The reductions for lists are quantum programs, and the bound with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {Q Z I' α' T α : Type} {R : Q → Type} {V : Z → Type}
  {E : Fin G.f ↪ Party G} {w : ℕ}

theorem small_lists : Hop.Small Move.isHash (Move.Reply (Y := Y) (X := X)) :=
  small_of_kinds [Out, Dig × Cover G, X.Bits × Op] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by cases x <;> first | (cases hx; done) | simp
theorem pointwise (a : Rho × Mat) (sk) :
    Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (Y := Y) (X := X) a x s).via (below sk) := fun x s hx => by
  cases x with
  | hash y => exact ⟨Full.read (.h y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | commit e op => exact ⟨Full.read (.g e op), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | draw e σ => exact ⟨Full.read (.draw e σ), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx

/-! ## The forger for the fixed corrupt set -/
variable (E) in
abbrev relay (Y : Pool G) (X : Full.Dealing G) := Solver.inward (wrap E Y X) fun _ => False
theorem toFull_relay (𝒜 : Adversary Y X) : toFull E 𝒜 = (relay E Y X).run 𝒜 :=
  (toFull_eq E 𝒜).trans (Solver.inward_run (wrap E Y X) _ 𝒜).symm
theorem wrap_costs (h : Y.Fit E w) (b : Bool) :
    Solver.Costs (wrap E Y X) Move.isHash (mark G X b) (fare G b + b.toNat * ((Y.n + 1) * w)) := by
  refine ⟨fun i => ?_, fun x u hx => .map ?_, fun _ _ => trivial⟩
  · exact .map ((Prog.Calls.each fun _ => lowH_calls b h.base.calls.1).mono (by nlinarith [Nat.zero_le (fare G b), Nat.zero_le (b.toNat * w)]))
  · cases x with
    | hash | commit | draw => exact absurd rfl hx
    | «open» κ L => exact .pure _ _
    | turn L κ t => exact .ite (.map ((playTurn_calls L E _ b h.base.size.1 ..).mono (Nat.le_add_right ..))) (.pure _ _)
    | sign j m =>
      exact .ite (.map ((lowH_calls b (h.base.calls.2.1 _ _)).mono
        (by nlinarith [Nat.zero_le (fare G b), Nat.zero_le (b.toNat * (Y.n * w))]))) (.pure _ _)
theorem relays (h : Y.Fit E w) : Compose.Relays (relay E Y X) Move.isHash Full.Move.isHash (fun _ => ()) routine []
    (fun _ => True) (Y.perStep w) (G.N + 2) where
  reads := by
    refine Solver.inward_reads (L := wrap E Y X) (p := fun _ => False) (data := fun _ => ()) (fun s x hx => ?_)
      fun o x k hx => ?_
    · cases x with
      | hash | commit | draw => rfl
      | _ => cases hx
    · cases x with
      | hash | commit | draw => exact weigh_below rfl (le_max_left ..)
      | _ => cases hx
  calls := Solver.inward_steps (b := true) (by
    have := wrap_costs (X := X) h true
    simp only [fare, if_true, Bool.toNat_true, one_mul] at this
    have e : mark G X true = Sum.elim Full.Move.isHash fun _ => true && @decide False (propDecidable _) := funext fun y => by
      rcases y with y | y <;> simp [mark, onBelow]
    rw [e] at this; exact this)
  sends := Solver.inward_steps (b := false) (by
    have := wrap_costs (X := X) h false
    simp only [fare, Bool.false_eq_true, if_false, Bool.toNat_false, zero_mul, add_zero] at this
    have e : mark G X false = Sum.elim (!Full.Move.isHash ·) fun _ => false && decide False := funext fun y => by
      rcases y with y | y <;> simp [mark, onBelow]
    rw [e] at this; exact this)
  uniform := ⟨fun z => z.2.elim, fun z => z.2.elim⟩
  passing o x hx := by
    cases x with
    | hash | commit | draw => exact .inr ⟨.inl _, rfl, rfl, rfl⟩
    | _ => cases hx
  covers y hy := by
    rcases y with (x | ⟨e, op⟩ | _ | _) | ⟨e, σ⟩ | _ | _ | _
    exacts [⟨.hash x, rfl, rfl⟩, ⟨.commit e op, rfl, rfl⟩, (nomatch hy), (nomatch hy), ⟨.draw e σ, rfl, rfl⟩, (nomatch hy),
      (nomatch hy), (nomatch hy)]
theorem runs_of [Nonempty α'] {o' : Q → Bool} (L : Layer _ (Move.Reply (Y := Y) (X := X)) (Forgery Y) I' R α')
    {F : Adversary Y X → I' → Prog Q R α'} {data : L.σ → T} {fits ans kinds k n c} (e : ∀ 𝒜, F 𝒜 = L.run 𝒜)
    (h : Compose.Ready L Move.isHash o' data fits ans kinds k n c) : Runs o' F fits ans kinds k n c :=
  ⟨L.σ, L.ν, L.first, L.host, L.last, data, (funext e : F = L.run) ▸ h.reduction small_lists⟩
theorem runs_full (h : Y.Fit E w) [Nonempty (RangeKeys.Forgery (bare G))] :
    Runs Full.Move.isHash (toFull (Y := Y) (X := X) E) (fun _ => True) routine [] 1 (Y.perStep w) 1 :=
  have r := relays (X := X) h
  runs_of (relay E Y X) toFull_relay ⟨_, _, rfl, le_rfl, r.reads, r.calls, fun _ _ => trivial, r.uniform, Full.small_full,
    .inr (.inr ⟨r.passing, le_rfl⟩)⟩
theorem after_of [Nonempty α'] (h : Y.Fit E w) {o' : Q → Bool} {F : RangeKeys.Adversary (bare G) → I' → Prog Q R α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare G)) → Prog (Q ⊕ Z) (Two R V) x.Reply} {k n c} (p : Solver.Prepared o' F fits ans k n c) :
    RunsAfter Y X E w o' F fits ans k n c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := (relays (X := X) h).comp ((Full.relays (G := bare G) (X := bareDealing X) E).comp p)
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  refine runs_of _ (fun 𝒜 => ?_) r
  rw [toFirst, Full.toBase_relay (G := bare G) E, toFull_relay, composes, composes]

/-! ## The forger of an identity key -/
def eufWrap (Y : Pool G) (X : Full.Dealing G) (j : Fin Y.n) : Layer ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move.Reply (Y := Y) (X := X))
    (Forgery Y) G.Γ.PK (Two (fun _ : Bytes => Out) fun _ : Bytes => Option G.Γ.Sig) (Bytes × G.Γ.Sig) where
  σ := ((Rho × Mat) × Ring Y) × State Y
  Z := Full.Point G X
  V := Full.Point.Ans
  ν := Full.Point.law
  first pk := sample (unif (Rho × Mat)) >>= fun a => (fun k => ((a, update (fun i => (k i).1) j pk), (a, k), .empty)) <$>
    (each Y.n fun _ => onH G.Γ.keygen).via forging
  host x u := (fun r => (r.1, u.1, r.2)) <$> (host u.1.1 x u.2).via (asking j u.1.2)
  last f _ := pure (Y.str f.L f.pk, f.vouches (f.slot j))
theorem toEuf_wrap (𝒜 : Adversary Y X) (j : Fin Y.n) : toEuf 𝒜 j = (eufWrap Y X j).run 𝒜 := funext fun pk => by
  rw [toEuf_eq]
  refine congrArg (aside _) (Eq.trans (congrArg (Prog.bind _) (funext fun a => ?_)) (Law.bind_assoc ..).symm)
  refine Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.map_bind ..).symm
  have e := serve_abs (fun s : State Y => ((a, k), s)) (h := fun x s => (host a x s).via (asking j k))
    (h' := (eufWrap Y X j).host) (fun _ _ => rfl) (𝒜 (a, update (fun i => (k i).1) j pk)) .empty
  refine Eq.trans ?_ (congrArg (Prog.bind · fun r => (eufWrap Y X j).last r.1 r.2) e)
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rw [Common.via_serve]; rfl
theorem need_calls {G : Setting} {X : Full.Dealing G} (A : Mat) (y : Need G) :
    ((real A y).via (Full.route (X := X))).Calls hashed (toll y) := by
  have one {β : Type} {p : O G β} {k : ℕ} (h : p.Calls (fun _ => true) k) : (p.via (Full.route (X := X))).Calls hashed k := by
    simpa using Prog.Calls.via (k := 1) (g := Full.route (X := X)) (fun z => route_calls z) h
  have sh (κ l) (π : Plan G) (u) : (shares κ l π u).Calls (fun _ => true) (G.D * 1) :=
    .each fun _ => .ite (.pure _ _) (.map (.call_one _))
  refine one ?_
  cases y with
  | hash | commit => exact .call_one _
  | test | points | spare => exact .map (.call_one _)
  | sealed e => exact .bind (.call_one _) fun _ => .bind (.call_one _) fun _ => .pure _ 0
  | openings κ π u l => exact .map ((sh ..).mono (by simp [toll]))
  | response κ π v l c => exact .bind_le (sh ..) (fun _ => .bind (sh ..) fun _ => .pure _ 0) (by simp only [toll]; omega)
theorem turn_calls {G : Setting} {X : Full.Dealing G} (hN : 1 ≤ G.N) (a sk κ) (t : Turn G X) (s) :
    (Full.host a sk (t.move κ) s).Calls hashed (fare G true) := by
  have rd {z : Full.Point G X} (h : hashed z = false) : (Full.read z).Calls hashed 0 := .call_zero h 0
  cases t with
  | ask l x =>
    simp only [Turn.move, Full.host, RangeKeys.host]; split
    · exact .pure _ _
    · refine .map ?_
      rw [Common.via_via, Common.via_via]
      refine (via_spent (fun y => ?_) (act_toll hN ..)).mono (by simp [fare]; nlinarith)
      rw [← Common.via_via, via_call]; exact need_calls _ y
  | points i =>
    exact .ite (.bind_le (Count.quiet_each fun _ => rd rfl) (fun _ => .bind (rd rfl) fun _ => .pure _ 0) (Nat.zero_le _)) (.pure _ _)
  | seeds l =>
    simp only [Full.host]; split
    · exact .ite (.map ((Count.quiet_each fun _ => Count.quiet_each fun _ => .ite (.map (rd rfl)) (.pure _ 0)).mono (Nat.zero_le _)))
        (.pure _ _)
    · exact .pure _ _
  | scores i φ =>
    exact .ite (.bind_le (Count.quiet_each fun _ => rd rfl) (fun _ => .bind (.each fun _ => route_calls _) fun _ =>
      .bind (rd rfl) fun _ => .pure _ 0) (by simp [fare]; nlinarith)) (.pure _ _)
abbrev markL (G : Setting) (X : Full.Dealing G) : (Bytes ⊕ Bytes) ⊕ Full.Point G X → Bool :=
  Sum.elim Sum.isLeft fun z => true && decide (IsLot z)
theorem forging_calls {p : Full.Code G X α} {k : ℕ} (h : p.Calls hashed k) : (p.via forging).Calls (markL G X) k := by
  refine (Prog.Calls.via (k := 1) (fun z => ?_) h).mono (by omega)
  cases z
  case h | g | draw => exact .call_one _
  all_goals exact .call_zero (by simp only [markL, Sum.elim_inr, Bool.true_and]; exact decide_eq_false id) _
theorem onH_calls {p : P α} {k : ℕ} (h : p.Calls (fun _ => true) k) : (onH (G := G) (X := X) p).Calls hashed k := by
  exact (Prog.Calls.via (k := 1) (g := fun x => Full.read (G := G) (X := X) (.h x)) (fun _ => .call_one _) h).mono (by omega)
theorem ready_euf (h : Y.Fit E w) (j : Fin Y.n) : Compose.Ready (Solver.inward (eufWrap Y X j) IsLot) Move.isHash Sum.isLeft
    (fun _ => ()) (fun _ => True) eufRoutine [Dig × Cover G, X.Bits × Op] 1 (Y.perStep w) 1 := by
  have r : (Solver.inward (eufWrap Y X j) IsLot).Reads Move.isHash Sum.isLeft (fun _ => ()) eufRoutine (max · 1) := by
    refine Solver.inward_reads (L := eufWrap Y X j) (p := IsLot) (data := fun _ => ()) (fun s x hx => ?_) fun o x k hx => ?_
    · cases x with
      | hash | commit | draw => rfl
      | _ => cases hx
    · cases x with
      | hash y => exact weigh_below rfl (le_max_left ..)
      | commit | draw => exact weigh_side _ (le_max_right ..)
      | _ => cases hx
  refine
    ⟨_, fun _ => True, rfl, le_rfl, r, Solver.inward_steps (b := true) ⟨fun pk => ?_, fun x u hx => .map ?_, fun _ _ => trivial⟩,
      fun _ _ => trivial, ⟨?_, ?_⟩, ?_, .inr (.inr ⟨fun o x hx => ?_, le_rfl⟩)⟩
  · exact .sample_bind fun _ => .map (forging_calls ((Prog.Calls.each fun _ => onH_calls h.base.calls.1).mono
      (by unfold Pool.perStep; nlinarith)))
  · cases x with
    | hash | commit | draw => exact absurd rfl hx
    | «open» κ L => exact .pure _ _
    | turn L κ t =>
      simp only [host, via_ite, Common.via_map, up, Common.via_via (fun z => call (Sum.inl z)), via_call, asking]
      refine .ite (.map (forging_calls ((Prog.Calls.via (k := 1) (fun z => ?_) (turn_calls (G := L.on) h.base.size.1 ..)).mono
        (by simp [fare, Pool.perStep])))) (.pure _ _)
      cases z <;> exact (Prog.Calls.call _).mono (by simp [hashed])
    | sign i m =>
      simp only [host, via_ite, Common.via_map, via_call, asking]
      exact .ite (.map (.ite (.call_zero rfl _) (forging_calls ((onH_calls (h.base.calls.2.1 _ _)).mono
        (by unfold Pool.perStep; nlinarith))))) (.pure _ _)
  · rintro ⟨_ | _ | _ | _ | _ | _, z⟩
    exacts [z.elim, ⟨inferInstanceAs (Fintype (Dig × Cover G)), inferInstanceAs (Nonempty (Dig × Cover G)), rfl⟩,
      ⟨inferInstanceAs (Fintype (X.Bits × Op)), inferInstanceAs (Nonempty (X.Bits × Op)), rfl⟩,
      z.elim, z.elim, z.elim]
  · rintro ⟨_ | _ | _ | _ | _ | _, z⟩
    exacts [z.elim, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, z.elim, z.elim, z.elim]
  · exact small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
      fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h
  · cases x with
    | hash y => exact .inr ⟨.inl (.inl y), rfl, rfl, rfl⟩
    | commit e op => exact .inr ⟨.inr ⟨.g e op, trivial⟩, rfl, rfl, rfl⟩
    | draw e σ => exact .inr ⟨.inr ⟨.draw e σ, trivial⟩, rfl, rfl, rfl⟩
    | _ => cases hx
theorem runs_euf (h : Y.Fit E w) [Nonempty G.Γ.Sig] (j : Fin Y.n) : Runs Sum.isLeft (toEuf (X := X) · j) (fun _ => True) eufRoutine
    [Dig × Cover G, X.Bits × Op] 1 (Y.perStep w) 1 :=
  runs_of (Solver.inward (eufWrap Y X j) IsLot) (fun 𝒜 => (toEuf_wrap 𝒜 j).trans (Solver.inward_run _ _ 𝒜).symm) (ready_euf h j)
theorem solves : Solves := fun G _ _ E _ h W m =>
  have b := bare_fit h.base
  ⟨pointwise, fun _ n hA => let z := (Full.toBase_asks (G := bare G) E (n := sent G n) (m := m) (toFull_asks h hA)).2
      ⟨(Solver.cuts (G := bare G) (E := E) _ z).1, rank_cut z⟩, fun _ j => runs_euf h j, fun _ => runs_full h, after_of h (Solver.prepared_msis b m),
    fun j => ⟨after_of h (rank_key b W m j), after_of h (rank_sis b W m j)⟩⟩

/-! ## Numbers -/
section Numbers
variable {k d h a o c : ℕ} (hc : k + h + 2 * a + o ≤ c) {x y : ℝ}
  (hx : x ≤ y) (hy : 0 ≤ y)
theorem hides {o' : ℕ} (hc : k + h + o' ≤ c) : (Rules.quantum k d h).hideX 1 o' (1 / q ^ 17) ^ 2 ≤ 4 * (d * c * (1 / 2 ^ 390)) ∧
    0 ≤ (Rules.quantum k d h).hideX 1 o' (1 / q ^ 17) ∧ (Rules.quantum k d h).hideE 1 o' (1 / q ^ 17) ≤ c * (1 / 2 ^ 390) := by
  have q0 : (1 : ℝ) / q ^ 17 ≤ 1 / 2 ^ 390 := by norm_num [q]
  exact ⟨(Solver.hideX_sq hc (by positivity)).trans (by gcongr), by simp only [Rules.quantum, Gains.quantum]; positivity,
    (Solver.hideE_le hc (by positivity)).trans (by gcongr)⟩
include hc hx hy
theorem inner_lift (hd : d ≤ k) : let v := (Rules.quantum k d h).under id a
    liftFew v o (v.collide 2 o (1 / 2 ^ 512) + v.factor 1 o (2 ^ 512)) x ≤
    1.001 * y + (c ^ 3 * (299 / 2 ^ 512) + (d + 1) * c * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271) := by
  have g1 := Solver.factor_le (k := k) (d := d) (h := h) (o := o + 1 * a) (c := c) (by omega)
  have g2 := Solver.collide_le (k := k) (d := d) (h := h) (o := o + 2 * a) (c := c) (by omega) hd
  obtain ⟨g3, g3', g4⟩ := hides (k := k) (d := d) (h := h) (c := c) (o' := o + 1 * a) (by omega)
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have n1 : (0 : ℝ) ≤ c := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  simp only [liftFew, Rules.under, Gains.under, id]
  refine (Solver.root_le (y := y + (271 * c ^ 3 / 2 ^ 512 + 27 * c ^ 3 / 2 ^ 512 + c * (1 / 2 ^ 390) + 1 / 2 ^ 271))
    (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 271 by positivity]) (by positivity) g3').trans ?_
  nlinarith
theorem outer_lift : liftFew ((Rules.quantum k d h).under id a) 0 0 x ≤
    1.001 * y + ((d + 1) * c * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271) := by
  obtain ⟨g3, g3', g4⟩ := hides (k := k) (d := d) (h := h) (c := c) (o' := 0 + 1 * a) (by omega)
  have n1 : (0 : ℝ) ≤ c := by positivity
  have dc : (0 : ℝ) ≤ d * c := by positivity
  simp only [liftFew, Rules.under, Gains.under, id]
  refine (Solver.root_le (y := y + (c * (1 / 2 ^ 390) + 1 / 2 ^ 271)) (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 271 by positivity]) (by positivity) g3').trans ?_
  nlinarith
end Numbers
theorem atRowsQuantum_of (hQ : Quantumly) : AtRowsQuantum := by
  intro G Y X E w hY hX r hr hU 𝒜 k d h n m c caps hA hc hd hc'
  obtain ⟨fit, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit fac
  have b := hQ G Y X E w hY hX _ _ _ fit 𝒜 k d h n m caps hA
  have l : latticeFew (G := bare G) E (toFirst E 𝒜.shadow) Y.most r.widths (1 / 2 ^ 77) ≤
      1.004 * stockFew (G := bare G) E (toFirst E 𝒜.shadow) Y.most r.widths := by
    refine le_of_le_of_eq ?_ (mul_sum ..).symm
    exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (Rows.stmsis_nonneg _)
  have p : 0 ≤ stockFew (G := bare G) E (toFirst E 𝒜.shadow) Y.most r.widths :=
    sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (Rows.stmsis_nonneg _)
  have m1 : m ≤ (bare G).extra 0 (sent G n) m := by
    unfold Setting.extra; nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * 0), Nat.zero_le (sent G n)]
  simp only [bound, innerFew] at b
  generalize (bare G).extra 0 (sent G n) m = o at b hc m1
  generalize Y.added w n = a at b hc
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
  have c2 : (k + h + 2 * a + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hc.trans hc'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (Y.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have g : ((Rules.quantum k d h).under id a).set 2 (4 * G.L + 8 * m + 4 + o) G.L (G.L * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine Rows.set_le (d := d) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      simp only [id]; push_cast; linarith [show (4 * 4640 + 4 : ℝ) ≤ 2 ^ 256 by norm_num]
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g' := (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg Y.most)).trans (show _ ≤ (2 : ℝ) ^ 40 * (2 * (1 / 2 ^ 361)) by gcongr)
  have i := inner_lift hc (add_le_add g' l) (by positivity) hd
  have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜.shadow)) := by
    split; exacts [le_rfl, ENNReal.toReal_nonneg]
  generalize (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜.shadow))) = s at b z ⊢
  have n3 : (0 : ℝ) ≤ c ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * c := by positivity
  have j := outer_lift (d := d) hc (add_le_add (le_refl s) i) (by positivity)
  linarith
end RangeKeys.Lists
