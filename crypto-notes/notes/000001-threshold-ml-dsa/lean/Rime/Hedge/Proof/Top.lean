import Rime.Hedge.Proof.Games
import Rime.Proof.Game.MassWork
import Rime.Proof.HashBytes.OrderSize
/-! # With private cells, the hedge is a table of the adversary -/
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Hedge
open Classical Function Common Common.Hop Rime.Encoding
open Model (Tests Counts Move Output setting signer code)
variable {ρ : Row} {W : World ρ.n} {α β E : Type} (w : Wire (setting ρ W))

abbrev Drawn := Salts ρ → Option (B (code w).L)
abbrev held := keep (O := Wide.Spot) (X := Bytes) (VO := fun _ => Wide.Stream) (E := Uses ρ) (E' := Salts ρ) (unif (B (code w).L))
theorem passes (p : Up w (Uses ρ) α) (t : Drawn w) : (p.via (wide w)).serve (held w) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask c k ih => rcases c with z | e <;> exact congrArg (Prog.ask _) (funext ih)
theorem moved (y : Move ρ W) (F : y.Reply → β) (s) :
    (F <$> move w y).serve (plain w) s = (fun r => (F r.1, r.2)) <$> plain w (.inr y) s := rfl
theorem plain_owners {y : Move ρ W} (h : ∀ i d, y ≠ .recover i d) (s) : Leaves (fun r => owners r.2 = owners s) (plain w (.inr y) s) :=
  Keygen.leaves_via _ (Keygen.leaves_mono (answer_keeps _ y s) fun _ u => u.2 h)
theorem leaves_over {Q : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P p) (e : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h e
theorem move_same (y : Move ρ W) (s) (t : Drawn w) (F : y.Reply → List (Fin ρ.n)) (h : Leaves (fun r => owners r.2 = F r.1) (plain w (.inr y) s)) :
    ((plain w (.inr y) s).via (wide w)).serve (held w) t =
      (fun r => ((r.1.1, r.2), r.1.2.drawn)) <$> ((fun b => (b, (⟨F b, t⟩ : Noted w))) <$> move w y).serve (plain w) s ∧
    Leaves (fun r => r.1.2.parties = owners r.2) (((fun b => (b, (⟨F b, t⟩ : Noted w))) <$> move w y).serve (plain w) s) := by
  rw [passes, moved, Functor.map_map]
  exact ⟨rfl, leaves_over h fun _ u => u.symm⟩
theorem unhedge_other {y : Move ρ W} (h : ¬ Commits y) (h' : ∀ i d, y ≠ .recover i d) (x t) : unhedge w (.inr (y, x)) t = (·, t) <$> move w y := by
  rcases y with _ | _ | _ | _ | _ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩ <;> first | rfl | exact (h ⟨_, _, _, rfl⟩).elim | exact (h' _ _ rfl).elim
/-- One step. -/
theorem step_same (y s) (t : Drawn w) : (hedged w y s).serve (held w) t =
    (fun r => ((r.1.1, r.2), r.1.2.drawn)) <$> (unhedge w y ⟨owners s, t⟩).serve (plain w) s ∧
    Leaves (fun r => r.1.2.parties = owners r.2) ((unhedge w y ⟨owners s, t⟩).serve (plain w) s) := by
  rcases y with o | ⟨y, x⟩
  · have e : (unhedge w (.inl o) ⟨owners s, t⟩).serve (plain w) s = (fun r => ((r.1, ⟨owners s, t⟩), r.2)) <$> plain w (.inl o) s := rfl
    rw [e, hedged, passes, Functor.map_map]
    exact ⟨rfl, leaves_over (P := fun r => r.2 = s) (leaves_map _ fun _ => rfl) fun _ u => congrArg owners u.symm⟩
  by_cases h : Commits y
  · obtain ⟨m, hd, salt, rfl⟩ := h
    have nm : (owners s)[m]? = (s.processes[m]?).map (·.2.i) := List.getElem?_map
    rw [hedged, unhedge]; dsimp only; rw [nm]
    cases s.processes[m]? with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      have one (o) (t' : Drawn w) := move_same w (.request m (.commit hd (salted w o))) s t' (fun _ => owners s) (plain_owners w (y := .request m (.commit hd (salted w o))) (fun _ _ e => by cases e) s)
      simp only [Option.map_some, Option.elim_some, Prog.serve, keep]
      cases c : t (p.2.i, salt, x) with
      | none =>
        refine ⟨congrArg (Prog.draw _) (funext fun o => Eq.trans ?_ (one o _).1), fun o => (one o _).2⟩
        exact congrArg (Prog.serve _ _) (by dsimp only; congr; exact Subsingleton.elim _ _)
      | some o =>
        have u : update t (p.2.i, salt, x) (some o) = t := by rw [← c, update_eq_self]
        simp only [Option.elim_some, pure_bind, u]
        exact one o t
  rw [(other w h x _).2]
  by_cases h' : ∀ i d, y ≠ .recover i d
  · rw [unhedge_other w h h']; exact move_same w y s t _ (plain_owners w h' s)
  · simp only [not_forall, not_not] at h'
    obtain ⟨i, d, rfl⟩ := h'
    have e : unhedge w (.inr (.recover i d, x)) ⟨owners s, t⟩ =
        (fun b : Bool => (b, (⟨if b then owners s ++ [i] else owners s, t⟩ : Noted w))) <$> move w (.recover i d) :=
      congrArg (· <$> move w (.recover i d)) (funext fun b => by cases b <;> rfl)
    rw [e]
    exact move_same w (.recover i d) s t _ (Keygen.leaves_via _ (answer_recover _ i d s))
theorem run_same (fin : α → Model.State ρ W → Up w (Uses ρ) β) (p : Prog _ (Heard w) α) : ∀ s (t : Drawn w),
    Prod.fst <$> (p.serve (hedged w) s >>= fun r => (fin r.1 r.2).via (wide w)).serve (held w) t =
      (p.serve (unhedge w) ⟨owners s, t⟩).serve (plain w) s >>= fun r => fin r.1.1 r.2 := by
  induction p with
  | ret a => exact fun s t => (congrArg _ (passes w (fin a s) t)).trans ((Functor.map_map ..).trans (id_map' _))
  | draw q k ih => exact fun s t => congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    intro s t
    show Prod.fst <$> ((hedged w x s >>= fun r => (k r.1).serve (hedged w) r.2) >>= _).serve _ t =
      (unhedge w x _ >>= fun r => (k r.1).serve (unhedge w) r.2).serve (plain w) s >>= _
    rw [LawfulMonad.bind_assoc, Keygen.serve_bind', Keygen.serve_bind', (step_same w x s t).1, bind_map_left, _root_.map_bind,
      LawfulMonad.bind_assoc]
    refine Keygen.bind_congr_leaves (step_same w x s t).2 fun r u => (ih _ _ _).trans ?_
    rw [← u]
variable (k : Counts) (fewest : Prop) (weak : Bool)
theorem last_wide (f s) : (last w k fewest weak f s : Up w (Uses ρ) Bool).via (wide w) = last w k fewest weak f s := by
  rw [last, last, Keygen.via_via]; congr 1; funext z
  rcases z with x | rho | x | y
  case a => simp only [att, Wide.expandA, Keygen.via_each, Hop.via_map]; rfl
  all_goals rfl
theorem late_same (A : Player w (Output ρ W)) :
    lazy (both (fun _ => unif Wide.Stream) (unif _) _) (play ((first w).via (wide w)) (hedged w) (last w k fewest weak) A) (fun _ => none) =
      lazy (both (fun _ => unif Wide.Stream) (unif _) _) (play (first w) (plain w) (last w k fewest weak) A.bare) fun _ => none := by
  refine Eq.trans (congrArg _ (funext fun c => ?_)) ((kept _ _ _ (fun _ => none) fun _ => none).trans (congrArg (lazy _ · _) ?_))
  · rcases c with _ | _ | _ <;> rfl
  rw [play, play, Keygen.serve_bind', passes, bind_map_left, _root_.map_bind]
  refine Keygen.bind_congr_leaves (P := fun r : _ × Model.State ρ W => owners r.2 = []) (leaves_bind (leaves_true _) fun _ _ => rfl) fun y u => ?_
  simp only [← last_wide w k fewest weak]
  refine (run_same w _ _ _ _).trans ?_
  rw [u, Player.bare, ← bind_pure_comp, Keygen.serve_bind', LawfulMonad.bind_assoc]; rfl

/-! ## Counts -/
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_serve {a b : ℕ} (ora : ∀ x s, o x → Law.Calls o' (h x s) a) (msg : ∀ x s, ¬ o x → Law.Calls o' (h x s) b)
    (p : Prog Q R α) : ∀ s n N, Law.Calls o p n → Law.Calls (!o ·) p N → Law.Calls o' (p.serve h s) (a * n + b * N) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw p k ih => exact fun s n N c c' b hb => ih b s n N (c b hb) (c' b hb)
  | ask x k ih =>
    intro s n N c c'
    have c1 := c.1; have c2 := c.2; have d1 := c'.1; have d2 := c'.2
    cases hx : o x
    · simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      exact Hop.calls_le (msg x s (by simp [hx])) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by rw [Nat.add_sub_cancel]; ring_nf; omega)
    · simp only [hx, Bool.toNat_false, Bool.not_true, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
      exact Hop.calls_le (ora x s hx) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by rw [Nat.add_sub_cancel]; ring_nf; omega)
end
theorem att_calls (z) : Law.Calls marked (att w z : Up w E _) 1 := by
  rcases z with x | rho | x | y
  case a => exact Law.calls_mono (calls_each (n := 5 * 0) fun _ => calls_each fun _ => Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩) (by omega)
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem hon_calls (i z) : Law.Calls marked (hon w i z) 1 := by
  rcases z with x | rho | x | y
  · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact att_calls w (.a rho)
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem wide_calls {p : Up w (Uses ρ) α} {n} (h : Law.Calls marked p n) : Law.Calls marked (p.via (wide w)) n :=
  Law.calls_mono (calls_via (k := 1) h fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨le_rfl, fun _ => trivial⟩) (by omega)
section
variable (hρ : ρ ∈ allowed)
include hρ
theorem work_le : Keygen.work (setting ρ W) (Share.work ρ) ≤ 2 ^ 19 := by
  obtain ⟨⟨-, -, n⟩, -, K⟩ := allowed_sizes ρ hρ
  have := Whole.parts_len (G := setting ρ W) n
  have a : (setting ρ W).width + 1 ≤ 38 := by show ρ.n + _ + 1 ≤ 38; omega
  have b : Share.work ρ ≤ 34 * 245 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.pow_le_pow_left a 2
  unfold Keygen.work; omega
theorem first_calls : Law.Calls marked (first w) (2 ^ 19) :=
  calls_le (calls_each (n := 1) fun j => by split; exacts [Law.calls_map.2 (hon_calls ..), trivial]) (fun _ => trivial) (m := 0)
    (by have := (allowed_sizes ρ hρ).1.2.2; omega)
theorem plain_calls (y s) : Law.Calls marked (plain w (.inr y) s) (2 ^ 19) :=
  Law.calls_mono (calls_via (k := 1) ((Model.work_holds ρ hρ W).2.1 _ y s) fun z => hon_calls w _ z) (by have := work_le (W := W) hρ; omega)
theorem last_calls (f s) : Law.Calls marked (last w k fewest weak f s : Up w E _) (2 ^ 19) :=
  Law.calls_mono (calls_via (k := 1) ((Model.work_holds ρ hρ W).2.2 k fewest weak _ s) fun z => att_calls w z) (by have := work_le (W := W) hρ; omega)
theorem hedged_calls (y s) : Law.Calls marked (hedged w (.inr y) s) (2 ^ 19) := by
  obtain ⟨y, x⟩ := y
  by_cases h : Commits y
  · obtain ⟨m, hd, salt, rfl⟩ := h
    rw [hedged]
    cases s.processes[m]? with
    | none => trivial
    | some p => exact ⟨Nat.zero_le _, fun o => wide_calls w (plain_calls w hρ _ s)⟩
  · rw [(other w h x _).2]; exact wide_calls w (plain_calls w hρ y s)
end
theorem shown_calls (o s) : Law.Calls marked (plain w (.inl o) s) 1 := by
  cases o <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem unhedge_calls (y t) : Law.Calls Sum.isLeft (unhedge w (.inr y) t) 0 ∧ Law.Calls (!·.isLeft) (unhedge w (.inr y) t) 1 := by
  rcases y with ⟨_ | _ | _ | _ | _ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩, x⟩
  case request.commit =>
    rw [unhedge]
    cases t.parties[m]? with
    | none => exact ⟨trivial, trivial⟩
    | some i =>
      rw [Option.elim_some]
      cases t.drawn (i, salt, x) with
      | none => exact ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | some o => exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  all_goals exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem bare_counts {A : Player w (Output ρ W)} {qH qM} (c : ∀ vk, Law.Calls Sum.isLeft (A vk) qH) (m : Sends Sum.isLeft A qM) :
    Calls A.bare qH ∧ Moves A.bare qM :=
  ⟨fun vk => Law.calls_map.2 (Law.calls_mono (calls_serve (a := 1) (b := 0)
      (fun | .inl _, _, _ => ⟨le_rfl, fun _ => trivial⟩) (fun | .inr y, t, _ => (unhedge_calls w y t).1 | .inl _, _, u => (u rfl).elim)
      _ _ _ _ (c vk) (m vk)) (by omega)),
    fun vk => Law.calls_map.2 (Law.calls_mono (calls_serve (a := 0) (b := 1)
      (fun | .inl _, _, _ => ⟨le_rfl, fun _ => trivial⟩) (fun | .inr y, t, _ => (unhedge_calls w y t).2 | .inl _, _, u => (u rfl).elim)
      _ _ _ _ (c vk) (m vk)) (by omega))⟩

theorem free : Free := fun ρ hρ W w A qH qM c m => by
  obtain ⟨c', m'⟩ := bare_counts w c m
  refine ⟨fun k fewest weak => ?_, c', m', ?_⟩
  · have e₁ := chance_down w k fewest weak who' spot' (fun p => p.via (wide w)) (fun g _ p => wide_down w g p) (host w) (hedged w)
      (hedged_down w) (hedged_keeps w) (Keygen.leaves_via _ (first_zero w)) A
    have e₂ := chance_down w k fewest weak Prod.fst spot id (fun _ _ _ => rfl) _ (plain w) (plain_down w) (plain_keeps w) (first_zero w) A.bare
    have e₃ : forgeChance w k fewest weak A.bare = _ := Eq.trans ?_ e₂
    · have n₁ : Law.Calls marked (play ((first w).via (wide w)) (hedged w) (last w k fewest weak) A) (qH + 2 ^ 19 * (qM + 2)) :=
        calls_le (wide_calls w (first_calls w hρ)) (fun y => calls_add (calls_serve (a := 1) (b := 2 ^ 19)
          (fun | .inl o, s, _ => wide_calls w (shown_calls w o s)) (fun | .inr y, s, _ => hedged_calls w hρ y s | .inl _, _, u => (u rfl).elim)
          _ _ _ _ (c _) (m _)) fun _ => last_calls w k fewest weak hρ ..) (by omega)
      have n₂ : Law.Calls marked (play (first w) (plain w) (last w k fewest weak) A.bare) (qH + 2 ^ 19 * (qM + 2)) :=
        calls_le (first_calls w hρ) (fun y => calls_add (calls_serve (a := 1) (b := 2 ^ 19)
          (fun | .inl o, s, _ => shown_calls w o s) (fun | .inr y, s, _ => plain_calls w hρ y s | .inl _, _, u => (u rfl).elim)
          _ _ _ _ (c' _) (m' _)) fun _ => last_calls w k fewest weak hρ ..) (by omega)
      have l₁ := late (H := Fin ρ.n) (fun _ => unif Wide.Stream) (unif _) inferInstance nameOf name_spot' spot_apart' _ n₁
      have l₂ := late (H := Fin ρ.n) (who := Prod.fst) (fun _ => unif Wide.Stream) (unif _) inferInstance nameOf name_spot spot_apart _ n₂
      have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
      have t : term ρ qH qM = 2 * loss (Fin ρ.n) Key (qH + 2 ^ 19 * (qM + 2)) := by
        rw [term, loss, card, Fintype.card_fin]; push_cast; ring
      rw [late_same] at l₁
      have join {a b c d : ℝ} (h₁ : a ≤ b + d ∧ b ≤ a + d) (h₂ : c ≤ b + d ∧ b ≤ c + d) : |a - c| ≤ 2 * d :=
        abs_le.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
      dsimp only [id] at l₁ l₂ e₃
      rw [← e₁] at l₁; rw [← e₃] at l₂
      rw [t]; exact join l₁ l₂
    · rw [forgeChance, Model.chance, Model.game, chance_on, chance_on]
      refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
      rw [play, play]
      refine congrArg _ (funext fun y => ?_)
      rw [← bind_pure_comp, Keygen.serve_bind', LawfulMonad.bind_assoc]; rfl
  · obtain ⟨⟨t, -, n⟩, -⟩ := allowed_sizes ρ hρ
    rw [term, unit, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a : 2 * ρ.n * qH ≤ 4 * ((ρ.t + 1) * qH) := by nlinarith
    have b : 2 * ρ.n * (2 ^ 19 * (qM + 2)) ≤ 10 * (2 ^ 19 * (qM + 2)) := Nat.mul_le_mul_right _ (by omega)
    have d : ρ.n ^ 2 ≤ 25 := Nat.pow_le_pow_left n 2
    exact_mod_cast (show 2 * ρ.n * (qH + 2 ^ 19 * (qM + 2)) + ρ.n ^ 2 ≤ 4 * ((ρ.t + 1) * qH + 2 ^ 35 * (qM + 1) + 2 ^ 86) by
      rw [Nat.mul_add]; omega)
theorem numbers (f : Free) (h : Rime.Numbers) (h' : NumbersNamedRnd) : Numbers := fun ρ hρ W U i w k pre cap weak A qH qM c m => by
  obtain ⟨near, c', m', small⟩ := f ρ hρ W w A qH qM c m
  have up (fewest) := (abs_le.1 (near k fewest weak)).2
  have b := h' ρ hρ W U i w k pre cap weak A.bare qH qM c' m'
  refine ⟨fun δ d g => ?_, by linarith [up True, b.1], by linarith [up False, b.2]⟩
  have a := h ρ hρ W U i w k δ d pre cap g weak A.bare qH qM c' m'
  exact ⟨by linarith [up True, a.1], by linarith [up False, a.2]⟩
end Rime.Hedge
