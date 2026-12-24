import Rime.BoundSessions.Proof.KeyGeneration.DrawSigma
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Core Cp Cq DrawY KTab core cp_weak cq_weak drawLaw earlyHost fresh madeBox tabled tabled_le val_bind val_call yes)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
abbrev Both (T : Signer G) := Tab (Below T) × Unit × KTab G (DrawY G)
def Same (U : Tab (Below T)) (t : Both T) : Prop := look true t.1 t.2.2 = U
def EarlyRel (c : Core G) (U : Tab (Below T)) (t : Both T) : Prop := (∀ m, (c.made m).isSome → m < G.W.qRun) ∧ Same U t
abbrev earlyBox (T : Signer G) := early (T := T) (drawLaw G) drawRoute
theorem cq_and {S S' α : Type} {h : Host T S} {h' : Host T S'} {A : S → S' → Prop} {P : Prop} {p p' : Low T α}
    (e : P → Cq h h' A (fun _ => A) p p') : Cq h h' (fun t t' => P ∧ A t t') (fun _ t t' => P ∧ A t t') p p' :=
  fun t t' F F' r k => e r.1 t t' F F' r.2 fun _ _ _ a => k _ _ _ ⟨r.1, a⟩
theorem early_side {z : Ora T ⊕ Cell G} (a : OnSide true z) (a' : OnSide false z) :
    Cq (tabled (lawOf T)) (earlyBox T) Same (fun _ => Same) (call z) (call z) := by
  rintro _ ⟨U, ⟨⟩, K⟩ F F' rfl k
  rw [val_call, through_side _ (route_side a')]
  exact tabled_le id (PMF.map_id _) (by simp [look_aside a]) (fun v _ => k _ _ _ rfl) fun _ v => k _ _ _ (look_side (U := U) (K := K) (v := some v) a)
theorem early_ask {n V x U} {K : KTab G (DrawY G)} {F} {F' : DrawName.Ans x × Unit → KTab G (DrawY G) → ℝ≥0∞}
    (k : ∀ a u K', Same u (U, (), K') → F a u ≤ F' (a, ()) K') :
    val (tabled (lawOf T)) F (base (.h (.draw n V x))) (look true U K) ≤
      val (tabled (Keyed.Cell.law (drawLaw G))) F' (earlyHost (.ask n (V, x)) ()) K := by
  refine (val_call _ (Sum.inl (Ora.h (.draw n V x))) ..).le.trans (le_trans ?_ (val_ask _ _ (Keyed.Cell.base n (V, x)) ..).ge)
  refine tabled_le (z := Sum.inl (Ora.h (.draw n V x))) (z' := Keyed.Cell.base n (V, x)) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_
  exacts [(k _ _ _ rfl).trans (Eq.ge (val_ret ..)), (k _ _ _ (look_base (U := U) (K := K) (v := some v))).trans (Eq.ge (val_ret ..))]
theorem early_base (z : Ora T) : Cq (tabled (lawOf T)) (earlyBox T) Same (fun _ => Same) (base z) (base z) := by
  by_cases a : OnSide true (Sum.inl z : Ora T ⊕ Cell G)
  · exact early_side a (by unfold OnSide at a ⊢; split at a <;> simp_all)
  · rcases not_aside a with ⟨n, V, x, ⟨⟩⟩ | ⟨-, _, _, _, ⟨⟩⟩ | ⟨-, _, ⟨⟩⟩
    rintro _ ⟨U, ⟨⟩, K⟩ F F' rfl k
    refine le_trans ?_ (through_box (x := .ask n (V, x)) (z := .inl (.h (.draw n V x))) _ id rfl).ge
    exact early_ask (F' := fun r K' => F' r.1 (U, r.2, K')) fun a u K' => k a u _
theorem early_draw (m : Fin G.W.qRun) (V : Dig) (x : DrawName G) : Cq (tabled (lawOf T)) (earlyBox T) Same (fun _ => Same)
    (cell (.sigma m) >>= fun n => base (.h (.draw n V x))) (cell (.draw m V x)) := by
  rintro _ ⟨U, ⟨⟩, K⟩ F F' rfl k
  refine le_trans ?_ (through_box (x := .eval m (V, x) trivial) (z := .inr (.draw m V x)) _ id (route_eval m V x)).ge
  refine (val_bind ..).le.trans ((val_call _ (Sum.inr (Cell.sigma m)) ..).le.trans (le_trans ?_ (val_ask _ _ (Keyed.Cell.name m) ..).ge))
  have one (n K) := (early_ask (n := n) (V := V) (x := x) (K := K) (F' := fun r K' => F' r.1 (U, r.2, K')) fun a u K' => k a u _)
  refine tabled_le (z := Sum.inr (Cell.sigma m)) (z' := Keyed.Cell.name m) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_
  · exact one v K
  · exact (le_of_eq (congrArg _ (look_name (U := U) (K := K) (v := some v)).symm)).trans (one v _)
attribute [local irreducible] Cp Cq
theorem early_even (s : Box' T) (m V x) :
    Even (tabled (lawOf T)) (earlyBox T) (EarlyRel (core s)) (drawOf 1 s m V x) (drawOf 2 s m V x) := fun D N n => by
  simp only [drawOf, le_refl, if_true, show ¬ 2 ≤ 1 by omega, if_false]
  refine cp_got n fun i e => ?_
  have : (up (cell (.sigma m)) >>= fun n => up (base (.h (.draw n V x))) : Act T _) =
      up (cell (.sigma m) >>= fun n => base (.h (.draw n V x))) := (OptionT.ext (by simp [up]))
  rw [this]
  exact cp_up (cq_and fun i => early_draw ⟨m, i m (by simp [core, e])⟩ V x)
theorem early_le (c : Win) (B : Caller T) :
    worth₂ C' ld c 1 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B ≤
    worth₂ C' ld c 2 (earlyBox T) (earlyBox T) (fun _ => none, (), fun _ => none) B := by
  have b (s : Box' T) (z) : Cq (tabled (lawOf T)) (earlyBox T) (EarlyRel (core s)) (fun _ => EarlyRel (core s)) (base z) (base z) :=
    cq_and fun _ => early_base z
  have At (s : Box' T) : Atoms C' ld 1 2 _ _ (EarlyRel (core s)) s := atoms_of_draw (by omega) (by omega) (b s) (early_even s)
  refine (worth_le c (fun _ => True) (fun _ _ => trivial) (fun s => EarlyRel (core s)) (fun _ => 0) (d := 0) (t₀ := fun _ => none) (t₀' := (fun _ => none, (), fun _ => none))
    (fun x => ⟨⟨by simp [core, fresh], look_none⟩, le_rfl⟩) (fun s z => ?_) (fun s y => b s _) (fun s x o _ _ => ?_) B).trans (add_zero _).le
  · rw [ask_low C' ld (by omega), ask_low C' ld (by omega)]; exact b s z
  refine stays_of (cp_weak (?_ : Moves C' ld 1 2 _ _ EarlyRel s x) (fun _ _ r => r) fun _ _ _ r => ⟨r, le_rfl⟩)
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, not_true, Op.isOra] at p o
  case own i x =>
    exact moves_own fun _ => cq_weak (cq_and fun _ => early_side (z := .inr (.seed i x)) trivial trivial) (fun _ _ r => r) fun _ _ _ r => by cases x <;> exact r
  case make m i pid mine =>
    refine moves_make (by omega) (by omega) fun g r => cp_sub (fun _ _ a => ⟨fun n => ?_, a.2⟩) (early_even _ _ _ _ _ _ yes)
    by_cases e : n = m
    · exact fun _ => e ▸ g.2.1
    · simpa [core, madeBox, e] using a.1 n
  case draw => exact moves_draw (early_even s _ _ _ _ _ yes) fun _ _ _ => early_even s _ _ _ _ _ yes
  case deal m x =>
    refine moves_deal At fun _ _ => ?_
    have d := deal_of_draw (by omega) (by omega) (b s) (early_even s) m x True _ yes
    split <;> exact ⟨fun _ _ r => r, d⟩
  case ek => exact moves_ek At fun _ _ _ _ r => r
  case dec => exact moves_dec At fun _ _ r => r
  case star => exact moves_star fun _ _ _ _ _ r => r
  case send => exact moves_send At fun ms ek _ _ _ _ _ => cp_weak (B' := fun _ => EarlyRel (core s)) (early_even s _ _ (.m _ ek) _ _ yes) (fun _ _ r => r) fun _ _ _ r _ => r
  case image V _ => exact moves_image At fun _ => si_of_draw (by omega) (by omega) (b s) (early_even s) V _ _ yes
  case close => exact moves_close le_rfl (by omega) fun _ _ _ r => r
end Rime.BoundSessions.Keygen.Couple
