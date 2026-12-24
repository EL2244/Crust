import Ml87.Glaze.Moulin.Proof.Engine.RedrawRear
import Ml87.Glaze.Moulin.Proof.Engine.RedrawVeilCell
-- A copy of `Moulin.Proof.Engine.RedrawVeilStep`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {σ α β K : Type} (h : Network G σ) (g : Option α × σ → ℝ≥0∞)
def pays (p : Steps G α) (s : σ) : ℝ≥0∞ := mean (flows true h p.run s) g
theorem pays_bind (p : Steps G β) (f : β → Steps G α) (s : σ) : pays h g (p >>= f) s =
    mean (flows true h p.run s) fun r => r.1.elim (g (none, r.2)) fun a => pays h g (f a) r.2 := by
  unfold pays
  rw [flows_run_bind, Base.mean_bind]
  refine Hop.mean_ext _ fun r => ?_
  obtain ⟨_ | a, s'⟩ := r
  · exact Base.mean_pure _ _
  · rfl
theorem pays_lift {q : PartyProg G β} (hq : Quiet q) (f : β → Steps G α) (s : σ) :
    pays h g (OptionT.lift q >>= f) s = mean (lawD true q) fun x => pays h g (f x) s := by
  unfold pays
  rw [run_lift_bind, flows_quiet_bind h hq, Base.mean_bind]
theorem pays_quiet {p : Steps G β} (hp : Quiet p.run) (f : β → Steps G α) (s : σ) :
    pays h g (p >>= f) s = mean (lawD true p.run) fun o => o.elim (g (none, s)) fun a => pays h g (f a) s := by
  rw [pays_bind, flows_quiet h hp, Base.mean_map]
theorem pays_mix (ν : PMF K) (p : Steps G β) {f f' : K → β → Steps G α}
    (hf : ∀ a s, mean ν (fun z => pays h g (f z a) s) = mean ν fun z => pays h g (f' z a) s) (s : σ) :
    mean ν (fun z => pays h g (p >>= f z) s) = mean ν fun z => pays h g (p >>= f' z) s := by
  simp only [pays_bind]
  rw [Base.mean_comm, Base.mean_comm ν]
  refine Hop.mean_ext _ fun r => ?_
  obtain ⟨_ | a, s'⟩ := r
  · rfl
  · exact hf a s'
theorem mean_elim (ν : PMF K) (o : Option β) (c : ℝ≥0∞) (φ : K → β → ℝ≥0∞) :
    mean ν (fun z => o.elim c (φ z)) = o.elim c fun a => mean ν fun z => φ z a := by
  cases o
  · exact Base.mean_const _ _
  · rfl

def Lists.bare (a : Lists G) : Lists G := { a with n := { a.n with known := 0 } }
def later : Steps G (Lists G) := do
  let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
  let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
  let k ← covers
  let cuL : Fin 3 → Fin 8 → ℤ ← family fun _ => family fun _ => interval (G := G) (9 * 2 ^ 152)
  let cu : Fin 2 → O ← family fun _ => elt 1 (interval (G := G) (3 * 2 ^ 47))
  guard ((∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cuL l d)) ∧ ∀ r, ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu r) i))
  let u : Field G → O ← (flat : PartyProg G _)
  pure ⟨⟨0, [], 0, 0⟩, b, c, k, cuL, cu, u⟩
theorem lists_bind (f : Lists G → Steps G α) : lists >>= f =
    OptionT.lift (hiddenM _ P (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]) >>= fun n => later >>= fun a => f { a with n := n } := by
  unfold lists later
  simp only [bind_assoc, pure_bind]
  rfl
theorem quiet_lift_bind {q : PartyProg G β} {f : β → Steps G α} (hq : Quiet q) (hf : ∀ x, Quiet (f x).run) :
    Quiet (OptionT.lift q >>= f).run := by
  rw [run_lift_bind]; exact hq.bind hf
theorem quiet_guard (c : Prop) {_ : Decidable c} {f : Unit → Steps G α} (hf : Quiet (f ()).run) : Quiet (guard c >>= f).run := by
  unfold guard; split
  · rwa [pure_bind]
  · exact .pure _
attribute [local irreducible] Quiet
theorem quiet_later : Quiet (later (G := G)).run := by
  unfold later covers
  simp only [hidden_eq, liftM_eq]
  refine quiet_lift_bind (quiet_hiddenM ..) fun _ => ?_
  refine quiet_lift_bind (quiet_hiddenM ..) fun _ => ?_
  refine quiet_lift_bind (quiet_hiddenM ..) fun _ => ?_
  refine quiet_lift_bind (.family fun _ => .family fun _ => .cube _) fun _ => ?_
  refine quiet_lift_bind (.family fun _ => .elt _ (.cube _)) fun _ => ?_
  refine quiet_guard _ ?_
  exact quiet_lift_bind .flat fun _ => Quiet.pure _
def overLists (c : ℝ≥0∞) (φ : Lists G → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawD (G := G) true (hiddenM _ P (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004])) fun n =>
    mean (lawD true (later (G := G)).run) fun o => o.elim c fun a => φ { a with n := n }
theorem pays_lists (f : Lists G → Steps G α) (s : σ) :
    pays h g (lists >>= f) s = overLists (g (none, s)) fun a => pays h g (f a) s := by
  rw [lists_bind, pays_lift h g (quiet_hiddenM ..)]
  exact Hop.mean_ext _ fun n => pays_quiet h g quiet_later _ s
theorem overLists_mean (ν : PMF K) (c : ℝ≥0∞) (φ : K → Lists G → ℝ≥0∞) :
    mean ν (fun z => overLists c (φ z)) = overLists c fun a => mean ν fun z => φ z a := by
  unfold overLists
  rw [Base.mean_comm]
  refine Hop.mean_ext _ fun n => ?_
  rw [Base.mean_comm]
  exact Hop.mean_ext _ fun o => mean_elim ν o c fun z a => φ z { a with n := n }
theorem overLists_cells (c : ℝ≥0∞) (ψ : Lists G → (Spot → Fq) → ℝ≥0∞) :
    overLists c (fun a => ψ a.bare (cellsOf a.n.known)) = overLists c fun a => mean (unif _) (ψ a.bare) := by
  refine (mean_hidden _ _ fun n z => mean (lawD true (later (G := G)).run) fun o =>
    o.elim c fun a => ψ { a with n := n } z).trans (Hop.mean_ext _ fun n => ?_)
  rw [Base.mean_comm]
  exact Hop.mean_ext _ fun o => mean_elim _ o c fun z a => ψ { a with n := { n with known := 0 } } z

variable (D : Scene G) (j : Party G) (a : Lists G)
theorem pos_star (x y z : O) : pos Q (x + 0 + pos Q (z + y)) = pos Q (x + y + z) := by
  refine pos_congr ?_
  rw [add_zero, add_assoc, add_comm y]
  exact (Cong.refl Q x).add (cong_pos Q _)
theorem rem_star (u : Field G → O) :
    a.bare.rem D (samples3 j fun f => star a.n.known f (u f)) = a.rem D (samples3 j u) :=
  funext fun i => congrArg (cen π0) (pos_star (D.s.a i * a.b.known 0) (a.n.known i) (u (.ct i)))
theorem upload_congr {x y : O} (h : pos Q x = pos Q y) : upload x = upload y := by unfold upload; rw [h]
theorem first_nz (x : FirstDraws G) (nz : Fin 176 → O) {y y' : Field G → O} (hy : ∀ f, (∀ k, f ≠ .ct k) → y' f = y f)
    (hk : ∀ k, pos Q (D.s.a k * x.w .sk + nz k + y' (.ct k)) = pos Q (D.s.a k * x.w .sk + x.nz k + y (.ct k))) :
    D.first { x with nz := nz } y' = D.first x y := by
  funext f
  cases f
  case line l =>
    cases l
    case ko => rfl
    case cl => rfl
    case ua i e => exact congrArg (fun z => pos Q0 (D.plain x.w (.ua i e) + x.e (.ua i e) + z)) (hy _ (by simp))
    case ub g => exact congrArg (fun z => pos Q0 (D.plain x.w (.ub g) + x.e (.ub g) + z)) (hy _ (by simp))
    case ca => exact congrArg (fun z => pos Q0 (D.plain x.w .ca + x.e .ca + z)) (hy _ (by simp))
    case cb g => exact congrArg (fun z => pos Q0 (D.plain x.w (.cb g) + x.e (.cb g) + z)) (hy _ (by simp))
  case ct k =>
    show (if k ∈ D.cts then upload (D.s.a k * x.w .sk + nz k + y' (.ct k)) else 0) =
      if k ∈ D.cts then upload (D.s.a k * x.w .sk + x.nz k + y (.ct k)) else 0
    rw [upload_congr (hk k)]
  case ka r => exact congrArg (fun z => pos QK (D.s.ka r * x.w .sk + x.e0 r + z)) (hy _ (by simp))
  case kb r =>
    exact congrArg (fun z => pos QK (Γ • x.w .sk - D.s.ka r * x.w .uk + x.e1 r + z)) (hy _ (by simp))
  case cm g => exact congrArg (fun z => pos Q (D.hide x.w g + Fin.append (six x.ym) x.gm g + z)) (hy _ (by simp))
  all_goals rfl
theorem msg_star (u : Field G → O) :
    a.bare.msg D j (samples3 j fun f => star a.n.known f (u f)) = a.msg D j (samples3 j u) := by
  refine first_nz D ⟨part j a.b.known a.c.known, noise j a.c.known, a.n.known, (nth a.b.known <| 2 + ·),
    (nth a.b.known <| 3 + ·), 0, 0, 0, 0⟩ 0 (fun f hf => ?_) fun k => pos_star _ (a.n.known k) (u (.ct k))
  cases f
  case line l => cases l <;> rfl
  case ct k => exact absurd rfl (hf k)
  all_goals rfl
variable {h} (g : Option (Kept G) × σ → ℝ≥0∞) (s : σ) (l : Inputs)
def after (S : (Fin 176 → O) → (Slot G → O) → Spot → Fq) (a : Lists G) (u : Field G → O) : ℝ≥0∞ :=
  pays h g (rear D j a (a.msg D j (samples3 j u)) (a.rem D (samples3 j u)) (S (a.rem D (samples3 j u))) l) s
theorem after_bare (S : (Fin 176 → O) → (Slot G → O) → Spot → Fq) :
    mean (lawD (G := G) true flat) (after (h := h) D j g s l S a) =
      mean (lawD (G := G) true flat) (after (h := h) D j g s l S a.bare) := by
  rw [← mean_star a.n.known (after (h := h) D j g s l S a.bare)]
  refine Hop.mean_ext _ fun u => ?_
  unfold after
  rw [rem_star, msg_star]
  rfl
theorem rear_shift (m : Field G → O) (res : Fin 176 → O) :
    mean (unif (Spot → Fq)) (fun z => pays h g (rear D j a m res (fun _ => z) l) s) =
      mean (unif (Spot → Fq)) fun z =>
        pays h g (rear D j a m res (fun R v => z v - cell (R (.ph v.1)) v.2) l) s := by
  refine pays_mix h g _ _ (fun ⟨r, D'⟩ s => ?_) s
  dsimp only
  cases r.rest with
  | none => rfl
  | some keys =>
    refine pays_mix h g _ _ (fun _ s => ?_) s
    refine Eq.trans ?_ (mean_flat_add (fun v : Spot => cell (D'.rest D'.V m keys (.ph v.1)) v.2) _)
    simp only [Pi.add_apply, add_sub_cancel_right]
end Moulin.Engine.Redraw
