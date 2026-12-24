import Ogive.Proof.Three.CoreRel
import Ogive.Proof.Three.TidyShapeStep
/-! # From single calls to the whole games -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open scoped ENNReal
open AllLive.Proof (leaves_lazyT)
variable {Γ : Setting} {α : Type}

instance Cell.countable' (z : Cell Γ) : Countable z.Ans := by cases z <;> infer_instance
/-- The cells of the vault and the hash, among the cells of the games. -/
def embed : Front.Cell Γ ⊕ Bytes → Cell Γ
  | .inl (.side z) => .ora (.inr z) | .inl (.str pid G x) => .str pid G x | .inl (.toss pid) => .toss pid
  | .inl (.fail A pid G toss j) => .fail A (pid, G, toss, j) | .inr y => .ora (.inl y)
def embedMap : (z : Front.Cell Γ ⊕ Bytes) → (embed z).Ans → Two Front.Cell.Ans (fun _ => Out) z
  | .inl (.side _) | .inl (.str ..) | .inl (.toss _) | .inl (.fail ..) | .inr _ => id
theorem embed_inj : Injective (embed (Γ := Γ)) := by
  rintro ((_ | _ | _ | _) | _) ((_ | _ | _ | _) | _) h <;> simp_all [embed]
theorem embed_law (z : Front.Cell Γ ⊕ Bytes) : (Cell.law true (embed z)).map (embedMap z) = Common.laws Front.Cell.law (fun _ => unif Out) z := by
  rcases z with (_ | _ | _ | _) | _ <;> exact PMF.map_id _
def gR (g : Table Γ) : (z : Front.Cell Γ ⊕ Bytes) → Two Front.Cell.Ans (fun _ => Out) z | .inl z => gF g z | .inr y => gB g y
theorem lazy_embed (g : Table Γ) (p : Prog (Front.Cell Γ ⊕ Bytes) (Two Front.Cell.Ans fun _ => Out) Bool) :
    lazy (Cell.law true) ((p.via fun z => embedMap z <$> call (embed z)).via (fixOff Drawn g)) (fun _ => none) = fixed (gR g) p := by
  rw [lazy_eq_map, lazyT_off (within_via (within_all p fun _ => trivial) fun z _ => within_map _ (within_call (by rcases z with (_ | _ | _ | _) | _ <;> exact id))),
    PMF.map_comp, fixed_via g fun z => noDraw_map _ (noDraw_call _)]
  refine (PMF.map_id _).trans (congrArg (fixed · p) (funext fun z => ?_))
  rcases z with (_ | _ | _ | _) | _ <;> rfl
theorem lazy_lift (mix : Mixes) (p : L Γ Bool) (q : Prog (Front.Cell Γ ⊕ Bytes) (Two Front.Cell.Ans fun _ => Out) Bool)
    (h : ∀ g, lazy (Cell.law true) (p.via (fixOff Drawn g)) (fun _ => none) true ≤ fixed (gR g) q true) :
    lazy (Cell.law true) p (fun _ => none) true ≤ lazy (Common.laws Front.Cell.law fun _ => unif Out) q (fun _ => none) true := by
  rw [← Hop.tables.1 _ _ _ _ _ _ (Cell.law true) embed embedMap q embed_inj embed_law]
  exact mix _ _ _ Drawn _ _ fun g => by rw [lazy_embed]; exact h g
theorem fixed_second (g : Table Γ) (p : P α) : fixed (gR g) (second p) = fixed (gB g) p := by
  rw [second, fixed_via _ (fun _ => noDraw_call _)]; rfl
abbrev Below (Γ : Setting) := (Rho × Mat) × Option Pair × CoreState Γ
def coreHost (c : Core.Call (model Γ)) (s : Below Γ) : P (c.Reply × Below Γ) :=
  (fun r => (r.1, s.1, s.2.1, r.2)) <$> Core.answer (sampled Γ) s.1.2 (s.2.1.getD 0) c s.2.2
theorem fixed_under (g : Table Γ) (p : Front.Code Γ α) (s : Below Γ) : fixed (gR g) (p.serve (under Front.Cell.Ans coreHost) s) =
    (rsem g s.1.2 (s.2.1.getD 0) p s.2.2).map fun r => (r.1, s.1, s.2.1, r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × CoreState Γ => (r.1, s.1, s.2.1, r.2)) (a, s.2.2)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show fixed _ (under _ coreHost z s >>= fun r => (k r.1).serve _ r.2) = PMF.map _ ((hostR g _ _ z s.2.2).bind _)
    rw [fixed_bind, PMF.map_bind]
    rcases z with c | z
    · show (fixed (gR g) (second (coreHost c s))).bind _ = _
      rw [fixed_second, coreHost, fixed_map, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
    · show (PMF.pure (gF g z, s)).bind _ = (PMF.pure (gF g z, s.2.2)).bind _
      rw [PMF.pure_bind, PMF.pure_bind]; exact ih _ _
theorem lsem_leaves {g : Table Γ} {A : Mat} {p : C Γ α} {Q : α → Prop} (h : Leaves Q p) (w T) : ∀ y ∈ (lsem g A p w T).support, Q y.1.1 := by
  refine leaves_lazyT (P := fun y : α × Written Γ => Q y.1) _ ?_ T
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) w
  | ask z k ih =>
    show Leaves _ (Prog.via _ (serveSec _ A z w >>= _))
    rw [Common.via_bind]; exact AllLive.Proof.leaves_bind' fun r => ih r.1 (h r.1) r.2
/-- The verdicts. -/
def TieEnd (Γ : Setting) : Prop := ∀ g (a : Rho × Mat) x β e w T σ (o : Forgery), Tidy (direct 3) β e → Tied g a.2 x β e w T σ → e.Fine →
  avg (lsem g a.2 (verdict (direct 3) a (some x) o β e) w T) (fun y => indB y.1.1) ≤ fixed (gB g) (match σ.key with
    | some r => (· && decide ((model Γ).check r x)) <$> Core.forged call (.of a (Core.vector a.2 x r)) σ.placed o | none => pure false) true
abbrev Above (Γ : Setting) := (Rho × Mat) × Books Γ × Written Γ
abbrev RCode (Γ : Setting) := Prog (Front.Cell Γ ⊕ Bytes) (Two Front.Cell.Ans fun _ => Out)
def firstR (μ : PMF (Rho × Mat)) : RCode Γ ((Rho × Mat) × Above Γ × Below Γ) := do
  let a ← sample μ; let s ← sample Γ.D.piece; pure (a, (a, .start, fun _ => none), a, s, ⟨none, [], []⟩)
def stepR : (x : Op Γ) → Above Γ × Below Γ → RCode Γ (x.Reply × Above Γ × Below Γ) :=
  Law.nest (fun x (s : Above Γ) => (fun y => (y.1, s.1, y.2)) <$> Front.answer s.1 x s.2) (under Front.Cell.Ans coreHost)
def endR (o : Forgery) (t : Below Γ) : P Bool := match t.2.1, t.2.2.key with
  | some s, some r => (· && decide ((model Γ).check r s)) <$> Core.forged call (.of t.1 (Core.vector t.1.2 s r)) t.2.2.placed o | _, _ => pure false
theorem right_eq (μ : PMF (Rho × Mat)) (B : Caller Γ) : (Game.on (fun _ : Bytes => unif Out)
    (do let a ← sample μ; let s ← sample Γ.D.piece; pure (a, a, s, (⟨none, [], []⟩ : CoreState Γ))) coreHost endR).chance ((vault Γ).run B) =
    (lazy (Common.laws Front.Cell.law fun _ => unif Out) (play (firstR μ) stepR (fun o t => second (endR o t.2)) B) (fun _ => none) true).toReal := by
  rw [comp_on, chance_on]; rfl
def Dead (s : All Γ × Lazy Γ) : Prop := ¬ s.1.2.2.2.1.Fine ∨ s.1.2.1 = none ∧ s.1.2.2.1.key = none
def Both' (g : Table Γ) (s : All Γ × Lazy Γ) (t : Above Γ × Below Γ) : Prop := ∃ x σ, s.1.2.1 = some x ∧ t = ((s.1.1, s.1.2.2.1, s.1.2.2.2.2), s.1.1, some x, σ) ∧
  s.1.2.2.2.1.Fine ∧ Tidy (direct 3) s.1.2.2.1 s.1.2.2.2.1 ∧ Tied g s.1.1.2 x s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2 σ
theorem lz_host (g : Table Γ) (op : Op Γ) (s : All Γ) (T : Lazy Γ) : lazyT (Cell.law true) ((host (direct 3) op s).via (fixOff Drawn g)) T =
    (lsem g s.1.2 (answer (direct 3) s.1 s.2.1 op s.2.2.1 s.2.2.2.1) s.2.2.2.2 T).map fun y => ((y.1.1.1, s.1, s.2.1, y.1.1.2.1, y.1.1.2.2, y.1.2), y.2) :=
  lz_map g T _ _
theorem lz_final (g : Table Γ) (o : Forgery) (s : All Γ) (T : Lazy Γ) : lazy (Cell.law true) ((final (direct 3) o s).via (fixOff Drawn g)) T true =
    avg (lsem g s.1.2 (verdict (direct 3) s.1 s.2.1 o s.2.2.1 s.2.2.2.1) s.2.2.2.2 T) fun y => indB y.1.1 := by
  rw [lazy_eq_map, ← avg_true, avg_map]
  exact (congrArg (avg · _) (lz_map g T Prod.fst _)).trans (avg_map ..)
theorem key_none (a : Rho × Mat) (op : Op Γ) {β : Books Γ} (e : Extra Γ) (h : β.key = none) :
    Leaves (fun y => ¬ y.2.2.Fine ∨ y.2.1.key = none) (answer (direct 3) a none op β e) := lv_mono (lv_answer ..) fun y k => by
  by_contra n
  obtain ⟨f, n⟩ := not_or.1 n
  obtain ⟨r, β', e'⟩ := y
  obtain ⟨-, -, k⟩ := k (not_not.1 f)
  have k : Next (direct 3) a none β e op r β' e' := k
  cases k <;> first | exact n h | exact n rfl | contradiction
theorem ties_of (tidy : Tidies) (mix : Mixes) (one : ∀ Γ (op : Op Γ), Tie op) (last : ∀ Γ, TieEnd Γ) : Ties := by
  intro Γ B
  have eg : Core.game (sampled Γ) = Game.on (fun _ : Bytes => unif Out)
      (do let a ← sample (unif (Rho × Mat)); let s ← sample Γ.D.piece; pure (a, a, s, (⟨none, [], []⟩ : CoreState Γ))) coreHost endR := by
    unfold Core.game; congr 1
    funext o ⟨a, s, σ⟩; simp only [endR]; cases s <;> cases σ.key <;> rfl
  rw [eg, right_eq, vaultGame, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_lift mix _ _ fun g => ?_)
  rw [via_play, play, play, lazy_bind, fixed_bind, bind_true, bind_true]
  refine (avg_le_avg fun y _ => (lazy_run _ (fun x s => (host (direct 3) x s).via (fixOff Drawn g)) (fun o s => (final (direct 3) o s).via (fixOff Drawn g))
    (B y.1.1) y.1.2 y.2).le).trans (le_trans ?_ (avg_le_avg fun y _ => (fixed_run (gR g) stepR (fun o t => second (endR o t.2)) (B y.1) y.2).ge))
  have main := val_le_dead (h := fun op (s : All Γ × Lazy Γ) => (lazyT (Cell.law true) ((host (direct 3) op s.1).via (fixOff Drawn g)) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (h' := fun op t => fixed (gR g) (stepR op t))
    (fin := fun o s => lazy (Cell.law true) ((final (direct 3) o s.1).via (fixOff Drawn g)) s.2 true)
    (fin' := fun o t => fixed (gR g) (second (endR o t.2)) true)
    Dead (Both' g) ?stay ?lost ?step ?fin
  case stay =>
    rintro op ⟨⟨a, x, β, e, w⟩, T⟩ d r hr
    rw [lz_host, PMF.map_comp] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases d with d | ⟨rfl, d⟩
    · rw [answer_dead _ _ _ _ _ d, lsem_pure] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact .inl d
    · exact (lsem_leaves (key_none a op e d) w T y hy).imp id fun k => ⟨rfl, k⟩
  case lost =>
    rintro o ⟨⟨a, x, β, e, w⟩, T⟩ d
    rw [lz_final]
    have : verdict (direct 3) a x o β e = pure false := by
      unfold verdict
      by_cases h : e.odd
      · rw [if_pos h]; rfl
      by_cases h' : e.lost
      · rw [if_neg h, if_pos h']
      rw [if_neg h, if_neg h']
      rcases d with d | ⟨-, d⟩
      exacts [(d ⟨h, h'⟩).elim, by rw [show β.key = none from d]; rfl]
    simp only [this, lsem_pure, avg_pure]; rfl
  case step =>
    rintro op ⟨⟨a, x₀, β, e, w⟩, T⟩ t ⟨x, σ, rfl, rfl, fine, td, rel⟩
    simp only [lz_host, PMF.map_comp, stepR, Law.nest, fixed_map]
    have e2 := fixed_under g ((fun y => (y.1, a, y.2)) <$> Front.answer a op (β, w)) (a, some x, σ)
    rw [e2, rsem_map, PMF.map_comp, PMF.map_comp]
    refine Le.map ?_
    have keep := lsem_leaves (g := g) (A := a.2) (((tidy Γ (direct 3)).2 a (some x) op β e).2 (by decide) td) w T
    by_cases al : Allowed β e 3 op
    · have ea : answer (direct 3) a (some x) op β e = step (direct 3) a (some x) op β e := (if_neg (not_or.2 fine)).trans (if_pos al)
      rw [ea] at keep ⊢
      refine ((one Γ op g a x β e w T σ td rel al).supp keep).mono fun y y' ⟨k, td'⟩ => ?_
      by_cases f : y.1.1.2.2.Fine
      · rcases k with k | ⟨k, r⟩
        · exact (k f).elim
        · obtain ⟨y', σ'⟩ := y'; cases k; exact .inr ⟨rfl, x, σ', rfl, rfl, f, td' f, r⟩
      · exact .inl (.inl f)
    · rw [show answer (direct 3) a (some x) op β e = _ from (if_neg (not_or.2 fine)).trans (if_neg al), lsem_pure]
      exact Le.all fun y hy _ => by cases (PMF.mem_support_pure_iff ..).1 hy; exact .inl (.inl fun f => f.2 trivial)
  case fin =>
    rintro o ⟨⟨a, x₀, β, e, w⟩, T⟩ t ⟨x, σ, rfl, rfl, fine, td, rel⟩
    rw [lz_final, fixed_second]
    refine (last Γ g a x β e w T σ o td rel fine).trans_eq ?_
    simp only [endR]; cases σ.key <;> rfl
  have start : ∀ x : Pair, ∀ A, Tied g A x (.start : Books Γ) .start (fun _ => none) (fun _ => none) ⟨none, [], []⟩ := fun x A =>
    ⟨⟨rfl, nofun⟩, rfl, nofun, fun _ n => (n rfl).elim, nofun, nofun, nofun, nofun, nofun, nofun⟩
  show avg ((unif (Rho × Mat)).bind fun a => Γ.D.piece.bind fun x => PMF.pure _) _ ≤ avg ((unif (Rho × Mat)).bind fun a => Γ.D.piece.bind fun x => PMF.pure _) _
  simp only [avg_bind, avg_pure]
  refine avg_le_avg fun a _ => avg_le_avg fun x _ => ?_
  cases x with
  | none => exact ((main (B a)).1 _ (.inr ⟨rfl, rfl⟩)).le.trans zero_le
  | some x =>
    exact (main (B a)).2 _ _ ⟨x, _, rfl, rfl, ⟨id, id⟩, (tidy Γ (direct 3)).1, start x a.2⟩
end Ogive.Three.Proof.CoreTie
