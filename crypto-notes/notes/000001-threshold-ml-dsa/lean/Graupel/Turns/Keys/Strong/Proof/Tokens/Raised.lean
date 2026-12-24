import Graupel.Turns.Keys.Proof.Tokens.Raised
import Graupel.Turns.Keys.Strong.Proof.Set
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Common.Hop
/-! # After key generation, the strong forms with tokens: over the ideal lock the flag seldom goes up -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
namespace Flag
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Common (Game)
open Graupel.Proof.Sign.Tokens (Points Cells Base₀ host₂ above beneath out flag price eToken view₀ keeps₂ flag_rare)
open Graupel.Proof.Sign.Tokens.Tool (fixed_play leaves_fixed)
open Graupel.Proof.Sign.Boxed (down bare_on)
open Graupel.Turns.Whole.Pass.Flag (nest_onto flag_onto)
open Graupel.Tamper (any lastL mm mb bm)
open Graupel.IdealKeygen (hostD sampled pass_late)
open Graupel.Release.Marks (noting)
open WithTokens (Moved showing toCore toInner)
open WithTokens.Flag (Host upper lazy_price serve_drawn passed open_at)
open Strong.Cells (law turning)
open scoped ENNReal
variable {C : Caps} {E : Two.Sign.Engine} {o : Origin} {D σ X β : Type}

section
variable (C E)
abbrev Low := Base₀ E × Graupel.Release.Marks.Points
abbrev Floor := Plant E × Marks × Low E
/-- The signer with the ideal lock and the record, under the layer toInner, and under toCore too. -/
def low₀ : (x : Sign.Call Inner (Fin 8)) → Low E → Prog Inner Inner.Ans (InReply x × Low E) := noting C (code C E .ideal) (·.pk)
def low₁ : (x : Sign.Call Mid Sign.Batch) → Marks × Low E →
    Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) (MidReply x × Marks × Low E) :=
  Law.nest Reductions.toInner.host (Hop.under Label.Ans (low₀ C E))
def low₂ : (x : Sign.Call Top Sign.Batch) → Floor E → Prog Points (Points.Ans E) (Sign.Reply E x × Floor E) :=
  Law.nest (Reductions.toCore E).host (Hop.under (Fixed.Ans E) (low₁ C E))
/-- The state without the record. -/
def unnoted (s : Floor E) : Plant E × Marks × Base₀ E := (s.1, s.2.1, s.2.2.1)
theorem low_onto (x s) : host₂ C E x (unnoted E s) = (fun r => (r.1, unnoted E r.2)) <$> low₂ C E x s :=
  nest_onto (fun s : Marks × Low E => (s.1, s.2.1)) (nest_onto Prod.fst fun x t => by
    rw [low₀, noting, Functor.map_map]; exact (id_map _).symm) x s
end
/-- No attempt was opened. -/
def Unused (t : Floor E) : Prop := view₀ (unnoted E t).2.2 = (fun _ => .new, 0)
/-- The host H is the signer on fresh blocks with the three stages, and st gives its states. -/
structure Phased (C : Caps) (F : Prog Points (Points.Ans E) (Public E × σ)) (H : Host o E D σ) (st : Stage → X → Floor E → σ) :
    Prop where
  start : Leaves (fun y => ∃ x t, y.2 = st .choosing x t ∧ Unused t) F
  live : ∀ g x t y, g = .signing ∨ Sign.Call.isOra y →
    H (.inl (.inl y)) (st g x t) = (fun r => (r.1, st g x r.2)) <$> low₂ C E y t
  choose : ∀ c x t, Leaves (fun r => ∃ x', r.2 = st .changing x' t) (H (.inr c) (st .choosing x t))
  change : ∀ d x t, Unused t → Leaves (fun r => ∃ t', r.2 = st .signing x t' ∧ Unused t') (H (.inl (.inr d)) (st .changing x t))
variable {F : Prog Points (Points.Ans E) (Public E × σ)} {H : Host o E D σ} {st : Stage → X → Floor E → σ} (h : Phased C F H st)
  (G : (z : Points) → z.Ans E)
include h
theorem serve_live (p : Prog (Sign.Call Top Sign.Batch ⊕ Empty) (Two (Sign.Reply E) Nothing) β) (x t) :
    ((p.via Tamper.widen).via IdealKeygen.widen).serve (down H) (st .signing x t) =
      (fun r => (r.1, st .signing x r.2)) <$> p.serve (down (low₂ C E)) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b t)
  | ask y k ih =>
    rcases y with y | e
    exacts [(congrArg (· >>= _) (h.live _ _ _ _ (.inl rfl))).trans ((bm ..).trans ((bind_congr fun r => ih ..).trans (mb ..).symm)), e.elim]
theorem top_live (y x c t) : fixed G (WithTokens.Flag.top H (.inl (.inl y)) ((none, some true, c), st .signing x t)) =
    (above (fun x t => fixed G (low₂ C E x t)) y (c, t)).map fun r => (r.1, (none, some true, r.2.1), st .signing x r.2.2) := by
  have e : (fun y t => fixed G (down (low₂ C E) y t)) = beneath fun x t => fixed G (low₂ C E x t) := by
    funext y t; rcases y with x | e; exacts [rfl, e.elim]
  have run : WithTokens.Flag.top H (.inl (.inl y)) ((none, some true, c), st .signing x t) =
      (fun r => (r.1.1, (none, some true, r.1.2), st .signing x r.2)) <$>
        ((Sign.Tokens.toTokens E none).host y c).serve (down (low₂ C E)) t :=
    (congrArg (fun p => _ <$> Prog.serve _ (_ <$> p) _) (Hop.via_map ..)).trans ((congrArg _ ((Common.serve_map ..).trans
      (congrArg _ ((Common.serve_map ..).trans (congrArg _ (serve_live h ..)))))).trans ((mm ..).trans ((mm ..).trans (mm ..))))
  refine (congrArg _ run).trans ((fixed_map ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm))
  exact congrArg _ ((fixed_serve ..).trans (congrArg (lawWith · _ t) e))
theorem val_after (q : Prog _ (Reply o (Sign.Tokens.Call.Reply E) D) β) (x c t) :
    val (fun y s => fixed G (WithTokens.Flag.top H y s)) (fun _ u => indB u.1.2.2.2) q ((none, some true, c), st .signing x t) =
      val (above fun x t => fixed G (low₂ C E x t)) (fun _ u => indB u.1.2) (rest q) (c, t) := by
  induction q generalizing c t with
  | ret a => refine (val_ret ..).trans (Eq.symm ?_); exact val_ret ..
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b c t)).trans (val_draw ..).symm)
  | ask y k ih =>
    rcases y with (y | d) | d
    · rw [val_ask, top_live h, avg_map]
      exact Eq.symm ((val_ask _ _ y (fun r => rest (k r)) _).trans (congrArg _ (funext fun r => (ih r.1 r.2.1 r.2.2).symm)))
    · exact (val_ask ..).trans ((avg_pure ..).trans (ih () c t))
    · exact (val_ask ..).trans ((avg_pure ..).trans (ih none c t))
/-- The flag is up at the end with chance C.tries times the price at most. -/
theorem val_before (p : Prog _ (Reply o (Sign.Tokens.Call.Reply E) D) β) (u : Option Unit) (x t) (new : Unused t) :
    val (fun y s => fixed G (WithTokens.Flag.top H y s)) (fun _ u => indB u.1.2.2.2) p
      ((u, none, fun _ => none, false), st (u.elim .changing fun _ => .choosing) x t) ≤ C.tries * price := by
  have onto (y t) : fixed G (Sign.Tokens.host₂ C E y (unnoted E t)) = _ :=
    (congrArg (fixed G) (low_onto C E y t)).trans (fixed_map ..)
  induction p generalizing u x t with
  | ret a => exact (val_ret ..).trans_le zero_le
  | draw q k ih => exact (val_draw ..).trans_le (mean_le _ fun b _ => ih b u x t new)
  | ask y k ih =>
    rw [val_ask]
    rcases y with ((z | _ | _ | _ | _) | d) | c
    · have e (s) : WithTokens.Flag.top H (.inl (.inl (.ora z))) ((u, none, fun _ => none, false), s) =
          (fun r => (r.1, (u, none, fun _ => none, false), r.2)) <$> H (.inl (.inl (.ora z))) s := by cases u <;> exact mb ..
      rw [e, h.live _ _ _ _ (.inr rfl), mm, fixed_map, avg_map]
      exact mean_le _ fun r hr => ih _ u x r.2
        ((keeps₂ G (.ora z) _ nofun (r.1, unnoted E r.2) (onto .. ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)).trans new)
    iterate 4 cases u <;> exact (avg_pure ..).trans_le (ih _ _ x t new)
    · cases u
      swap; · exact (avg_pure ..).trans_le (ih _ _ x t new)
      have e : WithTokens.Flag.top H (.inl (.inr d)) ((none, none, fun _ => none, false), st .changing x t) =
          (fun r => ((), (none, some true, fun _ => none, false), r.2)) <$> H (.inl (.inr d)) _ := mb ..
      refine (congrArg (fun p => avg (fixed G p) _) e).trans_le ?_
      rw [fixed_map, avg_map]
      refine mean_le _ fun r hr => ?_
      obtain ⟨t', e, new⟩ := leaves_fixed (h.change d x t new) r hr
      refine le_of_eq_of_le ?_ ((flag_onto _ onto (rest (k ())) _ t').trans (flag_rare (Sign.Tokens.below G) _ new))
      rw [← val_after h G, ← e]; rfl
    · cases u
      · exact (avg_pure ..).trans_le (ih _ _ x t new)
      have e : WithTokens.Flag.top H (.inr c) ((some (), none, fun _ => none, false), st .choosing x t) =
          (fun r => (some (r.1.getD (Classical.arbitrary _)), (none, none, fun _ => none, false), r.2)) <$> H (.inr c) _ := mb ..
      refine (congrArg (fun p => avg (fixed G p) _) e).trans_le ?_
      rw [fixed_map, avg_map]
      refine mean_le _ fun r hr => ?_
      obtain ⟨x', e⟩ := leaves_fixed (h.choose c x t) r hr
      obtain ⟨b, _⟩ := r
      cases e
      exact ih _ none x' t new
/-- Two last steps that agree but for the flag give chances that differ by the chance of the flag at most. -/
theorem chance_le {ν} {L L' : Sign.Output → σ → Prog Points (Points.Ans E) Bool} (same : ∀ a, a ≠ flag → L a = L' a) (B) :
    (Game.on ν F H L).chance ((upper o E D flag).run B) ≤ (Game.on ν F H L').chance ((upper o E D none).run B) + C.tries * eToken := by
  have form (r L) : (Game.on ν F H L).chance ((upper o E D r).run B) =
      (lazy ν (play ((fun y => (y.1, (some (), none, fun _ => none, false), y.2)) <$> F) (WithTokens.Flag.top H)
        (fun a s => L (if s.1.2.1 = some true then out r a s.1.2.2.2 else none) s.2) B) (fun _ => none) true).toReal := by
    refine (bare_on _ (upper o E D r).first (upper o E D r).host (upper o E D r).last F H L B).trans ((chance_on ..).trans ?_)
    congr 4
    · funext y s; rcases y with (_ | _) | _ <;> rfl
    · funext a ⟨⟨_, b, _⟩, _⟩; rcases b with _ | _ | _ <;> rfl
  rw [form, form]
  refine lazy_price fun G => ?_
  rw [fixed_play, fixed_play, fixed_map, mean_map, mean_map, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨x, t, e, new⟩ := leaves_fixed h.start y hy
  refine le_trans ?_ (add_le_add le_rfl (e ▸ val_before h G (B y.1) (some ()) x t new :))
  refine (mean_mono _ fun r _ => ?_).trans (mean_add ..).le
  obtain ⟨a, ⟨u, b, c, _ | _⟩, s⟩ := r
  swap; · exact le_add_left (PMF.coe_le_one ..)
  have : (if b = some true then out flag a false else none) ≠ flag := by
    split_ifs
    · by_cases c : a = flag
      · rw [c, out, if_neg nofun, if_pos rfl]; nofun
      · rwa [out, if_neg nofun, if_neg c]
    · nofun
  refine le_add_right (le_of_eq ?_)
  dsimp only
  rw [same _ this]; rfl
omit h

/-! ## The layers below -/
variable (C E o)
/-- The signer on fresh blocks under toInner, whose change draws Γ. -/
abbrev mid := hostD (low₁ C E) Sign.Call.isOra any (fun (d : Moved o) s => law o d s.2) fun d γ s => (s.1, turning o d γ s.2)
abbrev begun : Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) (Sign.Given × Option Bool × Marks × Low E) :=
  (fun k => (k.given, none, fun _ => none, (k, Tries.start, fun _ => none), .start)) <$> sample (Two.Sign.holders E)
/-- The game on fresh blocks with the ideal lock and the last step l. -/
def moving (l : Sign.Output → Low E → Prog Inner Inner.Ans Bool) := sampled (Game.on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), .start)) <$> sample (Two.Sign.holders E)) (low₀ C E) l)
  Sign.Call.isOra any false (law o) (turning o)
theorem chance_mid (l B) : Game.chance (moving C E o l) ((toInner o).run B) =
    (Game.on (laws Label.dist Inner.dist) (begun E) (mid C E o) (lastL fun a s => second (l a s.2))).chance B := by
  refine (pass_late Reductions.toInner (Solver.shaped_profile inner_shaped.1) (fun _ => trivial) (law o) (turning o)).trans ?_
  unfold IdealKeygen.joint IdealKeygen.drawOn
  congr 2
theorem core_live (y P t) (b : Option Bool) (u : b.isSome ∨ Sign.Call.isOra y) (φ : _ → β) :
    φ <$> (((Reductions.toCore E).host y P).via Tamper.widen).serve (under (Fixed.Ans E) (mid C E o)) (b, t) =
      (fun r => φ ((r.1, r.2.1), b, r.2.2)) <$> low₂ C E y (P, t) :=
  (congrArg _ (serve_drawn _ b (u.imp_right fun hy => let ⟨_, e, w⟩ := Solver.shaped_profile (core_shaped E).1 y P hy
    e ▸ (Tamper.only_weigh (w 0)).map _) t)).trans ((mm ..).trans (Eq.symm (by exact mm ..)))
variable {L L' : Sign.Output → Option Bool × Marks × Low engine → Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) Bool}
  (same : ∀ a, a ≠ flag → L a = L' a)
include same
theorem ideal_le (B) : (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine .ideal) L).chance
      (IdealKeygen.toCore.run ((toTokens .ideal flag).run B)) ≤
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine .ideal) L').chance
      (IdealKeygen.toCore.run ((toTokens .ideal none).run B)) + caps.tries * eToken := by
  rw [comp_on IdealKeygen.toCore, comp_on IdealKeygen.toCore]
  refine chance_le (C := caps) (o := .ideal) (st := fun g (x : Halves × IdealKeygen.Coset) t =>
    ((WithTokens.Flag.picked x.1 g, passed g, t.1, x.2), passed g, t.2)) ⟨?_, fun g x t y u => ?_, ?_, ?_⟩ (fun a u => funext fun s => ?_) B
  · exact fun _ _ => ⟨(_, _), (_, _), rfl, rfl⟩
  · obtain ⟨u₀, u₁⟩ := open_at u x.1
    have e : IdealKeygen.toCore.host (.inl (.inl y)) (WithTokens.Flag.picked x.1 g, passed g, t.1, x.2) =
        (fun r => (r.1, WithTokens.Flag.picked x.1 g, passed g, r.2, x.2)) <$> ((Reductions.toCore engine.toEngine).host y t.1).via Tamper.widen :=
      (if_pos u₀).trans ((congrArg _ ((if_pos u₁).trans (congrArg _ (Hop.via_map ..)))).trans ((mm ..).trans (mm ..)))
    exact (congrArg (fun q => _ <$> Prog.serve _ q _) e).trans ((congrArg _ (Common.serve_map ..)).trans ((mm ..).trans
      (core_live caps engine .ideal y t.1 t.2 _ u₁ _)))
  · exact fun c x t => ⟨(x.1, c.centre), rfl⟩
  · exact fun d x t new γ => ⟨(t.1, t.2.1, ({ t.2.2.1.1 with γ }, t.2.2.1.2), t.2.2.2), rfl, new⟩
  · obtain ⟨⟨_, _ | _ | _, _⟩, s⟩ := s
    exacts [congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same a u)]
theorem dealer_le (B) : (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine .dealer) L).chance
      (Tamper.toCore.run (showing.run ((toTokens .dealer flag).run B))) ≤
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine .dealer) L').chance
      (Tamper.toCore.run (showing.run ((toTokens .dealer none).run B))) + caps.tries * eToken := by
  rw [comp_on Tamper.toCore, comp_on Tamper.toCore]
  refine (bare_on _ showing.first showing.host showing.last ..).trans_le
    (le_of_le_of_eq ?_ (congrArg (· + _) (bare_on _ showing.first showing.host showing.last ..).symm))
  refine chance_le (C := caps) (o := .dealer) (st := fun g (x : Halves) t => ((WithTokens.Flag.picked x g, ()), (passed g, t.1), passed g, t.2))
    ⟨?_, fun g x t y u => ?_, ?_, ?_⟩ (fun a u => funext fun s => ?_) B
  · exact fun _ _ => ⟨_, (_, _), rfl, rfl⟩
  · obtain ⟨u₀, u₁⟩ := open_at u x
    have e : showing.host (.inl (.inl y)) (WithTokens.Flag.picked x g, ()) = (·, WithTokens.Flag.picked x g, ()) <$> call (Sum.inl (Sum.inl y)) := if_pos u₀
    have e' : Tamper.toCore.host (.inl y) (passed g, t.1) =
      (fun r => (r.1, passed g, r.2)) <$> ((Reductions.toCore engine.toEngine).host y t.1).via Tamper.widen := if_pos u₁
    refine (congrArg (fun q => _ <$> Prog.serve _ q _) e).trans ((mb ..).trans ((bm ..).trans ?_))
    exact (congrArg (fun q => (fun a => (a.1.1, (WithTokens.Flag.picked x g, ()), a.1.2, a.2)) <$> Prog.serve _ q _) e').trans
      ((congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (core_live caps engine .dealer y t.1 t.2 _ u₁ _)))
  · exact fun c x t => ⟨x, rfl⟩
  · exact fun d x t new γ => ⟨(t.1, t.2.1, ({ t.2.2.1.1 with γ }, t.2.2.1.2), t.2.2.2), rfl, new⟩
  · obtain ⟨_, ⟨_ | _ | _, _⟩, s⟩ := s
    exacts [congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same a u)]
theorem below_le (o : Origin) (B) :
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine o) L).chance ((toCore o).run ((toTokens o flag).run B)) ≤
      (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine o) L').chance
        ((toCore o).run ((toTokens o none).run B)) + caps.tries * eToken := by
  cases o
  · rw [WithTokens.toCore, composes, composes]; exact dealer_le same B
  · exact ideal_le same B
omit same
theorem flag_le {l l' : Sign.Output → Low engine → Prog Inner Inner.Ans Bool} (same : ∀ a, a ≠ flag → l a = l' a) (B) :
    Game.chance (moving caps engine o l) (fresh o flag B) ≤ Game.chance (moving caps engine o l') (fresh o none B) + caps.tries * eToken := by
  rw [WithTokens.fresh, WithTokens.fresh, chance_mid, chance_mid]
  exact below_le (fun a u => funext fun s => by simp only [lastL, same a u]) o B
end Flag
theorem raises : Raised := fun o B => by
  rw [Cells.tried_drawn, Cells.tried_drawn]
  exact Flag.flag_le o (fun a h => funext fun s => by simp only [Cells.winning, won, if_neg h, if_false]) B
end Graupel.Turns.Keys.Strong.Tokens
