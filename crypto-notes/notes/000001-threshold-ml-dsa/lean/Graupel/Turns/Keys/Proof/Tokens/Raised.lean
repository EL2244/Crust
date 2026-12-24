import Graupel.Proof.IdealKeygen.Draws
import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.SignTokens
open Common.Hop
/-! # After key generation, Graupel with tokens: over the ideal lock the flag seldom goes up -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
namespace Flag
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Common (Game)
open Graupel.Proof.Sign.Tokens (Points Cells above beneath out flag price eToken view₀ keeps₂ flag_rare)
open Graupel.Proof.Sign.Tokens.Tool (fixed_play leaves_fixed)
open Graupel.Proof.Sign.Boxed (down bare_on)
open Graupel.Turns.Whole.Pass.Flag (Low low₀ low₁ low₂ low_onto flag_onto)
open Graupel.Tamper (Only any late lastL mm mb bm)
open Graupel.IdealKeygen (hostD pass_late)
open Graupel.Release (Freed)
open scoped ENNReal
variable {C : Caps} {E : Two.Sign.Engine} {o : Origin} {D σ X β : Type}

abbrev Floor (E : Two.Sign.Engine) := Plant E × Marks × Low E
/-- No attempt was opened. -/
def Unused (t : Floor E) : Prop := view₀ (Whole.Pass.Flag.bare E t).2.2 = (fun _ => .new, 0)
abbrev Host (o : Origin) (E : Two.Sign.Engine) (D σ : Type) :=
  (x : (Sign.Call Top Sign.Batch ⊕ D) ⊕ o.Choice) → σ → Prog Points (Points.Ans E) (Reply o (Sign.Reply E) D x × σ)
/-- The host H is the signer on fresh blocks with the three stages, and st gives its states. -/
structure Phased (C : Caps) (F : Prog Points (Points.Ans E) (Public E × σ)) (H : Host o E D σ) (st : Stage → X → Floor E → σ) :
    Prop where
  start : Leaves (fun y => ∃ x t, y.2 = st .choosing x t ∧ Unused t) F
  live : ∀ g x t y, g = .signing ∨ Sign.Call.isOra y →
    H (.inl (.inl y)) (st g x t) = (fun r => (r.1, st g x r.2)) <$> low₂ C E y t
  choose : ∀ c x t, Leaves (fun r => ∃ x', r.2 = st .changing x' t) (H (.inr c) (st .choosing x t))
  change : ∀ d x t, Unused t → Leaves (fun r => ∃ t', r.2 = st .signing x t' ∧ Unused t') (H (.inl (.inr d)) (st .changing x t))
abbrev upper (o : Origin) (E : Two.Sign.Engine) (D : Type) (r : Sign.Output) :=
  both o (Sign.Tokens.toTokens E r) Sign.Tokens.Call.isOra none (id : D → D) (fun _ s => s) fun _ s => s
abbrev Upper := Option Unit × Option Bool × Cells × Bool
/-- The layer toTokens over the host H. -/
def top (H : Host o E D σ) (x : (Sign.Tokens.Call ⊕ D) ⊕ o.Choice) (s : Upper × σ) :
    Prog Points (Points.Ans E) (Reply o (Sign.Tokens.Call.Reply E) D x × Upper × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((upper o E D none).host x s.1).serve (down H) s.2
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
theorem top_live (y x c t) : fixed G (top H (.inl (.inl y)) ((none, some true, c), st .signing x t)) =
    (above (fun x t => fixed G (low₂ C E x t)) y (c, t)).map fun r => (r.1, (none, some true, r.2.1), st .signing x r.2.2) := by
  have e : (fun y t => fixed G (down (low₂ C E) y t)) = beneath fun x t => fixed G (low₂ C E x t) := by
    funext y t; rcases y with x | e; exacts [rfl, e.elim]
  have run : top H (.inl (.inl y)) ((none, some true, c), st .signing x t) =
      (fun r => (r.1.1, (none, some true, r.1.2), st .signing x r.2)) <$>
        ((Sign.Tokens.toTokens E none).host y c).serve (down (low₂ C E)) t :=
    (congrArg (fun p => _ <$> Prog.serve _ (_ <$> p) _) (Hop.via_map ..)).trans ((congrArg _ ((Common.serve_map ..).trans
      (congrArg _ ((Common.serve_map ..).trans (congrArg _ (serve_live h ..)))))).trans ((mm ..).trans ((mm ..).trans (mm ..))))
  refine (congrArg _ run).trans ((fixed_map ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm))
  exact congrArg _ ((fixed_serve ..).trans (congrArg (lawWith · _ t) e))
theorem val_after (q : Prog _ (Reply o (Sign.Tokens.Call.Reply E) D) β) (x c t) :
    val (fun y s => fixed G (top H y s)) (fun _ u => indB u.1.2.2.2) q ((none, some true, c), st .signing x t) =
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
    val (fun y s => fixed G (top H y s)) (fun _ u => indB u.1.2.2.2) p
      ((u, none, fun _ => none, false), st (u.elim .changing fun _ => .choosing) x t) ≤ C.tries * price := by
  have onto (y t) : fixed G (Sign.Tokens.host₂ C E y (Whole.Pass.Flag.bare E t)) = _ :=
    (congrArg (fixed G) (low_onto C E y t)).trans (fixed_map ..)
  induction p generalizing u x t with
  | ret a => exact (val_ret ..).trans_le zero_le
  | draw q k ih => exact (val_draw ..).trans_le (mean_le _ fun b _ => ih b u x t new)
  | ask y k ih =>
    rw [val_ask]
    rcases y with ((z | _ | _ | _ | _) | d) | c
    · have e (s) : top H (.inl (.inl (.ora z))) ((u, none, fun _ => none, false), s) =
          (fun r => (r.1, (u, none, fun _ => none, false), r.2)) <$> H (.inl (.inl (.ora z))) s := by cases u <;> exact mb ..
      rw [e, h.live _ _ _ _ (.inr rfl), mm, fixed_map, avg_map]
      exact mean_le _ fun r hr => ih _ u x r.2
        ((keeps₂ G (.ora z) _ nofun (r.1, Whole.Pass.Flag.bare E r.2) (onto .. ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)).trans new)
    iterate 4 cases u <;> exact (avg_pure ..).trans_le (ih _ _ x t new)
    · cases u
      swap; · exact (avg_pure ..).trans_le (ih _ _ x t new)
      have e : top H (.inl (.inr d)) ((none, none, fun _ => none, false), st .changing x t) =
          (fun r => ((), (none, some true, fun _ => none, false), r.2)) <$> H (.inl (.inr d)) _ := mb ..
      refine (congrArg (fun p => avg (fixed G p) _) e).trans_le ?_
      rw [fixed_map, avg_map]
      refine mean_le _ fun r hr => ?_
      obtain ⟨t', e, new⟩ := leaves_fixed (h.change d x t new) r hr
      refine le_of_eq_of_le ?_ ((flag_onto _ onto (rest (k ())) _ t').trans (flag_rare (Sign.Tokens.below G) _ new))
      rw [← val_after h G, ← e]; rfl
    · cases u
      · exact (avg_pure ..).trans_le (ih _ _ x t new)
      have e : top H (.inr c) ((some (), none, fun _ => none, false), st .choosing x t) =
          (fun r => (some (r.1.getD (Classical.arbitrary _)), (none, none, fun _ => none, false), r.2)) <$> H (.inr c) _ := mb ..
      refine (congrArg (fun p => avg (fixed G p) _) e).trans_le ?_
      rw [fixed_map, avg_map]
      refine mean_le _ fun r hr => ?_
      obtain ⟨x', e⟩ := leaves_fixed (h.choose c x t) r hr
      obtain ⟨b, _⟩ := r
      cases e
      exact ih _ none x' t new
omit h in
theorem lazy_price {ν} {p p' : Prog Points (Points.Ans E) Bool} (u : ∀ G, fixed G p true ≤ fixed G p' true + C.tries * price) :
    (lazy ν p (fun _ => none) true).toReal ≤ (lazy ν p' (fun _ => none) true).toReal + C.tries * eToken := by
  have : ∀ z : Points, Countable (z.Ans E) := by rintro ((_ | _ | _) | (_ | _ | _) | z) <;> infer_instance
  have cost : C.tries * price = .ofReal (C.tries * eToken) := by
    rw [price, eToken, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold eToken; positivity) ((lazy_le _ _ _ (pure false) 1 _ fun G =>
    (u G).trans (add_le_add (le_add_right (one_mul _).ge) le_rfl)).trans_eq ?_)
  rw [cost, one_mul, lazy_pure, PMF.pure_apply_of_ne false true nofun, add_zero]
/-- Two last steps that agree but for the flag give chances that differ by the chance of the flag at most. -/
theorem chance_le {ν} {L L' : Sign.Output → σ → Prog Points (Points.Ans E) Bool} (same : ∀ a, a ≠ flag → L a = L' a) (B) :
    (Game.on ν F H L).chance ((upper o E D flag).run B) ≤ (Game.on ν F H L').chance ((upper o E D none).run B) + C.tries * eToken := by
  have form (r L) : (Game.on ν F H L).chance ((upper o E D r).run B) =
      (lazy ν (play ((fun y => (y.1, (some (), none, fun _ => none, false), y.2)) <$> F) (top H)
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
theorem serve_drawn {Q Z Z₀ τ γ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {h : (x : Q) → τ → Prog Z V (R x × τ)} {m no}
    {μ : D → τ → PMF γ} {put} (p : Prog (Q ⊕ Z₀) (Two R V₀) β) (b : Option Bool) (u : b.isSome ∨ Only m p) (t) :
    (p.via Tamper.widen).serve (under V₀ (hostD h m no μ put)) (b, t) = (fun r => (r.1, b, r.2)) <$> p.serve (under V₀ h) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c (u.imp_right (· c)) t)
  | ask y k ih =>
    rcases y with x | z
    · have e : hostD h m no μ put (.inl x) (b, t) = _ := if_pos (u.imp_right (·.1))
      refine (congrArg (fun q => second q >>= _) e).trans ((congrArg (· >>= _) (Hop.via_map ..)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm)))
      exact bind_congr fun r => ih _ (u.imp_right (·.2 _)) _
    · exact congrArg _ (funext fun v => ih v (u.imp_right (· v)) t)
variable (C E) (m : D → Holder → PMF Holder)
/-- The signer on fresh blocks under toInner, whose change draws the holder from m. -/
abbrev mid := hostD (low₁ C E) Sign.Call.isOra any (fun d s => m d s.2.1.1) fun _ k s => (s.1, (k, s.2.1.2), s.2.2)
abbrev begun : Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) (Sign.Given × Option Bool × Marks × Low E) :=
  (fun k => (k.given, none, fun _ => none, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E)
/-- The game on fresh blocks with the ideal lock and the last step l, whose change draws the holder from m. -/
def moving (l : Sign.Output → Low E → Prog Inner Inner.Ans Bool) := late (Game.on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E)) (low₀ C E) l)
  Sign.Call.isOra any false fun d s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (m d s.1.1)
theorem chance_mid (l B) : Game.chance (moving C E m l)
      ((Tamper.passing Reductions.toInner Sign.Call.isOra any none id fun _ s => pure s).run B) =
    (Game.on (laws Label.dist Inner.dist) (begun E) (mid C E m) (lastL fun a s => second (l a s.2))).chance B := by
  refine (pass_late Reductions.toInner (Solver.shaped_profile inner_shaped.1) (fun _ => trivial) (fun d (s : Low E) => m d s.1.1)
    fun _ k s => ((k, s.1.2), s.2)).trans ?_
  unfold IdealKeygen.joint IdealKeygen.drawOn
  congr 2
theorem core_live (y P t) (b : Option Bool) (u : b.isSome ∨ Sign.Call.isOra y) (φ : _ → β) :
    φ <$> (((Reductions.toCore E).host y P).via Tamper.widen).serve (under (Fixed.Ans E) (mid C E m)) (b, t) =
      (fun r => φ ((r.1, r.2.1), b, r.2.2)) <$> low₂ C E y (P, t) :=
  (congrArg _ (serve_drawn _ b (u.imp_right fun hy => let ⟨_, e, w⟩ := Solver.shaped_profile (core_shaped E).1 y P hy
    e ▸ (Tamper.only_weigh (w 0)).map _) t)).trans ((mm ..).trans (Eq.symm (by exact mm ..)))
/-- The halves that are held back before the choice, and the mark of the change. -/
def picked (b : Halves) : Stage → Option Halves | .choosing => some b | _ => none
def passed : Stage → Option Bool | .signing => some true | _ => none
theorem open_at {g : Stage} {p : Prop} (u : g = .signing ∨ p) (b) : ((picked b g).isNone ∨ p) ∧ ((passed g).isSome ∨ p) :=
  ⟨u.imp_left (by rintro rfl; rfl), u.imp_left (by rintro rfl; rfl)⟩
variable {C E} {l l' : Sign.Output → Low E → Prog Inner Inner.Ans Bool} in
theorem last_same (same : ∀ a, a ≠ flag → l a = l' a) (a) (u : a ≠ flag) :
    lastL (σ := Marks × Low E) (fun a s => second (V₀ := Label.Ans) (l a s.2)) a = lastL (fun a s => second (l' a s.2)) a := by
  funext s; simp only [lastL, same a u]
variable {L L' : Sign.Output → Option Bool × Marks × Low engine → Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) Bool}
  (same : ∀ a, a ≠ flag → L a = L' a)
include same
theorem ideal_le (B) : (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine IdealKeygen.Drift.move) L).chance
      (IdealKeygen.toCore.run ((toTokens .ideal flag).run B)) ≤
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine IdealKeygen.Drift.move) L').chance
      (IdealKeygen.toCore.run ((toTokens .ideal none).run B)) + caps.tries * eToken := by
  rw [comp_on IdealKeygen.toCore, comp_on IdealKeygen.toCore]
  refine chance_le (C := caps) (o := .ideal) (st := fun g (x : Halves × IdealKeygen.Coset) t =>
    ((picked x.1 g, passed g, t.1, x.2), passed g, t.2)) ⟨?_, fun g x t y u => ?_, ?_, ?_⟩ (fun a u => funext fun s => ?_) B
  · exact fun _ _ => ⟨(_, _), (_, _), rfl, rfl⟩
  · obtain ⟨u₀, u₁⟩ := open_at u x.1
    have e : IdealKeygen.toCore.host (.inl (.inl y)) (picked x.1 g, passed g, t.1, x.2) =
        (fun r => (r.1, picked x.1 g, passed g, r.2, x.2)) <$> ((Reductions.toCore engine.toEngine).host y t.1).via Tamper.widen :=
      (if_pos u₀).trans ((congrArg _ ((if_pos u₁).trans (congrArg _ (Hop.via_map ..)))).trans ((mm ..).trans (mm ..)))
    exact (congrArg (fun q => _ <$> Prog.serve _ q _) e).trans ((congrArg _ (Common.serve_map ..)).trans ((mm ..).trans
      (core_live caps engine _ y t.1 t.2 _ u₁ _)))
  · exact fun c x t => ⟨(x.1, c.centre), rfl⟩
  · exact fun d x t new k => ⟨(t.1, t.2.1, (k, t.2.2.1.2), t.2.2.2), rfl, new⟩
  · obtain ⟨⟨_, _ | _ | _, _⟩, s⟩ := s
    exacts [congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same a u)]
theorem dealer_le (B) : (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine (move .dealer)) L).chance
      (Tamper.toCore.run (showing.run ((toTokens .dealer flag).run B))) ≤
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine (move .dealer)) L').chance
      (Tamper.toCore.run (showing.run ((toTokens .dealer none).run B))) + caps.tries * eToken := by
  rw [comp_on Tamper.toCore, comp_on Tamper.toCore]
  refine (bare_on _ showing.first showing.host showing.last ..).trans_le
    (le_of_le_of_eq ?_ (congrArg (· + _) (bare_on _ showing.first showing.host showing.last ..).symm))
  refine chance_le (C := caps) (o := .dealer) (st := fun g (x : Halves) t => ((picked x g, ()), (passed g, t.1), passed g, t.2))
    ⟨?_, fun g x t y u => ?_, ?_, ?_⟩ (fun a u => funext fun s => ?_) B
  · exact fun _ _ => ⟨_, (_, _), rfl, rfl⟩
  · obtain ⟨u₀, u₁⟩ := open_at u x
    have e : showing.host (.inl (.inl y)) (picked x g, ()) = (·, picked x g, ()) <$> call (Sum.inl (Sum.inl y)) := if_pos u₀
    have e' : Tamper.toCore.host (.inl y) (passed g, t.1) =
      (fun r => (r.1, passed g, r.2)) <$> ((Reductions.toCore engine.toEngine).host y t.1).via Tamper.widen := if_pos u₁
    refine (congrArg (fun q => _ <$> Prog.serve _ q _) e).trans ((mb ..).trans ((bm ..).trans ?_))
    exact (congrArg (fun q => (fun a => (a.1.1, (picked x g, ()), a.1.2, a.2)) <$> Prog.serve _ q _) e').trans
      ((congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (core_live caps engine _ y t.1 t.2 _ u₁ _)))
  · exact fun c x t => ⟨x, rfl⟩
  · exact fun d x t new k => ⟨(t.1, t.2.1, (k, t.2.2.1.2), t.2.2.2), rfl, new⟩
  · obtain ⟨_, ⟨_ | _ | _, _⟩, s⟩ := s
    exacts [congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same none nofun), congrArg (second <| · s) (same a u)]
theorem below_le (o : Origin) (B) :
    (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine (move o)) L).chance ((toCore o).run ((toTokens o flag).run B)) ≤
      (Game.on (laws Label.dist Inner.dist) (begun engine) (mid caps engine (move o)) L').chance
        ((toCore o).run ((toTokens o none).run B)) + caps.tries * eToken := by
  cases o
  · rw [toCore, composes, composes]; exact dealer_le same B
  · exact ideal_le same B
omit same
theorem flag_le (o : Origin) {l l' : Sign.Output → Low engine → Prog Inner Inner.Ans Bool} (same : ∀ a, a ≠ flag → l a = l' a) (B) :
    Game.chance (moving caps engine (move o) l) (fresh o flag B) ≤
      Game.chance (moving caps engine (move o) l') (fresh o none B) + caps.tries * eToken := by
  rw [fresh, fresh, toInner, chance_mid, chance_mid]
  exact below_le (last_same same) o B
end Flag
open Graupel.Proof.Sign.Tokens in
theorem raised : Raised := fun o B => Flag.flag_le o (fun a h => funext fun s => by rw [Listed.wins, if_neg h]) B
end Graupel.Turns.Keys.WithTokens
