import Graupel.Proof.Release.SignLock
import Graupel.Turns.Whole.Proof.OwnMasks
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.TokenCarried
import Graupel.Turns.Whole.Proof.TokenRaised
/-! # Graupel with tokens, the count at a pass: the steps around the layer toTokens, with the record -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Flag
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Tokens
open Graupel.Reductions (toCore toInner)
open Graupel.Release (Freed noting read noting_eq recorded)
open Graupel.Proof.Hops (tools)
open scoped ENNReal
variable {C : Caps} {E : Two.Sign.Engine}

/-! ## The private oracle for masks -/
theorem _root_.Graupel.Turns.Whole.Pass.masked_holds : Masked := fun C E B => by
  have : ∀ z : Tokens.Spot, Countable (z.Ans E) := by rintro (_ | (z | _ | _ | _) | _ | _ | _) <;> infer_instance
  have start : Law.Calls isMask (Two.Sign.start E) 0 :=
    fun _ _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  refine (on_via (ν' := laws (fun _ => unif Fine) (Top.dist E)) route (fun p => tables.1 _ _ _ _ _ _ _ spot back p spot_inj
    (by rintro ((((_ | _) | _) | _) | _) <;> exact PMF.map_id _)) ..).ge.trans (le_trans ?_ (comp_on (ownMasks E) ..).ge)
  refine on_le (V := Spot.Ans E) _ (fun _ s t => t.2 = s) (fun g F F' u => ?_) (fun g x s t F F' e u => ?_) (fun g o s t e => ?_) B
  · rw [fixed_spot g (Law.calls_map.2 start), ← Tool.fixed_second]
    refine le_trans ?_ (congrArg (mean · F') (fixed_bind ..)).ge
    exact le_trans (mean_mono _ fun y _ => (u _ _ (_, _) rfl).trans (le_of_eq_of_le (by rfl) (Eq.ge (mean_pure ..)))) (mean_bind ..).ge
  · obtain ⟨⟨⟩, _⟩ := t
    subst e
    by_cases m : x.isMask
    · rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> try cases m
      exact (mean_pure ..).trans_le ((u _ _ (_, _) rfl).trans (le_of_eq_of_le (by rfl) (Eq.ge (mean_pure ..))))
    rw [fixed_spot g (Law.calls_map.2 (answer_calls _ x m _)), Law.nest, masks_pass x m]
    refine le_trans ?_ (congrArg (mean · F') (Tool.fixed_forward g x _ (·, ()) _)).ge
    exact le_trans (mean_mono _ fun r _ => u _ _ _ rfl) (Eq.ge (mean_map ..))
  · subst e
    rw [fixed_spot g (forging_calls ..), ← Tool.fixed_second]; rfl

/-! ## The layer plays the signer with tokens -/
section
variable {g : (z : Sign.Top) → z.Ans E}
variable (C E) in
/-- Graupel's signer with the record, at a fixed table. -/
def kept (g : (z : Sign.Top) → z.Ans E) (x : Sign.Call Sign.Top Sign.Batch)
    (t : ((Holder × GeneratorSeed) × Tries E.Block × Unit) × Freed) := fixed g (noting C (signing C E) (·.1.pk) x t)
theorem mean_kept (x t n F) : mean (kept C E g x (t, n)) F =
    mean (signed C E g x t) fun r => F (r.1, r.2, n.next t.2.1 r.2.2.1 x) := by
  rw [kept, noting, fixed_map, mean_map]; rfl
theorem noted_same {β : Type} (n : Freed) (t : Tries β) (x : Shut) : noted n t t (.lock x) = n := by
  rw [noted]; split
  · next a b => exact nomatch a.symm.trans b
  · rfl
/-- The record below the layer follows the calls to the layer. -/
theorem above_kept (x c t n F) : mean (above (kept C E g) x (c, t, n)) F =
    mean (above (signed C E g) x (c, t)) fun r => F (r.1, r.2.1, r.2.2, noted n t.2.1 r.2.2.2.1 x) := by
  obtain ⟨e, up⟩ := c
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, w⟩
  · rw [above_ora, above_ora, mean_kept]; rfl
  · rw [above_more, above_more, mean_kept]; rfl
  · rw [above_moment, above_moment, mean_kept]; rfl
  · by_cases c : ∀ o ∈ e x.τ, ¬ lockLength #o.A ≤ 10380
    · rw [above_unlocked _ _ _ c, above_unlocked _ _ _ c, noted_same]
    simp only [not_forall, not_not] at c
    obtain ⟨o, a, c⟩ := c
    obtain ⟨k, t, ⟨⟩⟩ := t
    rw [above_lock _ _ _ a c, above_lock _ _ _ a c, mean_kept, mean_signed, mean_signed]
    by_cases r : ∀ m b z, t.stage x.τ ≠ .ready m b z
    · rw [serve_locked _ _ _ _ (y := o.close x c) r]
      refine (mean_pure ..).trans (Eq.trans ?_ (mean_pure ..).symm)
      have : n.next t t (.use (.lock (o.close x c)) : Sign.Call Sign.Top Sign.Batch) = n := by
        rw [Freed.next]; split
        exacts [(r _ _ _ ‹_›).elim, rfl]
      exact congrArg (fun m => F (none, (e, up), (k, t, ()), m)) (this.trans (noted_same ..).symm)
    simp only [not_forall, not_not] at r
    obtain ⟨m, b, z, r⟩ := r
    rw [serve_lock _ _ _ _ (y := o.close x c) r, fixed_map, mean_map, mean_map]
    refine congrArg _ (funext fun y => congrArg (fun m => F (some _, _, _, m)) ?_)
    have r' : t.stage (o.close x c).τ = .ready m b z := r
    have shut : (t.closed (o.close x c)).stage x.τ = .over := update_self ..
    simp only [Freed.next, noted, r, r', shut]; exact if_congr Iff.rfl rfl rfl
  · by_cases c : ∀ o ∈ e τ, o.tested
    · rw [above_untested _ _ _ c, above_untested _ _ _ c]; rfl
    simp only [not_forall] at c
    obtain ⟨o, a, c⟩ := c
    by_cases p : o.Passes w
    swap; · rw [above_fails _ _ _ a c p, above_fails _ _ _ a c p]; rfl
    cases y : o.y with
    | none => rw [above_bare _ _ _ a c p y, above_bare _ _ _ a c p y]; rfl
    | some v => rw [above_spare _ _ _ a c p y, above_spare _ _ _ a c p y, mean_kept]; rfl
theorem forging_eq (k o l) (s : Tries E.Block × Unit) :
    Up.Held.forging o k.1.pk l = (signing C E k).forges k.1.pk o ({ s.1 with mus := l }, s.2) := by cases o <;> rfl
attribute [local irreducible] Two.Sign.start in
theorem _root_.Graupel.Turns.Whole.Pass.carried_holds : Carried := fun C E B => by
  refine (chance_on ..).trans_le (le_trans (off_clash fun g spread => ?_) (add_le_add_left (chance_layered ..).ge _))
  refine (Tool.fixed_play ..).trans_le (le_trans ?_ (fixed_layered ..).ge)
  rw [fixed_map, fixed_map, mean_map, mean_map]
  refine mean_mono _ fun y _ => Tool.val_le_won (h' := above (kept C E g))
    (fun (s : _ × Freed) u => Carry g s.1 (u.1, u.2.1) ∧ s.2 = u.2.2) (fun u => u.1.2 = true) (fun _ _ => PMF.coe_le_one ..)
    (fun a u w => ?_) (above_up _) ?_ ?_ _ _ _ ⟨⟨rfl, fun _ => ⟨none, rfl, nofun⟩⟩, rfl⟩
  · rw [w]; exact (ending_flag (C := C) (g := g) (μ := id) ((u.2.1.1, read u.2))).ge
  · rintro o ⟨s, n⟩ ⟨c, t, _⟩ ⟨rel, rfl⟩
    exact carry_last (μ := fun s => ({ s.1 with mus := n.freed }, s.2)) (v := fun o pk _ => Up.Held.forging o pk n.freed)
      (fun k o s => forging_eq k o _ s) o s (c, t) rel
  · rintro x ⟨s, n⟩ ⟨c, t, _⟩ F F' ⟨rel, rfl⟩ one won next
    have same : t.2.1 = s.2.1.1 := congrArg (·.2.1) rel.1
    rw [above_kept, same]
    refine le_of_eq_of_le ?_ (carry_step spread x s (c, t) (fun r => F (r.1, r.2, noted n s.2.1.1 r.2.2.1.1 x)) _ rel
      (fun _ => one _) (fun r w => won _ w) fun r s' u' k => next _ _ _ ⟨k, ?_⟩)
    · rw [fixed_map, fixed_map, mean_map, mean_map]
    · exact congrArg (noted n s.2.1.1 · x) (congrArg (·.2.1) k.1).symm
end

/-! ## The flag does not read the record -/
section
variable {Q Q' Z Z₀ α σ τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type} (π : τ' → τ)
theorem serve_onto {h : (x : Q) → τ → Prog Z V (R x × τ)} {h' : (x : Q) → τ' → Prog Z V (R x × τ')}
    (e : ∀ x t, h x (π t) = (fun r => (r.1, π r.2)) <$> h' x t) (p : Prog Q R α) (t) :
    p.serve h (π t) = (fun r => (r.1, π r.2)) <$> p.serve h' t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b t)
  | ask x k ih =>
    refine (congrArg (· >>= _) (e x t)).trans ((bind_map_left (m := Prog Z V) ..).trans
      (Eq.trans ?_ (_root_.map_bind (m := Prog Z V) ..).symm))
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem nest_onto {a : (x : Q) → σ → Prog (Q' ⊕ Z₀) (Two R' V₀) (R x × σ)} {h : (x : Q') → τ → Prog Z V (R' x × τ)}
    {h' : (x : Q') → τ' → Prog Z V (R' x × τ')} (e : ∀ x t, h x (π t) = (fun r => (r.1, π r.2)) <$> h' x t) (x) (s : σ × τ') :
    Law.nest a (Hop.under V₀ h) x (s.1, π s.2) = (fun r => (r.1, r.2.1, π r.2.2)) <$> Law.nest a (Hop.under V₀ h') x s := by
  have low : ∀ y t, Hop.under V₀ h y (π t) = (fun r => (r.1, π r.2)) <$> Hop.under V₀ h' y t := by
    rintro (y | z) t
    exacts [(congrArg second (e y t)).trans (Hop.via_map ..), rfl]
  simp only [Law.nest, serve_onto π low, Functor.map_map]
theorem with_onto {h : (x : Q) → τ → PMF (R x × τ)} {h' : (x : Q) → τ' → PMF (R x × τ')}
    (e : ∀ x t, h x (π t) = (h' x t).map fun r => (r.1, π r.2)) (p : Prog Q R α) (t) :
    lawWith h p (π t) = (lawWith h' p t).map fun r => (r.1, π r.2) := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_map (fun r : α × τ' => (r.1, π r.2)) (a, t)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (congrArg (PMF.bind · _) (e x t)).trans ((PMF.bind_map ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm))
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem flag_onto {h : (x : Sign.Call Sign.Top Sign.Batch) → τ → PMF (Reply E x × τ)}
    {h' : (x : Sign.Call Sign.Top Sign.Batch) → τ' → PMF (Reply E x × τ')}
    (e : ∀ x t, h x (π t) = (h' x t).map fun r => (r.1, π r.2)) (p : Prog Tokens.Call (Tokens.Call.Reply E) α) (c t) :
    val (above h') (fun _ u => indB u.1.2) p (c, t) ≤ val (above h) (fun _ u => indB u.1.2) p (c, π t) := by
  refine val_le_rel (fun u v => v = (u.1, π u.2)) (by rintro _ _ _ rfl; exact le_rfl) ?_ p _ _ rfl
  rintro x u _ F F' rfl le
  have low : ∀ y t, beneath h y (π t) = (beneath h' y t).map fun r => (r.1, π r.2) := by
    rintro (y | z) t
    exacts [e y t, z.elim]
  refine (avg_map ..).trans_le (le_of_le_of_eq ?_ ((avg_map ..).trans ((congrArg (avg · _) (with_onto π low _ u.2)).trans
    (avg_map ..))).symm)
  exact avg_le_avg fun r _ => le _ _ _ rfl
end
section
variable (C E)
abbrev Low := Base₀ E × Freed
/-- The signer with the ideal lock and the record, under the layer toInner, and under toCore too. -/
def low₀ : (x : Sign.Call Inner (Fin 8)) → Low E → Prog Inner Inner.Ans (InReply x × Low E) :=
  noting C (code C E .ideal) (·.pk)
def low₁ : (x : Sign.Call Mid Sign.Batch) → Marks × Low E →
    Prog (Label ⊕ Inner) (Two Label.Ans Inner.Ans) (MidReply x × Marks × Low E) :=
  Law.nest toInner.host (Hop.under Label.Ans (low₀ C E))
def low₂ : (x : Sign.Call Sign.Top Sign.Batch) → Plant E × Marks × Low E →
    Prog Points (Points.Ans E) (Reply E x × Plant E × Marks × Low E) :=
  Law.nest (toCore E).host (Hop.under (Fixed.Ans E) (low₁ C E))
def bare (s : Plant E × Marks × Low E) : Plant E × Marks × Base₀ E := (s.1, s.2.1, s.2.2.1)
theorem low_onto (x s) : host₂ C E x (bare E s) = (fun r => (r.1, bare E r.2)) <$> low₂ C E x s :=
  nest_onto (fun s : Marks × Low E => (s.1, s.2.1)) (nest_onto Prod.fst fun x t => by
    rw [low₀, noting, Functor.map_map]; exact (id_map _).symm) x s
def begun : Prog Points (Points.Ans E) (Public E × Plant E × Marks × Low E) :=
  (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, Freed.start)) <$> first₂ E
theorem chance_low (l : Sign.Output → Low E → Prog Inner Inner.Ans Bool) (r B) :
    (Game.on Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
      (low₀ C E) l).chance (fresh E r B) = (lazy (laws (Fixed.dist E) (laws Label.dist Inner.dist))
        (Tokens.layered (begun E) (low₂ C E) (fun o s => second (second (l o s.2.2))) r B) (fun _ => none) true).toReal :=
  (comp_on toInner ..).trans ((comp_on (toCore E) ..).trans (chance_layered ..))
variable {C E} (G : (z : Points) → z.Ans E) {l l' : Sign.Output → Low E → Prog Inner Inner.Ans Bool}
theorem run_le (same : ∀ o s, o ≠ flag → l o s = l' o s) (B : Tokens.Caller E) :
    fixed G (Tokens.layered (begun E) (low₂ C E) (fun o s => second (second (l o s.2.2))) flag B) true ≤
    fixed G (Tokens.layered (begun E) (low₂ C E) (fun o s => second (second (l' o s.2.2))) none B) true + C.tries * price := by
  rw [fixed_layered, fixed_layered, ← mean_add_const]
  refine mean_mono _ fun y hy => ?_
  have start : view₀ (bare E y.2).2.2 = (fun _ => .new, 0) := Tool.leaves_fixed
    (P := fun y : _ × _ × _ × Low E => view₀ (bare E y.2).2.2 = (fun _ => .new, 0)) (p := begun E) (fun _ _ => rfl) y hy
  refine le_trans ?_ (add_le_add le_rfl ((flag_onto (bare E) (h' := fun x s => fixed G (low₂ C E x s))
    (fun x s => (congrArg (fixed G) (low_onto C E x s)).trans (fixed_map ..)) (B y.1) _ y.2).trans
      (flag_rare (below G) (B y.1) start)))
  refine (mean_mono _ fun r _ => ?_).trans (mean_add ..).le
  obtain ⟨o, ⟨e, _ | _⟩, s⟩ := r
  swap; · exact le_add_left (PMF.coe_le_one ..)
  have : out flag o false ≠ flag := by
    by_cases c : o = flag
    · rw [c, out, if_neg nofun, if_pos rfl]; nofun
    · rwa [out, if_neg nofun, if_neg c]
  refine le_add_right (le_of_eq ?_)
  dsimp only
  rw [same _ _ this]; rfl
theorem chance_le (same : ∀ o s, o ≠ flag → l o s = l' o s) (B : Tokens.Caller E) :
    (Game.on Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
      (low₀ C E) l).chance (fresh E flag B) ≤
    (Game.on Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
      (low₀ C E) l').chance (fresh E none B) + C.tries * eToken := by
  have : ∀ z : Points, Countable (z.Ans E) := by rintro ((_ | _ | _) | (_ | _ | _) | z) <;> infer_instance
  have cost : C.tries * price = .ofReal (C.tries * eToken) := by
    rw [price, eToken, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [chance_low, chance_low]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold eToken; positivity) ?_
  refine (lazy_le _ _ _ (pure false) 1 _ fun G => (run_le G same B).trans
    (add_le_add (le_add_right (one_mul _).ge) le_rfl)).trans_eq ?_
  rw [cost, one_mul, lazy_pure, PMF.pure_apply_of_ne false true nofun, add_zero]
theorem _root_.Graupel.Turns.Whole.Pass.raised_holds : Raised := fun _ _ B _ =>
  chance_le (fun o s h => by rw [Listed.wins, if_neg h]) B
end

/-! ## The search for an unlock string -/
open Graupel.Proof.Sign.Boxed Graupel.Release in
theorem _root_.Graupel.Turns.Whole.Pass.hidden_holds : Hidden := fun C E B h => by
  have sends : (boxing C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    boxing_own (code := sending C E) (w := 1) (fun _ s y => calls_read s unsent y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens unsent) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  have sent := (tools.passes _ _ _ _ _ _ _ _ (boxing C E (sending C E)) _ Hide.Call.isOra _ (boxing_profile
    (Two.Sign.Boxed.layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl)))).2.1
  have := hide_counted seeds _ (pays_run (boxing C E (sending C E)) (fun s => C.tries - s.1.2.1.used.length) (c := C.tries)
    (fun _ _ _ => le_rfl) (fun x s => Pays.bind ((sending_pays C E x s.1).imp fun _ _ u => u))
    (fun o s => Boxed.calls_forges (d := 0) (sending_hash C E _) ..) h ()).calls (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  rw [tried_by, tried_by]
  exact this
end Graupel.Turns.Whole.Pass.Flag
