import Common.Hops.Proof.Table
import RimeCapped.Keygen.Proof.Seed
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {α β : Type}
def Bare : Ora T → Prop | .h (.identity _) | .h (.run ..) | .h (.mac ..) | .h (.box ..) => False | _ => True
abbrev Rest (T : Signer G) := {z : Ora T // Bare z}
abbrev Rest.Ans (z : Rest T) : Type := z.1.Ans
abbrev may (G : Setting) : Party G → SeedUse → Prop := fun _ _ => True
abbrev KCall (G : Setting) := Keyed.Call Key (may G)
abbrev KReply (G : Setting) : KCall G → Type := Keyed.Call.Reply (SeedUse.Ans G) (may G)
def parted {Z : Type} {V : Z → Type} (f : Key → (x : SeedUse) → Prog Z V (x.Ans G)) (g : (z : Rest T) → Prog Z V z.Ans) :
    (z : Ora T) → Prog Z V z.Ans
  | .h (.identity k) => f k .host | .h (.run k V r) => f k (.run V r)
  | .h (.mac k gid j x) => f k (.mac gid j x) | .h (.box k m) => f k (.box m)
  | .h (.description a) => g ⟨.h (.description a), trivial⟩ | .h (.other a) => g ⟨.h (.other a), trivial⟩
  | .h (.draw a b c) => g ⟨.h (.draw a b c), trivial⟩ | .h (.entry a) => g ⟨.h (.entry a), trivial⟩
  | .h (.round a b c d) => g ⟨.h (.round a b c d), trivial⟩
  | .h (.view a b c d) => g ⟨.h (.view a b c d), trivial⟩
  | .h (.pair a b c d e) => g ⟨.h (.pair a b c d e), trivial⟩ | .h (.pad a) => g ⟨.h (.pad a), trivial⟩
  | .h (.tag a b) => g ⟨.h (.tag a b), trivial⟩ | .h (.give a) => g ⟨.h (.give a), trivial⟩
  | .h (.group a b c) => g ⟨.h (.group a b c), trivial⟩ | .h (.publicValues a) => g ⟨.h (.publicValues a), trivial⟩
  | .h (.certify a b c) => g ⟨.h (.certify a b c), trivial⟩ | .h (.id a) => g ⟨.h (.id a), trivial⟩
  | .h (.piece a b c) => g ⟨.h (.piece a b c), trivial⟩ | .h (.check a b c) => g ⟨.h (.check a b c), trivial⟩
  | .h (.pieceKey a b c) => g ⟨.h (.pieceKey a b c), trivial⟩ | .h (.dealDraw a b) => g ⟨.h (.dealDraw a b), trivial⟩
  | .h (.rootKey a) => g ⟨.h (.rootKey a), trivial⟩ | .h (.coin a b c) => g ⟨.h (.coin a b c), trivial⟩
  | .h (.dealDigest a b c d) => g ⟨.h (.dealDigest a b c d), trivial⟩ | .h (.rho a b) => g ⟨.h (.rho a b), trivial⟩
  | .h (.pairKey a) => g ⟨.h (.pairKey a), trivial⟩ | .h (.image a b c) => g ⟨.h (.image a b c), trivial⟩
  | .a x => g ⟨.a x, trivial⟩ | .s x => g ⟨.s x, trivial⟩ | .f x => g ⟨.f x, trivial⟩
abbrev Mixed (T : Signer G) := Prog (KCall G ⊕ Rest T) (Two (KReply G) Rest.Ans)
def att : (z : Ora T) → Mixed T z.Ans := parted (fun k x => call (Sum.inl (Keyed.Call.ask k x))) fun z => call (Sum.inr z)
def hon (i : Party G) : (z : Ora T) → Mixed T z.Ans := parted (fun _ x => call (Sum.inl (Keyed.Call.eval i x trivial))) fun z => call (Sum.inr z)
def toKeyed (T : Signer G) (c : Win T) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (KReply G) Bool where
  σ := State T
  Z := Rest T
  V := Rest.Ans
  ν z := z.1.law
  first _ := do
    let xi ← each G.n fun i => if Honest i then some <$> hon i (.h (.identity 0)) else pure none
    let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
    pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty⟩ : State T))
  host x s := (Keygen.answer x s).via (if x.isOra then att else hon (partyOf s x))
  last f s := (ending T c f s).via att
theorem cost_att (z : Ora T) : Cost (att z) 1 := by rcases z with x | _ | _ | _ <;> (try cases x) <;> exact cost_call _
theorem cost_hon (i : Party G) (z : Ora T) : Cost (hon i z) 1 := by rcases z with x | _ | _ | _ <;> (try cases x) <;> exact cost_call _
theorem keyed_profile (c : Win T) : (toKeyed T c).Profile Call.isOra (· matches .ask ..) fun k => max k 1 := by
  intro x s o
  cases x
  case ora z =>
    refine ⟨att z, (Hop.via_map ..).trans (congrArg _ (via_call ..)), fun k => ?_⟩
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact weigh_side _ (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
  all_goals cases o
theorem keyed_steps (fit : Fit T C' ld w) (c : Win T) (m) : (toKeyed T c).Steps Call.isOra m (fun _ => True) (work G w) := by
  refine ⟨fun _ => spends_of (Cost.any ?_ m) (leaves_true _), fun x s _ _ => spends_of (Cost.any ?_ m) (leaves_true _),
    fun a s _ => Cost.any ?_ m⟩
  · refine (cost_bind (cost_each fun _ => cost_ite (cost_map _ (cost_hon ..)) (cost_pure _)) fun _ => cost_pure _).le ?_
    have := n_le (G := G); simp only [work, Nat.max_zero]; nlinarith
  · refine (cost_via (k := 1) (cost_answer fit x s) fun z => ?_).le (by simp only [work]; omega)
    split_ifs <;> first | exact cost_att z | exact cost_hon _ z
  · exact (cost_via (cost_ending ..) cost_att).le (by simp only [work]; nlinarith)

abbrev KCell (G : Setting) := Keyed.Cell Key (Party G) SeedUse
abbrev KAns (G : Setting) : KCell G → Type := Keyed.Cell.Ans (SeedUse.Ans G)
theorem over_box {τ : Type} (c : Win T) (t : τ) (H : (y : KCall G) → τ → Prog (KCell G) (KAns G) (KReply G y × τ))
    (e : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y))
    (ha : ∀ k x, Hop.under Rest.Ans H (.inl (.ask k x)) t = (·, t) <$> e (.inl (.ask k x)))
    (he : ∀ i x, Hop.under Rest.Ans H (.inl (.eval i x trivial)) t = (·, t) <$> e (.inl (.eval i x trivial)))
    (hz : ∀ z, e (.inr z) = call (Sum.inl z)) (A : Attacker T) :
    (Hop.box (Keyed.Cell.law (SeedUse.law G)) t H fun _ => True).chance ((toKeyed T c).run A) =
      (lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law (SeedUse.law G))) ((played c att hon A).via e) (fun _ => none) true).toReal := by
  have one (y) (h : Hop.under Rest.Ans H y t = (·, t) <$> e y) :
      (call y : Mixed T _).serve (Hop.under Rest.Ans H) t = (·, t) <$> (call y).via e := by
    rw [via_call, ← h]; exact bind_pure (Hop.under Rest.Ans H y t)
  have side (z : Rest T) : Hop.under Rest.Ans H (.inr z) t = (·, t) <$> e (.inr z) := by rw [hz]; rfl
  have a (z : Ora T) : (att z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (att z).via e := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact one _ (side _) | exact one _ (ha ..)
  have b (i) (z : Ora T) : (hon i z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (hon i z).via e := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact one _ (side _) | exact one _ (he ..)
  let V₀ : Ora T ⊕ Party G × Ora T → Type := Two Ora.Ans fun z => z.2.Ans
  let r : (z : Ora T ⊕ Party G × Ora T) → Mixed T (V₀ z) := fun | .inl z => att z | .inr z => hon z.1 z.2
  have split : played c att hon A = (played (V := V₀) c (fun z => call (Sum.inl z)) (fun i z => call (Sum.inr (i, z))) A).via r := by
    rw [played_via]; simp only [via_call]; rfl
  have still : (played c att hon A).serve (Hop.under Rest.Ans H) t = (·, t) <$> (played c att hon A).via e := by
    rw [split, serve_via, via_via]; exact serve_still (fun | .inl z => a z | .inr z => b z.1 z.2) _
  let L : Layer Unit Nothing Unit Unit (KReply G) Bool :=
    ⟨Unit, Rest T, Rest.Ans, fun z => z.1.law, fun _ => pure ((), ()), fun e => e.elim, fun _ _ => played c att hon A⟩
  refine (comp_on L _ _ _ _ fun _ => pure ()).trans ?_
  rw [chance_on]
  congr 3
  refine (congrArg (· >>= _) still).trans ?_
  rw [bind_map_left]
  exact (congrArg _ (funext fun b => by simp only [decide_true, Bool.and_true]; rfl)).trans (bind_pure _)

def spot : Rest T ⊕ KCell G → Ora T ⊕ Cell G
  | .inl z => .inl z.1 | .inr (.base k x) => .inl (.h (x.pt G k)) | .inr (.own i x) => .inr (.seed i x) | .inr (.name i) => .inr (.root i)
def back : (z : Rest T ⊕ KCell G) → Below T (spot z) → Two Rest.Ans (KAns G) z
  | .inl _, v | .inr (.base _ .host), v | .inr (.base _ (.run ..)), v | .inr (.base _ (.mac ..)), v | .inr (.base _ (.box _)), v
  | .inr (.own ..), v | .inr (.name _), v => v
theorem spot_inj : Injective (spot (T := T)) := by
  rintro (⟨z, hz⟩ | ⟨k, _ | _ | _ | _⟩ | _ | _) (⟨z', hz'⟩ | ⟨k', _ | _ | _ | _⟩ | _ | _) h <;>
    simp only [spot, SeedUse.pt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Ora.h.injEq, Point.identity.injEq, Point.run.injEq, Point.mac.injEq,
      Point.box.injEq, Cell.seed.injEq, Cell.root.injEq] at h <;> first | (subst h; first | rfl | exact hz.elim | exact hz'.elim) | simp [h]
theorem spot_law (tl : Tools) (p : Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) Bool) :
    lazy (laws Ora.law Cell.law) (p.via fun z => back z <$> call (spot z)) (fun _ => none) =
      lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law (SeedUse.law G))) p fun _ => none :=
  tl.tables.1 _ _ _ _ (Below T) _ _ spot back p spot_inj (by rintro (z | ⟨k, _ | _ | _ | _⟩ | _ | _) <;> exact PMF.map_id _)
def lateRead : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x)) | .inl (.eval i x _) => call (Sum.inr (Keyed.Cell.own i x)) | .inl (.show _) => pure 0
  | .inr z => call (Sum.inl z)
def earlyRead : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x)) | .inl (.eval i x _) => .ask (.inr (.name i)) fun k => call (Sum.inr (Keyed.Cell.base k x))
  | .inl (.show _) => pure 0 | .inr z => call (Sum.inl z)
theorem late_eq (tl : Tools) (c : Win T) (A : Attacker T) :
    (Keyed.late (may G) (SeedUse.law G)).chance ((toKeyed T c).run A) = (seeded T c).chance A := by
  refine (over_box c _ _ lateRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot_law tl, seeded_played, played_via, played_via]
  congr 4
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext i z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
def known {Z : Type} {V : Z → Type} (S : Tab V) (z : Z) : Prog Z V (V z) := (S z).elim (call z) pure
theorem lazy_known {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (S : Tab V) (p : Prog Z V β) (U : Tab V) :
    lazy ν (p.via (known S)) U = lazy ν p fun z => (S z).or (U z) := by
  induction p generalizing U with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b U)
  | ask z k ih =>
    cases hS : S z with
    | some v =>
      rw [lazy_ask_some k (v := v) (by simp [hS]), ← ih]
      simp only [Prog.via, known, hS]; rfl
    | none =>
      have e : (Prog.ask z k).via (known S) = .ask z fun r => (k r).via (known S) := by simp only [Prog.via, known, hS]; rfl
      rw [e]
      cases hU : U z with
      | some v => rw [lazy_ask_some _ hU, lazy_ask_some k (v := v) (by simp [hS, hU]), ih]
      | none =>
        rw [lazy_ask_none _ hU, lazy_ask_none k (by simp [hS, hU])]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun x => ?_)))
        by_cases hx : x = z
        · subst hx; simp [hS]
        · simp [update_of_ne hx]
def roots (g : Party G → Key) : Tab (Below T) | .inr (.root i) => some (g i) | _ => none
theorem early_eq (tl : Tools) (c : Win T) (A : Attacker T) :
    (Keyed.early (may G) (SeedUse.law G)).chance ((toKeyed T c).run A) = (game T c).chance A := by
  refine (over_box c _ _ earlyRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot_law tl, tl.plays.2, game_played, played_via, played_via,
    ← Moment.fill_all (e := fun i : Party G => (.inr (.root i) : Ora T ⊕ Cell G)) (fun _ _ h => by simpa using h) (fun _ => rfl) (fun _ => rfl)
      roots (fun _ _ => rfl) fun g z h => by rcases z with z | z; rfl; cases z <;> first | rfl | exact (h _ rfl).elim]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun g => ?_))
  refine Eq.trans ?_ (tl.tables.1 _ _ _ _ (Below T) Ora.law (laws Ora.law Cell.law) Sum.inl (fun _ v => v) _ Sum.inl_injective
    fun _ => PMF.map_id _)
  refine Eq.trans (congrArg _ (funext fun z => (Option.or_none ..).symm)) ((lazy_known _ _ _ fun _ => none).symm.trans ?_)
  rw [played_via]
  refine congrArg (lazy _ · _) (Eq.trans ?_ (played_via _ c call (fun i => put (g i)) A).symm)
  congr 1
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext i z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
theorem _root_.RimeCapped.Keygen.Hops.seeds (tl : Tools) : Seeds := by
  intro G T c C' ld w A v N fit hv hN
  have : ∀ x, Countable (SeedUse.Ans G x) := fun x => by cases x <;> infer_instance
  have : Nonempty (toKeyed T c).σ := ⟨(⟨0, fun _ => none, none, [], [], [], fun _ => T.empty⟩ : State T)⟩
  have own := (tl.owns _ _ _ _ _ _ _ _ (toKeyed T c) _ (onBelow (· matches .ask ..)) A N hN).1 _ _ (keyed_steps fit c _)
  have h := tl.keyed Key (Party G) SeedUse (SeedUse.Ans G) (may G) (SeedUse.law G) G.n ((toKeyed T c).run A)
    (v.under (fun k => max k 1) (work G w * (N + 2))) (fun _ => by simp) (by
      convert (tl.passes _ _ _ _ _ _ _ _ (toKeyed T c) _ _ _ (keyed_profile c)).1 ‹_› A v _ own hv using 1
      funext x; cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  simp only [early_eq tl, late_eq tl, card, Fintype.card_fin, Gains.under, max_self, one_mul, zero_add] at h
  exact h
end RimeCapped.Keygen.Hops.Seed
