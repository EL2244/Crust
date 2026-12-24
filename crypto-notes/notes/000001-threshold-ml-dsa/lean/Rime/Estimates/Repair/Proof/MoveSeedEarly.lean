import Common.Hops.Proof.Table
import Rime.Estimates.Repair.Proof.MoveSeedKeyed
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

def played {Z : Type} {V : Z → Type} (c : Win) (att : (z : Ora T) → Prog Z V z.Ans)
    (hon : Home G → (z : Ora T) → Prog Z V z.Ans) (A : Attacker T) : Prog Z V Bool :=
  play (do let xi ← each G.n fun i => if Honest i then some <$> hon (.inl i) (.h (.identity 0)) else pure none
           let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
           pure (vk, start₀ vk))
    (fun x s => (answer x (prep x s)).via (if x.isOra then att else hon (homeOf s x)))
    (fun f s => (ending T c f s).via att) A
theorem played_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Win) att hon
    (A : Attacker T) : (played c att hon A).via r = played c (fun z => (att z).via r) (fun h z => (hon h z).via r) A := by
  unfold played; rw [via_play]; congr 1
  · simp only [Hop.via_bind, Keygen.via_each, Keygen.via_ite, Hop.via_map, Hop.via_pure]
  · funext x s; rw [Keygen.via_via]; split_ifs <;> rfl
  · funext f s; rw [Keygen.via_via]
omit M in
theorem serve_rel {Q Z σ τ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} (φ : τ → σ) (J : τ → Prop)
    (step : ∀ x t, J t → h x (φ t) = (fun r => (r.1, φ r.2)) <$> h' x t ∧ Leaves (fun r => J r.2) (h' x t))
    {f : α × σ → Prog Z V β} {f' : α × τ → Prog Z V β} (last : ∀ a t, f (a, φ t) = f' (a, t))
    (p : Prog Q R α) (t : τ) (j : J t) : p.serve h (φ t) >>= f = p.serve h' t >>= f' := by
  induction p generalizing t with
  | ret a => exact last a t
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t j)
  | ask x k ih =>
    show (h x (φ t) >>= fun r => (k r.1).serve h r.2) >>= f = (h' x t >>= fun r => (k r.1).serve h' r.2) >>= f'
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, (step x t j).1, bind_map_left]
    exact Keygen.bind_congr_leaves (step x t j).2 fun r hr => ih r.1 r.2 hr
omit M in
theorem via_self {Z : Type} {V : Z → Type} (p : Prog Z V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
omit M in
theorem prep_of {x : Call T} (o : ¬ x.isOra) (s : State T) : prep x s = seat zero s := by
  cases x <;> first | rfl | exact (o rfl).elim
def gOf (sd : Party G → Key) (mo : Fin M.devices → Key) : Home G → Key
  | .inl i => sd i | .inr k => if h : k < M.devices then mo ⟨k, h⟩ else 0
def gameFirst (sd : Party G → Key) (mo : Fin M.devices → Key) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (sd i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨sd, vk, none, [], [], [], fun _ => T.empty, [], fun k => if h : k < M.devices then mo ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
theorem game_play (c : Win) (A : Attacker T) : (game T c).play A =
    sample (unif (Party G → Key)) >>= fun sd => sample (unif (Fin M.devices → Key)) >>= fun mo =>
      play (gameFirst sd mo) (fun x s => answer x s) (fun f s => ending T c f s) A := by
  unfold Game.play game
  simp only [raise_lower]
  rfl
theorem run_played (c : Win) (A : Attacker T) (sd : Party G → Key) (mo : Fin M.devices → Key) :
    play (gameFirst sd mo) (fun x s => answer x s) (fun f s => ending T c f s) A =
      played c call (fun h => put (gOf sd mo h)) A := by
  unfold played play gameFirst
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg₂ _ rfl (funext fun xi => ?_)
  refine serve_rel (seat (gOf sd mo)) (fun _ => True) (fun x s _ => ⟨?_, leaves_true _⟩) (fun a s => (via_self _).symm) _
    (start₀ _) trivial
  by_cases o : x.isOra
  · cases x <;> first | rfl | cases o
  · rw [if_neg o, prep_of o]; exact answer_put _ x s o
theorem game_played (c : Win) (A : Attacker T) : (game T c).play A =
    sample (unif (Party G → Key)) >>= fun sd => sample (unif (Fin M.devices → Key)) >>= fun mo =>
      played c call (fun h => put (gOf sd mo h)) A := by
  rw [game_play]
  exact congrArg (sample _ >>= ·) (funext fun sd => congrArg (sample _ >>= ·) (funext fun mo => run_played c A sd mo))

abbrev KCell (G : Setting) := Keyed.Cell Key (Hand G) (Use G)
abbrev KAns (G : Setting) : KCell G → Type := Keyed.Cell.Ans (Use.Ans G)
theorem over_box {τ : Type} (c : Win) (t : τ) (H : (y : KCall G) → τ → Prog (KCell G) (KAns G) (KReply G y × τ))
    (e : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y))
    (ha : ∀ k x, Hop.under Rest.Ans H (.inl (.ask k x)) t = (·, t) <$> e (.inl (.ask k x)))
    (he : ∀ i x, Hop.under Rest.Ans H (.inl (.eval i x trivial)) t = (·, t) <$> e (.inl (.eval i x trivial)))
    (hz : ∀ z, e (.inr z) = call (Sum.inl z)) (A : Attacker T) :
    (Hop.box (Keyed.Cell.law Use.law) t H fun _ => True).chance ((toKeyed T c).run A) =
      (lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law Use.law)) ((played c att hon A).via e) (fun _ => none) true).toReal := by
  have one (y) (h : Hop.under Rest.Ans H y t = (·, t) <$> e y) :
      (call y : Mixed T _).serve (Hop.under Rest.Ans H) t = (·, t) <$> (call y).via e := by
    rw [Keygen.via_call, ← h]; exact bind_pure (Hop.under Rest.Ans H y t)
  have side (z : Rest T) : Hop.under Rest.Ans H (.inr z) t = (·, t) <$> e (.inr z) := by rw [hz]; rfl
  have a (z : Ora T) : (att z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (att z).via e := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact one _ (side _) | exact one _ (ha ..)
  have b (h) (z : Ora T) : (hon h z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (hon h z).via e := by
    unfold hon
    cases hand h <;> rcases z with x | _ | _ | _ <;> (try cases x) <;>
      first | exact one _ (side _) | exact one _ (he ..) | exact one _ (ha ..)
  let V₀ : Ora T ⊕ Home G × Ora T → Type := Two Ora.Ans fun z => z.2.Ans
  let r : (z : Ora T ⊕ Home G × Ora T) → Mixed T (V₀ z) := fun | .inl z => att z | .inr z => hon z.1 z.2
  have split : played c att hon A =
      (played (V := V₀) c (fun z => call (Sum.inl z)) (fun i z => call (Sum.inr (i, z))) A).via r := by
    rw [played_via]; simp only [Keygen.via_call]; rfl
  have still : (played c att hon A).serve (Hop.under Rest.Ans H) t = (·, t) <$> (played c att hon A).via e := by
    rw [split, Keygen.serve_via, Keygen.via_via]
    exact Keygen.serve_still (fun | .inl z => a z | .inr z => b z.1 z.2) _
  let L : Layer Unit Nothing Unit Unit (KReply G) Bool :=
    ⟨Unit, Rest T, Rest.Ans, fun z => z.1.law, fun _ => pure ((), ()), fun e => e.elim, fun _ _ => played c att hon A⟩
  refine (comp_on L _ _ _ _ fun _ => pure ()).trans ?_
  rw [chance_on]
  congr 3
  refine (congrArg (· >>= _) still).trans ?_
  rw [bind_map_left]
  exact (congrArg _ (funext fun b => by simp only [decide_true, Bool.and_true]; rfl)).trans (bind_pure _)

def earlyRead : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x))
  | .inl (.eval i x _) => .ask (.inr (.name i)) fun k => call (Sum.inr (Keyed.Cell.base k x))
  | .inl (.show _) => pure 0 | .inr z => call (Sum.inl z)
abbrev EZ (T : Signer G) := Ora T ⊕ (Hand G ⊕ Hand G × Use G)
abbrev EV (T : Signer G) : EZ T → Type := Two Ora.Ans (Two (fun _ : Hand G => Key) fun y : Hand G × Use G => y.2.Ans G)
def lawE : (z : EZ T) → PMF (EV T z) := laws Ora.law (laws (fun _ => unif Key) fun y => y.2.law)
def spotE : Rest T ⊕ KCell G → EZ T
  | .inl z => .inl z.1 | .inr (.base k u) => .inl (.h (u.pt k)) | .inr (.own a u) => .inr (.inr (a, u))
  | .inr (.name a) => .inr (.inl a)
def backE : (z : Rest T ⊕ KCell G) → EV T (spotE z) → Two Rest.Ans (KAns G) z
  | .inl _, v | .inr (.base _ (.seed .host)), v | .inr (.base _ (.seed (.run ..))), v | .inr (.base _ (.seed (.mac ..))), v
  | .inr (.base _ (.seed (.box _))), v | .inr (.base _ (.mend ..)), v | .inr (.own ..), v | .inr (.name _), v => v
omit M in
theorem pt_inj {k k' : Key} {u u' : Use G} (h : u.pt k = u'.pt k') : k = k' ∧ u = u' := by
  rcases u with (_ | _ | _ | _) | _ <;> rcases u' with (_ | _ | _ | _) | _ <;>
    simp_all [Use.pt, Still.Keygen.SeedUse.pt]
omit M in
theorem pt_free (k : Key) (u : Use G) : ¬ Free (T := T) (.h (u.pt k)) := by
  rcases u with (_ | _ | _ | _) | _ <;> exact id
theorem spotE_inj : Injective (spotE (T := T)) := by
  rintro (⟨z, hz⟩ | (⟨k, u⟩ | ⟨a, u⟩ | a)) (⟨z', hz'⟩ | (⟨k', u'⟩ | ⟨a', u'⟩ | a')) h <;>
    simp only [spotE, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Ora.h.injEq] at h
  · exact congrArg _ (Subtype.ext h)
  · subst h; exact (pt_free _ _ hz).elim
  · subst h; exact (pt_free _ _ hz').elim
  · obtain ⟨rfl, rfl⟩ := pt_inj h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · subst h; rfl
theorem spotE_law (tl : Tools) (p : Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) Bool) :
    lazy lawE (p.via fun z => backE z <$> call (spotE z)) (fun _ => none) =
      lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law Use.law)) p fun _ => none :=
  tl.tables.1 _ _ _ _ (EV T) _ lawE spotE backE p spotE_inj
    (by rintro (z | (⟨k, (_ | _ | _ | _) | _⟩ | _ | _)) <;> exact PMF.map_id _)
omit M in
def known {Z : Type} {V : Z → Type} (S : Tab V) (z : Z) : Prog Z V (V z) := (S z).elim (call z) pure
omit M in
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
def fill₁ (sd : (i : Party G) → EV T (.inr (.inl (.inl i)))) : Tab (EV T)
  | .inr (.inl (.inl i)) => some (sd i) | _ => none
def fill₂ (sd : (i : Party G) → EV T (.inr (.inl (.inl i)))) (mo : (k : Fin M.devices) → EV T (.inr (.inl (.inr k)))) : Tab (EV T)
  | .inr (.inl (.inl i)) => some (sd i) | .inr (.inl (.inr k)) => some (mo k) | _ => none
theorem early_eq (tl : Tools) (c : Win) (A : Attacker T) :
    (Keyed.early (may G) Use.law).chance ((toKeyed T c).run A) = (game T c).chance A := by
  refine (over_box c _ _ earlyRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spotE_law tl, tl.plays.2, game_played, played_via, played_via,
    ← Moment.fill_all (e := fun i : Party G => (.inr (.inl (.inl i)) : EZ T)) (fun _ _ h => by simpa using h)
      (fun _ => rfl) (fun _ => rfl) fill₁ (fun _ _ => rfl)
      fun g z h => by rcases z with z | (a | y); rfl; (rcases a with i | k; exact (h i rfl).elim; rfl); rfl]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun sd => ?_))
  rw [← Moment.fill_all (e := fun k : Fin M.devices => (.inr (.inl (.inr k)) : EZ T)) (fun _ _ h => by simpa using h)
      (fun _ => rfl) (fun _ => rfl) (fill₂ sd) (fun _ _ => rfl)
      fun g z h => by rcases z with z | (a | y); rfl; (rcases a with i | k; rfl; exact (h k rfl).elim); rfl]
  refine congrArg _ (funext fun mo => ?_)
  show _ = lazy Ora.law (played c call (fun h => put (gOf sd mo h)) A) fun _ => none
  refine Eq.trans ?_ (tl.tables.1 _ _ _ _ (EV T) Ora.law lawE Sum.inl (fun _ v => v) _ Sum.inl_injective
    fun _ => PMF.map_id _)
  refine Eq.trans (congrArg _ (funext fun z => (Option.or_none ..).symm)) ((lazy_known _ _ _ fun _ => none).symm.trans ?_)
  rw [played_via, played_via]
  refine congrArg (lazy _ · _) ?_
  congr 1
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext h z
    rcases h with i | k
    · rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
    · by_cases hk : k < M.devices
      · simp only [hon, hand, gOf, hk, dif_pos]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
      · simp only [hon, hand, gOf, hk, dif_neg, not_false_eq_true]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
end Rime.Estimates.Repair.Moves.Seed
