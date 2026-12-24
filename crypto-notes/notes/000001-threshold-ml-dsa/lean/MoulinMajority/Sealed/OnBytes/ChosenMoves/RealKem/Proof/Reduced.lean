import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Solved
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.ReducedUnread
import Moulin.Proof.Uniform
/-! # The reduction is the mean of the reductions at fixed keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {K : MoulinMajority.Kem} {W : Wire G}

abbrev Both' (G : Setup) : Cell G ⊕ Extra G → Type := Two Cell.Ans Extra.Ans
abbrev Over (G : Setup) := Prog (Move G ⊕ Cell G ⊕ Extra G) (Two Move.Reply (Both' G))
variable (K) (x : Party G → Dig)
/-- The value of a cell at fixed keys, from its uniform value. -/
def turned : (c : Cell G ⊕ Extra G) → Both' G c → Both' G c
  | .inr (.sent _ _ _ j), y => if j ∈ G.corrupt then pad (head y) else (encaps K (publicKeys K x j) (head y)).1
  | _, y => y
def turn : (z : Move G ⊕ Cell G ⊕ Extra G) → Over G (Two Move.Reply (Both' G) z)
  | .inl z => .ask (.inl z) .ret
  | .inr c => .ask (.inr c) fun y => .ret (turned K x c y)
def turnedBelow : (z : (Cell G ⊕ Extra G) ⊕ Ora) → Two (Both' G) Ora.Ans z → Two (Both' G) Ora.Ans z
  | .inl c, y => turned K x c y
  | .inr _, y => y
theorem head_unif : (unif Ct).map head = unif Short :=
  Moulin.Proof.map_unif_onto ({ toFun := head, map_zero' := rfl, map_add' := fun _ _ => rfl } : Ct →+ Short) fun m => ⟨pad m, funext fun n => dif_pos n.2⟩
theorem map_same {p q : PMF β} {f : β → β} (e : ∀ y, f y = y) (e' : p = q) : p.map f = q := by rw [show f = id from funext e, PMF.map_id, e']
theorem turned_law (z : (Cell G ⊕ Extra G) ⊕ Ora) : (laws (laws Cell.law ChosenMoves.Extra.law) Ora.law z).map (turnedBelow K x z) =
    laws (laws Cell.law (@RealKem.Extra.law G (keyData K x))) Ora.law z := by
  rcases z with (c | c) | z
  · exact map_same (p := Cell.law c) (q := Cell.law c) (fun _ => rfl) rfl
  · show (ChosenMoves.Extra.law c).map (turned K x (.inr c)) = @RealKem.Extra.law G (keyData K x) c
    cases c with
    | sent i s t j =>
      show (unif Ct).map (fun y => if j ∈ G.corrupt then pad (head y) else (encaps K (publicKeys K x j) (head y)).1) = dite _ _ _
      rw [dif_pos j.2, ← head_unif, PMF.map_comp]; rfl
    | _ => exact map_same (fun _ => rfl) rfl
  · exact map_same (p := Ora.law z) (q := Ora.law z) (fun _ => rfl) rfl
theorem route_turn (p : Calls G α) (u : Shelf G) : (p.serve route u).via (turn K x) = p.serve (route' K x) u := by
  rw [Hop.via_serve]
  refine congrArg (p.serve · u) (funext fun z => funext fun u => ?_)
  rcases z with z | z | z
  · rfl
  · exact via_twice ..
  · cases z <;> rfl
theorem under_turn (h : (z : Move G) → τ → X (z.Reply × τ)) (p : Over G α) (t : τ) :
    (p.serve (Hop.under (Both' G) h) t).via (fun z => turnedBelow K x z <$> call z) = (p.via (turn K x)).serve (Hop.under (Both' G) h) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih =>
    rcases z with z | c
    · show Prog.via _ (second (h z t) >>= _) = second (h z t) >>= _
      rw [Hop.via_bind, second, via_twice]; exact congrArg _ (funext fun r => ih r.1 r.2)
    · exact congrArg (Prog.ask (Sum.inl c)) (funext fun y => ih _ t)
abbrev listed := @known (keyData K x) G
def hostAt (z : Threshold.Move (layered W)) (s : (Books W × Dict G) × Shelf G) : Over G (z.Reply × (Books W × Dict G) × Shelf G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (front z s.1).serve route s.2
def hostK (z : Threshold.Move (real K W)) (s : (Party G → Dig) × (Books W × Dict G) × Shelf G) : Over G (z.Reply × (Party G → Dig) × (Books W × Dict G) × Shelf G) :=
  (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (front' K s.1 z s.2.1).serve (route' K s.1) s.2.2
theorem move_turn (z : Threshold.Move (real K W)) (b : Books W) (d u) : ((undressed K W (view K x) z).serve hostAt ((Unread.told (listed K x) b, d), u)).via (turn K x) =
    (fun r => (r.1.1, (Unread.told (listed K x) r.1.2.1, r.1.2.2), r.2)) <$> (front' K x z (b, d)).serve (route' K x) u := by
  have same (y : Threshold.Move (layered W)) (n : ¬ (y matches .oracle (.inr (.half ..)) | .ideal ..)) :
      ((Prog.ask y .ret : Prog _ Threshold.Move.Reply _).serve hostAt ((Unread.told (listed K x) b, d), u)).via (turn K x) =
      (fun r => (r.1.1, (Unread.told (listed K x) r.1.2.1, r.1.2.2), r.2)) <$> (front y (b, d)).serve (route' K x) u := by
    rw [show (Prog.ask y .ret : Prog _ Threshold.Move.Reply _).serve hostAt _ = _ from bind_pure (hostAt y _), hostAt, Hop.via_map, route_turn, Unread.front_told b y n,
      serve_map', Functor.map_map]
  rcases z with ((z | z) | z) | ⟨i, run, y⟩ | _ | _
  · exact same (.oracle (.inl (.inl z))) nofun
  · exact same (.oracle (.inl (.inr z))) nofun
  · cases z with
    | half k i j h =>
      have e : ((j, h.from i j), k) ∈ listed K x ↔ k = decaps K (x j) (h.from i j) := (@mem_known G (keyData K x) ..).trans (by
        show dite _ _ _ = _ ↔ _
        rw [dif_pos j.2, Option.some.injEq, eq_comm])
      show Prog.via _ ((_ <$> Prog.serve route (_ <$> Prog.serve (translate false) (_ <$> (Unread.told (listed K x) b).more (.half k i j h)) d) u) >>= _) = _
      rw [Books.more, front']
      by_cases c : j ∉ G.corrupt ∧ k = decaps K (x j) (h.from i j)
      · rw [if_pos ⟨c.1, e.2 c.2⟩, if_pos c]; rfl
      · rw [if_neg fun v => c ⟨v.1, e.1 v.2⟩, if_neg c]; rfl
    | source c => exact same (.oracle (.inr (.source c))) nofun
    | pad k rid n => exact same (.oracle (.inr (.pad k rid n))) nofun
    | context ps ρ ρ' => exact same (.oracle (.inr (.context ps ρ ρ'))) nofun
    | coins a t i j => exact same (.oracle (.inr (.coins a t i j))) nofun
    | wide a => exact same (.oracle (.inr (.wide a))) nofun
    | cohort a ρ => exact same (.oracle (.inr (.cohort a ρ))) nofun
  · exact same (.step i run y) nofun
  · rfl
  · rfl
variable (fin : α → Dict G → Calls G Win)
theorem run_turn (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) : ∀ (b : Books W) d u,
    ((p.via (undressed K W (view K x))).serve hostAt ((Unread.told (listed K x) b, d), u) >>= fun r => Prod.fst <$> (fin r.1 r.2.1.2).serve route r.2.2).via (turn K x) =
    p.serve (hostK K) (x, (b, d), u) >>= fun r => Prod.fst <$> (fin r.1 r.2.2.1.2).serve (route' K r.2.1) r.2.2.2 := by
  induction p with
  | ret a => exact fun b d u => (Hop.via_map ..).trans (congrArg _ (route_turn ..))
  | draw q k ih => exact fun b d u => congrArg (Prog.draw q) (funext fun a => ih a b d u)
  | ask z k ih =>
    intro b d u
    show Prog.via _ (Prog.serve hostAt (undressed K W (view K x) z >>= _) _ >>= _) = (hostK K z _ >>= _) >>= _
    rw [Sessions.serve_bind', LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, Hop.via_bind, move_turn, hostK, bind_map_left, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2.1 r.1.2.2 r.2)
def wholeAt (A : Threshold.Adversary (real K W) α) : Over G Win :=
  Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (@RealKem.first G (keyData K x) W false).serve route {}) hostAt (fun f s => Prod.fst <$> (fin f s.1.2).serve route s.2)
    ((undress K W α (view K x)).run A)
def wholeK (A : Threshold.Adversary (real K W) α) : Over G Win :=
  Hop.play ((fun r => (dressed K (publicKeys K x) x r.1.1, x, r.1.2, r.2)) <$> (ChosenMoves.first W).serve (route' K x) {}) (hostK K)
    (fun a s => Prod.fst <$> (fin a s.2.1.2).serve (route' K s.1) s.2.2) A
theorem whole_turn (A) : (wholeAt (W := W) K x fin A).via (turn K x) = wholeK K x fin A := by
  rw [wholeAt, wholeK, Hop.play, Hop.play, Hop.via_bind, Hop.via_map, route_turn]
  simp only [RealKem.first, RealKem.atFirst, ChosenMoves.first, ChosenMoves.atFirst, serve_map', Sessions.serve_bind', _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => congrArg _ (funext fun r' => ?_))
  let k : Keys G := (fun p => (r.1.1.lookup p).getD 0, r'.1.1)
  let b : Books W := { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := r.1.1 }
  show Prog.via (turn K x) (Prog.serve hostAt ((undress K W α (view K x)).run A (([], ()), shownBy k)) ((Unread.told (listed K x) b, r'.1.2), r'.2) >>= _) =
    Prog.serve (hostK K) (A (dressed K (publicKeys K x) x (([], ()), shownBy k))) (x, (b, r'.1.2), r'.2) >>= _
  rw [undress_run, ← dressed_masked (publicKeys K x) x]
  exact run_turn K x fin _ b _ _
theorem over_game {I Q I' Q' Z α' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (L : Common.Layer I R α I' R' α') (ν : (z : Z) → PMF (V z))
    (i : I') (t : τ) (h : (x : Q') → τ → Prog Z V (R' x × τ)) (l : α' → τ → Prog Z V Bool) (A) : (Game.on ν (pure (i, t)) h l).chance (L.run A) =
    (lazy (laws L.ν ν) ((Hop.play (L.first i) L.host L.last A).serve (Hop.under L.V h) t >>= fun r => second (l r.1 r.2)) (fun _ => none) true).toReal := by
  rw [comp_on, chance_on]
  refine congrArg (fun p => (lazy (laws L.ν ν) p (fun _ => none) true).toReal) ?_
  show Hop.play (_ <$> (L.first i).serve (Hop.under L.V h) t) _ _ _ = _
  rw [Hop.play, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [Sessions.serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
variable (h : (z : Move G) → τ → X (z.Reply × τ)) (l : Win → τ → X Bool) (t : τ)
def ended (p : Over G Win) := p.serve (Hop.under (Both' G) h) t >>= fun r => second (V₀ := Both' G) (l r.1 r.2)
theorem lazy_turn (A : Threshold.Adversary (real K W) α) :
    lazy (laws (laws Cell.law (@RealKem.Extra.law G (keyData K x))) Ora.law) (ended h l t (wholeAt K x fin A)) (fun _ => none) =
    lazy (laws (laws Cell.law ChosenMoves.Extra.law) Ora.law) (ended h l t (wholeK K x fin A)) fun _ => none := by
  rw [← tools.tables.1 _ _ _ _ _ _ (laws (laws Cell.law ChosenMoves.Extra.law) Ora.law) id (turnedBelow K x) _ injective_id (turned_law K x), ended, ended, Hop.via_bind, ← whole_turn]
  refine congrArg (lazy _ · _) (congrArg₂ _ (under_turn K x h _ t) (funext fun r => ?_))
  rw [second, via_twice]; rfl
theorem reduced : Reduced := fun G K W α pick ver A => by
  let h := hostLate (G := G) (mode realHooks fun _ _ _ => pure 0)
  let l (a : Win) (z : GameState G) := ver a z.2
  have a (x : Party G → Dig) : (gameLate ver).chance ((@unlayerBy G α (keyData K x) W pick).run ((undress K W α (view K x)).run A)) =
      (lazy (laws (laws Cell.law (@RealKem.Extra.law G (keyData K x))) Ora.law) (ended h l GameState.init (wholeAt K x (fun a d => lastBy pick a d) A)) (fun _ => none) true).toReal :=
    over_game (@unlayerBy G α (keyData K x) W pick) Ora.law () GameState.init h l _
  have b : (gameLate ver).chance ((reduction K W fun a d => lastBy pick a d).run A) = (lazy (laws (laws Cell.law ChosenMoves.Extra.law) Ora.law)
      (.draw (unif (Party G → Dig)) fun x => ended h l GameState.init (wholeK K x (fun a d => lastBy pick a d) A)) (fun _ => none) true).toReal :=
    over_game (reduction K W fun a d => lastBy pick a d) Ora.law () GameState.init h l A
  rw [b, lazy_drawn, meanR]
  refine (congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))).le
  rw [a, lazy_turn, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
