import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
import Rime.Estimates.Repair.Proof.MoveSeedLate
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.AnyEnd
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} [M : Caps]
abbrev End (T : Signer G) := Forgery G → Option (Description G) → X T Bool
def ended (c : End T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { game T .weak with last := fun f (s : State T) => lower (c f s.description) }
def hidden (c : End T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on law3
    (do let xi ← each G.n fun i => if Honest i then some <$> route3 (T := T) (.inl i) (.h (.identity 0)) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, start₀ vk))
    (fun x s => (answer x (prep x s)).via (if x.isOra then base3 else route3 (homeOf s x)))
    fun f s => (c f s.description).via base3
def toKeyed (c : End T) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (KReply G) Bool where
  σ := State T
  Z := Rest T
  V := Rest.Ans
  ν z := z.1.law
  first _ := do
    let xi ← each G.n fun i => if Honest i then some <$> hon (T := T) (.inl i) (.h (.identity 0)) else pure none
    let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
    pure (vk, start₀ vk)
  host x s := (answer x (prep x s)).via (if x.isOra then att else hon (homeOf s x))
  last f s := (c f s.description).via att
theorem keyed_profile (c : End T) : (toKeyed c).Profile Call.isOra (· matches .ask ..) fun k => max k 1 :=
  Seed.keyed_profile .weak
theorem keyed_steps {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Still.Keygen.Fit T C' ld w) (c : End T)
    (hn : ∀ f p, Still.Keygen.Cost (c f p) (G.width + 18)) (m) :
    (toKeyed c).Steps Call.isOra m (fun _ => True) (Keygen.work G w) := by
  have h := Seed.keyed_steps fit .weak m
  have big : G.width + 18 ≤ Keygen.work G w := by
    simp only [Keygen.work, Still.Keygen.work]; nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  exact ⟨h.first, h.host, fun a s _ => Still.Keygen.Cost.any ((Still.Keygen.cost_via (hn ..) cost_att).le (by omega)) m⟩
def played {Z : Type} {V : Z → Type} (c : End T) (att : (z : Ora T) → Prog Z V z.Ans)
    (hon : Home G → (z : Ora T) → Prog Z V z.Ans) (A : Attacker T) : Prog Z V Bool :=
  play (do let xi ← each G.n fun i => if Honest i then some <$> hon (.inl i) (.h (.identity 0)) else pure none
           let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
           pure (vk, start₀ vk))
    (fun x s => (answer x (prep x s)).via (if x.isOra then att else hon (homeOf s x)))
    (fun f s => (c f s.description).via att) A
theorem played_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : End T) att hon
    (A : Attacker T) : (played c att hon A).via r = played c (fun z => (att z).via r) (fun h z => (hon h z).via r) A := by
  unfold played; rw [via_play]; congr 1
  · simp only [Hop.via_bind, Keygen.via_each, Keygen.via_ite, Hop.via_map, Hop.via_pure]
  · funext x s; rw [Keygen.via_via]; split_ifs <;> rfl
  · funext f s; rw [Keygen.via_via]
theorem game_play (c : End T) (A : Attacker T) : (ended c).play A =
    sample (unif (Party G → Key)) >>= fun sd => sample (unif (Fin M.devices → Key)) >>= fun mo =>
      play (gameFirst sd mo) (fun x s => answer x s) (fun f s => c f s.description) A := by
  unfold Game.play ended game
  simp only [raise_lower]
  rfl
theorem run_played (c : End T) (A : Attacker T) (sd : Party G → Key) (mo : Fin M.devices → Key) :
    play (gameFirst sd mo) (fun x s => answer x s) (fun f s => c f s.description) A =
      played c call (fun h => put (gOf sd mo h)) A := by
  unfold played play gameFirst
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg₂ _ rfl (funext fun xi => ?_)
  refine serve_rel (seat (gOf sd mo)) (fun _ => True) (fun x s _ => ⟨?_, leaves_true _⟩) (fun a s => (via_self _).symm) _
    (start₀ _) trivial
  by_cases o : x.isOra
  · cases x <;> first | rfl | cases o
  · rw [if_neg o, prep_of o]; exact answer_put _ x s o
theorem game_played (c : End T) (A : Attacker T) : (ended c).play A =
    sample (unif (Party G → Key)) >>= fun sd => sample (unif (Fin M.devices → Key)) >>= fun mo =>
      played c call (fun h => put (gOf sd mo h)) A := by
  rw [game_play]
  exact congrArg (sample _ >>= ·) (funext fun sd => congrArg (sample _ >>= ·) (funext fun mo => run_played c A sd mo))
theorem over_box {τ : Type} (c : End T) (t : τ) (H : (y : KCall G) → τ → Prog (KCell G) (KAns G) (KReply G y × τ))
    (e : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y))
    (ha : ∀ k x, Hop.under Rest.Ans H (.inl (.ask k x)) t = (·, t) <$> e (.inl (.ask k x)))
    (he : ∀ i x, Hop.under Rest.Ans H (.inl (.eval i x trivial)) t = (·, t) <$> e (.inl (.eval i x trivial)))
    (hz : ∀ z, e (.inr z) = call (Sum.inl z)) (A : Attacker T) :
    (Hop.box (Keyed.Cell.law Use.law) t H fun _ => True).chance ((toKeyed c).run A) =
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
theorem early_eq (tl : Tools) (c : End T) (A : Attacker T) :
    (Keyed.early (may G) Use.law).chance ((toKeyed c).run A) = (ended c).chance A := by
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
theorem late_eq (tl : Tools) (c : End T) (A : Attacker T) :
    (Keyed.late (may G) Use.law).chance ((toKeyed c).run A) = (hidden c).chance A := by
  refine (over_box c _ _ lateRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot3_law tl, played_via, played_via, hidden, chance_on]
  refine congrArg (fun p => (lazy law3 p (fun _ => none) true).toReal) ?_
  show played c _ _ A = played c base3 route3 A
  congr 1
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext h z
    rcases h with i | k
    · rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
    · by_cases hk : k < M.devices
      · simp only [hon, route3, hand, hk, dif_pos]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
      · simp only [hon, route3, hand, hk, dif_neg, not_false_eq_true]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
end Rime.Estimates.Repair.Moves.Seed.AnyEnd
