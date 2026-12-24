import Gyre.Prf.Links.Statement
import Gyre.Prf.Main
import Gyre.Band.Keyed.Quantum.Main
/-! # The typed party against quantum queries, with a PRF: the theorems -/
noncomputable section
namespace Gyre.Prf.Links.Main
open Common Classical Finset Quantum Prog Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party gyre AtMost privately stockLayer mlweLayer)
open Gyre.Band.Engine (band)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem serves : Serves := fun p π ideal B => by
  unfold chance
  refine congrArg _ ?_
  simp only [serviceCode, Code.run, bind_map_left]
  refine congrArg _ (funext fun z => ?_)
  rw [Lifting.Prf.serve_key (fun z => service p.C ideal ideal z), bind_map_left]
  rfl
section
variable {I Q α I' Q' α' J G β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {o : Q → Bool}
theorem run_same (c : Code I R α J RG β) {B B' : I → Prog Q R α} (e : ∀ i, Quantum.Same (B i) (B' i)) {j} : (c.run B j).Same (c.run B' j) :=
  Prog.Same.right _ fun _ => Prog.Same.left (Prog.Same.serve (e _) _ _) _
theorem own_frugal {F : (I → Prog Q R α) → I' → Prog Q' R' α'} {L : Layer I R α I' R' α'} {k c M : ℕ} (u : Frugal o F L k c)
    (L' : Layer I' R' α' J RG β) (hz : IsEmpty L'.Z) {A : I → Prog Q R α} (sends : Sends o A M) :
    (L.comp L').Own o own A (c * (M + 2)) := by
  have right0 {γ : Type} (u : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := L.V) u).Calls own 0 := by
    induction u with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (hz.false z).elim]
  have inner {γ : Type} {u} (h : Prog.Calls Sum.isRight u c) (s) : (Prog.serve (α := γ) (L'.inner L.V) u s).Calls own c := by
    simpa using Prog.Calls.serve (k := 1) (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  exact (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 (fun _ => True) _ ⟨fun i =>
    Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (u.first _) _)) (by omega)).law,
    fun x s hx _ => Law.calls_iff.1 (Prog.Calls.map (inner (u.host x _ hx) _)).law,
    fun a s _ => ((inner (u.last _ _) _).bind_le (fun _ => right0 _) (by omega)).law⟩
theorem free_of [Nonempty β] (A : Attacker I Q R α) {L : Layer I R α I' R' α'} (F : Family L.V) {q d h k} (caps : A.Caps o 1 q d h)
    (pw : Law.Pointwise o own k L.host) (L' : Layer I' R' α' J RG β) (hz : IsEmpty L'.Z) :
    Free A (keyed L F) L' q d ∧ ∀ j, Quantum.Same (L'.run ((keyed L F).run A.shadow) j) (played A (keyed L F) L' 0 j) :=
  have u := ((Lift.keyed _ _ _ _ _ _ _ _ L F).1 A o q d h k caps pw).2 _ _ _ _ L' (Classical.arbitrary β) 0 hz
  ⟨⟨u.1, u.2.1⟩, u.2.2⟩
/-- Two exchanges around the step from the real to the ideal service. -/
theorem outer_le [Inhabited π.sig.Sig] (A : Attacker I Q R α) {cl : Layer I R α (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop}
    (F' : Family cl.V) {B q d h c M} (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M) (u : Frugal o B cl 1 c) {a : ℕ}
    (hk : ∀ kS kD k, Law.Calls (Lifted.keyed kS kD) ((keyed cl F').run A.shadow k) ((p.N * (kS.toNat + kD.toNat) + kS.toNat) * a)) :
    chance p.C False (B A.shadow) ≤ outer A cl F' (c * (M + 2) + h) + chance p.C True (B A.shadow) ∧
    (∀ ideal, (teller A cl (serviceCode p π ideal) (c * (M + 2) + h)).Caps (ownCalls _ _) 1 q d (c * (M + 2) + h)) ∧
    Outside A cl F' q d a := by
  have s (ideal) := ((Lift.keyed _ _ _ _ _ _ _ _ cl F').1 A o q d h 1 caps u.point).1 _ _ Env.closed (serviceCode p π ideal) _
    (own_frugal u _ (inferInstanceAs (IsEmpty Empty)) sends)
  simp only [Nat.one_mul] at s
  have e (ideal) : chance p.C ideal (B A.shadow) = chance p.C ideal ((keyed cl F').run A.shadow) +
      told Env.closed A cl F' (serviceCode p π ideal) (c * (M + 2) + h) := by
    rw [← serves, ← serves, ← (s ideal).2]; exact Prog.Same.pr (run_same _ (u.same A.shadow)) _
  have f (i) := free_of A F' caps u.point (forgerLayer (p := p) (π := π) i) (inferInstanceAs (IsEmpty Empty))
  have g (i l) := free_of A F' caps u.point (distinguisherLayer (p := p) (π := π) i l) (inferInstanceAs (IsEmpty Empty))
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n :=
    Law.calls_bind.2 (Law.spends_of_calls (Busy.closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨?_, fun i => (s i).1, fun i => ⟨(f i).1, fun k => atMost_law ?_ ((f i).2 k)⟩, fun i l => ⟨(g i l).1, fun x => atMost_law ?_ ((g i l).2 x)⟩⟩
  rotate_left
  · rw [forger_run]
    refine lead _ fun z => (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (hk true false _) _) (by simp)
    exact .ite (Busy.closed' _ _) (.ite (.pure _ _) (.call_one _))
  · rw [distinguisher_run]
    refine lead _ fun z => lead _ fun y => Law.calls_map.2 ?_
    exact Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => Busy.closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (hk false true _) _) (by simp)
  have v := Gyre.Keyed.provides p.N π p.C ((keyed cl F').run A.shadow)
  rw [sum_congr rfl fun i _ => Engine.euf_same π.sig Env.closed fun k => by have := (f i).2 k; rwa [forger_run] at this,
    sum_congr rfl fun y _ => cca_same π.kem Env.closed fun x => by have := (g y.1 y.2).2 x; rwa [distinguisher_run] at this] at v
  rw [e False, e True, outer]
  linarith
end
theorem sends_of {A : Public p.N π → Prog (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)} {a}
    (ha : ∀ k, Law.Calls Sum.isRight (A k) a) : Sends Sum.isLeft A a := by
  unfold Sends
  rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
theorem law_fix {α : Type} {kS kD : Bool} (g) {u : Prog (Service p.N π ⊕ Typed.In p π) (Two Service.Reply Typed.In.Out) α} {n}
    (h : Law.Calls (kc kS kD) u n) : Law.Calls (Lifted.keyed kS kD) (fixSide g u) n := by
  induction u generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ih _ (h.2 (g z))]
/-- The values that a table of columns gives. -/
def narrow (g : (z : Both p π ⊕ Column p) → Wide.Out z) : (z : Both p π) → z.Out
  | .inr (.pad k sid d u i l) => g (.inr (k, sid, d, u.1, i, l)) u.2
  | z => g (.inl z)
theorem fix_cached {G γ : Type} {RG : G → Type} (g) (u : Prog (G ⊕ Both p π) (Two RG Both.Out) γ) (s : Option (Column p × Long))
    (hs : ∀ w ∈ s, w.2 = g (.inr w.1)) : fixSide g (Prod.fst <$> u.serve cached s) = fixSide (narrow g) u := by
  induction u generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s hs)
  | ask y k ih =>
    rcases y with y | y | y
    · exact congrArg (Prog.ask y) (funext fun r => ih r s hs)
    · exact ih _ s hs
    · cases y
      case pad key sid d v i l =>
        simp only [Prog.serve, Lifted.cached]
        generalize e : Option.filter _ s = o
        rcases o with _ | w
        · exact ih _ (some (_, g (.inr _))) fun w hw => by cases hw; rfl
        · obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.1 e
          have : w.2 v.2 = narrow g (.inr (.pad key sid d v i l)) := by
            rw [hs w h₁, show w.1 = _ from of_decide_eq_true h₂]; rfl
          exact (congrArg (fun x => fixSide g (Prod.fst <$> (k x).serve cached s)) this).trans (ih _ s hs)
      all_goals exact ih _ s hs
theorem calls_gathered {I Q α J G β σ : Type} {R : Q → Type} {RG : G → Type} {c : G → Bool} {n : ℕ} {ν first host last}
    (L : Layer I R α J RG β) (g) (P : I → Prog Q R α) (j : J) (u : (L.run P j).Calls c n)
    (e : L = ⟨σ, Both p π, Both.Out, ν, first, host, last⟩ := by rfl) {ν'} :
    (fixSide g (Lifting.Prf.bare (⟨σ, Both p π ⊕ Column p, Wide.Out, ν', fun j => gathered (first j), fun x s => gathered (host x s),
      fun a s => gathered (last a s)⟩ : Layer I R α J RG β) P j)).Calls c n := by
  subst e
  have v := Lifting.Prf.calls_fix ν (narrow g) _ _ n (fun _ _ h => by cases h) u
  have w {γ : Type} (x : Prog (G ⊕ Both p π) (Two RG Both.Out) γ) : fixSide g (gathered x) = fixSide (narrow g) x :=
    fix_cached g x none fun _ h => by cases h
  simp only [Lifting.Prf.bare, Lifting.Prf.fix_bind, Lifting.Prf.fix_serve, w] at v ⊢
  exact v

theorem short : Short := by
  intro p π _ enc mat H E A F F' NG N L a q d h hp hT hr he hL caps ha W n m on cl S
  have sends := sends_of ha
  have fr (g) := online_frugal (p := p) (π := π) enc mat H E g N
  have fc : Frugal Sum.isLeft (Typed.client enc mat gyre H E NG N) cl 1 (busy p) :=
    ⟨fun 𝒜 k => by rw [client_run]; exact Prog.Same.refl _, client_point enc mat H E NG N, fun _ => trivial, fun x s hx => by
      rcases x with x | mv
      exacts [(hx rfl).elim, .map (busy_drive ..)], fun _ _ => Busy.closed' _ _⟩
  obtain ⟨o₁, o₂, o₃⟩ := outer_le A F' caps sends fc (a := a) fun kS kD k => by
    refine (congrArg (Law.Calls _ · _) (Lifting.Prf.run_keyed cl F' A.shadow k)).mpr fun key _ => law_fix _ ?_
    show Law.Calls _ ((A.shadow k).serve cl.host (k, ⟨∅, none, [], [], [], [], false⟩) >>= fun r => cl.last r.1 r.2) _
    refine Law.calls_bind.2 (Law.spends_of_calls (law_serve ?_ (ha k) _) le_rfl fun _ _ _ => (Busy.closed' _ _).law)
    rintro (x | mv) s
    · exact .map (by cases x <;> first | trivial | exact .map (.call_zero rfl _))
    · exact .map ((Keys.drive ..).mono (by simp))
  have st (g) : Online.Starts W ((keyed (on g) F).run A.shadow) N := fun pk => by
    refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (on g) F A.shadow pk)).mpr ?_
    refine fun k => calls_gathered ((simLayer enc mat H E).comp (lateLayer H E (format mat) g N)) _ A.shadow pk ?_
    rw [Hop.run_comp, show (simLayer enc mat H E).run A.shadow = _ from funext fun _ => simLayer_run enc mat H E A.shadow, late_run]
    exact Late.Chain.starts _ H E _ N g pk
  obtain ⟨hx, tell⟩ := Main.swap H E (on := on) (fun _ => F) (onlineCode H E) (NG := NG) (e := 0) caps (fun g => (fr g).point)
    (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (le_add_of_nonneg_right le_rfl)
  have fs (g) := free_of A (L := on g) F caps (fr g).point S (inferInstanceAs (IsEmpty Empty))
  have es (g k) : Quantum.Same (Online.toStock W L ((keyed (on g) F).run A.shadow) k) (played (β' := Bytes × Sig) A (keyed (on g) F) S 0 k) := by
    exact Prog.Same.trans (.of_eq ((Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)
  have fm (g τ) := free_of A (L := on g) F caps (fr g).point (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty))
  refine ⟨o₁.trans (add_le_add_right (((Lifted.Main.hides p π enc mat H E A.shadow NG N a _ _ _ _ hp hT hr he (by unfold collisions collisionBound; positivity) (by positivity)
      (by positivity) (by unfold Lifted.chains chainBound; positivity) (meets_shadow A caps ha)).1).trans (rooted_mono p a (by positivity) ?_)) _), tell, o₂,
    fun g => ⟨(fs g).1, fun τ => (fm g τ).1, fun k => Engine.atMost_of (Online.asksOnce' _ L N _ (st g) k) (es g k)⟩, o₃⟩
  refine (sum_congr rfl fun g _ => ?_).trans_le (hx.trans ?_)
  · rw [← (Main.plays H E).1]; exact Prog.Same.pr (run_same _ ((fr g).same A.shadow)) _
  · simp only [(Main.plays H E).1, zero_add]
    refine add_le_add_left ((sum_le_sum fun g _ => (Online.unforgeable H E N L _ (st g) hL).1).trans_eq ?_) _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine congrArg (· + _) (sum_congr rfl fun g _ => ?_)
    exact congrArg₂ (· + ·) (Engine.euf_same (W.mldsa true Stock.key L 55) _ (es g)) (sum_congr rfl fun τ _ =>
      Engine.mlwe_same _ _ fun x y => Prog.Same.trans (.of_eq (Engine.run_mlwe H E L false τ _ (x, y)).symm) ((fm g τ).2 (x, y)))
theorem hidesBand (enc mat H E) (𝒜 : Typed.Adversary p π) (NG N a : ℕ) {e₁ x e₂ e₃ : ℝ} (hp : p.Ok) (hT : 2 ≤ p.T) (hr : p.rows ≤ 2 ^ 24)
    (he : Function.Injective enc) (z₁ : 0 ≤ e₁) (zx : 0 ≤ x) (z₂ : 0 ≤ e₂) (z₃ : 0 ≤ e₃) (m : Meets 𝒜 a e₁ x e₂ e₃) :
    chance p.C True (Typed.client enc mat band H E NG N 𝒜) ≤ rooted p a e₁ x e₂ e₃
      (∑ g ∈ range NG, (World.plain H E).Pr (Band.game _ false (Band.Keyed.Lifted.banded enc mat H E g N 𝒜))) := by
  obtain ⟨names, ok⟩ := formats p π mat
  have r := Late.records_real (format mat) H E (Lifted.simulator enc mat band H E 𝒜) NG N Band.Engine.good
    (fun rho s => Band.Circuit.Reduce.host H (rho, E rho) s) Band.Engine.ask (fun _ _ => trivial) Late.keeps Late.routes Late.step_holds
    Late.hooks Late.ends Late.blanks hp (fun a => Late.Chain.noDraw (ok.plain a)) (fun B => (World.plain H E).Pr (Band.game _ false B))
    (fun _ => Env.pr_nonneg _ _) (fun B => (Env.ofReal_pr _ _).trans (Band.Keyed.Lifted.band_mean H E B))
    fun g B => Band.Engine.middle_band H E g N Band.Engine.good Band.Engine.opens B
  have l := passes_any Late.keeps Band.Engine.good enc mat H E 𝒜 a hp (fun k => (m k).1) e₃ z₃ fun k => (m k).2.2.2
  exact down_any splits conceals (scrubs_of Scrub.nearStep Scrub.cleanStep) redraws (follows_of_parts step_parts) Band.Engine.good
    enc mat H E 𝒜 NG N a hp hT hr he z₁ zx z₂ m (r.trans (add_le_add le_rfl l))
theorem wide : Wide := by
  intro p π _ enc mat H E A F F' NG N L a q d h hp hT hr he hL caps ha W n m on cl S
  have sends := sends_of ha
  have fr (g) := Band.Keyed.Lifted.band_frugal (p := p) (π := π) enc mat H E g N
  have fc : Frugal Sum.isLeft (Typed.client enc mat band H E NG N) cl 1 (busy p) :=
    ⟨fun 𝒜 k => by rw [Band.Keyed.Lifted.client_run]; exact Prog.Same.refl _, Band.Keyed.Lifted.client_point enc mat H E NG N, fun _ => trivial, fun x s hx => by
      rcases x with x | mv
      exacts [(hx rfl).elim, .map (busy_drive ..)], fun _ _ => Busy.closed' _ _⟩
  obtain ⟨o₁, o₂, o₃⟩ := outer_le A F' caps sends fc (a := a) fun kS kD k => by
    refine (congrArg (Law.Calls _ · _) (Lifting.Prf.run_keyed cl F' A.shadow k)).mpr fun key _ => law_fix _ ?_
    show Law.Calls _ ((A.shadow k).serve cl.host (k, ⟨∅, none, [], [], [], [], false⟩) >>= fun r => cl.last r.1 r.2) _
    refine Law.calls_bind.2 (Law.spends_of_calls (law_serve ?_ (ha k) _) le_rfl fun _ _ _ => (Busy.closed' _ _).law)
    rintro (x | mv) s
    · exact .map (by cases x <;> first | trivial | exact .map (.call_zero rfl _))
    · exact .map ((Keys.drive ..).mono (by simp))
  have st (g) : Band.Starts W ((keyed (on g) F).run A.shadow) N := fun pk => by
    refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (on g) F A.shadow pk)).mpr ?_
    refine fun k => calls_gathered ((Band.Keyed.Lifted.simLayer enc mat H E).comp (Band.Keyed.Lifted.lateLayer H E (format mat) g N)) _ A.shadow pk ?_
    rw [Hop.run_comp, show (Band.Keyed.Lifted.simLayer enc mat H E).run A.shadow = _ from
      funext fun _ => Band.Keyed.Lifted.simLayer_run enc mat H E A.shadow, Band.Keyed.Lifted.late_run]
    exact Band.Keyed.Lifted.starts_banded enc mat H E g N A.shadow pk
  obtain ⟨hx, tell⟩ := Main.swap H E (on := on) (fun _ => F) (bandCode H E) (NG := NG) (e := 0) caps (fun g => (fr g).point)
    (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (le_add_of_nonneg_right le_rfl)
  have fs (g) := free_of A (L := on g) F caps (fr g).point S (inferInstanceAs (IsEmpty Empty))
  have es (g k) : Quantum.Same (Band.toStock W L ((keyed (on g) F).run A.shadow) k) (played (β' := Bytes × Sig) A (keyed (on g) F) S 0 k) := by
    exact Prog.Same.trans (.of_eq ((Band.Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)
  refine ⟨o₁.trans (add_le_add_right ((hidesBand enc mat H E A.shadow NG N a hp hT hr he (by unfold collisions collisionBound; positivity) (by positivity)
      (by positivity) (by unfold Lifted.chains chainBound; positivity) (meets_shadow A caps ha)).trans (rooted_mono p a (by positivity) ?_)) _), tell, o₂,
    fun g => ⟨(fs g).1, fun k => Engine.atMost_of (Band.asksOnce' _ L N _ (st g) k) (es g k)⟩, o₃⟩
  refine (sum_congr rfl fun g _ => ?_).trans_le (hx.trans ?_)
  · rw [← (Main.plays H E).2.2.1]; exact Prog.Same.pr (run_same _ ((fr g).same A.shadow)) _
  · simp only [(Main.plays H E).2.2.1, zero_add]
    refine add_le_add_left ((sum_le_sum fun g _ => (Band.unforgeable H E N L _ (st g) hL).1).trans_eq ?_) _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine congrArg (· + _) (sum_congr rfl fun g _ => ?_)
    exact Engine.euf_same (W.mldsa true Stock.key L 55) _ (es g)
end Gyre.Prf.Links.Main
