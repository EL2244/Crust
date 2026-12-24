import Gyre.Prf.Records.Statement.Links
import Gyre.Prf.Words.Main
import Gyre.Band.Records.Quantum.Stays
/-! # The exchange of the private oracles for keyed families, before the sums -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Prog Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup AtMost stockLayer mlweLayer lowLoss askOnline)
open Gyre.Keyed (Nil closed Digest Long)
open Gyre.Keyed.Typed.Lifted (played Frugal law_serve cca_same atMost_law)
open Gyre.Keyed.Typed.Lifted.Busy (closed')
open Gyre.Party.Bridge (suiteOf)
open Gyre.Prf.Links (Free)
open Gyre.Prf.Links.Main (run_same own_frugal free_of)
open Gyre.Band.Records.Lifted (bandLayer banded)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem serves : Serves := fun p π ideal B => by
  unfold chance
  refine congrArg _ ?_
  simp only [serviceCode, Code.run, bind_map_left]
  refine congrArg _ (funext fun z => ?_)
  rw [Lifting.Prf.serve_key (fun z => service p.C ideal ideal z), bind_map_left]
  rfl
/-- Two exchanges around the step from the real to the ideal service. -/
theorem outer_le [Inhabited π.sig.Sig] {I Q α : Type} {R : Q → Type} {o : Q → Bool} (A : Quantum.Attacker I Q R α)
    {cl : Layer I R α (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop}
    (F' : Family cl.V) {B q d h c M} (caps : A.Caps o 1 q d h) (sends : Sends o A.shadow M) (u : Frugal o B cl 1 c) {a : ℕ}
    (hk : ∀ kS kD k, Law.Calls (Typed.Lifted.keyed kS kD) ((Quantum.keyed cl F').run A.shadow k) ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * a)) :
    let term ideal := told Env.closed A cl F' (serviceCode p π ideal) (c * (M + 2) + h)
    chance p.C False (B A.shadow) ≤ serviceTerms A (Quantum.keyed cl F') + (term False - term True) + chance p.C True (B A.shadow) ∧
    (∀ ideal, (teller A cl (serviceCode p π ideal) (c * (M + 2) + h)).Caps (ownCalls _ _) 1 q d (c * (M + 2) + h)) ∧
    Outside A (Quantum.keyed cl F') q d a ∧
    ∀ ideal, chance p.C ideal (B A.shadow) = chance p.C ideal ((Quantum.keyed cl F').run A.shadow) + term ideal := by
  intro term
  have s (ideal) := ((Lift.keyed _ _ _ _ _ _ _ _ cl F').1 A o q d h 1 caps u.point).1 _ _ Env.closed (serviceCode p π ideal) _
    (own_frugal u _ (inferInstanceAs (IsEmpty Empty)) sends)
  simp only [Nat.one_mul] at s
  have e (ideal) : chance p.C ideal (B A.shadow) = chance p.C ideal ((Quantum.keyed cl F').run A.shadow) + term ideal := by
    rw [← serves, ← serves, ← (s ideal).2]; exact Prog.Same.pr (run_same _ (u.same A.shadow)) _
  have f (i) := free_of A F' caps u.point (forgerLayer (p := p) (π := π) i) (inferInstanceAs (IsEmpty Empty))
  have g (i l) := free_of A F' caps u.point (distinguisherLayer (p := p) (π := π) i l) (inferInstanceAs (IsEmpty Empty))
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n :=
    Law.calls_bind.2 (Law.spends_of_calls (closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨?_, fun i => (s i).1, ⟨fun i => ⟨(f i).1, fun k => atMost_law ?_ ((f i).2 k)⟩, fun i l => ⟨(g i l).1, fun x => atMost_law ?_ ((g i l).2 x)⟩⟩, e⟩
  rotate_left
  · rw [forger_run]
    refine lead _ fun z => (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (hk true false _) _) (by simp)
    exact .ite (closed' _ _) (.ite (.pure _ _) (.call_one _))
  · rw [distinguisher_run]
    refine lead _ fun z => lead _ fun y => Law.calls_map.2 ?_
    exact Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (hk false true _) _) (by simp)
  have v := provides p.N π p.C ((Quantum.keyed cl F').run A.shadow)
  rw [sum_congr rfl fun i _ => Engine.euf_same π.sig Env.closed fun k => by have := (f i).2 k; rwa [forger_run] at this,
    sum_congr rfl fun y _ => cca_same π.kem Env.closed fun x => by have := (g y.1 y.2).2 x; rwa [distinguisher_run] at this] at v
  rw [e False, e True, serviceTerms]
  linarith
theorem sends_of {A : Typed.Adversary p π} {a} (ha : ∀ k, Law.Calls Sum.isRight (A k) a) : Sends Sum.isLeft A a := by
  unfold Sends
  rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
theorem law_fix {α : Type} {kS kD : Bool} (g) {u : Prog (Service p.N π ⊕ Typed.In p π) (Two Service.Reply Typed.In.Out) α} {n}
    (h : Law.Calls (kc kS kD) u n) : Law.Calls (Typed.Lifted.keyed kS kD) (fixSide g u) n := by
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
        simp only [Prog.serve, Typed.Lifted.cached]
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

variable [Inhabited π.kem.EK] (enc : Typed.Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)
theorem parties_run (w NG N) (𝒜 : Typed.Adversary p π) : (parties enc mat H E w NG N).run 𝒜 = Typed.Givers.client enc mat (suiteOf w) H E NG N 𝒜 :=
  client_run enc mat H E (suiteOf w) NG N 𝒜
theorem parties_frugal (w NG N) :
    Frugal Sum.isLeft (Typed.Givers.client enc mat (suiteOf w) H E NG N) (parties (p := p) (π := π) enc mat H E w NG N) 1 (busy p) :=
  ⟨fun 𝒜 k => by rw [parties_run]; exact Prog.Same.refl _, client_point enc mat H E (suiteOf w) NG N, fun _ => trivial, fun x s hx => by
    rcases x with x | mv
    exacts [(hx rfl).elim, .map (marked_calls enc mat H E _ (busy_drive ..))], fun _ _ => closed' _ _⟩
theorem parties_keys (w NG N) (F' : Family (Typed.In.Out (p := p) (π := π))) (𝒜 : Typed.Adversary p π) {a} (ha : ∀ k, Law.Calls Sum.isRight (𝒜 k) a) (kS kD k) :
    Law.Calls (Typed.Lifted.keyed kS kD) ((Quantum.keyed (parties enc mat H E w NG N) F').run 𝒜 k) ((p.T * (kS.toNat + kD.toNat) + kS.toNat) * a) := by
  let cl := parties (p := p) (π := π) enc mat H E w NG N
  refine (congrArg (Law.Calls _ · _) (Lifting.Prf.run_keyed cl F' 𝒜 k)).mpr fun key _ => law_fix _ ?_
  show Law.Calls _ ((𝒜 k).serve cl.host (k, ⟨[], [], [], [], []⟩, False) >>= fun r => cl.last r.1 r.2) _
  refine Law.calls_bind.2 (Law.spends_of_calls (Tidy.served (I := fun s : Public p.N π × Typed.State p π × Prop => ∀ x ∈ s.2.1.procs, Tidy x) ?_ (ha k) _ (by simp))
    le_rfl fun _ _ _ => (closed' _ _).law)
  exact fun x s hs => (marked_keys enc mat H E kS kD _ s.1 x s.2 hs).imp .map fun h => Tidy.bind h fun _ h => h
theorem starts_keyed (Γ) {Z : Type} {R' : Empty ⊕ Z → Type} (ask : List Fq × Bytes → Prog (Empty ⊕ Z) R' (List (List Fq))) (g N : ℕ)
    (F : Family (Wide.Out (p := p) (π := π))) (𝒜 : Typed.Adversary p π) (pk) (h : (forgerOf enc mat H E Γ ask g N 𝒜 pk).Calls Sum.isRight N) :
    ((Quantum.keyed (onlineOf enc mat H E Γ ask g N) F).run 𝒜 pk).Calls Sum.isRight N := by
  refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (onlineOf enc mat H E Γ ask g N) F 𝒜 pk)).mpr ?_
  refine fun k => calls_gathered ((simOf enc mat H E Γ).comp (lateAny mat H E Γ ask g N)) _ 𝒜 pk ?_
  rw [Hop.run_comp, late_run]
  simp only [simOf_run]
  exact h
/-- The chance of the forger of key generation number `g` in the online game. -/
def below (w : Bool) (𝒜 : Typed.Adversary p π) (N g : ℕ) : ℝ := let W := World.plain H E
  match w with
  | false => W.Pr (Online.game W false (online enc mat H E g N 𝒜))
  | true => W.Pr (Band.game W false (banded enc mat H E g N 𝒜))
theorem below_nonneg (w) (𝒜 : Typed.Adversary p π) (N g) : 0 ≤ below enc mat H E w 𝒜 N g := by cases w <;> exact Env.pr_nonneg _ _
theorem regroup {NG : ℕ} {x y z : ℕ → ℝ} {c l : ℝ} (h : ∀ g, z g ≤ x g + l + y g + c) :
    ∑ g ∈ range NG, z g ≤ ∑ g ∈ range NG, (x g + y g) + NG * c + NG * l :=
  (sum_le_sum fun g _ => h g).trans_eq (by simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring)
theorem regroup' {NG N : ℕ} {x z : ℕ → ℝ} {c l : ℝ} (h : ∀ g, z g ≤ x g + l + c) :
    ∑ g ∈ range NG, z g ≤ ∑ g ∈ range NG, (x g + ∑ _τ ∈ range N, 0) + NG * c + NG * l :=
  regroup fun g => by rw [sum_const_zero, add_zero]; exact h g
attribute [local irreducible] Band.irregular Regularity.fine in
/-- One exchange in the online game of each key generation. -/
theorem inner_le (w full : Bool) (A : Rival p π) (F : Family (Wide.Out (p := p) (π := π))) (NG N L a q d h r : ℕ) (pre R) (hL : 6 ≤ L)
    (caps : A.Caps Sum.isLeft 1 q d h) (ha : ∀ k, Law.Calls Sum.isRight (A.shadow k) a) :
    ∑ g ∈ range NG, below enc mat H E w A.shadow N g ≤
      keyTerms enc mat H E w A F NG N L full pre R r + ∑ g ∈ range NG, gain enc mat H E w A F N (innerCalls p a h) g ∧
    Gaining enc mat H E w A N q d (innerCalls p a h) ∧ Inside enc mat H E w A F N L full pre R r q d := by
  have sends := sends_of ha
  let W := World.plain H E
  cases w
  · let on g := onlineLayer (p := p) (π := π) enc mat H E g N
    have fr (g) : Frugal Sum.isLeft (online enc mat H E g N) (on g) 5 (spent p) := online_frugal enc mat H E Engine.gyre askOnline g N
    have st (g) : Online.Starts W ((Quantum.keyed (on g) F).run A.shadow) N := fun pk => starts_keyed enc mat H E Engine.gyre askOnline g N F A.shadow pk
      ((closed' _ 0).bind_le (fun _ => Records.Late.Load.starts _ H E _ N g pk) (by omega))
    obtain ⟨hx, tell⟩ := Main.swap H E (on := on) (fun _ => F) (onlineCode H E) (NG := NG) (e := 0) caps (fun g => (fr g).point)
      (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (le_add_of_nonneg_right le_rfl)
    have u (first g) := Words.Main.high (L := L) (N := N) A (on := on g) F caps (fr g).point (stockLayer H E L) (Online.toStock W L)
      (Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty)) (Online.asksOnce' _ L N _ (st g)) first pre R r
    have fs (g) := free_of A (L := on g) F caps (fr g).point (stockLayer H E L pure) (inferInstanceAs (IsEmpty Empty))
    have fm (g τ) := free_of A (L := on g) F caps (fr g).point (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty))
    refine ⟨(sum_congr rfl fun g _ => ?_).trans_le (hx.trans ?_), tell, fun g => ⟨(u full g).2.1, fun τ => (fm g τ).1, (u full g).2.2⟩⟩
    · show W.Pr _ = _
      rw [← (Main.plays H E).1]; exact Prog.Same.pr (run_same _ ((fr g).same A.shadow)) _
    · simp only [(Main.plays H E).1, zero_add]
      refine add_le_add_left ?_ _
      have one (g) := (Online.unforgeable H E N L _ (st g) hL).1.trans (add_le_add_left (add_le_add
        ((Engine.euf_same (W.mldsa true Stock.key L 55) _ fun k =>
          Prog.Same.trans (.of_eq ((Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)).trans_le (u full g).1)
        (sum_congr rfl fun τ _ => Engine.mlwe_same _ _ fun x y =>
          Prog.Same.trans (.of_eq (Engine.run_mlwe H E L false τ _ (x, y)).symm) ((fm g τ).2 (x, y))).le) _)
      exact regroup one
  · let on g := bandLayer (p := p) (π := π) enc mat H E g N
    have fr (g) : Frugal Sum.isLeft (banded enc mat H E g N) (on g) 5 (spent p) := online_frugal enc mat H E Band.Engine.band Band.Engine.ask g N
    have st (g) : Band.Starts W ((Quantum.keyed (on g) F).run A.shadow) N := fun pk =>
      starts_keyed enc mat H E Band.Engine.band Band.Engine.ask g N F A.shadow pk (Band.Records.Lifted.starts_banded enc mat H E g N A.shadow pk)
    obtain ⟨hx, tell⟩ := Main.swap H E (on := on) (fun _ => F) (bandCode H E) (NG := NG) (e := 0) caps (fun g => (fr g).point)
      (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (le_add_of_nonneg_right le_rfl)
    have u (first g) := Words.Main.high (L := L) (N := N) A (on := on g) F caps (fr g).point (Band.Engine.stockLayer H E L) (Band.toStock W L)
      (Band.Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty)) (Band.asksOnce' _ L N _ (st g)) first pre R r
    have fs (g) := free_of A (L := on g) F caps (fr g).point (Band.Engine.stockLayer H E L pure) (inferInstanceAs (IsEmpty Empty))
    refine ⟨(sum_congr rfl fun g _ => ?_).trans_le (hx.trans ?_), tell, fun g => (u full g).2⟩
    · show W.Pr _ = _
      rw [← (Main.plays H E).2.2.1]; exact Prog.Same.pr (run_same _ ((fr g).same A.shadow)) _
    · simp only [(Main.plays H E).2.2.1, zero_add]
      refine add_le_add_left ?_ _
      have one (g) := (Band.unforgeable H E N L _ (st g) hL).1.trans (add_le_add_left
        ((Engine.euf_same (W.mldsa true Stock.key L 55) _ fun k =>
          Prog.Same.trans (.of_eq ((Band.Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)).trans_le (u full g).1) _)
      exact regroup' one
end Gyre.Prf.Records
