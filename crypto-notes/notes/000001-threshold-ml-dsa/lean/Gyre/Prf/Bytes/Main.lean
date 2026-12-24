import Gyre.Prf.Bytes.Statement
import Gyre.Prf.Links.Main
import Gyre.Party.Quantum.Main
/-! # The party on bytes against quantum queries, with PRFs: the theorem -/
noncomputable section
namespace Gyre.Prf.Bytes.Main
open Common Classical Finset Quantum Prog Gyre.Party Gyre.Party.Bridge Gyre.Party.Lifted Quantum.Lifting.Prf
open Gyre.Engine (Setup)
open Gyre.Keyed (Public chance)
open Gyre.Prf.Links (serviceCode outer)
open scoped BigOperators

section
variable {I Q α J G β K H γ Z Z' : Type} {R : Q → Type} {RG : G → Type} {RH : H → Type} {W : Z → Type} {W' : Z' → Type}
theorem fix_right (g : (z : Z ⊕ Z') → Two W W' z) (u : Prog (G ⊕ Z') (Two RG W') α) :
    fixSide g (right u) = fixSide (fun z => g (.inr z)) u := by
  induction u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem fix_under (L' : Layer J RG β K RH γ) (g : (z : Z ⊕ L'.Z) → Two W L'.V z) (u : Prog (G ⊕ Z) (Two RG W) α) (s : L'.σ) :
    fixSide g (u.serve (L'.inner W) s) = (fixSide (fun z => g (.inl z)) u).serve (fun x s => fixSide (fun z => g (.inr z)) (L'.host x s)) s := by
  induction u generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x f ih =>
    rcases x with x | z
    · exact (fix_bind _ (L'.inner W (.inl x) s) _).trans (congrArg₂ Prog.bind (fix_right g (L'.host x s)) (funext fun r => ih r.1 r.2))
    · exact ih _ s
theorem fix_joint (L : Layer I R α J RG β) (L' : Layer J RG β K RH γ) (g : (z : L.Z ⊕ L'.Z) → Two L.V L'.V z) (P : I → Prog Q R α) (i : K) :
    fixSide g (bare (L.comp L') P i) =
      fixSide (fun z => g (.inr z)) (bare L' (fun j => fixSide (fun z => g (.inl z)) (bare L P j)) i) := by
  refine (congrArg (fixSide g) (bare_comp L L' P i)).trans ((fix_bind _ _ _).trans (.trans ?_ (fix_bind _ _ _).symm))
  refine congrArg₂ Prog.bind (fix_right g _) (funext fun y => (fix_bind _ _ _).trans (.trans ?_ (fix_bind _ _ _).symm))
  exact congrArg₂ Prog.bind ((fix_under L' g _ _).trans (fix_serve _ _ _ _).symm) (funext fun r => fix_right g _)
theorem fix_via (g : (z : Z) → W z) (u : Prog (G ⊕ Z) (Two RG W) α) :
    fixSide g u = u.via fun | .inl y => call y | .inr y => pure (g y) := by
  induction u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem layer_same (L : Layer I R α J RG β) {P P' : I → Prog Q R α} (e : ∀ i, Quantum.Same (P i) (P' i)) (j) : (L.run P j).Same (L.run P' j) :=
  Same.aside L.ν (Prog.Same.right _ fun _ => Prog.Same.left (Prog.Same.serve (e _) _ _) _)
theorem layer_draw {κ : Type} (L : Layer I R α J RG β) (ω : PMF κ) (P : κ → I → Prog Q R α) (j) :
    (L.run (fun i => sample ω >>= fun k => P k i) j).Same (sample ω >>= fun k => L.run (P k) j) :=
  Same.aside L.ν (run_draw ω ⟨L.σ, L.first, L.host, L.last⟩ P j)
theorem mine_of_own {L : Layer I R α J RG β} {o c} (hl : ∀ a s, Law.Calls c (L.last a s) 0) {u : Prog Q R α} {s n}
    (h : Law.Own o c L.host u s n) : L.Mine o c u s n := by
  induction u generalizing s n with
  | ret a => exact Law.calls_mono (hl a s) (Nat.zero_le _)
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r ((if_pos hx).mp h r)
    · exact (if_neg hx).mpr (Law.Spends.imp ((if_neg hx).mp h) fun r m => ih r.1)
theorem quiet {c : H ⊕ Z ⊕ Empty → Bool} (hc : ∀ x, c (.inl x) = false) (u : Prog H RH α) :
    (right (V₀ := W) (u.via fun a => call (R := Two RH fun _ : Empty => Unit) (.inl a))).Calls c 0 := by
  induction u with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨by rw [hc]; rfl, fun r => by rw [hc]; exact ih r⟩
theorem pr_mean {κ : Type} [Fintype κ] [Nonempty κ] (P : κ → Prog Empty (fun _ => Unit) Prop) :
    Env.closed.Pr (sample (unif κ) >>= P) = 𝔼 k, Env.closed.Pr (P k) := by
  rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply]
  exact toReal_mean_unif (fun k => Env.closed.law (P k) True) fun _ => PMF.apply_ne_top _ _
end
variable {p : Setup} {κ : Fixed} {H : Bytes → Out} {E : Rho → Mat} {wide : Bool} {Ends : Rho → Prop}
theorem serves {π} (ideal B) : Env.closed.Pr ((serviceCode p π ideal).run B ()) = chance p.C ideal B := Links.Main.serves p π ideal B
theorem of_calls {Q α : Type} {R : Q → Type} {c : Q → Bool} {u : Prog Q R α} {n} (h : u.Calls c n) :
    Costs (fun x => (c x).toNat) u n fun _ => True := by
  induction u generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem fix_translating (g : Table) (𝒜 : Adversary) (k) :
    fixSide g (bare (translating (p := p) κ H E wide Ends) 𝒜 k) = translatorOn κ wide H E Ends g 𝒜 k := by
  rw [code_run]
  refine (fix_bind _ _ _).trans ((fix_bind _ _ _).trans (congrArg₂ Prog.bind ((fix_serve _ _ _ _).trans ?_) rfl))
  refine congrArg (fun h => Prog.serve h _ _) (funext fun x => funext fun s => ?_)
  exact (fix_map _ _ _).trans (congrArg _ ((fix_via g _).trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))))
theorem parties_run (NG N) (𝒯) : (parties (p := p) κ H E wide NG N).run 𝒯 = Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N 𝒯 := by
  cases wide
  exacts [Keyed.Typed.Lifted.client_run enc (mat E) H E NG N 𝒯, Band.Keyed.Lifted.client_run enc (mat E) H E NG N 𝒯]
theorem parties_point (NG N) : Law.Pointwise Sum.isLeft (ownCalls _ _) 1 (parties (p := p) κ H E wide NG N).host := by
  cases wide
  exacts [Keyed.Typed.Lifted.client_point enc (mat E) H E NG N, Band.Keyed.Lifted.client_point enc (mat E) H E NG N]
theorem translating_point : Law.Pointwise isHash (Sum.elim Sum.isLeft fun _ => true) 2 (translating (p := p) κ H E wide Ends).host := by
  intro x s hx
  cases x
  case hash y =>
    obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (wide := wide) y s.2
    refine ⟨call (R := Inner p κ) (.inr y) >>= fun r => (f r).via fun x => call (R := Inner p κ) (.inl x), ⟨rfl, two_pos, fun r => ?_⟩, ?_⟩
    · show Law.Plain _ ((f r).via _) 1
      rcases a r with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
      exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
    · show _ <$> hashB κ wide (y.1, y.2.1) s.2 = _
      rw [e, Functor.map_map]; rfl
  all_goals cases hx
theorem joint_own (ok : p.Ok) (NG N) {𝒜 : Adversary} {a b G} (hs : ∀ k, Lifted.Sends (𝒜 k) a b G) :
    (((translating (p := p) κ H E wide Ends).comp (parties κ H E wide NG N)).comp (serviceCode p _ False).layer).Own isHash (ownCalls _ _) 𝒜
      (2 * own p a b) := by
  have N1 : 1 ≤ p.N := by have := ok.2.1; have := ok.2.2.1; omega
  letI : Width := ⟨wide⟩
  let T := translating (p := p) κ H E wide Ends; let C := parties (p := p) κ H E wide NG N; let S := (serviceCode p (prims κ) False).layer
  have below (y) (t : S.σ) : Costs (fun x => (ownCalls _ _ x).toNat) (S.inner (T.comp C).V y t) (Sum.isRight y).toNat fun _ => True := by
    rcases y with y | y
    exacts [of_calls (quiet (fun _ => rfl) _), ⟨le_rfl, fun _ => trivial⟩]
  have lift {γ : Type} {u : Prog _ (Two (Keyed.Service.Reply (n := p.N) (π := prims κ)) C.V) γ} {n} (h : u.Calls Sum.isRight n) : (right (V₀ := T.V) u).Calls Sum.isRight n := by
    induction u generalizing n with
    | ret => trivial
    | draw l k ih => exact fun b => ih b (h b)
    | ask y k ih => rcases y with y | y <;> exact ⟨h.1, fun v => ih v (h.2 v)⟩
  have mine (k s) (hs' : Good s.1.1.2) : ((T.comp C).comp S).Mine isHash (ownCalls _ _) (𝒜 k) s (2 * own p a b) := by
    refine mine_of_own (fun x s => ?_) (own_sends (I := fun s : ((T.comp C).comp S).σ => Good s.1.1.2) (cH := 2) (cD := unitCost (wAll p κ))
      (cO := moveCost (wAll p κ)) (fun x u hx hu => ?_) (𝒜 k) a b _ s hs' (hs k) ?_)
    · refine Prog.Calls.law (Prog.Calls.bind_le (a := 1 * 0) (b := 0) (Prog.Calls.serve (fun y t => ?_) (lift (Keyed.Typed.Lifted.Busy.closed' _ 0)) _)
        (fun _ => trivial) le_rfl)
      rcases y with y | y
      exacts [quiet (fun _ => rfl) _, ⟨le_rfl, fun _ => trivial⟩]
    · have sc : Costs (wAll p κ).w (answerQ κ wide H E Ends u.1.1.1 x u.1.1.2) (weigh 2 (unitCost (wAll p κ)) (moveCost (wAll p κ)) x) fun r => Good r.2 := by
        rw [answerQ_move hx]; exact sc_answerM (W := wAll p κ) κ wide H E Ends u.1.1.1 x u.1.1.2 hu
      refine costs_map (costs_serve (w := fun x => (Sum.isRight x).toNat) (φ := fun r : x.Reply × (T.comp C).σ => Good r.2.1.2) below
        (costs_map (costs_serve (w := (wAll p κ).w) (φ := fun r : x.Reply × T.σ => Good r.2.2) (fun y s => ?_) (costs_map sc) _)) _)
      rcases y with y | y
      exacts [of_calls (lift (.map (Keyed.Typed.asks_answer _ _ _ _ _ s.1 y s.2))), ⟨le_rfl, fun _ => trivial⟩]
    · unfold own callsOf
      have a₁ : unitCost (wAll p κ) ≤ 2 * (256 * (p.N + 2) ^ 2) := by simp only [unitCost, frameCost, wAll, wServed]; nlinarith
      have a₂ : moveCost (wAll p κ) ≤ 2 * (256 * (p.N + 2) ^ 2) := by simp only [moveCost, wAll, wServed]; nlinarith
      nlinarith [Nat.mul_le_mul_right b a₁, Nat.mul_le_mul_right a a₂]
  intro _
  exact Law.spends_bind.2 (Law.spends_of_calls (quiet (fun _ => rfl) _).law (Nat.zero_le _) fun y m l =>
    Hop.Pass.mine_mono (mine _ _ good_empty) l)

section
variable {J G β : Type} {RG : G → Type} (C : Layer (Public p.N (prims κ)) (Replies p κ) (Keyed.Digest × Bytes × Sig) J RG β)
  (S : Code J RG β Unit (fun _ : Empty => Unit) Prop)
theorem drawn_first (𝒜 : Adversary) : Env.closed.Pr (S.run (((translating (p := p) κ H E wide Ends).comp C).run 𝒜) ()) =
    𝔼 g, Env.closed.Pr (S.run (C.run (translatorOn κ wide H E Ends g 𝒜)) ()) := by
  rw [← pr_mean]
  refine Prog.Same.pr (Prog.Same.trans (Links.Main.run_same S fun k => ?_)
    (run_draw (unif Table) S (fun g => C.run (translatorOn κ wide H E Ends g 𝒜)) ())) _
  refine Prog.Same.trans (.of_eq (Hop.run_comp ..))
    (Prog.Same.trans (layer_same C (fun x => ?_) k) (layer_draw C (unif Table) (fun g => translatorOn κ wide H E Ends g 𝒜) k))
  exact Prog.Same.trans (Prog.Same.symm (same_whole (i := _) (V := fun x : Label × Input => x.1.Out) (bare (translating κ H E wide Ends) 𝒜 x)))
    (Prog.Same.right (sample (unif Table)) fun g => .of_eq (fix_translating g 𝒜 x))
theorem keyed_first {K : Type} [Fintype K] [Nonempty K] (f : K → Table) (F' : Family C.V) (𝒜 : Adversary)
    (B : K → Keyed.Typed.Adversary p (prims κ))
    (e : ∀ k y, Quantum.Same (translatorOn κ wide H E Ends (f k) 𝒜 y) (B k y)) :
    Env.closed.Pr (S.run ((keyed ((translating (p := p) κ H E wide Ends).comp C) (both f F')).run 𝒜) ()) =
      𝔼 k, Env.closed.Pr (S.run ((keyed C F').run (B k)) ()) := by
  rw [← pr_mean]
  refine Prog.Same.pr (Prog.Same.trans (Links.Main.run_same S fun x => ?_) (run_draw (unif K) S (fun k => (keyed C F').run (B k)) ())) _
  refine Prog.Same.trans (.of_eq (run_keyed ((translating (p := p) κ H E wide Ends).comp C) (both f F') 𝒜 x))
    (Prog.Same.trans (Prog.Same.sample_bind _ _ _) (Prog.Same.right _ fun k => ?_))
  refine Prog.Same.trans (Prog.Same.sample_map _ _ _) (Prog.Same.trans ?_ (layer_same (keyed C F') (e k) x))
  refine .of_eq (.trans (congrArg _ (funext fun k' => (fix_joint _ C _ 𝒜 x).trans ?_)) (run_keyed C F' _ x).symm)
  exact congrArg (fun P => fixSide (F'.value k') (bare C P x)) (funext fun y => fix_translating (f k) 𝒜 y)
end
open Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted Gyre.Prf.Links.Main in
theorem keyPart_nonneg {p : Setup} (κ H E wide) (A : Attacker (Keyed.Public p.N (prims κ)) (Calls p κ) (Replies p κ) (Keyed.Digest × Bytes × Sig)) (F)
    (NG N L a q d h : ℕ) (hL : 6 ≤ L) (caps : A.Caps Sum.isLeft 1 q d h) (ha : ∀ k, Law.Calls Sum.isRight (A.shadow k) a) :
    0 ≤ keyPart κ H E wide A F NG N L a h := by
  have sends := sends_of ha
  let W := World.plain H E
  cases wide
  · let on g := onlineLayer (p := p) (π := prims κ) Bridge.enc (Bridge.mat E) H E g N; let S := Engine.stockLayer H E L pure
    have fr (g) := online_frugal (p := p) (π := prims κ) Bridge.enc (Bridge.mat E) H E g N
    have st (g) : Online.Starts W ((Quantum.keyed (on g) F).run A.shadow) N := fun pk => by
      refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (on g) F A.shadow pk)).mpr ?_
      refine fun k => calls_gathered ((simLayer Bridge.enc (Bridge.mat E) H E).comp (lateLayer H E (format (Bridge.mat E)) g N)) _ A.shadow pk ?_
      rw [Hop.run_comp, show (simLayer Bridge.enc (Bridge.mat E) H E).run A.shadow = _ from funext fun _ => simLayer_run _ _ H E A.shadow, late_run]
      exact Late.Chain.starts _ H E _ N g pk
    obtain ⟨hx, -⟩ := Gyre.Prf.Main.swap H E (on := on) (fun _ => F) (onlineCode H E) (NG := NG) (e := 0) (x := 0) caps (fun g => (fr g).point)
      (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (by rw [add_zero]; exact sum_nonneg fun g _ => Env.pr_nonneg _ _)
    have fs (g) := free_of A (L := on g) F caps (fr g).point S (inferInstanceAs (IsEmpty Empty))
    have es (g k) : Quantum.Same (Online.toStock W L ((Quantum.keyed (on g) F).run A.shadow) k) (played (β' := Bytes × Sig) A (Quantum.keyed (on g) F) S 0 k) :=
      Prog.Same.trans (.of_eq ((Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)
    have fm (g τ) := free_of A (L := on g) F caps (fr g).point (Engine.mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty))
    refine hx.trans ?_
    simp only [(Gyre.Prf.Main.plays H E).1, zero_add]
    refine add_le_add_left ((sum_le_sum fun g _ => (Online.unforgeable H E N L _ (st g) hL).1).trans_eq ?_) _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine congrArg (· + _) (sum_congr rfl fun g _ => ?_)
    exact congrArg₂ (· + ·) (Engine.euf_same (W.mldsa true Stock.key L 55) _ (es g)) (sum_congr rfl fun τ _ =>
      Engine.mlwe_same _ _ fun x y => Prog.Same.trans (.of_eq (Engine.run_mlwe H E L false τ _ (x, y)).symm) ((fm g τ).2 (x, y)))
  · let on g := Band.Keyed.Lifted.bandLayer (p := p) (π := prims κ) Bridge.enc (Bridge.mat E) H E g N; let S := Band.Engine.stockLayer H E L pure
    have fr (g) := Band.Keyed.Lifted.band_frugal (p := p) (π := prims κ) Bridge.enc (Bridge.mat E) H E g N
    have st (g) : Band.Starts W ((Quantum.keyed (on g) F).run A.shadow) N := fun pk => by
      refine (congrArg (Prog.Calls _ · N) (Lifting.Prf.run_keyed (on g) F A.shadow pk)).mpr ?_
      refine fun k => calls_gathered ((Band.Keyed.Lifted.simLayer Bridge.enc (Bridge.mat E) H E).comp
        (Band.Keyed.Lifted.lateLayer H E (format (Bridge.mat E)) g N)) _ A.shadow pk ?_
      rw [Hop.run_comp, show (Band.Keyed.Lifted.simLayer Bridge.enc (Bridge.mat E) H E).run A.shadow = _ from
        funext fun _ => Band.Keyed.Lifted.simLayer_run _ _ H E A.shadow, Band.Keyed.Lifted.late_run]
      exact Band.Keyed.Lifted.starts_banded _ _ H E g N A.shadow pk
    obtain ⟨hx, -⟩ := Gyre.Prf.Main.swap H E (on := on) (fun _ => F) (bandCode H E) (NG := NG) (e := 0) (x := 0) caps (fun g => (fr g).point)
      (fun g => own_frugal (fr g) _ (inferInstanceAs (IsEmpty Empty)) sends) (by rw [add_zero]; exact sum_nonneg fun g _ => Env.pr_nonneg _ _)
    have fs (g) := free_of A (L := on g) F caps (fr g).point S (inferInstanceAs (IsEmpty Empty))
    have es (g k) : Quantum.Same (Band.toStock W L ((Quantum.keyed (on g) F).run A.shadow) k) (played (β' := Bytes × Sig) A (Quantum.keyed (on g) F) S 0 k) :=
      Prog.Same.trans (.of_eq ((Band.Engine.run_stock H E L pure _ k).trans (pure_bind ..)).symm) ((fs g).2 k)
    refine hx.trans ?_
    simp only [(Gyre.Prf.Main.plays H E).2.2.1, zero_add]
    refine add_le_add_left ((sum_le_sum fun g _ => (Band.unforgeable H E N L _ (st g) hL).1).trans_eq ?_) _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact congrArg (· + _) (sum_congr rfl fun g _ => Engine.euf_same (W.mldsa true Stock.key L 55) _ (es g))
theorem sized : Sized := by
  intro p κ win P k a b G q d h hN hT hf hr hp hq hd hh ha hG hb hk w
  have mv : movesOf p a G ≤ 2 ^ 64 := by unfold movesOf; rw [hN]; omega
  have ow : own p a b ≤ 2 ^ 95 := by unfold own callsOf; rw [hN]; omega
  have r := (Keyed.Typed.Lifted.Main.sizes p (prims κ) q d (own p a b + h) _ hN hT hf hr hp hq hd (by omega) mv).2 k hk
  have hh' : h ≤ 2 ^ 96 := by omega
  have c := collided_le (p := p) (q' := q) (d := d) (h := h) (a := a) (F := b) (G := G) hN (by exact_mod_cast hq) (by exact_mod_cast hd)
    (by exact_mod_cast hh') (by exact_mod_cast mv) (by exact_mod_cast ow)
  obtain ⟨y₁, y₂⟩ := seeds_le (p := p) (q' := q) (d := d) (h := h) (a := a) hN (by exact_mod_cast hq) (by exact_mod_cast hd)
    (by exact_mod_cast hh') (by exact_mod_cast ha)
  exact total hk r (by linarith) (by positivity) y₁ w
theorem unforgeable : Unforgeable := by
  intro wide p κ H E Ends A K _ _ f F F' NG N L a b G q d h ⟨ok, cd, hT, hr, sz, ha, hL⟩ caps hs a' h' B J n
  let μ := Drawn.masses p a
  have st (k) := Lifted.Main.staysQuantum wide p κ H E Ends A a b G q d h (f k) (0, [], Classical.arbitrary Sig) ok caps hs
  obtain ⟨tell, ex⟩ := ((Lift.keyed _ _ _ _ _ _ _ _ J (both f F')).1 A isHash q d h 2 caps
    (Keyed.Typed.Lifted.pointwise_comp _ _ translating_point (parties_point NG N))).1 _ _ Env.closed (serviceCode p _ False) _ (joint_own ok NG N hs)
  refine ⟨?_, tell, fun k => ⟨(st k).1, fun x => ((st k).2 x).2, ?_⟩⟩
  swap
  · cases wide
    · have := (Links.Main.short p _ enc (mat E) H E (B k) F F' NG N L a' q d h' ok hT hr enc_injective hL (st k).1 fun x => ((st k).2 x).2).2
      exact ⟨this.2.2.2, this.1, this.2.2.1⟩
    · have := (Links.Main.wide p _ enc (mat E) H E (B k) F F' NG N L a' q d h' ok hT hr enc_injective hL (st k).1 fun x => ((st k).2 x).2).2
      exact ⟨this.2.2.2, this.1, this.2.2.1⟩
  let C := parties (p := p) κ H E wide NG N; let S := serviceCode p (prims κ) False
  have left := drawn_first (p := p) (κ := κ) (H := H) (E := E) (wide := wide) (Ends := Ends) C S A.shadow
  have right := keyed_first (p := p) (κ := κ) (H := H) (E := E) (wide := wide) (Ends := Ends) C S f F' A.shadow (fun k => (B k).shadow) fun k y => ((st k).2 y).1
  simp only [S, C, serves, parties_run] at left
  simp only [S, serves] at right
  have each (k) : chance p.C False ((keyed C F').run (B k).shadow) ≤ linkPart κ H E wide (B k) F' NG N a' h' + Keyed.Typed.Lifted.rooted p a'
      (Keyed.Typed.Lifted.collisions p q d h' a') (2 * √(d * q / 2 ^ 256)) (h' / 2 ^ 256) (Keyed.Typed.Lifted.chains p (prims κ) q d h' a')
      (keyPart κ H E wide (B k) F NG N L a' h') := by
    have fc : Keyed.Typed.Lifted.Frugal Sum.isLeft C.run C 1 (Keyed.Typed.Lifted.busy p) :=
      ⟨fun _ _ => Prog.Same.refl _, parties_point NG N, fun _ => trivial, fun x s hx => by
        rcases x with x | mv
        exacts [(hx rfl).elim, .map (Keyed.Typed.Lifted.busy_drive ..)], fun _ _ => Keyed.Typed.Lifted.Busy.closed' _ _⟩
    have e := (((Lift.keyed _ _ _ _ _ _ _ _ C F').1 (B k) Sum.isLeft q d h' 1 (st k).1 fc.point).1 _ _ Env.closed S _
      (Links.Main.own_frugal fc _ (inferInstanceAs (IsEmpty Empty)) (Links.Main.sends_of fun x => ((st k).2 x).2))).2
    rw [serves, serves, parties_run, Nat.one_mul] at e
    cases wide
    · have := (Links.Main.short p _ enc (mat E) H E (B k) F F' NG N L a' q d h' ok hT hr enc_injective hL (st k).1 fun x => ((st k).2 x).2).1
      exact ((eq_sub_of_add_eq e.symm).trans_le (sub_le_sub_right this _)).trans_eq (add_sub_right_comm ..)
    · have := (Links.Main.wide p _ enc (mat E) H E (B k) F F' NG N L a' q d h' ok hT hr enc_injective hL (st k).1 fun x => ((st k).2 x).2).1
      exact ((eq_sub_of_add_eq e.symm).trans_le (sub_le_sub_right this _)).trans_eq (add_sub_right_comm ..)
  have zμ := masses_nonneg p a
  have cB (k) : (⟨A.S, A.start, fun _ => A.tree k⟩ : Attacker Unit _ _ _).Caps isHash 1 q d h := ⟨caps.1, fun _ => caps.2 k⟩
  have hide (k n) (ν : ℝ) := allClaims.2.2.1.1 _ _ _ _ _ 1 q d h (cB k) 1 n ν
  simp only [Nat.cast_one, one_mul] at hide
  have zero (k i) := hide k 0 (μ i)
  simp only [Nat.cast_zero, zero_add] at zero
  have s₁ := Lifted.Main.seedsBy p κ H E Ends wide NG N A.shadow a (fun i => 2 * √(d * q * μ i)) (fun i => h * μ i) ok.1 ha
    (fun i => ⟨by positivity, mul_nonneg (Nat.cast_nonneg _) (zμ i)⟩) fun k => ⟨(hs k).calls, zero k 0, zero k 1, zero k 2⟩
  have s₂ := Lifted.Main.translatesBy wide p κ H E Ends A.shadow NG N a b G (collided p q d h a b G) _ _ _ ok cd sz
    (by unfold collided collisionBound; positivity) fun k => ⟨hs k, by
      have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ _ _ 1 q d h (cB k) 2 (2 * Keyed.Typed.Lifted.busy p * a' + 2 * own p a b) (1 / 2 ^ 512) (by positivity)
      simp only [collided]; norm_num at this ⊢; exact this, hide k (own p a b) (1 / 2 ^ 256),
      allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ ⟨A.S, A.start, fun _ => A.tree k⟩ isHash (fun _ => true) q d h (Keyed.Typed.Lifted.sizes p (prims κ))
        (Keyed.Typed.Lifted.chained p (prims κ) * a' + own p a b) (Keyed.Typed.Lifted.parted p * a' + own p a b) (Late.share p)
        ⟨caps.1, fun _ => Keyed.Typed.Lifted.fewer ((caps.2 k).mono (fun f u => ⟨⟨1, u⟩, Keyed.Typed.Lifted.calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
          (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (Keyed.Typed.Lifted.share_nonneg p) fun _ _ => le_rfl⟩
  have m := expect_le_expect (s := univ) fun k _ => each k
  have m₂ := rooted_mean p a' (e₁ := Keyed.Typed.Lifted.collisions p q d h' a') (x := 2 * √(d * q / 2 ^ 256)) (e₂ := h' / 2 ^ 256)
    (e₃ := Keyed.Typed.Lifted.chains p (prims κ) q d h' a') _
    (fun k => keyPart_nonneg κ H E wide (B k) F NG N L a' q d h' hL (st k).1 fun x => ((st k).2 x).2) (by positivity) (by positivity)
    (by unfold Keyed.Typed.Lifted.chains chainBound; positivity)
  rw [expect_add_distrib] at m
  rw [serves, serves] at ex
  have ex := left.symm.trans (ex.trans (congrArg (· + _) right))
  rw [ex] at s₂
  exact s₁.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)
end Gyre.Prf.Bytes.Main
