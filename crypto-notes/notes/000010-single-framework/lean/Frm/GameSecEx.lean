import Frm.GameSecInst
namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Ev Frm.Std Lean.Grind Unif Arith
open Frm.Mod (smul)
variable {Pt Rw Pb In HX HY K Out M G Pr X : Type}

/-- Left-or-right encryption under the public key. The challenge ciphertext must not be decrypted (IND-CCA). -/
def cca (pub : K → Pb) (enc : Pb → M → Prog HX HY In) : Sec K In (M × M) In HX HY :=
  ⟨fun k b q => enc (pub k) (if b then q.2 else q.1), fun _ y m => m = y⟩
/-- No ciphertext may be decrypted (IND-CPA). -/
def cpa (pub : K → Pb) (enc : Pb → M → Prog HX HY In) : Sec K In (M × M) In HX HY := ⟨(cca pub enc).chal, fun _ _ _ => True⟩
/-- The value at q or a value from U. The input q must not be evaluated. -/
def prf (F : Alg K Pb In Out HX HY) (U : Dist Out) : Sec K In In Out HX HY :=
  ⟨fun k b q => if b then F.eval k q else .coin U .ret, fun q _ m => m = q⟩

section
variable [CommRing K] [Mod K G]
/-- ElGamal encryption with r uniform on u, and a proof from pf. -/
def egEnc (u : List K) (g : G) (pf : G → K → G → Prog HX HY Pr) (p μ : G) : Prog HX HY (G × G × Pr) :=
  .coin (unif u) fun r => (pf p r μ).map fun π => (smul r g, μ + smul r p, π)
variable (once : Bool) (P : Pol Pt) (S : Lss.Par Pt Rw K) (Qs : List Pt → Prop) (hc : ∀ i, S.com i = 0) (hS : S.Hides P.cor)
  (hQ : S.Quorum P.cor Qs) {u : List K} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (mk : List Pt → G) (gen : Dist K) (g : G)
include hc hS hQ hn hm
/-- **Threshold ElGamal decryption with a test of validity** keeps IND-CCA and IND-CPA security of the single-party scheme. -/
theorem elgamal_secret (Nm : Type) (valid : G → G × G × Pr → HP HX HY Bool) (pf : G → K → G → Prog HX HY Pr)
    (hp : ∀ p r μ, Tot any anyA (pf p r μ) fun _ => True) {uY : List HY} (hY : uY ≠ []) (Z)
    (hZ : Z = cca (smul · g) (egEnc u g pf) ∨ Z = cpa (smul · g) (egEnc u g pf)) {T} (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let E := elgamal gen g valid
    let R := dealtEval Nm E once P uY S Qs u mk
    let B := Z.toSingle P once (((dealtSim Nm E once P S Qs u mk).right _ _).absorb T)
    Z.real P once gen R T b - Z.real P once gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' :=
  dealt_secret (elgamal gen g valid) Z (fun k b q => by
    rcases hZ with rfl | rfl <;> exact ⟨mass_unif (List.ne_nil_of_mem (hm 0)), fun r _ => (hp _ r _).map fun _ _ => trivial⟩)
    once P hY S Qs hc hS hQ hn hm mk t b b'
/-- **The threshold PRF x · H(m)** is as pseudorandom as the single-party function. -/
theorem prf_secret (Nm : Type) (enc : G → In → HX) {uY : List G} (hY : uY ≠ []) {T} (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let E := bls gen g enc
    let Z := prf E.alg ((unif uY).map some)
    let R := dealtEval Nm E once P uY S Qs u mk
    let B := Z.toSingle P once (((dealtSim Nm E once P S Qs u mk).right _ _).absorb T)
    Z.real P once gen R T b - Z.real P once gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' :=
  dealt_secret (bls gen g enc) _ (fun k b q => by
    cases b
    · exact ⟨(Unif.map_mass _ _).trans (mass_unif hY), fun _ _ => trivial⟩
    · exact (tot_hp _).map fun _ _ => trivial) once P hY S Qs hc hS hQ hn hm mk t b b'
end

variable [FinT X] [Nonempty X]
/-- A uniform key, of which the public key and the outputs show nothing. -/
noncomputable def blind (X In HX HY : Type) [FinT X] : Alg X Unit In Unit HX HY := ⟨unifT X, fun _ => (), fun _ _ => .ret ()⟩
/-- The key or a uniform value. -/
noncomputable def keyGame (X In HX HY : Type) [FinT X] : Sec X In Unit X HX HY :=
  ⟨fun k b _ => if b then .ret k else .coin (unifT X) .ret, fun _ _ _ => False⟩
/-- In the single-party game every adversary has the advantage 0. -/
theorem blind_hides (uY : List HY) (B) :
    (keyGame X In HX HY).single (blind X In HX HY) uY B true = (keyGame X In HX HY).single (blind X In HX HY) uY B false := by
  let st := fun k b => lo (keyGame X In HX HY) k b (blind X In HX HY) uY
  have hash : ∀ k b s τ x f, (st k b (s, τ) (.inl x)).E f = (lazy uY τ x).E fun r => f (.inl r.1, (s, r.2)) := fun k b s τ x f => by
    simp only [st, lo, E_wrap, oracles, E_run_map, E_call]
  have eval : ∀ k b s τ m f, (st k b (s, τ) (.inr (.inl m))).E f = f (.inr (.inl ()), ((m :: s.1, s.2), τ)) := fun k b s τ m f => by
    simp only [st, lo, E_wrap, oracles, E_run_map, blind, E_ret]
  have late : ∀ k b l c τ q f, (st k b ((l, some c), τ) (.inr (.inr q))).E f = f (.inr (.inr c.2), ((l, some c), τ)) :=
    fun k b l c τ q f => by simp only [st, lo, E_wrap, oracles, E_run_map, Sec.once, E_ret]
  have after : ∀ (T : Prog (HX ⊕ In ⊕ Unit) (HY ⊕ Unit ⊕ X) Bool) k k' l c τ f,
      (T.run (st k true) ((l, some c), τ)).E f = (T.run (st k' false) ((l, some c), τ)).E f := fun T k k' => by
    induction T with
    | ret x => exact fun _ _ _ _ => rfl
    | coin d n ih => intro l c τ f; simp only [E_coin, ih]
    | ask q n ih => intro l c τ f; rcases q with x | m | q <;> simp only [E_ask, hash, eval, late, ih]
  have before : ∀ (T : Prog (HX ⊕ In ⊕ Unit) (HY ⊕ Unit ⊕ X) Bool) l τ f,
      (unifT X).E (fun k => (T.run (st k true) ((l, none), τ)).E f) = (unifT X).E fun k => (T.run (st k false) ((l, none), τ)).E f :=
    fun T => by
    induction T with
    | ret x => exact fun _ _ _ => rfl
    | coin d n ih => intro l τ f; simp only [E_coin]; rw [E_comm, E_comm (unifT X)]; simp only [ih]
    | ask q n ih =>
      intro l τ f
      rcases q with x | m | q
      · simp only [E_ask, hash]; rw [E_comm, E_comm (unifT X)]; simp only [ih]
      · simp only [E_ask, eval, ih]
      · simp only [E_ask, st, lo, E_wrap, oracles, E_run_map, Sec.once, keyGame, if_true, Bool.false_eq_true, if_false, E_ret, E_coin]
        rw [E_comm]
        refine E_congr _ fun y => Eq.trans ?_ (E_congr _ fun k => after (n (.inr (.inr y))) y k l (q, y) τ f)
        rw [E_const, unifT_mass, Rat.one_mul]; rfl
  have e : ∀ b, (keyGame X In HX HY).single (blind X In HX HY) uY B b = (unifT X).E fun k => ((B ()).run (st k b) (([], none), [])).E
      fun r => ind (r.1 && !decide ((keyGame X In HX HY).Void r.2.1.2 (· ∈ r.2.1.1))) := fun b => E_congr _ fun k =>
    (Comp.E_out _ ⟨Table HX HY, .pure [], lazy uY⟩ _).trans ((E_pure _ _).trans ((E_run_map _ _ _ _ _).trans
      (E_run_via ((keyGame X In HX HY).oracles (blind X In HX HY) k b) (lazy uY) (B ()) ([], none) []
        fun r => ind (r.1 && !decide ((keyGame X In HX HY).Void r.2.1.2 (· ∈ r.2.1.1))))))
  rw [e, e, before]

/-- Two parties, of which true is corrupt. -/
def pair : Pol Bool := ⟨id, fun W => false ∈ W⟩
def pairBox (x0 : X) : BoxPar Bool X X := ⟨id, fun W => false ∈ W, fun G φ => ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b, x0⟩
/-- The parties' protocol over F_open for the program that opens the key. -/
noncomputable def leaking (Γ : Prg Bool Unit Unit (List Bool) X X HX HY) (uY : List HY) (x0 k : X) :=
  scheme (leak Γ) pair uY ((box (pairBox x0)).on (stdSrc (.pure k) (fun _ => ()) (fun _ => .pure x0) (fun _ => ()) 0))
/-- Run one session, and compare the opened value with the challenge. -/
noncomputable def spy : Guess Bool Unit Unit HX HY Unit X ((Bool × Act (List Bool) Unit) ⊕ ((BN Bool (Lab (List Bool) Unit) X X ⊕ SA Bool) ⊕ HX))
    (Unit ⊕ ((BD Bool (Lab (List Bool) Unit) X X ⊕ (Unit ⊕ Bool)) ⊕ HY)) :=
  .ask (.inr (.inr (.inr (.inl (.inr (.give false)))))) fun _ => .ask (.inl (.approve (false, (), none))) fun _ =>
  .ask (.inr (.inr (.inl (false, .begin [false, true] ())))) fun _ => .ask (.inr (.inr (.inr (.inl (.inl .log))))) fun a =>
  .ask (.inr (.inl (.chal ()))) fun c => match a, c with
    | .inr (.inr (.inr (.inl (.inl (.log l))))), .inr (.inl (.inl y)) => .ret (decide (l.map (·.2.2) = [y]))
    | _, _ => .ret false
omit [Nonempty X] in
theorem key_void (c p) : ¬ (keyGame X In HX HY).Void c p := fun ⟨_, _, _, _, h, _⟩ => h
theorem guess_once : (unifT X).E (fun k => (unifT X).E fun y => ind (decide (k = y))) = 1 / ((card X : Nat) : Rat) := by
  rw [E_comm]; simp only [Comp.Mac.unif_point, E_const, unifT_mass, Rat.one_mul]
/-- **The game can be won**: against the program that opens the key the advantage is 1 − 1/|X|, while the single-party game hides the
bit (blind_hides). -/
theorem leak_wins (Γ : Prg Bool Unit Unit (List Bool) X X HX HY) (uY : List HY) (x0 : X) :
    (keyGame X Unit HX HY).real pair false (unifT X) (leaking Γ uY x0) spy true = 1 ∧
    (keyGame X Unit HX HY).real pair false (unifT X) (leaking Γ uY x0) spy false = 1 / ((card X : Nat) : Rat) := by
  have e : ∀ k b, (spy.fair.out (((keyGame X Unit HX HY).challenger pair false k b).on (leaking Γ uY x0 k)).sys).Pr id =
      if b then 1 else (unifT X).E fun y => ind (decide (k = y)) := fun k b => by
    rw [fair_run]; simp only [endG, key_void]
    cases b <;> simp [spy, leaking, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run,
      Prog.map, Prog.bind, stdSrc, leak, pair, pairBox, infos, opn, advance, inR, HP.prog, read1, readAll, Prg.name, put, Approved,
      Cache.keep, Cache.val, Dist.map, challenger, call, hashH, Sec.once, keyGame, keep]
  exact ⟨(E_congr _ fun k => e k true).trans (unifT_mass X), (E_congr _ fun k => e k false).trans guess_once⟩

/-- The scheme with the key k, and one more call, which stops the system unless its argument is the key. -/
noncomputable def fragile (P : Pol Pt) (uY : List HY) (k : X) : Res (SH Pt In HX) (SB Unit HY) X Unit :=
  { ((blind X In HX HY).at k).res P false uY with adv := fun s x => if x = k then .pure ((), s) else .zero }
/-- **The premise that the system does not stop is needed**: a system that realizes the scheme key by key with error 0, and that may
stop, gives the advantage 1 − 1/|X| in a game whose single-party form hides the bit (blind_hides). -/
theorem stop_wins (P : Pol Pt) (uY : List HY) :
    (∀ k, Realizes 0 (fragile P uY k) ⟨Unit, (), fun _ _ => .ret ((), ())⟩ (((blind X In HX HY).at k).res P false uY)) ∧
    let T : Guess Pt Unit In HX HY Unit X X Unit := .ask (.inr (.inl (.chal ()))) fun c => match c with
      | .inr (.inl (.inl y)) => .ask (.inr (.inr y)) fun _ => .ret true
      | _ => .ret false
    (keyGame X In HX HY).real P false (unifT X) (fragile P uY) T true = 1 ∧
    (keyGame X In HX HY).real P false (unifT X) (fragile P uY) T false = 1 / ((card X : Nat) : Rat) := by
  refine ⟨fun k => Le.of_sim (fun s s' => s' = ((), s)) (fun f f' h _ => ?_) (fun s _ q e f f' h _ => ?_) fun s _ q e f f' h z => ?_, ?_⟩
  · exact Rat.le_trans (E_mono _ fun s => h s _ rfl) (le_of_eq' (E_map _ _ _).symm)
  · subst e; exact Rat.le_trans (E_mono _ fun r => h r.1 r.2 _ rfl) (le_of_eq' (E_map _ _ _).symm)
  · subst e
    refine Rat.le_trans ?_ (le_of_eq' ((E_wrap _ _ () s q f').trans (E_ret _ _ _ _)).symm)
    simp only [fragile]; split
    · exact Rat.le_trans (le_of_eq' (E_pure _ f)) (h _ _ _ rfl)
    · exact Rat.le_trans (le_of_eq' (E_zero_dist f)) (z _)
  · intro T
    have e : ∀ k b, (T.fair.out (((keyGame X In HX HY).challenger P false k b).on (fragile P uY k)).sys).Pr id =
        if b then 1 else (unifT X).E fun y => ind (decide (k = y)) := fun k b => by
      rw [fair_run]; simp only [endG, key_void]
      cases b <;> simp [T, fragile, Alg.res, Alg.at, Res.sys, Proto.on, wrap, Prog.run, Prog.map, Prog.bind,
        Dist.map, challenger, hashH, Sec.once, keyGame]
      exact E_congr _ fun y => by by_cases h : y = k <;> simp [h, eq_comm (a := k)]
    exact ⟨(E_congr _ fun k => e k true).trans (unifT_mass X), (E_congr _ fun k => e k false).trans guess_once⟩

end Frm.Sec
