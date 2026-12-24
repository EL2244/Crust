import Gyre.Async.Proof.Lemmas.OracleMean
import Gyre.Async.Proof.Solvers.Many
import Gyre.Async.Proof.Solvers.SeedSim
import Gyre.Async.Quantum.Proof.Attackers.LazyKeptAct
import Gyre.Async.Quantum.Proof.Attackers.Made
import Gyre.Async.Quantum.Proof.Attackers.Tools
import Gyre.Async.Statement.Solvers
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Quantum Gyre.Async.SeedReads Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Gyre.Async.Digests Classical Common Gyre.Async.Rule Gyre.Async.Quantum.Ideal
section
variable {A G Z Y α σ : Type} {RA : A → Type} {RG : G → Type} {W : Z → Type} {X : Y → Type}
theorem fix_beyond (g : (z : Y ⊕ Z) → Two X W z) (q : Common.Prog (G ⊕ Z) (Two RG W) α) :
    fixSide g (beyond q) = fixSide (fun z => g (.inr z)) q := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Common.Prog.ask x) (funext ih), ih _]
theorem plain_beyond {m : G → Bool} {q : Common.Prog (G ⊕ Z) (Two RG W) α} {k} (h : Law.Plain (Sum.elim m fun _ => true) q k) :
    Law.Plain (Sum.elim m fun _ => true) (beyond (X := X) q) k := by
  induction q generalizing k with
  | ret a => trivial
  | draw => exact h.elim
  | ask x f ih => rcases x with x | z <;> exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem beyond_bind {β : Type} (q : Common.Prog (G ⊕ Z) (Two RG W) α) (f : α → Common.Prog (G ⊕ Z) (Two RG W) β) :
    beyond (X := X) (q >>= f) = beyond q >>= fun a => beyond (f a) := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => rcases x with x | z <;> exact congrArg (Common.Prog.ask _) (funext ih)
theorem beyond_up (q : Common.Prog G RG α) : beyond (X := X) (up q : Common.Prog (G ⊕ Z) (Two RG W) α) = up q := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Common.Prog.ask _) (funext ih)
theorem route_left (tr : (x : A) → Common.Prog G RG (RA x)) (x : A) (k : RA x → Common.Prog (A ⊕ Z) (Two RA W) α) :
    routeBeside tr (.ask (.inl x) k) = up (tr x) >>= fun r => routeBeside tr (k r) := by
  show Prod.fst <$> ((up ((·, ()) <$> tr x) : Common.Prog (G ⊕ Z) (Two RG W) _) >>= _) = _
  simp only [up_map, bind_map_left, _root_.map_bind]
  rfl
theorem route_beyond (tr : (x : A) → Common.Prog G RG (RA x)) (q : Common.Prog (A ⊕ Z) (Two RA W) α) :
    routeBeside tr (beyond (X := X) q) = beyond (routeBeside tr q) := by
  induction q with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with x | z
    · rw [beyond, route_left, route_left, beyond_bind, beyond_up]
      exact bind_congr ih
    · exact congrArg (Common.Prog.ask _) (funext ih)
theorem serve_route (g : (z : Z) → W z) {m : A → Bool} {k} {q : Common.Prog (A ⊕ Z) (Two RA W) α}
    (hq : Law.Plain (Sum.elim m fun _ => true) q k) {h : (x : A) → σ → Common.Prog G RG (RA x × σ)} {s}
    {tr : (x : A) → Common.Prog G RG (RA x)} (hh : ∀ x, m x → h x s = (·, s) <$> tr x) :
    (fixSide g q).serve h s = (·, s) <$> fixSide g (routeBeside tr q) := by
  induction q generalizing k with
  | ret a => rfl
  | draw => exact hq.elim
  | ask c f ih =>
    rcases c with x | z
    · show h x s >>= _ = _
      rw [hh x hq.1, route_left, show ∀ p f, fixSide g (p >>= f : Common.Prog (G ⊕ Z) (Two RG W) α) =
        fixSide g p >>= fun a : RA x => fixSide g (f a) from fixSide_bind g, fixSide_up, bind_map_left, _root_.map_bind]
      exact bind_congr fun r => ih r (hq.2.2 r)
    · exact ih _ (hq.2.2 _)
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {A Y σ β : Type} {RA : A → Type} (p : Game.Setup L)
def setAt (t : Option (Omega × Game.Rho)) (h : Omega → Game.Rho) : Omega → Game.Rho := t.elim h fun z => Function.update h z.1 z.2
theorem setAt_eq (t h ω) : setAt t h ω = ((t.filter (·.1 = ω)).map (·.2)).getD (h ω) := by
  rcases t with _ | ⟨a, r⟩
  · rfl
  · by_cases e : a = ω
    · subst e; simp [setAt, Option.filter]
    · simp [setAt, Option.filter, e, Function.update_of_ne (Ne.symm e)]
def Up (s : List (Proc ℕ (V L)) × Rec L) (j : ℕ) : Prop := Ideal.Inv s j ∧ ∀ x ∈ s.2.σ.procs, Lazy.Keep.Inv x
def pts (s : List (Proc ℕ (V L)) × Rec L) (b : Act ℕ (V L)) : List Omega := ((named p s.1 b).map (points p s.2.σ)).getD []
theorem pts_le (s b) : (pts p s b).length ≤ 2 := by
  unfold pts
  rcases named p s.1 b with _ | c
  · simp
  · cases c <;> simp [points]
variable {p} {S : Game.Inputs L} {Ex : Game.Rho → Arith.Mat} {a ℓ n' : ℕ} {mark : A → Bool} {hash : Hash RA}
  {out : (x : Arith.Call) → Coin.Prog A RA x.Reply} {first : Common.Prog A RA Y} {B : Y → Com} {t : Y → Option (Omega × Game.Rho)}
  {mix : Y → Mix} {outer : Y → Option (ℕ × Omega × Vec 6 Fq)} {s₀ : σ} {view : σ → List (Proc ℕ (V L)) × Rec L}
  {h : Public → ((z : Ideal.Cell S) → z.Value) → (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)}
  {fin : Public → Forgery → σ → Forgery} {last : Public → Forgery → Many → Coin.Prog A RA β} {sim : Adv L → User}
attribute [local irreducible] many
set_option maxHeartbeats 1000000 in
theorem above_seeded (hh : ∀ y, Law.Plain mark (hash y) 1) (ho : ∀ x, Costs (out x) 1 fun _ => True)
    (eo : ∀ u mx ou y m, ofCoins (many out u mx ou (.hash y) m) = (·, m) <$> hash y) (h0 : Bills first 0 fun _ => True)
    (hm : ∀ y k q, mix y k = some q → Costs q 0 fun _ => True)
    (h1 : ∀ u g x s, oracle x → ofCoins (h u g x s) = (·, s) <$> fixSide g ((Ideal.kept p S a).ans (dealings (view s).1) x))
    (h2 : ∀ u g x s j, ¬ oracle x → Up (view s) j → Cost (h u g x s) (1792 + p.NC) fun r => Up (view r.2) (j + 1))
    (h3 : Up (view s₀) 0)
    (hr : ∀ u b s j, Lazy.short ℓ b → Up (view s) j → Rd (2 ^ 53 + 4 * ℓ) fun g => h u g (.old (.act b)) s)
    (hs : ∀ B k k' g b s, (∀ ω ∈ pts p (view s) b, k' ω = k ω) →
      h (B, k', Ex) g (.old (.act b)) s = h (B, k, Ex) g (.old (.act b)) s)
    (hl : ∀ B f s m, Light m ((1792 + p.NC) * a) → (Rd ((1792 + p.NC) * a + p.NG) fun k : Omega → Game.Rho =>
      last (B, k, Ex) (fin (B, k, Ex) f s) m) ∧ ∀ u f, Costs (last u f m) n' fun _ => True)
    (h4 : ∀ u c, Same (ofCoins (sim c u)) (.draw (Ideal.draws S) fun g =>
      ofCoins ((fun r => fin u r.1 r.2) <$> (c u).serve (h u g) s₀))) :
    Above (keeps p S a hash) calls mark 1 ((1792 + p.NC) * 4 * a + n') ((2 ^ 54 + 4 * ℓ + 2 * p.NC) * a + p.NG) (Brief a ℓ)
      (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => first >>= fun y => .draw (Common.unif (Omega → Game.Rho)) fun k =>
        ofCoins ((sim (seeded 𝒜) (B y, setAt (t y) k, Ex)).serve (many out (B y, setAt (t y) k, Ex) (mix y) (outer y)) .init
          >>= fun r => last (B y, setAt (t y) k, Ex) r.1 r.2) := by
  have : Fintype (keeps p S a hash).Z := inferInstanceAs (Fintype (Omega ⊕ Ideal.Cell S))
  let u (y : Y) (g : (z : (keeps p S a hash).Z) → (keeps p S a hash).V z) : Public := (B y, setAt (t y) fun ω => g (.inl ω), Ex)
  let M (y : Y) (v : Public) (x : Ask) (m : Many) := ofCoins (many out v (mix y) (outer y) x m)
  let H (g : (z : (keeps p S a hash).Z) → (keeps p S a hash).V z) :
      (x : Call₂ (V L) ⊕ Omega) → Y × σ × Many → Common.Prog A RA (Reply x × Y × σ × Many)
    | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
        (ofCoins (h (u s.1 g) (fun z => g (.inr z)) x s.2.1)).serve (M s.1 (u s.1 g)) s.2.2
    | .inr ω, s => pure ((u s.1 g).2.1 ω, s)
  have flat (y) : Lazy.Flat fun g => (u y g).2.1 := fun ω => by
    refine (Rd.read (X := (keeps p S a hash).V) (.inl ω)).factor fun g g' e => ?_
    exact (setAt_eq _ _ ω).trans ((congrArg (Option.getD _) e).trans (setAt_eq _ (fun ω => g' (.inl ω)) ω).symm)
  have g₀ : (z : (keeps p S a hash).Z) → (keeps p S a hash).V z := pair 0 (Ideal.draws S).support_nonempty.some
  have ups (m j k) (l : Light m j) (e : j ≤ k) : Light m k := ⟨l.1, l.2.trans e⟩
  refine Above.mono (above_lz (K := keeps p S a hash) g₀ (H := H) (n := (1792 + p.NC) * 4) (a := a) (n' := n')
    (b := 2 + (2 ^ 53 + 4 * ℓ) + (1792 + p.NC) * 1) (b' := (1792 + p.NC) * a + p.NG)
    (D := (Common.unif (Omega → Game.Rho)).bind fun k => (Ideal.draws S).map (pair k))
    (first := (fun y => ((B y, Ex), y, s₀, Many.init)) <$> first) (last := fun g f s => ofCoins (last (u s.1 g) (fin (u s.1 g) f s.2.1) s.2.2))
    (data := fun s => ((dealings (view s.2.1).1, false), t s.1))
    (Inv := fun s j => Up (view s.2.1) j ∧ Light s.2.2 ((1792 + p.NC) * j))
    (good := fun x => match x with | .inl (.old (.act b)) => Lazy.short ℓ b | _ => true)
    ?_ ?_ ?_ (Bills.map.2 (h0.mono le_rfl fun _ _ => ⟨h3, light_init⟩)) ?_ ?_ ?_ ?_ ?_ fun c => ?_) le_rfl ?_
  · have e : (keeps p S a hash).ν = both (fun _ => Common.unif Game.Rho) (Ideal.kept p S a).ν := by funext z; cases z <;> rfl
    rw [e]
    exact (whole_unif Omega Game.Rho).pair (Ideal.whole p S a)
  · rintro g (x | ω) ⟨y, s, m⟩ hx
    · have hx' : oracle x := by rcases x with (_ | _ | _ | _) | _ | _ <;> first | rfl | cases hx
      show _ <$> (ofCoins (h (u y g) (fun z => g (.inr z)) x s)).serve (M y (u y g)) m =
        _ <$> fixSide g (beyond ((Ideal.keeps p S a hash).ans (dealings (view s).1, false) x))
      have e := serve_route (fun z => g (.inr z)) (Ideal.plain_ans p S a (dealings (view s).1) x hx') (h := M y (u y g)) (s := m)
        (tr := Async.Quantum.passing hash false) (by rintro (z | _ | _ | _ | _ | _) hz <;> first | exact eo .. | cases hz)
      refine (congrArg (_ <$> ·) ((congrArg (Common.Prog.serve _ · m) (h1 _ _ x s hx')).trans
        ((_root_.Quantum.serve_map ..).trans (congrArg (_ <$> ·) e)))).trans (.trans ?_ (congrArg (_ <$> ·)
          ((fix_beyond g _).trans (congrArg (fixSide _) (Ideal.ans_via p S a hash _ x))).symm))
      simp only [Functor.map_map]
      rfl
    · show pure (setAt (t y) (fun ω => g (.inl ω)) ω, _) = _ <$> fixSide g (Option.elim (((t y).filter (·.1 = ω)).map (·.2)) _ _)
      rw [setAt_eq]
      cases ((t y).filter (·.1 = ω)).map (·.2) <;> rfl
  · rintro ⟨d, z⟩ (x | ω) hx
    · have hx' : oracle x := by rcases x with (_ | _ | _ | _) | _ | _ <;> first | rfl | cases hx
      refine plain_beyond ?_
      rw [Ideal.ans_via]
      exact plain_routeBeside (plain_passing hh _) (Ideal.plain_ans p S a _ x hx')
    · show Law.Plain _ (Option.elim ((z.filter (·.1 = ω)).map (·.2)) _ _) 1
      cases (z.filter (·.1 = ω)).map (·.2)
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  · rintro (((_ | _ | _ | b) | _ | _) | _) ⟨y, s, m⟩ j hx gx v <;> first | exact absurd rfl hx | skip
    have rd : Rd (2 * 1 + (2 ^ 53 + 4 * ℓ)) fun g => ofCoins (h (u y g) (fun z => g (.inr z)) (.old (.act b)) s) :=
      Rd.given (a := fun g => (pts p (view s) b).map (u y g).2.1)
        (fun g₁ g => ofCoins (h (u y g₁) (fun z => g (.inr z)) (.old (.act b)) s))
        (Rd.map (fun ω _ => flat y ω) (pts_le p _ _))
        (fun g₁ => (Rd.along (fun z => Rd.read (X := (keeps p S a hash).V) (.inr z)) (hr (u y g₁) b s j gx v.1)).comp ofCoins)
        fun g g₁ e => congrArg ofCoins (hs _ _ _ _ b s (List.map_inj_left.1 e))
    obtain ⟨q, hq, hq'⟩ := (Lz.of_rd g₀ rd fun g => h2 (u y g) _ _ s j nofun v.1).serve g₀ (h := fun g => M y (u y g))
      (Inv := Light) (fun x m j l => lz_many g₀ (B y) Ex (flat y) ho (hm y) (outer y) x m j l) (fun _ _ => Light.succ) v.2
    refine ⟨_ <$> q, fun g => (fixSide_map g _ q).trans (congrArg _ (hq g)), ?_, ?_⟩ <;> refine spends_map'.2 ?_
    exacts [hq'.1.mono (by omega) fun r k => ⟨k.1, Nat.mul_succ _ _ ▸ k.2⟩, hq'.2.mono le_rfl fun r k => ⟨k.1, Nat.mul_succ _ _ ▸ k.2⟩]
  · exact fun s j v => ⟨⟨⟨⟨v.1.1.1.1.trans (Nat.le_succ j), v.1.1.1.2.trans (Nat.le_succ j)⟩, v.1.1.2⟩, v.1.2⟩,
      ups _ _ _ v.2 (Nat.mul_le_mul_left _ (Nat.le_succ j))⟩
  · exact fun s j v k => ⟨(length_dealings _).trans_le (v.1.1.1.1.trans k), small_dealings v.1.1.2.1⟩
  · exact fun f s v => .of_rd g₀ ((Rd.along (flat s.1) (hl (B s.1) f s.2.1 s.2.2 v.2).1).comp ofCoins)
      fun g => (hl (B s.1) f s.2.1 s.2.2 v.2).2 _ _
  · refine fun c i v => ⟨calls_ofCoins (v i).1, calls_marks (calls_ofCoins (v i).2) ?_⟩
    rintro (((_ | _ | _ | b) | _ | _) | _) e <;> exact (Bool.and_eq_true_iff.1 e).2
  · have run (y g) (z : Coin.Prog (Call₂ (V L) ⊕ Omega) Reply Forgery) : ∀ s m, (ofCoins z).serve (H g) (y, s, m) =
        (fun r => (r.1.1, y, r.1.2, r.2)) <$> (ofCoins ((Prod.fst <$> z.serve (fun
          | .inl x, _ => (·, ()) <$> Coin.call x
          | .inr ω, _ => pure ((u y g).2.1 ω, ())) () : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery).serve
            (h (u y g) fun z => g (.inr z)) s)).serve (M y (u y g)) m := by
      induction z with
      | ret f => exact fun _ _ => rfl
      | coin n k ih => exact fun s m => congrArg (Prog.draw _) (funext fun i => ih i s m)
      | ask x k ih =>
        intro s m
        rcases x with x | ω
        · show (_ <$> _ : Common.Prog A RA _) >>= _ = _ <$> (ofCoins (Coin.Prog.bind _ _)).serve _ _
          rw [ofCoins_bind, Law.serve_bind, bind_map_left]
          exact (bind_congr fun r : (x.Reply × σ) × Many => ih r.1.1 r.1.2 r.2).trans (_root_.map_bind ..).symm
        · exact ih _ s m
    rw [bind_map_left]
    refine (Same.refl _).bind fun y => .trans (.draw _ fun k _ => ?_) (same_bind _ _ _)
    refine .trans ?_ (same_map _ (pair k) _)
    rw [show ∀ (q : Coin.Prog A RA _) (f : Forgery × Many → Coin.Prog A RA β), ofCoins (q >>= f) = (ofCoins q).bind fun a => ofCoins (f a)
      from ofCoins_bind, ofCoins_serve]
    refine (((h4 _ _).serve _ _).bind fun _ => .refl _).trans (.draw _ fun g _ => .of_eq ?_)
    rw [run y (pair k g) (c (B y, Ex)), bind_map_left]
    dsimp only
    rw [ofCoins_map, _root_.Quantum.serve_map]
    exact Law.map_bind ..
  · nlinarith [Nat.zero_le a, Nat.zero_le (p.NC * a)]
end Gyre.Async.Solvers
