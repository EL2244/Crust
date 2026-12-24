import Gyre.Async.Quantum.Seeded
import Gyre.Async.Proof.Solvers.Undrawn
import Gyre.Async.Quantum.Statement.HashedSeeded
import Gyre.Async.Quantum.Proof.Hashed.SeedReads
/-! # The theorem with hashed digests, for adversaries that call the hash on ω in superposition -/
set_option linter.unusedSectionVars false
open Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.HashedSeeded
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical Gyre.Async.Quantum.Lazy
open Gyre.Async.Quantum.Lazy.RealD Gyre.Async.SeedReads
open Gyre.Async.Hashed (move play)
open Gyre.Async.Solvers (setAt setAt_eq lz_many beyond fix_beyond plain_beyond Dry Undrawn dry_tree dry_steps dry_before serve_route route_left route_beyond)
section
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {A Y β : Type} {RA : A → Type} (p : Game.Setup L)
  (H : Bytes → Common.Out) (S : Hashed.Inputs L)
def host (u : Public) (g : (z : Real.Cell S) → z.Value) := keeping p u H (table S.2.1 fun z => g (.inr (.inr (.inl z))))
  (table S.2.1 fun z => g (.inr (.inr (.inr (.inl z))))) (inField Game.sidOf (table S.1 fun z => g (.inl z)))
  (inField Game.sidOf (table S.1 fun z => g (.inr (.inl z)))) (bytes S.2.2.1 fun z => g (.inr (.inr (.inr (.inr (.inl z))))))
  (table S.2.2.2 fun z => g (.inr (.inr (.inr (.inr (.inr z))))))
variable {p}
theorem host_facts (hp : p.Ok) (a ℓ : ℕ) : ∃ I : Rec L × Store L → Prop, I (Ideal.start, fun _ => none) ∧
    (∀ u g x s, Hashed.oracle x → ofCoins (host p H S u g x s) = (·, s) <$> fixSide g ((Real.kept S a).ans () x)) ∧
    (∀ u g b way s, I s → Cost (host p H S u g (.act b way) s) (1792 + p.NC) fun r => I r.2) ∧
    (∀ u b way s, short ℓ b → I s → Rd (2 ^ 47 + 4 * ℓ) fun g => host p H S u g (.act b way) s) ∧
    ∀ u c, Same (ofCoins (Hashed.sim p H S c u)) (.draw (Real.draws S) fun g =>
      ofCoins ((fun r => r.1) <$> (c u).serve (host p H S u g) (Ideal.start, fun _ => none))) := by
  obtain ⟨I, i0, held, step⟩ := Lazy.kept p hp
  have kept (u σ σ' m a τ τ' ς π h h' way) : I σ → move p τ ς (play p u H h h' τ τ' π m way) a σ = some σ' →
      I σ' ∧ ∃ new : List (Tag L), new.length ≤ 129 ∧ new.countP (·.1 matches .dealt ..) ≤ 1 ∧
        (¬ a matches .loc _ (.deal _) → new = []) ∧ ∀ k, Present σ' k → k ∈ new ∨ Present σ k := fun hI e =>
    let ⟨v, new, n1, n2, n3, n4⟩ := step u H σ σ' m a τ τ' ς π hI (.inr ⟨h, h', way, e⟩); ⟨v, new, n1, n2, n3, present_of n4⟩
  let T := (z : Real.Cell S) → z.Value
  let h (g : T) := table S.2.1 fun z => g (.inr (.inr (.inl z)))
  let h' (g : T) := table S.2.1 fun z => g (.inr (.inr (.inr (.inl z))))
  let τ (g : T) := inField sidOf (table S.1 fun z => g (.inl z))
  let τ' (g : T) := inField sidOf (table S.1 fun z => g (.inr (.inl z)))
  let ς (g : T) := bytes S.2.2.1 fun z => g (.inr (.inr (.inr (.inr (.inl z)))))
  let π (g : T) := table S.2.2.2 fun z => g (.inr (.inr (.inr (.inr (.inr z)))))
  have hh : Flat h := table_flat _ fun _ => Rd.read _
  have hh' : Flat h' := table_flat _ fun _ => Rd.read _
  have hτ : Flat τ := flat_inField _ (table_flat _ fun _ => Rd.read _)
  have hτ' : Flat τ' := flat_inField _ (table_flat _ fun _ => Rd.read _)
  have hς : Flat ς := fun y => (table_flat S.2.2.1 (f := fun (g : T) z => g (.inr (.inr (.inr (.inr (.inl z))))))
    (fun _ => Rd.read _) y).comp Fin.val
  have hπ : Flat π := table_flat _ fun _ => Rd.read _
  refine ⟨fun s => I s.1.σ ∧ Full s.2 s.1.σ, ⟨i0, fun _ ⟨_, hx, _⟩ => nomatch hx⟩, fun u g x s hx => ?_, fun u g b way s hs => ?_,
    fun u b way s gx hs => ?_, fun u c => (Real.sim_draws p H S u c).trans (.of_eq ?_)⟩
  · have e : host p H S u g x s = (fun r => (r.1, r.2, s.2)) <$> Real.answerOn p H S u g x s.1 := by
      cases x <;> first | rfl | cases hx
    rw [e, ofCoins_map, Real.answer_call p H S u a g x s.1 hx, Functor.map_map]
  · show Cost (keeping p u H (h g) (h' g) (τ g) (τ' g) (ς g) (π g) (.act b way) s) _ _
    refine (cost_ahead_real p u H _ _ _ _ s.1 _ _ b way).bind (m := 0) fun m hm => Cost.pure ?_
    unfold RealD.next
    cases e : move p (τ g) (p.open (ς g)) (play p u H (h g) (h' g) (τ g) (τ' g) (π g) m way) b m.σ with
    | none => exact hm ▸ hs
    | some σ' => exact ⟨(kept u _ _ _ _ _ _ _ _ _ _ _ (hm ▸ hs.1) e).1, full_fresh⟩
  · show Rd _ fun g => keeping p u H (h g) (h' g) (τ g) (τ' g) (ς g) (π g) (.act b way) s
    refine ((rd_next p u H Lazy.dealing (Lazy.fields L) hp hh hh' hτ hτ' hπ hς held (kept u) hs.1 hs.2 b way ℓ gx).factor fun t t' e => ?_).mono (by omega)
    show Hashed.ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _ = Hashed.ahead _ _ _ _ _ _ _ _ _ _ _ _ >>= _
    by_cases k : Asks b
    · have e' := congrArg (Option.map Prod.fst) e
      simp only [RealD.next, Option.map_map, Function.comp_def, Option.map_id'] at e'
      rw [← ahead_eq p u H _ _ _ _ _ _ _ _ _ _ _ _ s.1 way e']
      refine bind_on (fun m hm => congrArg (fun z => pure (close p u H s.2 m z)) ?_) (cost_ahead_real p u H _ _ _ _ s.1 _ _ b way)
      refine next_eq p u H (kept u) (hm ▸ hs.1) (hm ▸ hs.2) ?_ way t t' (move_again p u H _ _ _ _ _ _ _ _ _ _ _ _ s.1 m way k hm e')
      obtain ⟨_, _, rfl | ⟨_, rfl | rfl⟩⟩ := k <;> simp
    · rw [ahead_plain p u H _ _ _ _ _ _ _ way k, ahead_plain p u H _ _ _ _ _ _ _ way k, pure_bind, pure_bind, e]
  · exact congrArg _ (funext fun g => congrArg ofCoins (serve_keeping p u H _ _ _ _ _ _ (c u) _ _ fun _ _ e => by cases e).symm)
variable {S} {Ex : Game.Rho → Arith.Mat} {a ℓ n' : ℕ} {mark : A → Bool} {hash : Hash RA}
  {out : (x : Arith.Call) → Coin.Prog A RA x.Reply} {first : Common.Prog A RA Y} {B : Y → Com} {t : Y → Option (Omega × Game.Rho)}
  {mix : Y → Mix} {outer : Y → Option (ℕ × Omega × Vec 6 Fq)} {last : Public → Forgery → Many → Coin.Prog A RA β}
attribute [local irreducible] many
set_option maxHeartbeats 1000000 in
theorem above_seeded (hh : ∀ y, Law.Plain mark (hash y) 1) (ho : ∀ x, Costs (out x) 1 fun _ => True)
    (eo : ∀ u mx ou y m, ofCoins (many out u mx ou (.hash y) m) = (·, m) <$> hash y) (h0 : Bills first 0 fun _ => True)
    (hm : ∀ y k q, mix y k = some q → Costs q 0 fun _ => True)
    (hp : p.Ok) (hl : ∀ B f m, Light m ((1792 + p.NC) * a) → (Rd ((1792 + p.NC) * a) fun k : Omega → Game.Rho =>
      last (B, k, Ex) f m) ∧ ∀ u f, Costs (last u f m) n' fun _ => True) :
    Above (keeps S a hash) calls mark 1 ((1792 + p.NC) * 4 * a + n') ((2 ^ 48 + 4 * ℓ + 2 * p.NC) * a) (Brief a ℓ)
      (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => first >>= fun y => .draw (Common.unif (Omega → Game.Rho)) fun k =>
        ofCoins ((Hashed.sim p H S (seeded 𝒜) (B y, setAt (t y) k, Ex)).serve (many out (B y, setAt (t y) k, Ex) (mix y) (outer y)) .init
          >>= fun r => last (B y, setAt (t y) k, Ex) r.1 r.2) := by
  obtain ⟨I, i0, h1, h2, hr, h4⟩ := host_facts H S hp a ℓ
  have : Fintype (keeps S a hash).Z := inferInstanceAs (Fintype (Omega ⊕ Real.Cell S))
  let u (y : Y) (g : (z : (keeps S a hash).Z) → (keeps S a hash).V z) : Public := (B y, setAt (t y) fun ω => g (.inl ω), Ex)
  let M (y : Y) (v : Public) (x : Ask) (m : Many) := ofCoins (many out v (mix y) (outer y) x m)
  let W (g : (z : (keeps S a hash).Z) → (keeps S a hash).V z) :
      (x : Hashed.Call (V L) ⊕ Omega) → Y × (Rec L × Store L) × Many → Common.Prog A RA (Reply x × Y × (Rec L × Store L) × Many)
    | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$>
        (ofCoins (host p H S (u s.1 g) (fun z => g (.inr z)) x s.2.1)).serve (M s.1 (u s.1 g)) s.2.2
    | .inr ω, s => pure ((u s.1 g).2.1 ω, s)
  have flat (y) : Lazy.Flat fun g => (u y g).2.1 := fun ω => by
    refine (Rd.read (X := (keeps S a hash).V) (.inl ω)).factor fun g g' e => ?_
    exact (setAt_eq _ _ ω).trans ((congrArg (Option.getD _) e).trans (setAt_eq _ (fun ω => g' (.inl ω)) ω).symm)
  have g₀ : (z : (keeps S a hash).Z) → (keeps S a hash).V z := pair 0 (Real.draws S).support_nonempty.some
  have ups (m j k) (l : Light m j) (e : j ≤ k) : Light m k := ⟨l.1, l.2.trans e⟩
  refine Above.mono (above_lz (K := keeps S a hash) g₀ (H := W) (n := (1792 + p.NC) * 4) (a := a) (n' := n')
    (b := 2 + (2 ^ 47 + 4 * ℓ) + (1792 + p.NC) * 1) (b' := (1792 + p.NC) * a)
    (D := (Common.unif (Omega → Game.Rho)).bind fun k => (Real.draws S).map (pair k))
    (first := (fun y => ((B y, Ex), y, (Ideal.start, fun _ => none), Many.init)) <$> first) (last := fun g f s => ofCoins (last (u s.1 g) f s.2.2))
    (data := fun s => (false, t s.1))
    (Inv := fun s j => I s.2.1 ∧ Light s.2.2 ((1792 + p.NC) * j))
    (good := fun x => match x with | .inl (.act b _) => Lazy.short ℓ b | _ => true)
    ?_ ?_ ?_ (Bills.map.2 (h0.mono le_rfl fun _ _ => ⟨i0, light_init⟩)) ?_ ?_ ?_ ?_ ?_ fun c => ?_) le_rfl ?_
  · have e : (keeps S a hash).ν = both (fun _ => Common.unif Game.Rho) (Real.kept S a).ν := by funext z; cases z <;> rfl
    rw [e]
    exact (whole_unif Omega Game.Rho).pair (Real.whole S a)
  · rintro g (x | ω) ⟨y, s, m⟩ hx
    · have hx' : Hashed.oracle x := by cases x <;> first | rfl | cases hx
      show _ <$> (ofCoins (host p H S (u y g) (fun z => g (.inr z)) x s)).serve (M y (u y g)) m =
        _ <$> fixSide g (beyond ((Real.keeps S a hash).ans false x))
      have e := serve_route (fun z => g (.inr z)) (Real.plain_ans S a () x hx') (h := M y (u y g)) (s := m)
        (tr := Async.Quantum.passing hash false) (by rintro (z | _ | _ | _ | _ | _) hz <;> first | exact eo .. | cases hz)
      refine (congrArg (_ <$> ·) ((congrArg (Common.Prog.serve _ · m) (h1 _ _ x s hx')).trans
        ((_root_.Quantum.serve_map ..).trans (congrArg (_ <$> ·) e)))).trans (.trans ?_ (congrArg (_ <$> ·)
          ((fix_beyond g _).trans (congrArg (fixSide _) (Real.ans_via S a hash ((), false) x))).symm))
      simp only [Functor.map_map]
      rfl
    · show pure (setAt (t y) (fun ω => g (.inl ω)) ω, _) = _ <$> fixSide g (Option.elim (((t y).filter (·.1 = ω)).map (·.2)) _ _)
      rw [setAt_eq]
      cases ((t y).filter (·.1 = ω)).map (·.2) <;> rfl
  · rintro ⟨d, z⟩ (x | ω) hx
    · have hx' : Hashed.oracle x := by cases x <;> first | rfl | cases hx
      refine plain_beyond ?_
      rw [show (Real.keeps S a hash).ans d x = _ from Real.ans_via S a hash ((), d) x]
      exact plain_routeBeside (plain_passing hh _) (Real.plain_ans S a () x hx')
    · show Law.Plain _ (Option.elim ((z.filter (·.1 = ω)).map (·.2)) _ _) 1
      cases (z.filter (·.1 = ω)).map (·.2)
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  · rintro ((_ | _ | _ | ⟨b, way⟩) | _) ⟨y, s, m⟩ j hx gx v <;> first | exact absurd rfl hx | skip
    have rd : Rd (2 * 1 + (2 ^ 47 + 4 * ℓ)) fun g => ofCoins (host p H S (u y g) (fun z => g (.inr z)) (.act b way) s) :=
      Rd.given (a := fun g => (points p s.1.σ b).map (u y g).2.1)
        (fun g₁ g => ofCoins (host p H S (u y g₁) (fun z => g (.inr z)) (.act b way) s))
        (Rd.map (fun ω _ => flat y ω) (by cases b <;> simp [points]))
        (fun g₁ => (Rd.along (fun z => Rd.read (X := (keeps S a hash).V) (.inr z)) (hr (u y g₁) b way s gx v.1)).comp ofCoins)
        fun g g₁ e => congrArg ofCoins (keeping_r p _ Ex H _ _ _ _ _ _ s b way (List.map_inj_left.1 e))
    obtain ⟨q, hq, hq'⟩ := (Lz.of_rd g₀ rd fun g => h2 (u y g) _ b way s v.1).serve g₀ (h := fun g => M y (u y g))
      (Inv := Light) (fun x m j l => lz_many g₀ (B y) Ex (flat y) ho (hm y) (outer y) x m j l) (fun _ _ => Light.succ) v.2
    refine ⟨_ <$> q, fun g => (fixSide_map g _ q).trans (congrArg _ (hq g)), ?_, ?_⟩ <;> refine spends_map'.2 ?_
    exacts [hq'.1.mono (by omega) fun r k => ⟨k.1, Nat.mul_succ _ _ ▸ k.2⟩, hq'.2.mono le_rfl fun r k => ⟨k.1, Nat.mul_succ _ _ ▸ k.2⟩]
  · exact fun s j v => ⟨v.1,
      ups _ _ _ v.2 (Nat.mul_le_mul_left _ (Nat.le_succ j))⟩
  · exact fun _ _ _ _ => trivial
  · exact fun f s v => .of_rd g₀ ((Rd.along (flat s.1) (hl (B s.1) f s.2.2 v.2).1).comp ofCoins)
      fun g => (hl (B s.1) f s.2.2 v.2).2 _ _
  · refine fun c i v => ⟨calls_ofCoins (v i).1, calls_marks (calls_ofCoins (v i).2) ?_⟩
    rintro ((_ | _ | _ | _) | _) e <;> exact (Bool.and_eq_true_iff.1 e).2
  · have run (y g) (z : Coin.Prog (Hashed.Call (V L) ⊕ Omega) Reply Forgery) : ∀ s m, (ofCoins z).serve (W g) (y, s, m) =
        (fun r => (r.1.1, y, r.1.2, r.2)) <$> (ofCoins ((Prod.fst <$> z.serve (fun
          | .inl x, _ => (·, ()) <$> Coin.call x
          | .inr ω, _ => pure ((u y g).2.1 ω, ())) () : Coin.Prog (Hashed.Call (V L)) Hashed.Call.Reply Forgery).serve
            (host p H S (u y g) fun z => g (.inr z)) s)).serve (M y (u y g)) m := by
      induction z with
      | ret f => exact fun _ _ => rfl
      | coin n k ih => exact fun s m => congrArg (Prog.draw _) (funext fun i => ih i s m)
      | ask x k ih =>
        intro s m
        rcases x with x | ω
        · show (_ <$> _ : Common.Prog A RA _) >>= _ = _ <$> (ofCoins (Coin.Prog.bind _ _)).serve _ _
          rw [ofCoins_bind, Law.serve_bind, bind_map_left]
          exact (bind_congr fun r : (x.Reply × Rec L × Store L) × Many => ih r.1.1 r.1.2 r.2).trans (_root_.map_bind ..).symm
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
variable (S Ex)
theorem above_routed (hp : p.Ok) (a ℓ i : ℕ) (q : In) :
    Above (keeps S a hashC) calls isC 1 ((1792 + p.NC) * 4 * a + 0) ((2 ^ 48 + 4 * ℓ + 2 * p.NC) * a) (Brief a ℓ)
      (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => ofCoins (routed Ex (Hashed.sim p H S (seeded 𝒜)) i q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine (above_seeded H (Ex := Ex) (mark := isC) (hash := hashC) (out := Coin.call) (first := .draw (Common.unif Com) fun B => .draw (Common.unif Omega) fun ω => .ret (B, ω))
    (B := Prod.fst) (t := fun y => some (y.2, q.1)) (mix := fun _ _ => none) (outer := fun y => some (i, y.2, q.2.2.1))
    (last := fun _ f _ => pure f)
    (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) Costs.call (fun _ _ _ _ _ => by unfold many; rfl) (fun _ _ _ _ => trivial) nofun
    hp (fun _ _ _ _ => ⟨.const _, fun _ _ => trivial⟩)).same fun c => ?_
  unfold routed
  exact same_unif fun B => (same_unif fun k => same_unif fun ω => .refl _).trans (same_swap _ _ _)
theorem above_world (hp : p.Ok) (a ℓ j : ℕ) (B y) :
    BuiltApart (keeps S a Common.call) calls (fun _ => true) 1 ((1792 + p.NC) * 4 * a + 4 * ((1792 + p.NC) * a))
      ((2 ^ 48 + 4 * ℓ + 2 * p.NC) * a) (Brief a ℓ) (fun 𝒜 v => ofCoins (𝒜 v))
      fun 𝒜 => ofCoins (toHide Ex (Hashed.sim p H S (seeded 𝒜)) forged j B y) := by
  refine ((above_seeded H (Ex := Ex) (out := fun x => match x with | .hash x => Coin.call x | .step _ | .message .. => pure [])
    (first := .ret ()) (B := fun _ => B) (t := fun _ => none) (outer := fun _ => none)
    (mix := fun _ k => if k < j then none else some (if k = j then pure y else opened B))
    (last := fun u f g => forged Coin.call (g.order.filterMap fun κ => (g.blank κ).map fun b => (b.key u, (g.st κ).msgs)) f)
    plain_hashP ?_ (fun _ _ _ _ _ => by unfold many; rfl) trivial ?_ hp (fun B f m v => ⟨?_, fun u f => ?_⟩)).same
      fun c => ?_).apart
  · rintro (x | _ | _); exacts [Costs.call x, Costs.pure trivial, Costs.pure trivial]
  · intro _ k q e
    split at e
    · cases e
    · cases e
      exact costs_ite (Costs.pure trivial) (Costs.map.2 (Costs.unif _))
  · have r : Rd ((1792 + p.NC) * a * 1) fun k : Omega → Game.Rho =>
        m.order.filterMap fun κ => (m.blank κ).map fun b => (b.key (B, k, Ex), (m.st κ).msgs) := by
      refine Rd.list (f := fun (k : Omega → Game.Rho) κ => (m.blank κ).map fun b => (b.key (B, k, Ex), (m.st κ).msgs))
        (fun κ _ => ?_) v.2 fun _ _ e => List.filterMap_congr e
      cases m.blank κ with
      | none => exact .const _
      | some b =>
        exact (Rd.read (X := fun _ => Game.Rho) b.ω).comp fun r => some ((⟨r, Ex r, (Ex r).app b.s1 + b.s2⟩ : Key), (m.st κ).msgs)
    exact (r.comp (forged Coin.call · f)).mono (by omega)
  · exact (costs_forged _ f).le (by simpa using Nat.mul_le_mul_left 4 ((List.length_filterMap_le _ _).trans v.2))
  · unfold toHide world
    exact same_unif fun k => .refl _
theorem ans_under {G : Type} {RG : G → Type} (a) (hash : Hash RG) (t b x) : (keeps S a hash).ans (t.1 || b, t.2) x =
    routeBeside (passC hash b) ((keeps S a hashC).ans t x) := by
  rcases x with x | ω
  · refine (congrArg beyond ?_).trans (route_beyond ..).symm
    have en {X Y : Type} [Zero Y] (s : Finset X) (y : X)
        (get : ∀ {G : Type} {RG : G → Type}, s → Common.Prog (G ⊕ Real.Cell S) (Two RG Real.Cell.Value) Y)
        (e : ∀ z, routeBeside (passC hash b) (get z) = get z) : routeBeside (passC hash b) (entry s get y) = entry s get y := by
      unfold entry; split
      exacts [e _, rfl]
    rcases x with _ | x | x | _
    · simp only [Real.keeps]
      rw [← en _ _ (fun z => _root_.Quantum.own (V := Real.Cell.Value) (.inl z)) fun _ => rfl]
      simp only [routeBeside, _root_.Quantum.serve_map, Functor.map_map]
    · exact (en _ _ (fun z => _root_.Quantum.own (V := Real.Cell.Value) (.inr (.inr (.inl z)))) fun _ => rfl).symm
    · obtain ⟨c, z⟩ := t
      cases c
      · refine .trans ?_ (route_left (passC hash b) (Arith.Call.hash x) .ret).symm
        cases b
        exacts [(bind_pure _).symm, rfl]
      · rfl
    · rfl
  · show Option.elim ((t.2.filter (·.1 = ω)).map (·.2)) _ _ = routeBeside _ (Option.elim ((t.2.filter (·.1 = ω)).map (·.2)) _ _)
    cases (t.2.filter (·.1 = ω)).map (·.2) <;> rfl
theorem placed (hp : p.Ok) {G β J : Type} {RG : G → Type} (i : J → ℕ)
    {F : J → (In → Coin.Prog Arith.Call Arith.Call.Reply Forgery) → Common.Prog G RG β}
    (hF : ∀ j, RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 (F j)) :
    Solver p (fun x => pure (H x)) fun S j 𝒜 =>
      F j fun q => routed Ex (Hashed.sim p H S (seeded 𝒜)) (i j) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine fun S j a ℓ => ?_
  refine ((below_apart (above_routed H S Ex hp a ℓ (i j)) (hF j) (a' := fun _ => true) ?_ le_rfl).congr
    (fun t => (t.1.1 || t.2, t.1.2)) (fun _ v => v) fun t x _ => ans_under S a _ t.1 t.2 x).mono
      (by nlinarith) le_rfl fun _ v => v
  rintro b (x | _ | _) hx <;> cases b <;> trivial
theorem lazily : Lazily L := fun p H Ex hp =>
  ⟨fun S j a ℓ => (above_world H S Ex hp a ℓ j.1 j.2.1 j.2.2).mono (by nlinarith) le_rfl fun _ v => v,
    fun n => ⟨placed H Ex hp Prod.fst fun j : ℕ × Gyre.Online.Key => into_toStock Ex H n j.2,
      fun strong => placed H Ex hp Prod.fst fun j : ℕ × ℕ × Gyre.Online.Key => into_toMlwe Ex H strong n j.2.1 j.2.2⟩⟩
attribute [local irreducible] Dry in
theorem dry_ahead (u h h' τ τ' ς π) (m : Rec L) (a way) : Dry (Hashed.ahead p u H h h' τ τ' ς π m a way) := by
  have before (x s pub st) : Dry (Hashed.before p u H h τ τ' π m x s pub st) := by
    cases st
    case coms =>
      refine Dry.fold (fun m x => ?_) _ m
      dsimp only
      split
      exacts [(Dry.call _).bind fun _ => .pure _, .pure _]
    all_goals (simp only [Hashed.before]; exact dry_before _ _ _ _ _ _ _ _ _)
  have opt {o : Option (Game.Sim (Rec L))} (h : ∀ z ∈ o, Dry z) : Dry (o.getD (pure m)) := by
    cases o
    exacts [.pure _, h _ rfl]
  unfold Hashed.ahead
  split
  · exact .pure _
  split
  · refine Dry.fold (fun m r => ?_) _ m
    split
    exacts [(dry_steps _ _ 28).bind fun _ => .pure _, .pure _]
  all_goals first
    | refine opt fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact before _ _ _ _
    | exact .pure _
theorem drawsNothing : DrawsNothing L := by
  intro p H S u a ℓ hp
  obtain ⟨I, i0, h1, h2, hr, h4⟩ := host_facts H S hp a ℓ
  have : Fintype (Real.Cell S) := inferInstance
  have hd (g b way s) : Dry (host p H S u g (.act b way) s) := (dry_ahead H u _ _ _ _ _ _ s.1 b way).bind fun _ => .pure _
  have act (x : Hashed.Call (V L)) (hx : ¬ Hashed.oracle x) : ∃ b way, x = .act b way := by
    cases x <;> first | exact ⟨_, _, rfl⟩ | exact absurd rfl hx
  have g₀ := (Real.draws S).support_nonempty.some
  have tree (b way s) : ∃ q, Fixes (fun g => ofCoins (host p H S u g (.act b way) s)) q ∧ Undrawn q ∧ (Lazy.short ℓ b → I s →
      Tally Sum.isRight q (2 ^ 47 + 4 * ℓ) fun r => I r.2) := by
    by_cases e : Rd (2 ^ 47 + 4 * ℓ) fun g => ofCoins (host p H S u g (.act b way) s)
    · obtain ⟨q, f, d, t⟩ := dry_tree g₀ e fun g => hd g b way s
      exact ⟨q, f, d, fun _ v => t _ _ fun g => h2 u g b way s v⟩
    · obtain ⟨q, f, d, -⟩ := dry_tree g₀ (Rd.whole (L := Finset.univ.toList) (by simp) _) fun g => hd g b way s
      exact ⟨q, f, d, fun hb v => absurd ((hr u b way s hb v).comp ofCoins) e⟩
  choose q hq hq₁ hq₂ using tree
  let w : Wrap (Real.keeps (RG := Ask.Reply) S a fun x => call (Ask.hash x)) Public Forgery Forgery :=
    ⟨Rec L × Store L, .ret (u, Ideal.start, fun _ => none), fun x s => match x with
      | .act b way => q b way s
      | x => (·, s) <$> (Real.kept S a).ans () x, fun y _ => .ret y, fun _ => false⟩
  have ans (x s) (hx : Hashed.oracle x) : w.host x s = (·, s) <$> (Real.kept S a).ans () x := by
    cases x <;> first | rfl | cases hx
  refine ⟨w, fun s x hx => ⟨ans x s hx, Real.plain_ans S a () x hx⟩, trivial, fun x s => ?_, fun _ _ => trivial, fun c => ⟨?_, fun hc => ?_⟩⟩
  · by_cases hx : Hashed.oracle x
    · rw [ans x s hx]
      exact (Undrawn.of_plain (Real.plain_ans S a () x hx)).bind fun _ => trivial
    · obtain ⟨b, way, rfl⟩ := act x hx
      exact hq₁ b way s
  · refine (h4 u c).trans (.trans (.of_eq (congrArg _ (funext fun g => ?_))) (Real.whole S a _ _ _ _))
    have t : (fun x s => fixSide g (w.host x s)) = fun x s => ofCoins (host p H S u g x s) := by
      funext x s
      by_cases hx : Hashed.oracle x
      · rw [ans x s hx, h1 u g x s hx]; exact fixSide_map ..
      · obtain ⟨b, way, rfl⟩ := act x hx
        exact hq b way s g
    refine .symm ((fixSide_bind g _ _).trans ((fixSide_bind g _ _).trans ?_))
    rw [ofCoins_map, ofCoins_serve, ← t]
    exact congrArg (· >>= _) (fixSide_serve g w.host _ _)
  · have own (z : Prog (Hashed.Call (V L)) Hashed.Call.Reply Forgery) : ∀ s m N, I s → Law.Calls (!Hashed.oracle ·) z m →
        Law.Calls (fun x => !(Lazy.realAct L x).all (Lazy.short ℓ)) z 0 → (2 ^ 47 + 4 * ℓ) * m ≤ N →
        w.Own Hashed.oracle Sum.isRight z s N := by
      induction z with
      | ret y => exact fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
      | draw μ f ih => exact fun s m N v hp hg l y hy => ih y s m N v (hp y hy) (hg y hy) l
      | ask x f ih =>
        intro s m N v hp hg l
        have g0 (r) : Law.Calls (fun x => !(Lazy.realAct L x).all (Lazy.short ℓ)) (f r) 0 := by simpa using hg.2 r
        by_cases hx : Hashed.oracle x
        · exact (if_pos hx).mpr ⟨trivial, fun r => ih r s m N v (by simpa [hx] using hp.2 r) (g0 r) l⟩
        · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp [hx] at this; omega⟩
          have e (r) : Law.Calls (!Hashed.oracle ·) (f r) m := by simpa [hx] using hp.2 r
          refine (if_neg hx).mpr ?_
          obtain ⟨b, way, rfl⟩ := act x hx
          have gb : Lazy.short ℓ b := by simpa [Lazy.realAct] using hg.1
          exact spends_imp ((hq₂ b way s gb v).spends (X := (2 ^ 47 + 4 * ℓ) * m) (by rw [Nat.mul_succ] at l; omega))
            fun r N' t => ih r.1 r.2 m N' t.1 (e r.1) (g0 r.1) t.2
    exact own _ _ a _ i0 (calls_ofCoins (hc u).1) (calls_ofCoins (hc u).2) le_rfl
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {α β : Type} {S : Regs} (k : Omega → Game.Rho)
/-- The program with its calls of the hash on ω answered from k. -/
def drop : Prog (Hashed.Call (V L) ⊕ Omega) Reply α → Prog (Hashed.Call (V L)) Hashed.Call.Reply α
  | .ret a => .ret a
  | .draw μ f => .draw μ fun b => drop (f b)
  | .ask (.inl x) f => .ask x fun r => drop (f r)
  | .ask (.inr ω) f => drop (f (k ω))
def dropTree : Tree S (Hashed.Call (V L) ⊕ Omega) Reply α → Tree S (Hashed.Call (V L)) Hashed.Call.Reply α
  | .ret a => .ret a
  | .draw μ f => .draw μ fun b => dropTree (f b)
  | .ask (.inl x) f => .ask x fun r => dropTree (f r)
  | .ask (.inr ω) f => dropTree (f (k ω))
  | .act m op f => .act m op fun o => dropTree (f o)
  | .layer l f t => .layer l (fun x => drop k (f x)) (dropTree t)
theorem drop_bind (p : Prog (Hashed.Call (V L) ⊕ Omega) Reply α) (f : α → Prog (Hashed.Call (V L) ⊕ Omega) Reply β) :
    drop k (p >>= f) = drop k p >>= fun a => drop k (f a) := by
  induction p with
  | ret a => rfl
  | draw μ g ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x g ih => rcases x with x | ω; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem drop_each : ∀ (n : ℕ) (f : Fin n → Prog (Hashed.Call (V L) ⊕ Omega) Reply α), drop k (each n f) = each n fun i => drop k (f i)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [each, drop_bind, drop_each n]
    rfl
theorem shadow_drop (t : Tree S (Hashed.Call (V L) ⊕ Omega) Reply α) : ∀ ψ, (dropTree k t).shadow ψ = drop k (t.shadow ψ) := by
  induction t with
  | ret a => exact fun _ => rfl
  | draw μ f ih => exact fun ψ => congrArg (Prog.draw μ) (funext fun b => ih b ψ)
  | ask x f ih => rcases x with x | ω; exacts [fun ψ => congrArg (Prog.ask x) (funext fun r => ih r ψ), ih _]
  | act m op f ih => exact fun ψ => congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f t ih =>
    intro ψ
    simp only [dropTree, Tree.shadow, drop_bind, ih, every, bind_map_left, drop_each]
theorem alike_drop {p p' : Prog (Hashed.Call (V L) ⊕ Omega) Reply α} (h : Alike p p') : Alike (drop k p) (drop k p') := by
  induction h with
  | ret a => exact .ret a
  | ask x _ ih => rcases x with x | ω; exacts [.ask x ih, ih _]
  | map q f _ ih => exact .map q f ih
  | sure b f => exact .sure b fun b => drop k (f b)
  | split q f g => exact .split q f fun c => drop k (g c)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem caps_drop {c c' ok ok'} (e : ∀ x, c x = c' (.inl x)) (i : ∀ f, ok' f → ok (drop k f))
    {t : Tree S (Hashed.Call (V L) ⊕ Omega) Reply α} : ∀ {q d n}, t.Caps c' ok' q d n → (dropTree k t).Caps c ok q d n := by
  induction t with
  | ret a => exact fun _ => trivial
  | draw μ f ih => exact fun h b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | ω
    exacts [fun h => ⟨e x ▸ h.1, fun r => e x ▸ ih r (h.2 r)⟩, fun h => Seeded.caps_more (ih _ (h.2 _)) (Nat.sub_le _ _)]
  | act m op f ih => exact fun h => ⟨h.1, fun o => ih o (h.2 o)⟩
  | layer s f t ih => exact fun h => ⟨fun x => i _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem oracle_inl (x : Hashed.Call (V L)) : Hashed.oracle x = calls (.inl x) := by
  cases x <;> rfl
theorem stream_drop (f : Prog (Hashed.Call (V L) ⊕ Omega) Reply α) : ∀ l j j' n n', j ≤ j' → n ≤ n' →
    Stems calls (Sum.map Hashed.stem id) f l j → Law.Plain calls f n →
    Stems Hashed.oracle Hashed.stem (drop k f) (l.filterMap Sum.getLeft?) j' ∧ Law.Plain Hashed.oracle (drop k f) n' := by
  induction f with
  | ret a => exact fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  | draw => exact fun _ _ _ _ _ _ _ h => h.elim
  | ask x f ih =>
    intro l j j' n n' hj hn h h'
    rcases x with x | ω
    · have m : Hashed.stem x ∈ l.filterMap Sum.getLeft? ↔ Sum.map Hashed.stem id (.inl x) ∈ l := by simp
      have o := (oracle_inl x).trans h.1
      by_cases e : Sum.map Hashed.stem id (.inl x) ∈ l
      · have t r := ih r l j j' _ (n' - 1) hj (by omega) ((if_pos e).mp h.2 r) (h'.2.2 r)
        exact ⟨⟨o, (if_pos (m.2 e)).mpr fun r => (t r).1⟩, o, by have := h'.2.1; omega, fun r => (t r).2⟩
      · have v := (if_neg e).mp h.2
        have t r := ih r _ _ (j' - 1) _ (n' - 1) (by omega) (by omega) (v.2 r) (h'.2.2 r)
        exact ⟨⟨o, (if_neg (mt m.1 e)).mpr ⟨by omega, fun r => (t r).1⟩⟩, o, by have := h'.2.1; omega, fun r => (t r).2⟩
    · by_cases e : Sum.map Hashed.stem id (.inr ω : Hashed.Call (V L) ⊕ Omega) ∈ l
      · exact ih _ l j j' _ n' hj (by omega) ((if_pos e).mp h.2 _) (h'.2.2 _)
      · exact ih _ (.inr ω :: l) (j - 1) j' _ n' (by omega) (by omega) (((if_neg e).mp h.2).2 _) (h'.2.2 _)
theorem calls_drop {c : Hashed.Call (V L) → Bool} {c' : Hashed.Call (V L) ⊕ Omega → Bool} (e : ∀ x, c x = c' (.inl x))
    (f : Prog (Hashed.Call (V L) ⊕ Omega) Reply α) : ∀ n, Law.Calls c' f n → Law.Calls c (drop k f) n := by
  induction f with
  | ret a => exact fun _ _ => trivial
  | draw μ g ih => exact fun n h b hb => ih b n (h b hb)
  | ask x g ih =>
    rcases x with x | ω
    exacts [fun n h => ⟨e x ▸ h.1, fun r => e x ▸ ih r _ (h.2 r)⟩, fun n h => Law.calls_mono (ih _ _ (h.2 _)) (Nat.sub_le _ _)]
theorem coins_seeded (𝒜 : Adversary L) (u : Public) : ofCoins (seeded 𝒜 u) = drop u.2.1 (ofCoins (𝒜 (u.1, u.2.2))) := by
  unfold seeded
  generalize 𝒜 (u.1, u.2.2) = z
  induction z with
  | ret a => rfl
  | coin n f ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x f ih => rcases x with x | ω; exacts [congrArg (Prog.ask x) (funext ih), ih _]
/-- The adversary of the game in which the hash on ω is an input. -/
def whole' (A : Foe L) : Real.Foe L := ⟨A.S, A.start, fun u => dropTree u.2.1 (A.tree (u.1, u.2.2))⟩
theorem counts_whole {A : Foe L} {j q d h a} (n : Counts A j q d h a) : Real.Counts (whole' A) j q d h a :=
  have i (k) (f : Prog _ Reply A.S.V) (v : Stream calls (Sum.map Hashed.stem id) j f ∧ Marked (calls (L := L)) (· matches .inl (.hash _)) f) :
      Stream Hashed.oracle Hashed.stem j (drop k f) ∧ Marked (Hashed.oracle (L := L)) (· matches .hash _) (drop k f) :=
    have t := stream_drop k f [] 1 1 j j le_rfl le_rfl v.1.1 v.1.2
    ⟨t, ⟨j, t.2⟩, calls_drop k (by rintro (_ | _ | _ | _) <;> rfl) f 1 v.2.2⟩
  ⟨⟨n.1.1, fun _ => caps_drop _ oracle_inl (i _) (n.1.2 _)⟩,
    ⟨n.2.1, fun _ => caps_drop _ (fun x => congrArg (!·) (oracle_inl x)) (i _) (n.2.2 _)⟩⟩
theorem enters : Enters L := by
  intro p H Ex S A
  obtain ⟨_, g, ⟨n, st⟩, all, -⟩ := real_claims.2 p H Ex S (whole' A)
  let host : (x : Hashed.Call (V L) ⊕ Omega) → Public × g.σ → Prog Bytes (fun _ => Common.Out) (Reply x × Public × g.σ)
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> g.host x s.2
    | .inr ω, s => .ret (s.1.2.1 ω, s)
  have run (u) (z : Prog (Hashed.Call (V L) ⊕ Omega) Reply Forgery) : ∀ s, z.serve host (u, s) =
      (fun r => (r.1, u, r.2)) <$> (drop u.2.1 z).serve g.host s := by
    induction z with
    | ret a => exact fun _ => rfl
    | draw μ f ih => exact fun s => congrArg (Prog.draw μ) (funext fun b => ih b s)
    | ask x f ih =>
      intro s
      rcases x with x | ω
      · show (_ <$> g.host x s) >>= _ = _ <$> (g.host x s >>= _)
        rw [bind_map_left, _root_.map_bind]
        exact bind_congr fun r => ih r.1 r.2
      · exact ih _ s
  refine ⟨_, ⟨Public × g.σ, (fun y => ((y.1.1, y.1.2.2), y)) <$> g.first, host, fun f s => g.last f s.2⟩, ⟨n, ?_⟩, fun c => ?_, rfl⟩
  · rintro (x | ω) s hx
    · obtain ⟨f, hf, e⟩ := st x s.2 ((oracle_inl x).trans hx)
      exact ⟨f, hf, by simp only [host, e, Functor.map_map]⟩
    · exact ⟨.ret (s.1.2.1 ω), trivial, rfl⟩
  · rw [all]
    simp only [Game.chance, bind_map_left, run, coins_seeded]
variable (L) in
theorem whole : Whole L := ⟨enters, lazily, drawsNothing, standsApart, fun p H Ex A j q d h a passes hp hL n =>
  A.joined (fun f => Stream calls (Sum.map Hashed.stem id) j f ∧ Marked (calls (L := L)) (· matches .inl (.hash _)) f) n
    (fun _ _ v => v.1.2) fun B c _ nB plays =>
    real_claims.1 p H Ex (whole' B) (seeded c) j q d h a passes hp hL (counts_whole nB) fun u => by
      rw [coins_seeded]
      exact (alike_drop _ (plays _)).trans (by rw [show (whole' B).shadow u = _ from shadow_drop _ _ _]; exact .refl _)⟩
end Gyre.Async.Quantum.HashedSeeded
