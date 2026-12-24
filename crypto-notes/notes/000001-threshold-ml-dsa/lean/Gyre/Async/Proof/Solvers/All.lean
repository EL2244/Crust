import Gyre.Async.Proof.Solvers.Above
import Gyre.Async.Quantum.Proof.Attackers.ApartTools
import Gyre.Async.Quantum.Proof.Attackers.LazyDealing
import Gyre.Async.Quantum.Proof.Attackers.LazyFields
import Gyre.Async.Quantum.Proof.Attackers.LazyIdeal
import Gyre.Async.Quantum.Proof.Attackers.LazyKept
import Gyre.Async.Quantum.Proof.Attackers.LazyMine
import Gyre.Async.Quantum.Proof.Attackers.LazyOthers
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Quantum Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Claim Gyre.Async.Digests Classical Common Gyre.Async.Rule Gyre.Async.Quantum.Ideal
theorem _root_.Quantum.Above.same {I Q A α β C : Type} {R : Q → Type} {RA : A → Type} {K : Keeps R RA} {o mark k n₁ n₂}
    {P : C → Prop} {view : C → I → Common.Prog Q R α} {S S' : C → Common.Prog A RA β} (u : Above K o mark k n₁ n₂ P view S)
    (e : ∀ c, Same (S' c) (S c)) : Above K o mark k n₁ n₂ P view S' :=
  let ⟨w, ok, h⟩ := u; ⟨w, ok, fun c => ⟨(e c).trans (h c).1, (h c).2⟩⟩
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {p : Game.Setup L} (H : Bytes → Common.Out) (S : Game.Inputs L)
  (Ex : Game.Rho → Arith.Mat)
theorem host_up (u g x s j) (hx : ¬ oracle x) (v : Up s j) :
    Cost (host p H S u g x s) (1792 + p.NC) fun r => Up r.2 (j + 1) :=
  Lazy.spends_and (host_act p H S u g x s j hx v.1) (Lazy.host_keeps (I := fun σ => ∀ x ∈ σ.procs, Lazy.Keep.Inv x)
    (fun _ _ _ _ _ _ _ _ _ k e => (Lazy.ideal_move k e).1) g x s hx v.2)
theorem host_reads (hp : p.Ok) {ℓ} (u b s j) (hb : Lazy.short ℓ b) (v : Up s j) :
    Rd (2 ^ 53 + 4 * ℓ) fun g => host p H S u g (.old (.act b)) s :=
  Lazy.host_rd ⟨Lazy.dealing, Lazy.mine, Lazy.others L, Lazy.fields L, fun c d x s st => Lazy.gate_tab c d x s st 1⟩ hp s nofun hb
    fun x hx => Lazy.held hp (v.2 x hx)
theorem relay_act {σ : Type} {f f' : (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)} (b xs m)
    (e : ∀ c, named p xs b = some c → f (.old (.act c)) m = f' (.old (.act c)) m) :
    nest (relay p) f (.old (.act b)) (xs, m) = nest (relay p) f' (.old (.act b)) (xs, m) := by
  show _ <$> Coin.Prog.serve _ ((named p xs b).elim _ _) _ = _ <$> Coin.Prog.serve _ ((named p xs b).elim _ _) _
  cases hb : named p xs b with
  | none => rfl
  | some c =>
    show _ <$> Coin.Prog.bind (f (.old (.act c)) m) _ = _ <$> Coin.Prog.bind (f' (.old (.act c)) m) _
    rw [e c hb]
    rfl
theorem host_seed (B k k' g b) (s : List (Proc ℕ (V L)) × Rec L) (e : ∀ ω ∈ pts p s b, k' ω = k ω) :
    host p H S (B, k', Ex) g (.old (.act b)) s = host p H S (B, k, Ex) g (.old (.act b)) s :=
  relay_act b s.1 s.2 fun c hc => SeedReads.answer_seed p B Ex H _ _ _ _ _ s.2 c (by simpa only [pts, hc, Option.map_some, Option.getD_some] using e)
theorem sim_draws (u c) : Same (ofCoins (p.sim H S (wrap p c) u)) (.draw (draws S) fun g =>
    ofCoins ((fun r => r.1) <$> (c u).serve (host p H S u g) ([], start))) := by
  refine (same_draws S fun g => Prod.fst <$> (wrap p c u).serve (answerOn p H S u g) start).trans (.of_eq ?_)
  simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
theorem mark_rd (B m l f) : Rd p.NG fun k : Omega → Game.Rho => Strong.mark p (B, k, Ex) H m l f := by
  refine (Rd.list (L := List.range p.NG) (f := fun (k : Omega → Game.Rho) j => m.keys.reverse[j]?.map fun κ => k (m.ω κ)) (n := 1)
    (fun j _ => ?_) (by simp) fun k k' e => ?_).mono (Nat.mul_one _).le
  · cases m.keys.reverse[j]? with
    | none => exact .const _
    | some κ => exact (Rd.read (X := fun _ => Game.Rho) (m.ω κ)).comp some
  · have t : (fun j => j < p.NG ∧ Strong.Fresh (B, k, Ex) H m l f j) = fun j => j < p.NG ∧ Strong.Fresh (B, k', Ex) H m l f j := by
      funext j
      refine propext (and_congr_right fun hj => exists_congr fun κ => and_congr_right fun hκ => ?_)
      have := e j (List.mem_range.2 hj)
      simp only [hκ, Option.map_some, Option.some.injEq] at this
      simp only [Public.key, this]
    unfold Strong.mark
    simp only [t]
attribute [local irreducible] many
theorem above_routed (hp : p.Ok) (a ℓ i : ℕ) (q : In) :
    Above (keeps p S a hashC) calls isC 1 ((1792 + p.NC) * 4 * a + 0) ((2 ^ 54 + 4 * ℓ + 2 * p.NC) * a + p.NG) (Brief a ℓ)
      (fun 𝒜 v => ofCoins (𝒜 v)) fun 𝒜 => ofCoins (routed Ex (p.sim H S (wrap p (seeded 𝒜))) i q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine (above_seeded (mark := isC) (hash := hashC) (out := Coin.call) (first := .draw (Common.unif Com) fun B => .draw (Common.unif Omega) fun ω => .ret (B, ω))
    (B := Prod.fst) (t := fun y => some (y.2, q.1)) (mix := fun _ _ => none) (outer := fun y => some (i, y.2, q.2.2.1))
    (view := id) (h := host p H S) (fin := fun _ f _ => f) (last := fun _ f _ => pure f) (sim := fun c => p.sim H S (wrap p c))
    (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) Costs.call (fun _ _ _ _ _ => by unfold many; rfl) (fun _ _ _ _ => trivial) nofun
    (fun u => host_call p H S u a) (host_up H S) ⟨inv_start, nofun⟩ (host_reads H S hp) (host_seed H S Ex)
    (fun _ _ _ _ _ => ⟨.const _, fun _ _ => trivial⟩) (sim_draws H S)).same fun c => ?_
  unfold routed
  exact same_unif fun B => (same_unif fun k => same_unif fun ω => .refl _).trans (same_swap _ _ _)
theorem above_world {σ : Type} {s₀ : σ} {view : σ → List (Proc ℕ (V L)) × Rec L}
    {h : Public → ((z : Ideal.Cell S) → z.Value) → (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)}
    {fin : Public → Forgery → σ → Forgery} {sim : Adv L → User} {test : Test} {a ℓ l : ℕ} (j B y)
    (h1 : ∀ u g x s, oracle x → ofCoins (h u g x s) = (·, s) <$> fixSide g ((kept p S a).ans (dealings (view s).1) x))
    (h2 : ∀ u g x s j, ¬ oracle x → Up (view s) j → Cost (h u g x s) (1792 + p.NC) fun r => Up (view r.2) (j + 1))
    (h3 : Up (view s₀) 0)
    (hr : ∀ u b s j, Lazy.short ℓ b → Up (view s) j → Rd (2 ^ 53 + 4 * ℓ) fun g => h u g (.old (.act b)) s)
    (hs : ∀ B k k' g b s, (∀ ω ∈ pts p (view s) b, k' ω = k ω) →
      h (B, k', Ex) g (.old (.act b)) s = h (B, k, Ex) g (.old (.act b)) s)
    (hf : ∀ B f s, Rd p.NG fun k : Omega → Game.Rho => fin (B, k, Ex) f s)
    (ht : ∀ ks f, Costs (test Coin.call ks f) (0 + l * ks.length) fun _ => True)
    (h4 : ∀ u c, Same (ofCoins (sim c u)) (.draw (draws S) fun g =>
      ofCoins ((fun r => fin u r.1 r.2) <$> (c u).serve (h u g) s₀))) :
    BuiltApart (keeps p S a Common.call) calls (fun _ => true) 1 ((1792 + p.NC) * 4 * a + l * ((1792 + p.NC) * a))
      ((2 ^ 54 + 4 * ℓ + 2 * p.NC) * a + p.NG) (Brief a ℓ) (fun 𝒜 v => ofCoins (𝒜 v))
      fun 𝒜 => ofCoins (toHide Ex (sim (seeded 𝒜)) test j B y) := by
  refine ((above_seeded (out := fun x => match x with | .hash x => Coin.call x | .step _ | .message .. => pure [])
    (first := .ret ()) (B := fun _ => B) (t := fun _ => none) (outer := fun _ => none)
    (mix := fun _ k => if k < j then none else some (if k = j then pure y else opened B))
    (last := fun u f g => test Coin.call (g.order.filterMap fun κ => (g.blank κ).map fun b => (b.key u, (g.st κ).msgs)) f)
    plain_hashP ?_ (fun _ _ _ _ _ => by unfold many; rfl) trivial ?_ h1 h2 h3 hr hs (fun B f s m v => ⟨?_, fun u f => ?_⟩) h4).same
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
    exact (Rd.comp₂ (test Coin.call) r (hf B f s)).mono (by omega)
  · exact (ht _ f).le (by simpa using Nat.mul_le_mul_left l ((List.length_filterMap_le _ _).trans v.2))
  · unfold toHide world
    exact same_unif fun k => .refl _
theorem ans_under {G : Type} {RG : G → Type} (a) (hash : Hash RG) (t b x) : (keeps p S a hash).ans ((t.1.1, t.1.2 || b), t.2) x =
    routeBeside (passC hash b) ((keeps p S a hashC).ans t x) := by
  rcases x with x | ω
  · refine (congrArg beyond ?_).trans (route_beyond ..).symm
    have en {X Y : Type} [Zero Y] (s : Finset X) (f : s → Ideal.Cell S) (c : ∀ z, (f z).Value = Y) {γ : Type} (φ : Y → γ) (y : X)
        (get : ∀ {G : Type} {RG : G → Type}, s → Common.Prog (G ⊕ Ideal.Cell S) (Two RG Cell.Value) Y)
        (e : ∀ z, routeBeside (passC hash b) (get z) = get z) :
        φ <$> entry s get y = routeBeside (passC hash b) (φ <$> entry s get y) := by
      have : routeBeside (passC hash b) (entry s get y) = entry s get y := by
        unfold entry; split
        exacts [e _, rfl]
      rw [← this]
      simp only [routeBeside, _root_.Quantum.serve_map, Functor.map_map]
    rcases x with (x | _ | x | x) | x | _
    · simp only [Ideal.keeps]
      split <;> first | rfl | exact en _ (fun z => .inl z) (fun _ => rfl) _ _ (fun z => _root_.Quantum.own (V := Cell.Value) (.inl z)) fun _ => rfl
    · rfl
    · obtain ⟨⟨ds, c⟩, z⟩ := t
      cases c
      · refine .trans ?_ (route_left (passC hash b) (Arith.Call.hash x) .ret).symm
        cases b
        exacts [(bind_pure _).symm, rfl]
      · rfl
    · rfl
    · exact en _ (fun z => .inr (.inr (.inl z))) (fun _ => rfl) _ _ (fun z => _root_.Quantum.own (V := Cell.Value) (.inr (.inr (.inl z)))) fun _ => rfl
    · rfl
  · show Option.elim ((t.2.filter (·.1 = ω)).map (·.2)) _ _ = routeBeside _ (Option.elim ((t.2.filter (·.1 = ω)).map (·.2)) _ _)
    cases (t.2.filter (·.1 = ω)).map (·.2) <;> rfl
theorem _root_.Quantum.RunsInto.after {I Q G Y α β : Type} {R : Q → Type} {RG : G → Type} {o pass c m}
    {F : Y → (I → Coin.Prog Q R α) → Common.Prog G RG β} {pre : Common.Prog G RG Y} (hp : Bills pre m fun _ => True)
    (u : ∀ y, RunsInto o pass 0 c 0 0 (F y)) : RunsInto o pass m c 0 0 fun q => pre >>= fun y => F y q := by
  choose w ok e using u
  refine ⟨⟨(y : Y) × (w y).σ, pre >>= fun y => (fun r => (r.1, ⟨y, r.2⟩)) <$> (w y).first,
    fun x s => (fun r => (r.1, ⟨s.1, r.2⟩)) <$> (w s.1).host x s.2, fun a s => (w s.1).last a s.2,
    fun s => (w s.1).stop s.2, fun s j => (w s.1).Inv s.2 j⟩,
    ⟨fun x s hx => by dsimp only; rw [(ok s.1).call x _ hx, Functor.map_map],
      hp.bind (m := 0) fun y _ => Bills.map.2 (ok y).first, fun x s j hx h => Bills.map.2 ((ok s.1).host x _ j hx h),
      fun s j h => (ok s.1).mono _ j h, fun a s j h => (ok s.1).last a _ j h⟩, fun q => ?_⟩
  have key (y) (z : Common.Prog Q R α) : ∀ s : (w y).σ, z.serve (fun x (s : (y : Y) × (w y).σ) =>
      (fun r => (r.1, (⟨s.1, r.2⟩ : (y : Y) × (w y).σ))) <$> (w s.1).host x s.2) ⟨y, s⟩ =
        (fun r => (r.1, ⟨y, r.2⟩)) <$> z.serve (w y).host s := by
    induction z with
    | ret a => exact fun _ => rfl
    | draw μ k ih => exact fun s => congrArg (Prog.draw μ) (funext fun b => ih b s)
    | ask x k ih =>
      intro s
      change (_ <$> _ : Common.Prog _ _ _) >>= _ = _ <$> (_ >>= _ : Common.Prog _ _ _)
      rw [bind_map_left, _root_.map_bind]
      exact bind_congr fun r => ih _ _
  refine ((Same.refl pre).bind fun y => e y q).trans (.of_eq ?_)
  unfold Code'.run
  simp only [LawfulMonad.bind_assoc, bind_map_left, key]
  rfl
theorem into_reduce (n pre Z m) (pk : Gyre.Online.Key) :
    RunsInto isC (passC fun x => pure (H x)) m 1 0 0 fun q : In → Coin.Prog Arith.Call Arith.Call.Reply Forgery =>
      back (LowBits.reduce (.plain H Ex) pre Z m (Gyre.Online.toStock (.plain H Ex) n (Circuit.toOnline H Ex (curry q))) pk) := by
  have c : ∀ m, (each m fun _ => LowBits.probe (.plain H Ex) pre pk).Calls (fun _ => true) m := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      have one : (LowBits.probe (.plain H Ex) pre pk).Calls (fun _ => true) 1 := fun _ => ⟨le_rfl, fun r => by cases r <;> trivial⟩
      rw [each]
      refine Common.Prog.Calls.mono (Common.Prog.Calls.bind (b := m + 0) one fun _ => Common.Prog.Calls.bind ih fun _ => ?_) (by omega)
      trivial
  obtain ⟨w, ok, e⟩ := RunsInto.after (bills_back (c m)) fun rows =>
    into_toStock Ex H n (pk.1, pk.2 + Common.modq (Z.solve (List.ofFn rows).reduceOption))
  exact ⟨w, ok, fun q => (Same.of_eq (back_bind _ _)).trans (e q)⟩
theorem placed (hp : p.Ok) {G β J : Type} {RG : G → Type} {f : ℕ} (i : J → ℕ)
    {F : J → (In → Coin.Prog Arith.Call Arith.Call.Reply Forgery) → Common.Prog G RG β}
    (hF : ∀ j, RunsInto isC (passC fun x => pure (H x)) f 1 0 0 (F j)) :
    Solver p f (fun x => pure (H x)) fun S j 𝒜 =>
      F j fun q => routed Ex (p.sim H S (wrap p (seeded 𝒜))) (i j) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine fun S j a ℓ => ?_
  refine ((below_apart (above_routed H S Ex hp a ℓ (i j)) (hF j) (a' := fun _ => true) ?_ le_rfl).congr
    (fun t => ((t.1.1.1, t.1.1.2 || t.2), t.1.2)) (fun _ v => v) fun t x _ => ans_under S a _ t.1 t.2 x).mono
      (by nlinarith) le_rfl fun _ v => v
  rintro b (x | _ | _) hx <;> cases b <;> trivial
variable (L) in
theorem lazily : Lazily L := fun p H Ex hp => by
  refine ⟨fun S j a ℓ => (above_world S Ex (view := id) (fin := fun _ f _ => f) (sim := fun c => p.sim H S (wrap p c)) j.1 j.2.1 j.2.2
      (fun u => host_call p H S u a) (host_up H S) ⟨inv_start, nofun⟩ (host_reads H S hp) (host_seed H S Ex)
      (fun _ _ _ => .const _) costs_forged (sim_draws H S)).mono (by nlinarith) le_rfl fun _ v => v,
    fun S j a ℓ => (above_world S Ex (s₀ := (([], Ideal.start), [])) (view := Prod.fst)
      (h := fun u g => nest (host p H S u g) Strong.noted) (fin := fun u f s => Strong.mark p u H s.1.2 s.2 f)
      (sim := fun c => Strong.marker p H S (wrap p c)) j.1 j.2.1 j.2.2 (fun u => noted_call p H S u a)
      (fun u g x s j hx v => Cost.map (cost_noted (host_up H S u g x s.1 j hx v) s.2)) ⟨inv_start, nofun⟩
      (fun u b s j hb v => (host_reads H S hp u b s.1 j hb v).factor fun t t' e => by simp only [nest, e])
      (fun B k k' g b s e => by simp only [nest, host_seed H S Ex B k k' g b s.1 e])
      (fun B f s => mark_rd H Ex B _ _ f) costs_marked fun u c => ?_).mono (by nlinarith) le_rfl fun _ v => v,
    fun n => ⟨placed H Ex hp Prod.fst fun j : ℕ × Gyre.Online.Key => into_toStock Ex H n j.2,
      fun pre Z m => placed H Ex hp Prod.fst fun j : ℕ × Gyre.Online.Key => into_reduce H Ex n pre Z m j.2,
      fun strong => placed H Ex hp Prod.fst fun j : ℕ × ℕ × Gyre.Online.Key => into_toMlwe Ex H strong n j.2.1 j.2.2⟩⟩
  refine (marker_draws p H S u _).trans (.of_eq ?_)
  simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
end Gyre.Async.Solvers
