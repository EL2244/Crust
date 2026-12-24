import Gyre.Async.Proof.Solvers.All
import Gyre.Async.Statement.Undrawn
/-! # The simulator draws nothing of its own: the proof -/
set_option linter.unusedSectionVars false
open Common Quantum
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Classical Gyre.Async.Quantum
open Gyre.Async.Quantum.Ideal
section
variable {Q A Z α β σ : Type} {R : Q → Type} {RA : A → Type} {W : Z → Type}
theorem Undrawn.bind {p : Prog Q R α} {f : α → Prog Q R β} (u : Undrawn p) (v : ∀ a, Undrawn (f a)) : Undrawn (p >>= f) := by
  induction p with
  | ret a => exact v a
  | draw => exact u.elim
  | ask x k ih => exact fun r => ih r (u r)
theorem Undrawn.up {p : Prog A RA α} (u : Undrawn p) : Undrawn (up p : Prog (A ⊕ Z) (Two RA W) α) := by
  induction p with
  | ret a => trivial
  | draw => exact u.elim
  | ask x k ih => exact fun r => ih r (u r)
theorem Undrawn.of_plain {o} {p : Prog Q R α} : ∀ {k}, Law.Plain o p k → Undrawn p := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw => exact fun h => h.elim
  | ask x f ih => exact fun h r => ih r (h.2.2 r)
def Dry (p : Coin.Prog Q R α) : Prop := Undrawn (ofCoins p)
theorem Dry.bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} (u : Dry p) (v : ∀ a, Dry (f a)) : Dry (p >>= f) := by
  unfold Dry; rw [show p >>= f = p.bind f from rfl, ofCoins_bind]; exact Undrawn.bind u v
theorem Dry.pure (a : α) : Dry (Pure.pure a : Coin.Prog Q R α) := trivial
theorem Dry.call (x : Q) : Dry (Coin.call x : Coin.Prog Q R _) := fun _ => trivial
theorem Dry.fold {γ : Type} {f : α → γ → Coin.Prog Q R α} (hf : ∀ a x, Dry (f a x)) : ∀ (l : List γ) a, Dry (l.foldlM f a)
  | [], _ => trivial
  | x :: l, a => by rw [List.foldlM_cons]; exact (hf a x).bind fun b => Dry.fold hf l b
theorem Dry.serve {h : (x : Q) → σ → Coin.Prog A RA (R x × σ)} (hh : ∀ x s, Dry (h x s)) {p : Coin.Prog Q R α} :
    Dry p → ∀ s, Dry (p.serve h s) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | coin => exact fun u => u.elim
  | ask x k ih => exact fun u s => (hh x s).bind fun r => ih r.1 (u r.1) r.2
theorem dry_tree (g₀ : (z : Z) → W z) : ∀ {n} {f : ((z : Z) → W z) → Prog A RA α}, Rd n f → (∀ g, Undrawn (f g)) →
    ∃ p, Fixes f p ∧ Undrawn p ∧ ∀ c P, (∀ g, Bills (f g) c P) → Tally Sum.isRight p n P
  | n, f, h, d => by
    have flat (h : ∀ τ τ', f τ = f τ') : ∃ p, Fixes f p ∧ Undrawn p ∧ ∀ c P, (∀ g, Bills (f g) c P) → Tally Sum.isRight p n P :=
      ⟨up (f g₀), fun g => (fixSide_up g _).trans (h _ _), (d g₀).up,
        fun c P t => spends_imp (spends_up_side (t g₀) n) fun _ _ v => v.1⟩
    match n, h with
    | 0, h => exact flat h
    | n + 1, .inl h => exact flat h
    | n + 1, .inr ⟨i, h⟩ =>
      choose p hp using fun a => dry_tree g₀ (h a) fun g => d _
      exact ⟨.ask (.inr i) p, fun g => ((hp (g i)).1 g).trans (congrArg f (Function.update_eq_self i g)), fun a => (hp a).2.1,
        fun c P t => And.intro (by simp) fun a => (hp a).2.2 c P fun g => t _⟩
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {p : Game.Setup L} {H : Bytes → Common.Out} {S : Game.Inputs L} {u : Public}
theorem dry_steps (κ i : ℕ) : ∀ n, Dry (steps κ i n)
  | 0 => trivial
  | n + 1 => (Dry.call _).bind fun _ => (dry_steps κ i n).bind fun _ => trivial
attribute [local irreducible] Dry in
theorem dry_before (τ τ' υ π) (m : Rec L) (x s pub st) : Dry (p.before u H τ τ' υ π m x s pub st) := by
    cases st
    case w r =>
      simp only [Setup.before]
      split
      exacts [(Dry.call _).bind fun _ => (dry_steps _ _ 3).bind fun _ => .pure _, .pure _]
    case coms =>
      refine Dry.fold (fun m x => ?_) _ m
      dsimp only
      split
      exacts [(Dry.call _).bind fun _ => .pure _, .pure _]
    case rho =>
      simp only [Setup.before]
      split
      exacts [(Dry.call _).bind fun _ => (Dry.call _).bind fun _ => .pure _, .pure _]
    all_goals exact .pure _
attribute [local irreducible] Dry in
theorem dry_ahead (τ τ' υ ς π) (m : Rec L) (a) : Dry (p.ahead u H τ τ' υ ς π m a) := by
  have opt {o : Option (Game.Sim (Rec L))} (h : ∀ z ∈ o, Dry z) : Dry (o.getD (pure m)) := by
    cases o
    exacts [.pure _, h _ rfl]
  unfold Setup.ahead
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
      exact dry_before _ _ _ _ _ _ _ _ _
    | exact .pure _
theorem dry_host (g b) (s : List (Proc ℕ (V L)) × Rec L) : Dry (host p H S u g (.old (.act b)) s) := by
  obtain ⟨xs, m⟩ := s
  refine Dry.bind ?_ fun _ => trivial
  show Dry (Coin.Prog.serve _ ((named p xs b).elim _ _) _)
  cases named p xs b with
  | none => trivial
  | some c => exact Dry.bind ((dry_ahead _ _ _ _ _ m c).bind fun _ => trivial) fun _ => trivial
theorem undrawn_of {σ : Type} (a ℓ : ℕ) {s₀ : σ} {view : σ → List (Proc ℕ (V L)) × Rec L}
    {h : ((z : Ideal.Cell S) → z.Value) → (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)} {fin : Forgery → σ → Forgery}
    {F : Adv L → Game.Sim Forgery}
    (h1 : ∀ g x s, Rule.oracle x → ofCoins (h g x s) = (·, s) <$> fixSide g ((kept p S a).ans (dealings (view s).1) x))
    (h2 : ∀ g x s j, ¬ Rule.oracle x → Up (view s) j → Cost (h g x s) (1792 + p.NC) fun r => Up (view r.2) (j + 1))
    (h3 : Up (view s₀) 0) (hr : ∀ b s j, Lazy.short ℓ b → Up (view s) j → Rd (2 ^ 53 + 4 * ℓ) fun g => h g (.old (.act b)) s)
    (hd : ∀ g b s, Dry (h g (.old (.act b)) s))
    (h4 : ∀ c, Same (ofCoins (F c)) (.draw (draws S) fun g => ofCoins ((fun r => fin r.1 r.2) <$> (c u).serve (h g) s₀))) :
    ∃ w : Wrap (Ideal.keeps (RG := Ask.Reply) p S a fun x => call (Ask.hash x)) Public Forgery Forgery,
      w.Ok Rule.oracle (· matches .hash _) 1 ∧ Undrawn w.first ∧ (∀ x s, Undrawn (w.host x s)) ∧ (∀ y s, Undrawn (w.last y s)) ∧
      ∀ 𝒜 : Adv L, Same (ofCoins (F 𝒜)) (w.run fun v => ofCoins (𝒜 v)) ∧
        (Lazy.Brief L Rule.oracle (Lazy.oldAct L) a ℓ 𝒜 → w.Reads Rule.oracle (fun v => ofCoins (𝒜 v)) ((2 ^ 53 + 4 * ℓ) * a)) := by
  have g₀ := (draws S).support_nonempty.some
  have tree (b s) : ∃ q, Fixes (fun g => ofCoins (h g (.old (.act b)) s)) q ∧ Undrawn q ∧ ∀ j, Lazy.short ℓ b → Up (view s) j →
      Tally Sum.isRight q (2 ^ 53 + 4 * ℓ) fun r => Up (view r.2) (j + 1) := by
    by_cases e : Rd (2 ^ 53 + 4 * ℓ) fun g => ofCoins (h g (.old (.act b)) s)
    · obtain ⟨q, f, d, t⟩ := dry_tree g₀ e fun g => hd g b s
      exact ⟨q, f, d, fun j _ v => t _ _ fun g => h2 g _ s j nofun v⟩
    · obtain ⟨q, f, d, -⟩ := dry_tree g₀ (Rd.whole (L := Finset.univ.toList) (by simp) _) fun g => hd g b s
      exact ⟨q, f, d, fun j hb v => absurd ((hr b s j hb v).comp ofCoins) e⟩
  choose q hq hq₁ hq₂ using tree
  let w : Wrap (Ideal.keeps (RG := Ask.Reply) p S a fun x => call (Ask.hash x)) Public Forgery Forgery :=
    ⟨σ, .ret (u, s₀), fun x s => match x with
      | .old (.act b) => q b s
      | x => (·, s) <$> (kept p S a).ans (dealings (view s).1) x, fun y s => .ret (fin y s), fun s => (dealings (view s).1, false)⟩
  have ans (x s) (hx : Rule.oracle x) : w.host x s = (·, s) <$> (kept p S a).ans (dealings (view s).1) x := by
    rcases x with (_ | _ | _ | _) | _ | _ <;> first | rfl | cases hx
  refine ⟨w, fun s x hx => ⟨ans x s hx, plain_ans p S a _ x hx⟩, trivial, fun x s => ?_, fun _ _ => trivial, fun c => ⟨?_, fun hc => ?_⟩⟩
  · by_cases hx : Rule.oracle x
    · rw [ans x s hx]
      exact (Undrawn.of_plain (plain_ans p S a _ x hx)).bind fun _ => trivial
    · obtain ⟨b, rfl⟩ := Lazy.act_of hx
      exact hq₁ b s
  · refine (h4 c).trans (.trans (.of_eq (congrArg _ (funext fun g => ?_))) (Ideal.whole p S a _ _ _ _))
    have t : (fun x s => fixSide g (w.host x s)) = fun x s => ofCoins (h g x s) := by
      funext x s
      by_cases hx : Rule.oracle x
      · rw [ans x s hx, h1 g x s hx]; exact fixSide_map ..
      · obtain ⟨b, rfl⟩ := Lazy.act_of hx
        exact hq b s g
    refine .symm ((fixSide_bind g _ _).trans ((fixSide_bind g _ _).trans ?_))
    rw [ofCoins_map, ofCoins_serve, ← t]
    exact congrArg (· >>= _) (fixSide_serve g w.host _ _)
  · have own (z : Prog (Call₂ (V L)) Call₂.Reply Forgery) : ∀ s j m N, Up (view s) j → Law.Calls (!Rule.oracle ·) z m →
        Law.Calls (fun x => !(Lazy.oldAct L x).all (Lazy.short ℓ)) z 0 → j + m ≤ a → (2 ^ 53 + 4 * ℓ) * m ≤ N →
        w.Own Rule.oracle Sum.isRight z s N := by
      have fits (s j) (v : Up (view s) j) (k : j ≤ a) := And.intro ((length_dealings _).trans_le (v.1.1.1.trans k))
        (small_dealings v.1.2.1)
      induction z with
      | ret y => exact fun s j m N v _ _ k _ => ⟨fits s j v (by omega), trivial⟩
      | draw μ f ih => exact fun s j m N v hp hg k l y hy => ih y s j m N v (hp y hy) (hg y hy) k l
      | ask x f ih =>
        intro s j m N v hp hg k l
        have g0 (r) : Law.Calls (fun x => !(Lazy.oldAct L x).all (Lazy.short ℓ)) (f r) 0 := by simpa using hg.2 r
        by_cases hx : Rule.oracle x
        · exact (if_pos hx).mpr ⟨fits s j v (by omega), fun r => ih r s j m N v (by simpa [hx] using hp.2 r) (g0 r) k l⟩
        · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hp.1; simp [hx] at this; omega⟩
          have e (r) : Law.Calls (!Rule.oracle ·) (f r) m := by simpa [hx] using hp.2 r
          refine (if_neg hx).mpr ?_
          obtain ⟨b, rfl⟩ := Lazy.act_of hx
          have gb : Lazy.short ℓ b := by simpa [Lazy.oldAct] using hg.1
          exact spends_imp ((hq₂ b s j gb v).spends (X := (2 ^ 53 + 4 * ℓ) * m) (by rw [Nat.mul_succ] at l; omega))
            fun r N' t => ih r.1 r.2 (j + 1) m N' t.1 (e r.1) (g0 r.1) (by omega) t.2
    exact own _ s₀ 0 a _ h3 (calls_ofCoins (hc u).1) (calls_ofCoins (hc u).2) (by omega) le_rfl
variable (L) in
theorem drawsNothing : DrawsNothing L := by
  intro p H S u a ℓ hp sim hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact undrawn_of a ℓ (view := id) (fin := fun f _ => f) (host_call p H S u a) (host_up H S u) ⟨inv_start, nofun⟩
      (host_reads H S hp u) dry_host (sim_draws H S u)
  · refine undrawn_of (u := u) a ℓ (s₀ := (([], Ideal.start), [])) (view := Prod.fst) (h := fun g => nest (host p H S u g) Strong.noted)
      (fin := fun f s => Strong.mark p u H s.1.2 s.2 f) (noted_call p H S u a)
      (fun g x s j hx v => Cost.map (cost_noted (host_up H S u g x s.1 j hx v) s.2)) ⟨inv_start, nofun⟩
      (fun b s j hb v => (host_reads H S hp u b s.1 j hb v).factor fun t t' e => by simp only [nest, e])
      (fun g b s => Dry.bind (Dry.serve (fun x l => by cases x <;> exact (Dry.call _).bind fun _ => trivial) (dry_host g b s.1) s.2)
        fun _ => trivial) fun c => (marker_draws p H S u _).trans (.of_eq ?_)
    simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
end Gyre.Async.Solvers
