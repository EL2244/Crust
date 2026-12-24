import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryCoin
/-! # Calls of the function -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {B B' B'' : Back c} {t t' : Trace c} {τ : Bool} {w : Where c}
/-- The input of `G` that the reduction sends on is that of a named attempt. -/
theorem query_locks {x y} (m : Mirror D ω k t B) (h : Locks k x y) : ∃ n S, NameOf D k y.1.1 n S ∧ x = lockInp (thirdLink D n y.1) y.2.1 y.2.2 := by
  obtain ⟨r, n, h1, hg, d₁, e1, d₂, e2, d₃, e3, rfl⟩ := h
  have g := m.good _ (.refl _)
  have seen {z : Inp} {d} (e : d ∈ (k.seen.find? (·.1 = z)).map fun w => ofFn w.2) : d = ofFn (D.O.digest z.1 z.2) := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain rfl : w.1 = z := by simpa using List.find?_some hw
    rw [(m.seen w (List.mem_of_find?_eq_some hw)).1]; rfl
  obtain ⟨⟨i, r', l, lab⟩, f, e⟩ := Option.bind_eq_some_iff.1 h1
  split_ifs at e with lt
  obtain ⟨z, full, rfl, hl, -⟩ := g.signers.taken _ _ _ _ (List.mem_of_find?_eq_some f)
  obtain ⟨⟨S, fm⟩, -⟩ := g.labels.formed z full.1
  have ln : l = n.1 := by
    have := List.find?_some f
    exact (of_decide_eq_true this).2.2
  have e := Option.some.inj e
  refine ⟨n, S, ⟨z, full, fm, by rw [← e], ?_, hg⟩, by rw [seen e3, seen e2, seen e1]; rfl⟩
  rw [← e, ← hl, ln]
  exact Prod.ext rfl (Prod.ext (Fin.ext (Nat.mod_eq_of_lt n.2.1.2).symm) (Fin.ext (Nat.mod_eq_of_lt n.2.2.2).symm))

theorem query_step (D : Lot c) (z : Point) : Step D (.inr z) := by
  intro τ ω k B t v k' B' t' m h nb
  obtain ⟨t₁, t₂, -, g, -⟩ := go_step h
  -- what is left to show in each case
  have close (s : QSame B B') (n : QNoted k k') (rest : τ = true → Stable k k' → (∀ ρ r r', RidIs D k' ρ r → RidIs D k' ρ r' → r = r') →
      CoinsOk D k' B.T → PadsOk D k B.T → v = D.g z ∧ CoinsOk D k' B'.T ∧ ∀ y v, B'.T (.g y) = some v → ∃ n S, NameOf D k' y.1.1 n S ∧
        let z := lockInp (thirdLink D n y.1) y.2.1 y.2.2; v = fun p : Fin 640 => D.O.values z.1 z.2 p) :
      Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B → host D.key D.g ω (.inr z) st = pure y →
        y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨m', sb⟩ := query_mirror m h nb s n
    refine ⟨m', fun tt _ _ st y cd e => .inr ?_⟩
    obtain rfl : (D.g z, st) = y := Prog.ret.inj e
    obtain ⟨a, b, d⟩ := rest tt sb (fun _ _ _ => RidIs.unique m') (cd.coins.frame sb (.refl _) fun _ _ => rfl) cd.pads
    exact ⟨a.symm, query_coded m cd sb s n b d⟩
  have old (sb : Stable k k') (p : PadsOk D k B.T) (y v) (e : B.T (.g y) = some v) : ∃ n S, NameOf D k' y.1.1 n S ∧
      let z := lockInp (thirdLink D n y.1) y.2.1 y.2.2; v = fun p : Fin 640 => D.O.values z.1 z.2 p :=
    let ⟨n, S, h1, h2⟩ := p.lock y v e; ⟨n, S, h1.mono sb, h2⟩
  cases z with
  | dig x =>
    obtain ⟨e, rfl, -⟩ := go_hashed (show Go D.u τ (serveT (serve ω _) (hashed k x) B) t₁ ((v, k'), B') t₂ from g)
    cases e
    exact close (.refl _) ⟨_, _, _, rfl⟩ fun _ sb _ ok p => ⟨rfl, ok, old sb p⟩
  | mac x =>
    obtain ⟨a, g', e⟩ := serves_map.1 (show Go D.u τ (serveT (serve ω _) ((·, k) <$> look (.mac x)) B) t₁ ((v, k'), B') t₂ from g)
    obtain ⟨e', rfl, -⟩ := go_look g'
    cases e
    exact close (.refl _) ⟨_, _, _, rfl⟩ fun _ sb _ ok p => ⟨e', ok, old sb p⟩
  | val x =>
    change Go D.u τ (streamAt ω D.zero k x B) t₁ _ t₂ at g
    unfold streamAt at g
    dsimp only at g
    split at g
    · rename_i y hy
      obtain ⟨⟨a, B₁⟩, t₃, g1, g⟩ := go_bind.1 g
      obtain ⟨s, t₄, g2, g⟩ := go_bind.1 g
      obtain ⟨e, -⟩ := go_pure.1 g
      cases e
      obtain rfl := (go_use.1 g2).1
      obtain ⟨e1, e2, a', rfl, g1⟩ := query_ask (x := .g y) (f := id) rfl rfl (fun _ _ => rfl) g1
      refine close (query_same (.inr ⟨_, rfl⟩) ⟨e1, e2⟩ g1) ⟨_, _, _, rfl⟩ fun tt _ _ ok p => ?_
      subst tt
      obtain ⟨n, S, nm, hx⟩ := query_locks m (some?_spec hy :).2
      have ct : cut x = 640 := by rw [hx]; simp only [cut, lockInp]; rw [if_neg (by decide), if_pos trivial]
      have co := ok.frame (.refl _) (cached_le g1).1 fun _ _ => query_off g1 _ nofun
      rcases go_cached.1 g1 with ⟨b, e, ev, e', -⟩ | ⟨e, b, g', ev, e'⟩ <;> obtain rfl : b = _ := ev.symm
      · obtain ⟨n', S', nm', hb⟩ := p.lock _ _ e
        obtain ⟨rfl, -⟩ := nm.unique (m.good _ (.refl _)).labels nm'
        refine ⟨?_, co, e' ▸ p.lock⟩
        show lead b _ = _
        rw [show b = heads D 640 x by rw [hx]; exact hb]; exact query_lead ct
      · obtain ⟨w, t₅, g3, g4⟩ := go_bind.1 (show Go D.u true (pure x >>= frontAt 640) t₁ b t₃ from g')
        obtain ⟨rfl, rfl⟩ := go_pure.1 g3
        have hb := query_front ct g4
        refine ⟨?_, co, fun y' v' h' => ?_⟩
        · show lead b _ = _
          rw [hb]; exact query_lead ct
        by_cases q : y' = y
        · subst q
          rw [e', update_self] at h'; cases h'
          exact ⟨n, S, nm, by rw [hb, ← hx]; rfl⟩
        · rw [query_off g1 _ (fun z => q (Oracle.g.inj z))] at h'; exact p.lock _ _ h'
    · obtain ⟨⟨⟨r, k₁⟩, B₁⟩, t₃, g1, g⟩ := go_bind.1 g
      obtain ⟨s, t₄, g2, g⟩ := go_bind.1 g
      obtain rfl := (go_use.1 g2).1
      obtain ⟨s1, ⟨l, rfl⟩, s3, s4⟩ := query_coinAt g1
      rcases r with _ | r
      · obtain ⟨f, g3, e⟩ := go_map.1 g
        cases e
        obtain rfl := (go_use.1 g3).1
        refine close s1 ⟨_, _, _, rfl⟩ fun tt sb one ok p => ⟨rfl, (s4 tt (fun y hy => (m.seen y hy).1) _ ?_ one ok).1,
          fun y v e => old sb p y v (s3 y ▸ e)⟩
        exact .of List.prefix_rfl rfl rfl (fun _ => rfl) List.prefix_rfl (fun _ => id) List.prefix_rfl fun _ => id
      · obtain ⟨e, -⟩ := go_pure.1 g
        cases e
        refine close s1 ⟨_, _, _, rfl⟩ fun tt sb one ok p => ?_
        obtain ⟨a, b⟩ := s4 tt (fun y hy => (m.seen y hy).1) _ (.refl _) one ok
        exact ⟨b r rfl, a, fun y v e => old sb p y v (s3 y ▸ e)⟩
end Refine.GyreHelpedBatch.Play.Hashed
