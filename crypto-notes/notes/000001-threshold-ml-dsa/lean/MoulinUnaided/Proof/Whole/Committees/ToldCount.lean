import MoulinUnaided.Proof.Whole.Channels.LateNetCount
import MoulinUnaided.Proof.Whole.Committees.LinesCount
import MoulinUnaided.Whole.Digest.Handed
open Common Common.Hop MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on serve_calls)
open Common (Game Layer Nothing onBelow)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {Y : Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α}
variable {Q' σ : Type} {R' : Q' → Type} {d : Q' → Bool} {k m : ℕ}

theorem line_calls {C : Codes G It Pad Share Long} {c : Q → Bool} (ha : ∀ y, (B.act y).Calls c k) (hl : B.look.Calls c k)
    {x : Seeded.Call B} (hx : ¬ x.isOra) (b) : Law.Calls c (ofCoins (Seeded.layer C B Y nb x b)) (3 * k) := by
  have bind {γ δ : Type} {p : Coin.Prog Q R γ} {f : γ → Coin.Prog Q R δ} {i j} (h : p.Calls c i) (h' : ∀ a, Law.Calls c (ofCoins (f a)) j) :
      Law.Calls c (ofCoins (p >>= f)) (i + j) := by erw [ofCoins_bind]; exact calls_add (coins_calls h) h'
  cases x with
  | book => exact Law.calls_mono (bind (j := 0) hl fun _ => trivial) (by omega)
  | free x => rw [Seeded.layer, if_neg (by exact hx)]; trivial
  | pass x off =>
    refine Law.calls_mono (bind (j := k + (k + 0)) hl fun v => ?_) (by omega)
    dsimp only
    split
    · exact bind (ha _) fun _ => bind hl fun _ _ _ => trivial
    · trivial
variable (ha : ∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) (h1 : B.look.Calls B.free 0)
  (h2 : B.look.Calls (!B.free ·) m)
include ha h1 h2 in
theorem host_calls {serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)}
    (hs : ∀ x q s, ¬ B.free q → Law.Calls d (serve x q s) k) (p) {y : Call B Λ} (hy : ¬ y.isOra) (s) :
    Law.Calls d (host B A Y nb route Λ serve p y s) (3 * m * k) := by
  have line (x) (y : Seeded.Call B) (hy : ¬ y.isOra) (b t) :
      Law.Calls d ((ofCoins (Seeded.layer (A p) B Y nb y b)).serve (serve x) t) (3 * m * k) :=
    serve_calls (hs x) (line_calls (k := 0) (fun y => (ha y).1) h1 hy b) (line_calls (fun y => (ha y).2) h2 hy b)
  cases y with
  | pass x y off =>
    simp only [host]
    split_ifs
    · exact Law.calls_map.2 (Law.calls_map.2 (line x (.pass y off) nofun _ _))
    · trivial
  | book x =>
    simp only [host]
    split_ifs
    · trivial
    · exact Law.calls_map.2 (line x .book nofun _ _)
  | free y => exact Law.calls_map.2 (line 0 (.free y) hy _ _)
  | drop x => trivial
def asked (f : (y : Q) → Prog Q' R' (R y)) : (x : Call B Λ) → Prog Q' R' x.Reply
  | .free y => some <$> f y | .book _ => pure ((.empty, fun _ => []), ⟨[], fun _ _ => [], []⟩) | .pass .. => pure ((none, .empty, fun _ => []), .nothing)
  | .drop x => pure (Λ.init x)

theorem passing : Passing := fun G It Pad Share Long P Q α σ₀ κ n R _ _ _ _ _ _ B A Y nb route Λ μ par ask x m c ha h1 h2 hc hz => by
  have steps (d : Q ⊕ Empty → Bool) (k j : ℕ) (up : ∀ q, ¬ B.free q → (d (.inl q)).toNat ≤ k) (l : j * c ≤ k)
      (hj : ∀ z, Law.Calls (fun y => d (.inl y)) (ask z) j) :
      (others B A Y nb route Λ μ par ask x).Steps (Call.isOra B Λ) d (fun _ => True) (3 * m * k) := by
    refine ⟨fun _ _ _ => trivial, fun y s hy _ => Law.calls_iff.1 (Law.calls_map.2
      (host_calls ha h1 h2 (fun x' q t hq => ?_) s.1 hy s.2)), fun _ _ _ => trivial⟩
    split_ifs
    · exact Law.calls_map.2 (calls_call _ (up q hq))
    · refine Law.calls_mono (calls_via (k := j) (hc x' q t hq) fun y => ?_) l
      rcases y with e | z
      exacts [e.elim, Law.calls_mono (up_calls (hj z)) (Nat.mul_one j).ge]
  refine ⟨⟨fun _ => asked fun y => call (Sum.inl y), fun s y hy => ?_, fun t y k hy => ?_⟩,
    steps _ c 1 (fun q hq => show (B.free q).toNat ≤ c by simp [hq]) (Nat.one_mul c).le fun z => (hz z).1,
    Nat.mul_one (3 * m) ▸ steps _ 1 0 (fun q _ => Bool.toNat_le _) (by simp) fun z => (hz z).2,
    fun | (_, some _), _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
          fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩
        | (_, none), _ => ⟨trivial, trivial, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩⟩⟩ <;>
    cases y <;> try cases hy
  · next y =>
    have hy : B.free y := hy
    simp only [others, host, Seeded.layer, if_pos hy]
    show _ <$> _ <$> ((if _ then _ else _) >>= _) = _
    rw [if_pos (.inr hy)]
    exact congrArg (Prog.ask _) (funext fun r => congrArg
      (fun t => Prog.ret (some r, s.1, (⟨s.2.born, s.2.ended, t⟩ : All G It Λ))) (Function.update_eq_self ..))
  · exact ⟨hy, le_rfl, fun _ => trivial⟩
end MoulinUnaided.Whole.DigestLayer.Handed
