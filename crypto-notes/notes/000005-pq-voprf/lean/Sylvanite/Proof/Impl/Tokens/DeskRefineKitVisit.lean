import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
import Sylvanite.Proof.Impl.Tokens.VisitsRefineSite
/-! Steps that touch one object and the wallet only. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)

set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem Knit.wallet {N N'} {w : Hall Λ} {a σ c} {s s' : Ideal Λ} {σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c'))
    {h n cl cf lead cl' j' i} {st : ℕ → Stock} {seat : Seat} (fr : Job → Rec → Bool)
    (hN : N ≤ N') (hc : w.clerks h = some cl) (hn : cl.owner = n) (hu : (w.users n).cfg = some (cf, lead)) (hi : i < 3)
    (own : cl'.owner = n) (keys : s'.now = s.now ∧ s'.issued = s.issued ∧ s'.newest = s.newest)
    (clients : s'.clients = Function.update s.clients n (some (cf, (w.users n).mem Z.P
      { a n with stock := st, seats := put (a n).seats true (3 * h + i) seat } w.newest w.now.1 (cf, lead))))
    (jobs : s'.jobs = Function.update (fun i => (s.jobs i).map fun j => { j with fresh := fr j }) h (some j'))
    (sub : ∀ x, (st x).version ≤ N' ∧ (st x).held.Sublist ((a n).stock x).held)
    (tab : Tab' Z (env Z (w, (a, σ), c)) cf lead (w.users n)
      { a n with stock := st, seats := put (a n).seats true (3 * h + i) seat } h cl' j' (zs h))
    (rest : ∀ j r, r ≠ .wallet ∨ j.owner ≠ n → fr j r = j.fresh r)
    (wal : ∀ j, j.owner = n → st j.shelf = (a n).stock j.shelf ∧ fr j .wallet = j.fresh .wallet ∨
      fr j .wallet = false ∧ ((a n).stock j.shelf).version < (st j.shelf).version)
    (free : ¬ Holding j') :
    Knit Z N' (w.set h cl', (Function.update a n { a n with stock := st, seats := put (a n).seats true (3 * h + i) seat }, σ), c)
      ((s', σ', zs), c') := by
  obtain ⟨-, -, rc, -⟩ := K.client n cf lead hu
  have g := K.glob
  refine K.move fr hN hc hn hu ⟨keys.1 ▸ g.now, ⟨keys.2.1.trans g.keys.1, keys.2.2.trans g.keys.2⟩, g.counts, g.chosen, g.core,
      g.selects, g.newest⟩ (.refl _) rfl (fun x e => ⟨rfl, Function.update_of_ne e .., by simp only [clients, Function.update_of_ne e]⟩)
    ⟨rfl, by simp⟩ rfl own jobs (fun _ _ => rfl) (fun x e => ?_) ?_ ⟨by simp only [clients, Function.update_self]; rfl, by simp [Hall.set]⟩
    (by simp only [Function.update_self]; exact tab) (fun j e => funext fun r => rest j r (.inr e)) (fun _ j _ _ o => ?_)
    fun x => (free x).elim
  · simp only [Function.update_self, put]; exact Function.update_of_ne (by omega) ..
  · simp only [Function.update_self]
    exact ⟨rc.dir, rc.count, rc.key, rc.lease, fun x => (sub x).1, fun x y m => rc.tokens x y ((sub x).2.subset m),
      fun x y => ((sub x).2.countP_le).trans (rc.few x y)⟩
  · simp only [Function.update_self]
    exact ⟨rfl, .inl ⟨rfl, rest j _ (.inl nofun)⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rest j _ (.inl nofun)⟩,
      .inl ⟨rfl, rest j _ (.inl nofun)⟩, wal j o⟩

/-- The period of a visit that can still act. -/
theorem visit_era {P t b lead : ℕ} (p : 86400 ≤ P) (l : lead ≤ 3000) (x : t ≤ b + 300) (y : b ≤ t + 300) :
    (b + lead) / P = era P t ∨ (b + lead) / P = era P t + 1 := by
  have u : era P t ≤ (b + lead) / P := Nat.div_le_div_right (by omega)
  have v : (b + lead) / P ≤ era P t + 1 := by
    rw [era, ← Nat.add_div_right _ (by omega)]; exact Nat.div_le_div_right (by omega)
  omega

/-- `give` when no call of MAC, OPRF or generator follows the step, away from the list and the write of the key. -/
theorem under_give {α} {w : Hall Λ} {h} {cl : Clerk} {ev fault broken now} {a : ℕ → Whole} {σ σ₂ : Ind.Notes} {c : Bl S Z.X} {a₂ b}
    {d : Comp Q R α} {y : α → Action} {c₂ : α → Bl S Z.X}
    (hb : ((a cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (n₁ : ∀ p o n, b.pos ≠ .list p o n) (n₂ : ∀ p e, b.pos ≠ .keySwap p e)
    (e : Z.one (.step true (3 * h + cl.shelf) ev fault now) (a cl.owner) σ c = (fun x => (([y x], a₂, σ₂), c₂ x)) <$> d)
    (i : ∀ x, inward (y x) = false) :
    flat Z.under (give Z.P w h cl ev fault broken now) ((a, σ), c) = (fun x =>
      let k := cl.plan (y x) ((a₂.seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
      ((k.emit now, w.set h { k with dead := (k.emit now).isNone }), (Function.update a cl.owner a₂, σ₂), c₂ x)) <$> d := by
  simp only [give, Ind.flat_bind, under_whole, under_send, pure_bind, e, bind_assoc, List.head?_cons,
    drive, i, Bool.false_eq_true, if_false, Ind.flat_pure', Function.update_self, hb, Option.map_some, map_eq_pure_bind]
  congr 1; funext x
  generalize b.pos = p at n₁ n₂
  cases p <;> first | rfl | exact (n₁ _ _ _ rfl).elim | exact (n₂ _ _ rfl).elim

end Sylvanite.Tok.Desk
