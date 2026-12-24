import Sylvanite.Proof.Impl.Tokens.DeskRefineKitForget
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitRest
import Sylvanite.Proof.Impl.Tokens.AsksTwinSim
/-! A step of the ideal client as a move, and a refused write of the marks. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- What `Ideal.effect` leaves fresh for another object. -/
def staled (j : Job) (fault : Option Bool) (b : Bool) (x : Job) (r : Rec) : Bool := x.fresh r ∧
  ¬ ((fault ≠ some false ∧ (j.phase.swaps → b)) ∧ x.owner = j.owner ∧ j.phase.writes = some r ∧ (r = .wallet → x.shelf = j.shelf))

theorem staled_none {j : Job} (h : j.phase.writes = none) (fault b x) : staled j fault b x = x.fresh := by
  funext r; simp [staled, h]

/-- `Knit.move` for `Ideal.effect`, when the OPRF and the shared notes are not touched. -/
theorem Knit.eff {N N' w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {w' : Hall Λ}
    {h cl} {j : Job} {cm : accept.Config × Mem} {u' a' cl' z' fault} {b : Bool} {p'} (hN : N ≤ N') (hc : w.clerks h = some cl) (o : cl.owner = j.owner)
    (hu : (w.users j.owner).cfg = some (cm.1, cm.2.lead))
    (ew : w'.users = Function.update w.users j.owner u' ∧ w'.clerks = Function.update w.clerks h (some cl') ∧ w'.count = w.count ∧
      w'.now = w.now ∧ w'.issued = w.issued ∧ w'.newest = w.newest)
    (cfg : u'.cfg = (w.users j.owner).cfg ∧ a'.cfg = (a j.owner).cfg) (own : cl'.owner = j.owner)
    (seats : ∀ i, i / 3 ≠ h → a'.seats true i = (a j.owner).seats true i)
    (rc : Records Z (env Z (w, (a, σ), c)) N' cm.1 cm.2.lead u' a')
    (mem : (if fault ≠ some false ∧ (j.phase.swaps → b) then cm.2.write Z.P j s.now.1 (Z.k.outputs * (cfgV (completed cm.1)).count)
      else cm.2) = u'.mem Z.P a' w.newest w.now.1 (cm.1, cm.2.lead))
    (tab : Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead u' a' h cl'
      { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } z')
    (spare : ∀ i x, i ≠ h → s.jobs i = some x → x.owner = j.owner →
      Spares (Z := Z) (env Z (w, (a, σ), c)) (w.users j.owner) u' (a j.owner) a' x (staled j fault b x))
    (one : Within' p' .unbar .release → Live w.now.1 j → ∀ i x, i ≠ h → s.jobs i = some x → x.owner = j.owner →
      ¬ (Holding x ∧ Live w.now.1 x)) :
    Knit Z N' (w', (Function.update a j.owner a', σ), c) ((s.effect Z.P Z.k h j cm fault b p', σ', Function.update zs h z'), c') := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := ew
  have ev : env Z (w', (Function.update a j.owner a', σ), c) = env Z (w, (a, σ), c) := by simp only [env, e₄, e₅]
  have g := K.glob
  refine K.move (m' := u'.mem Z.P a' w.newest w.now.1 (cm.1, cm.2.lead)) (staled j fault b) hN hc o hu ⟨?_, ?_, ?_, e₅ ▸ g.chosen, g.core, ?_, ?_⟩
    (ev ▸ .refl _) e₆ (fun i n => ?_) ?_ e₂ own rfl (fun i n => Function.update_of_ne n ..) ?_ ?_ ?_ ?_ (fun x n => ?_) ?_ one
  · simp only [e₄]; exact g.now
  · simp only [e₅, e₆]; exact g.keys
  · simpa only [e₃] using g.counts
  · simpa only [e₄, e₅] using g.selects
  · simpa only [e₅, e₆] using g.newest
  · simp only [e₁, Ideal.effect, Function.update_of_ne n, and_self]
  · simpa only [e₁, Function.update_self] using cfg
  · simpa only [Function.update_self] using seats
  · simpa only [ev, e₁, Function.update_self] using rc
  · simp only [e₁, e₄, e₆, Ideal.effect, Function.update_self, mem, and_self]
  · simpa only [ev, e₁, Function.update_self] using tab
  · funext r; simp [staled, n]
  · simpa only [e₁, Function.update_self] using spare

/-- The holder of the lease is alone. -/
theorem Knit.alone {N x y} (K : Knit Z N x y) {h j} (hj : y.1.1.jobs h = some j) (a : Holding j) (v : Live x.1.now.1 j) :
    ∀ i u, i ≠ h → y.1.1.jobs i = some u → u.owner = j.owner → ¬ (Holding u ∧ Live x.1.now.1 u) :=
  fun i u n p o q => n (K.one i h u j p hj o q.1 a q.2 v)

theorem Hall.set_eq (w : Hall Λ) (n h cl) : (w.set h cl).users = Function.update w.users n (w.users n) ∧
    (w.set h cl).clerks = Function.update w.clerks h (some cl) ∧ (w.set h cl).count = w.count ∧ (w.set h cl).now = w.now ∧
    (w.set h cl).issued = w.issued ∧ (w.set h cl).newest = w.newest := ⟨(Function.update_eq_self ..).symm, rfl, rfl, rfl, rfl, rfl⟩

theorem seats_put {a : Whole} {h s z} (hs : s < 3) (i) (n : i / 3 ≠ h) : put a.seats true (3 * h + s) z true i = a.seats true i :=
  by simp only [put, Function.update_self]; exact Function.update_of_ne (by rintro rfl; omega) ..

/-- Only the seat of the object has changed. -/
theorem Spares.seats {e u a j} (f) : Spares (Z := Z) e u u a { a with seats := f } j j.fresh :=
  ⟨rfl, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

/-- The write of the marks is refused. -/
theorem one_refuse {a : Whole} {σ} {c : Bl S Z.X} {i ev now cf b p o n} (hc : a.cfg = some cf) (hb : (a.seats true i).busy = some b)
    (r : Ind.Reads 300 σ.time cf.2 now) (hp : b.pos = .dueSwap p) (ht : b.todo = .Swap 0#u8 o n) (hs : b.swap = none) :
    Z.one (.step true i ev (some false) now) a σ c =
      pure (([.Fail .Store], { a with seats := put a.seats true i ⟨(a.seats true i).mem, none⟩ }, σ), c) := by
  rw [one_step hc hb r (by simp [Late, ht, counts])]
  obtain ⟨pos, td, sw, bg, ak, dr, op⟩ := b
  dsimp only at hp ht hs; subst hp ht hs
  simp only [Ind.perform, reduceCtorEq, if_false, outer, access, Option.isSome_some, if_true, ne_eq, not_true, and_false, Prod.map,
    Ind.flat_pure', pure_bind, filled, Notes.keep, id]
  rw [flat_seated (by intro x e; cases e)]
  have : Visits.cut ⟨.dueSwap p, .Swap 0#u8 o n, none, bg, ak, dr || asks (some (.Swap 0#u8 o n)), op⟩ now
      (Client.step (cfgV (completed cf.1)) (a.seats true i).mem (.dueSwap p) (Ind.plain (.Failed .Store))) =
      ((a.seats true i).mem, .idle, .fail .store) := by
    change Visits.cut _ _ (_, .idle, .fail .store) = _
    simp [Visits.cut, Visits.rust_store, timed]
  rw [this]
  simp [Visits.landed, Visits.rust_store, ended]

open _root_.Classical in
/-- Both sides of a step of a refill that is in time. Except at `raise`, the clerk's deadline has not passed either. -/
theorem Knit.refill {N w a σ c s σ' zs c' h r j cm p} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) (hj : s.jobs h = some j)
    (hc : s.clients j.owner = some cm) (hp : j.phase = p) (o : opOf p = some 1#u8) (g : r.jitter ≤ 300)
    (ad : p = .list → Z.F.Admits w.now r) (tm : w.now.1 + r.jitter ≤ j.began + life j.op) :
    ∃ cl now, w.clerks h = some cl ∧ cl.owner = j.owner ∧ (w.users j.owner).cfg = some (cm.1, cm.2.lead) ∧
      (a j.owner).cfg = some (cm.1, cm.2.lead.val) ∧ Settings Z cm.1 cm.2.lead ∧
      Records Z (env Z (w, (a, σ), c)) N cm.1 cm.2.lead (w.users j.owner) (a j.owner) ∧
      cm.2 = (w.users j.owner).mem Z.P (a j.owner) w.newest w.now.1 (cm.1, cm.2.lead) ∧
      Tab' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users j.owner) (a j.owner) h cl j (zs h) ∧
      Busy' Z (env Z (w, (a, σ), c)) cm.1 cm.2.lead (w.users j.owner) (a j.owner) h cl j (zs h) ∧
      (j.op = 1#u8 ∧ cl.op = 1#u8 ∧ cl.stage = stageOf p ∧ Live w.now.1 j ∧ s.now = w.now) ∧
      (now.val = w.now.1 + cm.2.lead + r.jitter ∧ Ind.Reads 300 σ.time cm.2.lead now ∧ (p ≠ .raise → ¬ cl.last < now.val)) ∧
      let b := bit Z.P cm.2 j w.now.1 r.jitter
      (Lf Z.H (fun x y => 
        let s' := s.effect Z.P Z.k h j cm r.fault b (if p.Next y.1.2.1 (((r.fault = none ∨ p = .list) ∧ p.wants b) ∧
          (p = .mark → (s.issued (era Z.P w.now.1 + 1)).isSome)) then y.1.2.1 else .idle)
        x.1.1 = some y.1.1 ∧ Knit Z (N + 18) (x.1.2, x.2) ((if p = .list then (y.1.2.2.1.key.map (·.key)).elim s' (s'.issue Z.P Z.k) else s', y.1.2.2.2, Function.update zs h y.1.2.2.1), y.2))
        (flat Z.under (answer Z.P w h cl cm.1 r now) ((a, σ), c))
        (flat (core Z.X false Z.r) (refill (M := rom Q R) (Leak := Leak) Z.k Z.short cm.1 j.cell j.began (w.now.1 + r.jitter) r b (zs h) σ' p) c') →
      Tied Z (.go h r) N (w, (a, σ), c) ((s, σ', zs), c')) := by
  obtain ⟨cl, hcl, ow, hu, ha, st, rc, em, t⟩ := K.job hj hc
  subst hp
  have ni : j.phase ≠ .idle := fun e => by rw [e] at o; cases o
  have b := t.busy ni
  have op : j.op = 1#u8 := Option.some.inj (b.op.symm.trans o)
  have nw : s.now = w.now := K.glob.now.1
  obtain ⟨e, rd⟩ := K.read (lead := cm.2.lead) g
  dsimp only at e rd
  refine ⟨cl, _, hcl, ow, hu, ha, st, rc, em, t, b, ⟨op, t.same.2.1 ▸ op, t.stage, le_trans (Nat.le_add_right ..) tm, nw⟩,
    ⟨e, rd, fun n => ?_⟩, fun x => ?_⟩
  · rw [b.last, if_neg n, e, b.began.1]; omega
  · unfold Tied
    rw [left_go hcl (ow ▸ hu), right_refill hj hc o op g (nw ▸ ad) (nw ▸ tm), nw]
    · exact .map (x.mono fun _ _ y => y)
    · rw [t.stage]
      rintro (y | y | y)
      · revert y ni; cases j.phase <;> simp [stageOf]
      · omega
      · refine y.2 (ad ?_); have := y.1; revert this; cases j.phase <;> simp [stageOf]

end Sylvanite.Tok.Desk
