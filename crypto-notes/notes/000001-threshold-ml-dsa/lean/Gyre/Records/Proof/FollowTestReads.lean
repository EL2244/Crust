import Gyre.Records.Proof.FollowTestTools
/-! # The test: honest headers, streams on both sides, and the ideal move -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α β : Type} {Dc : Party p × Sid p → Prop}

theorem coupled_any {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (h : ∀ x ∈ a.support, ∀ y ∈ b.support, Rel x y) :
    Coupled Rel 1 0 a b := fun F F' _ hF => by
  rw [one_mul, add_zero]; exact mean_le _ fun x hx => le_mean _ fun y hy => hF x y (h x hx y hy)
theorem early_true {τ : Type} {ρ : Reader z τ} {s : State p π} {t} (G : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x)
    {sid D h σ a ks t'} (hs : sid.1 = x.job) (run : ρ.Runs (checks enc x sid D h σ a) t (.keys ks) t') (i) (hi : i ∉ p.C) (k) (hk : h i = some k) :
    ∃ y ∈ s.dealer sid i, y.2.own = some k ∧ ∀ w ∈ k.wires x.party, ks i = some (y.2.out x.party) := by
  have f := G.procs n x hx
  unfold checks at run
  obtain ⟨sg, t₁, r1, run⟩ := run.bind
  have q1 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => .signedBy ..).old r1 (i := i) (m := m)
  split at run
  · cases run.pure.1
  rename_i hsg
  obtain ⟨ok, t₂, r2, run⟩ := run.bind
  split at run
  · cases run.pure.1
  split at run
  · cases run.pure.1
  obtain ⟨ks', t₃, r3, run⟩ := run.bind
  dsimp only at run
  split at run
  · obtain ⟨_, -, e⟩ := run.map; cases e
  obtain rfl : ks = ks' := by injection run.pure.1
  obtain ⟨u, u', l1, e1, l2⟩ := r1.each i
  rw [hk] at e1
  have : ρ.Signed u i (enc (.head sid k)) := e1.signedBy (by simpa using not_exists.1 hsg i) hi
  obtain ⟨y, a1, a2, a3⟩ := G.head (q1 _ _ (l2.2 _ _ (e1.le.2 _ _ this)))
  refine ⟨y, a1, a2, fun w hw => ?_⟩
  obtain ⟨v, v', l3, e2, -⟩ := r3.each i
  simp only [hk, Option.bind_some, Option.mem_def.1 hw] at e2
  exact unmask_true f.honest (hs ▸ G.opens hx) (fun h => hi (f.objected i h)) ((a3 _ w hw).le (r1.le.trans (r2.le.trans l3))) e2
theorem view_some {s : Shadow p π} (L : Listed g s) {sid : Batch p π} {V : Script p π}
    (own : ∀ i ∉ p.C, ∀ k ∈ V.heads i, ∃ y ∈ s.dealer sid i, y.2.2 = some k) : Tri g Dc (view sid V).run s fun a _ => a.isSome := by
  have loop {n : ℕ} {f : Fin n → OptionT (Sim p π) (Option (Header p))} (h : ∀ i u, Grown g s u → Tri g Dc (f i).run u
      fun a v => Grown g s v ∧ a.isSome) (u) (m : Grown g s u) : Tri g Dc (each n f).run u fun a _ => a.isSome := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      exact Tri.obind (h 0 u m) (fun a v c => Tri.obind (ih (fun i => h i.succ) v c.1) (fun _ _ _ => rfl) fun _ c => by cases c)
        fun _ c => by cases c.2
  refine Tri.obind (loop (fun i u m => ?_) s (.refl L)) (fun _ _ _ => rfl) fun _ c => by cases c
  cases e : V.heads i with
  | none => exact ⟨m, rfl⟩
  | some k =>
    dsimp only [Option.elim]; split
    · rename_i c
      exact Tri.obind (Tri.olift (post := fun e v => Grown g s v ∧ e.isSome) ((Tri.entry m.listed c _).imp fun e v r => ⟨m.trans r.1, rfl⟩))
        (fun _ _ r => ⟨r.1, rfl⟩) fun _ r => by cases r.2
    · rename_i c
      refine Tri.obind (Tri.olift (post := fun e v => some u = e ∧ u = v) ⟨rfl, rfl⟩) (fun s' v r => ?_) fun _ r => by cases r.1
      obtain ⟨e1, rfl⟩ := r
      obtain rfl := Option.some.inj e1
      rw [if_pos (m.dealer ▸ own i c k e)]; exact ⟨m, rfl⟩
theorem spread_inlay (hp : p.rows ≤ 2 ^ 24) (sid : Batch p π) (v : Rows p Fq) (w : Long) : spread sid.rows (inlay sid.rows v w) = trim sid.rows v := by
  have : sid.rows ≤ p.rows := min_le_left _ _
  funext t; have := t.2
  simp only [spread, trim, inlay, nth]
  split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp only; omega)
/-- The points that a side computes, when `d` gives the stream of an honest dealer and `mn` its own points. -/
def Reads (g : Whole p π) (u : Shadow p π) (j : Party p) (mn : Rows p Fq) (sid : Batch p π) (h : Party p → Option (Head p π))
    (ks : Party p → Option Key) (d : ℕ × (Party p → Key) × Option (Head p π) → Rows p Fq) (pts : Party p → Rows p Fq) : Prop :=
  ∀ i, (∀ k ∈ ks i, ∀ w ∈ (h i).bind (·.wires j),
    (∀ y ∈ u.dealer sid i, y.2.1 j = k → pts i = trim sid.rows (d y - u.items y.1 j) + w.item) ∧
    (u.dealer sid i = none → pts i = spread sid.rows (gPub g (.stream k sid i j)) + w.item)) ∧
    ((h i).bind (·.wires j) = none → i = j → pts i = mn)
theorem tri_streams (hp : p.rows ≤ 2 ^ 24) {r : Code p π (Party p → Rows p Fq) → Sim p π (Party p → Rows p Fq)} {r' : Code p π (Rows p Fq) → Sim p π (Rows p Fq)}
    {x : Proc p π} {sid h ks d} {u : Shadow p π} (e : ∀ f, r (each p.N f) = each p.N fun i => r' (f i)) (e0 : ∀ a, r' (pure a) = pure a)
    (one : ∀ k i (f : Long → Rows p Fq), Tri g Dc (r' (f <$> ask (.stream k sid i x.party))) u fun a v => v = u ∧
      (∀ y ∈ u.dealer sid i, y.2.1 x.party = k → ∃ w, a = f (inlay sid.rows (d y - u.items y.1 x.party) w)) ∧
      (u.dealer sid i = none → a = f (gPub g (.stream k sid i x.party)))) :
    Tri g Dc (r (streamsOf x sid h ks)) u fun a v => v = u ∧ Reads g u x.party x.mine sid h ks d a := by
  rw [streamsOf, e]
  refine (Tri.each (R := fun a b => a = u ∧ b = u) (P := fun i (a : Rows p Fq) _ => (∀ k ∈ ks i, ∀ w ∈ (h i).bind (·.wires x.party),
    (∀ y ∈ u.dealer sid i, y.2.1 x.party = k → a = trim sid.rows (d y - u.items y.1 x.party) + w.item) ∧
    (u.dealer sid i = none → a = spread sid.rows (gPub g (.stream k sid i x.party)) + w.item)) ∧
    ((h i).bind (·.wires x.party) = none → i = x.party → a = x.mine)) (fun a b => ⟨a.1, b.2⟩)
    (fun _ _ _ _ c _ => c) (fun i v c => ?_) ⟨rfl, rfl⟩).imp fun _ _ c => ⟨c.1.2, c.2.2⟩
  obtain ⟨rfl, -⟩ := c
  split
  · rename_i k w hk hw
    exact (one k i _).imp fun a v c => ⟨⟨rfl, c.1⟩, ⟨c.1, c.1⟩, fun k' e w' e' => by
      rw [hk] at e; rw [hw] at e'; cases e; cases e'
      exact ⟨fun y hy ek => let ⟨_, e⟩ := c.2.1 y hy ek; by rw [e, spread_inlay hp], c.2.2⟩, fun e => by rw [hw] at e; cases e⟩
  · rename_i c
    rw [e0]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun k e w e' => (c k w e e').elim, fun _ e => if_pos e⟩
theorem streams_left (hp : p.rows ≤ 2 ^ 24) {x : Proc p π} {sid h ks} (u : Shadow p π) : Tri g Dc (trueRun z wd ω gf (streamsOf x sid h ks)) u fun a v => v = u ∧
    Reads g u x.party x.mine sid h ks (fun y t => sid.1.com.at (trim sid.rows (dealt ω sid.1.com y.1) t) x.party) a :=
  tri_streams hp (r' := trueRun z wd ω gf) trueRun_each (fun _ => rfl) fun k i f => by
    rw [show trueRun z wd ω gf (f <$> ask (.stream k sid i x.party)) = f <$> trueRun z wd ω gf (ask (.stream k sid i x.party)) from
      funext fun _ => serve_map .., trueRun_ask]
    refine Tri.map (Tri.get ?_)
    split
    · rename_i n o e
      obtain ⟨e1, -⟩ := Option.filter_eq_some_iff.1 e
      exact Tri.map ((Tri.hidden _).imp fun a v c => ⟨c.2, fun y hy _ => by rw [e1] at hy; cases hy; exact ⟨a, rfl⟩, fun c => by rw [c] at e1; cases e1⟩)
    · rename_i e
      exact (Tri.table _).imp fun a v c => ⟨c.2, fun y hy ek => by simp [Option.mem_def.1 hy, Option.filter, ek] at e, fun _ => by rw [c.1]⟩
theorem streams_right (hp : p.rows ≤ 2 ^ 24) {x : Proc p π} {sid h ks} (u : Shadow p π) : Tri g Dc (run z wd (streamsOf x sid h ks)) u fun a v => v = u ∧
    Reads g u x.party x.mine sid h ks (fun y => (u.known y.1 x.party).getD (y.2.2.elim 0 (filler sid.1.com ·.sigma x.party))) a :=
  tri_streams hp (r' := run z wd) run_each (fun _ => rfl) fun k i f => by
    rw [run_map, run_ask']
    refine Tri.map ((Tri.keyed True (.stream k sid i x.party) k sid i x.party (inlay sid.rows)).imp fun a v c => ?_)
    rcases c with ⟨y, hy, -, -, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · exact ⟨rfl, fun y' hy' _ => by rw [Option.mem_def.1 hy] at hy'; cases hy'; exact ⟨_, rfl⟩, fun c => by rw [c] at hy; cases hy⟩
    · exact ⟨rfl, fun y hy ek => absurd ⟨y, hy, ek, .inl trivial⟩ c, fun _ => rfl⟩
theorem trim_fill (r : ℕ) (v w : Rows p Fq) (h : trim r v = v) (hw : trim r w = w) : trim r (v - w) + w = v := by
  nth_rw 2 [← hw]
  funext t; have := congrFun h t
  simp only [trim, Pi.add_apply, Pi.sub_apply] at this ⊢; split <;> simp_all
theorem trim_at (r : ℕ) (m : Committee p) (c : Rows p (Poly p)) (j) : trim r (fun t => m.at (trim r c t) j) = fun t => m.at (trim r c t) j := by
  funext t; simp only [trim]; split <;> simp [Committee.at]
theorem trim_filler (r : ℕ) (m : Committee p) (o : Fin (p.f + 1) → Ext Fq) (j : Party p) : trim r (filler m o j) = filler m o j := by
  funext t; simp only [trim, filler]; split
  · next c => rw [if_neg (by omega)]
  · rfl
theorem total_at (c : Committee p) (γ : Ext Fq) (d : Rows p (Poly p)) (j : Party p) :
    ∑ e, c.point j ^ e.val • total γ (fun t => d t e) = total γ fun t => c.at (d t) j := by
  have h (t : ℕ) : nth (fun t => c.at (d t) j) t = ∑ e : Fin (p.f + 1), c.point j ^ e.val * nth (fun t => d t e) t := by
    unfold nth; split <;> simp [Committee.at, mul_comm]
  funext k
  simp only [total, Ext.read, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h, mul_add, sum_add_distrib, mul_sum,
    sum_mul, mul_assoc]
  rw [sum_comm]
theorem total_filler (γ : Ext Fq) (m : Committee p) (k : Head p π) (j) : total γ (filler m k.sigma j) = ∑ e, m.point j ^ e.val • k.sigma e := by
  rw [total, sum_eq_zero fun t ht => by
    have := mem_range.1 ht
    simp [nth, filler, show t < p.rows + 16 by omega, show ¬ p.rows ≤ t by omega], add_zero]
  funext c
  simp [Ext.read, nth, filler]
theorem ideal_test {t : Reshare.State p} {n j A M own} (hx : t.procs[n]? = some ⟨j, A, some M, [], false, own⟩) (D h) :
    (idealOn g ω Γ H E (.test n D h) t).2 = if j ∈ D ∧ A.com.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i,
        (if i ∈ p.C then k.points.isSome ∧ k.gamma = (if i ∈ p.C ∩ A.com.members then gHash g ((A, M), .inl (i, (h i).bind (·.points))) else 0) ∧
            A.com.cut k.sigma = k.sigma
          else ∃ m ∈ M i, ∃ y ∈ t.procs[m]?, y.members = some M ∧ y.own = some k) ∧
        ∑ e, A.com.point j ^ e.val • k.sigma e = total k.gamma (pointsOf ω (A, M) h i j) else h i = none
      then { t with procs := t.procs.set n ⟨j, A, some M, [.dealt D h], false, own⟩ }
      else { t with procs := t.procs.set n ⟨j, A, some M, [], true, own⟩ } := by
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hx, Option.elim, Reshare.step, Bool.false_eq_true, ne_eq, not_true,
    or_self, if_false, ev_bind, ev_each, ev_pure, apply_ite (ev (askG g))]
  rfl
end Gyre.Records
