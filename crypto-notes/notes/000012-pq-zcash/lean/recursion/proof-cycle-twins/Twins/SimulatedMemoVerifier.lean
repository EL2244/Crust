import Twins.SimulatedExtraction
import Twins.BothBindingsUnfolding
/-! Beside simulated proofs, TV with its memo by (id, rank, last state) settles what it accepts. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {m : Marks T} {D F D0 : L T}
/-- hashed binding, links show rank and last state, and simulated ids have no slots -/
def Plain (S : Sys T) (b : Com T) (rq : T.M → Prop) : Prop := (∀ i, ¬ b.com i) ∧
  (∀ i (t : Ct T), ∀ x ∈ t.head?, ∀ y ∈ t.getLast?, b.tag (S.xi i t) = ((S.st y.1).1.rk, S.dg x.2)) ∧
  ∀ y, rq y → ∀ R, S.links (S.st y).1.id R = []
theorem Good.same {rq} (p : S.Plain b rq) (k : S.Keys D) (h : Free S.Clash D) {l l'} (g : S.Good D l) (g' : S.Good D l')
    (e : b.key l = b.key l') : l.id = l'.id ∧ l.lam = l'.lam := by
  have tg : ∀ {u o}, S.Semi D u o → b.tag (S.xi u.id o.2) = (u.rk, o.1) := fun {u o} a => by
    obtain ⟨x, y, -, -, a3, a4, a5, -⟩ := ver_parts k a.1
    obtain ⟨t, c, e1, e2⟩ := chain_ch k (fun _ _ _ => ()) a5
    rw [← e2, List.getLast?_map, Option.map_eq_some_iff] at a3
    obtain ⟨ρ, r1, rfl⟩ := a3
    rw [← e1]
    generalize o.1 = g at c
    cases c with
    | nil => cases r1
    | cons => rw [p.2.1 _ _ _ rfl (ρ.1, ρ.2.2) (by rw [clear, List.getLast?_map, r1]; rfl), a4]
  obtain ⟨u, o, a, rfl⟩ := g
  obtain ⟨u', o', a', rfl⟩ := g'
  simp only [Com.key, link, tg a, tg a', Prod.mk.injEq] at e
  obtain ⟨t, t1, -, t2⟩ := ver_chn k h a.1 fun _ _ _ => ()
  obtain ⟨t', t3, -, t4⟩ := ver_chn k h a'.1 fun _ _ _ => ()
  rw [e.1, e.2.1, e.2.2] at t1
  cases t1.symm.trans t3
  obtain ⟨x, y, -, -, a3, a4, -⟩ := ver_parts k a.1
  obtain ⟨x', y', -, -, b3, b4, -⟩ := ver_parts k a'.1
  rw [← t2, t4, b3] at a3; cases a3
  exact ⟨e.1, (Prod.mk.inj (a4.symm.trans b4)).2⟩
def ExpSim (S : Sys T) (b : Com T) (D : L T) (Y : Link T → Prop) (κ : Tag T) : Prop := ∀ l, S.Good D l → b.key l = κ →
  ∀ R, S.Hashed (get D) l.id R l.lam → S.Opened (get D) l.id R ∧ ∀ j ∈ S.links l.id R, Y j
theorem ExpSim.mono {Y Y' : Link T → Prop} (i : ∀ l, Y l → Y' l) {κ} (e : S.ExpSim b D Y κ) : S.ExpSim b D Y' κ :=
  fun l g c R t => ⟨(e l g c R t).1, fun j x => i j ((e l g c R t).2 j x)⟩
theorem fitSim {rq B l x} (p : S.Plain b rq) (f : run B (S.fit b l x) = some ()) :
    S.Hashed B l.id (S.gw l.id x) l.lam ∧ l.v0 = S.ev (S.gw l.id x) l.xi := by
  cases x <;> simp only [fit, run_bind_some, run_test] at f
  · obtain ⟨v, a, _, c, -⟩ := f; exact ⟨⟨v, a, c.1⟩, c.2.1⟩
  · obtain ⟨_, c, -⟩ := f; exact (p.1 _ c.1).elim
variable (H : S.Sound) (s : S.Shape m D0 F) (k : S.Keys (m.pub F)) (h : Free (S.EvSim m) F) (p : S.Plain b (m.req F))
include H s k h p
theorem visitSim {Rs A A' ls} (g : ∀ l ∈ ls, S.Good (m.pub F) l)
    (r : run (get (m.pub F)) (S.visitBoth b Rs A ls) = some A') : A' ⊆ A ∧ ∃ Y : Link T → Prop, (∀ l ∈ ls, Y l) ∧
    (∀ l, Y l → S.Good (m.pub F) l ∧ b.key l ∉ A' ∧ ∃ x, Rs l = some x ∧ run (get (m.pub F)) (S.fit b l x) = some ()) ∧
    ∀ κ ∈ A, κ ∉ A' → S.ExpSim b (m.pub F) Y κ := by
  have h1 := apartClash (s.free h)
  induction A, ls using S.visitBoth_ind b with
  | nil A => rw [visitBoth] at r; cases r; exact ⟨subset_rfl, fun _ => False, by simp, by simp, fun _ a c => (c a).elim⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨x, e, a, c⟩ := visitBoth_cons.1 r
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    split_ifs at c with i
    · obtain ⟨f1, f2⟩ := fitSim p a
      have o1 : ∀ j ∈ S.links l.id (S.gw l.id x), S.Good (m.pub F) j := by
        obtain ⟨u, o, y, rfl⟩ := g1
        by_cases n : m.Stop F u
        · obtain ⟨z, z1, z2⟩ := n
          obtain ⟨_, _, -, -, a3, a4, -⟩ := ver_parts k y.1
          cases a3.symm.trans z1
          have := p.2.2 _ z2
          rw [a4] at this
          simp [link, this]
        · obtain ⟨v, f0, f1⟩ := f1
          obtain ⟨W, z, -, -, out, e, c⟩ := stepApart H k (s.free h) y f0 f1 f2 c.1 fun t c e => c.noPSim s h fun r x y =>
            n ⟨r.1, by rw [← e, List.getLast?_map, x]; rfl, y⟩
          intro j q
          obtain ⟨w, w1, rfl⟩ := List.mem_map.1 (e ▸ q)
          exact ⟨w, _, (c w w1).1, rfl⟩
      obtain ⟨u, Y, y1, y2, y3⟩ := ih1 _ i (fun j q => (List.mem_append.1 q).elim (o1 j) (g2 j)) c.2
      refine ⟨u.trans (Finset.erase_subset _ _), fun j => j = l ∨ Y j, fun j n => (List.mem_cons.1 n).imp_right
        fun n => y1 j (List.mem_append_right _ n), ?_, fun κ i n => ?_⟩
      · rintro j (rfl | y)
        exacts [⟨g1, fun q => Finset.notMem_erase _ _ (u q), x, e, a⟩, y2 j y]
      · by_cases q : κ = b.key l
        · intro l' g' e' R t
          obtain ⟨e1, e2⟩ := g'.same p k h1 g1 (e'.trans q)
          rw [e1, e2] at t
          rw [e1, (t.uniq k h1 f1).2]
          exact ⟨c.1, fun j n => .inr (y1 j (List.mem_append_left _ n))⟩
        · exact (y3 κ (Finset.mem_erase.2 ⟨q, i⟩) n).mono fun _ => .inr
    · obtain ⟨u, Y, y1, y2, y3⟩ := ih2 g2 c
      refine ⟨u, fun j => j = l ∨ Y j, fun j n => (List.mem_cons.1 n).imp_right (y1 j), ?_,
        fun κ i n => (y3 κ i n).mono fun _ => .inr⟩
      rintro j (rfl | y)
      exacts [⟨g1, fun q => i (u q), x, e, a⟩, y2 j y]
theorem TVBoth_settles {M u Rs M'} (d : ∀ κ ∈ M, S.ExpSim b (m.pub F) (S.Seen (get (m.pub F))) κ)
    (r : run (get (m.pub F)) (S.TVBoth b M u Rs) = some M') :
    S.Settled (m.pub F) u ∧ ∀ κ ∈ M', S.ExpSim b (m.pub F) (S.Seen (get (m.pub F))) κ := by
  simp only [TVBoth, run_bind_some, run_test, run_ret, Option.some.injEq] at r
  obtain ⟨o, a, _, a', A', c, rfl⟩ := r
  obtain ⟨-, Y, y1, y2, y3⟩ := visitSim H s k h p (fun l m => ⟨u, o, ⟨a, a'⟩, List.mem_singleton.1 m⟩) c
  have z : ∀ l, Y l → S.Seen (get (m.pub F)) l := fun l y => ⟨fun j => Y j ∨ S.Seen (get (m.pub F)) j, by
    rintro j (y | y)
    · obtain ⟨g, n, x, e, f⟩ := y2 j y
      refine ⟨_, (fitSim p f).1, (fitSim p f).2, (Classical.em (b.key j ∈ M)).elim (fun q => (d _ q).mono (fun _ => .inr)
        j g rfl _ (fitSim p f).1) fun q => (y3 _ ?_ n).mono (fun _ => .inl) j g rfl _ (fitSim p f).1⟩
      exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩), q⟩
    · obtain ⟨R, a, b, c, d⟩ := seen_closed j y
      exact ⟨R, a, b, c, fun k n => .inr (d k n)⟩, .inl y⟩
  exact ⟨⟨o, ⟨a, a'⟩, z _ (y1 _ List.mem_cons_self)⟩, fun κ x =>
    (Finset.mem_union.1 x).elim (d κ) fun x => (y3 κ (Finset.mem_sdiff.1 x).1 (Finset.mem_sdiff.1 x).2).mono z⟩
theorem AccBoth.settled {u} (x : S.AccBoth b (m.pub F) u) : S.Settled (m.pub F) u := by
  obtain ⟨M, Rs, M', y, r⟩ := x
  refine (TVBoth_settles H s k h p ?_ r).1
  clear r
  induction y with
  | nil => simp
  | run _ r ih => exact (TVBoth_settles H s k h p ih r).2
  | union _ _ a c => exact fun g x => (Finset.mem_union.1 x).elim (a g) (c g)
end LazyTwins.Sys
