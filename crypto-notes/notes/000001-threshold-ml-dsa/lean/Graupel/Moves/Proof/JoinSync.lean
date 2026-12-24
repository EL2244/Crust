import Graupel.Moves.Proof.JoinClose
/-! # Across resharing, the join: the pads of a corrupted party -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m : Memory E L} {w : Left E L} {s : Store E L} {t : Low L} {B : Fixed E L} {a : Attempt}

/-- The table of pads after those of i with the signers H of committee c were solved. -/
def wroteAt (c : L.Place) (n : Masked × Context) (i : Party) (H : Finset Party) (e : Party → Pads) (old : Wide.Given L) : Wide.Given L :=
  fun (r, z) => if r = c ∧ z.1 = n ∧ z.2.1 = i ∧ z.2.2 ∈ H ∧ i < z.2.2 then some (e z.2.2)
    else if r = c ∧ z.1 = n ∧ z.2.2 = i ∧ z.2.1 ∈ H ∧ z.2.1 < i then some (e z.2.1) else old (r, z)
theorem wroteAt_eq (c : L.Place) (n i H e old) :
    wroteAt c n i H e old = fun z => if z.1 = c then wrote n i H e (fun y => old (c, y)) z.2 else old z := by
  funext ⟨r, z⟩
  by_cases q : r = c <;> simp only [wroteAt, wrote, q, true_and, false_and, if_true, if_false]
theorem same_response (z : G.Inv m w s t) {j k x x' y} (h : m.input G.P j B a .lock = some y) (h' : m.input G.P k B a .lock = some y)
    (e : m.input G.P j B a .response = some x) (e' : m.input G.P k B a .response = some x') : x = x' := by
  simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h' e e'
  obtain ⟨Y, a1, v, a2, rfl⟩ := h; obtain ⟨Y', b1, v', b2, q⟩ := h'
  obtain ⟨_, c1, _, c2, rfl⟩ := e; obtain ⟨_, d1, _, d2, rfl⟩ := e'
  cases a1.symm.trans c1; cases a2.symm.trans c2; cases b1.symm.trans d1; cases b2.symm.trans d2
  obtain ⟨q1, q2, q3, q4, -⟩ := Input.lock.inj q
  obtain ⟨_, h, -, -, e, -, f, -⟩ := z.live a1; obtain ⟨_, h', -, -, e', -, f', -⟩ := z.live b1
  cases e.symm.trans e'
  rw [Live.onResponse, Live.onResponse, q1, q2, q3, q4, ← f, ← f']
theorem goal_sync (j B a k) : G.Goal (.sync j B a k) := fun m w s t l z n => by
  simp only [Code.serve, show Memory.input G.P { m with freed := l } j B a = m.input G.P j B a from rfl]
  split; swap; · exact z.no _
  rename_i r₀ i x fl e
  refine J.ite Iff.rfl (fun ⟨g0, g⟩ => ?_) fun _ => z.no _
  obtain ⟨rfl, rfl, rfl⟩ := z.good.chain.input e
  subst g0
  set r₀ := x.batch.t.c with hr
  set b₀ := m.book r₀ with h₀
  set H := (b₀.honest Input.set x).erase i
  set m₁ : Memory E L := { m with book := m.booked r₀ (·.drop Input.set x i) }
  have mi : i ∈ b₀.marked := z.good.pads.falling _ fl
  have only {y k} (q : y ∈ b₀.seen) (u : k ∈ b₀.honest Input.set y) (d : k ≠ i) : k ∉ b₀.marked := fun c =>
    d (Prod.mk.inj (Option.some.inj ((z.good.pads.synced _ y q k c u).symm.trans fl))).2
  have hH : H = x.batch.t.signers \ b₀.marked := Subset.antisymm
    (fun k u => mem_sdiff.2 ⟨(mem_sdiff.1 (mem_of_mem_erase u)).1, only g.1 (mem_of_mem_erase u) (ne_of_mem_erase u)⟩) fun k u =>
    mem_erase.2 ⟨fun d => (mem_sdiff.1 u).2 (d ▸ mi), sdiff_subset_sdiff Subset.rfl ((z.good.pads.out _ x).trans inter_subset_left) u⟩
  let c := i ∉ b₀.sent x ∧ b₀.Last Input.set x i
  obtain ⟨fr, sub, eL, hf⟩ : ∃ fr, m.freed ⊆ fr ∧ (match x with
      | .lock W _ v' .. => if c then G.codeL.note m₁ x.batch x.attempt H W.μ ((v' x.attempt).getD 0) else m₁
      | _ => m₁) = { m₁ with freed := fr } ∧ ∀ W o v' a ct hs, x = .lock W o v' a ct hs → c →
      (∀ k ∈ H, ∃ y ∈ m.live k W.toFixed a, frees G.P G.κ y ((v' a).getD 0)) → W.μ ∈ fr := by
    cases x with
    | lock W o v' a ct hs =>
      refine ⟨_, freed_sub (m := m₁), note_left, fun _ _ _ _ _ _ d q q' => ?_⟩
      cases d; rw [freedAt]; erw [if_pos (And.intro q q')]; exact List.mem_cons_self
    | _ => exact ⟨_, List.Subset.refl _, rfl, nofun⟩
  have st := Step.sync (P := G.P) fr fl g.1 g.2.1 g.2.2.1 sub
  have r := z.good.grows st; have g' := z.good.step st
  set m' : Memory E L := { m with book := m.booked r₀ (·.drop Input.set x i), freed := fr }
  have bk : m'.book = update m.book r₀ (b₀.drop Input.set x i) := rfl
  have bk' : m'.book r₀ = b₀.drop Input.set x i := update_self ..
  have nb : ¬ m.bad := fun q => n (.inl q)
  have nx : G.Next m m' := ⟨r, fun _ _ _ => rfl, rfl, books_eq (·.marked) bk rfl, rfl⟩
  have st' (d) : (m'.book d).sent = (m.book d).sent := books_eq (·.sent) bk rfl d
  have hon : (m'.book r₀).honest Input.set x = H := by
    rw [bk', Book.honest, Book.drop_out, if_pos rfl, sdiff_insert]; rfl
  have off {d y} (q : y ≠ x) : (m'.book d).honest Input.set y = (m.book d).honest Input.set y :=
    books_eq (·.honest Input.set y) bk (by rw [Book.honest, Book.drop_out, if_neg q]; rfl) d
  have new (d y) (q : Closed m' d y) : y = x ∨ Closed m d y := (Classical.em _).imp id fun u =>
    ⟨books_eq (·.seen) bk rfl d ▸ q.1, off u ▸ st' d ▸ q.2⟩
  have still (q : ¬ c) : G.Later m' s.tossed t t := nx.later z fun d y _ u => (new d y u).elim (fun p => by
    subst p
    cases g'.pads.home _ _ u.1
    have u' : H ⊆ b₀.sent y := hon ▸ st' _ ▸ u.2
    exact ⟨g.1, (insert_erase g.2.1).ge.trans (insert_subset (by_contra fun d => q ⟨d, u'⟩) u')⟩) id
  have fin (u : Pads) (t') (k : G.Later m' s.tossed t t') : G.J t'
      ((fun v => ((), (⟨b₀.drop Input.set x i, wrote (x.name G.P) i H (solve i H u v) fun y => w.pads.2.1 (r₀, y),
        update (w.pads.2.2 r₀) x fun k => w.pads.2.2 r₀ x k + Up.signed i k (solve i H u v k)⟩ : Pad.State (pads L G.P)))) <$>
        sample (unif (Party → Pads)))
      ((fun v => { s with
        edge := wroteAt r₀ (x.name G.P) i H (solve i H u v) w.pads.2.1
        inner := update s.inner x fun k => s.inner x k + Up.signed i k (solve i H u v k) }) <$> sample (unif (Party → Pads)))
      fun a b t' => G.Inv m' { w with pads := (update m.book r₀ a.2.book,
        (fun y => if y.1 = r₀ then a.2.edge y.2 else w.pads.2.1 y), update w.pads.2.2 r₀ a.2.inner) } b t' := by
    refine J.draw _ fun v => .ret ?_
    refine z.pads st rfl (fun _ _ _ => rfl) rfl rfl rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) nx.marked (wroteAt_eq ..) rfl (fun d y k u v => ?_)
      k.1 k.2.1 k.2.2
    replace u : k ∈ (m.book d).sent y := st' d ▸ u
    have := z.tied.worth z.good r d y k u (sdiff_subset_sdiff Subset.rfl ((r.book d).out y (z.good.pads.seen u)) v)
    by_cases q : y = x
    · subst q
      cases z.good.pads.home _ _ (z.good.pads.seen u)
      simp only [r₀, update_self, this, add_assoc]
    · by_cases q' : d = r₀
      · subst q'; simpa only [update_self, update_of_ne q] using this
      · simpa only [update_of_ne q, update_of_ne q'] using this
  refine J.map (mid := fun a b t' => G.Inv m' a b t') (J.mapLeft ?_) fun a b t' q => .inr ⟨rfl, ?_, (congrArg (G.Inv · a b t') eL).mpr q⟩
  swap
  · suffices ∃ f, _ = { m' with freed := f } from this.imp fun f h => h.trans (congrArg (fun M : Memory E L => { M with freed := f }) eL).symm
    cases x; any_goals exact ⟨l, rfl⟩
    exact ⟨_, note_right⟩
  rw [padding_run]
  refine J.mapLeft ?_
  simp only [Pad.idealHost, codeR, imitating, Store.sync, z.tied.book, z.tied.edge]
  by_cases i1 : i ∈ b₀.sent x
  · rw [if_pos i1, if_pos i1]
    refine .left (G.U.ret _) (.right (b := w.pads.2.2 r₀ x i) (w' := t) ?_ (fin _ _ (still fun q => q.1 i1)))
    refine (G.R t).same ((G.R t).map _ (run_worth (i := (r₀, i)) (fun z _ => G.right_top t z) (z.flags.looks mi)
      { m with freed := l } x (fun _ q => at'_seat q) fun _ q => Chain.seat (m := m) z.good.chain q)) ?_
    obtain ⟨_, d⟩ := sent_at z.good i1
    rw [z.tied.inner _ x i i1 g.2.1, z.tied.share i _ (at'_bound d) mi]; exact add_sub_cancel_left ..
  rw [if_neg i1, if_neg i1]
  by_cases i2 : b₀.Last Input.set x i
  swap
  · rw [if_neg i2, if_neg i2]; exact J.draw _ fun u => fin u _ (still fun q => i2 q.2)
  rw [if_pos i2, if_pos i2]
  have nw : x.masked ≠ .w := fun d => by
    cases x <;> cases d
    exact i1 (z.good.pads.whole _ _ _ g.1 g.2.1)
  have sent (k) (q : k ∈ H) := (sent_live z.good (i2 q) nw).1
  have cl : Closed m' r₀ x := ⟨(r.book _).seen g.1, hon ▸ st' _ ▸ i2⟩
  obtain ⟨j', jH⟩ := g.2.2.1
  obtain ⟨-, y', ey⟩ := sent_live z.good (i2 jH) nw
  have ng := not_given z nb nw (live_settled z ey) (hH ▸ jH) fun x' a1 a2 a3 cl' u => by
    have := (sent_live z.good u (a3 ▸ nw)).1
    rw [a1, a2, a3, sent _ jH] at this
    cases this; exact i1 (cl'.2 g.2.1)
  obtain ⟨t₁, k₁, law⟩ : ∃ t₁, G.Later m' s.tossed t t₁ ∧ lawWith G.right (s.total G.P { m with freed := l } x H) t =
      .pure (∑ k ∈ H, G.worth m' x k, t₁) := by
    cases x with
    | w => exact absurd rfl nw
    | value W o a ct =>
      exact closing_value z nx hH ⟨_, jH⟩ sent (fun q => ng (z.flags.told _ q)) cl fun d y k q =>
        (new d y q).resolve_left (by rintro rfl; cases k)
    | response W o v' a ct =>
      obtain ⟨t₁, a1, -, a2⟩ := closing_response (M := { m with freed := l }) z nx g'.chain hH ⟨_, jH⟩ sent
        (Option.not_isSome_iff_eq_none.1 fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q
          ng ((z.flags.sealed _ _ q).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)) cl hon (fun d y _ => new d y) (fun _ => rfl) rfl fun _ => rfl
      exact ⟨t₁, a1, a2⟩
    | lock W o v' a ct hs =>
      refine closing_lock z nx g' nb (nx.later z fun d y k q => (new d y q).resolve_left (by rintro rfl; cases k)) hH ⟨_, jH⟩ sent
        (fun q => ng (z.flags.locked _ q)) cl (fun k q y d k' u => ?_) (hf _ _ _ _ _ _ rfl ⟨i1, i2⟩)
      have d : m.input G.P k W.toFixed a .response = some y := d
      obtain ⟨y₀, d₀⟩ : ∃ y₀, m.input G.P j W.toFixed a .response = some y₀ := by
        simp only [Memory.input, Input.batch, Input.attempt, Input.masked, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
        obtain ⟨Y, a1, v, a2, -⟩ := e; exact ⟨_, Y, a1, v, a2, rfl⟩
      cases same_response z e (sent k q) d₀ d
      rw [off (by rintro rfl; cases (z.good.chain.input d).2.2)] at u
      exact hH ▸ mem_sdiff.2 ⟨by have := (mem_sdiff.1 u).1; rwa [Input.set, (input_seen z.good d).2] at this,
        only (input_seen z.good d).1 u fun q => g.2.2.2 rfl _ d₀ (q ▸ u)⟩
  refine .left (G.U.ret _) (.right (b := -∑ k ∈ H, w.pads.2.2 r₀ x k) (w' := t₁) ?_ (fin _ _ k₁))
  rw [lawWith_map, law, PMF.pure_map, sum_congr rfl fun k q => z.tied.worth z.good r _ x k (i2 q) (mem_of_mem_erase q), sum_add_distrib]
  exact congrArg (fun v => PMF.pure (v, t₁)) (sub_add_cancel_left ..)
end Graupel.Reshare.Moves.Wide.Scene
