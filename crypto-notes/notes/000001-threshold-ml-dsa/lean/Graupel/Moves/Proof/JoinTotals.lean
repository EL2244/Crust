import Graupel.Moves.Proof.JoinFrame
/-! # Across resharing, the join: the sums from below are the sums of the parties' values -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m m' M : Memory E L} {w : Left E L} {s : Store E L} {t : Low L} {c : Tossed L}
  {B : Fixed E L} {a : Attempt} {H : Finset Party} {x : Input E L}

/-- What the honest signers share with the game on sums, once each of them has picked. -/
structure Shared (G : Scene E L) (m : Memory E L) (t : Low L) (B : Fixed E L) (a : Attempt) (H H₀ : Finset Party)
    (h : Sums.Kept L (Vec 5 Fq)) (y : Party → Live E L) : Prop where
  (settled : m.settled B a = some H₀) (sub : H ⊆ H₀) (kept : t.1.kept (G.name B a) = some h) (set : h.x.S = B.t.signers)
  (honest : h.x.S \ t.1.deal.fallen h.x.c = H) (τ : h.x.τ = G.name B a) (sum : h.y = ∑ j ∈ H₀, G.first m B a j)
  (who : ∀ k ∈ H, m.bound k B = some (h.x.who k)) (live : ∀ k ∈ H, m.live k B a = some (y k))
  data : ∀ k ∈ H, (y k).j = k ∧ (y k).B = B ∧ (y k).a = a ∧ (y k).s = h.x.who k ∧ (y k).b = E.eval G.P.T h.α ∧
    (y k).pick = (h.name, h.c) ∧ (y k).W.μ = h.mu
  home : h.x.c = B.t.c
theorem Inv.shared (z : G.Inv m w s t) (e : H = B.t.signers \ (m.book B.t.c).marked) (ne : H.Nonempty) (all : ∀ k ∈ H, (m.live k B a).isSome) :
    ∃ H₀ h y, Shared G m t B a H H₀ h y := by
  choose y hy using fun k (l : k ∈ H) => Option.isSome_iff_exists.1 (all k l)
  obtain ⟨j, l⟩ := ne
  obtain ⟨H₀, h, a1, -, a2, -, -, a3, a4, -, -, a5, a6, a7⟩ := z.live (hy j l)
  have sub : H ⊆ H₀ := e ▸ (z.good.pads.settled a1).2.2.1
  refine ⟨H₀, h, fun k => if l : k ∈ H then y k l else y j ‹_›, a1, sub, a2, a3, by rw [a3, a7, z.flags.fallen, e], a4, a6,
    fun k l => a5 k (sub l), fun k l => by rw [dif_pos l, hy], fun k l => ?_, a7⟩
  obtain ⟨_, h', -, -, b2, b3, b4, -, -, b5, b6, -⟩ := z.live (hy k l)
  cases a2.symm.trans b2
  obtain ⟨c1, c2, c3, -, c4, -⟩ := z.good.chain.live (hy k l)
  simp only [dif_pos l]
  exact ⟨c1, c2, c3, Option.some.inj (c4.symm.trans (a5 k (sub l))), b6.symm, Prod.ext b3.symm b4.symm, b5.symm⟩
variable {H₀ : Finset Party} {h : Sums.Kept L (Vec 5 Fq)} {y : Party → Live E L}
/-- The state below after the sum for v. -/
def toldAt (t : Low L) (τ : Name) (l : List (Place L)) : Low L := ({ t.1 with taken := l ++ t.1.taken, told := update t.1.told τ true }, t.2)
theorem total_value (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) (ne : H.Nonempty) {W o ct}
    (all : ∀ k ∈ H, (y k).onValue G.P = .value W o a ct) (e : W.toFixed = B) (n : ¬ t.1.told (G.name B a)) : ∃ l : List (Place L),
    (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ z.u = .valueNoise) ∧
    lawWith G.right (s.total G.P M (.value W o a ct) H) t = .pure (∑ k ∈ H, G.worth m (.value W o a ct) k, toldAt t (G.name B a) l) := by
  have j := lead_mem ne
  subst e
  let x := (Input.value W o a ct).context G.P
  have law := law_tell (G := G) (j := lead H) (x := x) f.stock u.kept
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g f (u.who k (u.honest ▸ q)) rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.value E G.P.T (lead H) x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨u.who k q, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  refine (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ ((sum_value _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, (y k).valueV G.coins G.P (G.κ.2 (W.t.c, k)), 0) = G.worth m _ k)))))
  simp only [Option.getD_some, total, Finset.sum_apply, Int.cast_sum]
  refine congrArg (fun v => (((0 : Vec 6 Fq), v, 0) : Pads)) (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l; obtain ⟨c1, -, c3, -, c5, c6, -⟩ := u.data _ j
  have ct := (Input.value.inj (all k l)).2.2.2; have ct' := (Input.value.inj (all _ j)).2.2.2
  rw [c1, c3, c5, c6] at ct'
  rw [Live.valueV, all k l, ct, d4, d2, d1]
  simp only [noisy, Sums.Family.place, Sums.Kept.value, u.set, u.τ, ct']
  rw [u.home]; rfl
theorem Flags.tell (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count) (e' : ∀ r, (m'.book r).marked = (m.book r).marked)
    (e'' : m'.held = m.held) (new : ∀ r x, x.masked = .response → Closed m' r x → Closed m r x) {l : List (Place L)}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ z.u = .valueNoise) (k : x.masked = .value)
    (cl : Closed m' x.batch.t.c x) : G.Flags m' c (toldAt t (G.name x.batch x.attempt) l) := by
  have f := f.grows r (fun _ _ => id) e e' e'' new
  refine { f with told := fun τ q => ?_, taken := fun z q => ?_ }
  · by_cases d : τ = G.name x.batch x.attempt; exacts [⟨x, k, d, cl⟩, f.told τ (by simpa [toldAt, d] using q)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, r.bound _ _ _ a1, by simp [a2, a3, Given, toldAt]⟩
    · refine (f.taken z q).imp fun B d => ⟨d.1, ?_⟩
      have := d.2; revert this; cases z.u <;> first | exact id | exact opened_at

/-! ## The sum for z -/
def sealedAt (t : Low L) (τ : Name) (keys : Party → Context) (l : List (Place L)) : Low L :=
  ({ t.1 with taken := l ++ t.1.taken, sealed := update t.1.sealed τ (some keys) }, t.2)
theorem nonce_at {k} {Y : Live E L} (e : m.live k B a = some Y) :
    modq (Y.toAt.nonceV G.coins G.P (G.κ.2 (B.t.c, k))).1 = G.first m B a k := by
  obtain ⟨u, _, _, _, e1, -, -, rfl⟩ := Memory.live_eq.1 e; rw [first, e1]; rfl
theorem total_response (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) {W o v' ct}
    (all : ∀ k ∈ H, (y k).onResponse G.P v' = .response W o v' a ct) (e : W.toFixed = B) (n : t.1.sealed (G.name B a) = none)
    (hH : H = B.t.signers \ (m.book B.t.c).marked) (share : G.Shown m s.share) (e1 : ∀ k, M.at' k B a = m.at' k B a)
    (e2 : M.settled = m.settled) (keys : ∀ k ∈ H, M.input G.P k B a .lock = some ((y k).onLock G.P v' ((v' a).getD 0))) :
    ∃ l : List (Place L), (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ (z.u = .responseNoise ∨ z.u = .unlock)) ∧
    lawWith G.right (s.total G.P M (.response W o v' a ct) H) t = .pure (∑ k ∈ H, G.worth m (.response W o v' a ct) k,
      sealedAt t (G.name B a) (fun k => (M.input G.P k B a .lock).elim ⟨0, 0, 0⟩ (·.context G.P)) l) := by
  subst e
  let x := (Input.response W o v' a ct).context G.P
  let K (k : Party) : Context := (M.input G.P k W.toFixed a .lock).elim ⟨0, 0, 0⟩ (·.context G.P)
  have hK (k) (l : k ∈ H) : K k = ((y k).onLock G.P v' ((v' a).getD 0)).context G.P := by simp only [K, keys k l, Option.elim_some]
  have att (k) (l : k ∈ H) : (K k).attempt = a := by rw [hK k l]; exact (u.data k l).2.2.1
  have n' : ¬ (t.1.sealed (G.name W.toFixed a)).isSome := by simp [n]
  have law := law_seal (G := G) (x := x) (keys := K) f.stock u.kept n (take_eq fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl
    exacts [unused g f (u.who k (u.honest ▸ q)) rfl n', unused g f (u.who k (u.honest ▸ q)) (att k (u.honest ▸ q)) n'])
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.response G.P.T x).place, h.string K]) fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl; exacts [⟨u.who k q, rfl, .inl rfl⟩, ⟨u.who k q, att k q, .inr rfl⟩], ?_⟩
  rw [Store.total, lawWith_seq, below_law]; erw [law]; rw [PMF.pure_bind]
  obtain ⟨-, s1, s2, -⟩ := g.pads.settled u.settled
  have out {k} (l : k ∈ H₀ \ H) : k ∈ (m.book W.t.c).marked := by
    by_contra d; exact (mem_sdiff.1 l).2 (hH ▸ mem_sdiff.2 ⟨s1 (mem_sdiff.1 l).1, d⟩)
  refine (G.R _).seq ((G.R _).each (v := fun k => if k ∈ H₀ \ H then raised (G.first m W.toFixed a k) else 0) fun k => ?_)
    ((G.R _).same ((G.R _).ret _) ?_)
  · rw [e1, e2, u.settled, first]
    cases d : m.at' k W.toFixed a with
    | none => exact (G.R _).same ((G.R _).ret _) (by split_ifs; exacts [(funext fun i => by simp [Sign.raised]), rfl])
    | some v =>
      refine (G.R _).ite (fun l => ?_) fun _ => (G.R _).ret _
      rw [share k _ (at'_bound d) (out l)]
      exact (G.R _).map _ (run_nonce (fun z q => G.right_look ((Prod.mk.inj q).1 ▸ (Prod.mk.inj q).2 ▸ f.fallen _ ▸ out l)) (at'_seat d))
  refine Eq.trans ?_ ((sum_response _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, 0, 0, (y k).responseV G.top G.coins G.P (G.κ.2 (W.t.c, k)) v' ((v' a).getD 0)) = G.worth m _ k)))
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, 0, v) : Pads)) ?_
  rw [Option.getD_some, sum_ite, u.sum, ← sum_sdiff u.sub, raised_add, raised_sum, raised_sum, add_assoc, add_assoc, add_sub_cancel_left]
  simp only [Live.responseV, sum_add_distrib, add_assoc]
  refine congrArg₂ _ (sum_congr rfl fun k l => by rw [nonce_at (u.live k l)]) (congrArg₂ _ (funext fun i => ?_) (sum_congr rfl fun k l => ?_))
  · simp only [Up.fine, total, Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun k l => ?_
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
    rw [all k l, d4, d2, d1, d6]
    simp only [noisy, Sums.Family.place, Sums.Kept.response, u.set]
    rw [u.home]; rfl
  · obtain ⟨d1, d2, d3, d4, -⟩ := u.data k l
    unfold Sums.Kept.string; rw [← hK k l, d4, d3, d2, d1, u.τ, u.home]
theorem Flags.seal (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count) (e' : ∀ r, (m'.book r).marked = (m.book r).marked)
    (e'' : m'.held = m.held) (new : ∀ r z, z.masked = .response → Closed m' r z → z = x ∨ Closed m r z) {l : List (Place L)} {keys}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ (z.u = .responseNoise ∨ z.u = .unlock))
    (k : x.masked = .response) (cl : Closed m' x.batch.t.c x)
    (hk : ∀ k ∈ (m'.book x.batch.t.c).honest Input.set x, ∃ z, m'.input G.P k x.batch x.attempt .lock = some z ∧ keys k = z.context G.P) :
    G.Flags m' c (sealedAt t (G.name x.batch x.attempt) keys l) := by
  have up (τ) (q : (t.1.sealed τ).isSome) : (update t.1.sealed (G.name x.batch x.attempt) (some keys) τ).isSome := by
    rw [update_apply]; split_ifs; exacts [rfl, q]
  have st {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
    let ⟨H, q⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (r.settled _ _ H q)
  refine ⟨e ▸ f.count, fun p l => let ⟨B, a, r, a1, a2⟩ := f.used p l; ⟨B, a, r, st a1, a2⟩,
    fun τ l => (f.opened τ l).imp fun _ q => ⟨q.1, st q.2⟩, fun τ l => (f.told τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows r⟩,
    fun τ l => (f.locked τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows r⟩, fun τ K q => ?_, fun d z a b => ?_, fun z q => ?_,
    List.Subset.trans f.mus r.mus, List.Subset.trans f.freed r.freed, fun r => (f.fallen r).trans (e' r).symm,
    f.deal, f.stock, e'' ▸ f.held⟩
  · by_cases d : τ = G.name x.batch x.attempt
    · subst d; obtain rfl : keys = K := by simpa [sealedAt] using q
      exact ⟨x, k, rfl, cl, hk⟩
    · exact (f.sealed τ K (by simpa [sealedAt, d] using q)).imp fun z q => ⟨q.1, q.2.1, q.2.2.1.grows r, fun k u =>
        (q.2.2.2 k (sdiff_subset_sdiff Subset.rfl ((r.book _).out z q.2.2.1.1) u)).imp fun _ d => ⟨r.input d.1, d.2⟩⟩
  · rcases new d z a b with rfl | b; exacts [by simp [sealedAt], up _ (f.closed d z a b)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, r.bound _ _ _ a1, by rcases a3 with a3 | a3 <;> simp [a2, a3, Given, sealedAt]⟩
    · exact (f.taken z q).imp fun B d => ⟨r.bound _ _ _ d.1, by
      refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2; exacts [fun _ => id, fun _ => id, up, fun _ => id]⟩

/-! ## The sum for the lock -/
def lockedAt (t : Low L) (τ : Name) (l : List (Place L)) (f : List Bytes) : Low L :=
  ({ t.1 with taken := l ++ t.1.taken, locked := update t.1.locked τ true }, t.2.1, f)
theorem total_lock (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) (ne : H.Nonempty) {W o v' ct hs keys}
    (all : ∀ k ∈ H, (y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs) (e : W.toFixed = B) (n : ¬ t.1.locked (G.name B a))
    (sealed : t.1.sealed (G.name B a) = some keys) (hk : ∀ k ∈ H, keys k = (Input.lock W o v' a ct hs).context G.P) :
    ∃ l : List (Place L), (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ z.u = .lockNoise) ∧
    lawWith G.right (s.total G.P M (.lock W o v' a ct hs) H) t = .pure (∑ k ∈ H, G.worth m (.lock W o v' a ct hs) k,
      lockedAt t (G.name B a) l (if ∀ k ∈ H, frees G.P G.κ (y k) ((v' a).getD 0) then W.μ :: t.2.2 else t.2.2)) := by
  have j := lead_mem ne
  subst e
  let x := (Input.lock W o v' a ct hs).context G.P
  have law := law_lock (G := G) (j := lead H) (l' := (v' a).getD 0) (x := x) f.stock u.kept sealed
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g f (u.who k (u.honest ▸ q)) rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.lock E G.P.T (lead H) ((v' a).getD 0) 0 x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨u.who k q, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  obtain ⟨c1, -, c3, -, c5, c6, c7⟩ := u.data _ j
  refine (PMF.pure_map ..).trans (congrArg₂ (fun v b => PMF.pure (v, lockedAt t (G.name W.toFixed a) _ b)) (Eq.trans ?_ ((sum_lock _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, 0, (y k).lockV G.top G.coins G.P (G.κ.2 (W.t.c, k)) v' ((v' a).getD 0), 0) = G.worth m _ k)))) ?_)
  swap
  · refine if_congr (forall₂_congr fun k l => ?_) (by rw [← c7, (Input.lock.inj (all _ j)).1]) rfl
    obtain ⟨d1, -, d3, -, d5, d6, -⟩ := u.data k l
    rw [frees, d1, d3, d5, d6, u.τ, show G.κ.1 = G.keys from rfl]
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, v, 0) : Pads)) (funext fun π => ?_)
  simp only [Option.getD_some, total, Finset.sum_apply, Int.cast_sum, Nat.cast_sum, ← sum_add_distrib, u.set]
  refine ((if_congr Iff.rfl rfl sum_const_zero.symm).trans (sum_ite_irrel ..).symm).trans (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
  have v : lockValues (Sums.holding G.P.T k (G.κ.2 (W.t.c, k))) W.t.signers (matricesV G.top (G.name W.toFixed a) h.name ((v' a).getD 0))
      ((y (lead H)).products G.P ((v' a).getD 0)) = lockValues _ _ _ ((y k).products G.P ((v' a).getD 0)) :=
    lockValues_congr (congrFun ((Input.lock.inj (all _ j)).2.2.2.2.2.trans (Input.lock.inj (all k l)).2.2.2.2.2.symm))
      fun q => by rw [lead_least (u.sub.trans (g.pads.settled u.settled).2.1) l q]
  rw [Live.lockV]
  rw [all k l, d4, d3, d2, d6, d1, ← v]
  by_cases q : π.val < lockPlaces #W.t.signers
  · rw [if_pos q, if_pos q]; unfold Sums.Kept.string; rw [hk k l]
    simp only [noisy, Sums.Family.place, Sums.Kept.lock, u.set, u.τ, if_pos q]
    rw [u.home, show (y (lead H)).products G.P ((v' a).getD 0) = fun k => E.switch (lead H) G.P.T k (E.lockInput (lead H) G.P.T (E.eval G.P.T h.α)
      a.position h.c ((v' a).getD 0) k) from funext fun k => by rw [Live.products, c1, c3, c5, c6]]
    rfl
  · rw [if_neg q, if_neg q]
theorem Flags.lock (f : G.Flags m c t) {l : List (Place L)} {fr}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ z.u = .lockNoise) (k : x.masked = .lock)
    (cl : Closed m x.batch.t.c x) (hf : fr ⊆ m.freed) : G.Flags m c (lockedAt t (G.name x.batch x.attempt) l fr) := by
  refine { f with locked := fun τ q => ?_, taken := fun z q => ?_, freed := hf }
  · by_cases d : τ = G.name x.batch x.attempt; exacts [⟨x, k, d, cl⟩, f.locked τ (by simpa [lockedAt, d] using q)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, a1, by simp [a2, a3, Given, lockedAt]⟩
    · exact (f.taken z q).imp fun B d => ⟨d.1, by
      refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2; exacts [fun _ => id, fun _ => id, fun _ => id, fun _ => opened_at]⟩
end Graupel.Reshare.Moves.Wide.Scene
