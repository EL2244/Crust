import Graupel.Resets.Proof.JoinFrame
/-! # The join under copies: the sums from below are the sums of the parties' values -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law matricesV)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed lead_mem lead_least raised_sum listed sum_value sum_lock sum_response toldAt sealedAt lockedAt given_mono opened_at
  lockValues_congr law_tell law_seal law_lock take_eq)
variable {E : Evaluator} {G : Scene E} {m m' M : Memory E} {w : Left E} {s : Store E} {t : Low} {c : Tossed}
  {W : Content E} {o : Seeds} {a : Attempt} {x : Input E}

/-- What the honest signers share with the game on sums, once each of them has picked on the same view and openers. -/
structure Shared (G : Scene E) (m : Memory E) (t : Low) (W : Content E) (o : Seeds) (a : Attempt) (h : Sums.Kept (Vec 5 Fq))
    (y : Party → Live E) : Prop where
  (kept : t.1.kept (G.name W.toFixed a) = some h) (set : h.x.S = W.t.signers) (honest : h.x.S \ t.1.fallen = G.hon W.toFixed)
  (τ : h.x.τ = G.name W.toFixed a) (sum : h.y = ∑ j ∈ G.hon W.toFixed, G.first m W.toFixed a j) (mu : h.mu = W.μ)
  (live : ∀ k ∈ G.hon W.toFixed, m.live ⟨k, W, o, a⟩ = some (y k))
  data : ∀ k ∈ G.hon W.toFixed, (y k).j = k ∧ (y k).B = W.toFixed ∧ (y k).a = a ∧ (y k).s = h.x.who k ∧ (y k).b = E.eval G.P.T h.α ∧
    (y k).pick = (h.name, h.c) ∧ (y k).W = W ∧ (y k).o = o
theorem Inv.shared (z : G.Inv m w s t) (ne : (G.hon W.toFixed).Nonempty) (all : ∀ k ∈ G.hon W.toFixed, (m.live ⟨k, W, o, a⟩).isSome) :
    ∃ h y, Shared G m t W o a h y := by
  choose y hy using fun k (l : k ∈ G.hon W.toFixed) => Option.isSome_iff_exists.1 (all k l)
  obtain ⟨j, l⟩ := ne
  have sent (k) (l : k ∈ G.hon W.toFixed) := z.good.chain.steered (Option.isSome_of_mem (live_data (hy k l)).2.2.2.2.2.2)
  have st := z.shows W j l (fun k l => (sent k l).1) a (sent j l).2
  obtain ⟨h, a2, -, -, a3, a4, a7, -, a5, a6⟩ := z.live st (hy j l)
  refine ⟨h, fun k => if l : k ∈ G.hon W.toFixed then y k l else y j ‹_›, a2, a3, by rw [a3, z.flags.fallen]; rfl, a4, a6, a7,
    fun k l => by rw [dif_pos l, hy], fun k l => ?_⟩
  obtain ⟨h', b2, b3, b4, -, -, -, b6, -⟩ := z.live st (hy k l)
  cases a2.symm.trans b2
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := live_data (hy k l)
  obtain ⟨u, p, e1, -, e⟩ := Memory.live_eq.1 (hy k l)
  obtain ⟨-, -, -, ⟨_, d⟩, -⟩ := at'_data e1
  obtain ⟨_, d'⟩ := a5 k l
  simp only [dif_pos l]
  exact ⟨c1, c2, c3, e ▸ (Prod.mk.inj (Option.some.inj (d.symm.trans d'))).1, b6.symm, Prod.ext b3.symm b4.symm, c4, c5⟩
/-- Each point of the list has a use that p allows, and reads the context of an input in use under the name τ. -/
def Marks (G : Scene E) (m : Memory E) (τ : Name) (p : Use → Prop) (l : List Place) : Prop :=
  ∀ z ∈ l, p z.u ∧ ∃ x ∈ m.book.seen, x.name G.P = (kind z.u, z.x) ∧ G.name x.batch x.attempt = τ
theorem Flags.more (f : G.Flags m c t) (r : Grows m m') {t' : Sums.Tries (Vec 5 Fq)} {τ p l} (hl : G.Marks m' τ p l)
    (new : ∀ u, p u → Falls.Wide.Scene.Given t' τ u) (old : ∀ τ u, Falls.Wide.Scene.Given t.1 τ u → Falls.Wide.Scene.Given t' τ u) :
    ∀ z ∈ l ++ t.1.taken, ∃ x ∈ m'.book.seen, x.name G.P = (kind z.u, z.x) ∧
      Falls.Wide.Scene.Given t' (G.name x.batch x.attempt) z.u := fun z q => (List.mem_append.1 q).elim
  (fun q => let ⟨a, x, b, d, e⟩ := hl z q; ⟨x, b, d, e ▸ new _ a⟩) fun q => let ⟨x, b, d, e⟩ := f.taken z q; ⟨x, r.book.seen b, d, old _ _ e⟩
variable {h : Sums.Kept (Vec 5 Fq)} {y : Party → Live E}

/-! ## The sum for v -/
theorem total_value (g : Good G.P m') (r : Grows m m') (f : G.Flags m c t) (u : Shared G m t W o a h y) (ne : (G.hon W.toFixed).Nonempty) {ct}
    (all : ∀ k ∈ G.hon W.toFixed, (y k).onValue G.P = .value W o a ct) (seen : .value W o a ct ∈ m'.book.seen)
    (n : ¬ t.1.told (G.name W.toFixed a)) : ∃ l, G.Marks m' (G.name W.toFixed a) (· = .valueNoise) l ∧
    lawWith G.right (total G.P M (.value W o a ct)) t =
      .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.value W o a ct) k, toldAt t (G.name W.toFixed a) l) := by
  have j := lead_mem ne
  let x := (Falls.Wide.Input.value W o a ct).context G.P
  have law := law_tell (G := G.toScene) (l := t.2) (j := lead (G.hon W.toFixed)) (x := x) u.kept
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g r f seen rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (H := G.hon W.toFixed) (f := [(h.value E G.P.T (lead (G.hon W.toFixed)) x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨rfl, _, seen, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  refine (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ ((sum_value _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, u.live k l]; rfl : (0, (y k).valueV G.coins G.P.toSetting (G.κ.2 k), 0) = G.worth m _ k)))))
  simp only [Option.getD_some, Falls.Wide.Scene.total, Finset.sum_apply, Int.cast_sum]
  refine congrArg (fun v => (((0 : Vec 6 Fq), v, 0) : Pads)) (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l; obtain ⟨c1, -, c3, -, c5, c6, -⟩ := u.data _ j
  have ct := (Falls.Wide.Input.value.inj (all k l)).2.2.2; have ct' := (Falls.Wide.Input.value.inj (all _ j)).2.2.2
  rw [c1, c3, c5, c6] at ct'
  rw [Falls.Wide.Live.valueV, all k l, ct, d4, d2, d1]
  simp only [Falls.Wide.Scene.noisy, Sums.Kept.value, u.set, u.τ, ct']
  rfl
theorem Flags.tell (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count)
    (new : ∀ x : Input E, x.masked = .response → m'.Closed G.P x → m.Closed G.P x) {l : List Place}
    (hl : G.Marks m' (G.name x.batch x.attempt) (· = .valueNoise) l) (k : x.masked = .value) (cl : m'.Closed G.P x) :
    G.Flags m' c (toldAt t (G.name x.batch x.attempt) l) := by
  refine { f.grows r (fun _ _ => id) e new with told := fun τ q => ?_, taken := f.more r hl ?_ fun _ _ => ?_ }
  · by_cases d : τ = G.name x.batch x.attempt
    exacts [⟨x, k, d, cl⟩, (f.grows r (fun _ _ => id) e new).told τ (by simpa [toldAt, d] using q)]
  · rintro _ rfl; exact update_self ..
  · refine given_mono (t := t.1) ?_ ?_ ?_ ?_; exacts [fun _ => id, fun _ => opened_at, fun _ => id, fun _ => id]

/-! ## The sum for z -/
theorem nonce_at {k} {Y : Live E} (e : m.live ⟨k, W, o, a⟩ = some Y) :
    modq (Y.toAt.nonceV G.coins G.P.toSetting (G.κ.2 k)).1 = G.first m W.toFixed a k := by
  obtain ⟨u, _, e1, -, rfl⟩ := Memory.live_eq.1 e; rw [first, e1]; rfl
/-- The contexts of the unlock strings. -/
def keys (G : Scene E) (m : Memory E) (W : Content E) (o : Seeds) (v' : ByAttempt (Fin P4)) (a : Attempt) (k : Party) : Context :=
  (m.live ⟨k, W, o, a⟩).elim ⟨0, 0, 0⟩ fun y => (y.onLock G.P v' ((v' a).getD 0)).context G.P
theorem total_response (g : Good G.P m') (r : Grows m m') (f : G.Flags m c t) (u : Shared G m t W o a h y) {v' ct}
    (all : ∀ k ∈ G.hon W.toFixed, (y k).onResponse G.P v' = .response W o v' a ct) (seen : .response W o v' a ct ∈ m'.book.seen)
    (locks : ∀ k ∈ G.hon W.toFixed, (y k).onLock G.P v' ((v' a).getD 0) ∈ m'.book.seen)
    (n : t.1.sealed (G.name W.toFixed a) = none) (hM : G.keys M W o v' a = G.keys m W o v' a) :
    ∃ l, G.Marks m' (G.name W.toFixed a) (fun u => u = .responseNoise ∨ u = .unlock) l ∧
    lawWith G.right (total G.P M (.response W o v' a ct)) t = .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.response W o v' a ct) k,
      sealedAt t (G.name W.toFixed a) (G.keys m W o v' a) l) := by
  let x := (Falls.Wide.Input.response W o v' a ct).context G.P
  have hK (k) (l : k ∈ G.hon W.toFixed) : G.keys m W o v' a k = ((y k).onLock G.P v' ((v' a).getD 0)).context G.P := by
    simp only [keys, u.live k l, Option.elim_some]
  have nm (k) (l : k ∈ G.hon W.toFixed) : G.name ((y k).onLock G.P v' ((v' a).getD 0)).batch ((y k).onLock G.P v' ((v' a).getD 0)).attempt =
      G.name W.toFixed a := by
    obtain ⟨-, -, d3, -, -, -, d7, -⟩ := u.data k l
    show G.name (y k).W.toFixed (y k).a = _
    rw [d3, d7]
  have n' : ¬ (t.1.sealed (G.name W.toFixed a)).isSome := by simp [n]
  have law := law_seal (G := G.toScene) (l := t.2) (x := x) (keys := G.keys m W o v' a) u.kept n (take_eq fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl
    exacts [unused g r f seen rfl n', unused g r f (locks k (u.honest ▸ q)) (Prod.ext rfl (hK k (u.honest ▸ q)).symm)
      (nm k (u.honest ▸ q) ▸ n')])
  rw [u.honest] at law
  refine ⟨_, listed (H := G.hon W.toFixed) (f := [(h.response G.P.T x).place, h.string (G.keys m W o v' a)]) fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl
    exacts [⟨.inl rfl, _, seen, rfl, rfl⟩, ⟨.inr rfl, _, locks k q, Prod.ext rfl (hK k q).symm, nm k q⟩], ?_⟩
  rw [show total G.P M (.response W o v' a ct) = _ from congrArg (fun K => (fun r : Option ResponseShare => ((0, 0, 0, r.getD 0) : Pads)) <$>
    below (.seal (G.name W.toFixed a) x K)) hM]
  refine (lawWith_map ..).trans ?_
  rw [below_law]; erw [law]
  refine (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ ((sum_response _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, u.live k l]; rfl :
      (0, 0, 0, (y k).responseV G.top G.coins G.P.toSetting (G.κ.2 k) v' ((v' a).getD 0)) = G.worth m _ k)))))
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, 0, v) : Pads)) ?_
  rw [Option.getD_some, u.sum, raised_sum]
  simp only [Falls.Wide.Live.responseV, sum_add_distrib, add_assoc]
  refine congrArg₂ _ (sum_congr rfl fun k l => by rw [nonce_at (u.live k l)]) (congrArg₂ _ (funext fun i => ?_) (sum_congr rfl fun k l => ?_))
  · simp only [Up.fine, Falls.Wide.Scene.total, Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun k l => ?_
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
    rw [all k l, d4, d2, d1, d6]
    simp only [Falls.Wide.Scene.noisy, Sums.Kept.response, u.set]
    rfl
  · obtain ⟨d1, d2, d3, d4, -⟩ := u.data k l
    rw [← hK k l, d4, d3, d2, d1, u.τ]
theorem Flags.seal (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count) {v' ct}
    (new : ∀ z : Input E, z.masked = .response → m'.Closed G.P z → z = .response W o v' a ct ∨ m.Closed G.P z) {l : List Place}
    (hl : G.Marks m' (G.name W.toFixed a) (fun u => u = .responseNoise ∨ u = .unlock) l) (cl : m'.Closed G.P (.response W o v' a ct))
    (hk : ∀ k ∈ G.hon W.toFixed, (m.live ⟨k, W, o, a⟩).isSome) : G.Flags m' c (sealedAt t (G.name W.toFixed a) (G.keys m W o v' a) l) := by
  have up (τ) (q : (t.1.sealed τ).isSome) : (update t.1.sealed (G.name W.toFixed a) (some (G.keys m W o v' a)) τ).isSome :=
    upd_isSome.2 (.inr q)
  refine ⟨e ▸ f.count, fun p l => let ⟨B, a, r', a1, a2⟩ := f.used p l; ⟨B, a, r', r.settled.isSome a1, a2⟩,
    fun τ l => (f.opened τ l).imp fun _ q => ⟨q.1, r.settled.isSome q.2⟩,
    fun τ l => (f.told τ l).imp fun _ q => ⟨q.1, q.2.1, closed_grows q.2.2 r⟩,
    fun τ l => (f.locked τ l).imp fun _ q => ⟨q.1, q.2.1, closed_grows q.2.2 r⟩, fun τ K q => ?_, fun z a b => ?_,
    f.more r hl ?_ fun _ _ => ?_,
    List.Subset.trans f.mus r.mus, List.Subset.trans f.freed r.freed, f.fallen⟩
  · rcases upd_cases q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    · refine ⟨W, o, v', a, ct, rfl, cl, fun k u => ?_⟩
      obtain ⟨Y, d⟩ := Option.isSome_iff_exists.1 (hk k u)
      exact ⟨Y, r.live d, by simp only [keys, d, Option.elim_some]⟩
    · obtain ⟨W, o, v', a, ct, a1, a2, a3⟩ := f.sealed τ K q
      exact ⟨W, o, v', a, ct, a1, closed_grows a2 r, fun k u => (a3 k u).imp fun _ d => ⟨r.live d.1, d.2⟩⟩
  · rcases new z a b with rfl | d; exacts [upd_isSome.2 (.inl rfl), up _ (f.closed z a d)]
  · rintro _ (rfl | rfl) <;> exact upd_isSome.2 (.inl rfl)
  · refine given_mono (t := t.1) ?_ ?_ ?_ ?_; exacts [fun _ => id, fun _ => id, up, fun _ => id]

/-! ## The sum for the lock -/
theorem total_lock (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t W o a h y) (ne : (G.hon W.toFixed).Nonempty) {v' ct hs K}
    (all : ∀ k ∈ G.hon W.toFixed, (y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs) (seen : .lock W o v' a ct hs ∈ m.book.seen)
    (n : ¬ t.1.locked (G.name W.toFixed a)) (sealed : t.1.sealed (G.name W.toFixed a) = some K)
    (hk : ∀ k ∈ G.hon W.toFixed, K k = (Falls.Wide.Input.lock W o v' a ct hs).context G.P) :
    ∃ l, G.Marks m (G.name W.toFixed a) (· = .lockNoise) l ∧
    lawWith G.right (total G.P M (.lock W o v' a ct hs)) t = .pure (∑ k ∈ G.hon W.toFixed, G.worth m (.lock W o v' a ct hs) k,
      lockedAt t (G.name W.toFixed a) l
        (if ∀ k ∈ G.hon W.toFixed, frees G.P G.dealt (y k) ((v' a).getD 0) then W.μ :: t.2 else t.2)) := by
  have j := lead_mem ne
  let x := (Falls.Wide.Input.lock W o v' a ct hs).context G.P
  have law := law_lock (G := G.toScene) (l := t.2) (j := lead (G.hon W.toFixed)) (l' := (v' a).getD 0) (x := x) u.kept sealed
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g (.refl m) f seen rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (H := G.hon W.toFixed) (f := [(h.lock E G.P.T (lead (G.hon W.toFixed)) ((v' a).getD 0) 0 x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨rfl, _, seen, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  obtain ⟨c1, -, c3, -, c5, c6, -⟩ := u.data _ j
  refine (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext (Eq.trans ?_ ((sum_lock _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, u.live k l]; rfl :
      (0, 0, (y k).lockV G.top G.coins G.P.toSetting (G.κ.2 k) v' ((v' a).getD 0), 0) = G.worth m _ k)))) (congrArg (lockedAt t _ _) ?_)))
  swap
  · refine if_congr (forall₂_congr fun k l => ?_) (by rw [u.mu]) rfl
    obtain ⟨d1, -, d3, -, d5, d6, -⟩ := u.data k l
    rw [frees, d1, d3, d5, d6, u.τ]
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, v, 0) : Pads)) (funext fun π => ?_)
  simp only [Option.getD_some, Falls.Wide.Scene.total, Finset.sum_apply, Int.cast_sum, Nat.cast_sum, ← sum_add_distrib, u.set]
  refine ((if_congr Iff.rfl rfl sum_const_zero.symm).trans (sum_ite_irrel ..).symm).trans (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
  have v : lockValues (Sums.holding G.P.T k (G.κ.2 k)) W.t.signers (matricesV G.top (G.name W.toFixed a) h.name ((v' a).getD 0))
      ((y (lead (G.hon W.toFixed))).products G.P ((v' a).getD 0)) = lockValues _ _ _ ((y k).products G.P ((v' a).getD 0)) :=
    lockValues_congr (congrFun ((Falls.Wide.Input.lock.inj (all _ j)).2.2.2.2.2.trans (Falls.Wide.Input.lock.inj (all k l)).2.2.2.2.2.symm))
      fun q => by rw [lead_least (H := G.hon W.toFixed) sdiff_subset l q]
  rw [Falls.Wide.Live.lockV]
  rw [all k l, d4, d3, d2, d6, d1, ← v]
  by_cases q : π.val < lockPlaces #W.t.signers
  · rw [if_pos q, if_pos q]; unfold Sums.Kept.string; rw [hk k l]
    simp only [Falls.Wide.Scene.noisy, Sums.Kept.lock, u.set, u.τ, if_pos q]
    rw [show (y (lead (G.hon W.toFixed))).products G.P ((v' a).getD 0) = fun k => E.switch (lead (G.hon W.toFixed)) G.P.T k
      (E.lockInput (lead (G.hon W.toFixed)) G.P.T (E.eval G.P.T h.α) a.position h.c ((v' a).getD 0) k) from
      funext fun k => by rw [Falls.Wide.Live.products, c1, c3, c5, c6]]
    rfl
  · rw [if_neg q, if_neg q]
theorem Flags.lock (f : G.Flags m c t) {l : List Place} {fr} (hl : G.Marks m (G.name x.batch x.attempt) (· = .lockNoise) l)
    (k : x.masked = .lock) (cl : m.Closed G.P x) (hf : fr ⊆ m.freed) : G.Flags m c (lockedAt t (G.name x.batch x.attempt) l fr) := by
  refine { f with locked := fun τ q => ?_, taken := f.more (.refl m) hl ?_ fun _ _ => ?_, freed := hf }
  · by_cases d : τ = G.name x.batch x.attempt; exacts [⟨x, k, d, cl⟩, f.locked τ (by simpa [lockedAt, d] using q)]
  · rintro _ rfl; exact update_self ..
  · refine given_mono (t := t.1) ?_ ?_ ?_ ?_; exacts [fun _ => id, fun _ => id, fun _ => id, fun _ => opened_at]
end Graupel.Resets.Wide.Scene
