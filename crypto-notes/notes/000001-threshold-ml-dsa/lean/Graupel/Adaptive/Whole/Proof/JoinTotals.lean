import Graupel.Adaptive.Whole.Proof.JoinInv
/-! # The join: the sums from below are the sums of the parties' values -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Sums (Tries)
variable {E : Evaluator} {G : Scene E} {m m' M : Memory E} {w : Left E} {s : Store E} {t : Low} {c : Tossed}
  {B : Fixed E} {a : Attempt} {H : Finset Party} {x : Input E}

theorem lead_mem (h : H.Nonempty) : lead H ∈ H := by
  obtain ⟨k, e⟩ := min_of_nonempty h; rw [lead, e]; exact mem_of_min e
theorem lead_least {S : Finset Party} (sub : H ⊆ S) {k} (l : k ∈ H) (h : IsLeast (S : Set Party) k) : lead H = k := by
  obtain ⟨j, e⟩ := min_of_mem l
  rw [lead, e]; exact le_antisymm (min_le_of_eq l e) (h.2 (sub (mem_of_min e)))
theorem raised_add (y z : Vec 5 Fq) : raised (y + z) = raised y + raised z := by
  funext i
  simp only [Sign.raised, Pi.add_apply, ZMod.val_add]
  rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).mul_left' _
theorem raised_sum (H : Finset Party) (f : Party → Vec 5 Fq) : raised (∑ k ∈ H, f k) = ∑ k ∈ H, raised (f k) := by
  induction H using Finset.induction_on with
  | empty => funext i; simp [Sign.raised]
  | insert k H n ih => rw [sum_insert n, sum_insert n, raised_add, ih]
/-- Coins of a sum that was not given are not taken. -/
theorem unused (g : Good G.P m) (f : G.Flags m c t) {k str u} {y : Context} (e : m.bound k B = some str) (e' : y.attempt = a)
    (n : ¬ Given t.1 (G.name B a) u) : (⟨k, str, u, y⟩ : Place) ∉ t.1.taken := fun l => by
  obtain ⟨B', d, q⟩ := f.taken _ l
  obtain ⟨⟨z, z1, z2⟩, -⟩ := g.slots.bound e; obtain ⟨⟨z', z1', z2'⟩, -⟩ := g.slots.bound d
  cases z1.symm.trans z1'; cases z2.symm.trans z2'
  exact n (e' ▸ q)
/-- What the honest signers share with the game on sums, once each of them has picked. -/
structure Shared (G : Scene E) (m : Memory E) (t : Low) (B : Fixed E) (a : Attempt) (H H₀ : Finset Party) (h : Sums.Kept (Vec 5 Fq))
    (y : Party → Live E) : Prop where
  (settled : m.settled B a = some H₀) (sub : H ⊆ H₀) (kept : t.1.kept (G.name B a) = some h) (set : h.x.S = B.t.signers)
  (honest : h.x.S \ t.1.fallen = H) (τ : h.x.τ = G.name B a) (sum : h.y = ∑ j ∈ H₀, G.first m B a j)
  (who : ∀ k ∈ H, m.bound k B = some (h.x.who k)) (live : ∀ k ∈ H, m.live k B a = some (y k))
  data : ∀ k ∈ H, (y k).j = k ∧ (y k).B = B ∧ (y k).a = a ∧ (y k).s = h.x.who k ∧ (y k).b = E.eval G.P.T h.α ∧
    (y k).pick = (h.name, h.c) ∧ (y k).W.μ = h.mu
theorem Inv.shared (z : G.Inv m w s t) (e : H = B.t.signers \ m.book.marked) (ne : H.Nonempty) (all : ∀ k ∈ H, (m.live k B a).isSome) :
    ∃ H₀ h y, Shared G m t B a H H₀ h y := by
  choose y hy using fun k (l : k ∈ H) => Option.isSome_iff_exists.1 (all k l)
  obtain ⟨j, l⟩ := ne
  obtain ⟨H₀, h, a1, -, a2, -, -, a3, a4, -, -, a5, a6⟩ := z.live (hy j l)
  have sub : H ⊆ H₀ := e ▸ (z.good.pads.settled a1).2.2.1
  refine ⟨H₀, h, fun k => if l : k ∈ H then y k l else y j ‹_›, a1, sub, a2, a3, by rw [a3, z.flags.fallen, e], a4, a6,
    fun k l => a5 k (sub l), fun k l => by rw [dif_pos l, hy], fun k l => ?_⟩
  obtain ⟨_, h', -, -, b2, b3, b4, -, -, b5, b6, -⟩ := z.live (hy k l)
  cases a2.symm.trans b2
  obtain ⟨c1, c2, c3, -, c4, -⟩ := z.good.chain.live (hy k l)
  simp only [dif_pos l]
  exact ⟨c1, c2, c3, Option.some.inj (c4.symm.trans (a5 k (sub l))), b6.symm, Prod.ext b3.symm b4.symm, b5.symm⟩
variable {H₀ : Finset Party} {h : Sums.Kept (Vec 5 Fq)} {y : Party → Live E}
theorem pads_sum {f : Party → Pads} : ∑ k ∈ H, f k = (∑ k ∈ H, (f k).1, ∑ k ∈ H, (f k).2.1, ∑ k ∈ H, (f k).2.2.1, ∑ k ∈ H, (f k).2.2.2) := by
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_self]
theorem opened_at {f : Name → Bool} {τ τ'} (o : f τ') : update f τ true τ' := by rw [update_apply]; split_ifs; exacts [rfl, o]
/-- The state below after the sum for v. -/
def toldAt (t : Low) (τ : Name) (l : List Place) : Low := ({ t.1 with taken := l ++ t.1.taken, told := update t.1.told τ true }, t.2)
theorem listed {f : List (Party → Place)} {p : Place → Prop} (h : ∀ g ∈ f, ∀ k ∈ H, p (g k)) :
    ∀ z ∈ f.flatMap fun g => H.toList.map g, p z := fun z u => by
  obtain ⟨g, a, u⟩ := List.mem_flatMap.1 u; obtain ⟨j, b, rfl⟩ := List.mem_map.1 u; exact h g a j (mem_toList.1 b)
theorem sum_value (f : Party → ValueShare) : ∑ k ∈ H, ((0, f k, 0) : Pads) = (0, ∑ k ∈ H, f k, 0) := by simp [pads_sum, Prod.ext_iff]
theorem sum_lock (f : Party → LockShare) : ∑ k ∈ H, ((0, 0, f k, 0) : Pads) = (0, 0, ∑ k ∈ H, f k, 0) := by simp [pads_sum]
theorem sum_response (f : Party → ResponseShare) : ∑ k ∈ H, ((0, 0, 0, f k) : Pads) = (0, 0, 0, ∑ k ∈ H, f k) := by simp [pads_sum]
theorem total_value (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) (ne : H.Nonempty) {W o ct}
    (all : ∀ k ∈ H, (y k).onValue G.P = .value W o a ct) (e : W.toFixed = B) (n : ¬ t.1.told (G.name B a)) : ∃ l : List Place,
    (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ z.u = .valueNoise) ∧
    lawWith G.right (s.total G.P M (.value W o a ct) H) t = .pure (∑ k ∈ H, G.worth m (.value W o a ct) k, toldAt t (G.name B a) l) := by
  have j := lead_mem ne
  subst e
  let x := (Input.value W o a ct).context G.P
  have law := law_tell (G := G) (l := t.2) (j := lead H) (x := x) u.kept
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g f (u.who k (u.honest ▸ q)) rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.value E G.P.T (lead H) x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨u.who k q, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  refine (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (Eq.trans ?_ ((sum_value _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, (y k).valueV G.coins G.P (G.κ.2 k), 0) = G.worth m _ k)))))
  simp only [Option.getD_some, total, Finset.sum_apply, Int.cast_sum]
  refine congrArg (fun v => (((0 : Vec 6 Fq), v, 0) : Pads)) (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l; obtain ⟨c1, -, c3, -, c5, c6, -⟩ := u.data _ j
  have ct := (Input.value.inj (all k l)).2.2.2; have ct' := (Input.value.inj (all _ j)).2.2.2
  rw [c1, c3, c5, c6] at ct'
  rw [Live.valueV, all k l, ct, d4, d2, d1]
  simp only [noisy, Sums.Kept.value, u.set, u.τ, ct']
  rfl
theorem Flags.tell (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count) (e' : m'.book.marked = m.book.marked)
    (new : ∀ x, x.masked = .response → Closed m' x → Closed m x) {l : List Place}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ z.u = .valueNoise) (k : x.masked = .value)
    (cl : Closed m' x) : G.Flags m' c (toldAt t (G.name x.batch x.attempt) l) := by
  have f := f.grows r (fun _ _ => id) e e' new
  refine { f with told := fun τ q => ?_, taken := fun z q => ?_ }
  · by_cases d : τ = G.name x.batch x.attempt; exacts [⟨x, k, d, cl⟩, f.told τ (by simpa [toldAt, d] using q)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, r.bound _ _ _ a1, by simp [a2, a3, Given, toldAt]⟩
    · refine (f.taken z q).imp fun B d => ⟨d.1, ?_⟩
      have := d.2; revert this; cases z.u <;> first | exact id | exact opened_at

/-! ## The sum for z -/
def sealedAt (t : Low) (τ : Name) (keys : Party → Context) (l : List Place) : Low :=
  ({ t.1 with taken := l ++ t.1.taken, sealed := update t.1.sealed τ (some keys) }, t.2)
theorem nonce_at (g : Good G.P m) {k} {Y : Live E} (e : m.live k B a = some Y) :
    modq (Y.toAt.nonceV G.coins G.P (G.κ.2 k)).1 = G.first m B a k := by
  obtain ⟨u, _, _, _, e1, -, -, rfl⟩ := Memory.live_eq.1 e; rw [first, e1]; rfl
theorem total_response (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) {W o v' ct}
    (all : ∀ k ∈ H, (y k).onResponse G.P v' = .response W o v' a ct) (e : W.toFixed = B) (n : t.1.sealed (G.name B a) = none)
    (hH : H = B.t.signers \ m.book.marked) (share : ∀ i ∈ m.book.marked, s.share i = G.κ.2 i) (e1 : ∀ k, M.at' k B a = m.at' k B a)
    (e2 : M.settled = m.settled) (keys : ∀ k ∈ H, M.input G.P k B a .lock = some ((y k).onLock G.P v' ((v' a).getD 0))) (ne : H.Nonempty) :
    ∃ l : List Place, (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ (z.u = .responseNoise ∨ z.u = .unlock)) ∧
    lawWith G.right (s.total G.P M (.response W o v' a ct) H) t = .pure (∑ k ∈ H, G.worth m (.response W o v' a ct) k,
      sealedAt t (G.name B a) (fun k => (M.input G.P k B a .lock).elim ⟨0, 0, 0⟩ (·.context G.P)) l) := by
  subst e
  let x := (Input.response W o v' a ct).context G.P
  let K (k : Party) : Context := (M.input G.P k W.toFixed a .lock).elim ⟨0, 0, 0⟩ (·.context G.P)
  have hK (k) (l : k ∈ H) : K k = ((y k).onLock G.P v' ((v' a).getD 0)).context G.P := by simp only [K, keys k l, Option.elim_some]
  have att (k) (l : k ∈ H) : (K k).attempt = a := by rw [hK k l]; exact (u.data k l).2.2.1
  have n' : ¬ (t.1.sealed (G.name W.toFixed a)).isSome := by simp [n]
  have law := law_seal (G := G) (l := t.2) (x := x) (keys := K) u.kept n (take_eq fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl
    exacts [unused g f (u.who k (u.honest ▸ q)) rfl n', unused g f (u.who k (u.honest ▸ q)) (att k (u.honest ▸ q)) n'])
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.response G.P.T x).place, h.string K]) fun p l k q => by
    rcases List.mem_pair.1 l with rfl | rfl; exacts [⟨u.who k q, rfl, .inl rfl⟩, ⟨u.who k q, att k q, .inr rfl⟩], ?_⟩
  rw [Store.total, lawWith_seq, below_law]; erw [law]; rw [PMF.pure_bind]
  obtain ⟨-, s1, s2, -⟩ := g.pads.settled u.settled
  have out {k} (l : k ∈ H₀ \ H) : k ∈ m.book.marked := by
    by_contra d; exact (mem_sdiff.1 l).2 (hH ▸ mem_sdiff.2 ⟨s1 (mem_sdiff.1 l).1, d⟩)
  refine (G.R _).seq ((G.R _).each (v := fun k => if k ∈ H₀ \ H then raised (G.first m W.toFixed a k) else 0) fun k => ?_)
    ((G.R _).same ((G.R _).ret _) ?_)
  · rw [e1, e2, u.settled, first]
    cases d : m.at' k W.toFixed a with
    | none => exact (G.R _).same ((G.R _).ret _) (by split_ifs; exacts [(funext fun i => by simp [Sign.raised]), rfl])
    | some v =>
      refine (G.R _).ite (fun l => ?_) fun _ => (G.R _).ret _
      rw [share k (out l)]
      exact (G.R _).map _ (run_nonce (fun z q => G.right_look (q ▸ f.fallen ▸ out l)) (at'_data d).1)
  refine Eq.trans ?_ ((sum_response _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, 0, 0, (y k).responseV G.top G.coins G.P (G.κ.2 k) v' ((v' a).getD 0)) = G.worth m _ k)))
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, 0, v) : Pads)) ?_
  rw [Option.getD_some, sum_ite, u.sum, ← sum_sdiff u.sub, raised_add, raised_sum, raised_sum, add_assoc, add_assoc, add_sub_cancel_left]
  simp only [Live.responseV, sum_add_distrib, add_assoc]
  refine congrArg₂ _ (sum_congr rfl fun k l => by rw [nonce_at g (u.live k l)]) (congrArg₂ _ (funext fun i => ?_) (sum_congr rfl fun k l => ?_))
  · simp only [Up.fine, total, Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun k l => ?_
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
    rw [all k l, d4, d2, d1, d6]
    simp only [noisy, Sums.Kept.response, u.set]
    rfl
  · obtain ⟨d1, d2, d3, d4, -⟩ := u.data k l
    rw [← hK k l, d4, d3, d2, d1, u.τ]
theorem given_mono {t t' : Tries (Vec 5 Fq)} (a : ∀ τ, t.opened τ → t'.opened τ) (b : ∀ τ, t.told τ → t'.told τ)
    (c : ∀ τ, (t.sealed τ).isSome → (t'.sealed τ).isSome) (d : ∀ τ, t.locked τ → t'.locked τ) {τ u} : Given t τ u → Given t' τ u := by
  cases u <;> first | exact id | apply_assumption
theorem Flags.seal (f : G.Flags m c t) (r : Grows m m') (e : m'.count = m.count) (e' : m'.book.marked = m.book.marked)
    (new : ∀ z, z.masked = .response → Closed m' z → z = x ∨ Closed m z) {l : List Place} {keys}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ (z.u = .responseNoise ∨ z.u = .unlock))
    (k : x.masked = .response) (cl : Closed m' x)
    (hk : ∀ k ∈ m'.book.honest Input.set x, ∃ z, m'.input G.P k x.batch x.attempt .lock = some z ∧ keys k = z.context G.P) :
    G.Flags m' c (sealedAt t (G.name x.batch x.attempt) keys l) := by
  have up (τ) (q : (t.1.sealed τ).isSome) : (update t.1.sealed (G.name x.batch x.attempt) (some keys) τ).isSome := by
    rw [update_apply]; split_ifs; exacts [rfl, q]
  have st {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
    let ⟨H, q⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (r.settled _ _ H q)
  refine ⟨e ▸ f.count, fun p l => let ⟨B, a, r, a1, a2⟩ := f.used p l; ⟨B, a, r, st a1, a2⟩,
    fun τ l => (f.opened τ l).imp fun _ q => ⟨q.1, st q.2⟩, fun τ l => (f.told τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows r⟩,
    fun τ l => (f.locked τ l).imp fun _ q => ⟨q.1, q.2.1, q.2.2.grows r⟩, fun τ K q => ?_, fun z a b => ?_, fun z q => ?_,
    List.Subset.trans f.mus r.mus, List.Subset.trans f.freed r.freed, e' ▸ f.fallen⟩
  · by_cases d : τ = G.name x.batch x.attempt
    · subst d; obtain rfl : keys = K := by simpa [sealedAt] using q
      exact ⟨x, k, rfl, cl, hk⟩
    · exact (f.sealed τ K (by simpa [sealedAt, d] using q)).imp fun z q => ⟨q.1, q.2.1, q.2.2.1.grows r, fun k u =>
        (q.2.2.2 k (sdiff_subset_sdiff Subset.rfl (r.book.out z q.2.2.1.1) u)).imp fun _ d => ⟨r.input d.1, d.2⟩⟩
  · rcases new z a b with rfl | d; exacts [by simp [sealedAt], up _ (f.closed z a d)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, r.bound _ _ _ a1, by rcases a3 with a3 | a3 <;> simp [a2, a3, Given, sealedAt]⟩
    · exact (f.taken z q).imp fun B d => ⟨r.bound _ _ _ d.1, by
      refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2; exacts [fun _ => id, fun _ => id, up, fun _ => id]⟩

/-! ## The sum for the lock -/
def lockedAt (t : Low) (τ : Name) (l : List Place) (f : List Bytes) : Low :=
  ({ t.1 with taken := l ++ t.1.taken, locked := update t.1.locked τ true }, f)
theorem lockValues_congr {p : Secrets} {S : Finset Party} {A} {ct ct' : Fin 5 → Ciphertext} (h : ∀ k, (ct k).2 = (ct' k).2)
    (h' : IsLeast (S : Set Party) p.id → ct = ct') : lockValues p S A ct = lockValues p S A ct' := by
  by_cases q : IsLeast (S : Set Party) p.id
  · rw [h' q]
  · funext π; simp only [lockValues, phaseShare, if_neg q, h]
theorem total_lock (g : Good G.P m) (f : G.Flags m c t) (u : Shared G m t B a H H₀ h y) (ne : H.Nonempty) {W o v' ct hs keys}
    (all : ∀ k ∈ H, (y k).onLock G.P v' ((v' a).getD 0) = .lock W o v' a ct hs) (e : W.toFixed = B) (n : ¬ t.1.locked (G.name B a))
    (sealed : t.1.sealed (G.name B a) = some keys) (hk : ∀ k ∈ H, keys k = (Input.lock W o v' a ct hs).context G.P) :
    ∃ l : List Place, (∀ z ∈ l, m.bound z.j B = some z.string ∧ z.x.attempt = a ∧ z.u = .lockNoise) ∧
    lawWith G.right (s.total G.P M (.lock W o v' a ct hs) H) t = .pure (∑ k ∈ H, G.worth m (.lock W o v' a ct hs) k,
      lockedAt t (G.name B a) l (if ∀ k ∈ H, frees G.P G.κ (y k) ((v' a).getD 0) then W.μ :: t.2 else t.2)) := by
  have j := lead_mem ne
  subst e
  let x := (Input.lock W o v' a ct hs).context G.P
  have law := law_lock (G := G) (l := t.2) (j := lead H) (l' := (v' a).getD 0) (x := x) u.kept sealed
    (take_eq fun p l k q => by cases List.mem_singleton.1 l; exact unused g f (u.who k (u.honest ▸ q)) rfl n) n
  rw [u.honest] at law
  refine ⟨_, listed (f := [(h.lock E G.P.T (lead H) ((v' a).getD 0) 0 x).place]) fun p l k q => by
    cases List.mem_singleton.1 l; exact ⟨u.who k q, rfl, rfl⟩, (lawWith_map ..).trans ?_⟩
  rw [below_law]; erw [law]
  obtain ⟨c1, -, c3, -, c5, c6, c7⟩ := u.data _ j
  refine (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext (Eq.trans ?_ ((sum_lock _).symm.trans (sum_congr rfl fun k l =>
    (by simp only [worth, Memory.worthV, Input.batch, Input.attempt, u.live k l]; rfl :
      (0, 0, (y k).lockV G.top G.coins G.P (G.κ.2 k) v' ((v' a).getD 0), 0) = G.worth m _ k)))) (congrArg (lockedAt t _ _) ?_)))
  swap
  · refine if_congr (forall₂_congr fun k l => ?_) (by rw [← c7, (Input.lock.inj (all _ j)).1]) rfl
    obtain ⟨d1, -, d3, -, d5, d6, -⟩ := u.data k l
    rw [frees, d1, d3, d5, d6, u.τ]
  refine congrArg (fun v => (((0 : Vec 6 Fq), 0, v, 0) : Pads)) (funext fun π => ?_)
  simp only [Option.getD_some, total, Finset.sum_apply, Int.cast_sum, Nat.cast_sum, ← sum_add_distrib, u.set]
  refine ((if_congr Iff.rfl rfl sum_const_zero.symm).trans (sum_ite_irrel ..).symm).trans (sum_congr rfl fun k l => ?_)
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := u.data k l
  have v : lockValues (Sums.holding G.P.T k (G.κ.2 k)) W.t.signers (matricesV G.top (G.name W.toFixed a) h.name ((v' a).getD 0))
      ((y (lead H)).products G.P ((v' a).getD 0)) = lockValues _ _ _ ((y k).products G.P ((v' a).getD 0)) :=
    lockValues_congr (congrFun ((Input.lock.inj (all _ j)).2.2.2.2.2.trans (Input.lock.inj (all k l)).2.2.2.2.2.symm))
      fun q => by rw [lead_least (u.sub.trans (g.pads.settled u.settled).2.1) l q]
  rw [Live.lockV]
  rw [all k l, d4, d3, d2, d6, d1, ← v]
  by_cases q : π.val < lockPlaces #W.t.signers
  · rw [if_pos q, if_pos q]; unfold Sums.Kept.string; rw [hk k l]
    simp only [noisy, Sums.Kept.lock, u.set, u.τ, if_pos q]
    rw [show (y (lead H)).products G.P ((v' a).getD 0) = fun k => E.switch (lead H) G.P.T k (E.lockInput (lead H) G.P.T (E.eval G.P.T h.α)
      a.position h.c ((v' a).getD 0) k) from funext fun k => by rw [Live.products, c1, c3, c5, c6]]
    rfl
  · rw [if_neg q, if_neg q]
theorem Flags.lock (f : G.Flags m c t) {l : List Place} {fr}
    (hl : ∀ z ∈ l, m.bound z.j x.batch = some z.string ∧ z.x.attempt = x.attempt ∧ z.u = .lockNoise) (k : x.masked = .lock)
    (cl : Closed m x) (hf : fr ⊆ m.freed) : G.Flags m c (lockedAt t (G.name x.batch x.attempt) l fr) := by
  refine { f with locked := fun τ q => ?_, taken := fun z q => ?_, freed := hf }
  · by_cases d : τ = G.name x.batch x.attempt; exacts [⟨x, k, d, cl⟩, f.locked τ (by simpa [lockedAt, d] using q)]
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨a1, a2, a3⟩ := hl z q; exact ⟨_, a1, by simp [a2, a3, Given, lockedAt]⟩
    · exact (f.taken z q).imp fun B d => ⟨d.1, by
      refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2; exacts [fun _ => id, fun _ => id, fun _ => id, fun _ => opened_at]⟩
end Graupel.Falls.Wide.Scene
