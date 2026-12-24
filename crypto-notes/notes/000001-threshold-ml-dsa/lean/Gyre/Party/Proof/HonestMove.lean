import Gyre.Party.Proof.HonestMain
/-! # An honest resharing: echoes, gifts, the newcomers' shares and the proof of erasure -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

/-- All members vouch, and all move on to the echo after the lock, or to the gifts. -/
theorem echo_plain (hK : K.Fine O) {c : Lead} {xs : ℕ → Member} {V : Bytes} {P N : Plan Two} {locked l' : Bool} {ap}
    (h : K.Ready O H E Ends c xs V (.echo P) locked 0 ap) (hl : c.log.length < 2 ^ 20)
    (next : (P = .lock N ∧ l' = true ∧ ∃ k, N = .echo k) ∨ (P = N ∧ l' = locked ∧ ∃ v k, N = .tell v k)) :
    ∃ c' xs', round O H E Ends dec assemble K.me c xs = (.next, c', xs') ∧
      K.Ready O H E Ends c' xs' (O.view V 5 []) N l' 0 ap ∧ c'.log.length = c.log.length + 1 := by
  have : Nonempty Member := ⟨xs 0⟩
  choose! rep y hs he using h.arrive
  have hrep : ∀ i ∈ K.L, (y i).stored.elim (rep i) (·.2) = 4 :: K.tags O i (K.stmt O V (if locked then 3 else 1) (zeros 64)) :=
    fun i hi => by rw [(he i hi).2.stored]; exact (he i hi).1
  obtain ⟨d, ys, hd, hy, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean (by simp [h.mode])
    (by simp [h.plan, Plan.map]) rep y hs fun i hi => ⟨4, _, hrep i hi, plain (by decide), by rw [length_tags hK hi]; have := hK.few; omega⟩
  have same : d.mode = c.mode ∧ d.plan = c.plan ∧ d.view = c.view ∧ d.locked = c.locked ∧ d.shown = c.shown := by
    rw [hd.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := same
  obtain ⟨w, ed⟩ := dispatch_echo (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hK hd.calm (s1.trans h.mode)
    (s2.trans h.plan) (K.stmt O V (if locked then 3 else 1) (zeros 64))
  rw [List.map_congr_left fun i hi => congrArg (i, ·) (hrep i hi)] at e
  simp only [ed] at e
  have eX : ({ d with vouched := w, view := O.view d.view 5 [] } : Lead).enter H E (P.map Prod.snd) =
      { d with vouched := w, view := O.view V 5 [], plan := N.map Prod.snd, locked := l' } := by
    rw [s3, h.view]
    rcases next with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, v, k, rfl⟩
    · rfl
    · rw [← h.lock, ← s4]; rfl
  rw [eX] at e
  generalize hX : ({ d with vouched := w, view := O.view V 5 [], plan := N.map Prod.snd, locked := l' } : Lead) = X at e
  have calm : K.Calm X := hX ▸ { hd.calm with }
  have caught : K.Caught X := hX ▸ hd.caught
  have len : X.log.length = c.log.length := hX ▸ hd.len
  have len' : (X.send [byte 5] (K.L.map (K.relayed O fun _ => K.stmt O V (if locked then 3 else 1) (zeros 64))) .running).2.log.length =
      c.log.length + 1 := by simp [Lead.send, len]
  have form : (∃ k, N = .echo k) ∨ ∃ v k, N = .tell v k := next.imp (·.2.2) (·.2.2)
  refine ⟨_, ys, e, ⟨{ calm with }, rfl, hX ▸ rfl, hX ▸ rfl, hX ▸ rfl, hX ▸ s5.trans h.count, by have := h.long; omega,
    Thin.send (hX ▸ hd.thin h.thin) _ (by simp) (by simpa using hK.few) (fun b hb => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
      have := (List.length_filter_le (· ≠ l) K.L).trans hK.few; rw [length_relayed hK]; omega),
    fun i hi => hy i hi ▸ (he i hi).2.stored, fun _ _ x => (by rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases x), fun i hi => ?_⟩, len'⟩
  have at' := (he i hi).2
  rw [delivery_send calm caught _ _ _ hi, len', len, hy i hi, ← at'.seen]
  refine step_one (kind := byte 5) (by rw [at'.seen]; omega) ?_ fun calls => ?_
  · show (entry' _ _ _).length < _
    rw [entry'_map _ hi, length_relayed hK]
    have := (List.length_filter_le (· ≠ i) K.L).trans hK.few; omega
  have is : K.Is O i { y i with calls, last := true } := ⟨at'.task, at'.me, at'.link, at'.seed, at'.batch, at'.hedge⟩
  have q := quorum_all hK hi is V ((Plan.echo P).map (pt i)) locked 0 (if locked then 3 else 1) (by split_ifs <;> omega)
  have en := entered (E := E) (Ends := Ends) hK is at'.approved at'.stored rfl (id := { K.me i with fresh := O.hedge (y i).hedge calls })
    (O.view V 5 []) ((Plan.echo P).map (pt i)) (N.map (pt i)) l' 0 (by rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [shownOn, Plan.map])
    ⟨[], []⟩ (by rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Plan.map]) (by rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Plan.map])
    (fun _ _ _ _ => ⟨calls, by rw [at'.hedge]; rfl⟩) fun _ _ _ => ⟨calls, by rw [at'.hedge]; rfl⟩
  rw [show shownOn (N.map (pt i)) l' 0 = 0 by rcases form with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl] at en
  refine ⟨_, _, ?_, en⟩
  show Member.handle O H E Ends _ _ 5 (entry' _ _ _) = _
  rw [entry'_map _ hi]
  refine (handle_echo (y := { y i with calls, last := true }) at'.phase q).trans ?_
  rcases next with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl

theorem cut_in (b : Bytes) {i s a n : ℕ} (h : a + n ≤ s) : cut b (i + a) n = cut (cut b i s) a n := by
  simp only [cut, List.drop_take, List.take_take, List.drop_drop]
  rw [min_eq_left (by omega)]
theorem getD_flat {α β : Type} (F : α → List β) (n : ℕ) (d : β) : ∀ (l : List α), (∀ x ∈ l, (F x).length = n) → ∀ k (hk : k < l.length) c, c < n →
    (l.flatMap F).getD (n * k + c) d = (F l[k]).getD c d
  | [], _, _, hk, _, _ => by simp at hk
  | a :: l, h, 0, _, c, hc => by
    rw [List.flatMap_cons, List.getD_append _ _ _ _ (by rw [h a (by simp)]; omega)]; simp
  | a :: l, h, k + 1, hk, c, hc => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [h a (by simp)]; nlinarith), h a (by simp),
      show n * (k + 1) + c - n = n * k + c by rw [Nat.mul_succ]; omega]
    exact getD_flat F n d l (fun x hx => h x (by simp [hx])) k (by simpa using hk) c hc
theorem upTo_get {n j : ℕ} (hj : j ∈ upTo n) : ∃ h : j - 1 < (upTo n).length, (upTo n)[j - 1] = j := by
  have := mem_upTo.1 hj
  exact ⟨by simp [upTo]; omega, by simp [upTo]; omega⟩

/-- What a gift holds: the digests and their signature, and one parcel for each newcomer. -/
structure Gift (O : Oracles) (n : ℕ) (ps : List Bytes) (σ g : Bytes) : Prop where
  (count : ps.length = n) (size : ∀ p ∈ ps, p.length = kemBytes + packedLen 1280) (sig : σ.length = sigBytes)
  (eq : g = 8 :: ps.flatMap (O.digest 23) ++ σ ++ ps.flatten)
theorem Gift.parts (hO : Sound O) {n ps σ g} (h : Gift O n ps σ g) : let D := ps.flatMap (O.digest 23); let size := kemBytes + packedLen 1280
    D.length = 64 * n ∧ g.length = 1 + 64 * n + sigBytes + n * size ∧ cut g 1 (64 * n) = D ∧ cut g (1 + 64 * n) sigBytes = σ ∧
    cut g 1 (64 * n + sigBytes) = D ++ σ ∧ ∀ k (hk : k < ps.length), cut g (1 + 64 * n + sigBytes + k * size) size = ps[k] ∧
      cut D (64 * k) 64 = O.digest 23 ps[k] := by
  obtain ⟨rfl, k2, l3, rfl⟩ := h
  intro D size
  have dl (p) (_ : p ∈ ps) : (O.digest 23 p).length = 64 := hO.long.1 ..
  have l1 : D.length = 64 * ps.length := length_flatMap_const _ _ _ dl
  have l2 : ps.flatten.length = size * ps.length := by simpa using length_flatMap_const id _ ps k2
  refine ⟨l1, by simp only [List.length_append, List.length_cons, l2, l3]; rw [l1]; ring, ?_,
    cut_mid (8 :: D) σ ps.flatten (by simp [l1]; omega) l3.symm, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · simpa using cut_mid [8] D (σ ++ ps.flatten) (i := 1) rfl l1.symm
  · simpa using cut_mid [8] (D ++ σ) ps.flatten (i := 1) (n := 64 * ps.length + sigBytes) rfl (by simp [l1, l3])
  · have := cut_block id (8 :: D ++ σ) [] ps k2 hk (i := 1 + 64 * ps.length + sigBytes + k * size) (by simp [l1, l3, size]; omega)
    simpa using this
  · simpa using cut_block (O.digest 23) [] [] ps dl hk (i := 64 * k) (by simp [mul_comm])
/-- The gifts of the listed members, each with its parcels and a signature that verifies. -/
structure Gifts (O : Oracles) (K : Cast) (n : ℕ) (V : Bytes) (ps : ℕ → List Bytes) (σ g : ℕ → Bytes) : Prop where
  (form : ∀ i ∈ K.L, Gift O n (ps i) (σ i) (g i)) (view : V.length = 64)
  (signed : ∀ i ∈ K.L, K.x.who.signed O i "gyre/given" (O.digest 22 (K.x.name O ++ K.B.sid ++ V ++ (ps i).flatMap (O.digest 23))) (σ i))
theorem Gifts.given (hK : K.Fine O) {n V ps σ g} (h : Gifts O K n V ps σ g) {d : Lead} (hc : K.Calm d) (hn : d.newcomers = n) (hV : d.view = V) :
    d.given O (K.L.map fun i => (i, g i)) = (.gifts, { d with gifts := K.L.map fun i => (i, g i), mode := .over }) := by
  unfold Lead.given
  dsimp only
  rw [List.filter_eq_self.2, List.filter_eq_nil_iff.2, if_neg (by have := hK.many; rw [List.length_map, hc.batch]; omega)]
  · rfl
  all_goals
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, p2, p3, p4, -, p6⟩ := (h.form i hi).parts hK.sound
    simp only [decide_eq_true_eq, not_not, hn, hV, hc.task, hc.batch, p3, p4]
    refine ⟨by rw [(h.form i hi).eq]; rfl, p2, h.signed i hi, fun k hk => ?_⟩
    have hk' : k < (ps i).length := (h.form i hi).count ▸ hk
    rw [(p6 k hk').1, ← (p6 k hk').2, ← p3, ← cut_in _ (by nlinarith)]
/-- Bytes that start with the batch, the view and a list of givers, with a block for each giver that starts with its digests. -/
theorem Gifts.read (hK : K.Fine O) {n V ps σ g} (h : Gifts O K n V ps σ g) {G : List ℕ} (sub : G.Sublist K.L) (tail : ℕ → Bytes) {s : ℕ}
    (ht : ∀ i ∈ G, (tail i).length = s) (rest : Bytes) :
    let b := K.B.sid ++ V ++ putParties G ++ G.flatMap (fun i => cut (g i) 1 (64 * n + sigBytes) ++ tail i) ++ rest
    let size := 64 * n + sigBytes + s
    b.take 64 = K.B.sid ∧ cut b 64 64 = V ∧ parties b 128 K.x.who.all = some G ∧ b.length = 129 + G.length * (1 + size) + rest.length ∧
    ∀ k (hk : k < G.length), let i := 129 + G.length + k * size
      Gave O K.x G[k] b i n ∧ cut b (i + 64 * n + sigBytes) s = tail G[k] ∧
        ∀ j (hj : j < (ps G[k]).length), cut b (i + 64 * j) 64 = O.digest 23 (ps G[k])[j] := by
  intro b size
  have sm := hK.small sub
  have l0 : (K.B.sid ++ V).length = 128 := by rw [List.length_append, hK.sid, h.view]
  have blk : ∀ i ∈ G, (cut (g i) 1 (64 * n + sigBytes) ++ tail i).length = size := fun i hi => by
    obtain ⟨p1, -, -, -, p5, -⟩ := (h.form i (sub.subset hi)).parts hK.sound
    rw [p5, List.length_append, List.length_append, p1, (h.form i (sub.subset hi)).sig, ht i hi]
  have t128 : b.take 128 = K.B.sid ++ V := by simp only [b, List.append_assoc (K.B.sid ++ V)]; exact List.take_left' l0
  refine ⟨by simp only [b, List.append_assoc]; exact List.take_left' hK.sid, ?_, ?_, ?_, fun k hk => ?_⟩
  · simp only [b, List.append_assoc (K.B.sid ++ V)]; exact cut_mid _ _ _ hK.sid.symm h.view.symm
  · simp only [b, List.append_assoc (K.B.sid ++ V ++ putParties G)]
    exact l0 ▸ parties_putParties _ _ sm.1 sm.2.1 fun x hx => ⟨(sm.2.2 x hx).1, (sm.2.2 x hx).2.1, (hK.range x (sub.subset hx)).2.2⟩
  · simp only [b]; rw [List.length_append, List.length_append, List.length_append, l0, length_putParties, length_flat blk]; ring
  intro i
  have mem := sub.subset (List.getElem_mem hk)
  obtain ⟨p1, -, -, -, p5, p6⟩ := (h.form _ mem).parts hK.sound
  have sg := (h.form _ mem).sig
  have e : cut b i size = (ps G[k]).flatMap (O.digest 23) ++ σ G[k] ++ tail G[k] :=
    (cut_block _ _ rest G blk hk (by rw [List.length_append, l0, length_putParties]; omega)).trans (by rw [p5])
  have c1 : cut b i (64 * n) = (ps G[k]).flatMap (O.digest 23) := by
    rw [← cut_cut b i size _ (by omega), e, List.append_assoc]; exact List.take_left' p1
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [Gave, giveText, c1, t128, cut_in (s := size) _ (by omega), e, cut_mid _ _ _ p1.symm sg.symm, ← List.append_assoc]
    exact h.signed _ mem
  · rw [add_assoc, cut_in (s := size) _ (by omega), e]
    simpa using cut_mid ((ps G[k]).flatMap (O.digest 23) ++ σ G[k]) (tail G[k]) [] (by rw [List.length_append, p1, sg]) (ht _ (List.getElem_mem hk)).symm
  · rw [cut_in (s := 64 * n) _ (by have := (h.form _ mem).count; omega), c1, (p6 j hj).2]
/-- Vectors at all listed points that lie on curves decode to themselves. -/
theorem decodes_all (hK : K.Fine O) {w : List Two} (low : ∀ a ∈ w, a.1.natDegree ≤ K.B.f) (d) :
    Decodes K.B.f w.length (K.L.map fun i => (i, w.map (pt i))) d ↔ d = some (K.L.map fun i => (i, w.map (pt i))) := by
  have on : ∀ g : List (ℕ × List Fq), (∀ a ∈ g, a ∈ K.L.map fun i => (i, w.map (pt i))) → OnCurves K.B.f w.length g := fun g hg =>
    ⟨fun c => (w.getD c 0).1, fun c hc => ⟨by
      beta_reduce; rw [List.getD_eq_getElem _ _ hc]; exact low _ (List.getElem_mem hc), fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hg a ha); exact getD_pt ..⟩⟩
  have many : 2 * K.B.f + 1 ≤ (K.L.map fun i => (i, w.map (pt i))).length := by have := hK.many; rw [List.length_map]; omega
  refine ⟨fun h => h.2 _ (.refl _) many (Nat.le_add_right ..) (on _ fun _ h => h) fun _ h _ => h, ?_⟩
  rintro rfl
  refine ⟨by rintro _ ⟨⟩; exact ⟨.refl _, many, on _ fun _ h => h⟩, fun g sub _ _ _ all => congrArg some (sub.eq_of_length_le ?_).symm⟩
  refine (List.subperm_of_subset (hK.nodup.map fun _ _ e => congrArg Prod.fst e) fun a ha => all a ha (on _ fun b hb => ?_)).length_le
  exact (List.mem_cons.1 hb).elim (· ▸ ha) fun hb => sub.subset hb
/-- A newcomer opens all gifts. -/
theorem Gifts.opened (hK : K.Fine O) {next : Committee} {s V σ g} {v : ℕ → List Fq} {n} (hn : next.keys.length = n)
    (h : Gifts O K n V (fun i => K.parcels O i V (v i)) σ g) (valid : K.x.Valid O) (tg : K.x.target = some next) (sh : K.x.sharing = some s)
    {j : ℕ} (hj : j ∈ next.all) {you : Identity} {l : Bytes} (k1 : next.keys.getD (j - 1) [] = you.vk) (k2 : O.kemKey (O.linkKemSeed l) = next.linkKey j)
    (k3 : ∀ i ∈ K.L, ∃ a ∈ linkTo O (K.link i) (next.linkKey j), a.1.length = kemBytes ∧ O.decapsulate (O.linkKemSeed l) a.1 = some a.2) :
    let size := kemBytes + packedLen 1280
    gifts O you K.x j l none (K.B.sid ++ V ++ putParties K.L ++ K.L.flatMap fun i =>
      cut (g i) 1 (64 * n + sigBytes) ++ cut (g i) (1 + (64 * n + sigBytes) + (j - 1) * size) size) =
      .ok (K.L.map fun i => (i, (List.range 1280).map fun t => (v i).getD (1280 * (j - 1) + t) 0)) := by
  intro size
  obtain ⟨lt, ej⟩ := upTo_get (show j ∈ upTo next.keys.length from hj)
  have at' : ∀ i ∈ K.L, ∃ h : j - 1 < (K.parcels O i V (v i)).length, cut (g i) (1 + (64 * n + sigBytes) + (j - 1) * size) size =
      (K.parcels O i V (v i))[j - 1] := fun i hi => by
    have lt' : j - 1 < (K.parcels O i V (v i)).length := by rw [(h.form i hi).count, ← hn]; simpa [upTo] using lt
    exact ⟨lt', by rw [← add_assoc]; exact (((h.form i hi).parts hK.sound).2.2.2.2.2 _ lt').1⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.read hK (.refl _) (fun i => cut (g i) (1 + (64 * n + sigBytes) + (j - 1) * size) size) (s := size)
    (fun i hi => by obtain ⟨a, e⟩ := at' i hi; rw [e]; exact (h.form i hi).size _ (List.getElem_mem _)) []
  rw [List.append_nil] at r1 r2 r3 r4 r5
  generalize K.B.sid ++ V ++ putParties K.L ++ _ = b at *
  have un : ∀ k (hk : k < K.L.length), unwrap O K.x n j l K.L[k] b (129 + K.L.length + k * (64 * n + sigBytes + kemBytes + packedLen 1280)) =
      some ((List.range 1280).map fun t => (v K.L[k]).getD (1280 * (j - 1) + t) 0) := fun k hk => by
    obtain ⟨q1, q2, q3⟩ := r5 k hk
    obtain ⟨a, e⟩ := at' _ (List.getElem_mem hk)
    obtain ⟨⟨ct, key⟩, e1, e2, e3⟩ := k3 _ (List.getElem_mem hk)
    have p : (K.parcels O K.L[k] V (v K.L[k]))[j - 1] = ct ++ pack ((List.range 1280).map fun t =>
        O.givePad key K.B.sid K.L[k] j V ct t + (v K.L[k]).getD (1280 * (j - 1) + t) 0) := by
      simp only [Cast.parcels, tg, Option.elim_some, List.getElem_map, Committee.all, ej, Option.mem_def.1 e1]
    have u := unpack_pack ct [] ((List.range 1280).map fun t => O.givePad key K.B.sid K.L[k] j V ct t + (v K.L[k]).getD (1280 * (j - 1) + t) 0)
    rw [List.append_nil, List.length_map, List.length_range, show ct.length = kemBytes from e2] at u
    rw [add_assoc (64 * n + sigBytes)]
    simp only [unwrap, show kemBytes + packedLen 1280 = size from rfl, q2, e, q3 _ a, q1, and_self, not_true, if_false, r1, r2]
    simp only [p, u, List.take_left' e2, show O.decapsulate (O.linkKemSeed l) ct = some key from e3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact congrArg some (List.ext_getElem (by simp) fun t _ _ => by simp)
  simp only [gifts, tg, sh, r3, hn]
  rw [if_neg (not_not.2 ⟨valid, hj, k1, trivial, k2⟩), if_neg (not_not.2 (by rw [r4, add_assoc (64 * n + sigBytes)]; rfl))]
  refine congrArg Except.ok ?_
  rw [show K.L.mapIdx _ = K.L.map fun i => some (i, (List.range 1280).map fun t => (v i).getD (1280 * (j - 1) + t) 0) from
    List.ext_getElem (by simp) fun k h1 _ => by rw [List.getElem_mapIdx, un k (by simpa using h1), List.getElem_map]; rfl]
  simp [List.filterMap_map]
theorem reshares : Reshares O H E Ends dec assemble := by
  intro x me link fresh here s next P hO kind sh tg hC hP reach old
  obtain ⟨c, xs, st, ⟨li, l₀⟩, hK, -, step⟩ := start_step (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hO hC
    (some <| old ·) (fun i t => (P t).eval (i : Fq)) (by simp [sh, old])
  refine ⟨c, xs, st, li, fun head => ?_⟩
  let K : Cast := ⟨x, c.batch, me, link, fresh⟩
  replace hK : K.Fine O := hK
  have sub : ∀ i ∈ K.L, i ∈ here := fun i hi => List.mem_of_mem_take (by rw [← li]; exact hi)
  let W (j : ℕ) : List Two := List.ofFn fun t : Fin (5 * 256) =>
    (P t + ∑ k ∈ Finset.range next.f, C ((j : Fq) ^ (k + 1)) * K.tapePoly O (1280 * k + t), 0)
  have lw (j) : (W j).length = 1280 := List.length_ofFn
  have low (j) : ∀ a ∈ W j, a.1.natDegree ≤ K.B.f := fun a ha => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    exact natDegree_add_le_of_degree_le (hK.f ▸ hP t) (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le ..).trans (tapePoly_low hK _))
  have w0 : (next.all.flatMap W).map Prod.snd = next.all.flatMap (gift next.f 0 0) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun j _ => by rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun t => by simp)
  have wi (i : ℕ) : (next.all.flatMap W).map (pt i) =
      next.all.flatMap (gift next.f (fun t => (P t).eval (i : Fq)) fun t => (K.tapePoly O t).eval (i : Fq)) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun j _ => by rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun t => by simp [pt, eval_finset_sum])
  obtain ⟨c₁, x₁, r₁, h₁, l₁, -, -⟩ := step (.echo (.lock (.echo (.tell (next.all.flatMap W) .stop)))) (.inr ⟨_, rfl⟩) head
    (by simp only [Task.program, kind, tg, Plan.map, w0]) fun i _ => by simp only [Task.program, kind, tg, Plan.map, wi]; rfl
  clear step
  replace h₁ : K.Ready O H E Ends c₁ x₁ c₁.view _ false 0 none := h₁
  obtain ⟨c₂, x₂, r₂, h₂, l₂⟩ := echo_plain (dec := dec) (assemble := assemble) hK h₁ (by omega) (.inl ⟨rfl, rfl, _, rfl⟩)
  obtain ⟨c₃, x₃, r₃, h₃, l₃⟩ := echo_plain (dec := dec) (assemble := assemble) hK h₂ (by omega) (.inr ⟨rfl, rfl, _, _, rfl⟩)
  generalize hV : O.view (O.view c₁.view 5 []) 5 [] = V at h₃
  have d3 (m) : drive O H E Ends dec assemble me (m + 3) c xs = drive O H E Ends dec assemble me m c₃ x₃ := by
    rw [drive, r₁]; dsimp only; rw [drive]; erw [r₂]; dsimp only; rw [drive]; erw [r₃]
  intro y wk
  have ey : y = (.next, c₃, x₃) := d3 0
  clear_value y
  subst ey
  have : Nonempty Member := ⟨xs 0⟩
  choose! rep z hs he using h₃.arrive
  simp only [Plan.map, Cast.Entered, if_pos (show K.x.kind = .reshare from kind)] at he
  choose! m hm using fun i hi => (he i hi).1
  let v (i : ℕ) := (next.all.flatMap W).map (pt i)
  generalize hn : next.keys.length = n at *
  have few : n ≤ 128 := hn ▸ (hC.valid.2.2.1 next tg).1.2.2.2.1
  have shape : ∀ i ∈ K.L, (K.parcels O i V (v i)).length = n ∧ ∀ p ∈ K.parcels O i V (v i), p.length = kemBytes + packedLen 1280 := fun i hi => by
    simp only [Cast.parcels, show K.x.target = some next from tg, Option.elim_some]
    refine ⟨by simp [Committee.all, upTo, hn], fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a, e1, e2⟩ := reach i (sub i hi) j hj
    simp [show linkTo O (K.link i) (next.linkKey j) = some a from e1, e2, pack_length]
  have dl : ∀ i ∈ K.L, ((K.parcels O i V (v i)).flatMap (O.digest 23)).length = 64 * n := fun i hi => by
    rw [length_flatMap_const _ 64 _ fun _ _ => hO.long.1 .., (shape i hi).1]
  have wk' : ∀ i ∈ K.L, Works O x me link fresh i "gyre/given"
      (O.digest 22 (x.name O ++ c.batch.sid ++ V ++ (K.parcels O i V (v i)).flatMap (O.digest 23))) := fun i hi => by
    have := wk i hi
    simp only [said, outgoing_calm h₃.calm, find_key _ hi, Option.bind_some, show (x₃ i).step O H E Ends (some (me i)) _ = _ from hs i hi, h₃.view] at this
    rw [show (Except.ok (rep i) : Except Abort Bytes).toOption.getD [] = rep i from rfl, hm i hi, Cast.gift, List.append_assoc, List.append_assoc (8 :: _),
      ← List.append_assoc, ← List.singleton_append, cut_mid _ _ _ (by rfl) (dl i hi).symm] at this
    simpa only [List.append_assoc] using this
  have G : Gifts O K n V (fun i => K.parcels O i V (v i)) (fun i => (K.id O i (m i)).sign O "gyre/given"
      (O.digest 22 (x.name O ++ c.batch.sid ++ V ++ (K.parcels O i V (v i)).flatMap (O.digest 23)))) rep :=
    ⟨fun i hi => ⟨(shape i hi).1, (shape i hi).2, (wk' i hi (m i)).2, hm i hi⟩, hV ▸ hO.long.2.1 .., fun i hi => (wk' i hi (m i)).1⟩
  have hrep : ∀ i ∈ K.L, (z i).stored.elim (rep i) (·.2) = rep i := fun i hi => by rw [(he i hi).2.stored]; rfl
  obtain ⟨d, ys, hd, -, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h₃.calm (by omega) h₃.thin h₃.clean (by simp [h₃.mode])
    (by simp [h₃.plan, Plan.map]) rep z hs fun i hi => ⟨8, (rep i).tail, by rw [hrep i hi, hm i hi]; rfl, plain (by decide), by
      rw [List.length_tail, ((G.form i hi).parts hO).2.1]; simp only [sigBytes, kemBytes, packedLen]; omega⟩
  rw [List.map_congr_left fun i hi => congrArg (i, ·) (hrep i hi)] at e
  have same : d.mode = .running ∧ d.plan = .tell ((next.all.flatMap W).map Prod.snd) .stop ∧ d.view = V := by
    rw [hd.eq]; exact ⟨h₃.mode, h₃.plan, h₃.view⟩
  have nc : d.newcomers = n := by rw [Lead.newcomers, hd.calm.task]; simp [K, tg, hn]
  have dp (a) : dispatch H E O Ends dec assemble d a = d.given O a := by
    simp only [dispatch, same.1, same.2.1]; exact if_pos (by rw [hd.calm.task]; exact kind)
  simp only [dp, G.given hK hd.calm nc same.2.2] at e
  intro r
  obtain ⟨D, er, g1, g2, g3, g4⟩ : ∃ D : Lead, r = (.gifts, D, ys) ∧ D.gifts = K.L.map (fun i => (i, rep i)) ∧ D.batch = K.B ∧ D.view = V ∧
      D.newcomers = n := ⟨{ d with gifts := K.L.map fun i => (i, rep i), mode := .over }, (d3 1).trans (by rw [drive]; erw [e]), rfl,
    hd.calm.batch, same.2.2, nc⟩
  clear_value r
  subst er
  intro new what
  have fst : (K.L.map fun i => (i, rep i)).map (·.1) = K.L := by simp [Function.comp_def]
  refine ⟨rfl, ⟨g1 ▸ fst, by have := hK.many; rw [g1, g2, List.length_map]; omega⟩, by simp [Lead.parcels, g4, Committee.all, hn, Function.comp_def], ⟨fun t => C ((P t).eval 0) + ∑ k ∈ Finset.range next.f,
    C ((K.tapePoly O (1280 * k + t)).eval 0) * X ^ (k + 1), fun t => ⟨by simp only [handed, tapePoly_clear hK, K], natDegree_add_le_of_degree_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le ..).trans (Finset.mem_range.1 hk)), by simp [eval_finset_sum]⟩,
    fun a ha you l k1 k2 k3 out => ?_⟩, fun σ hσ i => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    replace hj : j ∈ next.all := by rwa [g4, ← hn] at hj
    have o := G.opened hK hn hC.valid tg sh hj k1 k2 fun i hi => (reach i (sub i hi) j hj).imp fun a q => ⟨q.1, q.2, k3 i hi a q.1⟩
    obtain ⟨lt, ej⟩ := upTo_get (show j ∈ upTo next.keys.length from hj)
    have ev (i) : ((List.range 1280).map fun t => (v i).getD (1280 * (j - 1) + t) 0) = (W j).map (pt i) :=
      List.ext_getElem (by simp [lw]) fun t h1 h2 => by
        have := (getD_flat (fun j => (W j).map (pt i)) 1280 0 next.all (fun j _ => by rw [List.length_map, lw]) (j - 1) lt t
          (by simpa using h1)).trans (congrArg (fun j => ((W j).map (pt i)).getD t 0) ej)
        rw [List.getD_eq_getElem _ _ h2, ← List.map_flatMap] at this
        rw [List.getElem_map, List.getElem_range, ← this]
    simp only [ev] at o
    generalize hb : K.B.sid ++ V ++ putParties K.L ++ _ = b at o
    simp only [Lead.giftHead, g1, g2, g3, g4, List.take_length, fst, List.flatMap_map, hb]
    simp only [Receives, show gifts O you x j l none b = _ from o, sh, tg]
    subst hb
    have dec' : ∀ d, Decodes x.who.f 1280 (K.L.map fun i => (i, (W j).map (pt i))) d ↔ d = some (K.L.map fun i => (i, (W j).map (pt i))) := by
      have := decodes_all hK (low j); rwa [lw, hK.f] at this
    have len : (K.L.take (x.who.f + 1)).length = x.who.f + 1 := by have := hK.many; have := hK.f; rw [List.length_take]; dsimp only [K] at *; omega
    have sm := hK.small (List.take_sublist (x.who.f + 1) K.L)
    have th := through_pt (points_of_le (sm.2.1.imp ne_of_lt) fun a ha => (sm.2.2 a ha).2.1) (v := W j)
      (fun a ha => by have := low j a ha; have := hK.f; dsimp only [K] at *; omega) 0
    have val : through (((K.L.map fun i => (i, (W j).map (pt i))).take (x.who.f + 1)).map (·.1)) ((K.L.map fun i => (i, (W j).map (pt i))).map (·.2)) 0 1280 =
        (W j).map (pt 0) := by
      rw [through_take, ← th, lw]
      simp only [← List.map_take, List.map_map, Function.comp_def, List.map_id', len]
    have t64 : ∀ b : Bytes, (K.B.sid ++ V ++ b).take 64 = K.B.sid ∧ cut (K.B.sid ++ V ++ b) 64 64 = V := fun b =>
      ⟨by rw [List.append_assoc]; exact List.take_left' hK.sid, cut_mid _ _ _ hK.sid.symm G.view.symm⟩
    simp only [dec', exists_eq_left, Option.elim_some, val, List.append_assoc (K.B.sid ++ V), t64]
    refine iff_of_eq (congrArg (out = Except.ok ·) (Prod.ext ?_ ?_))
    · simp only [new, g3]
      refine congrArg (fun v => Share.mk _ _ _ _ v _) (funext fun t => ?_)
      rw [getD_pt, List.getD_eq_getElem _ _ (by rw [lw]; exact t.2)]
      simp only [W, List.getElem_ofFn]
      simp only [Nat.cast_zero, eval_add, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    · simp only [what, new, g3]; rfl
  · have sb := List.take_sublist (K.B.f + 1) K.L
    have len : (K.L.take (K.B.f + 1)).length = K.B.f + 1 := by have := hK.many; rw [List.length_take]; omega
    obtain ⟨q1, q2, q3, q4, q5⟩ := G.read hK sb (fun _ => []) (s := 0) (fun _ _ => rfl) (next.all.map σ).flatten
    have eb : D.erasure (next.all.map σ) = K.B.sid ++ V ++ putParties (K.L.take (K.B.f + 1)) ++
        (K.L.take (K.B.f + 1)).flatMap (fun i => cut (rep i) 1 (64 * n + sigBytes) ++ []) ++ (next.all.map σ).flatten := by
      simp only [Lead.erasure, Lead.giftHead, g1, g2, g3, g4, ← List.map_take, List.flatMap_map, List.map_map, Function.comp_def,
        List.map_id', List.append_nil]
    have la : next.all.length = n := by simp [Committee.all, upTo, hn]
    have lr : (next.all.map σ).flatten.length = n * sigBytes := by
      rw [← List.flatMap_def, length_flat fun j hj => (hσ j hj).2, la]
    rw [eb]
    refine ⟨⟨next, tg, s, sh, _, q3, hC.valid, len.trans (congrArg (· + 1) hK.f), by rw [q4, lr, hn]; rfl, fun k hk => ?_, fun k hk => ?_⟩,
      rfl, fun o ho => by rw [sh] at ho; cases ho; rfl⟩
    · rw [q1, q2, ← List.flatMap_def, ← List.append_nil (_ ++ next.all.flatMap σ), cut_block σ _ [] next.all (fun j hj => (hσ j hj).2) hk (by
        have := q4; rw [List.length_append (bs := (next.all.map σ).flatten)] at this; rw [hn]; simp only [add_zero] at this; omega),
        List.getD_eq_getElem _ _ hk]
      have := (hσ _ (List.getElem_mem hk)).1
      simp only [what, new, g3] at this
      exact this
    · rw [List.getD_eq_getElem _ _ hk, hn]; exact (q5 k hk).1
end Gyre.Party
