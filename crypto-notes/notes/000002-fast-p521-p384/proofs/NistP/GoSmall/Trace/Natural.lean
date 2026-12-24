import NistP.GoSmall.Trace.Tie
import NistP.GoSmall.Check.TraceExpect
/-! # The expected trees commute with homomorphisms -/
namespace NistP.GoSmall.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {f g} (H : SigHom S T f g) (K : Consts)

/-- A value with its conditions, carried over. -/
def along {γ ζ : Type} (g : δ → ε) (k : γ → ζ) (x : γ × Sig.Needs δ) : ζ × Sig.Needs ε := (k x.1, x.2.map fun y => (y.1, y.2.map g))
include H

theorem SigHom.f' (n l) : g (S.f n l) = T.f n (l.map g) := H.call ..
theorem SigHom.set (d) : f (S.set d) = T.set (g d) := by simp [Sig.set, H.cast, H.f']
theorem SigHom.picks (z n a c a' c') : (S.picks K z n (a, c) (a', c')).map (·.map g) = T.picks K z n (a, g c) (a', g c') := by
  simp only [Sig.picks, List.map_map, Function.comp_def]
  refine List.map_congr_left fun k _ => ?_
  split <;> simp [Sig.digit, H.call, H.num, H.inp]
theorem SigHom.nthD (l : List δ) (i d) : g (l.getD i d) = (l.map g).getD i (g d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
theorem SigHom.signed (l : List (List δ)) : (S.signed K l).map (·.map g) = T.signed K (l.map (·.map g)) := by
  have e (i) : (l.map (·.map g)).getD i [] = (l.getD i []).map g := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
  unfold Sig.signed; split; swap; · rfl
  simp only [List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id, List.map_append, List.map_cons, List.map_nil, Sig.odd, H.f', H.num, H.nthD, e]
theorem SigHom.looks (m x) : (S.looks K m x).map (fun y => (y.1, y.2.map g)) = T.looks K m (x.map g) := by
  unfold Sig.looks; split <;> (try split) <;> simp [H.f', H.num, H.nthD, List.map_take, List.map_drop, -List.getD_eq_getElem?_getD]
theorem SigHom.points (m l) : T.points K m (l.map (·.map g)) = (S.points K m l).map (both f) := by
  simp only [Sig.points, List.map_map, Function.comp_def, ← H.looks]
  congr 1; funext x
  unfold Sig.looks; split <;> simp [SmallBase.both, H.cast, H.f', H.toHom.mul, H.toHom.one]
theorem SigHom.found (m) (l : List (List δ)) : (S.found K m l).map (fun x => (x.1, x.2.map g)) = T.found K m (l.map (·.map g)) := by
  simp [Sig.found, List.map_flatMap, List.flatMap_map, H.looks]
theorem SigHom.touches (l : List (List δ)) : (S.touches K l).map (fun x => (x.1, x.2.map g)) = T.touches K (l.map (·.map g)) := by
  simp only [Sig.touches, List.length_map, List.map_map, Function.comp_def, ← List.map_drop, ← List.map_take]
  refine List.map_congr_left fun k _ => ?_
  generalize List.take K.shape.columns (List.drop _ l) = r
  cases r <;> simp [H.num, List.map_flatMap, List.flatMap_map, List.map_drop, List.map_take]
theorem SigHom.lengths : (S.lengths K).map (fun x => (x.1, x.2.map g)) = T.lengths K := by
  simp [Sig.lengths, H.num, H.inp]
theorem SigHom.compare (zz x) : ∀ k r, (S.compare K zz x k r).map g = T.compare K (f zz) (g x) k (g r)
  | 0, _ => rfl
  | k + 1, r => by simp [Sig.compare, RTree.map, SigHom.compare zz x k, H.f', H.num, H.get, H.set, H.toHom.mul]

omit H in
theorem map_needing (n) : ∀ t : RTree δ, (t.needing n).map g = (t.map g).needing (n.map fun x => (x.1, x.2.map g))
  | .ret .. | .fork .. | .more => by simp [RTree.needing, RTree.map]
omit H in
theorem map_bind {k k'} (h : ∀ v, (k v).map g = k' (v.map g)) : ∀ t : RTree δ, (t.bind k).map g = (t.map g).bind k'
  | .ret .. => by simp only [RTree.bind, RTree.map, map_needing, h]
  | .fork _ _ a b => by simp only [RTree.bind, RTree.map, map_bind h a, map_bind h b]
  | .more => rfl

theorem SigHom.onCurve (a b no) {k k'} (e : ∀ x y, (k x y).map g = k' (g x) (g y)) : (S.onCurve K a b no k).map g = T.onCurve K (a.map g) (b.map g) (no.map g) k' := by
  simp [Sig.onCurve, RTree.map, e, H.f', H.num, H.call, H.get, H.set, H.toHom.mul, H.toHom.sub]
theorem SigHom.decoded (q no) {k k'} (e : ∀ x y, (k x y).map g = k' (g x) (g y)) : (S.decoded K q no k).map g = T.decoded K (g q) (no.map g) k' := by
  simp [Sig.decoded, RTree.map, map_needing, H.onCurve K _ _ _ e, H.f', H.num]

theorem SigHom.given (l : List (ℕ × δ)) : SigHom (S.given l) (T.given (l.map fun x => (x.1, g x.2))) f g :=
  ⟨H.toHom, H.cast, H.get, H.call, H.num, fun n => by
    simp only [Sig.given]
    induction l with
    | nil => exact H.inp n
    | cons a l ih => obtain ⟨a, b⟩ := a; simp only [List.map_cons, List.lookup_cons]; split <;> simp_all⟩
theorem SigHom.plus (a b) : g (S.plus a b) = T.plus (g a) b := by simp [Sig.plus, H.f', H.num]
theorem SigHom.head : T.head K = along g (SmallBase.two f) (S.head K) := by simp [Sig.head, along, SmallBase.two, SmallBase.both, H.cast, H.f', H.inp, H.num]
theorem SigHom.table (secret m t) : T.table secret m (t.map (both f)) = along g g (S.table secret m t) := by
  simp [Sig.table, along, H.f', H.num, H.get, SmallBase.both, List.map_flatMap, List.flatMap_map]
theorem SigHom.starts (l) : T.starts (l.map g) = (S.starts l).map fun y => (y.1, y.2.map g) := by simp [Sig.starts, H.num]
theorem SigHom.seenAs (secret x y a) : T.seenAs K secret (g x) (g y) (g a) = along g (Prod.map (SmallBase.two f) g) (S.seenAs K secret x y a) := by
  have s := H.starts [a]
  simp only [List.map_cons, List.map_nil] at s
  simp only [Sig.seenAs, ← H.num, ← H.set, H.toHom.seen, H.table, s, along, List.map_append, Prod.map]
theorem SigHom.twice (u v) : T.twice K (g u) (g v) = along g (SmallBase.two f) (S.twice K u v) := by
  simp only [Sig.twice, ← H.plus, ← H.picks, H.points, H.head, along, H.toHom.summed, List.map_append, H.found, H.touches]
theorem SigHom.once (K' x y u v) : T.once K K' (g x) (g y) (g u) (g v) = along g (SmallBase.two f) (S.once K K' x y u v) := by
  have p (c) : (T.given [(200, g c)]).picks K' 0 1 (200, g (S.plus v K'.started)) (200, g (S.plus v K'.started)) = _ := ((H.given [(200, c)]).picks K' ..).symm
  simp only [Sig.once, ← H.num, H.seenAs, ← H.plus, ← H.picks, along, Prod.map, p, H.points, SmallBase.two, H.toHom.bothSum, List.map_append, H.found, H.touches]

theorem SigHom.verify {a b} (e : ∀ u v k k', (∀ z, (k z).map g = k' (along g (SmallBase.two f) z)) → (a u v k).map g = b (g u) (g v) k') : (S.verify K a).map g = T.verify K b := by
  simp only [Sig.verify, RTree.map, map_needing]
  rw [e _ _ _ _ fun z => ?_]
  · simp only [H.f', H.num, H.inp, H.lengths, List.map_cons, List.map_nil]; rfl
  · simp only [RTree.map, H.compare, H.f', H.num, H.get, H.inp, List.map_cons, List.map_nil]; rfl

theorem SigHom.times (h full d) : T.times K (along g (SmallBase.two f) h) full (g d) = along g (Prod.map g (Prod.map g g)) (S.times K h full d) := by
  have p := H.picks K 1 1 K.first (S.plus (S.f "modulus.mul" [S.num K.n, d, S.num K.half]) K.started) K.first (S.plus (S.f "modulus.mul" [S.num K.n, d, S.num K.half]) K.started)
  simp only [H.plus, H.f', H.num, List.map_cons, List.map_nil] at p
  have a (p z j) : T.affine ([both f p], both f z) (f j) = (S.affine ([p], z) j).map (both f) := H.toHom.affine ([p], z) j
  have i (x) : T.set (T.f "modulus.inverse" [T.num K.p, T.get (f x), T.num 0]) = f (S.set (S.f "modulus.inverse" [S.num K.p, S.get x, S.num 0])) := by simp [H.set, H.f', H.num, H.get]
  simp only [Sig.times, ← p, ← H.signed, H.points, along, H.toHom.summed]
  generalize S.summed _ _ _ = r
  cases full
  · simp [SmallBase.two, SmallBase.both, H.found, H.lengths, H.f', H.num, H.get, H.set, H.toHom.mul, H.toHom.zero]
  · simp only [SmallBase.two, if_true, show (both f r.2).2 = f r.2.2 from rfl, i, a, H.toHom.nth]
    simp [SmallBase.both, H.found, H.lengths, H.f', H.num, H.get]
theorem SigHom.times' (h full d) : g (S.times K h full d).1.1 = (T.times K (along g (SmallBase.two f) h) full (g d)).1.1 ∧ g (S.times K h full d).1.2.1 = (T.times K (along g (SmallBase.two f) h) full (g d)).1.2.1 ∧
    g (S.times K h full d).1.2.2 = (T.times K (along g (SmallBase.two f) h) full (g d)).1.2.2 ∧ (S.times K h full d).2.map (fun x => (x.1, x.2.map g)) = (T.times K (along g (SmallBase.two f) h) full (g d)).2 := by
  rw [H.times]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem SigHom.bytes (v) : (S.bytes K v).map g = T.bytes K (g v) := by simp [Sig.bytes, H.call, H.num]

omit H in
theorem sign_natural : Expected.Natural (·.sign K) := fun H => by
  simp [Sig.sign, Sig.kept, Sig.keeps, RTree.map, H.f', H.num, H.inp, H.times', H.head, H.bytes, H.lengths]
theorem SigHom.ecdh (h key) : (S.ecdh K h key).map g = T.ecdh K (along g (SmallBase.two f) h) (key.map g) := by
  simp [Sig.ecdh, Sig.kept, Sig.keeps, RTree.map, H.f', H.num, H.times', H.bytes]
theorem SigHom.point (key) : (S.point K key).map g = T.point K (key.map g) := by
  simp [Sig.point, Sig.kept, Sig.keeps, RTree.map, H.f', H.num, H.times', H.head, H.bytes]
theorem SigHom.seed : S.seed.map g = T.seed := by simp [Sig.seed, H.num, H.inp]
theorem SigHom.ecdhOnce (no key) : (S.ecdhOnce K no key).map g = T.ecdhOnce K (no.map g) (key.map g) := by
  simp only [Sig.ecdhOnce, map_needing]
  rw [H.decoded K _ _ fun x y => ?_]
  · simp only [List.map_cons, List.map_nil, H.seed, H.inp]; rfl
  · simp only [(H.given _).ecdh, ← H.seed, ← H.f', along, Prod.map, H.seenAs, List.map_cons, List.map_nil]
omit H in
theorem parse_natural : Expected.Natural (·.parse K) := fun H => by
  simp [Sig.parse, RTree.map, H.f', H.num, H.inp]

theorem SigHom.inv (a) : f (S.inv K a) = T.inv K (f a) := by simp [Sig.inv, H.set, H.f', H.num, H.get]

theorem SigHom.combOf (secret z a b) : (S.combOf K secret z a b).map g = T.combOf K secret (z.map g) (g a) (g b) := by
  have e : (z.map g).map T.set = (z.map S.set).map f := by cases z <;> simp [H.set]
  have s : T.starts (z.map g).toList = _ := (by cases z <;> rfl : _ = T.starts (z.toList.map g)).trans (H.starts _)
  have i (x) : T.invNeeds K (f x) = (S.invNeeds K x).map fun y => (y.1, y.2.map g) := by simp [Sig.invNeeds, H.f', H.num, H.get]
  simp only [Sig.combOf, RTree.map, e, s, ← H.num, ← H.set, H.toHom.kept fun a => (H.inv K a).symm, H.toHom.together, SmallBase.two,
    show ∀ r, (state f r).2.2 = f r.2.2 from fun _ => rfl, ← H.inv, H.toHom.affine, H.toHom.tabled]
  have h (z n p q) : T.table z n [both f p, both f q] = _ := H.table z n [p, q]
  simp [i, h, H.table, along, List.map_flatMap, List.flatMap_map, List.zipIdx_map, Function.comp_def]
theorem SigHom.comb (secret z) : (S.comb K secret z).map g = T.comb K secret (z.map g) := by simp only [Sig.comb, H.decoded K _ _ (H.combOf K secret z), H.inp, RTree.map]
theorem SigHom.cleared : S.cleared.map g = T.cleared := by simp [Sig.cleared, H.num, -List.reduceReplicate]

theorem SigHom.write (s l) : T.write (g s) (l.map g) = along g g (S.write s l) := by simp [along, Sig.write, H.f', H.num]
theorem SigHom.save (s) : T.save (g s) = along g (·.map g) (S.save s) := by simp [along, Sig.save, H.call, H.num]
theorem SigHom.load (l) : T.load (l.map g) = along g g (S.load l) := by simp [along, Sig.load, H.f', H.num]
theorem SigHom.finish (h p n m) : T.finish h (p.map g) n (m.map g) = along g (·.map g) (S.finish h p n m) := by
  have := H.write (S.load p).1 (m ++ S.num 128 :: .replicate ((128 - (n + m.length + 17) % 128) % 128 + 14) (S.num 0) ++ [S.num (8 * (n + m.length) / 256 % 256), S.num (8 * (n + m.length) % 256)])
  simp only [H.num, List.map_append, List.map_replicate, List.map_cons, List.map_nil] at this
  simp only [Sig.finish, H.load, List.length_map, along, this, H.save, List.map_append, List.map_take, List.map_drop]
theorem SigHom.pad (k x) : T.pad (k.map g) x = along g (·.map g) (S.pad k x) := by
  have := H.write (S.f "hashReset" []) (k.map (fun b => S.f "^" [b, S.num x]) ++ .replicate (128 - k.length) (S.num x))
  simp only [H.f', H.num, List.map_append, List.map_map, List.map_replicate, Function.comp_def, List.map_cons, List.map_nil] at this
  simp only [Sig.pad, List.map_map, Function.comp_def, List.length_map, this, along, H.save, List.map_append, List.map_cons, List.map_nil, H.num]
theorem SigHom.keyed (k) : T.keyed (k.map g) = along g (Prod.map (·.map g) (·.map g)) (S.keyed k) := by simp [Sig.keyed, H.pad, along]
theorem SigHom.mac (h n) (p q a b : List δ) : T.mac h n (p.map g, q.map g) (a.map g) (b.map g) = along g (·.map g) (S.mac h n (p, q) a b) := by
  simp only [Sig.mac, ← List.map_append (f := g), H.finish, along, List.map_append (f := fun y : String × List δ => (y.1, y.2.map g))]

omit H in
theorem nonce_natural (h) {n} : Expected.Natural (·.nonce K h n) := fun {_ _ _ _ S T f g} H => by
  have w (s l) : g (S.write s l).1 = (T.write (g s) (l.map g)).1 ∧ (S.write s l).2.map (fun y => (y.1, y.2.map g)) = (T.write (g s) (l.map g)).2 := by rw [H.write]; exact ⟨rfl, rfl⟩
  have a (s) : (S.save s).1.map g = (T.save (g s)).1 ∧ (S.save s).2.map (fun y => (y.1, y.2.map g)) = (T.save (g s)).2 := by rw [H.save]; exact ⟨rfl, rfl⟩
  have b (l) : g (S.load l).1 = (T.load (l.map g)).1 ∧ (S.load l).2.map (fun y => (y.1, y.2.map g)) = (T.load (l.map g)).2 := by rw [H.load]; exact ⟨rfl, rfl⟩
  have k (l) : (S.keyed l).1.1.map g = (T.keyed (l.map g)).1.1 ∧ (S.keyed l).1.2.map g = (T.keyed (l.map g)).1.2 ∧
      (S.keyed l).2.map (fun y => (y.1, y.2.map g)) = (T.keyed (l.map g)).2 := by rw [H.keyed]; exact ⟨rfl, rfl, rfl⟩
  have m (n) (p : _ × _) (x y) : (S.mac h n p x y).1.map g = (T.mac h n (p.1.map g, p.2.map g) (x.map g) (y.map g)).1 ∧
      (S.mac h n p x y).2.map (fun y => (y.1, y.2.map g)) = (T.mac h n (p.1.map g, p.2.map g) (x.map g) (y.map g)).2 := by rw [H.mac]; exact ⟨rfl, rfl⟩
  simp only [Sig.nonce, Sig.kept, Sig.keeps, RTree.map, List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_replicate, List.map_map, List.map_flatMap, Function.comp_def,
    w, a, b, k, m, H.f', H.num, H.inp, H.bytes, Prod.mk.eta]

theorem SigHom.tables (a b v) : (S.tables K a b v).map (fun x => (x.1, g x.2)) = T.tables K a b (v.map g) := by
  simp [Sig.tables, ← H.num, List.getD_eq_getElem?_getD, Option.getD_map, Function.comp_def]
theorem SigHom.getD (v : List δ) (i n) : g (v.getD i (S.num n)) = (v.map g).getD i (T.num n) := by simp [← H.num, List.getD_eq_getElem?_getD, Option.getD_map]
theorem SigHom.base (secret) : (S.base K secret).map g = T.base K secret := by
  simp [Sig.base, Sig.digits256, H.onCurve K _ _ _ (H.combOf K secret none), H.num, RTree.map, Function.comp_def]
theorem SigHom.flagged (a b) : (S.flagged a b).map g = T.flagged (a.map g) (b.map g) := by simp [Sig.flagged, RTree.map, H.f', H.num, H.inp]
theorem SigHom.drawn (a) : (S.drawn K a).map g = T.drawn K a := by simp [Sig.drawn, H.inp]
theorem SigHom.parsed (h x no) {k k'} (e : ∀ v, (k v).map g = k' (g v)) : (S.parsed K h x no k).map g = T.parsed K h (x.map g) (no.map g) k' := by
  simp [Sig.parsed, RTree.map, map_needing, e, H.f', H.num]
theorem SigHom.shown (h x d) : (S.shown K h x d).map g = T.shown K h (x.map g) (g d) := by
  simp only [Sig.shown]
  rw [map_bind (k' := fun v => .ret [T.keeps (g d)] (T.kept (g d) :: T.num K.size :: T.bytes K (T.kept (T.f "words.setBytes" (T.num K.size :: x.map g))) ++ [T.num 0, v.getD 0 (T.num 0)]))
      fun v => by simp only [Sig.kept, Sig.keeps, RTree.map, List.map, List.map_append, List.cons_append, H.num, H.getD, H.f', H.bytes],
    nonce_natural K h (H.given _)]
  simp [List.zipIdx_map, Function.comp_def, H.inp]

omit H
theorem verify_natural : Expected.Natural (·.verifyKept K) := fun H => H.verify K fun u v _ _ e => by rw [e, H.twice]
theorem verifyOnce_natural (K') : Expected.Natural (·.verifyOnce K K') := fun {_ _ _ _ S T f g} H => H.verify K fun u v _ k e => by
  rw [H.decoded K _ _ (k' := fun x y => k (T.once K K' x y (g u) (g v))) fun x y => by rw [e, H.once], H.inp]; simp only [RTree.map, List.map, H.num]
theorem SigHom.ecdhClears (H : SigHom S T f g) (t) : (S.ecdhClears t).map g = T.ecdhClears (t.map g) := map_bind (fun v => by simp [RTree.map, H.cleared]) t
theorem ecdh_natural : Expected.Natural fun S => S.ecdhClears (S.ecdh K (S.head K) [S.inp 0]) := fun H => by simp [H.ecdhClears, H.ecdh, H.head, H.inp]
theorem ecdhOnce_natural : Expected.Natural fun S => S.ecdhClears (S.ecdhOnce K .more [S.inp 0]) := fun H => by simp [H.ecdhClears, H.ecdhOnce, H.inp, RTree.map]
theorem comb_natural (secret) (b : Bool) : Expected.Natural fun S => S.comb K secret (if b then some (S.inp 7) else none) := fun H => by cases b <;> simp [H.comb, H.inp]
theorem seenComb_natural (secret) : Expected.Natural (·.seenComb K secret) := fun H => by
  simp only [Sig.seenComb]
  rw [H.decoded K _ _ fun x y => ?_, H.inp]
  · simp only [RTree.map, List.map, H.num]; rfl
  · simp only [RTree.map, ← H.inp, H.seenAs, along, Prod.map, List.map_cons, List.map_nil, H.num, H.get, SmallBase.two, SmallBase.both]
theorem pointClears_natural : Expected.Natural (·.pointClears K) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.pointClears]; rw [map_bind (k' := fun v => .ret [] (v ++ T.cleared)) fun v => by simp [RTree.map, H.cleared], H.point]; simp [H.inp]
theorem signClears_natural : Expected.Natural (·.signClears K) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.signClears]; rw [map_bind (k' := fun _ => .ret [] T.cleared) fun v => by simp [RTree.map, H.cleared], sign_natural K H]
theorem wholeVerify_natural : Expected.Natural (·.wholeVerify K) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholeVerify]
  rw [map_bind (k' := _) fun v => ?_, H.base]
  rw [H.flagged, map_bind (k' := _) fun t => ?_, H.comb]; · simp only [RTree.map, List.map, H.num, Option.map]; rfl
  rw [map_bind (k' := fun v => .ret [] (v ++ [T.num 0])) fun v => by simp [RTree.map, H.num], verify_natural K (H.given _), List.map_append, H.tables, H.tables]
theorem wholeVerifyOnce_natural (K') : Expected.Natural (·.wholeVerifyOnce K K') := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholeVerifyOnce]
  rw [map_bind (k' := _) fun v => ?_, H.base]
  simp only [RTree.map, H.flagged, verifyOnce_natural K K' (H.given _), H.tables, List.map, H.num, H.f', H.inp]
theorem wholeSign_natural (h) : Expected.Natural (·.wholeSign K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholeSign]
  rw [map_bind (k' := _) fun v => ?_, H.base]
  rw [H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  rw [map_bind (k' := _) fun w => ?_, nonce_natural K h (H.given _)]; · simp only [List.map, H.f', H.num, H.inp]; rfl
  simp only [RTree.map, map_needing, sign_natural K (H.given _), List.map, H.f', H.num, H.inp, H.tables]
  cases w <;> simp only [List.headD, List.map, H.f', H.num, H.inp]
theorem wholeEcdh_natural (h) : Expected.Natural (·.wholeEcdh K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholeEcdh]
  rw [H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  rw [map_bind (k' := _) fun t => ?_, map_needing, H.comb]; · simp only [Option.map, List.map, H.f', H.seed]; rfl
  rw [(H.given _).ecdh, ← (H.given _).head]
  simp only [List.map, H.tables, H.num, H.drawn]
theorem wholeEcdhOnce_natural (h b) : Expected.Natural (·.wholeEcdhOnce K h b) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholeEcdhOnce]
  rw [H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  cases b <;> simp only [H.ecdhOnce, List.map, H.num, H.drawn, if_true, Bool.false_eq_true, if_false, RTree.map]
theorem wholePublic_natural (h) : Expected.Natural (·.wholePublic K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.wholePublic]
  rw [map_bind (k' := _) fun v => ?_, H.base]
  rw [H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  rw [map_bind (k' := fun q => .fork [] (T.f "!=" [q.getD 1 (T.num 0), T.num 4]) .more (.ret [] q)) fun q => ?_]
  · simp only [(H.given _).point, List.map, H.tables, H.num, H.drawn]
  · simp only [RTree.map, List.map, H.f', H.num, List.getD_eq_getElem?_getD, List.getElem?_map]; cases q[1]? <;> simp [H.num]
theorem copied_natural (h) : Expected.Natural (·.copied K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.copied, H.flagged, H.parsed K h _ _ (H.shown K _ _), H.drawn, RTree.map, List.map, H.num]
theorem outside_natural (h) : Expected.Natural (·.outside K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.outside, H.flagged, H.parsed K h _ _ (k := fun _ => .more) (k' := fun _ => .more) fun _ => rfl, RTree.map, List.map, List.map_replicate, H.num]
theorem generate_natural (h mask k a) : Expected.Natural (·.generate K h mask k a) := fun {_ _ _ _ S T f g} H => by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Sig.generate]
    rw [map_needing, H.lengths, H.parsed K h _ _ (k' := _) fun d => ?_, ih]; · simp only [List.map, List.map_drop, H.drawn, H.f', H.inp, H.num]; rfl
    rw [map_bind (k' := _) fun q => ?_, H.point]; · simp only [List.map, List.map_drop, H.drawn, H.f', H.inp, H.num]; rfl
    have e : g (q.getD 1 (S.num 0)) = (q.map g).getD 1 (T.num 0) := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases q[1]? <;> simp [H.num]
    rw [RTree.map, map_bind (k' := fun v => .ret [] (v ++ q.map g)) fun v => by simp [RTree.map], H.shown]
    simp only [List.map, List.map_drop, H.drawn, H.f', H.inp, H.num, e, RTree.map]
theorem others_natural : Expected.Natural (·.others) := fun H => by simp [Sig.others, RTree.map, H.num]

end NistP.GoSmall.Trace
