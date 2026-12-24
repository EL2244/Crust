import Refine.OgiveGame.Proof.Lists.Base
/-! # List: the text, the notes and the model pass together -/
noncomputable section
namespace Refine.Ogive.Play.Lists
open Classical Finset Function Common
open Common.Hop (eval)
open Rust (le)
open _root_.Ogive (Setting Hash Key Seats Ask Admits)
open Single (bind_ok need_ok must_ok pure_ok pool_ok found_ids lessNamed_count lessNamed_sub live_count)
variable {f : Shape} {Y : Setup f}

def ready : (f : Shape) → {Γ : Setting} → Extra f Γ → Prop
  | .three, _, _ => True | .pairs _, _, x => (show Ogive.Pairs.Links from x).string.isSome
def started : (f : Shape) → {Γ : Setting} → ℕ → Hash → Later f Γ
  | .three, _, _, d => ⟨d, .listed⟩ | .pairs _, _, w, _ => ⟨w, none⟩
/-- The tests of the front, its request, and the notes after a List. -/
def tests (Y : Setup f) (K : Keeper) (x : Asked) : Step (Pool × List Attempt × Seats f Y.Γ) := do
  let pool := K.pools[← K.pool x.pool]!
  need (x.set = pool.set ∧ (∀ i, has x.approvers i → has x.set i) ∧ size x.approvers = Y.T ∧
    f.Slots x.slots ∧ (f = .three ∨ pool.link.isSome) ∧ x.attempts.Nodup) .refused
  let attempts ← x.attempts.mapM fun y => must .refused (K.free.find? (Names x.set y ·))
  pure (pool, attempts, ← seatsOf (Y := Y) x.set)
def ask (K : Keeper) (x : Asked) (pid : Hash) (S : Seats f Y.Γ) : Ask f Y.Γ :=
  ⟨pid, S, {i | has x.approvers (i + 1)}, x.slots, x.attempts.map fun y => (pidIn K y.1, y.2), Rime.format x.ctx x.msg⟩
def opened (K : Keeper) (x : Asked) (d mu : Bytes) (got : List Attempt) (e : Bytes) (st : Stage) : Keeper := { K with
  free := lessNamed K.free x.set x.attempts
  lists := K.lists ++ [⟨nameOf d, x.pool, d, mu, x.slots, got, .listed, [], e, 0, st, .new⟩] }
theorem bare_opened (K : Keeper) (x : Asked) (d mu got) :
    bare (opened K x d mu got d (.new d)) = opened (bare K) x d mu (got.map bareA) [] (noted [] 0) := by
  simp only [bare, opened, lessNamed_bare, List.map_append]; rfl

variable {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y} (H : Holds W i K k) (T : Tidy K) {x : Asked}
theorem ready_of {pool pid P} (p : PoolIs W i pool pid P) (h : f = .three ∨ pool.link.isSome) : ready f P.more := by
  rcases f with _ | s
  · trivial
  · have := p.more.2.2.2.1
    simpa [this, ready] using h
include H
/-- The front passes what the text passes. -/
theorem tests_of [Shake] {φ y} (e : K.listed φ x = .ok y) : ∃ z, tests Y (bare K) x = .ok z := by
  simp only [Keeper.listed, bind_ok, need_ok, pure_ok, H.signer.1] at e
  obtain ⟨n, hn, -, ⟨h1, h2, h3, h4, h5⟩, -, nd, got, e, -⟩ := e
  have lt := (pool_ok hn).1
  obtain ⟨pid, P, -, p⟩ := H.pools K.pools[n]! (by simp [lt])
  refine ⟨((bare K).pools[n]!, got.map bareA, P.S), ?_⟩
  simp only [tests, bind_ok, need_ok, pure_ok, bare_pool]
  refine ⟨n, hn, (), ?_, _, by rw [show (bare K).free = K.free.map bareA from rfl, found_bare, e]; rfl, _,
    by rw [h1, p.set.2.1, seatsOf_seats W.fit p.set.1], rfl⟩
  rw [bare_at]
  exact ⟨h1, h2, h3, (slots_iff _).2 h4, h5.imp formOf_three.1 (by simp [bareP]), nd⟩
include T
/-- If the front passes, the model passes, and the text passes just if the caps on lists hold. -/
theorem passes (fits : x.Fits) {pool' got' S} (e : tests Y (bare K) x = .ok (pool', got', S)) :
    let r := ask (bare K) x (hashOf pool'.pid) S
    let mu := eval W.g (digest _root_.Ogive.fips (.of W.a W.t) r.msg)
    let d : Hash := W.g (.inr (.inl (.list r.pid S r.approvers r.w mu (got'.map fun a => (a.j, hashOf a.ct)))))
    let φ := W.K.φ W.g 0
    let room := K.lists.length < 16 ∧ ∀ l ∈ K.lists, l.id ≠ nameOf (bits d)
    (¬ room → ∃ w, @Keeper.listed φ K (shake W.g) x = .error w) ∧
    (room → ∃ pool got l P, pool' = bareP pool ∧ got' = got.map bareA ∧ PoolIs W i pool r.pid P ∧ P.S = S ∧ (f = .three ∨ pool.link.isSome) ∧
      Admits k r (ready f) P l ∧ d = _root_.Ogive.nameOf W.g (.of W.a W.t) r l ∧
      @Keeper.listed φ K (shake W.g) x = .ok (opened K x (bits d) mu got (bits d) (.new (bits d)),
        pool.links.flatMap (half φ · (bits d) (i + 1)) ++ pool.link.elim [] (across φ (formOf f) · (bits d))) ∧
      Holds W i (opened K x (bits d) mu got (bits d) (.new (bits d))) ((k.setList d none).listed r d mu l (started f r.w d))) := by
  intro r mu d φ room
  simp only [tests, bind_ok, need_ok, pure_ok, bare_pool, Prod.mk.injEq] at e
  obtain ⟨n, hn, -, h, got₀, e, S₀, eS, rfl, rfl, rfl⟩ := e
  have ⟨lt, named⟩ := pool_ok hn
  rw [show (bare K).free = K.free.map bareA from rfl, found_bare] at e
  obtain ⟨got, e', rfl⟩ : ∃ got, x.attempts.mapM (fun y => must .refused (K.free.find? (Names x.set y ·))) = .ok got ∧ got₀ = got.map bareA := by
    revert e; generalize (List.mapM _ _ : Step _) = z; rcases z with _ | z
    · nofun
    · exact fun e => ⟨z, rfl, (Except.ok.inj e).symm⟩
  clear e; rename' e' => e
  have mem : K.pools[n]! ∈ K.pools := by simp [lt]
  obtain ⟨pid, P, hP, p⟩ := H.pools _ mem
  rw [bare_at] at h
  obtain ⟨h1, h2, h3, h4, h5, nd⟩ := h
  have h1 : x.set = seats P.S := h1.trans p.set.2.1
  have h5 : f = .three ∨ K.pools[n]!.link.isSome := h5.imp id (by simp [bareP])
  obtain rfl : P.S = S₀ := Except.ok.inj ((seatsOf_seats W.fit p.set.1).symm.trans (h1 ▸ eS))
  have rp : r.pid = pid := by
    show hashOf (bare K).pools[n]!.pid = pid
    rw [bare_at, show (bareP K.pools[n]!).pid = _ from p.names.2.2.1, hashOf_bits]
  have rl : r.places = x.attempts.map fun y => (pidIn K y.1, y.2) := by simp only [r, ask, bare_pidIn]
  obtain ⟨l, l1, l2, l3, l4⟩ := got_free H T e
  obtain ⟨f1, f2⟩ := found_ids e
  obtain ⟨a1, a2⟩ := approvers W.fit (G := univ.image P.S) fits.approvers fun j hj => show has (seats P.S) j from h1 ▸ h2 j hj
  have marks : (got.map bareA).map (fun a => (a.j, hashOf a.ct)) = l.map fun y => (y.j, y.ct) := by
    rw [List.map_map]
    refine (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (l2.imp ?_)) :)
    rintro a y ⟨_, -, -, j, -, c, -⟩
    exact Prod.ext j (by rw [← hashOf_bits y.ct, ← c]; rfl)
  have em : @muOf (shake W.g) (@Group.tr K.s.g (shake W.g)) x.ctx x.msg = mu := by rw [H.signer.1, mu_is]; rfl
  have dd : d = _root_.Ogive.nameOf W.g (.of W.a W.t) r l :=
    congrArg (fun z => (W.g (.inr (.inl (.list r.pid P.S r.approvers r.w mu z))) : Hash)) marks
  have ed : listDigest φ K.s.g K.pools[n]!.pid x mu (got.map (·.ct)) = bits d := by
    have := (W.K.reads W.g 0 W.drawn).1 (.list r.pid P.S r.approvers r.w mu (l.map fun y => (y.j, y.ct))) p.set.1 fits.slots (mu_length ..)
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨_, _, -, -, -, j, -⟩ := left_of l2 hz
        exact j.trans (by norm_num)
    refine Eq.trans ?_ (this.trans (congrArg bits dd.symm))
    rw [listDigest, H.signer.1, p.names.2.2.1, rp, h1, ← f1, List.zip_map', List.flatMap_map,
      List.flatMap_map, show setOf r.approvers = x.approvers from a1]
    congr 2
    refine congrArg List.flatten (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (l2.imp ?_)) :)
    rintro a y ⟨_, -, -, j, -, c, -⟩
    simp only [Attempt.id, j, c]
  have text : @Keeper.listed φ K (shake W.g) x = need room .refused >>= fun _ => pure (opened K x (bits d) mu got (bits d) (.new (bits d)),
      K.pools[n]!.links.flatMap (half φ · (bits d) (i + 1)) ++ K.pools[n]!.link.elim [] (across φ (formOf f) · (bits d))) := by
    have t1 : x.set = K.pools[n]!.set ∧ (∀ i, has x.approvers i → has x.set i) ∧ size x.approvers = K.s.g.τ.T ∧
        (if K.s.g.τ.form = .slots then 1 ≤ x.slots ∧ x.slots ≤ 8 else x.slots = 0) ∧ (K.s.g.τ.form = .three ∨ K.pools[n]!.link.isSome) := by
      rw [H.signer.1]; exact ⟨h1.trans p.set.2.1.symm, h2, h3, (slots_iff _).1 h4, h5.imp formOf_three.2 id⟩
    simp only [Keeper.listed, hn, bind, Except.bind]
    rw [(need_ok (u := ())).2 t1, (need_ok (u := ())).2 nd]
    simp only [e, em, ed, H.signer.2.1, opened]
    rw [H.signer.1]; rfl
  refine ⟨fun no => ⟨.refused, by rw [text, need, if_neg no]; rfl⟩, fun yes => ⟨_, got, l, P, bare_at .., rfl, rp ▸ p, rfl, h5, ?_, dd,
    by rw [text, need, if_pos yes]; rfl, ?_⟩⟩
  · have own (y) (hy : y ∈ x.attempts) : ∃ P', Has W i K k y.1 (pidIn K y.1) P' ∧ P'.S = P.S := by
      obtain ⟨a, ha, na⟩ := f2 y hy
      obtain ⟨z, -, P', hP', s, -⟩ := H.free a ha
      rw [na.1] at hP'
      exact ⟨P', pidIn_has T hP' ▸ hP', seats_inj W.fit (seated_has hP') p.set.1 (s.symm.trans (na.2.2.trans h1))⟩
    refine ⟨rp ▸ hP, ⟨by simpa [rl] using fits.places.1, by simpa [rl] using fits.places.2, rfl, fun v hv => ?_, a2.trans h3, h4, ready_of p h5⟩,
      rl ▸ l1, ?_, fun z hz => ?_⟩
    · obtain ⟨u, hu, e⟩ := (has_setOf' W.fit.small _ _).1 (show has (seats P.S) _ from h1 ▸ h2 _ (mem_filter.1 hv).2)
      exact (Fin.ext (Nat.succ_injective e) : v = u) ▸ hu
    · rw [rl]
      refine nd.map_on fun y hy z hz e => Prod.ext ?_ (Prod.ext_iff.1 e).2
      obtain ⟨_, a, -⟩ := own y hy; obtain ⟨_, b, -⟩ := own z hz
      rw [id_has a, id_has b, show pidIn K y.1 = pidIn K z.1 from congrArg Prod.fst e]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (rl ▸ hz)
      obtain ⟨P', a, s⟩ := own y hy
      exact ⟨P', a.1, s⟩
  refine ⟨H.signer, fun y hy => H.pools y hy, by simpa only [opened, _root_.Ogive.Keeper.listed, _root_.Ogive.Keeper.setList] using H.seen, fun y hy => H.blocks y hy,
    fun a ha => ?_, fun m hm => ?_⟩
  · obtain ⟨y, fy, ay⟩ := H.free a ((lessNamed_sub ..).subset ha)
    refine ⟨y, (if_neg fun hy => ?_).trans fy, ay⟩
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 (rl ▸ hy)
    obtain ⟨b, hb, nb⟩ := f2 z hz
    obtain ⟨u, -, P', hP', -⟩ := H.free b hb
    obtain ⟨_, hy', -, j, -⟩ := ay
    have : a.id = z := Prod.ext (by
      rw [Attempt.id, id_has hy', ← show pidIn K z.1 = y.pid from congrArg Prod.fst ez, ← nb.1, pidIn_has T hP', ← id_has hP'])
      (j.trans (congrArg Prod.snd ez).symm)
    have c1 := lessNamed_count K.free x.set x.attempts nd f2 z
    have c2 : 0 < ((lessNamed K.free x.set x.attempts).map Attempt.id).count z := List.count_pos_iff.2 (this ▸ List.mem_map_of_mem ha)
    have c3 := List.count_pos_iff.2 hz
    have c4 := (T.live z).1
    rw [live_count] at c4
    omega
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨d', L, P', e1, e2, e3, rest⟩ := H.lists m hm
    have ne : d' ≠ d := fun q => yes.2 m hm (q ▸ e2)
    refine ⟨d', L, P', e1, e2, ?_, rest⟩
    simp only [_root_.Ogive.Keeper.listed, _root_.Ogive.Keeper.setList, update_of_ne ne, e3]
  obtain rfl := List.mem_singleton.1 hm
  refine ⟨d, ⟨r.pid, mu, l, started f r.w d⟩, P, rfl, rfl,
    by simp only [_root_.Ogive.Keeper.listed, _root_.Ogive.Keeper.setList, update_self], rp ▸ ⟨hP, _, mem, named, p⟩, rfl, mu_length .., ?_, l2,
    fun a ha => (l3 a ha).trans h1, ?_⟩
  · rw [← l2.length_eq, ← List.length_map Attempt.id, f1]; exact fits.places.2
  · rcases f with _ | s
    exacts [⟨h4, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, h4, rfl, rfl, rfl, rfl⟩]
end Refine.Ogive.Play.Lists
