import MoulinCores.Proof.Engine.KeyedFirst.KeptMoves

/-! # First kind on keys: passes and deposits -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot look)
open Frame.Supply (Port Post moves)
open Enters Follow
open First.Swap (hosting barePorts conv common_eq conv_port)
open First.Stack (move)
open Run.Keyed (Below)
open Run.Stack (Firm)
open SeedEngine.Keyed.Proof (Ends.map' Ends.map Ends.triv Ends.and)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'}
  (L : Later K) {B : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) {u : St Z} {f f' : Below X}
attribute [local instance] anyDraws

variable {panel L opens w ν N key}
theorem Bond.alone (h : Bond X u f) {j n} (e : u.1.helped j n ≠ none) : u.1.base.results j n = none := by
  by_contra z
  obtain ⟨o, a, c⟩ := h.helper j n e
  obtain ⟨b, k, -⟩ := h.bound
  obtain ⟨r, x, -, y, -⟩ := k.shape n o a
  exact c (y ▸ (mem_sdiff.1 (h.owned.joined j n r x (by rw [(h.passed j n).2 z]; nofun)).1).1)
theorem Bond.helping (h : Bond X u f) (j m) : u.2.2.more.helping u.2.2.toFront j m = u.1.more.helping u.1.base.toFront j m := by
  obtain ⟨b, k, -⟩ := h.bound
  simp only [More.helping, h.helps, h.taken, Frame.Front.number, show u.2.2.orders = _ from k.orders]
  congr!
theorem got_signer (s : First.Home F C C') (j n out) (s' : First.Home F C C') (e₁ : s'.base.results = update s.base.results j (update (s.base.results j) n (some out)))
    (e₂ : s'.helped = s.helped) : got s' = update (got s) j (update (got s j) n (some out)) := by
  funext l k
  rw [got, e₁, e₂]
  refine Eq.trans ?_ (put_apply (G := F.setting C C') (got s) j n (some out) l k).symm
  rw [show update s.base.results j _ l k = _ from put_apply (G := F.setting C C') s.base.results j n (some out) l k]
  split_ifs <;> rfl
theorem got_helper (s : First.Home F C C') (j n out) (s' : First.Home F C C') (e₁ : s'.base.results = s.base.results)
    (e₂ : s'.helped = update s.helped j (update (s.helped j) n (some out))) (no : s.base.results j n = none) :
    got s' = update (got s) j (update (got s j) n (some out)) := by
  funext l k
  rw [got, e₁, e₂]
  refine Eq.trans ?_ (put_apply (G := F.setting C C') (got s) j n (some out) l k).symm
  rw [show update s.helped j _ l k = _ from put_apply (G := F.setting C C') s.helped j n (some out) l k]
  split_ifs with z
  · rw [z.1, z.2, no]; rfl
  · rfl
theorem name_named (m : More F) (n x k) : (m.name n x).named k = if k = n then some ((m.named n).getD x) else m.named k := update_apply ..
theorem name_keeps (m : More F) (n x k y) (e : m.named k = some y) : (m.name n x).named k = some y := by
  rw [name_named]; split_ifs with z
  exacts [by rw [← z, e]; rfl, e]
theorem name_some (m : More F) (n x k) (e : m.named k ≠ none) : (m.name n x).named k ≠ none :=
  let ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e; by rw [name_keeps m n x k y e]; nofun
/-- What a pass gives. -/
def Took (u : St Z) (f : Below X) (j : p.Party) (m : ℕ) (r : Prop × St Z) (f' : Below X) : Prop := f' = f ∧ Bond X r.2 f ∧ Stays Z u r.2 ∧ (¬ r.1 → r.2 = u) ∧
  (r.1 → ∃ n out, batchOf u.1 j m = some n ∧ got r.2.1 = update (got u.1) j (update (got u.1 j) n (some out)) ∧ Peeks X r.2.2.2 f j m n)
theorem Bond.untaken (h : Bond X u f) (j m) : Took u f j m (False, u) f := ⟨rfl, h, (h.still h.bound).2.1, fun _ => rfl, False.elim⟩
/-- The pass of a helper. -/
theorem took_helper (h : Bond X u f) {j m n out} (e : u.1.more.helping u.1.base.toFront j m = some n) (hs : f.1.stand j m = .passed out) :
    Took u f j m (True, { u.1 with
      helped := update u.1.helped j (update (u.1.helped j) n (some out)), more := { u.1.more with taken := insert (j, n) u.1.more.taken } },
      u.2.1, collected u.2.2 j m) f := by
  obtain ⟨b, k, hb⟩ := h.bound
  obtain ⟨o, ho, z⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at z with y
  obtain rfl := Option.some.inj z
  have at' : u.1.base.orders[u.1.base.number o]? = some o := List.getElem?_idxOf y.1
  have hl (l i) : update u.1.helped j (update (u.1.helped j) (u.1.base.number o) (some out)) l i =
      if l = j ∧ i = u.1.base.number o then some out else u.1.helped l i := put_apply (G := F.setting C C') ..
  have no : u.1.base.results j (u.1.base.number o) = none := by
    by_contra z
    obtain ⟨r, x, -, c, -⟩ := k.shape _ o at'
    exact (hb j m o ho).2 (c ▸ (mem_sdiff.1 (h.owned.joined j _ r x (by rw [(h.passed j _).2 z]; nofun)).1).1)
  have g := got_helper u.1 j _ out { u.1 with
    helped := update u.1.helped j (update (u.1.helped j) (u.1.base.number o) (some out))
    more := { u.1.more with taken := insert (j, u.1.base.number o) u.1.more.taken } } rfl rfl no
  simp only [collected, h.helping, e]
  refine ⟨rfl, { h with bound := ⟨b, g ▸ k.take hs (hb j m o ho).1 at', hb⟩, taken := congrArg (insert _) h.taken, helped := fun l i => ?_, helper := fun l i z => ?_ },
    { (h.still ⟨b, k, hb⟩).2.1 with helped := fun l i x z => (hl l i).trans ((if_neg ?_).trans z) }, fun z => absurd trivial z,
    fun _ => ⟨_, out, by rw [batchOf, e]; rfl, g, ?_⟩⟩
  · refine Iff.trans Set.mem_insert_iff (Iff.trans ?_ (iff_of_eq (congrArg (· ≠ none) (hl l i).symm)))
    split_ifs with z
    exacts [by simp [z.1, z.2], by simp only [Prod.mk.injEq, z, false_or]; exact h.helped l i]
  · replace z : (if l = j ∧ i = u.1.base.number o then some out else u.1.helped l i) ≠ none := hl l i ▸ z
    split_ifs at z with y
    exacts [⟨o, y.2 ▸ at', y.1 ▸ (hb j m o ho).2⟩, h.helper l i z]
  · rintro ⟨rfl, rfl⟩
    exact y.2 ((h.helped _ _).2 (by rw [z]; nofun))
  · obtain ⟨rid, c, r, x⟩ := k.peeks hs (hb j m o ho).1 at'
    exact ⟨o, rid, c, r, k.orders ▸ at', x⟩
/-- The pass of a signer. -/
theorem took_signer (h : Bond X u f) {j m n r out} (e : u.1.more.helping u.1.base.toFront j m = none) (hm : u.1.base.runs j m = some n)
    (hr : u.1.base.desk.book.requests[n]? = some r) (hj : u.1.base.desk.book.status j n = .joined) (hs : f.1.stand j m = .passed out) :
    Took u f j m (True, { u.1 with
      base := { u.1.base with toFront := u.1.base.pass j n r out.digest, results := update u.1.base.results j (update (u.1.base.results j) n (some out)) }
      more := u.1.more.name n (u.2.2.points X n) }, u.2.1, collected u.2.2 j m) f := by
  obtain ⟨b, k, hb⟩ := h.bound
  obtain ⟨o, ho, began⟩ := k.began j m n hm
  have st (l i) : (u.1.base.pass j n r out.digest).desk.book.status l i = if l = j ∧ i = n then .passed else u.1.base.desk.book.status l i := Client.status_set ..
  have res (l i) : update u.1.base.results j (update (u.1.base.results j) n (some out)) l i = if l = j ∧ i = n then some out else u.1.base.results l i :=
    put_apply (G := F.setting C C') ..
  have batch (g i) (z : u.1.base.batch g = some i) : (u.1.base.pass j n r out.digest).batch g = some i := by
    show update u.1.base.batch _ _ g = _
    by_cases y : g = out.digest
    exacts [by rw [y, update_self, ← y, z]; rfl, (update_of_ne y ..).trans z]
  have q := pass_keeps u.2.2.toTrack j m
  have ow : Onward u.2.2.toTrack (u.2.2.pass j m) := ⟨fun _ _ z => q.2.2 ▸ z, fun _ _ z => q.1 ▸ z, fun _ => q.2.1⟩
  simp only [collected, h.helping, e]
  generalize hs' : ({ u.1 with
    base := { u.1.base with toFront := u.1.base.pass j n r out.digest, results := update u.1.base.results j (update (u.1.base.results j) n (some out)) }
    more := u.1.more.name n (u.2.2.points X n) } : First.Home F C C') = s'
  have g : got s' = _ := got_signer u.1 j n out s' (by rw [← hs']) (by rw [← hs'])
  have pool := pooled_mono (s := u.1) (s' := s') (by rewrite [← hs']; exact fun _ _ z => z) (by rw [← hs']; exact batch)
  subst hs'
  refine ⟨rfl, ⟨⟨b, g ▸ k.pass hs hm, hb⟩, h.owned.pass _ hr hj, fun l i => ?_, h.helps, h.taken, h.helped, h.helper, fun i x z => ?_, fun l i z => ?_,
    fun i x z => (h.pools i x z).mono batch (fun _ _ y => y) (name_some _ _ _), h.kits.mono (fun l a s v z => ?_) (fun _ _ y => y) pool,
    fun a l v z => let ⟨x, y, r, c, d⟩ := h.released a l v z; ⟨x, y, r, c, pool _ _ d⟩, h.firm, h.keyed⟩,
    ⟨fun l i x z => (res l i).trans ((if_neg ?_).trans z), fun _ _ _ z => z, subset_rfl, fun _ => rfl, ow.orders, ow.name, ow.known, pool, name_keeps _ _ _,
      fun _ _ z => z⟩, fun z => absurd trivial z, fun _ => ⟨n, out, by rw [batchOf, e, hm]; rfl, g, ?_⟩⟩
  · refine Iff.trans (iff_of_eq (congrArg (· = Status.passed) (st l i))) (Iff.trans ?_ (iff_of_eq (congrArg (· ≠ none) (res l i).symm)))
    split_ifs
    exacts [by simp, h.passed l i]
  · have known (i) (z : u.1.base.orders[i]? ≠ none) := (points_onward (X := X) (t' := { u.2.2 with toTrack := u.2.2.pass j m }) ow (h.knows z)).symm
    replace z := (name_named ..).symm.trans z
    split_ifs at z with y
    · subst y
      refine ⟨Eq.trans ?_ (known i (by rw [ho]; nofun)), fun z => by cases ho.symm.trans z⟩
      rcases c : u.1.more.named i with _ | x' <;> rw [c] at z <;> cases z
      exacts [rfl, (h.marked _ _ c).1]
    · exact ⟨(h.marked i x z).1.trans (known i (h.marked i x z).2), (h.marked i x z).2⟩
  · replace z := (st l i).symm.trans z
    split_ifs at z with y
    exacts [by rw [y.2, name_named, if_pos rfl]; nofun, name_some _ _ _ _ (h.named l i z)]
  · by_cases y : l = j
    · subst y
      simp only [Frame.Front.pass, Frame.Front.book, Book.pass, update_self] at z
      split_ifs at z
      exacts [by cases z; exact .inr ⟨rfl, rfl⟩, .inl z]
    · exact .inl (by simpa only [Frame.Front.pass, Frame.Front.book, Book.pass, update_of_ne y] using z)
  · rintro ⟨rfl, rfl⟩
    cases hj.symm.trans ((h.passed _ _).2 (by simp [z]))
  · obtain ⟨rid, c, r, x, y, z⟩ := k.peeks hs began ho
    exact ⟨o, rid, c, r, q.2.2 ▸ k.orders ▸ ho, q.1 ▸ x, q.2.1 ▸ y, z⟩
theorem kept_collect (h : Bond X u f) (j m) :
    Walk X (Took u f j m) (common (RB := RB) panel X L opens Z w ν N key (.inr (.inl (.collect j m fun _ => {}))) u) f := by
  have result {r} (hr : r ∈ (entered X (.inl (.result j m)) f).support) : r.2 = f ∧ ∀ out, r.1 = some out → f.1.stand j m = .passed out :=
    result_eq (entered_call (c := .inl (.result j m)) (by rintro _ _ _ _ ⟨⟩) f ▸ hr)
  have no {d : Decidable False} : Took u f j m (False, u.1, u.2.1, @ite _ False d (collected u.2.2 j m) u.2.2) f := by rw [if_neg id]; exact h.untaken j m
  simp only [common, relay, serve_map, serve_call, Functor.map_map, hosting, First.turn]
  split
  · next n e =>
    rw [map_bind]
    refine Walk.bind (walk_call (Φ := fun a f' => (a, f') ∈ (entered X _ f).support) fun _ hr => hr) ?_
    rintro (_ | out) f' hr <;> obtain ⟨rfl, hs⟩ : f' = f ∧ _ := result hr
    · exact no
    · show Took u f' j m (True, _, u.2.1, @ite _ True (propDecidable _) _ _) f'
      rw [if_pos trivial]
      exact took_helper h e (hs out rfl)
  rename_i e
  rw [common_eq, Functor.map_map, Functor.map_map]
  let more := (u.1.base.runs j m).elim u.1.more (u.1.more.name · (u.2.2.points X ((u.2.2.runs j m).getD 0)))
  refine Walk.map (walk_conv (Φ := fun (r : Prop × F.Home C C') f' => Took u f j m
    (r.1, if r.1 then { u.1 with base := r.2, more } else { u.1 with base := r.2 }, u.2.1, if r.1 then collected u.2.2 j m else u.2.2) f') ?_) fun _ _ z => z
  have no' {d d' : Decidable False} : Took u f j m (False, @ite _ False d { u.1 with more } u.1, u.2.1, @ite _ False d' (collected u.2.2 j m) u.2.2) f := by
    rw [if_neg id]; exact no
  simp only [Frame.turnWith, Frame.turn]
  split
  swap
  · exact no'
  rename_i n r z
  obtain ⟨n', hm, z⟩ := Option.bind_eq_some_iff.1 z
  obtain ⟨r', hr, z⟩ := Option.map_eq_some_iff.1 z
  cases z
  split
  swap
  · exact no'
  rename_i hj
  refine inner_bind (inner_call _) ?_
  rintro (_ | out) f' y <;> obtain ⟨rfl, hs⟩ : f' = f ∧ _ := result y
  · exact no'
  obtain ⟨b, k, -⟩ := h.bound
  show Took u f' j m (True, @ite _ True (propDecidable _) _ _, u.2.1, @ite _ True (propDecidable _) _ _) f'
  rw [if_pos trivial, if_pos trivial]
  simp only [more, show u.2.2.runs = _ from k.runs, hm]
  exact took_signer h e hm hr hj (hs out rfl)

theorem Bond.listed (h : Bond X u f) {n : ℕ} {r} (e : u.1.base.desk.book.requests[n]? = some r) : ∃ o, u.1.base.orders[n]? = some o ∧
    r.program = o.program ∧ r.crew = o.crew ∧ r.size ≤ F.most := by
  obtain ⟨b, k, -⟩ := h.bound
  obtain ⟨o, ho⟩ : ∃ o, u.1.base.orders[n]? = some o := ⟨_, List.getElem?_eq_getElem (k.length ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
  obtain ⟨r', x, a, c, d⟩ := k.shape n o ho
  cases e.symm.trans x
  obtain ⟨-, -, -, -, -, -, s, -⟩ := k.record ho
  exact ⟨o, ho, a, c, d ▸ s⟩
theorem kept_deposit (h : Bond X u f) {j y c} (d : Deposits panel C u.1.base.toFront u.1.more j y c) :
    Gives X Z u c j y ∧ Bond X (gave X Z u j y) f ∧ Stays Z u (gave X Z u j y) := by
  obtain ⟨-, -, taken, r, hr, crew, more⟩ := d
  obtain ⟨o, ho, prog, crew', size⟩ := h.listed hr
  have k := h.bound.choose_spec.1
  have some {n} (z : (j, n) ∈ u.1.more.taken) : helps u.1 j n ≠ none := by simpa [helps] using (h.helped j n).1 z
  have here : (gave X Z u j y).1.more.named y.batch ≠ none := by
    show (u.1.more.name _ _).named _ ≠ none
    rw [name_named, if_pos rfl]; nofun
  have s := (h.still h.bound).2.1
  refine ⟨?_, ⟨h.bound, h.owned, h.passed, h.helps, h.taken, h.helped, h.helper, fun i x z => ?_, fun l i z => name_some _ _ _ _ (h.named l i z),
    fun i x z => (h.pools i x z).mono (fun _ _ y => y) (fun _ _ y => y) (name_some _ _ _), h.kits, h.released, h.firm, h.keyed⟩,
    ⟨s.results, s.helped, s.keyed, s.named, s.orders, s.name, s.known, s.pooled, name_keeps _ _ _, s.requests⟩⟩
  swap
  · replace z := (name_named ..).symm.trans z
    split_ifs at z with e
    · subst e
      refine ⟨?_, fun z => by cases ho.symm.trans z⟩
      rcases c : u.1.more.named y.batch with _ | x' <;> rw [c] at z <;> cases z
      exacts [rfl, (h.marked _ _ c).1]
    · exact h.marked i x z
  have dg (n) (z : helps u.1 j n ≠ none) : u.2.2.digest j n = helps u.1 j n := by
    rw [show u.2.2.digest j n = _ from k.digest j n, got, h.alone (by simpa [helps] using z)]; rfl
  have lots : lot (desk u.2.2.toFront u.2.2.more) y = lot (desk u.1.base.toFront u.1.more) y := by
    have : poolOf u.2.2.toFront = poolOf u.1.base.toFront := by funext o; simp only [poolOf, show u.2.2.batch = _ from k.batch]
    cases y <;> simp only [lot, desk, this, show u.2.2.orders = _ from k.orders]
  have req : ∃ r, u.2.2.desk.book.requests[y.batch]? = Option.some r ∧ r.crew = c := ⟨r, k.requests ▸ hr, crew⟩
  rcases y with n | κ | n
  · exact ⟨req, lots, dg, some taken, some taken, nofun, nofun, ⟨r, hr, crew⟩, here⟩
  · exact ⟨req, lots, dg, some taken, some taken, (by rintro _ ⟨⟩; exact (Client.new_kit more).2.trans_le size), nofun, ⟨r, hr, crew⟩, here⟩
  · obtain ⟨i, r', a, b, x, y⟩ := h.pools _ o ho (prog ▸ (Client.new_nonce more.1).1)
    have e : pooled u.1 n.1 = Option.some i := by rw [pooled, show u.1.base.orders[n.1]? = _ from ho]; exact a
    have e' : (lot (desk u.1.base.toFront u.1.more) (.nonce n)).2.1 = i := by show (pooled u.1 n.1).getD _ = i; rw [e]; rfl
    exact ⟨req, lots, dg, some taken, some more.2, nofun, (by rintro _ ⟨⟩; rw [e', e]), ⟨r', e' ▸ x, y.trans (crew'.symm.trans crew)⟩, e' ▸ name_some _ _ _ _ b⟩

end MoulinCores.Run.First.Keyed
