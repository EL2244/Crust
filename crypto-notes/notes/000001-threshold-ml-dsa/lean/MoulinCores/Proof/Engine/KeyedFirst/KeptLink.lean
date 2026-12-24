import MoulinCores.Proof.Engine.KeyedFirst.KeptFunc
import MoulinCores.Proof.Engine.Keyed.Tracks

/-! # The notes also follow the names of batches and the named streams -/
noncomputable section
namespace MoulinCores.Run.Follow
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Run.Frame Frame.Supply Enters Stack
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')

structure Linked (s : F.Front) (res : p.Party → ℕ → Option (F.setting C C').Result) (t : F.Track C C') (u : (func X.profile X.matching).σ)
    (b : p.Party → ℕ → Option (F.Order ⊕ Bytes)) : Prop extends Tied X s res t u b where
  deep : Deep X.profile u.1
  known : t.known = u.1.known
  name : ∀ n rid, t.name n = some rid → ∃ o B, s.orders[n]? = some o ∧ u.1.records rid = some B ∧ B.x = .inl o
  named : ∀ (n : ℕ) o, s.orders[n]? = some o → t.name n ≠ none
  shape : ∀ (n : ℕ) o, s.orders[n]? = some o → ∃ r, s.desk.book.requests[n]? = some r ∧ r.program = o.program ∧ r.crew = o.crew ∧ r.size = o.size
/-- Requests, names and named streams stay in the notes. -/
structure Onward (t t' : F.Track C C') : Prop where
  orders : ∀ (n : ℕ) o, t.orders[n]? = some o → t'.orders[n]? = some o
  name : ∀ n rid, t.name n = some rid → t'.name n = some rid
  known : t.known ≠ none → t'.known = t.known
variable {X} {s s' : F.Front} {res res'} {t t' t'' : F.Track C C'} {u u' : (func X.profile X.matching).σ} {b b'}
theorem Onward.refl (t : F.Track C C') : Onward t t := ⟨fun _ _ h => h, fun _ _ h => h, fun _ => rfl⟩
theorem Onward.trans (a : Onward t t') (c : Onward t' t'') : Onward t t'' :=
  ⟨fun _ _ h => c.orders _ _ (a.orders _ _ h), fun _ _ h => c.name _ _ (a.name _ _ h), fun h => (c.known (a.known h ▸ h)).trans (a.known h)⟩
theorem linked_start (hu : u ∈ (func X.profile X.matching).start.support) : Linked X {} (fun _ _ => none) {} u fun _ _ => none :=
  ⟨tied_start hu, (deep_first hu).1, (deep_first hu).2.symm, nofun, by simp, by simp⟩
theorem see_known (t : F.Track C C') (c a) : (t.see c a).known = fixing t.known c := by
  rcases c with (_ | _ | ⟨j, x, _⟩ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> try rfl
  · cases a <;> rfl
  · rcases a with _ | a
    · rfl
    · rcases x with o | x
      · simp only [Track.see]; split <;> rfl
      · rfl
  · simp only [Track.see]; split <;> rfl
theorem fixing_keeps {k : Option ((F.setting C C').Program → F.Dg → F.Streams)} (h : k ≠ none) (c) : fixing (G := F.setting C C') k c = k := by
  obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 h
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
/-- A change that keeps requests and names. -/
theorem Linked.move (h : Linked X s res t u b) (T : Tied X s' res' t' u' b') (d : Deep X.profile u'.1 ∧ Grows u.1 u'.1) (k : t'.known = u'.1.known)
    (e₁ : s'.orders = s.orders) (e₂ : s'.desk.book.requests = s.desk.book.requests) (e₃ : t'.name = t.name) : Linked X s' res' t' u' b' :=
  ⟨T, d.1, k, fun n rid z => let ⟨o, _, a, c, e⟩ := h.name n rid (e₃ ▸ z); let ⟨B', c', e', _⟩ := d.2 _ _ c; ⟨o, B', e₁ ▸ a, c', e'.trans e⟩,
    e₁ ▸ e₃ ▸ h.named, e₁ ▸ e₂ ▸ h.shape⟩
theorem Linked.same (h : Linked X s res t u b) (e₁ : s'.orders = s.orders) (e₂ : s'.salts = s.salts) (e₃ : s'.runs = s.runs) (e₄ : s'.batch = s.batch)
    (e₅ : s'.desk.book.requests = s.desk.book.requests) : Linked X s' res t u b :=
  h.move (h.toTied.same e₁ e₂ e₃ e₄ e₅) ⟨h.deep, .refl _⟩ h.known e₁ e₅ rfl
theorem Linked.called (h : Linked X s res t u b) {c r} (hr : r ∈ ((func X.profile X.matching).answer c u).support) {c' a} (T : Tied X s' res (t.see c' a) r.2 b')
    (ec : fixing t.known c' = fixing t.known c) (e₁ : s'.orders = s.orders) (e₂ : s'.desk.book.requests = s.desk.book.requests) (e₃ : (t.see c' a).name = t.name) :
    Linked X s' res (t.see c' a) r.2 b' :=
  h.move T (h.deep.step hr).1 (by rw [see_known, ec, (h.deep.step hr).2, h.known]) e₁ e₂ e₃
theorem onward_plain {c} (hc : Plain c) (t : F.Track C C') (a) : Onward t (t.see c a) :=
  have k := (see_plain hc t a).1
  ⟨fun _ _ z => by rwa [show (t.see c a).orders = t.orders from congrArg (·.orders) k.front], fun _ _ z => k.name ▸ z,
    fun z => by rw [see_known, fixing_keeps z]⟩
theorem Linked.plain (h : Linked X s res t u b) {c r} (hc : Plain c) (hr : r ∈ ((func X.profile X.matching).answer c u).support) :
    Linked X s res (t.see c r.1) r.2 b := h.called hr (h.toTied.plain hc hr) rfl rfl rfl (see_plain hc t _).1.name
theorem Linked.entered (h : Linked X s res t u b) {c r} (hc : Plain c) (hr : r ∈ (entered X c u).support) : Linked X s res (t.see c r.1) r.2 b := by
  by_cases e : ∃ j n e o, c = .inr (.enter j n e o)
  · obtain ⟨j, n, e, o, rfl⟩ := e
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hx hr
    exact (h.plain (c := .inl (.give j n fun _ => ())) trivial hx).plain hc hr
  · exact h.plain hc (entered_call (fun j n x o z => e ⟨j, n, x, o, z⟩) u ▸ hr)
theorem Linked.draw (h : Linked X s res t u b) {j r} (hr : r ∈ (Follow.entered X (.inl (.draw j)) u).support) :
    Linked X (if Option.isSome r.1 then { s with salts := update s.salts j (s.salts j + 1) } else s) res (t.see (.inl (.draw j)) r.1) r.2 b := by
  have k := h.toTied.draw hr
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  obtain ⟨_ | a, u'⟩ := r <;> exact h.called hr k rfl rfl rfl rfl
theorem Linked.refused (h : Linked X s res t u b) {j x v u'} (hr : (none, u') ∈ (Follow.entered X (.inl (.start j x v)) u).support) : Linked X s res t u' b := by
  have k := h.toTied.refused hr
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  exact h.called hr (c' := .inl (.start j x v)) (a := none) k rfl rfl rfl rfl
theorem Linked.helps (h : Linked X s res t u b) {j x v v' y u'} (hr : (some y, u') ∈ (Follow.entered X (.inl (.start j x v)) u).support)
    (hj : ∀ o, x = .inl o → j ∉ p.signers o.crew) :
    Linked X s res (t.see (.inl (.start j x v')) (some y)) u' (put (G := F.setting C C') b j y.2 (some x)) ∧ y.2 = s.salts j ∧ b j y.2 = none ∧
      Onward t (t.see (.inl (.start j x v')) (some y)) := by
  have k := h.toTied.helps (v' := v') hr hj
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  have : t.see (.inl (.start j x v')) (some y) = { t with «open» := insert (j, y.2) t.open } := by
    rcases x with o | x
    exacts [if_neg (hj o rfl), rfl]
  exact ⟨h.called hr k.1 rfl rfl rfl (by rw [this]), k.2.1, k.2.2, by rw [this]; exact ⟨fun _ _ z => z, fun _ _ z => z, fun _ => rfl⟩⟩
theorem list_cases {s : F.Front} {o x : F.Order} {n : ℕ} (e : (s.list o).orders[n]? = some x) : s.orders[n]? = some x ∨ o ∉ s.orders ∧ n = s.number o ∧ x = o := by
  unfold Front.list at e
  by_cases z : o ∈ s.orders
  · rw [if_pos z] at e; exact .inl e
  rw [if_neg z] at e
  by_cases l : n < s.orders.length
  · exact .inl ((List.getElem?_append_left l).symm.trans e)
  · have l' := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : n = s.orders.length := by simp at l'; omega
    exact .inr ⟨z, (List.idxOf_eq_length z).symm, by simpa using e.symm⟩
theorem Linked.join (h : Linked X s res t u b) {N : Counts} {j o v v' y u'} (hr : (some y, u') ∈ (Follow.entered X (.inl (.start j (.inl o) v)) u).support)
    (hj : j ∈ p.signers o.crew) (e : s.join N C j o = some s') :
    Linked X s' res (t.see (.inl (.start j (.inl o) v')) (some y)) u' (put (G := F.setting C C') b j y.2 (some (.inl o))) ∧ y.2 = s.salts j ∧ b j y.2 = none ∧
      Onward t (t.see (.inl (.start j (.inl o) v')) (some y)) := by
  have k := h.toTied.join (v' := v') hr hj e
  rw [entered_call (by rintro _ _ _ _ ⟨⟩)] at hr
  obtain ⟨salt, fresh⟩ := start_eq h.sound hr rfl
  obtain ⟨d, kn, rec⟩ := deep_start h.deep hr
  obtain ⟨B, hB, hx⟩ := rec y rfl
  obtain ⟨e₁, -, -, -, e₅⟩ := join_eq e
  have num : t.number o = s.number o := by simp only [Front.number, h.orders]
  have nm : (t.see (.inl (.start j (.inl o) v')) (some y)).name = update t.name (s.number o) (some y.1) := by simp only [Track.see, if_pos hj, num]
  have at' := (list_orders s o).1
  refine ⟨⟨k, d.1, (see_known ..).trans (h.known.trans kn.symm), fun n rid z => ?_, fun n x z => ?_, fun n x z => ?_⟩, salt.trans (congrFun h.salts j), fresh,
    fun n x z => k.orders ▸ e₁ ▸ (list_orders s o).2 n x (h.orders ▸ z), fun n rid z => ?_, fun _ => see_known ..⟩
  · rw [nm] at z
    by_cases w : n = s.number o
    · subst w; cases (update_self ..).symm.trans z; exact ⟨o, B, e₁ ▸ at', hB, hx⟩
    · obtain ⟨x, B₀, a, c, g⟩ := h.name n rid ((update_of_ne w ..).symm.trans z)
      obtain ⟨B', c', g', -⟩ := d.2 _ _ c
      exact ⟨x, B', e₁ ▸ (list_orders s o).2 _ _ a, c', g'.trans g⟩
  · rw [nm]
    by_cases w : n = s.number o
    · simp [w]
    · rw [update_of_ne w]; exact h.named n x ((list_cases (e₁ ▸ z)).resolve_right fun y => w y.2.1)
  · rw [e₅]
    rcases list_cases (e₁ ▸ z) with z | ⟨a, rfl, rfl⟩
    · obtain ⟨r, a, c⟩ := h.shape n x z
      refine ⟨r, ?_, c⟩
      unfold Front.list; split
      exacts [a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a]
    · exact ⟨s.request x, by simp [Front.list, a, Front.book, Front.number, ← h.length], rfl, rfl, rfl⟩
  · rw [nm]
    by_cases w : n = s.number o
    · subst w
      obtain ⟨x, B₀, a, c, g⟩ := h.name _ rid z
      obtain ⟨B', c', g', -⟩ := d.2 _ _ c
      cases at'.symm.trans ((list_orders s o).2 _ _ a)
      have := (k.sound.name _ _ c').symm.trans ((g'.trans (g.trans hx.symm)) ▸ k.sound.name _ _ hB)
      rw [update_self, this]
    · rw [update_of_ne w, z]
theorem Linked.take (h : Linked X s res t u b) {j m n o out} (hs : u.1.stand j m = .passed out) (hb : b j m = some (.inl o)) (ho : s.orders[n]? = some o) :
    Linked X s (update res j (update (res j) n (some out))) (t.take j m n) u b := h.move (h.toTied.take hs hb ho) ⟨h.deep, .refl _⟩ h.known rfl rfl rfl
theorem pass_keeps (t : F.Track C C') (j m) : (t.pass j m).name = t.name ∧ (t.pass j m).known = t.known ∧ (t.pass j m).orders = t.orders := by
  unfold Track.pass; split <;> exact ⟨rfl, rfl, rfl⟩
theorem Linked.pass (h : Linked X s res t u b) {j m n r out} (hs : u.1.stand j m = .passed out) (hm : s.runs j m = some n) :
    Linked X (s.pass j n r out.digest) (update res j (update (res j) n (some out))) (t.pass j m) u b :=
  h.move (h.toTied.pass hs hm) ⟨h.deep, .refl _⟩ ((pass_keeps t j m).2.1.trans h.known) rfl rfl (pass_keeps t j m).1
/-- **Code with no call of an honest party keeps the link.** -/
theorem Linked.tracked {α : Type} {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (h : Linked X s res t u b) :
    ∀ r ∈ (lawWith (Follow.entered X) (tracked x t) u).support, Linked X s res r.1.2 r.2 b ∧ Onward t r.1.2 := by
  induction x generalizing t u with
  | ret a => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨h, .refl _⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih a (hx a) h r hr
  | ask c k ih =>
    intro r hr
    rw [Follow.tracked, ask_eq, serve_seq, serve_call] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    have plain : Plain c := by rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | trivial | exact absurd hx.1 (Nat.not_succ_le_zero 0)
    have : Linked X s res (t.see c z.1) z.2 b := by
      by_cases g : ∃ i n y, c = .inl (.give i n y)
      · obtain ⟨i, n, y, rfl⟩ := g
        cases mem_lawWith_pure.1 hz
        exact h
      · rw [drop_quiet fun i n y e => g ⟨i, n, y, e⟩, lawWith_call] at hz
        exact h.entered plain hz
    obtain ⟨a, c'⟩ := ih z.1 (by simpa using hx.2 z.1) this r hr
    exact ⟨a, (onward_plain plain t _).trans c'⟩

/-! ## What the link gives -/
theorem Linked.record (h : Linked X s res t u b) {n : ℕ} {o} (e : s.orders[n]? = some o) : ∃ rid B, t.name n = some rid ∧ u.1.records rid = some B ∧
    B.x = .inl o ∧ B.req.prog = o.program' (X.layout o) ∧ o.size ≤ F.most ∧ t.known ≠ none := by
  obtain ⟨rid, a⟩ := Option.ne_none_iff_exists'.1 (h.named n o e)
  obtain ⟨o', B, c, d, g⟩ := h.name n rid a
  cases e.symm.trans c
  have k := h.deep.req _ _ d
  rw [g] at k
  have k₁ : (if o.size ≤ F.most then some (o.request (X.layout o)) else none) = some B.req := k.1
  split_ifs at k₁ with z
  exact ⟨rid, B, a, d, g, by rw [← Option.some.inj k₁]; rfl, z, h.known ▸ k.2⟩
theorem Linked.names (h : Linked X s res t u b) {n n' rid} (e : t.name n = some rid) (e' : t.name n' = some rid) : n = n' := by
  obtain ⟨o, B, a, c, g⟩ := h.name n rid e
  obtain ⟨o', B', a', c', g'⟩ := h.name n' rid e'
  cases c.symm.trans c'
  cases g.symm.trans g'
  obtain ⟨l, a⟩ := List.getElem?_eq_some_iff.1 a
  obtain ⟨l', a'⟩ := List.getElem?_eq_some_iff.1 a'
  exact (List.Nodup.getElem_inj_iff h.nodup).1 (a.trans a'.symm)
/-- What a party finds after the pass of a run on the request of batch `n`. -/
theorem Linked.peeks (h : Linked X s res t u b) {j m} {n : ℕ} {o out} (hs : u.1.stand j m = .passed out) (hb : b j m = some (.inl o)) (ho : s.orders[n]? = some o) :
    ∃ rid k B, t.name n = some rid ∧ t.known = some k ∧ u.1.known = some k ∧ u.1.went j m = some (o.program' (X.layout o), rid) ∧
      u.1.records rid = some B ∧ B.first.isSome := by
  obtain ⟨rid, B, a, c, g, prog, -, kn⟩ := h.record ho
  obtain ⟨k, kn⟩ := Option.ne_none_iff_exists'.1 kn
  obtain ⟨rid', B', y, c', went, first⟩ := h.deep.passed j m out hs
  obtain ⟨-, x, e, r₀, B₀, y₀, c₀, g₀, f₀⟩ := h.sound.passed j m out hs
  cases hb.symm.trans e
  obtain rfl := h.sound.one _ _ _ _ _ _ _ c' c₀ first f₀
  cases c'.symm.trans c₀
  obtain rfl : rid = rid' := Option.some.inj ((h.sound.name _ _ c).symm.trans ((g.trans g₀.symm) ▸ h.sound.name _ _ c'))
  cases c.symm.trans c'
  exact ⟨rid, k, B, a, kn, h.known ▸ kn, prog ▸ went, c, by rw [first]; rfl⟩

end MoulinCores.Run.Follow
