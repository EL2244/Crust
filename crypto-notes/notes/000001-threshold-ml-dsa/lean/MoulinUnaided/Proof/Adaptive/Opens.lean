import MoulinUnaided.Proof.Adaptive.Board
/-! # The pass of a check, and what it opens -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' c' : Board} {s : Pair} {σ' : CS} {n : Memo}

theorem KNotes.board {p' : Core.Public} {sid h : ℕ} {H : Finset ℕ} {gen tot w M st} (N : KNotes g b' n p' sid h H gen tot w M st)
    (h1 : c'.sent = b'.sent) (h2 : c'.counted = b'.counted) (h3 : c'.passed = b'.passed)
    (h4 : ∀ i p, p.isCheck → p.name = (true, sid) → c'.tally i p = b'.tally i p) : KNotes g c' n p' sid h H gen tot w M st := by
  refine ⟨N.first, N.stage, N.start, fun y hy => ?_, h3 ▸ N.passed, fun y hy => ?_⟩
  · obtain ⟨r, rfl, a1, a2, a3⟩ := N.seed y hy
    exact ⟨r, rfl, h1 ▸ a1, a2, fun i hi => by rw [h2, h4 i _ rfl rfl]; exact a3 i hi⟩
  · obtain ⟨r, ws, A, X, bits, t, rfl, a1, a2, a3⟩ := N.last y hy
    exact ⟨r, ws, A, X, bits, t, rfl, h1 ▸ a1, a2, fun i hi => by rw [h2, h4 i _ rfl rfl]; exact a3 i hi⟩
theorem Notes.board {p' : Core.Public} {sid old h : ℕ} {H : Finset ℕ} {k pub cv} (N : Notes b' n p' sid old h H k pub cv)
    (h1 : c'.sent = b'.sent) (h2 : c'.counted = b'.counted) (h3 : c'.passed = b'.passed)
    (h4 : ∀ i D dw, c'.tally i (.check sid D dw) = b'.tally i (.check sid D dw)) : Notes c' n p' sid old h H k pub cv := by
  obtain ⟨st, a1, a2, a3, a4⟩ := N.stage
  exact ⟨N.first, ⟨st, a1, a2, by simpa only [h1, h2, h4] using a3, h3 ▸ a4⟩, N.fresh, h1 ▸ N.got, N.down⟩
theorem batch_check (x : Session) (ps ps' : Finset ℕ) (y y' : Point) (j sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp) :
    x.message ps y j (.check sid D dw) = x.message ps' y' j (.check sid D dw) := rfl
/-- The two boards hold the same shares for the key session `t`. -/
def SameShares (c' b' : Board) (t : ℕ) : Prop := c'.keyed t = none ∧ b'.keyed t = none ∨
  ∃ x x', c'.keyed t = some x ∧ b'.keyed t = some x' ∧ x.old = x'.old ∧ x.share = x'.share ∧ x.rest = x'.rest
theorem SameShares.of_eq {t : ℕ} (e : c'.keyed t = b'.keyed t) : SameShares c' b' t := by
  cases e' : b'.keyed t with
  | none => exact .inl ⟨e.trans e', e'⟩
  | some x => exact .inr ⟨x, x, e.trans e', e', rfl, rfl, rfl⟩
/-- What a party counts reads the shares of its session alone. -/
theorem tally_keyed {i t : ℕ} {p : Place} (hp : p.isCheck) (en : p.name = (true, t)) (h2 : c'.counted = b'.counted)
    (h : SameShares c' b' t) : c'.tally i p = b'.tally i p := by
  have this (j : ℕ) : c'.message j p = b'.message j p := by
    unfold Board.message
    rw [en]
    rcases h with ⟨e, e'⟩ | ⟨x, x', e, e', h1, h3, -⟩
    · simp only [e, e', Option.elim]
    · simp only [e, e', Option.elim]; exact keyed_check hp h3 h1 _ _ _
  have v : c'.virtual p = b'.virtual p := by
    unfold Board.virtual
    rw [en]
    rcases h with ⟨e, e'⟩ | ⟨x, x', e, e', h1, -, h4⟩
    · simp only [e, e', Option.elim]
    · simp only [e, e', Option.elim, h1, h4]
  simp only [Board.tally, h2, this, v]
theorem tally_batch {i t : ℕ} {D : Auth} {dw : Slot → Fin 768 → Fp} (h2 : c'.counted = b'.counted) (h : c'.batch t = b'.batch t) :
    c'.tally i (.check t D dw) = b'.tally i (.check t D dw) := by
  simp only [Board.tally, h2, Board.message, Board.virtual, Place.name, Place.ctx, h]; rfl

/-- The lists of a key session open. -/
theorem Both.lists (B : Both Q g l rem plan bad b s b' n σ') {sid : ℕ} {x : Keyed} (e : b.keyed sid = some x)
    (new : b.listed sid = none) {ws : Weights} (hp : plan sid = some (ws, x.c.parties.filter bad)) :
    Both Q g l rem plan bad { b with listed := update b.listed sid (ws, x.c.parties.filter bad) } s
      { b' with listed := update b.listed sid (ws, x.c.parties.filter bad)
                keyed := update b'.keyed sid ((b'.keyed sid).map (·.raise bad (listing ws (Wide.cast (σ'.2.keying sid).wide)))) } n σ' := by
  obtain ⟨T, W⟩ := B
  obtain ⟨x', st, e', few, -, -, L, D, N⟩ := W.keyed_some e
  set c' : Board := { b' with listed := update b.listed sid (ws, x.c.parties.filter bad)
                              keyed := update b'.keyed sid ((b'.keyed sid).map (·.raise bad (listing ws (Wide.cast (σ'.2.keying sid).wide)))) }
  have kt (t) : SameShares c' b' t := by
    by_cases c : t = sid
    · subst c; exact .inr ⟨x'.raise bad (listing ws (Wide.cast (σ'.2.keying t).wide)), x', by simp only [c', update_self, e', Option.map_some], e', rfl, rfl, rfl⟩
    · exact .of_eq (update_of_ne c ..)
  have pt (o) : c'.point o = b'.point o := by
    funext j
    by_cases c : o = sid
    · subst c; simp only [Board.point, c', update_self, e', Option.map_some]; cases b'.kept o <;> simp [Keyed.raise]
    · simp only [Board.point, c', update_of_ne c]
  refine ⟨{ T with before := fun j p h => by have := T.before j p h; cases p <;> exact this
                   picked := fun j p h => by have := T.picked j p h; cases p <;> exact this
                   listed := fun t h => ?_ }, { W with listed := rfl, keyed := fun t => ?_, batch := fun t => ?_ }⟩
  · by_cases c : t = sid
    · simp [c, e]
    · exact T.listed t (by simpa [update_of_ne c] using h)
  · unfold KTwins
    by_cases c : t = sid
    · subst c
      simp only [e, update_self]
      rw [new, hp] at D
      exact ⟨x'.raise bad (listing ws (Wide.cast (σ'.2.keying t).wide)), st, by simp [c', e'], few, by simp, by simp [hp],
        ⟨L.old, L.S, L.c, L.share, L.rest, L.elems, L.shown, L.top⟩, by rw [hp]; exact D.raise L.c, N.board rfl rfl rfl fun i p a1 a2 => tally_keyed a1 a2 rfl (kt _)⟩
    · simp only [update_of_ne c]
      cases et : b.keyed t with
      | none => simpa only [c', update_of_ne c] using W.keyed_none et
      | some z =>
        obtain ⟨z', st, a1, a2, a3, a4, a5, a6, N⟩ := W.keyed_some et
        exact ⟨z', st, by simpa only [c', update_of_ne c] using a1, a2, a3, a4, a5, a6,
          N.board rfl rfl rfl fun i p a1 a2 => tally_keyed a1 a2 rfl (kt _)⟩
  · unfold Twins
    cases et : b.batch t with
    | none => exact W.batch_none et
    | some z =>
      obtain ⟨z', top, a1, a2, a3, a4, N⟩ := W.batch_some et
      exact ⟨z', top, a1, pt _ ▸ a2, a3, a4, N.board rfl rfl rfl fun i D dw => tally_batch rfl rfl⟩

/-- A key session keeps its key. -/
theorem Both.keeps (B : Both Q g l rem plan bad b s b' n σ') {sid : ℕ} {x : Keyed} (e : b.keyed sid = some x) (new : b.kept sid = none)
    {y : Key × Auth × Vec 5 ℤ} (hk : σ'.1.key = some y.1 ∧ σ'.1.Kept sid) :
    Both Q g l rem plan bad { b with kept := update b.kept sid y } s { b' with kept := update b.kept sid y } n σ' := by
  obtain ⟨T, W⟩ := B
  have other {o h} (z : b.hold o = some h) : o ≠ sid := by
    rintro rfl; obtain ⟨_, _, -, k, -⟩ := hold_some z; simp [new] at k
  have hd {o h} (z : b.hold o = some h) : Board.hold { b with kept := update b.kept sid y } o = some h := by
    simpa only [Board.hold, update_of_ne (other z)] using z
  have grow {t} (z : (b.kept t).isSome) : (update b.kept sid (some y) t).isSome := by
    by_cases c : t = sid
    · simp [c]
    · simpa [update_of_ne c] using z
  refine ⟨{ T with before := fun j p h => by have := T.before j p h; cases p <;> exact this
                   picked := fun j p h => ?_, keyed := fun t z h => ?_, batch := fun t z h => ?_, kept := fun t h => ?_ },
    { W with kept := rfl, key := fun o z h => ?_, keyed := fun t => ?_, batch := fun t => ?_ }⟩
  · have := T.picked j p h
    cases p with
    | two r W' p =>
      intro z hz h' hh'
      obtain ⟨h₀, hh, -⟩ := T.batch _ z hz
      cases (hd hh).symm.trans hh'
      exact this z hz _ hh
    | _ => exact this
  · obtain ⟨a1, a2, a3⟩ := T.keyed t z h
    exact ⟨a1, a2, fun o eo => let ⟨h, hh, act⟩ := a3 o eo; ⟨h, hd hh, act⟩⟩
  · obtain ⟨h, hh, r⟩ := T.batch t z h; exact ⟨h, hd hh, r⟩
  · by_cases c : t = sid
    · subst c
      refine ⟨by simp [e], ?_⟩
      cases eo : x.old with
      | none => exact ⟨t, x, e, eo, h⟩
      | some o =>
        obtain ⟨h, hh, -⟩ := (T.keyed t x e).2.2 o eo
        obtain ⟨_, _, -, k, -⟩ := hold_some hh
        obtain ⟨-, s₀, z, a1, a2, a3⟩ := T.kept o (by simp [k])
        exact ⟨s₀, z, a1, a2, grow a3⟩
    · obtain ⟨a0, s₀, z, a1, a2, a3⟩ := T.kept t (by simpa [update_of_ne c] using h)
      exact ⟨a0, s₀, z, a1, a2, grow a3⟩
  · by_cases c : o = sid
    · subst c; simp only [update_self, Option.some.injEq] at h; exact h ▸ hk
    · exact W.key o z (by simpa only [update_of_ne c] using h)
  · unfold KTwins
    cases et : b.keyed t with
    | none => exact W.keyed_none et
    | some z =>
      obtain ⟨z', st, a1, a2, a3, a4, a5, a6, N⟩ := W.keyed_some et
      exact ⟨z', st, a1, a2, a3, a4, a5, a6, N.board rfl rfl rfl fun i p a1 a2 => tally_keyed a1 a2 rfl (.of_eq rfl)⟩
  · unfold Twins
    cases et : b.batch t with
    | none => exact W.batch_none et
    | some z =>
      obtain ⟨z', top, a1, a2, a3, a4, N⟩ := W.batch_some et
      obtain ⟨h, hh, -⟩ := T.batch t z et
      have p1 : Board.point { b with kept := update b.kept sid y } z.old = b.point z.old := by
        funext j; simp only [Board.point, update_of_ne (other hh)]
      have p2 : Board.point { b' with kept := update b.kept sid y } z.old = b'.point z.old := by
        funext j; simp only [Board.point, update_of_ne (other hh), W.kept]
      exact ⟨z', top, a1, by rw [p1, p2]; exact a2, a3, a4, N.board rfl rfl rfl fun i D dw => tally_batch rfl rfl⟩

/-- A pass, if the lists that it opens are those of the plan. -/
theorem Both.pass {p' : Core.Public} {u' : Core.Secrets} (B : Both Q g l rem plan bad b s b' n (p', u')) (i : ℕ) {p : Place}
    (hp : p.isCheck) (C : b.Closed bad p) (got : n.got p.ctx ≠ none) {ws : Weights}
    (hw : ∀ r, p = .seedCheck r → ws = g (.weights (label r.sid) r.sd))
    (pl : ∀ t y, (b.pass bad i p 0 ws 0).listed t = some y → plan t = some y) :
    Both Q g l rem plan bad (b.pass bad i p 0 ws 0) s
      (b'.pass bad i p (value b bad rem u' p .masked) ws (n.second p.name.2).2) n (p', u') := by
  obtain ⟨T, W⟩ := B
  unfold Board.pass at pl ⊢
  rw [W.honest]
  by_cases hi : i ∈ b.honest bad p.name
  swap
  · rw [if_neg fun z => hi z.1, if_neg fun z => hi z.1]; exact ⟨T, W⟩
  have tl := W.tally T hp (C.2 hp i hi)
  rw [add_zero] at pl ⊢
  rw [← tl]
  by_cases ok : i ∈ b.honest bad p.name ∧ b.tally i p = 0
  swap
  · rw [if_neg ok, if_neg ok]; exact ⟨T, W⟩
  rw [if_pos ok] at pl
  rw [if_pos ok, if_pos ok]
  have hq := C.1.2 _ (surv_mem W T C.1.1)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 got
  have val : y = value b bad rem u' p := by
    cases p <;> simp [Place.isCheck] at hp
    · obtain ⟨x, ex⟩ := keyed_of C.1.1
      obtain ⟨_, _, -, -, -, -, -, -, N⟩ := W.keyed_some ex
      obtain ⟨r', er, h1, h2, -⟩ := N.seed y hy
      cases T.once _ _ (.seedCheck r') hq (W.sent ▸ h1) (by simp [Place.ctx, er])
      simp only [h2, value, Place.name, Place.ctx]; erw [ex]; simp only [Option.elim, klin, Keyed.own, add_zero]
    · obtain ⟨x, ex⟩ := keyed_of C.1.1
      obtain ⟨_, _, -, -, -, -, -, -, N⟩ := W.keyed_some ex
      obtain ⟨r', ws', A', X', bits', t', er, h1, h2, -⟩ := N.last y hy
      cases T.once _ _ (.lastCheck r' ws' A' X' bits' t') hq (W.sent ▸ h1) (by simp [Place.ctx, er])
      simp only [h2, value, Place.name, Place.ctx]; erw [ex]; simp only [Option.elim, klin, Keyed.own, add_zero]
    · obtain ⟨x, ex⟩ := batch_of C.1.1
      obtain ⟨_, _, -, -, -, -, N⟩ := W.batch_some ex
      obtain ⟨_, -, -, gt, -⟩ := N.stage
      obtain ⟨D', dw', h1, h2, -⟩ := gt y hy
      cases T.once _ _ (.check _ D' dw') hq (W.sent ▸ h1) rfl
      simp only [h2, value, Place.name, Place.ctx]; erw [ex]; simp only [Option.elim, lin, Session.own]
  have zero : b'.tally i p + y .masked = 0 := by rw [val, ← tl]; exact ok.2
  let R : Records := { b.records with passed := insert (i, p) b.passed }
  have B₁ : Both Q g l rem plan bad (b.with R) s (b'.with R) n (p', u') := ⟨T.records (R := R) rfl rfl (Set.subset_insert ..) subset_rfl
    T.counted (by rintro j q (e | e); · cases e; exact C.1.1
                  · exact T.passed j q e), W.records T (R := R) subset_rfl (fun _ _ _ => rfl) subset_rfl (by
      rintro j q (e | e) _
      · cases e; exact .inr ⟨y, hy, hq, zero⟩
      · exact .inl e)⟩
  have e' : { b' with passed := insert (i, p) b'.passed } = b'.with R := by
    simp only [R, ← W.agreed, ← W.waits, ← W.stored, ← W.sent, ← W.counted, ← W.passed, ← W.begun]
  rw [e']
  change Both Q g l rem plan bad ((b.with R).opens bad ws 0 p) s _ n _
  cases p <;> simp [Place.isCheck] at hp
  · rename_i r
    obtain ⟨x, ex⟩ := keyed_of C.1.1
    replace ex : b.keyed r.sid = some x := ex
    simp only [Board.opens, W.listed, (W.hold _).2] at pl ⊢
    split
    · rename_i new
      obtain ⟨_, st, -, -, -, -, -, -, N⟩ := B₁.2.keyed_some (show (b.with R).keyed r.sid = _ from ex)
      have sec := (N.passed i hi r rfl (Set.mem_insert ..)).2.1
      have ps : b.parties r.sid = x.c.parties := by simp [Board.parties, ex]
      have := B₁.lists (show (b.with R).keyed r.sid = _ from ex) new (ws := ws) (pl _ _ (by simp [new, Board.parties, ex]))
      convert this using 2
      · rw [ex, Option.map_some, raise_zero, ← ex]; exact update_eq_self ..
      · exact congrArg _ (congrArg _ (congrArg _ (congrArg _ ps)))
      · simp only [Place.name, Place.ctx, sec, hw r rfl]
      · exact congrArg _ (congrArg _ (congrArg _ (congrArg _ ((W.hold _).2.trans ps))))
    · exact B₁
  · rename_i r ws' A X bits t
    obtain ⟨x, ex⟩ := keyed_of C.1.1
    replace ex : b.keyed r.sid = some x := ex
    obtain ⟨x', st, ex', -, -, -, L, -, N⟩ := W.keyed_some ex
    obtain ⟨r', ws'', A', X', bits', t', er, h1, -, h3⟩ := N.last y hy
    cases T.once _ _ (.lastCheck r' ws'' A' X' bits' t') hq (W.sent ▸ h1) (by simp [Place.ctx, er])
    have fin := (h3 i hi).2 zero
    simp only [Board.opens, W.kept, ex, ex', Option.bind_some, L.old]
    split
    · rename_i new
      have same : update b.kept r.sid none = b.kept := by rw [← new]; exact update_eq_self ..
      cases eo : x.old with
      | none =>
        simp only [Option.elim]
        split
        · rename_i acc
          obtain ⟨rfl, k⟩ := fin fun _ => acc
          exact B₁.keeps (show (b.with R).keyed r.sid = _ from ex) new ⟨k (by simp [eo]), _, N.stage⟩
        · rw [same]; convert B₁ using 2; exact W.kept.symm
      | some o =>
        obtain ⟨h, hh, -⟩ := (T.keyed _ x ex).2.2 o eo
        obtain ⟨_, z, -, k, -⟩ := hold_some hh
        obtain ⟨rfl, -⟩ := fin (by simp [eo])
        simp only [Option.elim, k, Option.map_some]
        exact B₁.keeps (show (b.with R).keyed r.sid = _ from ex) new ⟨(W.key o z k).1, _, N.stage⟩
    · exact B₁
  · exact B₁
end MoulinUnaided.Adaptive
