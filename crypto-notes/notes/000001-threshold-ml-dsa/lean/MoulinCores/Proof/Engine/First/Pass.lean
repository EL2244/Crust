import MoulinCores.Proof.Engine.First.Batch

/-! # Starts and passes keep the relation -/
noncomputable section
namespace MoulinCores.Run.Client
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core
open Wire.First (Named tagKey)
open First (More poolOf Pooled)
variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts}
  {X : F.Rules C C'} {key : Key} {k₀ k : p.Party → F.Weights} {m : Mem F} {c : F.Copy C C'} {w : Wire.State (R := F.rings)}
  {s : First.Copy F C C'} {g : Wire.First.State F.rings} {T T' : Tab (YV F C C')}

/-- The call is a pass that was taken. -/
def Took : (y : MoulinCores.Call p) → y.Reply → Prop | .act _ (.pass ..), some _ => True | _, _ => False
def listed (l : List (MoulinCores.Request p)) : MoulinCores.Call p → List (MoulinCores.Request p) | .propose r => l ++ [r] | _ => l
def BookStep (y : MoulinCores.Call p) (B : Book p) (r : y.Reply × Book p) : Prop := r.2.requests = listed B.requests y ∧
  (∀ j n, B.status j n = .passed → r.2.status j n = .passed) ∧ ∀ j n, r.2.status j n = .passed → B.status j n = .passed ∨ Took y r.1
/-- Requests and passes after a call before the message. -/
theorem base_book {Q : Type} {R : Q → Type} {y : MoulinCores.Call p} (hy : Early y) (B V) :
    Leaves (fun r => BookStep y B r.1) (base C N key y B V : Prog Q R _) := by
  have set {B' : Book p} {j n t} (e : B'.status = (B.setStatus j n t).status) (h : B.status j n ≠ .passed) (h' : t ≠ .passed) :
      (∀ j n, B.status j n = .passed → B'.status j n = .passed) ∧ ∀ j n, B'.status j n = .passed → B.status j n = .passed := by
    refine ⟨fun l i z => ?_, fun l i z => ?_⟩
    · rw [e, status_set, if_neg (by rintro ⟨rfl, rfl⟩; exact h z), z]
    · rw [e, status_set] at z; split_ifs at z; exacts [(h' z).elim, z]
  rcases y with _ | _ | ⟨n, y⟩ | _ | _ <;> try exact hy.elim
  · simp only [base, Book.step]; split_ifs
    exacts [⟨rfl, fun _ _ => id, fun _ _ => .inl⟩, fun _ => ⟨rfl, fun _ _ => id, fun _ _ => .inl⟩]
  · exact ⟨rfl, fun _ _ => id, fun _ _ => .inl⟩
  simp only [base, Book.step]
  split
  swap; · exact ⟨rfl, fun _ _ => id, fun _ _ => .inl⟩
  cases y <;> first | exact hy.elim | simp only [Book.act]
  all_goals split_ifs with c
  all_goals first | exact ⟨rfl, fun _ _ => id, fun _ _ => .inl⟩ | exact fun _ => ⟨rfl, fun _ _ => id, fun _ _ => .inl⟩ | skip
  · have := set (t := .joined) (B' := B.setStatus _ n .joined) rfl (by rw [c.2.1]; nofun) nofun
    exact ⟨rfl, this.1, fun j n z => .inl (this.2 j n z)⟩
  · refine ⟨rfl, fun l i z => (status_set ..).trans ?_, fun _ _ _ => .inr trivial⟩
    split_ifs; exacts [rfl, z]
  · have := set (t := .failed) (B' := B.setStatus _ n .failed) rfl (by rw [c]; nofun) nofun
    exact ⟨rfl, this.1, fun j n z => .inl (this.2 j n z)⟩
omit D in
theorem start_store (j x) : Leaves (fun r => r.2.store = c.func.store) (c.start X j x) := by
  have : Leaves (fun r => r.2.store = c.func.store) (user X.profile (.start j x 0) c.func) := by
    simp only [user]
    repeat' split
    · rfl
    · exact Stay.any _ fun _ => by change Func.store (Prod.snd (ite _ _ _)) = _; split_ifs <;> rfl
    · rfl
  refine Stay.seq (Stay.via this _) fun ⟨b, f⟩ e => Stay.any _ fun _ => ?_
  change Func.store _ = _
  rcases b with _ | ⟨_, _⟩
  · exact e
  · dsimp only; split_ifs <;> exact e
omit D in
theorem make_front (c : F.Copy C C') (o rid) : Leaves (fun c' => c'.toFront = c.toFront ∧ c'.func.store = c.func.store) (c.make o rid) := by
  simp only [Copy.make]
  split_ifs
  · split
    exacts [Stay.any _ fun _ => ⟨rfl, rfl⟩, Stay.map (Stay.all _ fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl⟩]
  · exact ⟨rfl, rfl⟩
omit D in
theorem start_front (j o) : Leaves (fun r => r.2.func.store = c.func.store ∧ (r.2.toFront = c.toFront ∨
    j ∈ p.signers o.crew ∧ c.join N C j o = some r.2.toFront)) (Copy.move N X (.start j (.inl o)) c) := by
  simp only [Copy.move]
  by_cases sg : j ∈ p.signers o.crew
  · rw [if_pos sg]
    split
    · exact ⟨rfl, .inl rfl⟩
    rename_i s' e
    refine Stay.seq (start_store j _) fun ⟨b, f⟩ r => ?_
    rcases b with _ | b
    · exact ⟨r, .inl rfl⟩
    have fin : Leaves (fun r : Option (F.Dg × ℕ) × F.Copy C C' => r.2.func.store = c.func.store ∧ (r.2.toFront = c.toFront ∨
        j ∈ p.signers o.crew ∧ c.join N C j o = some r.2.toFront)) ((some b, ·) <$> Copy.make ⟨s', f, update c.name (c.number o) (some b.1)⟩ o b.1) :=
      Stay.map (Stay.imp (make_front _ o b.1) fun _ h => ⟨h.2.trans r, .inr ⟨sg, h.1 ▸ e⟩⟩)
    dsimp only
    split_ifs
    exacts [Stay.any _ fun _ => fin, Stay.any _ fun _ => Stay.any _ fun _ => fin]
  · rw [if_neg sg]
    refine Stay.seq (start_store j _) fun ⟨b, f⟩ r => ?_
    rcases b with _ | b
    · exact ⟨r, .inl rfl⟩
    exact Stay.map (Stay.imp (make_front _ o b.1) fun _ h => ⟨h.2.trans r, .inl h.1⟩)
omit D in
theorem join_book {s s' : F.Front} {j o} (e : s.join N C j o = some s') : s.desk.book.key ≠ none ∧ s'.desk.book.key = s.desk.book.key ∧
    s'.desk.book.keyed = s.desk.book.keyed ∧ s'.desk.book.phase = s.desk.book.phase ∧
    ∀ l n, s'.desk.book.status l n = .passed → s.desk.book.status l n = .passed := by
  simp only [Front.join] at e
  split_ifs at e with z
  cases e
  have a : (s.list o).desk.book.key = s.desk.book.key ∧ (s.list o).desk.book.keyed = s.desk.book.keyed ∧
      (s.list o).desk.book.phase = s.desk.book.phase ∧ (s.list o).desk.book.status = s.desk.book.status := by
    unfold Front.list; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨r, -, -, -, -, e⟩ := local_join (s.list o) _ j z.1
  refine ⟨fun h => ?_, ?_⟩
  · have := z.1
    simp only [Front.local', Book.step, a.1, h] at this
    cases this
  · simp only [Front.book, e]
    refine ⟨a.1, a.2.1, a.2.2.1, fun l n y => ?_⟩
    rw [status_set] at y
    split_ifs at y
    exact a.2.2.2 ▸ y
variable [E : FirstDraws]
theorem agree_start (j x) : Agree panel N X key k₀ (.start j x) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  obtain rfl : s.base = c := R.base
  have rm : s.more = m.more := R.more
  simp only [act, codeE, First.Copy.move]
  split_ifs with pl
  swap; · exact R.same _
  rcases x with o | x
  swap
  · exact R.same none
  replace pl := pl o rfl
  have B := R.boards
  have req : g.desk.book.requests = s.base.desk.book.requests := B.book.symm ▸ (congrArg Book.requests fine.book :)
  have sta : g.desk.book.status = s.base.desk.book.status := B.book.symm ▸ (congrArg Book.status fine.book :)
  have len := fine.orders.2.1
  set n := s.base.number o with hn
  set n' := (poolOf s.base.toFront o).getD n with hn'
  refine agree_batch R (.start j (.inl o)) _ n' _ _
    (o := fun y => Quiet y ∨ j ∈ p.signers o.crew ∧ (y = .act n (.join j) ∨ o ∉ s.base.orders ∧ y = .propose (s.base.request o)))
    (Inv := fun u => u.2.desk.named = g.desk.named ∧ (∀ i < g.desk.book.requests.length, u.2.desk.pool i = g.desk.pool i) ∧
      g.desk.book.requests <+: u.2.desk.book.requests ∧ (∀ l i, g.desk.book.status l i = .passed → u.2.desk.book.status l i = .passed) ∧
      (o ∉ s.base.orders → n < u.2.desk.book.requests.length → u.2.desk.book.requests[n]? = some (s.base.request o) ∧ u.2.desk.pool n = n'))
    ?_ (leaves_and (start_front j o) (start_leaves X fine j o)) (fun y u a b _ i => ?_) (fun y a b u e₁ e₂ sy i => ?_)
    ⟨rfl, fun _ _ => rfl, List.prefix_rfl, fun _ _ => id, fun h lt => ?_⟩ fun a c' w' g' S S' h sy i kp td => ?_
  · simp only [Copy.move]
    by_cases sg : j ∈ p.signers o.crew
    · rw [if_pos sg]
      split
      · trivial
      refine (only_start _ _ _).bind fun ⟨b, f⟩ => ?_
      rcases b with _ | b
      · trivial
      dsimp only
      split_ifs with li
      · exact (only_ideal (by trivial) (by exact .inr ⟨sg, .inl rfl⟩) _).bind fun _ => .map _ (only_make (fun _ => Or.inl) _ _ _)
      · exact (only_ideal (by trivial) (by exact .inr ⟨sg, .inr ⟨li, rfl⟩⟩) _).bind fun _ =>
          (only_ideal (by trivial) (by exact .inr ⟨sg, .inl rfl⟩) _).bind fun _ => .map _ (only_make (fun _ => Or.inl) _ _ _)
    · rw [if_neg sg]
      refine (only_start _ _ _).bind fun ⟨b, f⟩ => ?_
      rcases b with _ | b
      exacts [trivial, .map _ (only_make (fun _ => Or.inl) _ _ _)]
  · rcases b with b | ⟨sg, rfl | ⟨-, rfl⟩⟩
    · exact quiet_admits a b _
    swap; · trivial
    intro cr e
    have inv := i
    obtain ⟨r, e, e'⟩ := Option.map_eq_some_iff.1 e
    have old {i : ℕ} {r} (z : s.base.desk.book.requests[i]? = some r) : u.2.desk.book.requests[i]? = some r := by
      obtain ⟨t, ht⟩ := inv.2.2.1
      rw [← ht, req, List.getElem?_append_left (List.getElem?_eq_some_iff.1 z).1, z]
    have both : r.program = o.program ∧ r.crew = o.crew ∧ (o.program = .nonces → u.2.desk.pool n = n') := by
      by_cases li : o ∈ s.base.orders
      · have z : s.base.orders[n]? = some o := List.getElem?_idxOf li
        obtain ⟨-, r', z₁, z₂, z₃, -⟩ := fine.named n o z
        cases e.symm.trans (old z₁)
        refine ⟨z₂, z₃, fun y => ?_⟩
        obtain ⟨n₁, -, y₁, y₂, -⟩ := B.pool n o z y
        rw [i.2.1 n (req ▸ (List.getElem?_eq_some_iff.1 z₁).1), hn', y₁]; exact y₂
      · have := i.2.2.2.2 li (List.getElem?_eq_some_iff.1 e).1
        cases e.symm.trans this.1
        exact ⟨rfl, rfl, fun _ => this.2⟩
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
    have pr : o.program = .nonces := both.1.symm.trans e₁
    obtain ⟨n₁, r₁, y₁, y₂, y₃, y₄, y₅⟩ := pl pr sg
    have : n' = n₁ := by rw [hn', y₁]; rfl
    rw [both.2.2 pr, this]
    exact ⟨by rw [Wire.First.Desk.program, old y₂, both.2.1]; simp [y₃, y₄], i.2.2.2.1 _ _ (sta ▸ y₅)⟩
  · refine leaves_imp (base_book e₁ _ _) fun r ⟨b₁, b₂, _⟩ => ?_
    have nb := (note_first u.2.desk (fun _ => {}) n' r.1.2 y r.1.1).1
    rw [← sy.book] at b₁ b₂
    simp only [bothAfter, nb]
    have plain (q : (u.2.desk.note (fun _ => {}) n' r.1.2 y r.1.1).1.named = u.2.desk.named ∧ (u.2.desk.note (fun _ => {}) n' r.1.2 y r.1.1).1.pool = u.2.desk.pool)
        (b : r.1.2.requests = u.2.desk.book.requests) := And.intro (q.1.trans i.1) (And.intro (fun x h => (congrFun q.2 x).trans (i.2.1 x h))
          (And.intro (b ▸ i.2.2.1) (And.intro (fun l x z => b₂ l x (i.2.2.2.1 l x z)) fun h lt => q.2 ▸ b ▸ i.2.2.2.2 h (b ▸ lt))))
    rcases e₂ with q | ⟨-, rfl | ⟨li, rfl⟩⟩
    · refine plain (quiet_note q _ _ _ _ _) ?_
      rcases y with _ | _ | _ | _ | _ <;> first | exact b₁ | exact q.elim
    · exact plain (by cases r.1.1 <;> exact ⟨rfl, rfl⟩) b₁
    · have le := i.2.2.1.length_le
      have eq : n = g.desk.book.requests.length := by rw [req, len, hn]; exact List.idxOf_of_notMem li
      refine ⟨i.1, fun x h => (update_of_ne (by omega) _ _).trans (i.2.1 x h), b₁ ▸ i.2.2.1.trans (List.prefix_append _ _),
        fun l x z => b₂ l x (i.2.2.2.1 l x z), fun _ _ => ?_⟩
      rw [b₁]
      by_cases lt : n < u.2.desk.book.requests.length
      · have := i.2.2.2.2 li lt
        exact ⟨(List.getElem?_append_left lt).trans this.1, (update_of_ne lt.ne _ _).trans this.2⟩
      · have : n = u.2.desk.book.requests.length := by omega
        exact ⟨by rw [this]; exact List.getElem?_concat_length .., by rw [this]; exact update_self ..⟩
  · rw [req, len, hn, Front.number, List.idxOf_of_notMem h] at lt; exact (lt_irrefl _ lt).elim
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  have hm : (if a.isSome then { m with more := m.more.start s.base.toFront j (.inl o) } else m) =
      { m with more := if a.isSome then m.more.start s.base.toFront j (.inl o) else m.more } := by split_ifs <;> rfl
  have hs : (if a.isSome then ({ s with base := c', more := s.more.start s.base.toFront j (.inl o) } : First.Copy F C C') else { s with base := c' }) =
      { s with base := c', more := if a.isSome then m.more.start s.base.toFront j (.inl o) else m.more } := by rw [← rm]; split_ifs <;> rfl
  have hk : ∃ t, (if a.isSome then m.more.start s.base.toFront j (.inl o) else m.more) = { m.more with helps := t } ∧
      ∀ l i o', t l i = some o' → m.more.helps l i = some o' ∨ On c'.func l i o' := by
    split_ifs with z
    swap; · exact ⟨_, rfl, fun _ _ _ => .inl⟩
    simp only [More.start]
    split_ifs
    · exact ⟨_, rfl, fun _ _ _ => .inl⟩
    refine ⟨_, rfl, fun l i o' e => ?_⟩
    by_cases y : l = j
    · subst y
      rw [update_self, update_apply] at e
      split_ifs at e with y
      · cases e; exact .inr (y ▸ h₄ z)
      · exact .inl e
    · rw [update_of_ne y] at e; exact .inl e
  obtain ⟨t, ht, ht'⟩ := hk
  dsimp only [Goal]
  rw [hm, hs, ht]
  refine ⟨rfl, fun f => ⟨rfl, ?_⟩⟩
  have fr : Owned C c'.toFront ∧ (c'.desk.book.key = s.base.desk.book.key ∧ (c'.desk.book.keyed ↔ s.base.desk.book.keyed)) ∧
      (s.base.desk.book.key = none → c'.salts = s.base.salts ∧ c'.orders = s.base.orders) ∧ c'.desk.book.phase = s.base.desk.book.phase ∧
      (∀ l x, c'.desk.book.status l x = .passed → s.base.desk.book.status l x = .passed) ∧
      (c'.orders = s.base.orders ∨ j ∈ p.signers o.crew ∧ o ∉ s.base.orders ∧ c'.orders = s.base.orders ++ [o]) := by
    rcases h₂ with e | ⟨sg, e⟩
    · rw [e]; exact ⟨R.own, ⟨rfl, .rfl⟩, fun _ => ⟨rfl, rfl⟩, rfl, fun _ _ => id, .inl rfl⟩
    · have b := join_book e
      refine ⟨R.own.join e, ⟨b.2.1, b.2.2.1 ▸ .rfl⟩, fun z => (b.1 z).elim, b.2.2.2.1, b.2.2.2.2, ?_⟩
      rw [(join_front e).1, Front.list]
      by_cases li : o ∈ s.base.orders
      · rw [if_pos li]; exact .inl rfl
      · rw [if_neg li]; exact .inr ⟨sg, li, rfl⟩
  refine R.grow fine rfl rfl rfl sy kp td (h₃ _ f) fr.1 fr.2.1 (fun z => ⟨(fr.2.2.1 z).1, (fr.2.2.1 z).2, h₁⟩) ⟨rfl, rfl, rfl, rfl⟩ (fun _ => id)
    (fun x o' e z => ?_) ⟨.inl (congrFun i.1 _), fun _ a b => (a b).elim⟩ (fun x => .inl ⟨rfl, congrFun i.1 _⟩)
    (fun l x e => .inl ⟨fr.2.2.2.2.1 l x e, rfl⟩) ht' (fun _ _ e => .inl ⟨e, rfl⟩) fun _ _ _ e => fr.2.2.2.1 ▸ e
  have old (y : s.base.orders[x]? = some o') := Or.inl (b := ∃ n' r, poolOf s.base.toFront o' = some n' ∧ g'.desk.pool x = n' ∧
    s.base.desk.book.requests[n']? = some r ∧ r.program = .kits ∧ r.crew = o'.crew ∧ m.more.named n' ≠ none)
    (And.intro y (i.2.1 x (by rw [req, len]; exact (List.getElem?_eq_some_iff.1 y).1)))
  rcases fr.2.2.2.2.2 with y | ⟨sg, li, y⟩
  · exact old (y ▸ e)
  by_cases lt : x < s.base.orders.length
  · exact old ((List.getElem?_append_left lt).symm.trans (y ▸ e))
  have eq : n = s.base.orders.length := List.idxOf_of_notMem li
  have xl : x < c'.orders.length := (List.getElem?_eq_some_iff.1 e).1
  have xn : x = n := by rw [y, List.length_append, List.length_singleton] at xl; omega
  rw [y, xn, eq, List.getElem?_concat_length] at e
  cases e
  obtain ⟨n₁, r₁, y₁, y₂, y₃, y₄, y₅⟩ := pl z sg
  refine .inr ⟨n₁, r₁, y₁, ?_, y₂, y₃, y₄, rm ▸ (B.passed j n₁ y₅).1⟩
  rw [xn, (i.2.2.2.2 li (by rw [sy.book, f.book, ← xn]; exact f.orders.2.1 ▸ xl)).2, hn', y₁]; rfl
omit D E in
theorem helped_eq (fine : Fine c w.1) {j i o out} (run : On c.func j i o) (e : c.func.stand j i = .passed out) (li : o ∈ c.orders) (V : Vault p) :
    Passed c (c.number o) ∧ helpedR c V j out = helperOf c V j (c.number o) o ∧
      ∀ q y, c.desk.book.requests[c.number o]? = some q → q.New (c.number o) y → y ∈ w.1.book.made := by
  obtain ⟨-, z | ⟨rid, b, e₁, e₂, z | ⟨_, z⟩ | ⟨_, y, z, e₃⟩⟩⟩ := run <;> cases e.symm.trans z
  have at' : c.orders[c.number o]? = some o := List.getElem?_idxOf li
  obtain ⟨⟨rid', b', a₁, a₂, a₃⟩, -⟩ := fine.named _ o at'
  obtain rfl := (fine.one _ _ _ _ a₂ e₁).1 (a₃.trans e₂.symm)
  have f := fine.first _ b o e₁ e₂ (by rw [e₃]; rfl)
  refine ⟨⟨o, _, b, at', a₁, e₁, e₂, by rw [e₃]; rfl, f.1, f.2.2.1, f.2.1⟩, funext fun a => ?_, f.2.2.2.2⟩
  have ex : ∃ (n : ℕ) (o : F.Order), c.orders[n]? = some o ∧ ∃ rid B y, c.name n = some rid ∧ c.func.records rid = some B ∧ B.first = some (out.digest, y) :=
    ⟨_, o, at', _, b, y, a₁, e₁, e₃⟩
  obtain ⟨d₁, r₂, b₂, y₂, d₂, d₃, d₄⟩ := ex.choose_spec.choose_spec
  obtain rfl := (fine.one _ _ _ _ d₃ e₁).2 _ _ _ d₄ e₃
  obtain ⟨⟨r₃, b₃, d₅, d₆, d₇⟩, -⟩ := fine.named _ _ d₁
  cases d₂.symm.trans d₅
  have eo : ex.choose_spec.choose = o := Sum.inl.inj (d₇.symm.trans ((congrArg Record.x (Option.some.inj (d₆.symm.trans e₁))).trans e₂))
  have en : ex.choose = c.number o := by
    rw [eo] at d₁
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 d₁).1 fine.orders.1).1 (d₁.trans at'.symm)
  rw [helpedR, dif_pos ex]
  simp only [helperOf, eo]
  rw [en]
theorem agree_collect (j i given) : Agree panel N X key k₀ (.collect j i given) := by
  rintro m ⟨⟨c, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fine
  obtain rfl : s.base = c := R.base
  have rm : s.more = m.more := R.more
  have B := R.boards
  simp only [act, codeE, First.Copy.move, ← rm]
  rcases hh : s.more.helping s.base.toFront j i with _ | n
  swap
  · obtain ⟨o, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hh
    split_ifs at h₂ with h₃
    cases h₂
    simp only [extra, core, serve_seq, serve_call, serviceT, service, extraT, extraR, up, via_pure, pure_bind]
    rcases e : s.base.func.stand j i with _ | _ | _ | _ | out <;> try exact R.same False
    obtain ⟨a₁, a₂, a₃⟩ := helped_eq fine (R.helps j i o h₁) e h₃.1 w.2.1
    refine Coupled.pure ⟨rfl, fun _ => ⟨rfl, R.grow fine rfl rfl rfl R.sync ⟨rfl, rfl, rfl, rfl, subset_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      ⟨R.left, fun _ => rfl, fun _ => rfl⟩ (.refl _) R.own ⟨rfl, .rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩) (by rw [← rm]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun _ => by rw [← rm]; exact id)
      (fun _ _ e _ => .inl ⟨e, rfl⟩) ⟨.inl rfl, fun _ a b => (a (rm ▸ b)).elim⟩ (fun _ => .inl ⟨by rw [← rm], rfl⟩) (fun _ _ e => .inl ⟨e, rfl⟩)
      (fun _ _ _ e => .inl (rm ▸ e)) (fun l x e => ?_) fun _ _ _ => id⟩⟩
    by_cases z : (l, x) = (j, s.base.number o)
    · cases z
      exact .inr ⟨a₁, o, List.getElem?_idxOf h₃.1, by rw [R.vault, ← a₂]; simp, B.book ▸ a₃⟩
    · refine .inl ⟨rm ▸ e.resolve_left z, ?_⟩
      by_cases y : l = j
      · subst y; exact (congrFun (update_self ..) x).trans (update_of_ne (fun y => z (by rw [y])) _ _)
      · exact congrFun (update_of_ne y _ _) x
  have quit (e : Copy.move N X (.collect j i) s.base = pure (False, s.base)) (f : Prop → Prop × Mem F) (hf : f False = (False, m)) :
      Coupled (Goal k₀ m) 1 0 (lawWith (ro law) ((f <$> batch (.collect j i)).serve (serviceT N X key) ((s.base, w), k)) T)
        (lawWith (ro law) (pure (False, s, g) : W F C C' _) T') := by
    rw [serve_map, serve_batch, e]
    have := R.same (β := Prop) False
    rw [← hf] at this
    exact this
  rcases hr : s.base.runs j i with _ | n
  · refine (congrArg (Coupled _ 1 0 _) ?_).mp (quit (by simp only [Copy.move, hr]; rfl) _ (by simp))
    rcases s.base.func.stand j i with _ | _ | _ | _ | _ <;> rfl
  rcases e : s.base.func.stand j i with _ | _ | _ | _ | out
  iterate 4 exact quit (by simp only [Copy.move, e]; split <;> first | rfl | contradiction) _ (by simp)
  have sta : g.desk.book.status = s.base.desk.book.status := B.book.symm ▸ (congrArg Book.status fine.book :)
  by_cases go : ∃ q, s.base.desk.book.requests[n]? = some q ∧ s.base.desk.book.status j n = .joined
  swap
  · have z : Copy.move N X (.collect j i) s.base = pure (False, s.base) := by
      simp only [Copy.move, hr, e, Option.bind_some]
      rcases hq : s.base.desk.book.requests[n]? with _ | q
      exacts [rfl, if_neg fun y => go ⟨q, hq, y⟩]
    refine (congrArg (fun x => Coupled _ 1 0 _ (lawWith (ro law) x T')) ?_).mp (quit z _ (by simp))
    dsimp only
    rw [common_eq, z]
    simp [serveE]
  obtain ⟨q, h₁, h₂⟩ := go
  have mv : Copy.move N X (.collect j i) s.base = (fun _ => (True, { s.base with toFront := s.base.toFront.pass j n q out.digest })) <$> s.base.pass j n out := by
    simp only [Copy.move, hr, e, Option.bind_some, h₁, Option.map_some, if_pos h₂]
  refine agree_batch R (.collect j i) (s.naming n given) 0 _ _ (o := fun y => Quiet y ∨ ∃ t, y = .act n (.pass j t))
    (Inv := fun u => u.2.desk.pool = g.desk.pool ∧ (u.2.desk.named = g.desk.named ∧ (u.2.desk.book.status j n = .passed → g.desk.book.status j n = .passed) ∨
      u.2.desk.named = ((g.desk.name none (s.naming n given)).name n (s.naming n given)).named))
    (P := fun r => r = (True, { s.base with toFront := s.base.toFront.pass j n q out.digest }) ∧ ∀ W', Fine r.2 W' → Stays s.base r.2)
    ?_ (leaves_and (mv ▸ Stay.map (Stay.all _ fun _ => rfl)) (move_stays X fine (by trivial))) (fun y u a b _ _ => ?_) (fun y a b u e₁ e₂ sy v => ?_)
    ⟨rfl, .inl ⟨rfl, id⟩⟩ fun a c' w' g' S S' h sy v kp td => ?_
  · rw [mv]
    refine .map _ ?_
    simp only [Copy.pass]
    split
    swap; · trivial
    split_ifs
    · exact (only_each _ fun _ => .map _ (only_ideal (by trivial) (by exact .inl trivial) _)).bind fun _ =>
        (only_ideal (by trivial) (by exact .inr ⟨_, rfl⟩) _).bind fun _ => by trivial
    · exact (only_ideal (by trivial) (by exact .inr ⟨_, rfl⟩) _).bind fun _ => by trivial
  · rcases b with b | ⟨t, rfl⟩
    exacts [quiet_admits a b _, trivial]
  · refine leaves_imp (base_book e₁ _ _) fun ⟨⟨r, Bk⟩, V'⟩ ⟨_, _, b₃⟩ => ?_
    have nb := (note_first u.2.desk (s.naming n given) 0 Bk y r).1
    rw [← sy.book] at b₃
    simp only [bothAfter, nb]
    rcases e₂ with q | ⟨t, rfl⟩
    · have := quiet_note q u.2.desk (s.naming n given) 0 Bk r
      refine ⟨this.2.trans v.1, v.2.imp (fun z => ⟨this.1.trans z.1, fun x => z.2 ((b₃ j n x).resolve_right fun k => ?_)⟩) this.1.trans⟩
      rcases y with _ | _ | ⟨_, y⟩ | _ | _ <;> first | exact k | (cases y <;> first | exact k | exact q)
    · rcases r with _ | r
      · exact ⟨v.1, v.2.imp (fun z => ⟨z.1, fun x => z.2 ((b₃ j n x).resolve_right id)⟩) id⟩
      refine ⟨v.1, .inr ?_⟩
      rcases v.2 with ⟨z, -⟩ | z <;> simp only [Wire.First.Desk.note, Wire.First.Desk.name, z]
      funext x
      rcases x with _ | x
      · simp
      · by_cases y : x = n <;> simp [y]
  obtain ⟨h, st⟩ := h
  cases h
  dsimp only [Goal]
  simp only [if_true, Option.elim_some]
  refine ⟨trivial, fun f => ⟨trivial, ?_⟩⟩
  replace st := st _ f
  have now (l x) : (s.base.toFront.pass j n q out.digest).desk.book.status l x = if l = j ∧ x = n then .passed else s.base.desk.book.status l x := status_set ..
  have nm : g'.desk.named = ((g.desk.name none (s.naming n given)).name n (s.naming n given)).named := v.2.resolve_left fun z => by
    have := z.2 (by rw [sy.book, f.book]; exact (now j n).trans (if_pos ⟨rfl, rfl⟩))
    rw [sta, h₂] at this; cases this
  have pa : Passed s.base n := by
    obtain ⟨rid, b, y, a₁, a₂, a₃⟩ := fine.run j i n out hr e
    have lt : n < s.base.orders.length := fine.orders.2.1 ▸ (List.getElem?_eq_some_iff.1 h₁).1
    obtain ⟨⟨rid', b', a₄, a₅, a₆⟩, -⟩ := fine.named n _ (List.getElem?_eq_getElem lt)
    cases a₁.symm.trans a₄
    cases a₂.symm.trans a₅
    have := fine.first _ _ _ a₂ a₆ (by rw [a₃]; rfl)
    exact ⟨_, _, _, List.getElem?_eq_getElem lt, a₁, a₂, a₆, by rw [a₃]; rfl, this.1, this.2.2.1, this.2.1⟩
  have ng := Stays.naming (s := s) (s' := ⟨{ s.base with toFront := s.base.toFront.pass j n q out.digest }, s.more.name n given,
    update s.shown j (update (s.shown j) n out.shown)⟩) st pa rfl (R.keyed' pa)
  have mine : (s.more.name n given).named n ≠ none := by simp [More.name]
  refine R.grow fine rfl rfl rfl sy kp td st (R.own.pass _ h₁ h₂) ⟨rfl, .rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩) (rm ▸ ⟨rfl, rfl, rfl, rfl⟩) (fun x z => ?_)
    (fun x _ z _ => .inl ⟨z, congrFun v.1 x⟩) ⟨?_, fun _ _ _ => by rw [nm]; simp [Wire.First.Desk.name]⟩ (fun x => ?_) (fun l x z => ?_)
    (fun _ _ _ z => .inl (rm ▸ z)) (fun _ _ z => .inl ⟨rm ▸ z, rfl⟩) fun l a u z => ?_
  · by_cases y : x = n
    · exact y ▸ mine
    · exact (update_of_ne y _ _).trans_ne (rm ▸ z)
  · rcases z : g.desk.named none with _ | h
    · exact .inr ⟨n, given, by rw [ng]; simp [nm, Wire.First.Desk.name, z], R.keyed' pa⟩
    · exact .inl (by simp [nm, Wire.First.Desk.name, z])
  · by_cases y : x = n
    swap
    · exact .inl ⟨rm ▸ update_of_ne y _ _, by simp [nm, Wire.First.Desk.name, y]⟩
    subst y
    have : g.desk.named (some x) = (s.more.named x).map (s.naming x) := (B.named x).1
    rcases z : s.more.named x with _ | h
    · exact .inr ⟨given, by simp [More.name, z], by rw [ng]; simp [nm, Wire.First.Desk.name, this, z], pa.mono st⟩
    · exact .inl ⟨by simp [More.name, z, ← rm], by simp [nm, Wire.First.Desk.name, this, z]⟩
  · rw [now] at z
    by_cases y : l = j ∧ x = n
    · obtain ⟨rfl, rfl⟩ := y
      exact .inr ⟨mine, i, out, hr, e, by simp⟩
    · refine .inl ⟨(if_neg y).symm.trans z, ?_⟩
      by_cases y' : l = j
      · subst y'; simp [update_of_ne fun x' => y ⟨rfl, x'⟩]
      · simp [update_of_ne y']
  · simp only [Front.pass, Front.book, Book.pass] at z
    by_cases y : l = j
    · subst y
      rw [update_self] at z
      split_ifs at z
      exacts [(by cases z), z]
    · rwa [update_of_ne y] at z
theorem _root_.MoulinCores.Run.firstPass : FirstPass := fun _ _ _ _ _ _ _ _ _ _ x _ _ _ _ h => by
  cases x with
  | start j x => exact agree_start j x
  | collect j n y => exact agree_collect j n y
  | _ => exact h.elim

end MoulinCores.Run.Client
