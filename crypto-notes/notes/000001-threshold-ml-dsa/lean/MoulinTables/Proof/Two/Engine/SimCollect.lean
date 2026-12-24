import MoulinTables.Proof.Two.Engine.CollectMatch

/-! # A party takes a pass: both sides agree -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
namespace Over.Collect
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : ℕ} {key : Key}

/-- The book after `hold`. -/
def holding (C : Finset p.Party) (j : p.Party) (B : Book p) (y : Item) : Book p :=
  if j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none then
    B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B
theorem step_hold {B : Book p} (hk : B.key ≠ none) (D j y) : Book.step C D N (.hold j y) B = pure ((), holding C j B y) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, e]; rfl
theorem still_hold {B : Book p} (hk : B.key ≠ none) (D j y) : still C D N B (.hold j y) = holding C j B y := by
  rw [still, step_hold hk]; rfl
theorem holding_key (j B y) : (holding C j B y).key = B.key := by unfold holding; split_ifs <;> rfl
theorem fold_still (D j) : ∀ (l : List Item) {B : Book p}, B.key ≠ none →
    l.foldl (fun B y => still C D N B (.hold j y)) B = l.foldl (holding C j) B
  | [], _, _ => rfl
  | y :: l, _, hk => by rw [List.foldl_cons, List.foldl_cons, still_hold hk, fold_still D j l (by rwa [holding_key])]
/-- The desk after `hold`. -/
def held' (C : Finset p.Party) (j : p.Party) (named : Option Item → Named F.R) (W : Desk F.R) (y : Item) : Desk F.R :=
  (W.note named (holding C j W.book y) (.hold j y) ()).1
theorem serve_hold (named) {W : Desk F.R} (hk : W.book.key ≠ none) (V : Vault p) (j y) :
    serveWire (C := C) (C' := C') N key (ideal' (.hold j y) named) (W, V) = pure ((), held' C j named W y, V) := by
  have e : moveBy C C'.1 N key (.call (.hold j y) named) (W, V) = pure (((), none), held' C j named W y, V) := by
    rw [moveBy, if_pos (show W.Admits (.hold j y) from trivial), step_hold hk]; rfl
  rw [ideal', serveWire, serve_map, Frame.relay, serve_call]
  simp only [e]; rfl
theorem serve_all (named) (V : Vault p) (j) : ∀ (l : List Item) {W : Desk F.R}, W.book.key ≠ none →
    serveWire (C := C) (C' := C') N key (l.forM fun z => ideal' (.hold j z) named) (W, V) = pure ((), l.foldl (held' C j named) W, V)
  | [], _, _ => rfl
  | y :: l, W, hk => by
    have ih := serve_all named V j l (W := held' C j named W y) (by exact (holding_key j W.book y).trans_ne hk)
    have one := serve_hold (C := C) (C' := C') (N := N) (key := key) named hk V j y
    rw [serveWire] at one ih ⊢
    rw [List.forM, serve_seq, one, pure_bind, ih, List.foldl_cons]

variable {X : F.Rules C C'} {g : (z : Z F C C') → ZV F C C' z} {f : (F.setting C C').Func} {ρ} {c : F.Copy C C'} {V : Vault p} {j : p.Party}
  {named : Option Item → Named F.R}
/-- The memory with another book. -/
def withBook (s : F.Home) (B : Book p) : F.Home := { s with desk := { s.desk with book := B } }
/-- What is known of an item that the party may take. -/
def Ready (g : (z : Z F C C') → ZV F C C' z) (f : (F.setting C C').Func) (c : F.Copy C C') (V : Vault p) (j : p.Party) (named : Option Item → Named F.R)
    (pairs : F.Dg → Option (F.Index → Pairs F.R)) (m : Mine F.R) (made : Set Item) (z : Item) : Prop := z ∈ made ∧ Matches g m j (named (some z)) V z ∧
  ∃ rid a B d y π, Under' z rid a ∧ f.records rid = some B ∧ B.first = some (d, y) ∧ pairs rid = some π ∧
    named (some z) = naming (Frame.under c.func rid) y (π a) a z ∧ ∃ o, B.x = .inl o ∧ z ∈ o.items rid
/-- A mark stays, or an attempt with no mark now waits. -/
theorem mark_attempt (B : Book p) (z l a) : (holding C j B z).mark l (.attempt a) = B.mark l (.attempt a) ∨
    (holding C j B z).mark l (.attempt a) = some .waits := by
  unfold holding
  split_ifs with h
  · by_cases e : l = j
    · subst e
      by_cases e' : .attempt a = z
      · subst e'; right; simp [Book.setMarks]
      · left; simp [Book.setMarks, update_of_ne e']
    · left; simp [Book.setMarks, update_of_ne e]
  · exact .inl rfl
theorem mark_holding {B : Book p} {z} (hj : j ∈ p.preparers \ C) (hz : z ∈ B.made) (l y) :
    (holding C j B z).mark l y ≠ none ↔ B.mark l y ≠ none ∨ (l = j ∧ y = z) := by
  unfold holding
  split_ifs with h
  · by_cases e : l = j
    · subst e
      by_cases e' : y = z
      · subst e'; simp [Book.setMarks]
      · simp [Book.setMarks, update_of_ne e', e']
    · simp [Book.setMarks, update_of_ne e, e]
  · refine ⟨.inl, fun | .inl a => a | .inr ⟨a, b⟩ => ?_⟩
    subst a b; exact fun e => h ⟨hj, hz, e⟩
theorem desks_hold {s : F.Home} {W : Desk F.R} {z} (d : Desks g key s f c W V) (hk : s.desk.book.key ≠ none) (hk' : s.desk.book.keyed)
    (hj : j ∈ p.preparers \ C) (hn : named none = c.named) (r : Ready g f c V j named s.pairs (s.mine j) W.book.made z) :
    Desks g key (withBook s (holding C j s.desk.book z)) f c (held' C j named W z) V ∧ (held' C j named W z).book.made = W.book.made := by
  obtain ⟨made, mat, rid, a, B, dg, y, π, u, rec, fst, pr, nm, its⟩ := r
  have all : z ∈ s.desk.book.made := d.all ▸ trivial
  have marks : W.book.mark = s.desk.book.mark := congrArg (·.mark) d.book
  have same {β : Type} (k : Book p → β) (e : ∀ B f, k (B.setMarks j f) = k B) (B) : k (holding C j B z) = k B := by
    unfold holding; split_ifs; exacts [e .., rfl]
  have got : (holding C j W.book z).mark j z ≠ none := (mark_holding hj made j z).2 (.inr ⟨rfl, rfl⟩)
  have nmd (k) : (held' C j named W z).named k = if k = none ∨ k = some z then some ((W.named k).getD (named k)) else W.named k := by
    simp only [held', Desk.note, got, ne_eq, not_false_eq_true, true_and]
  have old (n) (e : W.named (some z) = some n) : n = named (some z) := by
    obtain ⟨rid', a', B', dg', y', π', u', rec', fst', pr', nm', -⟩ := d.named z n e
    obtain ⟨rfl, rfl⟩ := under_unique u u'
    obtain rfl := Option.some.inj (rec.symm.trans rec')
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (fst.symm.trans fst'))
    obtain rfl := Option.some.inj (pr.symm.trans pr')
    exact nm'.trans nm.symm
  have new : (held' C j named W z).named (some z) = some (named (some z)) := by
    rw [nmd, if_pos (.inr rfl)]
    rcases e : W.named (some z) with _ | n
    exacts [rfl, congrArg some (old n e)]
  have keep (k n) (e : W.named k = some n) : (held' C j named W z).named k = some n := by rw [nmd, e]; split_ifs <;> rfl
  have mk : (held' C j named W z).book.made = W.book.made := same (·.made) (fun _ _ => rfl) _
  refine ⟨{ book := ?_, all := (same (·.made) (fun _ _ => rfl) _).trans d.all, committed := d.committed, shifts := d.shifts, lists := ?_
            pairs := d.pairs, copy := ?_, pub := fun k e => d.pub k ((holding_key ..).symm.trans e), key := fun _ => d.key hk', keyNamed := fun n e => ?_
            named := fun x n e => ?_, held := fun l x e => ?_, taken := fun l x e => ?_, keys := fun l x e => ?_ }, mk⟩
  · show holding C j W.book z = { holding C j s.desk.book z with made := (holding C j W.book z).made }
    unfold holding
    rw [marks]
    by_cases h : s.desk.book.mark j z = none
    · rw [if_pos ⟨hj, made, h⟩, if_pos ⟨hj, all, h⟩, d.book]; rfl
    · rw [if_neg fun c => h c.2.2, if_neg fun c => h c.2.2]; exact d.book
  · intro l n o e
    obtain ⟨a₁, a₂, a₃, a₄⟩ := d.lists l n o ((congrFun (congrFun (same (·.lists) (fun _ _ => rfl) _) l) n).symm.trans e)
    exact ⟨a₁, (mark_holding hj all _ _).2 (.inl a₂), a₃, a₄⟩
  · exact ⟨d.copy.1.trans (same (·.keyed) (fun _ _ => rfl) s.desk.book).symm.to_iff, d.copy.2.trans (holding_key ..).symm⟩
  · refine ⟨(same (·.keyed) (fun _ _ => rfl) _).mpr hk', ?_⟩
    rw [nmd, if_pos (.inl rfl)] at e
    rcases w : W.named none with _ | n'
    · rw [w] at e; exact (Option.some.inj e).symm.trans hn
    · rw [w] at e; exact (Option.some.inj e).symm.trans (d.keyNamed n' w).2
  · by_cases h : x = z
    · subst h
      obtain rfl := Option.some.inj (new.symm.trans e)
      exact ⟨rid, a, B, dg, y, π, u, rec, fst, pr, nm, its⟩
    · rw [nmd, if_neg (by simpa using h)] at e; exact d.named x n e
  · refine ⟨(holding_key ..).trans_ne hk, ?_⟩
    have key : ((held' C j named W z).named none).isSome := by rw [nmd, if_pos (.inl rfl)]; rfl
    rcases (mark_holding hj all l x).1 e with h | ⟨rfl, rfl⟩
    · obtain ⟨-, a₂, -, a₄, n, a₅, a₆⟩ := d.held l x h
      exact ⟨a₂, key, mk ▸ a₄, n, keep _ n a₅, a₆⟩
    · exact ⟨hj, key, mk ▸ made, _, new, mat⟩
  · change (holding C j s.desk.book z).mark l (.attempt x) = _ ∨ ∃ n, (holding C j s.desk.book z).mark l (.attempt x) = _ at e
    rcases mark_attempt (C := C) (j := j) s.desk.book z l x with h | h <;> rw [h] at e
    · exact d.taken l x e
    · rcases e with e | ⟨_, e⟩ <;> cases e
  · obtain ⟨a₁, a₂⟩ := d.keys l x e
    obtain ⟨-, -, -, -, n, a₅, -⟩ := d.held l _ a₁
    refine ⟨(mark_holding hj all _ _).2 (.inl a₁), fun n' e' => ?_⟩
    obtain rfl := Option.some.inj ((keep _ n a₅).symm.trans e')
    exact a₂ n a₅
theorem desks_all (hj : j ∈ p.preparers \ C) (hn : named none = c.named) : ∀ (l : List Item) {s : F.Home} {W : Desk F.R},
    Desks g key s f c W V → s.desk.book.key ≠ none → s.desk.book.keyed → (∀ z ∈ l, Ready g f c V j named s.pairs (s.mine j) W.book.made z) →
    Desks g key (withBook s (l.foldl (holding C j) s.desk.book)) f c (l.foldl (held' C j named) W) V ∧
      (l.foldl (held' C j named) W).book.made = W.book.made ∧ (l.foldl (holding C j) s.desk.book).key = s.desk.book.key ∧
      ((l.foldl (holding C j) s.desk.book).keyed ↔ s.desk.book.keyed)
  | [], _, _, d, _, _, _ => ⟨d, rfl, rfl, .rfl⟩
  | z :: l, s, W, d, hk, hk', r => by
    obtain ⟨d', m⟩ := desks_hold d hk hk' hj hn (r z List.mem_cons_self)
    have k' : (holding C j s.desk.book z).keyed = s.desk.book.keyed := by unfold holding; split_ifs <;> rfl
    obtain ⟨a, b, e, e'⟩ := desks_all hj hn l d' ((holding_key ..).trans_ne hk) (k'.mpr hk') fun x hx => m ▸ r x (List.mem_cons_of_mem _ hx)
    exact ⟨a, b.trans m, e.trans (holding_key ..), e'.trans k'.to_iff⟩
end Over.Collect
open Over Over.Collect

theorem simCollect (vo : ValuesOut) : SimCollect := by
  intro p F C C' X N g key ε x G hx
  rcases x with _ | _ | _ | _ | _ | _ | ⟨j, m, π₀⟩ | _ | _ | _ | _ <;> try exact hx.elim
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have runs : c.runs = s.runs := R.runs
  have prs : c.pairs = s.pairs := R.desks.pairs
  have idle : Coupled (fun a b => a.1 = b.1 ∧ Rel X g key a.2 b.2) 1 0 (fixed g (pure ((False : Prop), s, f, ρ) : O F C C' _))
      (fixed g (pure ((False : Prop), c, W, V) : O F C C' _)) := Coupled.pure ⟨rfl, R⟩
  have st := R.twin.stand j m
  simp only [lateLeft, Over.left, turnBy, Over.right, Copy.move, runs, prs]
  rcases e : s.runs j m with _ | ⟨rid, o⟩
  · exact idle
  have res : serveRuns X (port ((F.runPorts C C').result j m)) f = port (user X.profile (.result j m) f) := by
    show serveRuns X (port (call (R := Both.Ans _) (Sum.inl (User.result (G := F.setting C C') j m)))) f = _
    rw [port, via_call]; exact serve_call ..
  have map {α β : Type} (k : α → β) (x) : serveRuns X (k <$> x) f = (fun r => (k r.1, r.2)) <$> serveRuns X x f := serve_map ..
  simp only [Option.elim_some, map, res]
  dsimp only at st
  rcases a : f.stand j m with _ | _ | _ | _ | out <;> rcases b : c.func.stand j m with _ | _ | _ | _ | out' <;> rw [a, b] at st <;>
    simp only [user, a] <;> try first | exact idle | exact st.elim
  obtain ⟨-, -, B, rec, bx, h⟩ := R.noted.runs j m rid o e
  obtain ⟨out₁, y, got, w, fst, res⟩ : ∃ out y got, f.stand j m = .passed out ∧ B.first = some (out.digest, y) ∧
      out = B.result (Frame.under f rid) () rid j out.digest got y := by
    rw [← R.sound.even B.req.prog rid]
    rcases h with h | ⟨_, h⟩ | h | h <;> first | exact h | (rw [a] at h; cases h)
  obtain rfl : out = out₁ := by rw [a] at w; injection w
  obtain ⟨touched, o', bx', -, req, -, fair, -⟩ := R.sound.request rid B rec
  obtain rfl : o = o' := Sum.inl.inj (bx.symm.trans bx')
  have deep := R.sound.first rid B _ y rec fst
  have hj : j ∈ p.preparers \ C := by
    obtain ⟨rid', B', _, _, rec', -, pv, -⟩ := R.sound.passed j m out a
    obtain ⟨-, _, -, -, -, -, -, -, q⟩ := R.sound.request rid' B' rec'
    exact mem_sdiff.2 (q j pv).symm
  have hk : s.desk.book.key ≠ none := R.noted.keyed j m (by rw [show s.runs j m = _ from e]; nofun)
  have hk' := (R.noted.key.2 hk).1
  have hy : (((c.func.records rid).bind (·.first)).map (·.2)).getD 0 = y := by
    have := R.twin.records rid
    rw [show f.records rid = _ from rec] at this
    generalize c.func.records rid = r at this
    cases this with | some q => rw [q, Option.bind_some, fst]; rfl
  have known := (R.twin.link rid touched).1
  generalize hπ : (s.pairs rid).getD π₀ = π
  have mat (a : F.Index) {z} (u : Under' z rid a) (hz : z ∈ o.items rid) :
      Matches g (learn (s.mine j) rid out π) j (naming (Frame.under c.func rid) y (π a) a z) V z := by
    obtain ⟨b, hb⟩ := mem_items.1 hz
    obtain ⟨v₁, v₃, v₄⟩ := R.secrets.values rid b touched
    rw [res]
    rcases hb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
    · obtain ⟨-, rfl⟩ := under_unique u (.inl rfl); exact matches_attempt vo G req (fair _) deep _ hb v₁ known v₄
    · obtain ⟨-, rfl⟩ := under_unique u (.inr rfl); exact matches_coin req _ hb v₃ known v₄
  have now : update s.pairs rid (some π) rid = some π := update_self ..
  have stay (r π') (q : s.pairs r = some π') : update s.pairs rid (some π) r = some π' := by
    by_cases h : r = rid
    · subst h; rw [update_self, ← hπ, q]; rfl
    · rw [update_of_ne h, q]
  let s₀ : F.Home := { s with pairs := update s.pairs rid (some π), mine := update s.mine j (learn (s.mine j) rid out π) }
  let c₀ : F.Copy C C' := { c with runs := s.runs, pairs := update s.pairs rid (some π) }
  have d₀ : Desks g key s₀ f c₀ W V := { R.desks with
    pairs := rfl
    key := fun q l => by
      by_cases h : l = j
      · subst h; simp only [s₀, update_self]; exact R.desks.key q l
      · simpa only [s₀, update_of_ne h] using R.desks.key q l
    named := fun z n q => by
      obtain ⟨rid', a', B', d', y', π', u, rec', fst', pr, rest⟩ := R.desks.named z n q
      exact ⟨rid', a', B', d', y', π', u, rec', fst', stay _ _ pr, rest⟩
    held := fun l z q => by
      obtain ⟨a₁, a₂, a₃, a₄, n, a₅, a₆⟩ := R.desks.held l z q
      refine ⟨a₁, a₂, a₃, a₄, n, a₅, ?_⟩
      by_cases h : l = j
      · subst h
        simp only [s₀, update_self]
        obtain ⟨rid', a', B', d', y', π', u, rec', fst', pr, rfl, o', bx', its⟩ := R.desks.named z n a₅
        by_cases q : rid' = rid
        · subst q
          obtain rfl := Option.some.inj (rec.symm.trans rec')
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (fst.symm.trans fst'))
          obtain rfl := Sum.inl.inj (bx.symm.trans bx')
          obtain rfl : π = π' := Option.some.inj (now.symm.trans (stay _ _ pr))
          exact mat a' u its
        · exact matches_other out u q a₆
      · simpa only [s₀, update_of_ne h] using a₆
    keys := fun l z q => by
      by_cases h : l = j
      · subst h; simp only [s₀, update_self]; exact R.desks.keys l z q
      · simpa only [s₀, update_of_ne h] using R.desks.keys l z q }
  have wk : W.book.key ≠ none := (congrArg (·.key) R.desks.book).trans_ne hk
  have mapW {α β : Type} (k : α → β) (x) : serveWire (C := C) (C' := C') N key (k <$> x) (W, V) =
      (fun r => (k r.1, r.2)) <$> serveWire N key x (W, V) := serve_map ..
  erw [hy]
  rw [mapW, serve_all _ V j _ wk, fold_still _ _ _ hk]
  have fin (named : Option Item → Named F.R) (hn : named none = c.named)
      (hs : ∀ z (ex : ∃ a, Under' z rid a), named (some z) = naming (Frame.under c.func rid) y (π ex.choose) ex.choose z) :
      Over.Rel X g key (withBook s₀ ((o.items rid).foldl (holding C j) s.desk.book), f, ρ) (c₀, (o.items rid).foldl (held' C j named) W, V) := by
    obtain ⟨d, made, k₁, k₂⟩ := desks_all (named := named) (c := c₀) hj hn (o.items rid) d₀ hk hk' fun z hz => by
      obtain ⟨a, ha⟩ := mem_items.1 hz
      have u : Under' z rid a := by rcases ha with h | h; exacts [.inl h.2, .inr h.2]
      have ex : ∃ a, Under' z rid a := ⟨a, u⟩
      refine ⟨(R.secrets.made z).2 ⟨rid, a, touched, u⟩, ?_, rid, ex.choose, B, _, y, π, ex.choose_spec, rec, fst, now, hs z ex, o, bx, hz⟩
      simp only [s₀, update_self]
      rw [hs z ex]; exact mat _ ex.choose_spec hz
    exact { R with
      runs := rfl
      noted := { R.noted with
        key := ⟨fun q => R.noted.key.1 (k₁.symm.trans q), fun _ => ⟨k₂.2 hk', (R.noted.key.2 hk).2⟩⟩
        keyed := fun l n q => k₁.trans_ne (R.noted.keyed l n q) }
      secrets := { R.secrets with made := fun z => (congrArg (z ∈ ·) made).to_iff.trans (R.secrets.made z) }
      desks := d }
  exact Coupled.pure ⟨rfl, fin _ rfl fun z ex => dif_pos ex⟩

end MoulinTables.Two.Run
