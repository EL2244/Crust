import LargeTables.Witness.Honest.After
import LargeTables.Witness.Honest.Script

/-! # A whole run beside corrupt holders

The honest coordinator runs key generation, two batches, Commit and one list. A script gives the messages of the holders in C, and the matrix. -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open LargeTables.Wire (Desk still)
open LargeTables.Wire.Calm (clerk_late)
open LargeTables.Wire.Clerk (clerk oracles)
open LargeTables.Signer.Honest (serve_late only_bind only_call only_mapM only_map only_forM)
open MoulinTables (Shares Item)
open MoulinTables.Run.Local (leaves_map leaves_ite)
open MoulinCores (Valid)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {τ : Type} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val} {k : (z : F.Table) → z.Val}
  {key : KeyOnly.Key} {ν : Shares → PMF Pair} {h h' : (z : F.setting.Call) → τ → PMF (Call.Ans _ z × τ)}

variable (C) in
/-- The calls that the script answers. -/
def Theirs : Bytes ⊕ F.Turn F.Mail → Prop
  | .inr (.draw j) | .inr (.start j _) | .inr (.collect j _) | .inr (.take j ..) => j ∈ C
  | .inr .matrix => True | .inr (.move x) => ∃ j ∈ mover x, j ∈ C | .inr (.engine z) => ∃ i ∈ target z.call, i ∈ C | _ => False
variable (C C' N key ν) in
abbrev turnOf := turn C C' N F.mailPorts none key.1.2 (fun _ => masks) (fourthList · key.1.2) ν
variable (H g k C C' N h key ν) in
/-- One move in the game with C, with no dealer. -/
def stepFor : (x : Bytes ⊕ F.Turn F.Mail) → F.Home × τ → PMF (Two (fun _ => Out) (Turn.Reply F.setting.Sent fun z => Call.Ans _ z.call) x × F.Home × τ) :=
  under h fun x s => plainOn H g k (match x with | .inl z => (·, s) <$> Frame.hashed z | .inr x => turnOf C C' N key ν x s)
theorem mem_for {x : F.Turn F.Mail} {s : F.Home} {u : τ} {r} : r ∈ (stepFor C C' N H g k key ν h (.inr x) (s, u)).support ↔
    ((r.1, r.2.1), r.2.2) ∈ (lawWith h (plainOn H g k (turnOf C C' N key ν x s)) u).support :=
  (PMF.mem_support_map_iff _ _ _).trans ⟨fun ⟨_, hz, e⟩ => e ▸ hz, fun h => ⟨_, h, rfl⟩⟩
theorem hash_for (z : Bytes) (s : F.Home × τ) : stepFor C C' N H g k key ν h (.inl z) s = .pure (H z, s) := by
  simp only [stepFor, under, plain_map, plainOn, Frame.hashed, via_call, via_map, map_pure, lawWith_pure, PMF.pure_map]
theorem split_stays (x) (s : F.Home × τ) (b : s.1.split) : ∀ y ∈ (stepFor ∅ C' N H g k key ν h x s).support, y.2.1.split := by
  intro y hy
  rcases x with z | x
  · rw [hash_for] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact b
  refine lawWith_leaves (P := fun r : _ × F.Home => r.2.split) (MoulinTables.Run.Local.leaves_via ?_ _) _ _ (mem_for.1 hy)
  have seq {α β : Type} {E : β → Prop} (y : F.Code F.setting.Call (Call.Ans _) α) {f : α → F.Code F.setting.Call (Call.Ans _) β} (h : ∀ a, Leaves E (f a)) :
    Leaves E (y >>= f) := MoulinTables.Run.Local.leaves_seq y h
  cases x with
  | key | share | matrix => exact b
  | draw l => refine leaves_map _ fun g => ?_; dsimp only; split_ifs <;> exact b
  | start l x =>
    simp only [turn]
    split
    · split_ifs
      all_goals first | exact b | exact seq _ fun _ => seq _ fun a => by show Home.split (if _ then _ else _); split_ifs <;> exact b
    · exact b
  | collect l n =>
    simp only [turn]
    cases s.1.runs l n with
    | none => exact b
    | some o => refine seq _ fun r => ?_; split; exacts [seq _ fun _ => b, seq _ fun _ => seq _ fun _ => b, b, b]
  | take l a y =>
    simp only [turn]
    split
    · exact seq _ fun _ => leaves_ite b (leaves_ite b (leaves_ite (leaves_ite (seq _ fun _ => b) b) (leaves_ite (seq _ fun _ => b) (.inl b))))
    · exact b
  | weights g | engine z => exact leaves_map _ fun _ => b
  | move x =>
    rcases x with _ | _ | _ | _ | x
    case late => cases x <;> exact leaves_map _ fun _ => b
    all_goals exact leaves_map _ fun _ => b

/-! ## Key generation and batches -/
/-- Nothing is committed, listed or signed. -/
def Early (W : Desk F.rings) : Prop := W.committed = ∅ ∧ (W.shifts = fun _ => none) ∧ W.book = { key := W.book.key, made := Set.univ, mark := W.book.mark }
/-- The memory s of the game with no corrupt holder, and the memory t of the game with C. -/
structure Both (C : Finset p.Party) (s t : F.Home) : Prop where
  own : ∀ j ∉ C, t.stage j = s.stage j ∧ t.salts j = s.salts j ∧ t.runs j = s.runs j ∧ t.desk.mine j = s.desk.mine j ∧ t.desk.book.mark j = s.desk.book.mark j
  early : Early s.desk ∧ Early t.desk
  key : (t.desk.book.key = none ∨ t.desk.book.key = s.desk.book.key) ∧ ∀ j ∉ C, ∀ kid, s.stage j = .stored kid → t.desk.book.key ≠ none
  one : ¬ t.split
variable {s t : F.Home} {j : p.Party}
theorem Both.theirs (b : Both C s t) (hj : j ∈ C) {s' : F.Home} (e : ∀ i ≠ j, s'.stage i = s.stage i ∧ s'.salts i = s.salts i ∧ s'.runs i = s.runs i ∧
    s'.desk.mine i = s.desk.mine i ∧ s'.desk.book.mark i = s.desk.book.mark i) (y : Early s'.desk) (c : ∀ x ∈ s.desk.book.key, s'.desk.book.key = some x) : Both C s' t := by
  have off (i) (hi : i ∉ C) := e i (by rintro rfl; exact hi hj)
  refine ⟨fun i hi => by have := off i hi; have := b.own i hi; simp_all only [and_self], ⟨y, b.early.2⟩, ⟨?_, fun i hi kid x => b.key.2 i hi kid ((off i hi).1 ▸ x)⟩, b.one⟩
  rcases x : t.desk.book.key with _ | v
  exacts [.inl rfl, .inr (c v ((b.key.1.resolve_left (by simp [x])).symm.trans x)).symm]
theorem Both.at (b : Both C s t) (x : F.Stage) (hx : ∀ kid, x = .stored kid → s.stage j = x) : Both C (s.at j x) (t.at j x) :=
  { b with
    own := fun i hi => ⟨by simp only [Home.at, update_apply, (b.own i hi).1], (b.own i hi).2⟩
    key := ⟨b.key.1, fun i hi kid e => by
      by_cases c : i = j
      · subst c; simp only [Home.at, update_self] at e; exact b.key.2 i hi kid ((hx kid e).trans e)
      · exact b.key.2 i hi kid (by simpa only [Home.at, update_of_ne c] using e)⟩ }
theorem Both.at_theirs (b : Both C s t) (hj : j ∈ C) (x : F.Stage) : Both C (s.at j x) t := b.theirs hj (fun i c => by simp [Home.at, c]) b.early.1 fun _ => id
theorem hold_marks (l : List Item) {B B' : Book p} : (∃ f, l.foldl (fun B y => still ∅ N B (.hold j y)) B = B.setMarks j f) ∧
    (j ∉ C → B.key ≠ none → B'.key ≠ none → B'.made = B.made → B'.mark j = B.mark j →
      ∃ f, l.foldl (fun B y => still ∅ N B (.hold j y)) B = B.setMarks j f ∧ l.foldl (fun B y => still C N B (.hold j y)) B' = B'.setMarks j f) := by
  have one (D : Finset p.Party) (B : Book p) (y) : still D N B (.hold j y) = B.setMarks j (if B.key ≠ none ∧ j ∉ D ∧ y ∈ B.made ∧ B.mark j y = none then
      update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free)) else B.mark j) := by
    cases e : B.key <;> simp only [still, Book.step, e, Book.act, Call.refuse, ne_eq, not_true, false_and, if_false, reduceCtorEq, not_false_eq_true, true_and]
    · simp only [Book.setMarks, update_eq_self]; rfl
    · show (if _ then _ else _) = _
      split_ifs; exacts [rfl, by simp only [Book.setMarks, update_eq_self]]
  have twice (B : Book p) (f f') : (B.setMarks j f).setMarks j f' = B.setMarks j f' := by simp only [Book.setMarks, update_idem]
  induction l generalizing B B' with
  | nil => exact ⟨⟨B.mark j, by simp [Book.setMarks]⟩, fun _ _ _ _ e => ⟨B.mark j, by simp [Book.setMarks], by simp [Book.setMarks, ← e]⟩⟩
  | cons y l ih =>
    simp only [List.foldl_cons, one]
    refine ⟨(ih (B := B.setMarks j _) (B' := B')).1.imp fun f e => by simpa only [one, twice] using e, fun hj a b c d => ?_⟩
    refine ((ih (B := B.setMarks j _) (B' := B'.setMarks j _)).2 hj a b c ?_).imp fun f e => by simpa only [one, twice] using e
    simp only [Book.setMarks, update_self, a, b, c, d, hj, notMem_empty, ne_eq, not_false_eq_true]
theorem early_marks {W : Desk F.rings} (e : Early W) (f m) : Early (F := F) { W with book := W.book.setMarks j f, mine := m } :=
  ⟨e.1, e.2.1, by rw [e.2.2]; rfl⟩
variable (flat : ∀ l i j y, k (.mac l i j y) = 0)
include flat
theorem list_flat (D : Finset p.Party) (s : F.Home) (j l a b y) : plainOn H g k (s.list D j l a b y : F.Code F.setting.Call (Call.Ans _) _) =
    pure (some (y, 0), s.at j (.listed l a b y)) := by
  have := plain_tags (H := H) (g := g) (k := k) (Q := F.setting.Call) (A := Call.Ans _) (fun i => i ∈ Dᶜ.erase j) (fun i => .mac l j i y) fun _ => id
  simp only [id_map, flat, id, ite_self] at this
  rw [Home.list, plain_bind, this]; rfl
variable (k N) in
/-- The reply and the memory after the result r of a run on the request o. -/
def gathered (D : Finset p.Party) (s : F.Home) (j : p.Party) (n : ℕ) (o : F.Order) (r : Option (F.Dg × F.setting.Outs)) : Option F.Sent × F.Home := match r, o, s.stage j with
  | some r, .first, .joined => (some (firstList r.2, 0), s.at j (.listed { number := 1, first := r.1 } r.2 (fun _ _ => none) (firstList r.2)))
  | some r, .second .., .second l o₁ => let y := secondList o₁ r.2 (k (.weights r.1)); (some (y, 0), s.at j (.listed { l with number := 2, second := some r.1 } o₁ r.2 y))
  | some r, _, .stored _ => (none, { s with
      runs := put (G := F.setting) s.runs j n none
      desk := { s.desk with
        book := (o.items r.1).foldl (fun B y => still D N B (.hold j y)) s.desk.book
        mine := update s.desk.mine j (learn (s.desk.mine j) r.1 r.2 o) } })
  | _, _, _ => (none, s)
theorem collect_law (D : Finset p.Party) (s : F.Home) (j n) : plainOn H g k (turnOf D C' N key ν (.collect j n) s) =
    (s.runs j n).elim (pure (none, s) : Prog _ (Call.Ans _) _) fun o => gathered N k D s j n o <$> (call (Call.result (G := F.setting) j n) : Prog _ (Call.Ans _) _) := by
  simp only [turn]
  cases s.runs j n with
  | none => rfl
  | some o =>
    simp only [Option.elim_some, plain_bind, plain_port, map_eq_pure_bind]
    refine congrArg _ (funext fun r => ?_)
    unfold gathered
    rcases r with _ | r <;> cases o <;> cases s.stage j <;> first | rfl | exact list_flat flat .. | (rw [plain_bind, plain_look]; exact list_flat flat ..)
variable (key) in
/-- The same after the reply to a list. -/
def answered' (s : F.Home) (j : p.Party) (sum : F.Mac) (y : p.Party → F.Entries) : Option F.Sent × F.Home := match s.stage j with
  | .listed l o₁ o₂ own => let v := fun a => Entries.at y (.inr a); let l' := { l with number := l.number + 1, shown := l.shown ++ [v] }
    if Entries.at y (.inl j) ≠ own ∨ sum ≠ 0 then (none, s.at j .stopped)
    else if l.number = 1 then (none, s.at j (if ∃ i, (opened v).number i = 2 ^ 64 - 1 then .stopped else .opened l' o₁ (opened v)))
    else if l.number = 2 then (if Frame.Passes v (opened (l.shown.headD v)) then (some (thirdList o₁, 0), Home.at { s with seeded := True } j (.listed l' o₁ o₂ (thirdList o₁)))
      else (none, s.at j .stopped))
    else if l.number = 3 then (some (fourthList o₂ key.1.2 j, 0), s.at j (.listed l' o₁ o₂ (fourthList o₂ key.1.2 j)))
    else let x : Public := ((seedOf (l.shown.getLastD v), key.1.2), imageOf v); (none, { s.at j (.stored (some l.first)) with
      split := s.split ∨ ∃ k' ∈ s.desk.book.key, k' ≠ x
      desk := { s.desk with
        book := { s.desk.book with key := some (s.desk.book.key.getD x) }
        mine := update s.desk.mine j { s.desk.mine j with key := keyOf o₁ o₂ } } })
  | _ => (none, s)
theorem take_law (D : Finset p.Party) (s : F.Home) (j sum y) : plainOn H g k (turnOf D C' N key ν (.take j sum y) s) = pure (answered' key s j sum y) := by
  simp only [turn, answered']
  cases s.stage j
  case listed l o₁ o₂ own =>
    have := plain_tags (H := H) (g := g) (k := k) (Q := F.setting.Call) (A := Call.Ans _) (fun i => i ∈ Dᶜ.erase j) (fun i => .mac l i j (Entries.at y (.inl i))) fun _ => id
    simp only [id_map, flat, id, ite_self] at this
    simp only [plain_bind, this, pure_bind, sum_const_zero]
    split_ifs <;> first | rfl | exact list_flat flat ..
  all_goals rfl
/-- The calls of key generation and of batches. -/
def Opening : Bytes ⊕ F.Turn F.Mail → Prop
  | .inl _ | .inr (.draw _) | .inr (.start ..) | .inr (.collect ..) | .inr (.take ..) | .inr .matrix => True
  | .inr (.engine z) => ∀ k, z.call = .fix k → k = fun _ => ⟨0, 0, 0, 0, 0, 0⟩ | _ => False
theorem opening_lifts {Rel : τ → τ → Prop} (twin : ∀ c a b, (∀ k, c = .fix k → k = fun _ => ⟨0, 0, 0, 0, 0, 0⟩) → Rel a b → ∀ y ∈ (h c a).support,
      (∃ i ∈ target c, i ∈ C) ∧ Rel y.2 b ∨ ¬ (∃ i ∈ target c, i ∈ C) ∧ ∃ b', (y.1, b') ∈ (h' c b).support ∧ Rel y.2 b')
    {x} (hx : Opening x) {u v : τ} (b : Both C s t) (r : Rel u v) : ∀ y ∈ (stepFor ∅ C' N H g k key ν h x (s, u)).support, y.2.1.split ∨
      Theirs C x ∧ Both C y.2.1 t ∧ Rel y.2.2 v ∨ ¬ Theirs C x ∧ ∃ w, (y.1, w) ∈ (stepFor C C' N H g k key ν h' x (t, v)).support ∧ Both C y.2.1 w.1 ∧ Rel y.2.2 w.2 := by
  intro y hy
  have port' {c : F.setting.Call} {j} (e : target c = some j) (no : ∀ k, c ≠ .fix k) {a} (ha : a ∈ (lawWith h (call c) u).support) :
      (j ∈ C → Rel a.2 v) ∧ (j ∉ C → ∃ v', (a.1, v') ∈ (lawWith h' (call c) v).support ∧ Rel a.2 v') := by
    rw [lawWith_call] at ha ⊢
    rcases twin c u v (fun k e => (no k e).elim) r a ha with ⟨⟨i, x, y⟩, z⟩ | ⟨x, z⟩
    exacts [⟨fun _ => z, fun n => (n (Option.some.inj (e.symm.trans x) ▸ y)).elim⟩, ⟨fun n => (x ⟨j, e, n⟩).elim, fun _ => z⟩]
  rcases x with z | x
  · rw [hash_for] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact .inr (.inr ⟨id, (t, v), by rw [hash_for]; exact (PMF.mem_support_pure_iff ..).2 rfl, b, r⟩)
  obtain ⟨y, s', u'⟩ := y
  replace hy := mem_for.1 hy
  cases x <;> try exact hx.elim
  case matrix =>
    obtain ⟨⟨-, rfl⟩, rfl⟩ : (_ ∧ s' = s) ∧ u' = u := by simpa only [Prod.mk.injEq] using mem_lawWith_pure.1 hy
    exact .inr (.inl ⟨trivial, b, r⟩)
  case engine z =>
    simp only [turn, plain_map, plain_port] at hy
    obtain ⟨a, ha, e⟩ := mem_lawWith_map.1 hy
    cases e
    erw [lawWith_call] at ha
    refine .inr ((twin _ u v hx r a ha).imp (fun x => ⟨x.1, b, x.2⟩) fun ⟨n, v', x, y⟩ => ⟨n, (t, v'), mem_for.2 ?_, b, y⟩)
    simp only [turn, plain_map, plain_port]
    exact mem_lawWith_map.2 ⟨(a.1, v'), by erw [lawWith_call]; exact x, rfl⟩
  case draw j =>
    simp only [turn, plain_map, plain_port] at hy
    obtain ⟨a, ha, e⟩ := mem_lawWith_map.1 hy
    cases e
    obtain ⟨x₁, x₂⟩ := port' (c := .draw j) rfl nofun ha
    by_cases c : j ∈ C
    · refine .inr (.inl ⟨c, ?_, x₁ c⟩)
      dsimp only; split_ifs; exacts [b.theirs c (fun i n => by simp [n]) b.early.1 fun _ => id, b]
    · obtain ⟨v', y₁, y₂⟩ := x₂ c
      refine .inr (.inr ⟨c, (_, v'), mem_for.2 (by simp only [turn, plain_map, plain_port]; exact mem_lawWith_map.2 ⟨(a.1, v'), y₁, rfl⟩), ?_, y₂⟩)
      dsimp only; split_ifs
      · exact { b with own := fun i hi => ⟨(b.own i hi).1, by simp only [update_apply, (b.own i hi).2.1, (b.own j c).2.1], (b.own i hi).2.2⟩ }
      · exact b
  case start j x =>
    simp only [turn, Option.isSome_none, Bool.false_eq_true, false_and, if_false] at hy
    cases e : (s.stage j).next x.1 with
    | none =>
      rw [e] at hy; cases mem_lawWith_pure.1 hy
      by_cases c : j ∈ C
      exacts [.inr (.inl ⟨c, b, r⟩), .inr (.inr ⟨c, (t, v), mem_for.2 (by simp only [turn, (b.own j c).1, e]; exact mem_lawWith_pure.2 rfl), b, r⟩)]
    | some next =>
      have keep (kid) (n : next = .stored kid) : s.stage j = next := by
        subst n; revert e; cases s.stage j <;> cases x.1 <;> simp [Stage.next] <;> rintro rfl rfl <;> rfl
      obtain ⟨a, o, ho, rfl, rfl, rfl, back⟩ : ∃ a o, o ∈ (lawWith h (call (Call.start (G := F.setting) j (.inl x) a)) u).support ∧ y = o.1 ∧
          s' = (if o.1.isSome then { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } else s) ∧ u' = o.2 ∧
          ∀ {β : Type} (f : F.setting.Priv → F.Code F.setting.Call (Call.Ans _) β) z, z ∈ (lawWith h' (plainOn H g k (f a)) v).support →
            z ∈ (lawWith h' (plainOn H g k (if x.1 = .first then sample masks >>= f else pure 0 >>= f)) v).support := by
        rw [e] at hy
        dsimp only at hy
        split_ifs at hy with f
        · rw [plain_bind, plainOn, via_sample, lawWith_sample_seq] at hy
          obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          rw [plain_bind, plain_port] at hy
          obtain ⟨o, ho, hy⟩ := mem_lawWith_seq.1 hy
          cases mem_lawWith_pure.1 hy
          refine ⟨a, o, ho, rfl, rfl, rfl, fun f' z hz => ?_⟩
          rw [if_pos f, plain_bind, plainOn, via_sample, lawWith_sample_seq]
          exact (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hz⟩
        · rw [pure_bind, plain_bind, plain_port] at hy
          obtain ⟨o, ho, hy⟩ := mem_lawWith_seq.1 hy
          cases mem_lawWith_pure.1 hy
          exact ⟨0, o, ho, rfl, rfl, rfl, fun f' z hz => by rw [if_neg f]; exact hz⟩
      obtain ⟨x₁, x₂⟩ := port' (c := .start j (.inl x) a) rfl nofun ho
      by_cases c : j ∈ C
      · refine .inr (.inl ⟨c, ?_, x₁ c⟩)
        dsimp only; split_ifs; exacts [b.theirs c (fun i n => by simp [Home.at, Setting.put, n]) b.early.1 fun _ => id, b]
      · obtain ⟨v', y₁, y₂⟩ := x₂ c
        refine .inr (.inr ⟨c, (if o.1.isSome then { t.at j next with runs := put (G := F.setting) t.runs j (t.salts j) (some x.1) } else t, v'), mem_for.2 ?_, ?_, y₂⟩)
        · simp only [turn, Option.isSome_none, Bool.false_eq_true, false_and, if_false, (b.own j c).1, e]
          refine back _ _ ?_
          rw [plain_bind, plain_port]
          exact mem_lawWith_seq.2 ⟨_, y₁, mem_lawWith_pure.2 rfl⟩
        · dsimp only; split_ifs
          · have := b.at next keep
            exact { this with own := fun i hi => ⟨(this.own i hi).1, (b.own i hi).2.1, by
              simp only [Setting.put, update_apply, (b.own i hi).2.2.1, (b.own j c).2.2.1, (b.own j c).2.1], (b.own i hi).2.2.2⟩ }
          · exact b
  case collect j n =>
    rw [collect_law flat] at hy
    cases e : s.runs j n with
    | none =>
      rw [e] at hy; cases mem_lawWith_pure.1 hy
      by_cases c : j ∈ C
      exacts [.inr (.inl ⟨c, b, r⟩), .inr (.inr ⟨c, (t, v), mem_for.2 (by rw [collect_law flat, (b.own j c).2.2.1, e]; exact mem_lawWith_pure.2 rfl), b, r⟩)]
    | some o =>
      rw [e] at hy
      obtain ⟨a, ha, e'⟩ := mem_lawWith_map.1 hy
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (y = (gathered N k ∅ s j n o a.1).1 ∧ s' = (gathered N k ∅ s j n o a.1).2) ∧ u' = a.2 :=
        ⟨⟨(congrArg (·.1.1) e').symm, (congrArg (·.1.2) e').symm⟩, (congrArg (·.2) e').symm⟩
      obtain ⟨x₁, x₂⟩ := port' (c := .result j n) rfl nofun ha
      by_cases c : j ∈ C
      · refine .inr (.inl ⟨c, ?_, x₁ c⟩)
        dsimp only [gathered]
        split
        · exact b.at_theirs c _
        · exact b.at_theirs c _
        · obtain ⟨f, e⟩ := (hold_marks (C := C) (N := N) (j := j) (Order.items _ _) (B := s.desk.book) (B' := s.desk.book)).1
          rw [e]
          exact b.theirs c (fun i n => by simp [Setting.put, Book.setMarks, n]) (early_marks b.early.1 ..) fun _ => id
        · exact b
      · obtain ⟨v', y₁, y₂⟩ := x₂ c
        obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := b.own j c
        suffices (gathered N k C t j n o a.1).1 = (gathered N k ∅ s j n o a.1).1 ∧ Both C (gathered N k ∅ s j n o a.1).2 (gathered N k C t j n o a.1).2 from
          .inr (.inr ⟨c, (_, v'), mem_for.2 (by rw [collect_law flat, o₃, e, ← this.1]; exact mem_lawWith_map.2 ⟨(a.1, v'), y₁, rfl⟩), this.2, y₂⟩)
        unfold gathered
        rw [o₁]
        split
        · exact ⟨rfl, b.at _ nofun⟩
        · exact ⟨rfl, b.at _ nofun⟩
        · rename_i st
          have kt := b.key.2 j c _ st
          have ks := b.key.1.resolve_left kt
          obtain ⟨f, e₁, e₂⟩ := (hold_marks (C := C) (N := N) (j := j) (Order.items _ _) (B := s.desk.book) (B' := t.desk.book)).2 c (ks ▸ kt) kt
            (by rw [b.early.1.2.2, b.early.2.2.2]) o₅
          rw [e₁, e₂]
          exact ⟨rfl, fun i hi => by simp only [Setting.put, Book.setMarks, update_apply, b.own i hi, o₃, o₄, and_self], ⟨early_marks b.early.1 .., early_marks b.early.2 ..⟩,
            b.key, b.one⟩
        · exact ⟨rfl, b⟩
  case take j sum z =>
    rw [take_law flat] at hy
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (y = (answered' key s j sum z).1 ∧ s' = (answered' key s j sum z).2) ∧ u' = u := by
      have := mem_lawWith_pure.1 hy; exact ⟨⟨congrArg (·.1.1) this, congrArg (·.1.2) this⟩, congrArg (·.2) this⟩
    have early {W : Desk F.rings} (e : Early W) (x m) : Early (F := F) { W with book := { W.book with key := x }, mine := m } := ⟨e.1, e.2.1, by rw [e.2.2]⟩
    by_cases c : j ∈ C
    · refine .inr (.inl ⟨c, ?_, r⟩)
      dsimp only [answered']
      split
      · split_ifs
        all_goals first
          | exact b.at_theirs c _
          | exact b.theirs c (fun i n => by simp [Home.at, n]) b.early.1 fun _ => id
          | exact b.theirs c (fun i n => by simp [Home.at, n]) (early b.early.1 ..) fun x (e : _ = _) => by simp [e]
      · exact b
    · obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := b.own j c
      suffices (answered' key s j sum z).2.split ∨ (answered' key t j sum z).1 = (answered' key s j sum z).1 ∧ Both C (answered' key s j sum z).2 (answered' key t j sum z).2 from
        this.imp id fun this => .inr ⟨c, (_, v), mem_for.2 (by rw [take_law flat, ← this.1]; exact mem_lawWith_pure.2 rfl), this.2, r⟩
      unfold answered'
      rw [o₁]
      split
      swap; · exact .inr ⟨rfl, b⟩
      dsimp only
      split_ifs
      iterate 3 exact .inr ⟨rfl, b.at _ nofun⟩
      · exact .inr ⟨rfl, Both.at (s := { s with seeded := True }) (t := { t with seeded := True }) ⟨b.own, b.early, b.key, b.one⟩ _ nofun⟩
      iterate 2 exact .inr ⟨rfl, b.at _ nofun⟩
      generalize ((seedOf _, key.1.2), imageOf _) = x
      by_cases d : ∃ k' ∈ s.desk.book.key, k' ≠ x
      · exact .inl (.inr d)
      have ks : s.desk.book.key.getD x = x := by cases e : s.desk.book.key; rfl; by_contra n; exact d ⟨_, e, n⟩
      have kt : ∀ k' ∈ t.desk.book.key, k' = x := fun k' e => by
        by_contra n; exact d ⟨k', (b.key.1.resolve_left (by rw [e]; nofun)).symm.trans e, n⟩
      refine .inr ⟨rfl, fun i hi => by simp only [Home.at, update_apply, b.own i hi, o₄, and_self], ⟨early b.early.1 .., early b.early.2 ..⟩, ⟨.inr ?_, fun _ _ _ _ => nofun⟩,
        fun n => n.elim b.one fun ⟨k', e, n⟩ => n (kt k' e)⟩
      dsimp only
      rw [ks]; cases e : t.desk.book.key; exacts [rfl, congrArg some (kt _ e)]
omit flat

/-! ## Commit and the list -/
/-- The calls of the coordinator on messages. -/
def Closing : Bytes ⊕ F.Turn F.Mail → Prop | .inl _ | .inr (.move (.late (.plus ..))) => True | .inr (.move x) => Usual x | _ => False
theorem closing_lifts (flat : (∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) (few : #C < p.T) {x} (hx : Closing x) {pk n} {u v : τ} (pos : 1 ≤ n)
    (d : Desks C N pk n s.desk t.desk) : ∀ y ∈ (stepFor ∅ C' N H g k key ν h x (s, u)).support, Theirs C x ∧ Desks C N pk (n - 1) y.2.1.desk t.desk ∨
      ¬ Theirs C x ∧ ∃ V, (y.1, { t with desk := V }, v) ∈ (stepFor C C' N H g k key ν h' x (t, v)).support ∧ Desks C N pk (n - 1) y.2.1.desk V := by
  intro y hy
  rcases x with z | x
  · rw [hash_for] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact .inr ⟨id, t.desk, by rw [hash_for]; exact (PMF.mem_support_pure_iff ..).2 rfl, d.less⟩
  obtain ⟨y, s', u'⟩ := y
  replace hy := mem_for.1 hy
  cases x <;> try exact hx.elim
  rename_i x
  by_cases c : ∃ κ l i, x = .late (.plus κ l i)
  · obtain ⟨κ, l, i, rfl⟩ := c
    simp only [turn, plain_map] at hy
    obtain ⟨a, ha, e⟩ := mem_lawWith_map.1 hy
    cases e
    obtain ⟨ha, -⟩ := mem_lawWith_sample.1 ha
    obtain ⟨S, a₁, a₂⟩ := look_lifts d.shifts ha
    refine .inr ⟨by simp [Theirs, mover], { t.desk with shifts := S }, mem_for.2 ?_, { d.less with shifts := a₂ }⟩
    simp only [turn, plain_map]
    exact mem_lawWith_map.2 ⟨((a.1.1, S), v), mem_lawWith_sample.2 ⟨a₁, rfl⟩, rfl⟩
  · have form (D : Finset p.Party) (s : F.Home) : turnOf D C' N key ν (.move x) s = (fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move D N Frame.hashed ν x := by
      rcases x with _ | _ | _ | _ | x <;> try rfl
      cases x <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ c
    have usual : Usual x := by
      rcases x with _ | _ | _ | _ | x <;> try trivial
      cases x <;> first | exact hx | exact absurd ⟨_, _, _, rfl⟩ c
    rw [form, plain_map, mem_lawWith_map, law_moved] at hy
    obtain ⟨_, ha, e⟩ := hy
    obtain ⟨a, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    cases e
    refine (move_lifts flat few d pos usual a hb).imp id fun ⟨n, V, x₁, x₂⟩ => ⟨n, V, mem_for.2 ?_, x₂⟩
    rw [form, plain_map, mem_lawWith_map, law_moved]
    exact ⟨((a.1, V), v), (PMF.mem_support_map_iff ..).2 ⟨_, x₁, rfl⟩, rfl⟩
theorem stage_kept {α : Type} (m : Wire.Player F.rings α) {u : τ} : ∀ z ∈ (lawWith (stepFor ∅ C' N H g k key ν h) (m.via (movedOn _ _)) (s, u)).support,
    z.2.1.stage = s.stage := by
  intro z hz
  rw [lawWith_via] at hz
  refine lawWith_inv (Inv := fun a : F.Home × τ => a.1.stage = s.stage) (fun x a e y hy => ?_) m rfl z hz
  rcases x with x | _ | _ | _ | _ | x
  · rw [movedOn, lawWith_call, hash_for] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact e
  iterate 4 rw [mem_lawWith_pure.1 hy]; exact e
  rw [movedOn, turned, lawWith_call] at hy
  refine lawWith_leaves (P := fun r : _ × F.Home => r.2.stage = s.stage) (MoulinTables.Run.Local.leaves_via ?_ _) _ _ (mem_for.1 hy)
  rcases x with _ | _ | _ | _ | x
  case late => cases x <;> exact leaves_map _ fun _ => e
  all_goals exact leaves_map _ fun _ => e
theorem only_through {X X' α : Type} {Y : X → Type} {Y' : X' → Type} {P : X → Prop} {P' : X' → Prop} {c : (x : X) → Prog X' Y' (Y x)} (hc : ∀ x, P x → Only P' (c x))
    {m : Prog X Y α} (hm : Only P m) : Only P' (m.via c) := by
  induction m with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hm b hb)
  | ask x f ih => exact only_seq (hc x hm.1) fun y => ih y (hm.2 y)
theorem only_closing (r S pk msg a κ) : Only Closing ((closing F.rings r S pk msg a κ).via (movedOn F.setting.Sent fun z : F.Mail => Call.Ans _ z.call)) := by
  refine only_through (P := fun | .inl _ | .inr (.move (.late (.plus ..))) => True | .inr (.move x) => Usual x | _ => False) ?_ ?_
  · rintro (z | _ | _ | _ | _ | x) hx <;> first | exact hx.elim | refine only_call ?_
    · trivial
    · rcases x with _ | _ | _ | _ | x <;> try trivial
      cases x <;> exact hx
  refine only_bind (only_serve (P := fun | .inr (.commit ..) | .inr (.take ..) => True | _ => False) (fun x T hx => ?_) ?_ _) fun _ =>
    only_map _ (only_serve (fun x T hx => only_mono (fun y hy => ?_) (clerk_late hx T).1) (serve_late ..) _)
  · rcases x with _ | x
    · exact hx.elim
    cases x <;> try exact hx.elim
    · exact only_bind (only_mapM (fun _ => only_map _ (only_call trivial)) _) fun _ => trivial
    · exact only_map _ (only_call trivial)
  · exact only_bind (only_call trivial) fun _ => only_bind (only_forM (fun _ => only_bind (only_call trivial) fun _ => by trivial) _) fun _ => trivial
  · rcases y with _ | _ | _ | _ | _ | y <;> first | exact hy.elim | trivial | skip
    rcases y with _ | _ | _ | _ | y <;> first | exact hy.elim | trivial | skip
    cases y <;> first | exact hy.elim | trivial
theorem only_every {Q β : Type} {R : Q → Type} [Inhabited β] {E : Q → Prop} {f : p.Party → Prog Q R β} (h : ∀ j, Only E (f j)) : Only E (every f) := by
  unfold every
  generalize (default : p.Party → β) = y
  induction (univ : Finset p.Party).toList generalizing y with
  | nil => trivial
  | cons j l ih => rw [List.foldlM_cons, map_eq_pure_bind]; exact only_seq (only_seq (h j) fun _ => trivial) ih
theorem only_turn (x : F.Turn F.Mail) (h : Opening (.inr x)) : Only Opening (turned F.setting.Sent (fun z : F.Mail => Call.Ans _ z.call) x) := only_call h
theorem only_batch {X : F.Rules} {fix} (o n) : Only Opening (batchOn (mailClerk X C' fix) o n) := by
  have rounds (P : F.setting.Program) (B c n i m a) : Only (fun z : F.Mail => ∀ k, z.call = .fix k → k = fun _ => ⟨0, 0, 0, 0, 0, 0⟩) (mailRounds P B c n i m a) := by
    induction i generalizing m a with
    | zero => trivial
    | succ i ih =>
      refine only_seq ?_ fun _ => only_seq (only_every fun j => only_call (x := Mail.reply j n _) nofun) fun _ => ih ..
      generalize Option.bind _ _ = pub
      cases pub
      exacts [trivial, only_map _ (only_call (x := Mail.hash _) nofun)]
  refine only_seq (only_every fun j => only_turn (.draw j) trivial) fun _ => only_seq (only_every fun j => only_turn (.start j _) trivial) fun _ =>
    only_seq (only_through (fun z hz => only_turn (.engine z) hz) ?_) fun _ => only_seq (only_every fun j => only_turn (.collect j n) trivial) fun _ => trivial
  simp only [mailClerk]
  cases X.program o
  exacts [trivial, rounds ..]

/-! ## The run -/
/-- In the game with the corrupt holders C and no dealer, all honest holders have stored one key, the stock verifier accepts the output under it, and the message is
signed. -/
def signingBeside (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (P : F.Player F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) (Option Sig)) (msg : Bytes) :
    Prog (F.setting.Call ⊕ Bytes) (Two (Call.Ans _) fun _ => Out) Prop := do
  let (y, s) ← runs C C' N F.mailPorts false ν P
  match y, s.desk.book.key with
  | some y, some k => pure ((← accepts (fun z => call (R := Two (Call.Ans _) fun _ => Out) (.inr z)) 55 k.pk msg y) ∧ msg ∈ s.desk.book.signed ∧ ¬ s.split ∧
      ∀ j ∉ C, ∃ kid, s.stage j = .stored kid)
  | _, _ => pure False
theorem mem_runs_for {α : Type} {P : F.Player F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) α} {u} (hk : key ∈ (ideal Stock.key).support) {r}
    (hr : r ∈ (lawWith (stepFor C C' N H g k key ν h) P ({}, u)).support) :
    ((r.1, r.2.1), r.2.2) ∈ (lawWith h ((runs C C' N F.mailPorts false ν P).via (answered (V' := fun _ => Out) H)) u).support := by
  have eq {α : Type} (m : F.Code F.setting.Call (Call.Ans _) α) : ((m.via (answered g)).via (answered k)).via (answered (V' := fun _ => Out) H) = plainOn H g k m := by
    rw [via_via, via_via, plainOn]; congr 1; funext x
    rcases x with ((x | x) | x) | x <;> simp only [answered, via_call, via_pure]
  rw [runs, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [lawWith_via]
  refine mem_aside (g := k) table_full _ ?_
  rw [lawWith_via]
  refine mem_aside (g := g) wire_full _ ?_
  rw [← lawWith_via, ← lawWith_via, eq, plainOn, via_serve, lawWith_serve, PMF.mem_support_map_iff]
  refine ⟨r, ?_, rfl⟩
  convert hr using 3
  funext x s
  cases x <;> rfl
theorem signs_beside {X : F.Rules} {fix} {S : Finset p.Party} {r : ℕ} (msg : Bytes) (most : 1 < F.most) (J : Setup F X ∅ C') (z : F.Sized) (m : Mended X fix)
    (gives : Gives ν) (hS : #S = p.T) (rk : p.rank = Moulin.ranked) (hr : MoulinTables.digitError r p.T₂ ≤ 40000) (few : #C < p.T) : ∃ script,
    0 < (real C C' X.profile).Pr (closed (signingBeside C C' (2 ^ 20) ν
      (Prod.fst <$> (signOn (mailClerk X C' fix) false r S msg ⟨0, by omega⟩).serve (scripted (Theirs C)) script) msg)) := by
  obtain ⟨τ, w, u, H, g, k, key, hk, ⟨-, flat, flat', twin⟩, -, z, hz, -, y, hy, valid, signed, stored, one, stage⟩ :=
    sign_path (N := 2 ^ 20) partReal partKey partSign false msg most J z m gives hS (by norm_num) rk hr
  obtain ⟨w', Rel, start, twin, pos⟩ := twin C
  let K := mailClerk X C' fix
  let A : F.Player F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) (Public × F.Dg × F.Dg) := do
    K.init.via fun z => turned _ _ (.engine z)
    let x ← keyOn K
    let a ← batchOn K (.attempts (some x.1) 2) 3
    let a' ← batchOn K (.kits (some x.1) 2) 4
    pure (x.2, a.1, a'.1)
  let Z (x : Public × F.Dg × F.Dg) := (closing F.rings r S x.1 msg (F.name x.2.1 ⟨0, by omega⟩) (F.name x.2.2 ⟨0, by omega⟩)).via
    (movedOn F.setting.Sent fun z : F.Mail => Call.Ans _ z.call)
  have parts : signWith K false r S msg ⟨0, by omega⟩ = A >>= fun x => (x.1, ·) <$> Z x := by
    simp only [signWith, A, Z, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc, pure_bind, bind_map_left, _root_.map_bind]
  replace hz : z ∈ (lawWith (stepFor ∅ C' (2 ^ 20) H g k key ν w) (A >>= fun x => (x.1, ·) <$> Z x) ({}, u)).support := by
    rw [← parts, show stepFor ∅ C' (2 ^ 20) H g k key ν w = stepOn H g k C' (2 ^ 20) F.mailPorts w false key ν from funext fun x => by cases x <;> rfl]; exact hz
  obtain ⟨a, ha, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨z, hy', rfl⟩ := mem_lawWith_map.1 hz
  replace hz := hy'
  have list (m) : Only Opening (listOn (F := F) F.setting.Sent (fun z : F.Mail => Call.Ans _ z.call) m) := only_every fun j => only_turn (.take j _ _) trivial
  have opening : Only Opening A := only_seq ⟨fun _ e => (Call.fix.inj e).symm, fun _ => trivial⟩ fun _ => only_seq (only_seq (only_batch ..) fun _ =>
    only_seq (list _) fun _ => only_seq (only_batch ..) fun _ => only_seq (list _) fun _ => only_seq (only_turn .matrix trivial) fun _ =>
      only_seq (list _) fun _ => only_seq (list _) fun _ => trivial) fun _ => only_seq (only_batch ..) fun _ => only_seq (only_batch ..) fun _ => trivial
  obtain bad | ⟨l₁, t, -, p₁, both, -⟩ := lift_path (T := Theirs C) (o := fun _ => false) (h' := stepFor C C' (2 ^ 20) H g k key ν w') (Bad := (·.1.split))
    (Rel := fun _ a b => Both C a.1 b.1 ∧ Rel a.2 b.2) (fun x s t _ hx _ r => opening_lifts flat' twin hx r.1 r.2) split_stays opening (Calls.none _ 0).law
    (s' := ({}, u)) ⟨⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, ⟨.inl rfl, fun _ _ _ e => by cases e⟩, id⟩, start⟩ a ha
  · exact (one (lawWith_inv (Inv := (·.1.split)) split_stays _ bad z hz)).elim
  obtain ⟨j, hj⟩ : ∃ j, j ∉ C := by
    by_contra! all
    have := card_le_card (s := S) fun j _ => all j
    omega
  obtain ⟨kid, st⟩ := (stage j).2
  have kt := both.key.2 j hj kid ((congrFun (stage_kept _ z hz) j).symm.trans st)
  obtain ⟨pk, kt'⟩ := Option.ne_none_iff_exists'.1 kt
  have e₁ := both.early.1; have e₂ := both.early.2
  have first : Desks C (2 ^ 20) pk (2 ^ 20) a.2.1.desk t.1.desk := {
    key := ⟨(both.key.1.resolve_left kt).symm.trans kt', kt'⟩
    own := fun i hi => ⟨(both.own i hi).2.2.2.2, by rw [e₁.2.2, e₂.2.2], by rw [e₁.2.2, e₂.2.2], by rw [e₁.2.2, e₂.2.2]⟩
    mine := fun i hi => ⟨(both.own i hi).2.2.2.1, fun _ => by rw [e₁.1, e₂.1]⟩
    kept := ⟨fun _ _ x => by simp [e₁.1] at x, fun _ _ x => by simp [e₂.1] at x⟩
    tries := ⟨by rw [e₁.2.2]; exact (Nat.zero_add _).le, by rw [e₂.2.2]; exact (Nat.zero_add _).le⟩
    shifts := fun _ _ x => by simp [e₂.2.1] at x
    signed := fun _ x => by rw [e₁.2.2] at x; cases x
    done := fun l ⟨i, hi⟩ all => by have := all i hi; rw [e₂.2.2] at this; cases this }
  have count : Prog.Calls (fun _ => true) (Z a.1) (2 ^ 20) := (Calls.via (o := fun _ => true) (k := 1) (by rintro (_ | _ | _ | _ | _ | _) <;> first | trivial | exact Calls.call_one _)
    (calls_closing J.profile.sizes.1 (ok := fun _ => True) (u := 1) (fun _ _ => le_rfl) _ _ _ trivial ..)).mono (by norm_num)
  obtain bad | ⟨l₂, t', n, p₂, last, whole⟩ := lift_path (T := Theirs C) (o := fun _ => true) (h' := stepFor C C' (2 ^ 20) H g k key ν w') (Bad := fun _ => False)
    (Rel := fun n a b => Desks C (2 ^ 20) pk n a.1.desk b.1.desk ∧ ¬ b.1.split ∧ b.1.stage = t.1.stage) (fun x s t n hx le r y hy => .inr ((closing_lifts flat few hx le r.1 y hy).imp
      (fun c => ⟨c.1, c.2, r.2⟩) fun ⟨c, V, x₁, x₂⟩ => ⟨c, _, x₁, x₂, r.2⟩)) (fun _ _ => False.elim) (only_closing ..) count.law (s' := t) ⟨first, both.one, rfl⟩ z hz
  · exact bad.elim
  refine ⟨l₁ ++ (l₂ ++ []), pos _ t'.2 (mem_aside (g := H) (fun _ => mem_unif _) _ ?_)⟩
  rw [signingBeside, via_bind, mem_lawWith_seq]
  refine ⟨_, mem_runs_for (g := g) (k := k) hk (r := (z.1, t')) (mem_lawWith_map.2 ⟨((z.1, []), t'), ?_, rfl⟩), ?_⟩
  · rw [signOn, parts, serve_map, serve_seq]
    refine mem_lawWith_map.2 ⟨(((a.1.1, z.1), []), t'), mem_lawWith_seq.2 ⟨_, p₁ _, ?_⟩, rfl⟩
    rw [serve_map]
    exact mem_lawWith_map.2 ⟨_, p₂ [], rfl⟩
  have kv : t'.1.desk.book.key = some key.pub := last.key.2.trans (last.key.1.symm.trans stored)
  simp only [Valid, accepts, verify_fixed, pure_bind] at valid
  simp only [show z.1 = some y from hy, kv, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj valid), last.signed _ signed, whole.1, fun i hi =>
    (stage i).2.imp fun _ e => (congrFun whole.2 i).trans ((both.own i hi).1.trans ((congrFun (stage_kept _ z hz) i).symm.trans e))⟩).symm)
/-- **At each row of the specification a whole run signs beside up to f corrupt holders:** all honest holders store one key from key generation, and the honest signers
hold items from both batches, commit and list the message, while a script gives the messages of the corrupt holders and the matrix. The statement does not force their steps 2
and 3, which SignsOnMessages shows beside corrupt holders. -/
theorem signs_beside_corrupt (z : Size) (hz : z ∈ rows) (chain : Bool) : ∃ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (fix : _) (h : 1 < F.most),
    p.chain = chain ∧ AtSize z F X d ∧ ∀ C C' S : Finset p.Party, C ⊆ C' → #C' = z.f → #S = z.T → ∀ msg, ∃ script,
      0 < (real C C' X.profile).Pr (closed (signingBeside C C' (2 ^ 20) (drawn d)
        (Prod.fst <$> (signOn (mailClerk X C' fix) false z.r S msg ⟨0, by omega⟩).serve (scripted (Theirs C)) script) msg)) := by
  obtain ⟨p, F, X, d, c, h⟩ := deployable z hz chain
  have ex (o : F.Order) : ∃ fix : F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts, ∀ P, X.program o = some P → P.Corrects fun g => fix g := by
    rcases e : X.program o with _ | P
    · exact ⟨0, nofun⟩
    · obtain ⟨fix, m⟩ := (h.pairs.2.choose_spec.2 o P e).2.2.2
      exact ⟨fix, fun _ x => Option.some.inj x ▸ m⟩
  choose fix m using ex
  have most : 1 < F.most := lt_of_lt_of_eq (by norm_num) h.slots.2.2.2.symm
  refine ⟨p, F, X, d, fix, most, c, h, fun C C' S sub hC hS msg => ?_⟩
  have J := h.setup ∅ C' (empty_subset _) (hC.trans h.holders.2.1.symm)
  refine signs_beside msg most J h.sized m (chains_give J.profile h.noise.1 h.noise.2) (hS.trans h.holders.2.2.symm) h.pick.1 h.pick.2 ?_
  have := card_le_card sub; have := (rows_ok z hz).holders; have := (rows_ok z hz).panels; have := h.holders; omega

end LargeTables.Witness.Honest
