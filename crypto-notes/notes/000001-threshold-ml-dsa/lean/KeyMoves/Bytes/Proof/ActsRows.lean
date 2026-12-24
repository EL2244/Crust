import KeyMoves.Bytes.Proof.RowsLate
import KeyMoves.Bytes.Proof.RowsCoin
import KeyMoves.Bytes.Proof.RowsDeal

/-! # Bytes and symbols: resharing, with the reply on the deal -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

variable {X}
/-- What a party reads out of the deals. -/
def clearOn (X : Case F) (r : KeyMoves.Run (On T)) (R : Rings (On T)) (p m f f' : ℕ) (L : List ℕ) (me : Role) (c : ℕ) (y : ℕ → List (Cell (On T)) × T.B) :
    List (ℕ × List (Cell (On T)) × T.B) := L.map fun i => if (⟨false, i⟩ : Role) = me then (i, dealtOn X R (.seed p m) f f' me) else
  (i, List.zipWith (· - ·) (y i).1 (padsOn X r ⟨false, i⟩ ⟨false, i⟩ me c).1, (y i).2 - (padsOn X r ⟨false, i⟩ ⟨false, i⟩ me c).2)
theorem val_clear {r : KeyMoves.Run (On T)} {R p m f f' me c} {L : List ℕ} {y : ℕ → List (Cell (On T)) × T.B} :
    val X.t (L.mapM fun i => if (⟨false, i⟩ : Role) = me then (i, ·) <$> KeyMoves.dealt X.G.D R (.seed p m) f f' me else do
      let z ← r.pads X.G.D ⟨false, i⟩ ⟨false, i⟩ me c; pure (i, List.zipWith (· - ·) (y i).1 z.1, (y i).2 - z.2)) = some (clearOn X r R p m f f' L me c y) :=
  val_mapM _ _ _ _ fun i _ => by
    split
    · rw [val_map, val_dealt]; rfl
    · rw [val_bind, val_pads]; rfl
theorem clear_gives {S} [Easy S] {u : Store F} {p n r r'} (h : X.Run u.book p r r') (fine : r'.Fine X.G.D p n) (h2 : 2 ≤ r.step) (zero : 0 ∈ X.miss ∧ 0 ∈ X.lost)
    (R m f f' me c) (L : List ℕ) (y : ℕ → List (Cell (On T)) × T.B) : X.Gives S u (L.mapM fun i => if (⟨false, i⟩ : Role) = me then do
      (i, ·) <$> dealt R (← fresh 1 p m) f f' me else do
      let z ← pads r ⟨false, i⟩ ⟨false, i⟩ me c; pure (i, List.zipWith (· - ·) (y i).1 z.1, (y i).2 - z.2)) (clearOn X r' R p m f f' L me c y) fun _ => True := by
  refine (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun v n' i _ => ?_).mono fun _ _ _ => trivial
  split
  · exact seed_gives.bind fun v₁ n₁ q => (dealt_gives (key_of q n₁.wf.fit) _ _ _ _).map _
  · exact (pads_gives (h.up n'.le) fine h2 zero _ _ _ _).bind fun _ _ _ => .pure trivial
theorem rel_bound {b : Book F} {s s' c c'} (h : X.Rel b s s') (e : List.Forall₂ (fun y y' => X.Key b y.1 y'.1 ∧ y'.2 = y.2) c c') :
    X.Rel b { s with bound := s.bound ++ c } { s' with bound := s'.bound ++ c' } := { h with bound := List.rel_append h.bound e }
theorem form_bind {i C} {b : Book F} (f : X.Fine b) {s s' : State (On T)} {e p m x y} {c : List (Key (On T) × Cell (On T))} {t : List (Key (On T) × Word (On T))}
    (hc : s'.bound = s.bound ++ c) (ht : s'.logs.tags = s.logs.tags ++ t.map fun z => (z.1, X.G.H z.2)) (a : ∀ z ∈ c, b.Has (.seal z.1))
    (a' : ∀ z ∈ t, b.Has (.mac z.1 (X.G.H z.2))) {S : Term T → Prop} (hS : ∀ σ, S σ → ¬ Prompt σ) : X.Says C i b s' e (Tr.form X.G s.veil s'.veil (.bind p m x y))
      fun l e' => l = c.map (fun z => X.str (.seal z.1)) ++ t.map (fun z => X.str (.mac z.1 (X.G.H z.2))) ∧ ∀ σ, S σ → b.Has σ → Prompt σ → e'.book.Has σ := by
  simp only [Tr.form, veil_bound, veil_logs, hc, ht, List.map_append, List.drop_left]
  refine (Says.mapM (j := fun z => X.str (.seal z.1)) (Q := fun _ _ => True) (fun _ => .true) fun e' _ z m => ?_).bind fun _ _ _ q =>
    (Says.macs f fun z m => ?_).bind fun _ _ _ q' => .pure fun _ _ => ⟨by simp [q.1, q', Function.comp_def], fun σ h _ c => (hS σ h c).elim⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
    exact (Says.get f (a w hw) trivial nofun).mono fun _ _ _ q => ⟨q.1, trivial⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
    exact ⟨a' w hw, .inr (.inl (ht ▸ List.mem_append_right _ m))⟩
variable (X)

theorem step_bind (p m x y) : X.StepOk C i (.bind p m x y) := StepOk.untested rfl fun k u u₁ s s' tr b₀ ev st base le mode =>
    ⟨fun c σ => ∃ z ∈ c.2.bound.map (·.1), σ = .seal z, by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, bind, KeyMoves.bind, val_bind, val_guard]
  refine Done.bind (rows23_sim base.rel base.fine) ?_
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨r', rfl⟩ : ∃ z : KeyMoves.Run (On T), r' = { z with me := r.me } := ⟨r', by rw [← fl.me]⟩
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  have fine := lives_fine lv base
  have seeds (j) (a : j ∈ r.sets.1) : X.Stays u₁.book (·.seedHash X.G j (x j)) (b₀.seedHash X.G j (x j)) :=
    (Kept.seedHash (st.kept.mono (by simpa [Act.strings] using ⟨j, (cast_length fine).2.2.2.1 j (fl.sets ▸ a), rfl⟩))).up le
  have word : X.Word u₁.book (.seeds r.th (listed r.sets.1 x)) (.seeds r'.th (listed r.sets.1 fun j => b₀.seedHash X.G j (x j))) := fun b l f => by
    simp only [Book.word, fl.th (by omega) b l f, listed, List.map_map]
    exact congrArg _ (List.map_congr_left fun j a => congrArg (j, ·) (seeds j (mem_rising.1 a) b l f))
  have sets := fl.sets
  dsimp only at *
  rw [sets, X.G.com_f (K := old), X.G.com_f (K := new)]
  simp only [Scene.com_all, Scene.D_at, Frame.at]
  by_cases new? : r.me.new = true
  · simp only [new?, if_true, val_pure]
    refine Done.bind (Sim.guard (by rw [show r'.step = r.step from fl.step])) ?_
    rintro u₃ _ _ - n₃ ⟨h2, -⟩
    replace n := n.trans n₃
    refine Done.bind (Sim.guard Iff.rfl) ?_
    rintro u₅ _ _ - n₅ -
    replace n := n.trans n₅
    rw [val_clear, Option.bind_some]
    refine Done.given (clear_gives (lv.rel.up n.le) fine (by omega) base.zero _ _ _ _ _ _ _ _) fun u₆ n₆ _ => ?_
    replace n := n.trans n₆
    refine Done.given (hash_gives (word.up n.le)) fun u₇ n₇ q => ?_
    replace n := n.trans n₇
    generalize clearOn X _ _ p m _ _ _ _ _ y = clear
    generalize List.map _ (List.range (new.f + 1)) = row
    let salt (a : ℕ) := KeyMoves.saltOf X.G.D p r'.rid (X.G.com new) a
    refine Done.given (Gives.mapM (j := fun a => (a, X.own (salt a), poly row ((F.design.at p).pt a))) (Q := fun a b => b.Has (.key (salt a))) (fun _ => .has _)
      fun v n' a _ => (saltOf_gives ((fl.rid (by omega)).up (n.trans n').le)).bind fun _ _ q => .pure q) fun u₈ n₈ q₈ => ?_
    replace q := q.up n₈.le
    replace n := n.trans n₈
    have free (a) := unspent base.trace (K := X.G.com new) (u := a) lv.run' (fl.step.trans h2) new?
    refine Done.sure (Ends.given (seals_gives (salt := salt) (List.nodup_range.filter _) (fun a c e => by simpa [salt, KeyMoves.saltOf, X.G.H_inj.eq_iff] using e)
      (by rw [n.mode, mode]; rfl) fun a m => ⟨q₈ a m, fun e => free a (.inl ((base.next n).sound _ e)), fun e => free a ((base.next n).sound _ e),
        .inr ⟨_, by simpa using .inr ⟨a, m, rfl⟩, rfl⟩⟩) fun u₉ n₉ q₉ => ?_)
    have l₉ := n.le.trans n₉.le
    have mine : X.Stays u₉.book (·.sealRow X.G ((rising (new.all.erase r.me.index)).map fun a => (a, .honest (.own (X.str (.seal (salt a)))))))
        (((rising (new.all.erase r.me.index)).map fun a => (a, salt a, poly row ((F.design.at p).pt a))).map fun z => (z.1, .honest z.2.1)) := fun b l f => by
      simp only [Book.sealRow, List.map_map]
      exact List.map_congr_left fun a m => congrArg (a, ·) (stays_seal (q₉ a m).1 n₉.wf.fit b l f)
    have th := stays_name (q.up n₉.le) n₉.wf.fit
    refine Ends.given (tags_gives' (x' := (roles r.sets.1 ∅).map (·, .seals (((rising (new.all.erase r.me.index)).map fun a =>
      (a, salt a, poly row ((F.design.at p).pt a))).map fun z => (z.1, .honest z.2.1)))) (rows_next (lv.rel.up l₉) n₉.fine (by omega) rows (by omega) th (fl.seals.up l₉) ⟨v2, v3, v4, v5, v6, v7, v8⟩) (by simp)
      (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, fun b l f => congrArg Entry.seals (mine b l f)⟩))))
      fun v n' t => .pure ?_
    have l := l₉.trans n'.le
    have run := rows_next (step := 4) (row := row) (seals := [(r.me.index, _)]) (seals' := [(r.me.index, _)]) (lv.rel.up l) n'.fine (by omega) rows (by omega)
      (th.up n'.le) (fun b l f => congrArg (fun z => [(r.me.index, z)]) (mine b (n'.le.trans l) f)) ⟨v2, v3, rfl, v5, v6, v7, v8⟩
    refine ⟨rfl, rel_bound (((base.rel.up n'.fine l).putRun (.some run)).logs _) ?_, fun z m => ?_,
      by rintro _ ⟨z, a, rfl⟩; exact a, .inl (by rintro _ ⟨_, _, ⟨⟩⟩), by simp, by simp [Case.signs, n'.signed, n₉.signed, n.signed], _, ?_,
      fun e _ => form_bind n'.fine rfl rfl ?_ t (by rintro _ ⟨_, _, rfl⟩; exact id)⟩
    · simp only [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun a m => ⟨key_of ((q₈ a m).up (n₉.le.trans n'.le)) n'.wf.fit, rfl⟩
    · rcases List.mem_append.1 m with m | m
      · exact l.2 ((base.sealed z).2 m)
      · simp only [List.map_map, List.mem_map] at m
        obtain ⟨a, ha, rfl⟩ := m; exact n'.le.2 (q₉ a ha).2
    · simp [Tr.join, Case.signs, bits, salt]
    · simp only [List.map_map, List.forall_mem_map]
      exact fun a m => (q₉ a m).1.up n'.le
  · simp only [new?, Bool.false_eq_true, if_false, val_pure]
    have old? : r.me = ⟨false, r.me.index⟩ := by rw [← Bool.eq_false_iff.2 new?]
    refine Done.given ((seedHash_gives (i := r.me.index) (fine_lt fine)).eq' (by rw [← old?])) fun u₃ n₃ q₃ => ?_
    replace n := n.trans n₃
    obtain ⟨t, -, -, me, -⟩ := fine.task (by rw [show r'.step = r.step from fl.step]; omega)
    refine Done.bind (Sim.guard (and_congr (by rw [show r'.step = r.step from fl.step]) (Stays.iff (φ := fun b => b.seedHash X.G r.me.index)
      ((seeds _ (by rw [← sets]; simpa [KeyMoves.Run.cast, mem_roles, new?] using me)).up n.le) (stays_seedHash q₃ n.wf.fit) n.fine (n.fine.seedHash_inj _)))) ?_
    rintro u₄ _ _ - n₄ -
    replace n := n.trans n₄
    refine Done.bind (Sim.guard Iff.rfl) ?_
    rintro u₅ _ _ - n₅ -
    replace n := n.trans n₅
    rw [val_clear, Option.bind_some]
    refine Done.given (clear_gives (lv.rel.up n.le) fine (by omega) base.zero _ _ _ _ _ _ _ _) fun u₆ n₆ _ => ?_
    replace n := n.trans n₆
    refine Done.given (hash_gives (word.up n.le)) fun u₇ n₇ q => ?_
    replace n := n.trans n₇
    generalize clearOn X _ _ p m _ _ _ _ _ y = clear
    have th := stays_name q n.wf.fit
    generalize List.headD (α := Cell (On T)) _ 0 = mk, (F.design.at p).joinCoin _ _ = sh
    have run := rows_next (step := 4) (mask := mk) (share := sh) (lv.rel.up n.le) n.fine (by omega) rows (by omega) th (fl.seals.up n.le) ⟨rfl, rfl, v4, v5, v6, v7, v8⟩
    refine Done.given (tags_gives' run (by simp) (entries_eq (congrArg (List.map _) fl.others) all_empty)) fun v n' t => .of (.pure ?_)
    replace n := n.trans n'
    refine ⟨rfl, ((base.rel.up n.fine n.le).putRun (.some (run.up n'.le))).logs _, fun z m => n.le.2 ((base.sealed z).2 m), fun _ ⟨_, a, e⟩ => e ▸ a,
      .inl fun _ ⟨_, _, e⟩ => (nomatch e), by simp, by simp [Case.signs, n.signed], _, ?_,
      fun e _ => form_bind (s := s') (c := []) n.fine ?_ rfl nofun t ?_⟩
    · simp [Tr.join, Case.signs]
    · exact (List.append_nil _).symm
    · rintro _ ⟨_, _, rfl⟩; exact id⟩

end KeyMoves.Bytes
