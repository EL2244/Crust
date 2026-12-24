import Twins.CallPayment
/-! Variants of TV: top record first, a memo kept across accepting runs, nested twins. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' E : L T} {B B' : T.C → Option T.V}

/-- the digests that a visit opens; no call is needed to list them -/
noncomputable def opened (S : Sys T) (Rs : T.G → Option T.Rec) (A : Finset T.G) : List (T.Id × T.G) → Finset T.G
  | [] => ∅
  | l :: ls => match Rs l.2 with
    | none => ∅
    | some R => if _h : l.2 ∈ A then
        insert l.2 (opened S Rs (A.erase l.2) ((S.links l.1 R).map (fun k => (k.id, k.lam)) ++ ls))
      else opened S Rs A ls
termination_by ls => (A.card, ls.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _h)
  · exact Prod.Lex.right _ (by simp)
/-- hash the top record and compare -/
noncomputable def top (S : Sys T) (u : Node T) (Rs : Log T.G T.Rec) : P T Unit := match get Rs u.lam with
  | none => .fail
  | some R => (S.ask none (.rcd u.id R)).bind fun v => test (S.dg v = u.lam)
/-- **TV with a memo**: top record first; records under digests in the memo M are not visited again;
the run returns the new memo. -/
noncomputable def TVm (S : Sys T) (M : Finset T.G) (u : Node T) (Rs : Log T.G T.Rec) : P T (Finset T.G) :=
  let A := (Rs.map (·.1)).toFinset \ M
  (S.top u Rs).bind fun _ => ((S.ver S.reg u).bind fun o => (test (S.True' u o.2)).bind fun _ =>
    S.visit (get Rs) A [S.link u o.2]).bind fun _ => .ret (M ∪ S.opened (get Rs) A [(u.id, u.lam)])
/-- memos made by accepting runs whose calls B answers; validators may pool them -/
inductive Memo (S : Sys T) (B : T.C → Option T.V) : Finset T.G → Prop
  | nil : Memo S B ∅
  | run {M u Rs M'} : Memo S B M → run B (S.TVm M u Rs) = some M' → Memo S B M'
  | union {M M'} : Memo S B M → Memo S B M' → Memo S B (M ∪ M')
/-- all parties, with one validator that keeps its memo -/
noncomputable def _root_.LazyTwins.World.progM (S : Sys T) : World T → Finset T.G → P T Unit
  | .stop, _ => .ret ()
  | .call c k, M => .call c fun v => (k v).progM S M
  | .check u Rs k, M => (S.TVm M u Rs).try.bind fun r => (k r.isSome).progM S (r.getD M)

theorem Memo.mono (h : ∀ c v, B c = some v → B' c = some v) {M} (m : S.Memo B M) : S.Memo B' M := by
  induction m with
  | nil => exact .nil
  | run _ r ih => exact .run ih (run_mono h r)
  | union _ _ a b => exact .union a b
/-- the validator's memo stays a memo, whether the run accepts or not -/
theorem Memo.ends {M u Rs r} (m : S.Memo (get D) M) (x : Ends (S.TVm M u Rs) D r E) : S.Memo (get E) (r.getD M) := by
  cases r with
  | none => exact m.mono x.keep
  | some M' => exact .run (m.mono x.keep) x.ran

theorem opened_done (k : S.Keys D) (h : Free S.Clash D) {Rs A ls} (r : run (get D) (S.visit Rs A ls) = some ())
    (s : ∀ l ∈ ls, S.Seen (get D) l) : ∀ g ∈ S.opened Rs A (ls.map fun k => (k.id, k.lam)), S.Done (get D) g := by
  induction A, ls using S.visit_ind Rs with
  | nil A => simp [opened]
  | cons A l ls ih1 ih2 =>
    obtain ⟨R, e, a, -, c⟩ := visit_cons.1 r
    obtain ⟨s1, s2⟩ := List.forall_mem_cons.1 s
    obtain ⟨R', a', -, o, n⟩ := seen_closed l s1
    cases (a.uniq k h a').2
    rw [List.map_cons, opened]
    simp only [e]
    split_ifs at c ⊢ with m
    · intro g x
      rcases Finset.mem_insert.1 x with rfl | x
      · exact ⟨_, _, a, o, n⟩
      · exact ih1 R m c.2 (fun j q => (List.mem_append.1 q).elim (n j) (s2 j)) g (List.map_append ▸ x)
    · exact ih2 c s2

theorem TVm_sound (k : S.Keys D) (h : Free S.Clash D) {M u Rs M'} (d : ∀ g ∈ M, S.Done (get D) g)
    (r : run (get D) (S.TVm M u Rs) = some M') : S.Settled D u ∧ ∀ g ∈ M', S.Done (get D) g := by
  simp only [TVm, run_bind_some, run_test, run_ret, Option.some.injEq] at r
  obtain ⟨_, -, _, ⟨o, a, _, b, c⟩, rfl⟩ := r
  have s := visit_sound k h c fun g R e n => d g (by_contra fun q => n (Finset.mem_sdiff.2
    ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩), q⟩))
  exact ⟨⟨o, ⟨a, b⟩, s _ List.mem_cons_self⟩, fun g x => (Finset.mem_union.1 x).elim (d g) (opened_done k h c s g)⟩

theorem Memo.done (k : S.Keys D) (h : Free S.Clash D) {M} (m : S.Memo (get D) M) : ∀ g ∈ M, S.Done (get D) g := by
  induction m with
  | nil => simp
  | run _ r ih => exact (TVm_sound k h ih r).2
  | union _ _ a b => exact fun g x => (Finset.mem_union.1 x).elim (a g) (b g)

theorem Settled.of_TVm (k : S.Keys D) (h : Free S.Clash D) {M u Rs M'} (m : S.Memo (get D) M)
    (r : run (get D) (S.TVm M u Rs) = some M') : S.Settled D u := (TVm_sound k h (m.done k h) r).1

/-- with the empty memo TVm accepts what TV accepts -/
theorem TVm_empty {u Rs} : (run B (S.TVm ∅ u Rs)).isSome ↔ run B (S.TV u Rs) = some () := by
  simp only [Option.isSome_iff_exists, TVm, TV, run_bind_some, run_test, run_ret, Finset.sdiff_empty]
  refine ⟨fun ⟨_, _, _, _, x, _⟩ => x, fun ⟨o, a, _, b, c⟩ => ⟨_, (), ?_, (), ⟨o, a, (), b, c⟩, rfl⟩⟩
  obtain ⟨R, e, ⟨v, x, y⟩, -⟩ := visit_cons.1 c
  have e' : get Rs u.lam = some R := e
  simp only [top, e', run_bind_some, run_test]
  exact ⟨v, x, y⟩

theorem ask_adds {k e r} (x : Ends (S.ask k e) D r E) : E = D ∨ ∃ c v, S.enc k e = some c ∧ get D c = none ∧
    E = (c, v) :: D := by
  unfold ask at x
  split at x
  · cases x with
    | old _ y => cases y; exact .inl rfl
    | new n y => cases y; exact .inr ⟨_, _, ‹_›, n, rfl⟩
  · cases x; exact .inl rfl
theorem test_ends {p : Prop} {r} (x : Ends (test p : P T Unit) D r E) : E = D := by
  unfold test at x; split_ifs at x <;> cases x <;> rfl
theorem top_adds {u Rs r} (x : Ends (S.top u Rs) D r E) : S.size E ≤ S.size D + 1 := by
  have a : ∀ {e r E}, Ends (S.ask none e) D r E → S.size E ≤ S.size D + 1 := fun x => by
    rcases ask_adds x with rfl | ⟨_, _, -, -, rfl⟩
    exacts [Nat.le_succ _, size_cons_le _]
  unfold top at x
  split at x
  · cases x; exact Nat.le_succ _
  · rcases x.of_bind with y | ⟨_, _, y, z⟩
    · exact a y
    · exact test_ends z ▸ a y

/-- **The cell count with a memo**: k + 2, for any memo. -/
theorem cell_count_memo (H : S.Sound) (K : S.Keys D) {k} (a : S.Adds k) {M u Rs r} (x : Ends (S.TVm M u Rs) D r E)
    (s : D' <:+ E) (f : Free S.Ev D'.tail) : S.size D' ≤ S.size D + k + 2 := by
  rcases x.of_bind with x1 | ⟨_, D1, x1, y⟩
  · have := top_adds x1; have := size_suf (S := S) s; omega
  have := top_adds x1
  rcases y.of_bind with y1 | ⟨_, D2, y1, z⟩
  · have := pays H (K.ends x1) a y1 s f; omega
  · cases z; have := pays H (K.ends x1) a y1 s f; omega

theorem world_paysM (H : S.Sound) {k} (a : S.Adds k) (W : World T) {M q n r} (b : W.Bound q n) (K : S.Keys D)
    (x : Ends (W.progM S M) D r E) (s : D' <:+ E) (f : Free S.Ev D'.tail) :
    S.size D' ≤ S.size D + q + n * (k + 2) := by
  induction W generalizing q n D M with
  | stop => cases x; exact (size_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, b⟩ := b
    cases x with
    | old e x => exact (ih _ (b _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (b _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := size_cons_le (S := S) (D := D) (c, v)
      omega
  | check u Rs j ih =>
    obtain ⟨b1, b⟩ := b
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_memo H K a x c f; omega
    · have := cell_count_memo H K a x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (b _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega

theorem bind_ret {α} (P : P T α) : P.bind .ret = P := by
  induction P with
  | ret => rfl
  | fail => rfl
  | call c k ih => simp only [Prog.bind, ih]

/-! ## Nested twins -/
/-- the verifier of a nested twin: one record, no links -/
noncomputable def TVn (S : Sys T) (u : Node T) (R : T.Rec) : P T Unit :=
  (S.ver S.reg u).bind fun o => (test (S.True' u o.2)).bind fun _ => (S.ask none (.rcd u.id R)).bind fun v =>
    (test (S.dg v = u.lam ∧ u.v0 = S.ev R (S.xi u.id o.2))).bind fun _ =>
      each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs u.id R)
/-- rows test what visits test, on calls that are pairs of the parent -/
def Nested (S : Sys T) : Prop := ∀ (O : T.C → T.V) s W, (∀ p ∈ S.cst, O p.1 = p.2) → S.valid s W →
  (∀ q ∈ S.pairs s.id (S.Lam s.id W), S.ok q.2 (O q.1)) → ∀ l ∈ S.links s.id (S.Lam s.id W), ∃ R,
    let B := on O (S.pairs s.id (S.Lam s.id W)); S.Hashed B l.id R l.lam ∧ l.v0 = S.ev R l.xi ∧ S.Opened B l.id R

theorem Settled.of_TVn (H : S.Sound) (N : S.Nested) (k : S.Keys D) (h : Free S.Ev D) {u R}
    (r : run (get D) (S.TVn u R) = some ()) : S.Settled D u := by
  simp only [TVn, run_bind_some, run_test, each_pairs] at r
  obtain ⟨o, a, _, b, v, c, _, ⟨d, e⟩, f⟩ := r
  refine ⟨o, ⟨a, b⟩, fun l => ∃ c o R, S.Semi D c o ∧ l = S.link c o.2 ∧ S.Hashed (get D) l.id R l.lam ∧
    l.v0 = S.ev R l.xi ∧ S.Opened (get D) l.id R, ?_, u, o, R, ⟨a, b⟩, rfl, ⟨v, c, d⟩, e, f⟩
  rintro _ ⟨c, o, R, a, rfl, ⟨v, x, y⟩, v0, t⟩
  refine ⟨R, ⟨v, x, y⟩, v0, t, fun l m => ?_⟩
  obtain ⟨W, z, F, rfl, out, n, j⟩ := Sys.step H k h a x y v0 t
  obtain ⟨X, -, val, -⟩ := F.valid
  have le : ∀ y w, on (fun c => (get D c).getD v) (S.pairs c.id (S.Lam c.id W)) y = some w → get D y = some w := by
    intro y w q
    unfold on at q
    split_ifs at q with i
    obtain ⟨p, p1, rfl⟩ := i
    obtain ⟨w', g, -⟩ := t p p1
    rw [← q]; beta_reduce; rw [g]; rfl
  obtain ⟨R', ⟨v', a1, a2⟩, a3, a4⟩ := N (fun c => (get D c).getD v) ⟨c.id, c.rk, X⟩ W
    (fun p m => by rw [h.get (c := p.1) (v := p.2) (k.cst m)]; rfl) val
    (fun q m => by obtain ⟨w, g, o⟩ := t q m; rw [g]; exact o) l m
  obtain ⟨y, y1, rfl⟩ := List.mem_map.1 (n ▸ m)
  exact ⟨y, out y, R', (j y y1).1, rfl, ⟨v', run_mono le a1, a2⟩, a3,
    fun q m => let ⟨w, g, o⟩ := a4 q m; ⟨w, le _ _ g, o⟩⟩

end LazyTwins.Sys
