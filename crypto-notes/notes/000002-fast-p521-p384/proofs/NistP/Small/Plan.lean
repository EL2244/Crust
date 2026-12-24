import NistP.Small.Sums
import NistP.Small.Check.Plan
import NistP.Small.Meaning
import NistP.Small.Call
import Isa.Sym.Sound
import Isa.Sym.ValidLemmas
import NistP.Word.NormSound
/-! # A plan that passes gives a valid contract whose calls mean their lanes -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
open NistP.SmallBase.Trace (Ideal)
variable {q : ℕ} {X : Format q} {D : Ideal} {F : Calls}

theorem getD_range {f : ℕ → W} {k j : ℕ} (h : j < k) : ((List.range k).map f).getD j 0 = f j := by simp [h]

theorem wrap_sat {σ : ℕ → W} : ∀ (a b : List Part) (x : Part) (i : ℕ), Sat F σ i (wrapBody (a ++ x :: b)) →
    ∀ j < x.width, σ (i + (a.map (·.width)).sum + j) = (F.fn x.base (x.args.map σ)).getD j 0
  | [], b, x, i, s, j, hj => by simpa [Atom.eval, Function.comp_def] using s.1 j hj
  | y :: a, b, x, i, s, j, hj => by
    have := wrap_sat a b x _ s.2 j hj
    simpa [Stmt.width, Nat.add_assoc] using this

theorem wrap_wf (n : ℕ) : ∀ (l : List Part) (i : ℕ), n ≤ i → (∀ x ∈ l, ∀ a ∈ x.args, a < n) → wfBody i (wrapBody l) = true
  | [], _, _, _ => rfl
  | x :: r, i, hi, h => by
    simp only [wrapBody, List.map_cons, wfBody, Bool.and_eq_true, Stmt.atoms, List.all_map, List.all_eq_true]
    exact ⟨fun a ha => by have := h x (.head _) a ha; simp [Atom.lt]; omega, wrap_wf n r _ (by omega) fun y hy => h y (.tail _ hy)⟩

theorem Arg.holds_move {x : List W} {a : List ℕ} {A : Arg} {v} (b : A.below a.length) :
    (A.move a).Holds X x v ↔ A.Holds X (a.map (x.getD · 0)) v := by
  have one {i} (h : i < a.length) : (a.map (x.getD · 0)).getD i 0 = x.getD (a.getD i 0) 0 := by simp [h]
  have w {pos : List ℕ} (h : pos.all (· < a.length)) : words x (pos.map (a.getD · 0)) = words (a.map (x.getD · 0)) pos := by
    simp only [words, List.map_map]
    exact List.map_congr_left fun i hi => (one (by simpa using List.all_eq_true.1 h i hi)).symm
  cases A <;> simp only [Arg.move, Arg.Holds, Arg.below, decide_eq_true_eq] at b ⊢
  · rw [w b]
  · rw [w b]
  · rw [one b]

theorem Out.holds_move {y z : List W} {k n : ℕ} {o : Out} {vs r} (b : o.below n) (h : ∀ j < n, y.getD (k + j) 0 = z.getD j 0) :
    o.Holds X z vs r → (o.move k).Holds X y vs r := by
  have w {pos : List ℕ} (c : pos.all (· < n)) : words y (pos.map (k + ·)) = words z pos := by
    simp only [words, List.map_map]
    exact List.map_congr_left fun i hi => h i (by simpa using List.all_eq_true.1 c i hi)
  cases o <;> simp only [Out.move, Out.Holds, Out.below, decide_eq_true_eq] at b ⊢
  · rw [w b]; exact id
  · rw [w b]; exact id
  · rw [h _ b]; exact id

theorem mem_wrapLanes {base} : ∀ {l : List Part} {k L}, L ∈ wrapLanes base k l → ∃ a x b M, l = a ++ x :: b ∧ M ∈ base x.base ∧
    M.ins.all (·.below x.args.length) ∧ M.outs.all (·.below x.width) ∧ M.fixed.all (·.1 < x.args.length) ∧
    L = ⟨M.name, M.ins.map (·.move x.args), M.outs.map (·.move (k + (a.map (·.width)).sum)), M.fixed.map fun e => (x.args.getD e.1 0, e.2)⟩
  | x :: r, k, L, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨M, hM, rfl⟩ := List.mem_map.1 h
      simp only [List.mem_filter, Bool.and_eq_true] at hM
      exact ⟨[], x, r, M, rfl, hM.1, hM.2.1.1, hM.2.1.2, hM.2.2, by simp⟩
    · obtain ⟨a, y, b, M, rfl, h1, h2, h3, h4, rfl⟩ := mem_wrapLanes h
      exact ⟨x :: a, y, b, M, rfl, h1, h2, h3, h4, by simp [Nat.add_assoc]⟩

theorem without_inlines {t all keep} (h : Inlines F t) : Inlines F (without t all keep) := by
  unfold without
  suffices ∀ (l : List ℕ) u, Inlines F u → Inlines F (l.foldl (fun u i => match t.get i with | some f => if keep.contains i then u else u.set i f | none => u) u) from
    this _ _ (Inlines.nil F)
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons i l ih =>
    refine fun u hu => ih _ ?_
    dsimp only
    split
    · split
      · exact hu
      · intro k g e
        rw [Trie.get_set] at e
        split at e
        · cases e; subst_vars; exact h _ _ ‹_›
        · exact hu k g e
    · exact hu

/-- What a judge has to give. -/
def Judged (X : Format q) (D : Ideal) (F : Calls) (f : Fn) (r : List Lane × Fn) : Prop :=
  Means X D (f.eval F) f.outs.length r.1 ∧ ∀ x, f.eval F x = r.2.eval F x

theorem wrapTest_sound {width base t all keep parts f r} (hb : ∀ i, Means X D (F.fn i) (width i) (base i)) (ht : Inlines F t)
    (h : wrapTest width base t all keep parts f = some r) : Judged X D F f r := by
  unfold wrapTest at h
  split at h
  case isFalse => cases h
  rename_i c
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  have e := alike_sound (without_inlines ht) c.2
  refine ⟨fun x L hL fx vs hv => ?_, e⟩
  obtain ⟨a, y, b, M, rfl, h1, h2, h3, h4, rfl⟩ := mem_wrapLanes hL
  have hy := c.1 y (by simp)
  have s := wrap_sat a b y _ ((wrapFn f.nIn (a ++ y :: b)).nodes_sat F x (wrap_wf _ _ _ le_rfl fun z hz => (c.1 z hz).2))
  have ar : y.args.map ((wrapFn f.nIn (a ++ y :: b)).nodes F.fn x) = y.args.map (x.getD · 0) :=
    List.map_congr_left fun i hi => Fn.nodes_in F _ x i (hy.2 i hi)
  have len : f.outs.length = ((a ++ y :: b).map (·.width)).sum := by simpa [Fn.eval, wrapFn] using congrArg List.length (e x)
  intro ds pre o ho
  obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
  have := hb y.base (y.args.map (x.getD · 0)) M h1 (fun e he => by
    have := fx _ (List.mem_map_of_mem he)
    have lt := of_decide_eq_true (List.all_eq_true.1 h4 e he)
    simpa [lt] using this) vs (by
    rw [List.forall₂_map_left_iff] at hv
    exact List.forall₂_of_length_eq_of_get hv.length_eq fun i a b => (Arg.holds_move (List.all_eq_true.1 h2 _ (List.get_mem ..))).1 (hv.get a b)) pre o ho'
  refine Out.holds_move (List.all_eq_true.1 h3 o ho') (fun j hj => ?_) this
  have lt : 0 + (a.map (·.width)).sum + j < ((a ++ y :: b).map (·.width)).sum := by simp; omega
  rw [getD_range (len ▸ lt), getD_range (hy.1 ▸ hj), e, ← ar, ← s j hj]
  simp only [Fn.eval, wrapFn, List.map_map]
  rw [getD_range lt]
  simp [Atom.eval, Nat.add_assoc]

variable {env : Env} {p : Program} {J : Type} {test : J → Trie Fn → Fn → Option (List Lane × Fn)}

structure Done.Good (X : Format q) (D : Ideal) (F : Calls) (env : Env) (p : Program) (d : Done) : Prop where
  uses : ∀ u ∈ d.uses, u.Valid env p F
  same : Inlines F d.same
  lanes : ∀ i k l, d.lanes.get i = some (k, l) → Means X D (F.fn i) k l
  opened : ∀ i ∈ d.opened, i < d.fns.size

theorem Done.units_opened : ∀ {l : List (Job × List ℕ × J)} {d e : Done}, d.units test p l = some e → e.opened = d.opened
  | [], _, _, h => by cases h; rfl
  | u :: r, d, e, h => by
    obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [Done.units_opened h2]
    unfold Done.unit at h1
    split at h1
    · cases h1
    split at h1 <;> cases h1
    rfl

theorem Done.table_get {d : Done} {i : ℕ} {f} (h : d.fns[i]? = some f) : d.table[i]? = some (if i ∈ d.opened then none else some f) := by
  simp [Done.table, h]

theorem Done.units_prefix : ∀ {l : List (Job × List ℕ × J)} {d e : Done}, d.units test p l = some e → ∀ (i : ℕ) f, d.fns[i]? = some f → e.fns[i]? = some f
  | [], _, _, h, _, _, a => by cases h; exact a
  | u :: r, d, e, h, i, f, a => by
    obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine Done.units_prefix h2 i f ?_
    unfold Done.unit at h1
    split at h1
    · cases h1
    split at h1 <;> cases h1
    rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.1 a).1]; exact congrArg some (Array.getElem?_eq_some_iff.1 a).2

theorem Done.units_good (hl : Loaded env p) (hp : ∀ i x, F.pre i x) (ht : ∀ j t f r, Inlines F t → test j t f = some r → Judged X D F f r) :
    ∀ {l : List (Job × List ℕ × J)} {d e : Done}, d.units test p l = some e → Implements F e.table → d.Good X D F env p → e.Good X D F env p
  | [], _, _, h, _, g => by cases h; exact g
  | u :: r, d, e, h, I, g => by
    obtain ⟨d', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine Done.units_good hl hp ht h2 I ?_
    have pf := Done.units_prefix h2
    unfold Done.unit at h1
    split at h1
    · cases h1
    rename_i c f ec
    split at h1 <;> cases h1
    rename_i l w et
    have is := I d.fns.size f (by
      rw [Done.table_get (pf d.fns.size f (by simp)), Done.units_opened h2, if_neg fun c => (g.opened _ c).false])
    have jd := ht _ _ _ _ g.same et
    refine ⟨fun v hv => ?_, fun i k e => ?_, fun i k l e => ?_, fun i hi => by simpa using (g.opened i hi).le.trans_lt (Nat.lt_succ_self _)⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact check_use hl ec (fun v hv => g.uses v (List.mem_filter.1 hv).1) (fun x => (is x).1) fun x h => (is x).2.1 h
      · exact g.uses v hv
    · rw [Trie.get_set] at e
      split at e
      · cases e; subst_vars; exact fun x => (is x).1.trans (jd.2 x)
      · exact g.same i k e
    · rw [Trie.get_set] at e
      split at e
      · cases e; subst_vars; rw [show F.fn d.fns.size = f.eval F from funext fun x => (is x).1]; exact jd.1
      · exact g.lanes i k l e

/-- The unit is valid, for a function that means its lanes. -/
def Ready.Ok (X : Format q) (D : Ideal) (env : Env) (p : Program) (r : Ready) : Prop :=
  ∃ G : List W → List W, Valid env p r.c (fun x => G (x.take r.nArg)) (fun _ => True) ∧ Means X D G r.nOut r.lanes

theorem Done.ready_parts : ∀ (rs : List Ready) (d : Done), (∀ (i : ℕ) f, d.fns[i]? = some f → (rs.foldl Done.ready d).fns[i]? = some f) ∧
    (rs.foldl Done.ready d).fns.size = d.fns.size + rs.length ∧ ∀ i, i ∈ (rs.foldl Done.ready d).opened ↔ i ∈ d.opened ∨ d.fns.size ≤ i ∧ i < d.fns.size + rs.length
  | [], d => by simp
  | r :: rs, d => by
    obtain ⟨a, b, c⟩ := Done.ready_parts rs (d.ready r)
    simp only [Done.ready, Array.size_push, List.mem_cons] at a b c
    refine ⟨fun i f e => a i f ?_, b.trans (by simp; omega), fun i => (c i).trans ?_⟩
    · rw [Array.getElem?_push_lt (Array.getElem?_eq_some_iff.1 e).1]; exact congrArg some (Array.getElem?_eq_some_iff.1 e).2
    · by_cases m : i ∈ d.opened <;> simp [m]; omega

theorem Done.ready_good : ∀ (rs : List Ready) (d : Done), d.Good X D F env p → (∀ k (h : k < rs.length), Valid env p rs[k].c (fun x => F.fn (d.fns.size + k) (x.take rs[k].nArg)) (fun _ => True) ∧
      Means X D (F.fn (d.fns.size + k)) rs[k].nOut rs[k].lanes) → (rs.foldl Done.ready d).Good X D F env p
  | [], _, g, _ => g
  | r :: rs, d, g, h => by
    refine Done.ready_good rs _ ⟨fun v hv => ?_, g.same, fun i k l e => ?_, fun i hi => ?_⟩ fun k hk => ?_
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact (h 0 (by simp)).1.mono (fun _ _ => trivial) fun _ _ => rfl
      · exact g.uses v hv
    · simp only [Done.ready, Trie.get_set] at e
      split at e
      · cases e; subst_vars; exact (h 0 (by simp)).2
      · exact g.lanes i k l e
    · simp only [Done.ready, Array.size_push, List.mem_cons] at hi ⊢
      rcases hi with rfl | hi
      · omega
      · have := g.opened i hi; omega
    · rw [show (d.ready r).fns.size + k = d.fns.size + (k + 1) by simp [Done.ready]; omega]; exact h (k + 1) (by simpa using hk)

/-- STATUS: if the units pass, there is a meaning of all functions under which they are valid and mean their lanes. -/
theorem plan_sound (hl : Loaded env p) {bases : List Fn} {rs : List Ready} {l : List (Job × List ℕ × J)} {d : Done} (h : (Done.start bases rs).units test p l = some d) (ok : d.ok)
    (hr : ∀ r ∈ rs, r.Ok X D env p)
    (ht : ∀ F, (∀ (i : ℕ) f, bases[i]? = some f → ∀ x, F.fn i x = f.eval F x) → ∀ j t f r, Inlines F t → test j t f = some r → Judged X D F f r) :
    ∃ F : Calls, (∀ i x, F.pre i x) ∧ d.Good X D F env p := by
  simp only [Done.ok, Bool.and_eq_true] at ok
  choose G hG using fun k : Fin rs.length => hr rs[k] (List.getElem_mem _)
  let F := close ⟨fun i => if h : i - bases.length < rs.length then G ⟨_, h⟩ else fun _ => [], fun _ _ => True⟩ 0 d.table
  have I : Implements F d.table := close_implements _ _ ok.1
  have hp : ∀ i x, F.pre i x := I.pre_all ok.1 ok.2 fun i hi x => by rw [(close_open _ _ i hi).2]; trivial
  obtain ⟨r1, r2, r3⟩ := Done.ready_parts rs { fns := bases.toArray, same := Trie.ofList bases }
  simp only [List.size_toArray, List.not_mem_nil, false_or] at r1 r2 r3
  replace r3 : ∀ i, i ∈ d.opened ↔ bases.length ≤ i ∧ i < bases.length + rs.length := fun i => by rw [Done.units_opened h]; exact r3 i
  have hb : ∀ (i : ℕ) f, bases[i]? = some f → ∀ x, F.fn i x = f.eval F x := fun i f e x =>
    (I i f (by
      have := (List.getElem?_eq_some_iff.1 e).1
      rw [Done.table_get (Done.units_prefix h i f (r1 i f (by simpa using e))), if_neg fun c => by have := (r3 i).1 c; omega]) x).1
  refine ⟨F, hp, Done.units_good hl hp (ht F hb) h I (Done.ready_good rs _
    ⟨nofun, fun i g e => hb i g (by simpa [Trie.get_ofList] using e), fun i k l e => by simp at e, nofun⟩ fun k hk => ?_)⟩
  have : F.fn (bases.length + k) = G ⟨k, hk⟩ := by
    have lt : bases.length + k < (Done.start bases rs).fns.size := by rw [Done.start, r2]; omega
    rw [(close_open _ _ _ fun f e => ?_).1]
    · simp [hk]
    · rw [Done.table_get (Done.units_prefix h _ _ (Array.getElem?_eq_getElem lt)), if_pos ((r3 _).2 (by omega))] at e; cases e
  simpa [this] using hG ⟨k, hk⟩

/-- STATUS: a whole call that the check accepts is valid, opens and returns as the convention asks, and its units mean their lanes. -/
theorem Done.whole_sound (hl : Loaded env p) {d : Done} (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) {A g steps c f} (h : d.whole p A g steps = some (c, f)) :
    Valid env p c (f.eval F) (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
      ∀ i args k, .app i args k ∈ f.body → Means X D (F.fn i) k (d.means i) := by
  unfold Done.whole at h
  split at h
  case h_2 => cases h
  rename_i ec
  split at h <;> cases h
  rename_i k
  simp only [Bool.and_eq_true, Done.calls, List.all_eq_true] at k
  refine ⟨(check_sound hl ec fun u hu => G.uses u (List.mem_reverse.1 hu)).mono (fun x _ s hs => ?_) fun _ _ => rfl, k.1.2, k.2, fun i args n hs => ?_⟩
  · have := k.1.1 s hs
    cases s <;> first | trivial | exact hp _ _ | cases this
  · have := k.1.1 _ hs
    unfold Done.means
    cases e : d.lanes.get i with
    | none => exact fun _ _ h => nomatch h
    | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ G.lanes i r.1 r.2 e

end NistP.Small
