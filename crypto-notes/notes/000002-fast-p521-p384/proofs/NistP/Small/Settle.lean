import NistP.Small.Check.Silent
import NistP.Small.Early
import NistP.Small.Over
/-! # What a run on public data leaves in the memory -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word SmallBase.Trace

/-- The call returns with the results f x, which depend on the words that it is given only, and what else it leaves in the memory is among them. -/
def Settled (env : Env) (p : Program) (A : Abi) (g : Call) (f : List W → List W) : Prop :=
  ∃ c, Valid env p c f (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.settles p.data.length c ∧ ∀ x, f x = f (words x (List.range g.nArg))

variable {env : Env} {p : Program} {A : Abi} {g : Call}

def word (env : Env) (β : ℕ → W) (x y : List W) : Val → W
  | .c v => v | .ptr b o => β b + o | .code i => env.sym (.code i) | .inp i => x.getD i 0 | .out j => y.getD j 0 | .any => 0 | .low i hi => lowWith (x.getD i 0) hi

omit rt in
/-- STATUS: the memory after the call is a function of the addresses and of the words that the call is given, those of the memory among them. -/
theorem Settled.memory {f} (h : Settled env p A g f) : ∃ c, g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ ∃ J : (ℕ → W) → List W → ℕ → W,
    ∀ β x s u, Layout env p c β → c.Pre env p β x s → ∃ n s' t, run env n u s = some (s', t) ∧ c.Post env p β x (f x) s s' ∧
      ∀ k < memoryWords, CellIs β (c.all p) s'.mem (p.data.length + 2) k (J β (words x (List.range g.nArg)) k) := by
  obtain ⟨c, ⟨T, v⟩, o, r, st, cut⟩ := h
  let b := p.data.length + 2
  refine ⟨c, o, r, fun β x k => match c.post.lookup (.cell b k) with
    | some v => word env β x (f x) v | none => word env β x [] ((g.known.get k).getD (.inp (g.atControl + 1 + k))), fun β x s u L P => ?_⟩
  obtain ⟨n, s', e, post, -⟩ := v β x s u L P trivial
  refine ⟨n, s', _, e, post, fun k hk => ?_⟩
  have is {v y w} (m : (Place.cell b k, v) ∈ c.pre ++ c.post) (h : v.Is env β x y w) : w = word env β (words x (List.range g.nArg)) y v := by
    have := List.all_eq_true.1 st _ m
    have get {i} (hi : i < g.nArg) : (words x (List.range g.nArg)).getD i 0 = x.getD i 0 := getD_range hi
    simp only [b, bne_self_eq_false, Bool.false_or] at this
    cases v <;> first | exact h | cases this | exact h.trans (by simp only [word, get (of_decide_eq_true this)])
  dsimp only
  split <;> rename_i l
  · obtain ⟨a, _, m, -⟩ := List.lookup_eq_some_iff.1 l
    have m : (Place.cell b k, _) ∈ c.post := m ▸ List.mem_append_right _ (.head _)
    obtain ⟨w, a, z⟩ := post.places _ m
    exact cut x ▸ is (List.mem_append_right _ m) a ▸ z
  · simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
    have m : (Place.cell b k, (g.known.get k).getD (.inp (g.atControl + 1 + k))) ∈ c.pre := by
      rw [o.1.2]; unfold Call.pre; iterate 4 apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    obtain ⟨w, a, z⟩ := P.places _ m
    rw [← is (List.mem_append_left _ m) a]
    intro r hr j hj has
    rcases post.mem (addr β b (8 * k + j)) with q | ⟨r', hr', w', o', h', ea, v, mv⟩
    · exact q ▸ z r hr j hj has
    have n1 := L.nowrap r hr
    have n2 := L.nowrap r' (List.mem_append_right _ hr')
    obtain ⟨rb, lo, hi⟩ := has
    have ea := congrArg BitVec.toNat ea
    rw [← show r.base = b from rb] at ea
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at ea
    by_cases eb : r'.base = r.base
    · have : o' / 8 = k := by have := h'.2.2; rw [eb] at ea n2; omega
      exact absurd rfl (List.lookup_eq_none_iff.1 l _ (this ▸ rb ▸ eb ▸ mv) |> bne_iff_ne.1)
    · have := L.sep r' (List.mem_append_right _ hr') r hr w' eb
      have := h'.2
      omega

variable {q : ℕ} {X : Format q} {D : Ideal} {F : Calls}

omit rt in
theorem firstTest_sound {J : Type} {test : J → Trie Fn → Fn → Option (List Lane × Fn)} {j t f r} (h : ∀ f r, test j.2 t f = some r → Judged X D F f r)
    (e : firstTest test j t f = some r) : Judged X D F f r := by
  unfold firstTest at e
  split at e
  case isFalse => cases e
  obtain ⟨r, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨fun x L hL fx vs hv pre o ho => ?_, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
  have m := Out.holds_move (y := (List.range f.outs.length).map ((f.eval F x).getD · 0)) (k := 0) (List.all_eq_true.1 h2 o ho) (fun j hj => by
    rw [Nat.zero_add, getD_range (by omega), getD_range (by simpa [Fn.pick] using hj), pick_eval, getD_range hj]) ((h _ _ e').1 x L h1 fx vs hv pre o ho)
  cases o <;> simpa [Out.move] using m

omit rt in
theorem Done.leaves_sound (hl : Loaded env p) {d : Done} (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) {l n f} (h : d.leaves p A g l n f) :
    Settled env p A g (f.eval F) ∧ ∀ i args k, .app i args k ∈ f.body → Means X D (F.fn i) k (d.means i) := by
  simp only [Done.leaves, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨c, _⟩, e, ⟨⟨⟨⟨rfl, k⟩, o⟩, r⟩, a⟩, s⟩ := h
  refine ⟨⟨c, (check_sound hl e fun u hu => G.uses u (List.mem_reverse.1 hu)).mono (fun x _ => calls_pre hp k x) fun _ _ => rfl, o, r, s, fun x => a ▸ Inv.eval_cut _ x⟩, fun i args n hs => ?_⟩
  have := List.all_eq_true.1 k _ hs
  unfold Done.means
  cases e : d.lanes.get i with
  | none => exact fun _ _ h => nomatch h
  | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ G.lanes i r.1 r.2 e

namespace Inv
variable {t : Table} {j : Job} {c : Contract} {q : Ids}

/-- G gives the tail of a state at which the batches of divsteps end. -/
def Ends (q : Ids) (F : Calls) (N : ℕ) (G : List W → List W) : Prop :=
  ∀ a, ∃ x ∈ paths N, Goes q F (F.fn q.high a) (F.fn q.start a) x.1 x.2 ∧ G a = F.fn (if x.2 then q.tail else q.over) ((F.fn q.pass)^[x.1] (F.fn q.start a))

omit rt in
/-- STATUS: `early_sound` with further results. -/
theorem settled_sound (hl : Loaded env p) (ok : tableOk t) {N k a stop} (hk : Pass.ok k p t a stop) (h : settled p t q N j k c) (len : ∀ y, ((meaning t).fn q.pass y).length = q.w)
    (ls : ∀ y, ((meaning t).fn q.start y).length = q.w) (lh : ∀ y, ((meaning t).fn q.high y).length = q.h) (lt : ∀ (e : Bool) y, ((meaning t).fn (if e then q.tail else q.over) y).length = 9)
    (ids : ∀ i ∈ [q.pass, q.start, q.high, q.test, q.tail, q.over], i < t.length) :
    ∃ G H : List W → List W, Ends q (meaning t) N G ∧ Valid env p c (fun x => H (x.take j.nArg)) (fun _ => True) ∧ ∀ x, ∀ i < 9, (H x).getD i 0 = (G (words x (List.range 9))).getD i 0 := by
  obtain ⟨I, hp⟩ := meaning_ok ok
  have wf : wfTable 0 t := by simp only [tableOk, Bool.and_eq_true] at ok; exact ok.1.1
  generalize meaning t = F at *
  let E : Calls := ⟨fun i => if i = t.length then k.f.eval F else F.fn i, fun _ _ => True⟩
  have low (i) (hi : i < t.length) : E.fn i = F.fn i ∧ E.pre i = F.pre i := ⟨if_neg hi.ne, funext fun x => eq_true (hp i x) ▸ rfl⟩
  have below : ∀ (t : Table) m (i : ℕ) g, wfTable m t → t[i]? = some (some g) → callsBelow (m + i) g.body := fun t => by
    induction t with
    | nil => simp
    | cons o r ih =>
      intro m i g w e
      cases i with
      | zero => cases e; simp only [wfTable, Bool.and_eq_true] at w; exact w.1.2
      | succ i => rw [← Nat.add_assoc, Nat.add_right_comm]; exact ih _ i g (by cases o <;> simp only [wfTable, Bool.and_eq_true] at w; exacts [w, w.2]) e
  have ev (i : ℕ) (g : Fn) (e : t[i]? = some (some g)) : (∀ x, E.fn i x = g.eval E x) ∧ ∀ x, E.pre i x → g.Pre E x := by
    have hi := (List.getElem?_eq_some_iff.1 e).1
    have c := fun x => eval_congr (F := E) (G := F) (below t 0 i g wf e) (fun a ha => low a (by omega)) x
    exact ⟨fun x => by rw [(low i hi).1, (c x).1]; exact (I i g e x).1, fun x _ => (c x).2.2 ((I i g e x).2.1 (hp _ _))⟩
  have inl : InlinesPre E (but t []) := fun i g e => ev i g (pick_get _ _ _ _ _ e).2
  simp only [Pass.ok, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hk
  obtain ⟨⟨⟨⟨kw, kc⟩, ka⟩, g, tg, same⟩, run⟩ := hk
  obtain ⟨_, ⟨_, _⟩, e, z⟩ := along_some run
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z
  obtain ⟨rfl, rfl⟩ := z
  have top (x) : E.fn t.length x = k.f.eval E x := by rw [(eval_congr (G := F) kc nofun x).1]; exact congrFun (if_pos rfl) x
  have use : (k.use t).Valid env p E := check_use hl e nofun top fun x _ => SmallBase.Asm.noAsserts_pre ka _ x
  have tg : t[k.id]? = some (some g) := by cases z : t[k.id]? <;> simp_all [List.getD_eq_getElem?_getD]
  have first : InlinesPre E ((but t []).set k.id (k.first t)) := inl.set ⟨fun x => by
    have S := ((k.first t).nodes_sat E x (by simp only [Pass.first, wfBody, Stmt.atoms, nodes_lt (Nat.zero_add _).le, Bool.and_self])).1
    have ea : seg ((k.first t).nodes E.fn x) 0 k.f.nIn = words x (List.range k.f.nIn) := List.map_congr_left fun i hi => by
      rw [Nat.zero_add]; exact Fn.nodes_in E _ x i (List.mem_range.1 hi)
    simp only [Pass.first, Stmt.Sat, nodes_eval] at S ea
    rw [(ev k.id g tg).1 x, ← alike_sound (fun i g e => (inl i g e).1) same x, pick_eval, eval_cut, ← top, ← ea]
    exact (List.map_congr_left fun i hi => (S i (by have := List.mem_range.1 hi; omega)).symm).trans (nodes_eval ..).symm,
    fun x _ s hs => by cases List.mem_singleton.1 hs; trivial⟩
  simp only [List.forall_mem_cons] at ids
  obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := ids
  have i7 (e : Bool) : E.fn (if e then q.tail else q.over) = F.fn (if e then q.tail else q.over) := by cases e; exacts [(low _ i6).1, (low _ i5).1]
  choose pick mem go using fun a => goes_some (q := q) (F := F) (F.fn q.high a) (F.fn q.start a) N
  simp only [settled, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨pub, h9⟩, w⟩ := h
  choose n y e w using fun x : {x // x ∈ paths N} => along_some (w x x.2)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  have sem (x : {x // x ∈ paths N}) (z) := path_sem (q := q) (F := E) (fun _ _ => trivial) ((low _ i1).1 ▸ len) ((low _ i2).1 ▸ ls) ((low _ i3).1 ▸ lh) h9 x.1.1 x.1.2 (i7 _ ▸ lt _) z
  simp only [Goes, Ids.exits, Ids.cond, (low _ i1).1, (low _ i2).1, (low _ i3).1, (low _ i4).1, i7] at sem
  have cv (x) := covers_sound first (w x).2
  refine ⟨fun a => F.fn (if (pick a).2 then q.tail else q.over) ((F.fn q.pass)^[(pick a).1] (F.fn q.start a)), fun x => (y ⟨_, mem (words x (List.range 9))⟩).2.eval E x,
    fun a => ⟨_, mem a, go a, rfl⟩, ?_, fun x i hi => by dsimp only; rw [← (sem ⟨_, mem _⟩ x).1, (cv _ x).1, pick_eval, getD_range hi]⟩
  have cut (x : List W) : words (c.pub.map (x.getD · 0)) (List.range 9) = words x (List.range 9) := pub ▸ words_range fun i hi => by have := List.mem_range.1 hi; omega
  refine Valid.cases (fun z => (⟨_, mem (words z (List.range 9))⟩ : {x // x ∈ paths N})) fun x => ?_
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, -⟩, -⟩ := w x
  rw [← e1]
  have at' {z : List W} (hz : (⟨_, mem (words (c.pub.map (z.getD · 0)) (List.range 9))⟩ : {x // x ∈ paths N}) = x) : pick (words z (List.range 9)) = x := cut z ▸ congrArg Subtype.val hz
  refine ((check_sound (F := E) hl (e x) (List.forall_mem_singleton.2 use)).weaken e2).mono (fun z hz => (cv x z).2 ((sem x z).2.2 ?_)) fun z hz => ?_
  · have := go (words z (List.range 9))
    rw [at' (e1 ▸ hz.2)] at this
    simpa only [Goes, Ids.exits, Ids.cond] using this
  · dsimp only
    rw [show (⟨_, mem (words (z.take j.nArg) (List.range 9))⟩ : {x // x ∈ paths N}) = x from Subtype.ext (by rw [← at' (e1 ▸ hz.2), words_take h9]),
      eval_cut, eval_cut _ z, e3]
    exact congrArg _ (List.map_congr_left fun i hi => by simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi])

omit rt in
theorem left_sound (hl : Loaded env p) (ok : tableOk t) {N stop} (h : left p t q N j stop c) (len : ∀ y, ((meaning t).fn q.pass y).length = q.w)
    (ls : ∀ y, ((meaning t).fn q.start y).length = q.w) (lh : ∀ y, ((meaning t).fn q.high y).length = q.h) (lt : ∀ (e : Bool) y, ((meaning t).fn (if e then q.tail else q.over) y).length = 9) :
    ∃ H : List W → List W, Valid env p c (fun x => H (x.take j.nArg)) fun _ => True := by
  obtain ⟨I, hp⟩ := meaning_ok ok
  generalize meaning t = F at *
  have inl : InlinesPre F (but t []) := fun i g e => let k := I i g (pick_get _ _ _ _ _ e).2; ⟨fun x => (k x).1, fun x h => (k x).2.1 h⟩
  choose pick mem go using fun a => goes_some (q := q) (F := F) (F.fn q.high a) (F.fn q.start a) N
  simp only [left, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨pub, h9⟩, w⟩ := h
  choose n y e w using fun x : {x // x ∈ paths N} => along_some (w x x.2)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at w
  have sem (x : {x // x ∈ paths N}) (z) := path_sem (q := q) (F := F) hp len ls lh h9 x.1.1 x.1.2 (lt _) z
  have cv (x) := covers_sound inl (w x).2
  refine ⟨fun x => (y ⟨_, mem (words x (List.range 9))⟩).2.eval F x, ?_⟩
  have cut (x : List W) : words (c.pub.map (x.getD · 0)) (List.range 9) = words x (List.range 9) := pub ▸ words_range fun i hi => by have := List.mem_range.1 hi; omega
  refine Valid.cases (fun z => (⟨_, mem (words z (List.range 9))⟩ : {x // x ∈ paths N})) fun x => ?_
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, -⟩, -⟩ := w x
  rw [← e1]
  have at' {z : List W} (hz : (⟨_, mem (words (c.pub.map (z.getD · 0)) (List.range 9))⟩ : {x // x ∈ paths N}) = x) : pick (words z (List.range 9)) = x := cut z ▸ congrArg Subtype.val hz
  refine ((check_sound (F := F) hl (e x) nofun).weaken e2).mono (fun z hz => (cv x z).2 ((sem x z).2.2 ?_)) fun z hz => ?_
  · exact at' (e1 ▸ hz.2) ▸ go (words z (List.range 9))
  · dsimp only
    rw [show (⟨_, mem (words (z.take j.nArg) (List.range 9))⟩ : {x // x ∈ paths N}) = x from Subtype.ext (by rw [← at' (e1 ▸ hz.2), words_take h9]),
      eval_cut, eval_cut _ z, e3]
    exact congrArg _ (List.map_congr_left fun i hi => by simp [List.getD_eq_getElem?_getD, List.mem_range.1 hi])

end Inv
end NistP.Small
