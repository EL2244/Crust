import Rep3.Protocol.ValueSharing
namespace Faest.Rep3.Three
namespace Val
open Paths
variable {F : Full} {C : Choice} {P : Program} {B r : Nat}

theorem slips_succ (n) : (F.slips (r + 1)).1 n = (F.slips r).1 n + unpack (Paths.productsOf (F.op r)) (F.errors r) n := by
  rw [Full.slips]; cases F.op r <;> simp only [Paths.productsOf, unpack, K.add_zero]

theorem slips_fresh {n} (h : n ∉ (made (F.path.take r)).map (·.name)) : (F.slips r).1 n = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [made_succ, List.map_append, List.mem_append, not_or] at h
    rw [slips_succ, ih h.1, unpack_of_not_mem h.2, K.add_zero]

theorem slips_clean (h : F.Clean r) : (F.slips r).1 = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext n
    rw [slips_succ, ih fun s ps sh l => h s ps sh (by omega), K.zero_add]
    cases e : F.op r with
    | layer ps sh =>
      by_cases m : n ∈ ps.map (·.name)
      · obtain ⟨p, x, rfl⟩ := List.mem_map.1 m; exact h r ps sh (by omega) e p x
      · exact unpack_of_not_mem m _
    | _ => rfl

theorem quiet_check (p ps) : ∀ op ∈ Plan.ops p ps, Quiet op ∧ ∀ all x, op ≠ .opening all x := by
  simp only [ops_eq, List.forall_mem_map, checkOp]
  intro k _; repeat' split
  all_goals exact ⟨trivial, nofun⟩

theorem quiet_open (a all x) : ∀ op ∈ syncOps a ++ [.opening all x], Quiet op := by
  rcases syncOps_cases a with e | e <;> simp [e, Quiet]

section
variable (g : F.Good C P B) {a b : List Instr} {i : Instr}
include g

theorem op_pos (h : follow C.listing F.out.1 = a ++ i :: b) {k} (l : k < (C.settings.ops a i).length) :
    F.op (pos C.settings P.inputs a + k) = opAt (C.settings.ops a i) k := by
  rw [Full.op, g.path, Choice.path, h, opAt_pos _ _ _ _ _ l]

theorem clear_within (h : follow C.listing F.out.1 = a ++ i :: b) (q : ∀ op ∈ C.settings.ops a i, Quiet op) {k}
    (l : k ≤ (C.settings.ops a i).length) (ag : F.agreed (pos C.settings P.inputs a + k) = true) :
    clear F (pos C.settings P.inputs a + k) = clear F (pos C.settings P.inputs a) ∧
    (F.slips (pos C.settings P.inputs a + k)).1 = (F.slips (pos C.settings P.inputs a)).1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have ih := ih (by omega) (agreed_le ag)
    rw [← ih.1, ← ih.2]
    exact clear_quiet g ag (op_pos g h l ▸ q _ (opAt_mem l))

theorem sol {coin : Nat → K → Prop} (hc : ∀ r j, F.op r = .random (.coin j) .F2 → coin j (Subfield.F2.decode (F.drawn r)))
    (h : follow C.listing F.out.1 = a ++ b) (ag : F.agreed (pos C.settings P.inputs a) = true) :
    Sol (fun i => (F.inputs P i).getLsbD) coin a (clear F (pos C.settings P.inputs a)) (F.slips (pos C.settings P.inputs a)).1 := by
  induction a using snoc_ind generalizing b with
  | nil => exact ⟨clear_input g ag, nofun, nofun, nofun, nofun⟩
  | snoc a i ih =>
    rw [pos_snoc] at ag ⊢
    rw [List.append_assoc, List.singleton_append] at h
    have ih := ih h (agreed_le ag)
    have wf := h ▸ g.wellFormed
    have ok := wf.allowed a i b rfl
    have quiet q := clear_within g h q (Nat.le_refl _) ag
    have op l := op_pos g h (k := 0) l
    have fresh (n) := slips_fresh (F := F) (r := pos C.settings P.inputs a) (n := n)
    rw [g.path, Choice.path, h, take_pos, made_path] at fresh
    generalize pos C.settings P.inputs a = r at *
    have random (w G) (e : F.op r = .random w G) (no : ¬ Defined P.inputs a w) (h1 : ∀ i j, Wire.input i j ≠ w) (h2 : ∀ n, Wire.result n ≠ w) (v) :
        Sol (fun i => (F.inputs P i).getLsbD) coin a ((clear F r).set w v) (F.slips (r + 1)).1 :=
      ih.keep wf ⟨fun x d => ite_eq_right fun (e : x = w) => no (e ▸ d), fun _ _ => rfl⟩ (fun i j => ite_eq_right (h1 i j))
        fun p _ => ⟨ite_eq_right (h2 _), by rw [slips_succ, e]; exact K.add_zero _⟩
    cases i with
    | coin j =>
      have e : F.op r = .random (.coin j) .F2 := op Nat.one_pos
      show Sol _ _ _ (clear F (r + 1)) (F.slips (r + 1)).1
      rw [clear_random g ag e]
      have k := random _ _ e ok.2 nofun nofun
      exact (k _).append ⟨(k _).1, by simpa [State.set] using hc r j e, by simp, nofun, nofun⟩
    | mask n G =>
      have e : F.op r = .random (.mask n) G := op Nat.one_pos
      show Sol _ _ _ (clear F (r + 1)) (F.slips (r + 1)).1
      rw [clear_random g ag e]
      have k := random _ _ e ok nofun nofun
      exact (k _).append ⟨(k _).1, by simp, by simp +contextual [State.set], nofun, nofun⟩
    | layer ps =>
      have e : F.op r = .layer ps (C.settings.manner a) := op Nat.one_pos
      show Sol _ _ _ (clear F (r + 1)) (F.slips (r + 1)).1
      obtain ⟨val, pub⟩ := layer_other g ag e
      have ne (q) (m : q ∈ products a) (p) (k : p ∈ ps) : q.name ≠ p.name := by
        have := wf.names
        rw [products_append, List.map_append, List.nodup_append] at this
        exact this.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem (by simp [Instr.products, k]))
      have same : Same P.inputs a (clear F (r + 1)) (clear F r) :=
        ⟨fun w d => val w fun p k x => by subst x; obtain ⟨q, m, x, _⟩ := d; exact ne q m p k x,
         fun n ⟨q, m, x, _⟩ => x ▸ pub _ (ne q m)⟩
      have k := ih.keep (e' := (F.slips (r + 1)).1) wf same (fun _ _ => val _ fun _ _ => nofun) fun q m =>
        ⟨val _ fun p k x => ne q m p k (Wire.result.inj x), by
          rw [slips_succ, e, Paths.productsOf, unpack_of_not_mem fun x => have ⟨p, k, x⟩ := List.mem_map.1 x; ne q m p k x.symm, K.add_zero]⟩
      have new (p) (m : p ∈ ps) := layer_new g ag e m (fun l x => ((ok p m).1 l x).1) fun x => ih.mask _ _ ((ok p m).2 x)
      refine k.append ⟨k.1, by simp, by simp, fun p m => ?_, fun p m x => ?_⟩ <;> simp [Instr.products] at m
      · rw [(new p m).1, same.value (ok p m), slips_succ, e, fresh _ fun x => have ⟨q, k, x⟩ := List.mem_map.1 x; ne q k p m x, K.zero_add,
          Paths.productsOf]
      · rw [(new p m).1, (new p m).2 x, val (.mask _) fun _ _ => nofun]
    | check =>
      have q := quiet fun op m => (quiet_check _ _ op m).1
      rw [q.1, q.2]; exact ih.append ⟨ih.1, by simp, by simp, nofun, nofun⟩
    | opening x | give x =>
      have q := quiet (quiet_open _ _ _)
      rw [q.1, q.2]; exact ih.append ⟨ih.1, by simp, by simp, nofun, nofun⟩

end

/-! ## A check -/

/-- The first `k` steps of reshares are done. -/
structure Done (F : Full) (p : Plan) (ps : List Product) (k r : Nat) : Prop where
  operands : ∃ s : State, ∀ t, F.memory r (.x t) = Memory.load ps (· s) (.x t) ∧ F.memory r (.y t) = Memory.load ps (· s) (.y t)
  z : ∀ t, F.memory r (.z t) = F.memory r (.x t) * F.memory r (.y t) + (F.slips r).2 (.z t)
  reshared : ∀ s slot, s < k → s ≤ p.folds.length → slot ∈ p.slots s →
    F.memory r (.reshared s slot) = inner (p.sum (F.tosses r) s slot) (F.memory r) + (F.slips r).2 (.reshared s slot)

section
variable (g : F.Good C P B) {p : Plan} {ps : List Product} (cf : CheckFacts p ps) {k : Nat}
include cf

theorem inner_same {T s slot} {M N : Memory} (l : s ≤ p.folds.length) (m : slot ∈ p.slots s) (h : ∀ t, M (.x t) = N (.x t) ∧ M (.y t) = N (.y t))
    (k : s = p.folds.length → ∀ l, M (.part l) = N (.part l)) : inner (p.sum T s slot) M = inner (p.sum T s slot) N :=
  total_congr fun q x => by have := cf.sumReads T s slot M N l m h k q x; rw [this.1, this.2]

include g

theorem Done.toss (d : Done F p ps k r) (e : F.op r = .toss p k) (a : F.agreed (r + 1) = true) : Done F p ps k (r + 1) := by
  have hm : F.memory (r + 1) = F.memory r := by funext c; simp only [memory_eq, next0, next1 g a, next2, e, Hand.update]
  have hs : F.slips (r + 1) = F.slips r := by simp only [Full.slips, e]
  refine ⟨hm ▸ d.1, by rw [hm, hs]; exact d.2, fun s slot l => ?_⟩
  rw [hm, hs, cf.sumTosses (F.tosses (r + 1)) (F.tosses r) s fun t x => by
    simp only [tosses_eq, next2, e, Hand.update]; exact ite_eq_right (by omega)]
  exact d.3 s slot l

theorem Done.parts (d : Done F p ps p.folds.length r) (e : F.op r = .parts p) (a : F.agreed (r + 1) = true) :
    Done F p ps p.folds.length (r + 1) := by
  have hm (c) (h : ∀ l, c ≠ .part l) : F.memory (r + 1) c = F.memory r c := by
    cases c <;> first | exact absurd rfl (h _) | simp only [memory_eq, next0, next1 g a, next2, e, Hand.update]
  have hs : F.slips (r + 1) = F.slips r := by simp only [Full.slips, e]
  have ht : F.tosses (r + 1) = F.tosses r := by simp only [tosses_eq, next2, e, Hand.update]
  refine ⟨by simpa [hm] using d.1, by simpa [hm, hs] using d.2, fun s slot l l' m => ?_⟩
  rw [hm (.reshared s slot) nofun, hs, ht, inner_same cf (N := F.memory r) l' m (by simp [hm]) (by omega)]
  exact d.3 s slot l l' m

theorem Done.reshare (d : Done F p ps k r) (e : F.op r = .reshare p k) (a : F.agreed (r + 1) = true) : Done F p ps (k + 1) (r + 1) := by
  have hm (c) (h : ∀ slot, c ≠ .reshared k slot) : F.memory (r + 1) c = F.memory r c ∧ (F.slips (r + 1)).2 c = (F.slips r).2 c := by
    rcases c with _ | _ | _ | ⟨s, slot⟩ | _ <;> simp only [memory_eq, next0, next1 g a, next2, e, Hand.update, Full.slips, and_self]
    simp only [ite_eq_right fun x : s = k => h slot (x ▸ rfl), and_self]
  have ht : F.tosses (r + 1) = F.tosses r := by simp only [tosses_eq, next2, e, Hand.update]
  refine ⟨by simpa [hm] using d.1, by simpa [hm] using d.2, fun s slot l l' m => ?_⟩
  rw [ht, inner_same cf (N := F.memory r) l' m (by simp [hm]) (by simp [hm])]
  by_cases x : s = k
  · subst x; exact memory_reshare g a e m (cf.sumAdditive _ _ _)
  · have := hm (.reshared s slot) (by simp [x])
    rw [this.1, this.2]; exact d.3 s slot (by omega) l' m

end

theorem facts (hc : CheckStep) (g : F.Good C P B) {p} (e : F.op r = .verify p) :
    ∃ b ps, CheckAt F.path b p ps ∧ r = b + 2 * p.folds.length + 5 ∧ CheckFacts p ps :=
  have ⟨b, k, x⟩ := g.shape.verify e
  ⟨b, _, k.toCheckAt, x, hc _ _ k.valid⟩

theorem hasErrors (g : F.Good C P B) {b p ps} (k : CheckAt F.path b p ps) (cf : CheckFacts p ps) (hr : r = b + 2 * p.folds.length + 5)
    (ag : F.agreed r = true) : p.HasErrors ps (F.tosses r) (F.memory r) (F.slips r).2 := by
  subst hr
  have e : F.op b = _ := k.load
  have d0 : Done F p ps 0 (b + 1) := by
    obtain ⟨x, y, h, hb, hp⟩ := g.place e (by have := k.lt; omega)
    have s := sol g (coin := fun _ _ => True) (fun _ _ _ => trivial) h (agreed_le ag)
    rw [← hb] at s
    have mem {q} (m : q ∈ ps) : q ∈ products x := unchecked_sub (hp ▸ m)
    have hm := memory_load g (agreed_le ag) e fun q m l o => ((fine (h ▸ g.wellFormed) (mem m)).1 l o).1
    refine ⟨⟨clear F b, by simp [hm]⟩, fun t => ?_, fun _ _ l => by omega⟩
    simp only [hm, Full.slips, e, Memory.load]
    rcases m : ps[t]? with _ | q
    · simp
    · simp only [Option.elim, s.result q (mem (List.mem_of_getElem? m)), Product.value]
      exact (by clear hm mem s m; grind : ∀ a b c : K, a + b + c + b = a + c) _ _ _
  have d (s) (l : s ≤ p.folds.length) : Done F p ps s (b + 2 * s + 2) := by
    induction s with
    | zero => exact d0.toss g cf k.firstToss (agreed_le ag)
    | succ s ih =>
      have e1 := k.reshare (s := s) (by omega)
      have e2 := k.toss (s := s + 1) (by omega)
      rw [reshareAt, ite_eq_left (by omega)] at e1
      rw [tossAt, ite_eq_left l] at e2
      exact ((ih (by omega)).reshare g cf e1 (agreed_le ag)).toss g cf e2 (agreed_le ag)
  have e1 := k.reshare (Nat.le_refl _)
  rw [reshareAt, ite_eq_right (by omega)] at e1
  have d := (((d _ (Nat.le_refl _)).parts g cf k.parts (agreed_le ag)).reshare g cf e1 (agreed_le ag)).toss g cf k.lastToss ag
  exact ⟨d.1, d.2, fun s slot l => d.3 s slot (by omega) l⟩

/-! ## Step V5 -/

def entry (p : Plan) (T : Tosses) (l : Nat) : Secret := (p.revealed T).getD l fun _ => 0

theorem element_verify (me : Me) (p l) : element (me.toPrev (.verify p)) l = toShamir (me.shares (entry p me.own.tosses l)) := by
  simp only [Me.toPrev, element_elements, entry, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (p.revealed me.own.tosses)[l]? <;> simp [Me.shares, toShamir]

theorem entry_additive {p ps} (cf : CheckFacts p ps) (T l) : (entry p T l).Additive := by
  rw [entry, List.getD_eq_getElem?_getD]
  cases h : (p.revealed T)[l]? with
  | none => exact fun _ _ => (K.add_zero _).symm
  | some f => exact cf.revealedAdditive T f (List.mem_of_getElem? h)

theorem defect_iff {p ps} (cf : CheckFacts p ps) {T M} {v : Nat → K} (h : ∀ l, l < 2 * p.length + 1 → v l = entry p T l M) :
    (v (2 * p.length) = total (List.range p.length) fun l => v l * v (p.length + l)) ↔ p.defect T M = 0 := by
  have n := cf.length T
  simp only [entry, Plan.revealed] at h
  rw [Plan.defect]
  generalize p.claim T p.folds.length = c at *
  rw [← n] at h ⊢
  have u : c.uv = (List.range c.uv.length).map (pairAt c.uv) := List.ext_getElem (by simp) fun i a _ => by simp [pairAt, a]
  have : inner c.uv M = total (List.range c.uv.length) fun l => v l * v (c.uv.length + l) := by
    rw [inner, congrArg (total · _) u, total_map]
    refine total_congr fun l m => ?_
    have m := List.mem_range.1 m
    rw [h l (by omega), h _ (by omega)]
    simp [pairAt, m, List.getElem?_append, Nat.not_lt.2 (Nat.le_add_right _ l)]
  rw [← this, show v (2 * c.uv.length) = c.c M by rw [h _ (by omega)]; simp [Nat.two_mul]]
  clear this u h n cf; grind

theorem passes_iff {me : Me} {p a b} (s : me.Sized (.verify p)) (la : a.length = 128 * (2 * p.length + 1)) (lb : b.length = 128 * (2 * p.length + 1)) :
    ∃ v : Nat → K, (∀ l, v l = element (me.toPrev (.verify p)) l + element a l + element b l) ∧ (me.passes (.verify p) a b = true ↔
      (∀ l, l < 2 * p.length + 1 → element (me.toPrev (.verify p)) l + K.g * element b l + K.g * K.g * element a l = 0) ∧
      v (2 * p.length) = total (List.range p.length) fun l => v l * v (p.length + l)) := by
  have lm : (me.toPrev (.verify p)).length = 128 * (2 * p.length + 1) := s.toPrev
  refine ⟨element (me.toPrev (.verify p) ⊻ a ⊻ b), fun l => by rw [element_xor (by simp [*]), element_xor (by simp [*])], ?_⟩
  simp only [Me.passes, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  simp only [Me.value, Me.toNext]

theorem accepts (hc : CheckStep) (g : F.Good C P B) {p i m} (e : F.op r = .verify p) (lm : m.length = 128 * (2 * p.length + 1))
    (ok : (F.line i r).accepts m = true) : p.defect (F.tosses r) (F.memory r) = 0 := by
  obtain ⟨_, ps, _, _, cf⟩ := facts hc g e
  have sl := e ▸ g.leftSized r
  have sr := e ▸ g.rightSized r
  unfold Full.line at ok
  split at ok
  · cases ok
  rename_i live
  have a : F.agreed r = true := by simp [Full.dead, e] at live; exact live.1
  split at ok
  · simp only [Full.leftLine, Me.accepts, e, Bool.and_eq_true, Me.toNext] at ok
    obtain ⟨v, hv, k⟩ := passes_iff sl sr.toPrev lm
    obtain ⟨tw, eq⟩ := k.1 ok.2
    refine (defect_iff cf fun l x => ?_).1 eq
    have tw := tw l x
    rw [hv, ← shares_sum (entry_additive cf _ l)]
    simp only [element_verify, left_eq, right_eq g a, Me.shares, toss1 g a, ← tosses_eq] at tw ⊢
    exact shamir_left tw
  · simp only [Full.rightLine, e, Bool.and_eq_true] at ok
    obtain ⟨v, hv, k⟩ := passes_iff sr lm sl.toPrev
    obtain ⟨tw, eq⟩ := k.1 ok.2
    refine (defect_iff cf fun l x => ?_).1 eq
    have tw := tw l x
    rw [hv, ← shares_sum (entry_additive cf _ l)]
    simp only [element_verify, left_eq, right_eq g a, Me.shares, toss1 g a, ← tosses_eq] at tw ⊢
    exact shamir_right tw

/-! ## Openings -/

def earlier (i : Party) (l : List Op) (o : Result) : Result := l.foldl (fun o op => op.record (fit ((op.shows i).getD 0) []) o) o

theorem earlier_append (i a b o) : earlier i (a ++ b) o = earlier i b (earlier i a o) := List.foldl_append ..
theorem earlier_sync (i a o) : earlier i (syncOps a) o = o := by rcases syncOps_cases a with e | e <;> rw [e] <;> rfl

theorem earlier_none {i l o} (h : ∀ op ∈ l, ∀ all x, op ≠ Op.opening all x) : earlier i l o = o := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    have ih := ih fun op m => h op (.tail _ m)
    cases op <;> first | exact absurd rfl (h _ (.head _) _ _) | exact ih

theorem earlier_path (S : Settings) (inputs i a) : (earlier i (S.path inputs a) ([], [])).1.length = (a.map (·.opens.length)).sum ∧
    (earlier i (S.path inputs a) ([], [])).2.length = (a.map fun x => (x.gives i).length).sum := by
  induction a using snoc_ind with
  | nil => exact ⟨rfl, rfl⟩
  | snoc a x ih =>
    simp only [path_snoc, earlier_append, List.map_append, List.sum_append, ← ih.1, ← ih.2]
    generalize earlier i (S.path inputs a) _ = o
    cases x with
    | check => rw [Settings.ops, earlier_none fun op m => (quiet_check _ _ op m).2]; exact ⟨rfl, rfl⟩
    | opening x => rw [Settings.ops, earlier_append, earlier_sync]; simp [earlier, Op.record, Op.shows, Instr.opens, Instr.gives]
    | give x =>
      rw [Settings.ops, earlier_append, earlier_sync]
      cases e : x i <;> simp [earlier, Op.record, Op.shows, Instr.opens, Instr.gives, e]
    | _ => exact ⟨rfl, rfl⟩

theorem opens (g : F.Good C P B) {coins : BitVec P.coins} (hc : F.HasCoins coins.getLsbD) (ho : F.out.1 = (P.run (F.inputs P) coins).opened)
    {all x} (i) (e : F.op r = .opening all x) (ag : F.agreed r = true) (cl : F.Clean r) :
    F.secret r i = target F.path i ((P.run (F.inputs P) coins).to i) r := by
  obtain ⟨a, ins, b, h, hr, kind⟩ := g.place e (lt_of_opAt e nofun)
  have ops : C.settings.ops a ins = syncOps a ++ [.opening all x] := by rcases kind with ⟨y, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have wf := h ▸ g.wellFormed
  have av : ∀ l ∈ (x i).getD [], l.Available P.inputs a := by
    have ok := wf.allowed a ins b rfl
    rcases kind with ⟨y, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ok.2
    · exact ok.2 i
  have s := sol g (coin := fun j v => v = .ofBool (coins.getLsbD j)) (fun r j e => by rw [hc r j _ e, Subfield.decode_F2]; rfl) h (agreed_le ag)
  have q := clear_within g h (ops ▸ quiet_open _ _ _) (k := (syncOps a).length) (by simp [ops]) (hr ▸ ag)
  rw [← q.1, ← q.2, ← hr, slips_clean cl] at s
  have sec : F.secret r i = readBits ((x i).getD []) (clear F r) := by
    show (s0 F r).secret i _ ⊻ (s1 F r).secret i _ ⊻ (s2 F r).secret i _ = _
    simp only [e, Hand.secret, map_xor, ← K.bit_add]
    exact List.map_congr_left fun l m => by rw [get_sum g ag (av l m).1]
  have run := g.valid.listing.computes (F.inputs P) coins fun n => (clear F r).val (.mask n)
  have sp := run_split _ _ C.listing _ ((congrArg (follow C.listing ·.opened) run).trans (ho ▸ h))
  rw [run] at sp
  have tk : F.path.take r = C.settings.path P.inputs a ++ syncOps a := by
    rw [g.path, Choice.path, h, path_append, Settings.opsFrom, ops, ← List.append_assoc, ← List.append_assoc, List.append_assoc (_ ++ _)]
    exact List.take_left' (by simp [hr, pos])
  have el := earlier_path C.settings P.inputs i a
  rw [← earlier_sync i a (earlier ..), ← earlier_append, ← tk, earlier] at el
  rw [sec, ← (s.same wf).bits av]
  simp only [target, el.1, el.2, show opAt F.path r = _ from e]
  rcases kind with ⟨y, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sp.1.symm
  · refine (sp.2 i).symm.trans (congrArg (fit · _) ?_)
    simp only [Instr.gives, Op.shows]; cases x i <;> rfl

end Val

theorem valueStep (hc : CheckStep) : ValueStep := fun F _ _ _ g =>
  { hidden := fun _ a => Val.hidden g a
    pub := fun _ a => ⟨Val.pub0 g a, Val.pub1 g a⟩
    errors := fun b r p ps e v hr a => by
      obtain ⟨b', ps', k, hr', cf⟩ := Val.facts hc g v
      obtain rfl : b' = b := by omega
      cases k.load.symm.trans e
      exact Val.hasErrors g k cf hr a
    accepts := fun _ _ _ _ => Val.accepts hc g
    opens := fun _ c o _ _ _ i => Val.opens g c o i }

end Faest.Rep3.Three
