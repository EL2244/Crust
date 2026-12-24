import Transfer.WaysCheck
import Transfer.Small
import NistP.Small.A64.Returned
import NistP.Small.RoutineA64.Sound
/-! # The way of a call through the guards -/
namespace Compose.Arm
open NistP Isa Isa.Core Isa.Sym NistP.Small NistP.Small.A64
open Isa.A64 (xLoc spLoc)
variable [Routines] {env : Env} {Z : Plan} {p q v : Program} {sym : Sym → W} {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d d₀ : Done} {g : Small.Call}

/-- From all states in which the call g on p begins, the guarded text of q gets to autiasp. -/
def Comes (Z : Plan) (p q : Program) (sym : Sym → W) (g : Small.Call) (dit : W) (ov : Bool) : Prop := (g.entry ∈ Z.entries ∧ Z.sites.any (·.back == g.entry) = false) ∧
  ∀ c β x s, g.opens (aapcs dit) p.data.length c → Lay ov (bare sym) p c β → c.Pre (bare sym) p β x s → Arrival Z q sym s

omit [Routines] in
theorem start_place {β rs x y s} {e : Place × Val} (a : e.1 ≠ .reg gS) (b : e.1 ≠ .reg gF) (h : Place.Is env β rs x y s e) : Place.Is env β rs x y (Z.start s) e := by
  obtain ⟨l | _, w⟩ := e
  · simpa only [Place.Is, Plan.start, put, if_neg fun e : l = gS => a (congrArg _ e), if_neg fun e : l = gF => b (congrArg _ e)] using h
  · exact h

theorem gets_sound (hl : Loaded (envOf (Z.guarded q) sym) (Z.guarded q)) (e : q.data = p.data) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F (envOf (Z.guarded q) sym) (Z.guarded q)) {ov x dit}
    (h : gets Z (Z.guarded q) p d ov x g dit) : Comes Z p q sym g dit ov := by
  simp only [gets, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Option.isNone_iff_eq_none, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨dp, en⟩, nb⟩, nS⟩, nF⟩, h⟩ := h
  refine ⟨⟨en, nb⟩, fun c0 β y s o L a u => ?_⟩
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨calls, ex⟩, b30⟩, bsp⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := opened o
  have hu (z) (hz : z ∈ d.uses.reverse) := G.uses z (List.mem_reverse.1 hz)
  have x30 : s.reg (xLoc 30) = y.getD g.nArg 0 := a.3 (.reg (xLoc 30), .inp g.nArg) (by rw [e4]; simp [Call.pre, Call.back, aapcs])
  have sp : s.reg spLoc = β p.data.length + .ofNat 64 g.stack := a.3 (.reg spLoc, .ptr p.data.length (.ofNat 64 g.stack)) (by rw [e4]; exact .head _)
  have dat : (Z.guarded q).data = p.data := e
  have key {b} (sh : c = { c with entry := g.entry, regions := g.regions (aapcs dit) p.data.length, aligns := g.aligns (aapcs dit) p.data.length, pre := ghosts Z p.data.length g ++ (lean g (aapcs dit) p.data.length x.words true 0 d.uses.reverse).pre, pub := b }) :
      c.Pre (envOf (Z.guarded q) sym) (Z.guarded q) β y (Z.start s) ∧ ∀ l, Layout (bare sym) p { c0 with regions := apartFrom l c0.regions } β → Layout (envOf (Z.guarded q) sym) (Z.guarded q) { c with regions := apartFrom l c.regions } β := by
    have r : c.regions = c0.regions := by rw [sh, e2]
    have al : ∀ l, Contract.all { c with regions := l } (Z.guarded q) = Contract.all { c0 with regions := l } p := fun l => by simp only [Contract.all, dat]
    refine ⟨⟨by rw [sh]; exact e1 ▸ a.1, fun j z hz => a.2 j z (dat ▸ hz), fun z hz => ?_⟩, fun l k => ⟨fun j z hz => k.1 j z (dat ▸ hz), by rw [r, al]; exact k.2, by rw [sh]; exact e3 ▸ k.3, by rw [r, al]; exact k.4⟩⟩
    rw [show c.all (Z.guarded q) = c0.all p by simp only [Contract.all, dat, r]]
    rw [sh] at hz
    rcases List.mem_append.1 hz with hz | hz
    · simp only [ghosts, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · simp [Place.Is, Val.Is, Plan.start, put]
      · simp only [Place.Is, Val.Is, Plan.start, put, show gS ≠ gF by decide, if_false, if_true, sp]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' dp
        rw [hk, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    · exact start_place (fun q => by simpa [q] using List.lookup_eq_none_iff.1 nS z hz) (fun q => by simpa [q] using List.lookup_eq_none_iff.1 nF z hz) (place_bare.1 (a.3 z (e4 ▸ lean_pre.1 z hz)))
  suffices ∃ n t es, run (envOf (Z.guarded q) sym) n u (Z.start s) = some (t, es) ∧ c.Post (envOf (Z.guarded q) sym) (Z.guarded q) β y (f.eval F y) (Z.start s) t by
    obtain ⟨n, t, es, r, z⟩ := this
    exact ⟨n, t, es, r, by have := z.1; rwa [ex] at this, (z.2 _ (lookup_mem b30)).trans x30.symm, (z.2 _ (lookup_mem bsp)).trans sp.symm⟩
  cases ov
  · obtain ⟨_, V⟩ := check_sound hl w hu
    obtain ⟨k, l⟩ := key (check_shape w)
    have l := l [] (by simpa [apartFrom, Lay] using L)
    obtain ⟨n, t, r, z, -⟩ := V β y _ u (by simpa [apartFrom] using l) k (calls_pre hp calls y)
    exact ⟨n, t, _, r, z⟩
  · obtain ⟨_, V⟩ := check2_sound hl w hu (calls_pre hp calls)
    simp only [if_true, check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at w
    obtain ⟨_, -, _, -, _, -, _, -, _, ef, -, rfl⟩ := w
    obtain ⟨k, l⟩ := key (shape ef)
    obtain ⟨n, t, r, z, -⟩ := V β y _ u (l _ L.1) (l _ L.2) k
    exact ⟨n, t, _, r, z⟩

omit [Routines] in
theorem only_sub' (a : Instr → Bool) (p : Program) : Sub (only a p) p fun i => ∃ x, p.code[i]? = some x ∧ a x = true := fun i x h => by
  simp only [only, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨y, e, rfl⟩ := h
  cases z : a y
  · exact .inl rfl
  · exact .inr ⟨e, y, e, z⟩
omit [Routines] in
theorem only_len (a : Instr → Bool) (p : Program) : (only a p).code.length = p.code.length := List.length_map ..
omit [Routines] in
theorem guarded_len : (Z.guarded p).code.length = p.code.length := by simp [Plan.guarded]
omit [Routines] in
theorem Inj.of (L : Inj p sym) (e : q.code.length = p.code.length) : Inj q sym := fun i a j b => L i (e ▸ a) j (e ▸ b)
omit [Routines] in
theorem guarded_valid {H c f P} (L : Inj p sym) (S : Sub q p H) (l : q.code.length = p.code.length) (e : q.data = p.data) (h : Valid (envOf (Z.guarded q) sym) (Z.guarded q) c f P) :
    Valid (envOf (Z.guarded p) sym) (Z.guarded p) c f P := valid_up (Inj.of L guarded_len) (Plan.guarded_sub S l) e h

theorem passes_sound (L : Inj p sym) (P : Planned (envOf (Z.guarded (only (offered 0) p)) sym) (Z.guarded (only (offered 0) p)) C R X d) {D ms k run}
    (h : passes Z p (Z.guarded (only (offered 0) p)) (Z.guarded (only (offered 8) p)) (Z.guarded (only (offered 16) p)) (Z.guarded p) U d₀ d D ms k run) :
    ∀ m ∈ ms, Comes Z p (only (offered m.1) p) sym (call p U.F (run (forMode D m.1))) m.2 k.over := fun m hm => by
  obtain ⟨F, hp, G⟩ := P
  replace G : (k.units d).Good X (ideal C R) F (envOf (Z.guarded (only (offered 0) p)) sym) (Z.guarded (only (offered 0) p)) := by
    unfold Kind.units; split_ifs <;> first | exact G | exact ⟨fun u hu => G.uses u (List.mem_filter.1 hu).1, G.same, G.lanes, G.opened⟩
  unfold passes at h
  generalize k.units d = d at G h
  obtain ⟨x, h⟩ := foundOk_elim h
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, u⟩, t⟩ := t
  have I (a) : Inj (Z.guarded (only a p)) sym := Inj.of L (guarded_len.trans (only_len ..))
  obtain ⟨F', hp', G', -⟩ := extend_good (envOf_loaded (I _)) hp G e a b c u
  replace t := t m hm
  replace t : gets Z (Z.guarded (only (offered m.1) p)) p (extend d r) k.over x (call p U.F (run (forMode D m.1))) m.2 := by
    have z (n : ℕ) (a : m.1.testBit 3 = n.testBit 3) (b : m.1.testBit 4 = n.testBit 4) : offered m.1 = offered n := funext fun i => by simp only [offered, a, b]
    cases a : m.1.testBit 3 <;> cases b : m.1.testBit 4 <;> simp only [a, b, if_true, Bool.false_eq_true, if_false] at t
    · rwa [z 0 a b]
    · rwa [z 16 a b]
    · rwa [z 8 a b]
    · rwa [show offered m.1 = fun _ => true from funext fun i => by simp [offered, a, b], (only_all (env := bare sym)).2]
  refine gets_sound (p := p) (C := C) (R := R) (X := X) (envOf_loaded (I _)) rfl hp' ⟨fun z hz => ?_, G'.same, G'.lanes, G'.opened⟩ t
  have := only_sub' (offered 0) (only (offered m.1) p)
  rw [(only_sub (env := bare sym) fun _ h => (offered_zero h).1).2] at this
  exact guarded_valid (Inj.of L (only_len ..)) this ((only_len ..).trans (only_len ..).symm) rfl (G'.uses z hz)

structure Ways (Z : Plan) (p : Program) (U : Setup) (d : Done) (D : Dump) (groups : List (List A64.Mode)) : Prop where
  programs : groups.all fun ms => (numbers' D).all fun i =>
    passes Z p (Z.guarded (only (offered 0) p)) (Z.guarded (only (offered 8) p)) (Z.guarded (only (offered 16) p)) (Z.guarded p) U d d D ms (numbered D i).1 (numbered D i).2
  writers : groups.all fun ms => (writerPrograms D).all fun l =>
    passes Z p (Z.guarded (only (offered 0) p)) (Z.guarded (only (offered 8) p)) (Z.guarded (only (offered 16) p)) (Z.guarded p) U d d D ms public' (writerRun · l)

def RunComes (Z : Plan) (p : Program) (sym : Sym → W) (F : Field) (E : Dump) (m : A64.Mode) (i : ℕ) : Prop := Comes Z p (only (offered m.1) p) sym (call p F (E.run i)) m.2 (E.run i).secret
def AllCome (Z : Plan) (p : Program) (sym : Sym → W) (F : Field) (E : Dump) (m : A64.Mode) : Prop := (∀ i < 19, RunComes Z p sym F E m i) ∧
  ∀ r ∈ ((List.range 4).flatMap E.pieces).map (writerRun E ·.1) ++ (List.range (E.form.size + 1)).map (digestRun E) ++ [wipeRun E], Comes Z p (only (offered m.1) p) sym (call p F r) m.2 false

theorem run_comes {D : Dump} {m : A64.Mode} {F i} (cpu pace) (h : Comes Z p (only (offered m.1) p) sym (call p F ((forMode D m.1).run i)) m.2 (kind D i).over) : RunComes Z p sym F (inMode D m.1 cpu pace) m i := by
  rw [RunComes, call_run, show ((inMode D m.1 cpu pace).run i).secret = (kind D i).over by simp only [inMode, run_with, kind]; split <;> simp [*, secret, public']]
  exact h
theorem some_come (L : Inj p sym) (P : Planned (envOf (Z.guarded (only (offered 0) p)) sym) (Z.guarded (only (offered 0) p)) C R X d) {D : Dump} {groups : List (List A64.Mode)} {l : List ℕ}
    (h : groups.all fun ms => l.all fun i => passes Z p (Z.guarded (only (offered 0) p)) (Z.guarded (only (offered 8) p)) (Z.guarded (only (offered 16) p)) (Z.guarded p) U d₀ d D ms (kind D i) (·.run i)) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, ∀ i ∈ l, RunComes Z p sym U.F (inMode D m.1 cpu pace) m i := fun m hm cpu pace i hi =>
  let ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  run_comes cpu pace (passes_sound L P (List.all_eq_true.1 (List.all_eq_true.1 h ms s) i hi) m hs)
set_option maxRecDepth 8000 in
theorem Ways.come {D : Dump} {groups : List (List A64.Mode)} (h : Ways Z p U d D groups) (L : Inj p sym) (P : Planned (envOf (Z.guarded (only (offered 0) p)) sym) (Z.guarded (only (offered 0) p)) C R X d) :
    ∀ m ∈ groups.flatten, ∀ cpu pace, AllCome Z p sym U.F (inMode D m.1 cpu pace) m := fun m hm cpu pace => by
  obtain ⟨ms, s, hs⟩ := List.mem_flatten.1 hm
  have num (i) (hi : i ∈ numbers' D) := passes_sound L P (List.all_eq_true.1 (List.all_eq_true.1 h.programs ms s) i hi) m hs
  refine ⟨fun i hi => ?_, fun r hr => ?_⟩
  · have := num i (List.mem_append_left _ (List.mem_range.2 hi))
    simp only [numbered, hi, if_true] at this
    exact run_comes cpu pace this
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range] at hr
  rcases hr with (⟨x, hx, rfl⟩ | ⟨n, hn, rfl⟩) | rfl
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    have : x.1 ∈ writerPrograms D := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem hx⟩)
    exact (call_in (writerRun D x.1)).symm ▸ passes_sound L P (List.all_eq_true.1 (List.all_eq_true.1 h.writers ms s) _ this) m hs
  · have := num (100 + n) (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by change n < D.form.size + 1 at hn; omega⟩))
    simp only [numbered, show ¬ 100 + n < 19 by omega, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left] at this
    exact (call_in (digestRun D n)).symm ▸ this
  · have := num 99 (List.mem_append_right _ (List.mem_range'_1.2 ⟨by omega, by omega⟩))
    exact (call_in (wipeRun D)).symm ▸ this

end Compose.Arm
