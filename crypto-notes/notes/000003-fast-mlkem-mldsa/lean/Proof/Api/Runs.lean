import Proof.Api.Helpers
/-! # The run of a function of `api.c` -/
namespace PQ.Api
open NistP.Edge PQ.Top

/-- The memory after `seal`, for the tag `c`. -/
def Row.sealed (r : Row) (c res : Nat) (args : List Val) (m : Mem) : Mem :=
  match r.way with
  | .stores j n => match args[j]! with
    | .ptr p => m.write p (if res = 0 then .replicate n (.byte 0) else bytes (le 4 c))
    | _ => m
  | _ => m

/-- `cpu` can be read. -/
def Readable (m : Mem) (args : List Val) : Way → Prop
  | .key j => ∀ p, args[j]? = some (.ptr p) → m.ok p 4 1 = true
  | .state j => ∀ p, args[j]? = some (.ptr p) → m.ok p 220 8 = true
  | _ => True

/-- The key or the hash state lies in one of the first `n` blocks. -/
def Old (n : Nat) (args : List Val) : Way → Prop
  | .key j | .state j | .stores j _ => ∀ p, args[j]? = some (.ptr p) → p.blk < n
  | .given => True

variable {text : Program} {arm : Bool} {r : Row} {X : Outside} {Λ : Leak} {mode cpu : Nat} {args : List Val} {v : Array Val} {m : Mem}

structure Edges (X : Outside) (Λ : Leak) (mode : Nat) : Prop where
  enter : ∀ f ∈ enters, ∀ m, X f [] m = some (.int mode, m) ∧ Λ f [] m = []
  leave : ∀ f ∈ leaves, ∀ s r m, r < 2 ^ 32 → X f [.int s, .int r] m = some (.int r, m) ∧ Λ f [.int s, .int r] m = []

theorem outer_append {A n a b} : outer A n (a ++ b) = outer A n a ++ outer A n b := List.filter_append ..
theorem text_arch : (arch arm text).text = text := by cases arm <;> rfl

theorem Has.common (h : Has text arm r) : ∀ e ∈ Api.helpers, text.funcs.lookup e.1 = some e.2 := fun e k => h.helpers e (List.mem_append_left _ k)

theorem Has.own (h : Has text arm r) : ∀ f ∈ Api.helpers.map (·.1), text.funcs.lookup f ≠ none := fun f k => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 k; simp [h.common e he]

theorem Has.entering (h : Has text arm r) (E : Edges X Λ mode) {f} (k : f ∈ enters) :
    Ev text X Λ (.code (calling f [])) v m (.ok [.int mode]) v m [.call f []] :=
  traced (ev_call .nil (by simp) (.outside (h.edges f (List.mem_append_left _ k)) (E.enter f k m).1)) (by simp [(E.enter f k m).2])

theorem Has.leaving (h : Has text arm r) (E : Edges X Λ mode) {f x y s res} (k : f ∈ leaves) (hx : v[x]? = some (.int s))
    (hy : v[y]? = some (.int res)) (lt : res < 2 ^ 32) :
    Ev text X Λ (.code (calling f [.get x, .get y])) v m (.ok [.int res]) v m [.call f [.int s, .int res]] :=
  traced (ev_call (ev_cons (ev_get hx nofun) (ev_cons (ev_get hy nofun) .nil)) (by simp)
    (.outside (h.edges f (List.mem_append_right _ k)) (E.leave f k s res m lt).1)) (by simp [(E.leave f k s res m lt).2])

theorem masked_bit (c k : Nat) : (c &&& 2 ^ k != 0) = c.testBit k := by
  cases e : c.testBit k
  · rw [show c &&& 2 ^ k = 0 from Nat.eq_of_testBit_eq fun i => by by_cases z : k = i <;> simp_all [Nat.testBit_two_pow]]; rfl
  · exact bne_iff_ne.2 fun z => by simpa [e] using congrArg (·.testBit k) z

theorem Has.enter (h : Has text arm r) (cpu mode : Nat) : let A := arch arm text
    ∃ t, (∀ n, outer A n t = (A.enter cpu).toList.map (.call · [])) ∧ ∀ X Λ v m, Edges X Λ mode → v[r.cpu]? = some (.int cpu) →
      Ev text X Λ (.code (if arm then calling "arm_enter" [.get r.cpu] else calling "fastpq_edge_enter_x86" [])) v m
        (.ok [.int (if (A.enter cpu).isSome then mode else 0)]) v m t := by
  cases arm
  · exact ⟨_, by simp [outer, arch, x86, h.edges _ (.head _)], fun X Λ v m E _ => h.entering E (.head _)⟩
  have f := h.helpers _ (List.mem_append_right _ (.head _))
  have b8 : ((cpu &&& 256 == 0).toNat != 0) = !cpu.testBit 8 := by rw [← masked_bit]; cases e : cpu &&& 256 == 0 <;> simp [bne, e]
  have call {X Λ v m n t} (hv : v[r.cpu]? = some (.int cpu)) (k : Ev text X Λ (.code (if !cpu.testBit 8 then .num 0 else
      .ite (masked 0 512) (calling "fastpq_edge_enter_dit_sb" []) (calling "fastpq_edge_enter_dit" []))) #[.int cpu] m (.ok [.int n]) #[.int cpu] m t) :
      Ev text X Λ (.code (calling "arm_enter" [.get r.cpu])) v m (.ok [.int n]) v m
        (t ++ [.turn (!cpu.testBit 8), .word (cpu &&& 256 == 0).toNat, .call "arm_enter" []]) := by
    have := Ev.inside (v := v) (args := [.int cpu]) f rfl (by decide) (ev_ret (ev_ite (ev_eq (ev_masked rfl)) (b8 ▸ k))) rfl
    rw [Mem.shrink_size, b8] at this
    exact traced (ev_call (ev_cons (ev_get hv nofun) .nil) (by simp) this) (by simp)
  dsimp only at f
  have e1 := h.edges "fastpq_edge_enter_dit" (by decide)
  have e2 := h.edges "fastpq_edge_enter_dit_sb" (by decide)
  have one (b : Bool) : b.toNat ≤ 4 := by cases b <;> decide
  have b9 : (cpu &&& 512 != 0) = cpu.testBit 9 := masked_bit cpu 9
  cases e8 : cpu.testBit 8 <;> simp only [e8, arch, a64, ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true] at call ⊢
  · exact ⟨_, by simp [outer, f, clear, one], fun X Λ v m E hv => call hv ev_num⟩
  cases e9 : cpu.testBit 9
  all_goals
    refine ⟨_, ?_, fun X Λ v m E hv => call hv (ev_ite (l2 := [.call _ []]) (ev_masked rfl) (by rw [b9, e9]; exact h.entering E (by decide)))⟩
    simp [outer, f, e1, e2, clear, one]

theorem Has.leave (h : Has text arm r) (cpu s x : Nat) {leave} (hl : arm = false → leave = (arch arm text).leave cpu) : let A := arch arm text
    ∃ t : Nat → List Event, (∀ n res, outer A n (t res) = [.call (A.leave cpu) [.int s, .int res]]) ∧ ∀ X Λ mode v m res, Edges X Λ mode →
      v[r.cpu]? = some (.int cpu) → v[x]? = some (.int s) → v[x + 1]? = some (.int res) → res < 2 ^ 32 →
      Ev text X Λ (.code (if arm then calling "arm_leave" [.get r.cpu, .get x, .get (x + 1)] else calling leave [.get x, .get (x + 1)])) v m
        (.ok [.int res]) v m (t res) := by
  have k : (arch arm text).leave cpu ∈ leaves := by cases arm <;> simp only [arch, a64, x86, ite_true, ite_false, Bool.false_eq_true] <;> split <;> decide
  have e := h.edges _ (List.mem_append_right _ k)
  cases arm
  · cases hl rfl
    exact ⟨fun res => [.call _ [.int s, .int res]], fun _ _ => by simp [outer, text_arch, e], fun X Λ _ v m res E _ a b c => h.leaving E k a b c⟩
  have f := h.helpers _ (List.mem_append_right _ (.tail _ (.head _)))
  refine ⟨fun res => [.call ((arch true text).leave cpu) [.int s, .int res], .turn (cpu &&& 256 != 0), .call "arm_leave" []],
    fun _ _ => by dsimp only at f; simp [outer, text_arch, e, f, clear], fun X Λ _ v m res E hc a b c => ?_⟩
  have : Ev text X Λ (.code (if cpu &&& 256 != 0 then calling "fastpq_edge_leave_dit" [.get 1, .get 2] else calling "fastpq_edge_leave_neon" [.get 1, .get 2]))
      #[.int cpu, .int s, .int res] m (.ok [.int res]) #[.int cpu, .int s, .int res] m [.call ((arch true text).leave cpu) [.int s, .int res]] := by
    rw [show (cpu &&& 256 != 0) = cpu.testBit 8 from masked_bit cpu 8]
    simp only [arch, a64, ite_true] at k ⊢
    split <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at k <;> exact h.leaving E k rfl rfl c
  have := Ev.inside (v := v) (args := [.int cpu, .int s, .int res]) f rfl (by decide) (ev_ret (ev_ite (ev_masked rfl) this)) rfl
  rw [Mem.shrink_size] at this
  exact traced (ev_call (ev_cons (ev_get hc nofun) (ev_cons (ev_get a nofun) (ev_cons (ev_get b nofun) .nil))) (by simp) this) (by simp)

structure Vars (r : Row) (cpu : Nat) (args : List Val) (v : Array Val) : Prop where
  size : v.size = r.arity + 11
  cpu : v[r.cpu]? = some (.int cpu)
  args : ∀ i < r.arity, v[r.lead + i]? = some args[i]!

theorem Row.lead_le (r : Row) : r.lead ≤ 1 := by unfold lead; cases r.way <;> simp [first]

theorem Vars.set (h : Vars r cpu args v) {x w} (k : r.arity < x) : Vars r cpu args (v.setIfInBounds x w) := by
  have := r.lead_le
  refine ⟨by simp [h.size], ?_, fun i hi => ?_⟩ <;> rw [Array.getElem?_setIfInBounds_ne]
  · exact h.cpu
  · unfold Row.cpu; split <;> omega
  · exact h.args i hi
  · omega

def Row.turns (r : Row) (args : List Val) : List Nat → List Event
  | [] => []
  | i :: l => r.turns args l ++ if i ∈ r.strings then [.turn (args[i + 1]! != .int 0)] else []

theorem get_ne (set : .unset ∉ args) {i} (hi : i < args.length) : args[i]! ≠ .unset := fun e => set (by rw [← e]; simp [hi])

theorem Has.arguments (h : Has text arm r) (V : Vars r cpu args v) (len : args.length = r.arity) (set : .unset ∉ args)
    (ints : ∀ i ∈ r.strings, ∃ n, args[i + 1]? = some (.int n)) :
    Ev text X Λ (.list ((List.range r.arity).map r.argument)) v m (.ok (r.inner args)) v m (r.turns args (List.range r.arity)) := by
  have get {i} (hi : i < r.arity) : Ev text X Λ (.code (.get (r.lead + i))) v m (.ok [args[i]!]) v m [] := ev_get (V.args i hi) (get_ne set (len ▸ hi))
  unfold Row.inner
  have : ∀ i ∈ List.range r.arity, i < r.arity := by simp
  generalize List.range r.arity = L at this
  induction L with
  | nil => exact .nil
  | cons i L ih =>
    refine .cons (e := .ok _) ?_ (ih fun j k => this j (.tail _ k))
    have hi := this i (.head _)
    unfold Row.argument
    split
    · rename_i s
      obtain ⟨n, hn⟩ := ints i s
      have e : args[i + 1]! = .int n := by simp [hn]
      have g := get (h.strings i s).1
      rw [e] at g
      refine traced (ev_ite g (l2 := []) ?_) (by by_cases z : n = 0 <;> simp [e, z, bne]; exact (beq_false_of_ne z).trans (beq_false_of_ne (by simpa)).symm)
      by_cases z : n = 0 <;> simp only [s, e, z, true_and, Val.int.injEq, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
      · exact get (h.strings i s).2.1
      · exact get hi
    · simpa [*] using get hi

theorem Has.inner_set (h : Has text arm r) (len : args.length = r.arity) (set : .unset ∉ args) : .unset ∉ r.inner args := fun k => by
  obtain ⟨i, hi, e⟩ := List.mem_map.1 k
  split at e
  · rename_i s; exact get_ne set (len ▸ (h.strings i s.1).2.1) e
  · exact get_ne set (len ▸ List.mem_range.1 hi) e

def Row.sealing (r : Row) (b : Nat) (args : List Val) (res : Nat) : List Event :=
  match r.way with
  | .stores j n => match args[j]! with
    | .ptr p => traceSeal b p n res
    | _ => []
  | _ => []

theorem size_sealed {res} : (r.sealed cpu res args m).size = m.size := by
  unfold Row.sealed; split
  · split <;> simp
  · rfl

theorem ptr_of {j : Nat} {p} (e : args[j]! = .ptr p) : args[j]? = some (.ptr p) := by
  rw [List.getElem!_eq_getElem?_getD] at e
  cases c : args[j]? <;> rw [c] at e <;> cases e; rfl

theorem access_ptr {j p o n} (e : args[j]! = .ptr p) : access args j o n = [.touch p.blk (p.off + o) n] := by simp only [access, ptr_of e]

theorem access_none {j o n} (e : ∀ p, args[j]! = .ptr p → False) : access args j o n = [] := by
  unfold access; split
  · rename_i p c; exact (e p (by simp [c])).elim
  · rfl

theorem Has.quiet (h : Has text arm r) (b res : Nat) (args : List Val) (L : List Nat) : let A := arch arm text
    (Old b args r.way → outer A b (r.sealing b args res) = r.way.writes args res) ∧
    outer A b (traceClear b r.kib) = [.touch b 0 (1024 * r.kib), .word (1024 * r.kib), .call clear []] ∧ outer A b (r.turns args L) = [] ∧
    ∀ p : Ptr, p.blk < b → outer A b (traceCpu b p) = [.touch p.blk p.off 4] := by
  have := h.own
  simp only [Api.helpers, List.map, List.forall_mem_cons] at this
  have k : 4 < 1024 * r.kib := by have := h.cleared.1; omega
  refine ⟨fun old => ?_, by simp [outer, traceClear, clear, k], ?_, fun p lt => by simp [outer, traceCpu, text_arch, this, clear, lt]⟩
  · unfold Row.sealing
    cases w : r.way <;> simp only [w, Old, Way.writes] at old ⊢ <;> try rfl
    split <;> rename_i e
    · have lt := old _ (ptr_of e)
      rw [access_ptr e]; unfold traceSeal; split <;> simp [outer, traceWipe, text_arch, this, clear, lt]
    · rw [access_none e]; rfl
  · induction L with
    | nil => rfl
    | cons i L ih => rw [Row.turns, outer_append, ih]; split <;> rfl

/-- What a run of code of the function does, in terms of the call of the function of the target `t`. -/
def Around (text : Program) (arm : Bool) (r : Row) (cpu mode : Nat) (t : String) (c : Code) : Prop :=
  let A := arch arm text
  let f := r.name ++ "_" ++ t
  ∃ (before : List Val → List Event) (after : Nat → List Val → Nat → List Event),
    (∀ n a, outer A n (before a) = (A.enter cpu).toList.map (.call · [])) ∧
    (∀ n a res, Old n a r.way → outer A n (after n a res) = .call (A.leave cpu) [.int (if (A.enter cpu).isSome then mode else 0), .int res] ::
      (if t = "portable" then [.touch n 0 (1024 * r.kib), .word (1024 * r.kib), .call clear []] else []) ++ r.way.writes a res) ∧
    ∀ X Λ v m args w m0 res, Edges X Λ mode → Vars r cpu args v → args.length = r.arity → .unset ∉ args →
      (∀ i ∈ r.strings, ∃ n, args[i + 1]? = some (.int n)) → X f (r.inner args) m = some (w, m0) → m0.size = m.size →
      (if r.status then w = .int res ∧ res < 2 ^ 32 else res = 1) →
      (∀ j n, r.way = .stores j n → ∃ p, args[j]? = some (.ptr p) ∧ m0.room p n 1 = true ∧ 4 ≤ n) →
      (r.keyed = true → t = "portable" → cpu % 256 = 0) →
      ∃ v', Ev text X Λ (.code c) v m (.error (.ret (if r.returns then .int res else .unset))) v'
        (r.sealed ((if t = "portable" then cpu / 256 * 256 else cpu) ||| 2 ^ 31) res args m0)
        (after m.size args res ++ Λ f (r.inner args) m ++ .call f (r.inner args) :: before args)

theorem masked_high (hc : cpu < 2 ^ 32) : cpu &&& 0xffffff00 = cpu / 256 * 256 := by
  have a : (cpu &&& 0xffffff00) % 2 ^ 8 = 0 := by rw [Nat.and_mod_two_pow]; simp
  have b : (cpu &&& 0xffffff00) / 2 ^ 8 = cpu / 2 ^ 8 := by
    rw [Nat.and_div_two_pow]; exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt (by omega))
  omega

theorem Has.case (h : Has text arm r) (hc : cpu < 2 ^ 32) (mode : Nat) {t leave last x} (ht : t ∈ targets) (hp : last = true ↔ t = "portable")
    (hl : arm = false → leave = (arch arm text).leave cpu) (lo : r.arity < x) (hi : x + 1 < r.arity + 11) :
    Around text arm r cpu mode t (r.case arm t leave last x) := by
  obtain ⟨te, oe, enter⟩ := h.enter cpu mode
  obtain ⟨tl, ol, exit⟩ := h.leave cpu (if ((arch arm text).enter cpu).isSome then mode else 0) x hl
  refine ⟨fun a => r.turns a (List.range r.arity) ++ te, fun n a res => tl res ++ (if last then traceClear n r.kib else []) ++ r.sealing n a res,
    fun n a => ?_, fun n a res old => ?_, fun X Λ v m args w m0 res E V len set ints call size st room _ => ?_⟩
  · rw [outer_append, (h.quiet n 0 a _).2.2.1, oe]; rfl
  · have := h.quiet n res a []
    rw [outer_append, outer_append, this.1 old, ol]; cases last <;> simp [this.2.1, ← hp]; rfl
  generalize (if ((arch arm text).enter cpu).isSome then mode else 0) = s at *
  have V1 := V.set (w := .int s) lo
  have V2 := V1.set (w := .int res) (Nat.lt_succ_of_lt lo)
  have lt : res < 2 ^ 32 := by split at st <;> omega
  have hx : ((v.setIfInBounds x (.int s)).setIfInBounds (x + 1) (.int res))[x]? = some (.int s) := by
    rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by rw [V.size]; omega)]
  have hy : ((v.setIfInBounds x (.int s)).setIfInBounds (x + 1) (.int res))[x + 1]? = some (.int res) :=
    Array.getElem?_setIfInBounds_self_of_lt (by rw [V1.size]; omega)
  have inner := ev_call (h.arguments (X := X) (Λ := Λ) (m := m) V1 len set ints) (h.inner_set len set) (.outside (h.outside t ht).1 call)
  refine ⟨(v.setIfInBounds x (.int s)).setIfInBounds (x + 1) (.int res), traced (.seq (ev_set (enter X Λ v m E V.cpu) (by rw [V.size]; omega)) (.seq (ev_set (w := .int res) (m1 := m0)
    (l := Λ (r.name ++ "_" ++ t) (r.inner args) m ++ [.call (r.name ++ "_" ++ t) (r.inner args)] ++ r.turns args (List.range r.arity)) ?_ (by rw [V1.size]; omega))
    (l2 := tl res ++ (if last then traceClear m.size r.kib else []) ++ r.sealing m.size args res) ?_)) (by simp)⟩
  · split at st <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at *
    · exact inner
    · exact .seq (l2 := []) inner ev_num
  generalize (v.setIfInBounds x (.int s)).setIfInBounds (x + 1) (.int res) = u at *
  have e1 (m : Mem) := exit X Λ mode u m res E V2.cpu hx hy lt
  generalize (if arm then calling "arm_leave" [.get r.cpu, .get x, .get (x + 1)] else calling leave [.get x, .get (x + 1)]) = c at e1 ⊢
  have e2 (m : Mem) : Ev text X Λ (.code (if r.returns then .ret c else .seq c (.ret .unset))) u m
      (.error (.ret (if r.returns then .int res else .unset))) u m (tl res) := by
    split
    · exact ev_ret (e1 m)
    · exact .seq (e1 m) (ev_ret ev_unset)
  generalize (if r.returns then Code.ret c else .seq c (.ret .unset)) = c at e2 ⊢
  have e3 (m : Mem) : Ev text X Λ (.code (if last then .seq (calling "fastpq_edge_clear_portable" [.num r.kib]) c else c)) u m
      (.error (.ret (if r.returns then .int res else .unset))) u m (tl res ++ if last then traceClear m.size r.kib else []) := by
    split
    · exact traced (.seq (ev_call (ev_cons ev_num .nil) (by simp) (ev_clear h.common h.kib)) (e2 m)) (by simp)
    · exact traced (e2 m) (by simp)
  generalize (if last then Code.seq (calling "fastpq_edge_clear_portable" [.num r.kib]) c else c) = c at e3 ⊢
  simp only [← hp]
  have e4 := e3 (r.sealed ((if last then cpu / 256 * 256 else cpu) ||| 2 ^ 31) res args m0)
  rw [size_sealed, size] at e4
  unfold Row.sealed Row.sealing at *
  cases w : r.way
  case stores j n =>
    obtain ⟨p, hp, ok, four⟩ := room j n w
    have e : args[j]! = .ptr p := by simp [hp]
    have lead : r.lead = 1 := by simp [Row.lead, w, first]
    have g := V2.args j (len ▸ (List.getElem?_eq_some_iff.1 hp).1)
    have g0 := V2.cpu
    simp only [w, e, lead, Row.cpu, ite_true, Nat.add_comm 1] at e4 g g0 ⊢
    have g1 : Ev text X Λ (.code (if last then masked 0 0xffffff00 else .get 0)) u m0 (.ok [.int (if last then cpu / 256 * 256 else cpu)]) u m0 [] := by
      split
      · exact masked_high hc ▸ ev_masked g0
      · exact ev_get g0 nofun
    exact traced (.seq (ev_call (ev_cons (ev_get g nofun) (ev_cons ev_num (ev_cons g1 (ev_cons (ev_get hy nofun) .nil)))) (by simp)
      (ev_seal h.common ok four (by split <;> omega))) e4) (by simp [size])
  all_goals simp only [w] at e4 ⊢; exact traced e4 (by simp)

def pick (cpu : Nat) (l : List (Nat × String × String)) : String × String :=
  ((l.find? (cpu &&& 255 == ·.1)).map (·.2)).getD ("portable", "fastpq_edge_leave_sse2")

theorem Has.chain (h : Has text arm r) (hc : cpu < 2 ^ 32) (mode : Nat) {l x} (ht : (pick cpu l).1 ∈ targets) (hp : ∀ e ∈ l, e.2.1 ≠ "portable")
    (hl : arm = false → (pick cpu l).2 = (arch arm text).leave cpu) (lo : r.arity < x) (hi : x + 2 * l.length + 1 < r.arity + 11) :
    Around text arm r cpu mode (pick cpu l).1 (r.chain arm l x) := by
  induction l generalizing x with
  | nil =>
    have last := h.case hc mode ht ⟨fun _ => rfl, fun _ => rfl⟩ hl lo hi
    cases k : r.keyed <;> simp only [Row.chain, k, ite_true, ite_false, Bool.false_eq_true]
    · exact last
    obtain ⟨b, a, ob, oa, run⟩ := last
    refine ⟨fun a => b a ++ [.turn false], a, fun n a => by rw [outer_append, ob]; exact List.append_nil _, oa,
      fun X Λ v m args w m0 res E V len set ints call size st room known => ?_⟩
    obtain ⟨v', run⟩ := run X Λ v m args w m0 res E V len set ints call size st room known
    have z : cpu &&& 255 = 0 := (Nat.and_two_pow_sub_one_eq_mod cpu 8).trans (known k rfl)
    exact ⟨v', traced (.seq (ev_ite (ev_masked V.cpu) (by rw [z]; exact ev_unset)) run) (by simp [z])⟩
  | cons e l ih =>
    simp only [List.length_cons] at hi
    cases k : cpu &&& 255 == e.1 <;> simp only [pick, List.find?_cons, k, Option.map_some, Option.getD_some] at ht hl ⊢
    · obtain ⟨b, a, ob, oa, run⟩ := ih (x := x + 2) ht (fun e k => hp e (.tail _ k)) hl (by omega) (by omega)
      refine ⟨fun a => b a ++ [.turn false, .word 0], a, fun n a => by rw [outer_append, ob]; exact List.append_nil _, oa,
        fun X Λ v m args w m0 res E V len set ints call size st room known => ?_⟩
      obtain ⟨v', run⟩ := run X Λ v m args w m0 res E V len set ints call size st room known
      exact ⟨v', traced (.seq (ev_ite (ev_eq (ev_masked V.cpu)) (by rw [k]; exact ev_unset)) run) (by simp [k, pick])⟩
    · obtain ⟨b, a, ob, oa, run⟩ := h.case (last := false) hc mode ht ⟨nofun, fun k => absurd k (hp e (.head _))⟩ hl lo (by omega)
      refine ⟨fun a => b a ++ [.turn true, .word 1], a, fun n a => by rw [outer_append, ob]; exact List.append_nil _, oa,
        fun X Λ v m args w m0 res E V len set ints call size st room known => ?_⟩
      obtain ⟨v', run⟩ := run X Λ v m args w m0 res E V len set ints call size st room known
      exact ⟨v', traced (.jump (.inl ⟨_, rfl⟩) (ev_ite (ev_eq (ev_masked V.cpu)) (by rw [k]; exact run))) (by simp [k])⟩

def passing : List (Nat × String × String) → List Event
  | [] => [.turn true]
  | _ :: l => passing l ++ [.turn false, .word 0]

theorem outer_passing {A n} : ∀ l, outer A n (passing l) = []
  | [] => rfl
  | _ :: l => by rw [passing, outer_append, outer_passing l]; rfl

/-- No comparison succeeds, and the low byte is not 0. -/
theorem foreign {j l x} (w : r.way = .key j) (hv : v[r.cpu]? = some (.int cpu)) (hp : ∀ e ∈ l, e.2.1 ≠ "portable") (ht : (pick cpu l).1 = "portable")
    (low : cpu % 256 ≠ 0) : Ev text X Λ (.code (r.chain arm l x)) v m (.error (.ret (.int 0))) v m (passing l) := by
  induction l generalizing x with
  | nil =>
    have z : (cpu &&& 255 != 0) = true := bne_iff_ne.2 fun e => low ((Nat.and_two_pow_sub_one_eq_mod cpu 8).symm.trans e)
    simp only [Row.chain, Row.keyed, w, ite_true]
    exact traced (.jump (.inl ⟨_, rfl⟩) (ev_ite (ev_masked hv) (by rw [z]; exact ev_ret ev_num))) (by simp [z, passing])
  | cons e l ih =>
    cases k : cpu &&& 255 == e.1 <;> simp only [pick, List.find?_cons, k, Option.map_some, Option.getD_some] at ht
    · exact traced (.seq (ev_ite (ev_eq (ev_masked hv)) (by rw [k]; exact ev_unset)) (ih (fun e k => hp e (.tail _ k)) ht)) (by simp [k, passing])
    · exact absurd ht (hp e (.head _))

theorem pick_machines (arm : Bool) (text : Program) (cpu : Nat) : (pick cpu (Row.machines arm)).1 = (arch arm text).target cpu ∧
    (arch arm text).target cpu ∈ targets ∧ (arm = false → (pick cpu (Row.machines arm)).2 = (arch arm text).leave cpu) := by
  have : ∀ c < 256, ∀ arm, let l := Row.machines arm; let x := ((l.find? (c == ·.1)).map (·.2)).getD ("portable", "fastpq_edge_leave_sse2")
      x.1 = (arch arm default).target c ∧ (arch arm default).target c ∈ targets ∧ (arm = false → x.2 = (x86 default).leave c) := by decide +kernel
  have := this (cpu % 256) (Nat.mod_lt _ (by decide)) arm
  rw [pick, Nat.and_two_pow_sub_one_eq_mod cpu 8]
  cases arm <;> simp only [arch, a64, x86, Nat.mod_mod, ite_true, ite_false, Bool.false_eq_true] at this ⊢
  · exact this
  · exact ⟨this.1, this.2.1, nofun⟩

theorem answers (B : Below) {f a w m0 l0} (out : f ∉ enters ++ leaves) (ev : Ev B.P B.X B.Λ (.call f a) #[] m (.ok [w]) #[] m0 l0) :
    ∃ X Λ, (∀ g a n w n', X g a n = some (w, n') → Answers B g a n w n' (Λ g a n)) ∧ Edges X Λ B.mode ∧ X f a m = some (w, m0) ∧ Λ f a m = l0 := by
  have apart : ∀ g ∈ leaves, g ∉ enters := by decide
  simp only [List.mem_append, not_or] at out
  refine ⟨fun g b n => if g ∈ enters then (if b = [] then some (.int B.mode, n) else none) else if g ∈ leaves then
      (match b with | [.int _, .int r] => some (.int (r % 2 ^ 32), n) | _ => none) else if g = f ∧ b = a ∧ n = m then some (w, m0) else none,
    fun g _ _ => if g ∈ enters ∨ g ∈ leaves then [] else l0, fun g b n w n' e => ?_,
    ⟨fun g k n => by simp [k], fun g k s r n lt => by simp [k, apart g k, Nat.mod_eq_of_lt lt]⟩, by simp [out], by simp [out]⟩
  unfold Answers
  split <;> rename_i k <;> simp only [k, ite_true, ite_false, true_or, false_or] at e ⊢
  · split at e <;> cases e; simp [*]
  split <;> rename_i k <;> simp only [k, ite_true, ite_false] at e ⊢
  · split at e <;> cases e; exact ⟨⟨_, _, rfl, rfl⟩, rfl, trivial⟩
  · split at e <;> cases e
    rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ev

theorem held {j o c} (h : Holds m args j o c) : ∃ p, args[j]? = some (.ptr p) ∧ args[j]! = .ptr p ∧ m.read (plus p o) 4 = bytes (le 4 c) :=
  let ⟨p, a, b⟩ := h; ⟨p, a, by simp [a], by rwa [encode_int, Option.some.injEq] at b⟩

/-- The variables at the start, and after `cpu` is read. -/
def start (args : List Val) (n : Nat) : Array Val := args.toArray ++ Array.replicate n .unset

theorem start_get {n i} (h : i < args.length) : (start args n)[i]? = args[i]? := by simp [start, Array.getElem?_append, h]

theorem Vars.read (len : args.length = r.arity) (lead : r.lead = 0) : Vars r cpu args ((start args 11).setIfInBounds r.arity (.int cpu)) := by
  refine ⟨by simp [start, len], ?_, fun i hi => ?_⟩
  · simp [Row.cpu, lead, start, len]
  · rw [lead, Nat.zero_add, Array.getElem?_setIfInBounds_ne (by omega), start_get (len ▸ hi)]; simp [len, hi]

theorem Vars.given (len : args.length = r.arity) (lead : r.lead = 1) : Vars r cpu args (start (.int cpu :: args) 10) := by
  refine ⟨by simp [start, len], ?_, fun i hi => ?_⟩
  · simp [Row.cpu, lead, start_get]
  · rw [lead, Nat.add_comm, start_get (by simp; omega)]; simp [len, hi]

theorem Has.tagged (h : Has text arm r) {j p c} (len : args.length = r.arity) (hp : args[j]? = some (.ptr p)) (ok : m.ok p 4 1 = true)
    (tag : m.read p 4 = bytes (le 4 c)) (hc : c < 2 ^ 32) :
    Ev text X Λ (.code (.set r.arity (calling "cpu_in" [.get j]))) (start args 11) m (.ok [.int c])
      ((start args 11).setIfInBounds r.arity (.int c)) m (traceCpu m.size p) :=
  traced (ev_set (ev_call (ev_cons (ev_get ((start_get (List.getElem?_eq_some_iff.1 hp).1).trans hp) nofun) .nil) (by simp)
    (ev_cpu h.common ok tag hc)) (by simp [start, len])) (by simp)

theorem Has.enters (h : Has text arm r) {a n w m' l} (len : a.length = r.lead + r.arity) (hn : r.arity + 11 - (r.lead + r.arity) = n)
    (size : m'.size = m.size) (plain : w.outlive m.size = w) (ev : ∃ v', Ev text X Λ (.code (r.func arm).body) (start a n) m (.error (.ret w)) v' m' l) :
    Ev (arch arm text).text X Λ (.call r.name a) #[] m (.ok [w]) #[] m' (l ++ [.call r.name []]) := by
  have := r.lead_le
  obtain ⟨_, ev⟩ := ev
  have := Ev.inside (v := #[]) h.func len (by simp only [Row.func]; omega) (by subst hn; exact ev) rfl
  rwa [plain, Mem.shrink_of_le _ _ (Nat.le_of_eq size), ← text_arch (arm := arm) (text := text)] at this

theorem Has.called (h : Has text arm r) {n} : outer (arch arm text) n [.call r.name []] = [] := by
  obtain ⟨-, e, he, name, -⟩ := h.cleared
  have : ∀ e ∈ Text.cleared, "fastpq_" ++ e.1 ≠ clear := by decide +kernel
  simp [outer, text_arch, h.func, name ▸ this e he]

def Row.reading (r : Row) (cpu b : Nat) (args : List Val) : List Event :=
  match r.way with
  | .key j => match args[j]! with
    | .ptr p => .turn false :: .word 0 :: traceCpu b p
    | _ => []
  | .state j => match args[j]! with
    | .ptr p => [.touch p.blk (p.off + 200) 4]
    | _ => []
  | _ => []

theorem Has.runs (h : Has text arm r) {cpu : Nat} (hc : cpu < 2 ^ 32) (mode : Nat) :
    let A := arch arm text
    let f := r.name ++ "_" ++ A.target cpu
    ∃ (before : Nat → List Val → List Event) (after : Nat → List Val → Nat → List Event),
      (∀ n a, Old n a r.way → outer A n (before n a) = (A.enter cpu).toList.map (.call · []) ++ r.way.reads a) ∧
      (∀ n a res, Old n a r.way → outer A n (after n a res) = .call (A.leave cpu) [.int (if (A.enter cpu).isSome then mode else 0), .int res] ::
        (if A.target cpu = "portable" then [.touch n 0 (1024 * r.kib), .word (1024 * r.kib), .call clear []] else []) ++ r.way.writes a res) ∧
      ∀ (B : Below) m args v m0 l0 res, B.mode = mode → args.length = r.arity → .unset ∉ args →
        (∀ i ∈ r.strings, ∃ n, args[i + 1]? = some (.int n)) → Finds A cpu m args r.way → Readable m args r.way →
        Ev B.P B.X B.Λ (.call f (r.inner args)) #[] m (.ok [v]) #[] m0 l0 → m0.size = m.size →
        (if r.status then v = .int res ∧ res < 2 ^ 32 else res = 1) →
        (∀ j n, r.way = .stores j n → ∃ p, args[j]? = some (.ptr p) ∧ m0.room p n 1 = true ∧ 4 ≤ n) →
        Runs A B r.name (first cpu r.way ++ args) m (if r.returns then .int res else .unset) (r.sealed (tag A cpu) res args m0)
          (after m.size args res ++ l0 ++ .call f (r.inner args) :: before m.size args) := by
  obtain ⟨e, ht, hl⟩ := pick_machines arm text cpu
  obtain ⟨b, a, ob, oa, run⟩ := h.chain (l := Row.machines arm) (x := r.arity + 1) hc mode (e ▸ ht) (by cases arm <;> decide) hl (by omega) (by cases arm <;> simp [Row.machines])
  rw [e] at run oa
  refine ⟨fun n a => b a ++ r.reading cpu n a ++ [.call r.name []], a, fun n a old => ?_, oa,
    fun B m args w m0 l0 res hm len set ints finds ok ev size st room => ?_⟩
  · have : outer (arch arm text) n (r.reading cpu n a) = r.way.reads a := by
      unfold Row.reading
      cases w : r.way <;> simp only [w, Old, Way.reads] at old ⊢ <;> try rfl
      all_goals split <;> rename_i e <;> first | rw [access_ptr e] | (rw [access_none e]; rfl)
      · exact (h.quiet n 0 a []).2.2.2 _ (old _ (ptr_of e))
      · simp [outer, old _ (ptr_of e)]
    rw [outer_append, outer_append, ob, this, h.called, List.append_nil]
  obtain ⟨X, Λ, sound, E, call, leak⟩ := answers B (h.outside _ ht).2 ev
  refine ⟨X, Λ, sound, ?_⟩
  have run v V := run X Λ v m args w m0 res (hm ▸ E) V len set ints call size st room fun k => by
    cases w : r.way <;> simp only [w, Row.keyed, Finds, Bool.false_eq_true] at finds k
    exact finds.2.2
  rw [leak] at run
  have plain : (if r.returns then Val.int res else .unset).outlive m.size = if r.returns then .int res else .unset := by split <;> rfl
  have size' := (size_sealed (r := r) (cpu := tag (arch arm text) cpu) (res := res) (args := args)).trans size
  cases w : r.way <;> simp only [w, Finds, Readable, first] at finds ok ⊢
  case key j =>
    have lead : r.lead = 0 := by simp [Row.lead, w, first]
    obtain ⟨p, hp, hp', tag⟩ := held finds.1
    obtain ⟨_, run⟩ := run _ (.read len lead)
    have bit : (cpu &&& 2 ^ 31 == 0) = false := by have := masked_bit cpu 31; rw [finds.2.1] at this; simpa [bne] using this
    refine traced (h.enters (n := 11) (by simp [len, lead]) (by omega) size' plain
      (l := a m.size args res ++ l0 ++ .call _ (r.inner args) :: b args ++ r.reading cpu m.size args) ?_) (by simp; rfl)
    simp only [Row.func, Row.reading, w, hp']
    exact ⟨_, traced (.seq (h.tagged len hp (ok p hp) tag hc) (.seq (ev_ite (ev_eq (ev_masked (c := cpu) (by simp [start, len]))) (by rw [bit]; exact ev_unset)) run))
      (by simp [bit])⟩
  case state j =>
    have lead : r.lead = 0 := by simp [Row.lead, w, first]
    obtain ⟨p, hp, hp', tag⟩ := held finds
    obtain ⟨_, run⟩ := run _ (.read len lead)
    have ok := (Mem.ok_iff ..).1 (ok p hp)
    refine traced (h.enters (n := 11) (by simp [len, lead]) (by omega) size' plain
      (l := a m.size args res ++ l0 ++ .call _ (r.inner args) :: b args ++ r.reading cpu m.size args) ?_) (by simp; rfl)
    simp only [Row.func, Row.reading, w, hp']
    exact ⟨_, .seq (ev_set (ev_load (ev_step (ev_get ((start_get (List.getElem?_eq_some_iff.1 hp).1).trans hp) nofun) ok.2.1 (by omega) (by decide))
      ((Mem.ok_iff ..).2 ⟨ok.1, by simp [plus]; omega, by simp [plus]; omega, ok.2.2.2.1, Mem.aligned_of _ ok.2.2.2.2 rfl rfl (by simp [plus]; omega)⟩)
      (by rw [tag, decode_le hc])) (by simp [start, len])) run⟩
  all_goals
    have lead : r.lead = 1 := by simp [Row.lead, w, first]
    obtain ⟨_, run⟩ := run _ (.given len lead)
    exact traced (h.enters (n := 10) (by simp [len, lead]; omega) (by omega) size' plain (by simp only [Row.func, w]; exact ⟨_, run⟩)) (by simp [Row.reading, w])

def Row.refusing (r : Row) (arm made : Bool) (b : Nat) (args : List Val) : List Event :=
  match r.way with
  | .key j => match args[j]! with
    | .ptr p => ((if made then passing (Row.machines arm) ++ [.turn false, .word 0] else [.turn true, .word 1]) ++ traceCpu b p) ++ [.call r.name []]
    | _ => []
  | _ => []

theorem Has.refuses (h : Has text arm r) {j m args c} (B : Below) (w : r.way = .key j) (len : args.length = r.arity)
    (set : .unset ∉ args) (tag : Holds m args j 0 c) (hc : c < 2 ^ 32) (no : ¬Known (arch arm text) c) (ok : Readable m args r.way) :
    Runs (arch arm text) B r.name args m (.int 0) m (r.refusing arm (c.testBit 31) m.size args) ∧
      outer (arch arm text) m.size (r.refusing arm (c.testBit 31) m.size args) = access args j 0 4 := by
  have lead : r.lead = 0 := by simp [Row.lead, w, first]
  obtain ⟨p, hp, hp', tag⟩ := held tag
  have ok : m.ok p 4 1 = true := by rw [w] at ok; exact ok p hp
  simp only [Row.refusing, w, hp', access_ptr hp']
  have bit : (c &&& 2 ^ 31 == 0) = !c.testBit 31 := by rw [← masked_bit, bne, Bool.not_not]
  have read : ((start args 11).setIfInBounds r.arity (.int c))[r.arity]? = some (.int c) := by simp [start, len]
  refine ⟨⟨fun _ _ _ => none, fun _ _ _ => [], nofun, h.enters (n := 11) (by simp [len, lead]) (by omega) rfl rfl ?_⟩, ?_⟩
  · simp only [Row.func, w]
    cases e : c.testBit 31 <;> rw [e] at bit
    · exact ⟨_, traced (.seq (h.tagged len hp ok tag hc)
        (.jump (.inl ⟨_, rfl⟩) (ev_ite (ev_eq (ev_masked read)) (by rw [bit]; exact ev_ret ev_num)))) (by simp [bit])⟩
    · simp only [Known, e, true_and, Classical.not_imp] at no
      exact ⟨_, traced (.seq (h.tagged len hp ok tag hc) (.seq (ev_ite (ev_eq (ev_masked read)) (by rw [bit]; exact ev_unset))
        (foreign w (by simpa [Row.cpu, lead] using read) (by cases arm <;> decide) ((pick_machines arm text c).1.trans no.1) no.2))) (by simp [bit])⟩
  · rw [outer_append, h.called, List.append_nil, outer_append, (h.quiet m.size 0 [] []).2.2.2 p (blk_lt ok)]
    split
    · rw [outer_append, outer_passing]; rfl
    · rfl

end PQ.Api
