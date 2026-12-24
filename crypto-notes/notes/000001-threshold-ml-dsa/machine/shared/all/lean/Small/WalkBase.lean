import Small.Face
import Small.Mem
/-! Ranges of a call, decoded operations, single steps. -/
namespace Small
open Threshold Threshold.Processor
open Lang

variable {c : Call} {N : Next} {s0 : State} {m0 : Array Nat} {ins : List Bytes}
/-- The ranges of a call in a memory of n bytes. -/
structure Lay (c : Call) (n : Nat) : Prop where
  size : n + 2 ^ 33 ≤ 2 ^ 64
  read : ∀ {a k}, inside c.rights.read a k = true → a + k ≤ n
  write : ∀ {a k}, inside c.rights.write a k = true → a + k ≤ n
  stack : c.rights.stack.1 + c.rights.stack.2 = c.top + c.over ∧ c.top + c.over ≤ n
  rw : ∀ {a}, inside c.rights.read a 1 = true → inside c.rights.write a 1 = true → False
  st : ∀ {a}, c.rights.stack.1 ≤ a → a < c.top + c.over → inside (c.rights.read ++ c.rights.write) a 1 = true → False
  wk : ∀ {a}, c.P.work ≤ a → a < c.P.work + c.work → inside (c.rights.write.drop 1) a 1 = true → False
theorem byte_apart {l l' : List (Nat × Nat)} {a : Nat} (h : inside l a 1 = true) (h' : inside l' a 1 = true)
    (hl : ∀ r ∈ l, ∀ q ∈ l', apart r q) : False := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 h
  obtain ⟨q, hq, x', y'⟩ := inside_iff.1 h'
  rcases hl r hr q hq with e | e | e | e <;> omega
theorem Call.Ready.lay (h : c.Ready s0 ins) : Lay c s0.mem.size := by
  obtain ⟨p, q, b⟩ := h.ranges
  rw [List.pairwise_cons] at p
  have s := h.stack.1
  have e : c.rights.stack.1 + c.rights.stack.2 = c.top + c.over := by show c.top - c.I.stack + (c.I.stack + c.over) = _; omega
  refine ⟨(b _ List.mem_cons_self).2, fun i => inside_le i fun r hr => (b r (by simp [hr])).1,
    fun i => inside_le i fun r hr => (b r (by simp [hr])).1, ⟨e, e ▸ (b _ List.mem_cons_self).1⟩,
    fun x y => byte_apart y x fun r hr => q r (List.mem_cons_of_mem _ hr), fun x y z => ?_, fun x y z => ?_⟩
  · exact byte_apart (l := [c.rights.stack]) (inside_iff.2 ⟨_, List.mem_cons_self, x, by omega⟩) z fun r hr u hu => by
      rw [List.mem_singleton.1 hr]; exact (List.mem_append.1 hu).elim (q _ List.mem_cons_self u) (p.1 u)
  · have w : (c.rights.write).Pairwise apart := p.2
    exact byte_apart (l := [(c.P.work, c.work)]) (inside_iff.2 ⟨_, List.mem_cons_self, x, by omega⟩) z
      fun r hr q hq => by rw [List.mem_singleton.1 hr]; exact (List.pairwise_cons.1 w).1 q hq
theorem inside_code {a k : Nat} (h : c.P.code ≤ a) (h' : a + k ≤ c.P.code + c.I.bytes.length) : inside c.rights.read a k = true :=
  inside_iff.2 ⟨_, List.mem_cons_self, h, h'⟩
theorem own_rw {a : Nat} (h : inside (c.rights.read ++ c.rights.write) a 1 = true) : c.foreign a = false := by
  rw [Call.foreign, List.cons_append, inside_mono h fun _ => List.mem_cons_of_mem _]; rfl
theorem Lay.own {n a : Nat} (l : Lay c n) (h : c.rights.stack.1 ≤ a) (h' : a < c.top + c.over) : c.foreign a = false := by
  have := l.stack.1
  rw [Call.foreign, List.cons_append, inside_iff.2 ⟨c.rights.stack, List.mem_cons_self, h, by omega⟩]; rfl
theorem inside_work {a k : Nat} (h : c.P.work ≤ a) (h' : a + k ≤ c.P.work + c.work) : inside c.rights.write a k = true :=
  inside_iff.2 ⟨_, List.mem_cons_self, h, h'⟩
theorem inside_stack {a k : Nat} (h : c.rights.stack.1 ≤ a) (h' : a + k ≤ c.rights.stack.1 + c.rights.stack.2) :
    inside [c.rights.stack] a k = true := inside_iff.2 ⟨_, List.mem_cons_self, h, h'⟩
theorem mem_drop_write {r : Nat × Nat} (h : r ∈ c.rights.write.drop 1) : r ∈ c.rights.write := List.mem_of_mem_drop h

/-- What may only be read is as at the start. -/
def Fixed (c : Call) (m0 : Array Nat) (m : State) : Prop :=
  ∀ a, inside c.rights.read a 1 = true → rd m.mem a % 256 = rd m0 a % 256
/-- The operation o of n bytes stands at pc. -/
structure Dec (c : Call) (m0 : Array Nat) (pc : Nat) (o : Mop) (n : Nat) : Prop where
  dec : c.T.decode (load m0 (c.P.code + pc) c.T.span) = some (o, n)
  fit : 0 < n ∧ n ≤ c.T.span ∧ pc + c.T.span ≤ c.I.bytes.length
  hook : c.ideal = true → c.I.hooks.lookup pc = none
  even : c.T.pushes = true ∨ (c.P.code + pc) % 4 = 0
/-- The operations stand one after the other from pc on. -/
def Chain (c : Call) (m0 : Array Nat) : Nat → List (Mop × Nat) → Prop
  | pc, [] => pc ≤ c.I.bytes.length
  | pc, (o, n) :: l => Dec c m0 pc o n ∧ Chain c m0 (pc + n) l
theorem Chain.le {pc : Nat} {l : List (Mop × Nat)} (h : Chain c m0 pc l) : pc ≤ c.I.bytes.length := by
  match l, h with
  | [], h => exact h
  | _ :: _, h => have := h.1.fit; omega
theorem Chain.adv {k pc : Nat} {l : List (Mop × Nat)} (h : Chain c m0 pc l) : Chain c m0 (adv pc k l).1 (adv pc k l).2 := by
  induction k generalizing pc l with
  | zero => exact h
  | succ k ih =>
    match l, h with
    | [], h => exact h
    | (_, n) :: l, h => rw [Small.adv, force_eq]; exact ih h.2

theorem Steps.trans {n k : Nat} {s s' s'' : State} {u u' : Events} (h : Steps N n s u s') (h' : Steps N k s' u' s'') :
    Steps N (n + k) s (u ++ u') s'' := by
  induction h with
  | refl => simpa using h'
  | step a _ ih => rw [Nat.add_assoc, List.append_assoc]; exact .step a (ih h')
theorem Steps.cast {n k : Nat} {s s' : State} {u u' : Events} (h : Steps N n s u s') (e : n = k) (e' : u = u') : Steps N k s u' s' :=
  e ▸ e' ▸ h
theorem Steps.ends {F : Next} {b : Bool} {n k : Nat} {s s' s'' : State} {u u' : Events} (h : Steps N n s u s')
    (h' : Ends N F b k s' u' s'') : Ends N F b (n + k) s (u ++ u') s'' := by
  rcases h' with h' | ⟨e, n0, n1, u0, u1, m1, a, d, rfl, rfl⟩
  · exact .inl (h.trans h')
  · exact .inr ⟨e, n + n0, n1, u ++ u0, u1, m1, h.trans a, d, by omega, by rw [List.append_assoc]⟩
theorem Ends.steps {F : Next} {n : Nat} {s s' : State} {u : Events} (h : Ends N F false n s u s') : Steps N n s u s' :=
  h.resolve_right fun e => nomatch e.1
theorem feed_marks (T : Tr) (t : Events) {g : Option (List Nat) → Tr} (h : (T.feed t).2 = .get g) : noLeak (T.feed t).1 = noLeak t := by
  induction T generalizing t with
  | done => rw [feed_done] at h; cases h
  | put l k ih => rw [feed_put] at h ⊢; exact ih t h
  | get k ih =>
    cases t with
    | nil => rfl
    | cons e t =>
      rcases leak_or e with ⟨l, rfl⟩ | j
      · rw [feed_leak] at h ⊢; exact ih _ t h
      · rw [feed_mark _ j] at h ⊢
        show noLeak ([e] ++ _) = noLeak ([e] ++ _)
        rw [noLeak_append, noLeak_append, ih _ t h]
/-- A tree that waits at the end has passed all events. -/
theorem _root_.Threshold.Processor.Turns.marks {T : Tr} {t u : Events} {g : Option (List Nat) → Tr} (h : Turns T t u (.get g)) : noLeak u = noLeak t := by
  have e := h []
  rw [List.append_nil, feed_nil, List.append_nil] at e
  have := feed_marks T t (g := g) (by rw [e])
  rwa [e] at this
def Mop.down : Mop → Bool | .push .. | .call .. => true | _ => false
/-- One operation. -/
theorem Dec.step {pc n : Nat} {o : Mop} {m t : State} {w : List Nat} (hN : Covers c N) (h : Dec c m0 pc o n)
    (ip : m.ip = c.P.code + pc) (hf : Fixed c m0 m)
    (run : o.run c.rights { m with ip := c.P.code + (pc + n) } m.flag = some (t, w))
    (sp : m.reg c.T.sp = t.reg c.T.sp ∨ o.down = true ∨
      m.reg c.T.sp < t.reg c.T.sp ∧ t.reg c.T.sp ≤ c.top + c.over) :
    Steps N 1 m [.leak ((c.P.code + pc) :: w)] t := by
  have f := h.fit
  have d : load m.mem m.ip c.T.span = load m0 (c.P.code + pc) c.T.span := by
    rw [ip]; exact load_same fun i x y => hf i (inside_code (by omega) (by omega))
  have s : c.step m = some ([.leak ((c.P.code + pc) :: w)], t) := by
    have g : inside [(c.P.code, c.I.bytes.length)] m.ip c.T.span = true ∧ (c.T.pushes = true ∨ m.ip % 4 = 0) :=
      ⟨inside_iff.2 ⟨_, List.mem_cons_self, by simp only; omega, by simp only; omega⟩, ip ▸ h.even⟩
    simp only [Call.step, d, h.dec, Option.bind_eq_bind, Option.bind_some, guard, if_pos g, Option.pure_def]
    rw [ip, Nat.add_assoc, run]
    simp only [Option.bind_some]
    rw [if_pos (by cases o <;> exact sp)]; rfl
  exact (Steps.step (hN m pc _ t ip (by omega) h.hook s) (.refl t)).cast rfl (List.append_nil _)

theorem window_load (hR : bytes m0 c.P.code c.I.bytes.length = c.I.bytes) (hb : ∀ b ∈ c.I.bytes, b < 256) {off len : Nat} (h : off + len ≤ c.I.bytes.length) :
    window c.I off len = load m0 (c.P.code + off) len := by
  induction len generalizing off with
  | zero => simp [window, load]
  | succ len ih =>
    have g : off < c.I.bytes.length := by omega
    have b : rd m0 (c.P.code + off) % 256 = c.I.bytes[off] := by
      rw [← bytes_getD (n := c.I.bytes.length) g, hR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g]; rfl
    have := ih (off := off + 1) (by omega)
    unfold window at this ⊢
    rw [List.drop_eq_getElem_cons g, List.take_succ_cons, List.foldr_cons, this, load, b, Nat.add_assoc]
/-- What is decoded from a window of the binary stands in memory. -/
theorem chain_decodes (hR : bytes m0 c.P.code c.I.bytes.length = c.I.bytes) (hb : ∀ b ∈ c.I.bytes, b < 256) (hT : c.T.Ok) {at_ len : Nat} (count : Nat)
    (h : at_ + len ≤ c.I.bytes.length) (hh : ∀ h ∈ c.I.hooks, h.1 ≤ at_ ∨ at_ + len ≤ h.1 + c.T.span)
    (h0 : c.ideal = true → c.I.hooks.lookup at_ = none) (h4 : c.T.pushes = true ∨ (c.P.code + at_) % 4 = 0) : Chain c m0 at_ (decodes c.T count len (window c.I at_ len)) := by
  rw [window_load hR hb h]
  induction count generalizing at_ len with
  | zero => exact Nat.le_trans (Nat.le_add_right _ _) h
  | succ count ih =>
    rw [decodes]
    split
    · rename_i g
      rw [force_eq, load_mod (Nat.le_of_lt g)]
      split
      · rename_i o k e
        obtain ⟨a1, a2, a3⟩ := hT.len _ _ _ e
        simp only [force_eq, Mop.norm_eq]
        refine ⟨⟨e, ⟨a1, a2, by omega⟩, h0, h4⟩, ?_⟩
        have w : load m0 (c.P.code + at_) len >>> (8 * k) = load m0 (c.P.code + (at_ + k)) (len - k) := by
          have l := load_lt (m := m0) (a := c.P.code + at_) (n := k)
          rw [Nat.shiftRight_eq_div_pow, show len = k + (len - k) by omega, load_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt l, Nat.zero_add, Nat.add_assoc, Nat.add_sub_cancel_left]
        rw [w]
        by_cases z : c.T.span < len - k
        · refine ih (by omega) (fun p hp => by have := hh p hp; omega) (fun _ => List.lookup_eq_none_iff.2 fun p hp => ?_)
            (h4.elim .inl fun g => a3.imp id fun _ => by omega)
          have := hh p hp
          simp only [bne_iff_ne]; omega
        · cases count with
          | zero => show at_ + k ≤ _; omega
          | succ count => rw [decodes, if_neg z]; show at_ + k ≤ _; omega
      · exact Nat.le_trans (Nat.le_add_right _ _) h
    · exact Nat.le_trans (Nat.le_add_right _ _) h

end Small
