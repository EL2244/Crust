import TCB.Joined
/-!
# Objects that the compiled code does not keep in memory

`Calls` places every object of C in memory, and a compiler may keep an object in registers or remove it. A call in a state that lacks such objects
behaves as `Joined` says, if no argument and no pointer in a remaining object points to them and the address space has room for them in two places:
the routine cannot find them in both.
-/
namespace PQ.Join.Absent
open Isa hiding Val
open Isa.Core Isa.X86
open NistP.Edge (Val Cell)

/-- The states differ only in the memory at `U`. -/
def Alike (U : W → Prop) (s t : State) : Prop := s.reg = t.reg ∧ s.rip = t.rip ∧ ∀ a, ¬U a → s.mem a = t.mem a

def Avoids (U : W → Prop) (e : Event) : Prop := ∀ k < e.size, ¬U (e.addr + .ofNat 64 k)

theorem readNat_eq {M M' : Mem} : ∀ {n a}, (∀ k < n, M (a + .ofNat 64 k) = M' (a + .ofNat 64 k)) → M.readNat a n = M'.readNat a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have z := h 0 (Nat.succ_pos _)
    simp only [BitVec.add_zero] at z
    rw [Mem.readNat, Mem.readNat, z, readNat_eq fun k lt => by
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), BitVec.ofNat_eq_ofNat] using h (k + 1) (Nat.succ_lt_succ lt)]

theorem word_eq {M M' : Mem} {a n} (h : ∀ k < n, M (a + .ofNat 64 k) = M' (a + .ofNat 64 k)) : M.word a n = M'.word a n := by
  funext i
  rw [Mem.word, Mem.word, readNat_eq fun k lt => by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using h (8 * i + k) (by omega)]

theorem step_iff {env u s r} : step env u s = some r ↔
    ∃ i nx μ, env.code s.rip = some (i, nx) ∧ sem i = some μ ∧ μ.step env.sym nx u s = some r := by
  unfold step
  rcases env.code s.rip with _ | ⟨i, nx⟩
  · simp
  · refine ⟨fun h => ?_, fun ⟨_, _, _, a, b, c⟩ => by cases a; simpa only [b] using c⟩
    rcases e : sem i with _ | μ <;> simp only [e] at h
    · cases h
    · exact ⟨_, _, _, rfl, e, h⟩

/-- The place of an access depends on the registers alone. -/
theorem same_place {env u s t s' t' e e'} (r : s.reg = t.reg) (i : s.rip = t.rip) (h : step env u s = some (s', e)) (k : step env u t = some (t', e')) :
    e.addr = e'.addr ∧ e.size = e'.size := by
  obtain ⟨_, _, μ, a, b, h⟩ := step_iff.1 h
  obtain ⟨_, _, _, a', b', k⟩ := step_iff.1 k
  cases a.symm.trans (i ▸ a')
  cases b.symm.trans b'
  simp only [Micro.step, ← r, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h k
  rw [← h.2.2, ← k.2.2]
  cases μ.acc <;> exact ⟨rfl, rfl⟩

theorem alike_step {U env u s t s' e} (a : Alike U s t) (h : step env u s = some (s', e)) (v : Avoids U e) :
    ∃ t', step env u t = some (t', e) ∧ Alike U s' t' := by
  obtain ⟨reg, M, rip⟩ := s
  obtain ⟨_, M', _⟩ := t
  obtain ⟨rfl, rfl, a⟩ : _ ∧ _ ∧ ∀ x, ¬U x → M x = M' x := a
  obtain ⟨_, nx, μ, c, d, h⟩ := step_iff.1 h
  refine Exists.imp (fun _ k => ⟨step_iff.2 ⟨_, nx, μ, c, d, k.1⟩, k.2⟩) (?_ : ∃ t', μ.step env.sym nx u ⟨reg, M', rip⟩ = some (t', e) ∧ Alike U s' t')
  obtain ⟨acc, _⟩ := μ
  cases acc with
  | none =>
    simp only [Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨c, rfl, rfl⟩ := h
    exact ⟨_, ⟨c, rfl, rfl⟩, rfl, rfl, a⟩
  | some x =>
    simp only [Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨c, rfl, rfl⟩ := h
    rw [← word_eq fun k lt => a _ (v k lt)]
    refine ⟨_, ⟨c, rfl, rfl⟩, rfl, rfl, fun y hy => ?_⟩
    dsimp only
    split
    · exact a y hy
    · simp only [Mem.write, a y hy]

theorem alike_steps {U env u s s' tr} (h : Steps env u s s' tr) (v : ∀ e ∈ tr, Avoids U e) {t} (a : Alike U s t) :
    ∃ t', Steps env u t t' tr ∧ Alike U s' t' := by
  induction h generalizing t with
  | done => exact ⟨t, .done, a⟩
  | step e _ ih =>
    obtain ⟨_, e', a'⟩ := alike_step a e (v _ (.head _))
    obtain ⟨t', h, k⟩ := ih (fun e he => v e (.tail _ he)) a'
    exact ⟨t', .step e' h, k⟩

/-- Of two runs that each avoid the region where the other started differently, the shorter avoids its own region too. -/
theorem avoids {U V : W → Prop} {env u s s' tr} (h : Steps env u s s' tr) (v : ∀ e ∈ tr, Avoids V e) {t t' tr'} (k : Steps env u t t' tr')
    (w : ∀ e ∈ tr', Avoids U e) (a : Alike (fun x => U x ∨ V x) s t) (le : tr.length ≤ tr'.length) : ∀ e ∈ tr, Avoids U e := by
  induction h generalizing t tr' with
  | done => nofun
  | @step _ _ _ e _ _ st _ ih =>
    cases k with
    | done => cases le
    | step st' k =>
      have p := same_place a.1 a.2.1 st st'
      have here : Avoids U e := fun i lt => p.1 ▸ w _ (.head _) i (p.2 ▸ lt)
      obtain ⟨_, e', a'⟩ := alike_step a st fun i lt c => c.elim (here i lt) (v _ (.head _) i lt)
      cases st'.symm.trans e'
      intro x hx
      cases hx with
      | head => exact here
      | tail _ hx => exact ih (fun e he => v e (.tail _ he)) k (fun e he => w e (.tail _ he)) a' (Nat.le_of_succ_le_succ le) x hx

/-- The memory in which the objects in `G` have no bytes. -/
def without (G : Nat → Bool) (m : NistP.Edge.Mem) : NistP.Edge.Mem := m.mapIdx fun b x => if G b then { x with cells := #[] } else x

def Apart (a a' : Nat × Nat × Bool) : Prop := a.1 + a.2.1 ≤ a'.1 ∨ a'.1 + a'.2.1 ≤ a.1

/-- `ρ` places the objects in `G` at addresses that nothing else in `ρ` and nothing in `ρ'` occupies. -/
def Spare (a64 : Bool) (p : Program) (m : NistP.Edge.Mem) (G : Nat → Bool) (ρ ρ' : Frame) : Prop :=
  ∀ g a, G g → ρ.spot a64 p m (.block g) = some a → a.1 + a.2.1 < 2 ^ 64 - 2 ^ 32 ∧
    (∀ w a', w ≠ .block g → ρ.spot a64 p m w = some a' → Apart a a') ∧ ∀ w a', ρ'.spot a64 p m w = some a' → Apart a a'

/-- `ρ` and `β` place the objects in `G` at two sets of spare addresses, and agree on the other objects. -/
structure Room (a64 : Bool) (p : Program) (m : NistP.Edge.Mem) (G : Nat → Bool) (ρ : Frame) (β : Nat → Nat) : Prop where
  same : ∀ b, G b = false → β b = ρ.block b
  aligned : ∀ g x, G g → m[g]? = some x → x.addr = none ∧ x.align ∣ β g
  here : Spare a64 p m G ρ { ρ with block := β }
  there : Spare a64 p m G { ρ with block := β } ρ

/-- No argument and no pointer in a remaining object points to an object in `G`. -/
def Free (G : Nat → Bool) (m : NistP.Edge.Mem) (args : List Val) : Prop :=
  ∀ q, (.ptr q ∈ args ∨ ∃ b o i, G b = false ∧ m.cell b o = .part (.ptr q) i) → G q.blk = false

section
variable {a64 : Bool} {p : Program} {m : NistP.Edge.Mem} {G : Nat → Bool} {ρ ρ' : Frame}

theorem get_without (G m b) : (without G m)[b]? = m[b]?.map fun x => if G b then { x with cells := #[] } else x := by simp [without]

theorem cell_without (G m b o) : (without G m).cell b o = if G b then .unset else m.cell b o := by
  simp only [NistP.Edge.Mem.cell, get_without]
  cases m[b]? <;> cases G b <;> simp

theorem spot_without {w} (h : ∀ g, G g → w ≠ .block g) : ρ.spot a64 p (without G m) w = ρ.spot a64 p m w := by
  cases w <;> try rfl
  rename_i b
  have : G b = false := Bool.eq_false_iff.2 fun c => h b c rfl
  simp [Frame.spot, get_without, this]

theorem inside {b o} (h : m.cell b o ≠ .unset) : ∃ x, m[b]? = some x ∧ o < x.cells.size := by
  rcases e : m[b]? with _ | x
  · simp [NistP.Edge.Mem.cell, e] at h
  · exact ⟨x, rfl, Nat.lt_of_not_le fun k => by simp [NistP.Edge.Mem.cell, e, Array.getElem?_eq_none k] at h⟩

/-- The addresses of the objects in `G`. -/
def Region (m : NistP.Edge.Mem) (G : Nat → Bool) (ρ : Frame) (a : W) : Prop :=
  ∃ g x, G g ∧ m[g]? = some x ∧ ρ.block g ≤ a.toNat ∧ a.toNat < ρ.block g + x.cells.size

def content (ρ : Frame) : Cell → Byte
  | .byte x => x.toBitVec
  | .part v i => byteOf [ρ.word v] i
  | .unset => 0

open Classical in
/-- `s` with the objects in `G` written to their addresses. -/
noncomputable def complete (m : NistP.Edge.Mem) (G : Nat → Bool) (ρ : Frame) (s : State) : State :=
  { s with mem := fun a => if h : Region m G ρ a then content ρ (m.cell h.choose (a.toNat - ρ.block h.choose)) else s.mem a }

theorem alike_complete (s) : Alike (Region m G ρ) (complete m G ρ s) s := ⟨rfl, rfl, fun _ h => dite_eq_right h⟩

theorem outside (sp : Spare a64 p m G ρ ρ') {w a} (h : ∀ g, G g → w ≠ .block g) (e : ρ.spot a64 p m w = some a) {x : W}
    (lo : a.1 ≤ x.toNat) (hi : x.toNat < a.1 + a.2.1) : ¬Region m G ρ x := fun ⟨g, y, c, e', lo', hi'⟩ => by
  have := (sp g (_, _, _) c (by simp only [Frame.spot, e']; rfl)).2.1 w a (h g c) e
  simp only [Apart] at this; omega

theorem beyond (sp : Spare a64 p m G ρ ρ') {w a} (e : ρ'.spot a64 p m w = some a) {x : W}
    (lo : a.1 ≤ x.toNat) (hi : x.toNat < a.1 + a.2.1) : ¬Region m G ρ x := fun ⟨g, y, c, e', lo', hi'⟩ => by
  have := (sp g (_, _, _) c (by simp only [Frame.spot, e']; rfl)).2.2 w a e
  simp only [Apart] at this; omega

theorem chosen (G : Nat → Bool) (w : Spot) : (∃ g, G g ∧ w = .block g) ∨ ∀ g, G g → w ≠ .block g :=
  (Classical.em _).imp_right fun h g c e => h ⟨g, c, e⟩

theorem calls_complete (sp : Spare a64 p m G ρ ρ') {entry args s} (c : ρ.Calls a64 p (without G m) entry args s) :
    ρ.Calls a64 p m entry args (complete m G ρ s) := by
  have low w a (e : ρ.spot a64 p m w = some a) : a.1 + a.2.1 < 2 ^ 64 - 2 ^ 32 := by
    rcases chosen G w with ⟨g, k, rfl⟩ | h
    · exact (sp g a k e).1
    · exact c.low w a ((spot_without h).trans e)
  have keep {w a} (h : ∀ g, G g → w ≠ .block g) (e : ρ.spot a64 p m w = some a) {x : W} (lo : a.1 ≤ x.toNat) (hi : x.toNat < a.1 + a.2.1) :
      (complete m G ρ s).mem x = s.mem x := (alike_complete s).2.2 x (outside sp h e lo hi)
  refine ⟨c.loaded, low, fun w w' a a' ne e e' wr => ?_, fun b x e => ?_, fun j d e => ⟨(c.data j d e).1, fun o lt => ?_⟩, fun b o => ?_,
    c.rip, c.args, c.sp, ?_, c.mxcsr⟩
  · rcases chosen G w with ⟨g, k, rfl⟩ | h
    · exact (sp g a k e).2.1 w' a' ne.symm e'
    rcases chosen G w' with ⟨g, k, rfl⟩ | h'
    · exact ((sp g a' k e').2.1 w a ne e).symm
    · exact c.apart w w' a a' ne ((spot_without h).trans e) ((spot_without h').trans e') wr
  · have := c.placed b _ (by rw [get_without, e]; rfl)
    cases hb : G b <;> simpa only [hb, ite_true, ite_false, Bool.false_eq_true] using this
  · have e' : ρ.spot a64 p m (.data j) = some ((ρ.env.sym (.data j)).toNat, d.size, false) := by simp only [Frame.spot, e]; rfl
    have := low _ _ e'
    rw [keep (w := .data j) (fun _ _ => nofun) e'] <;> first | exact (c.data j d e).2 o lt | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega)
  · by_cases u : m.cell b o = .unset
    · rw [u]; trivial
    obtain ⟨x, e, lt⟩ := inside u
    have e' : ρ.spot a64 p m (.block b) = some (ρ.block b, x.cells.size, x.writable) := by simp only [Frame.spot, e]; rfl
    have := low _ _ e'
    have k : (BitVec.ofNat 64 (ρ.block b + o)).toNat = ρ.block b + o := by rw [BitVec.toNat_ofNat]; dsimp only at this; omega
    cases hb : G b
    · have h := c.holds b o
      rw [cell_without, hb] at h
      rw [keep (fun g k e => by cases e; simp [hb] at k) e' (by simp only [k]; omega) (by simp only [k]; omega)]
      exact h
    · have r : Region m G ρ (.ofNat 64 (ρ.block b + o)) := ⟨b, x, hb, e, by omega, by omega⟩
      have same : r.choose = b := Classical.byContradiction fun ne => by
        obtain ⟨y, _, e'', lo, hi⟩ := r.choose_spec
        have := (sp b _ hb e').2.1 (.block r.choose) (_, _, _) (fun c => ne (Spot.block.inj c)) (by simp only [Frame.spot, e'']; rfl)
        simp only [Apart] at this; omega
      have : (complete m G ρ s).mem (.ofNat 64 (ρ.block b + o)) = content ρ (m.cell b o) :=
        (dite_eq_left r).trans (by rw [same, k, Nat.add_sub_cancel_left])
      rw [this]
      cases m.cell b o <;> first | rfl | trivial
  · rw [← c.link]
    cases a64
    · have e : ρ.spot false p m .link = some (ρ.sp.toNat, 8, false) := rfl
      have := low _ _ e
      dsimp only at this
      show (complete m G ρ s).mem.word ρ.sp 8 0 = s.mem.word ρ.sp 8 0
      rw [word_eq fun k lt => keep (w := .link) (fun _ _ => nofun) e (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    · show (complete m G ρ s).reg A64.link = s.reg A64.link
      rfl

theorem form_without {m' : NistP.Edge.Mem} (h : ∀ b, form m' b = form m b) (b) : form (without G m') b = form (without G m) b := by
  have := h b
  simp only [form, get_without] at this ⊢
  rcases e : m'[b]? with _ | x <;> rcases e' : m[b]? with _ | y <;> rw [e, e'] at this <;> simp at this ⊢
  obtain ⟨a, w, c, d, k⟩ := this
  rw [w] at k
  cases G b <;> simp [*]

theorem returns (sp : Spare a64 p m G ρ ρ') (sp' : Spare a64 p m G ρ' ρ) (env : ρ'.env = ρ.env) {entry args u s tr tr' r r'}
    (c : ρ.Calls a64 p m entry args (complete m G ρ s)) (c' : ρ'.Calls a64 p m entry args (complete m G ρ' s))
    (h : ρ.Returns a64 p m u (complete m G ρ s) tr r) (h' : ρ'.Returns a64 p m u (complete m G ρ' s) tr' r') (le : tr.length ≤ tr'.length) :
    ρ.Returns a64 p (without G m) u s tr (r.1, without G r.2) := by
  have far {ρ ρ' : Frame} (sp : Spare a64 p m G ρ ρ') {u s tr r} (c' : ρ'.Calls a64 p m entry args s) (h' : ρ'.Returns a64 p m u s tr r) :
      ∀ e ∈ tr, Avoids (Region m G ρ) e := fun e he k lt => by
    obtain ⟨_, _, _, _, _, _, _, _, safe⟩ := h'
    obtain z | ⟨w, a, e', lo, hi, -⟩ := safe e he
    · omega
    have := c'.low w a e'
    exact beyond sp e' (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have v := far sp' c h
  have v' := far sp c' h'
  obtain ⟨s₁, run, rip, stack, saved, value, holds, shape, safe⟩ := h
  obtain ⟨_, run', -⟩ := h'
  have own := avoids (t := complete m G ρ' s) run v (env ▸ run') v' ⟨rfl, rfl, fun a n =>
    ((alike_complete s).2.2 a fun k => n (.inl k)).trans ((alike_complete s).2.2 a fun k => n (.inr k)).symm⟩ le
  obtain ⟨s', run, reg, ip, mem⟩ := alike_steps run own (alike_complete s)
  refine ⟨s', run, ip ▸ rip, reg ▸ stack, reg ▸ saved, reg ▸ value, fun b o => ?_, form_without shape, fun e he => ?_⟩
  · rw [cell_without]
    cases hb : G b
    · by_cases u : r.2.cell b o = .unset
      · simp only [u]; trivial
      obtain ⟨x, e, lt⟩ := inside u
      have := shape b
      simp only [form, e, Option.map_some] at this
      obtain ⟨y, e', k⟩ := Option.map_eq_some_iff.1 this.symm
      have size : y.cells.size = x.cells.size := congrArg (·.1) k
      have e'' : ρ.spot a64 p m (.block b) = some (ρ.block b, y.cells.size, y.writable) := by simp only [Frame.spot, e']; rfl
      have := c.low _ _ e''
      have k : (BitVec.ofNat 64 (ρ.block b + o)).toNat = ρ.block b + o := by rw [BitVec.toNat_ofNat]; dsimp only at this; omega
      rw [← mem _ (outside sp (fun g k e => by cases e; simp [hb] at k) e'' (by simp only [k]; omega) (by simp only [k]; omega))]
      exact holds b o
    · trivial
  · obtain z | ⟨w, a, e', lo, hi, st⟩ := safe e he
    · exact .inl z
    rcases chosen G w with ⟨g, k, rfl⟩ | h
    · refine .inl (Nat.eq_zero_of_not_pos fun pos => own e he 0 pos ?_)
      obtain ⟨x, e'', rfl⟩ := Option.map_eq_some_iff.1 e'
      exact ⟨g, x, k, e'', by simpa using lo, by simp at hi ⊢; omega⟩
    · exact .inr ⟨w, a, (spot_without h).trans e', lo, hi, st⟩

end

theorem move {a64 p m G β} {ρ : Frame} (room : Room a64 p m G ρ β) {entry args s} (free : Free G m args)
    (c : ρ.Calls a64 p (without G m) entry args s) : Frame.Calls { ρ with block := β } a64 p (without G m) entry args s := by
  obtain ⟨same, al, -, sp'⟩ := room
  have word v (h : ∀ q, v = .ptr q → G q.blk = false) : Frame.word { ρ with block := β } v = ρ.word v := by
    cases v <;> try rfl
    simp [Frame.word, same _ (h _ rfl)]
  have old {w} (h : ∀ g, G g → w ≠ .block g) : Frame.spot { ρ with block := β } a64 p (without G m) w = ρ.spot a64 p (without G m) w := by
    cases w <;> try rfl
    rename_i b
    simp [Frame.spot, same b (Bool.eq_false_iff.2 fun c => h b c rfl)]
  have less {w a} (e : Frame.spot { ρ with block := β } a64 p (without G m) w = some a) :
      ∃ n, a.2.1 ≤ n ∧ Frame.spot { ρ with block := β } a64 p m w = some (a.1, n, a.2.2) := by
    cases w <;> try exact ⟨_, Nat.le_refl _, e⟩
    simp only [Frame.spot, get_without, Option.map_map, Option.map_eq_some_iff] at e ⊢
    obtain ⟨x, e, rfl⟩ := e
    exact ⟨x.cells.size, by dsimp; split <;> simp, x, e, by dsimp; split <;> rfl⟩
  refine ⟨c.loaded, fun w a e => ?_, fun w w' a a' d e e' wr => ?_, fun b x e => ?_, c.data, fun b o => ?_, c.rip, fun i v e => ?_, c.sp, c.link, c.mxcsr⟩
  · rcases chosen G w with ⟨g, k, rfl⟩ | h
    · obtain ⟨n, le, e⟩ := less e
      have := (sp' g _ k e).1
      dsimp only at this; omega
    · exact c.low w a ((old h).symm.trans e)
  · rcases chosen G w with ⟨g, k, rfl⟩ | h
    · obtain ⟨n, le, e⟩ := less e
      obtain ⟨n', le', e'⟩ := less e'
      have := (sp' g _ k e).2.1 w' _ d.symm e'
      simp only [Apart] at this; omega
    rcases chosen G w' with ⟨g, k, rfl⟩ | h'
    · obtain ⟨n, le, e⟩ := less e
      obtain ⟨n', le', e'⟩ := less e'
      have := (sp' g _ k e').2.1 w _ d e
      simp only [Apart] at this; omega
    · exact c.apart w w' a a' d ((old h).symm.trans e) ((old h').symm.trans e') wr
  · cases g : G b
    · have := c.placed b x e
      simpa only [same b g] using this
    · rw [get_without] at e
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have := al b y g e'
      simp [g, this.1, this.2]
  · have h := c.holds b o
    rw [cell_without] at h ⊢
    cases g : G b
    · simp only [g, Bool.false_eq_true, ite_false, same b g] at h ⊢
      split <;> rename_i e' <;> rw [e'] at h
      · exact h
      · rw [word _ fun q a => free q (.inr ⟨b, o, _, g, a ▸ e'⟩)]; exact h
      · trivial
    · trivial
  · rw [word v fun q a => free q (.inl (a ▸ List.mem_of_getElem? e))]; exact c.args i v e

/-- Let a state be a call in which the objects in `G` are missing, nothing points to them, and there is room for them in two places. The machine then
runs to a state that represents a result of the call, again without these objects, and accesses only what remains. The result leaves the missing
objects as they were, and the trace is a function of the class, the frame and the second places. -/
theorem absent {B : Build} {E κ} (h : B.Runs E κ) (d : Derived E) : ∃ T : String → Nat → Frame → (Nat → Nat) → List Event,
    ∀ f args m, f ≠ "memcmp" → (∃ r, E f args m r) → ∃ p ∈ B.asm, ∃ entry, p.labels.lookup f = some entry ∧
      ∀ G (ρ : Frame) β s u, Free G m args → Room B.a64 p m G ρ β → ρ.Calls B.a64 p (without G m) entry args s →
        ∃ r, E f args m r ∧ (∀ g o, G g → r.2.cell g o = m.cell g o) ∧ ∃ σ ∈ [ρ, { ρ with block := β }],
          σ.Returns B.a64 p (without G m) u s (T f (κ f args m) ρ β) (r.1, without G r.2) := by
  obtain ⟨T, h⟩ := h
  refine ⟨fun f n ρ β => if (T f n ρ).length ≤ (T f n { ρ with block := β }).length then T f n ρ else T f n { ρ with block := β },
    fun f args m ne ex => ?_⟩
  obtain ⟨-, p, hp, entry, e, -, h⟩ := h f args m ne ex
  refine ⟨p, hp, entry, e, fun G ρ β s u free room c => ?_⟩
  have same {r} (x : E f args m r) g o (k : G g) : r.2.cell g o = m.cell g o :=
    (d f args m r x g o).resolve_right fun ⟨⟨q, a, e⟩, _⟩ => by simp [← e, free q (.inl a)] at k
  have c' := calls_complete room.there (move room free c)
  have c := calls_complete room.here c
  obtain ⟨r, x, k⟩ := h ρ _ u c
  obtain ⟨r', x', k'⟩ := h _ _ u c'
  dsimp only
  split
  · exact ⟨r, x, same x, ρ, .head _, returns room.here room.there rfl c c' k k' ‹_›⟩
  · exact ⟨r', x', same x', _, .tail _ (.head _), returns room.there room.here rfl c' c k' k (by omega)⟩

/-! ## The premises can be met -/

def lift (τ : Nat → Nat) : Spot → Spot
  | .block b => .block (τ b)
  | w => w

def object : Spot → Bool
  | .block _ => true
  | _ => false

/-- In the memories of `Framed`, of half the number of objects, there are calls without any objects to which nothing points. -/
theorem room {B : Build} (h : B.Framed) {p} (hp : p ∈ B.asm) (entry) (args : List Val) (m : NistP.Edge.Mem) (G : Nat → Bool)
    (len : args.length ≤ if B.a64 then 8 else 6) (few : m.size ≤ 2 ^ 19) (hm : ∀ x ∈ m, x.cells.size ≤ 2 ^ 32 ∧ x.align ∣ 2 ^ 32 ∧ x.addr = none)
    (free : Free G m args) : ∃ (ρ : Frame) (β : Nat → Nat) (s : State), Room B.a64 p m G ρ β ∧ ρ.Calls B.a64 p (without G m) entry args s := by
  let n : NistP.Edge.Mem := m.map ({ · with writable := true })
  obtain ⟨ρ, s, c⟩ := h p hp entry args (n ++ n) len (by simp [n]; omega) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 ((Array.mem_append.1 hx).elim id id)
    exact hm y hy
  generalize B.a64 = a64 at *
  let τ (k b : Nat) := if G b then k * m.size + b else b
  let σ k : Frame := { ρ with block b := ρ.block (τ k b) }
  have get {k b : Nat} {x : NistP.Edge.Block} (lt : k < 2) (e : m[b]? = some x) : (n ++ n)[τ k b]? = some { x with writable := true } := by
    have := (Array.getElem?_eq_some_iff.1 e).1
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals cases g : G b <;> simp [τ, g, n, Array.getElem?_append, this, (Array.getElem?_eq_some_iff.1 e).2]
  have spot {k w a} (lt : k < 2) (e : (σ k).spot a64 p m w = some a) :
      ρ.spot a64 p (n ++ n) (lift (τ k) w) = some (a.1, a.2.1, a.2.2 || object w) ∧ ∀ b, w = .block b → b < m.size := by
    cases w <;> try exact ⟨e.trans (by simp [object]), fun _ h => nomatch h⟩
    obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨by simp [lift, object, Frame.spot, get lt e', σ], by rintro _ ⟨⟩; exact (Array.getElem?_eq_some_iff.1 e').1⟩
  have ne {k k' w w' a a'} (lt : k < 2) (lt' : k' < 2) (e : (σ k).spot a64 p m w = some a) (e' : (σ k').spot a64 p m w' = some a')
      (h : w ≠ w' ∨ k ≠ k' ∧ ∃ g, G g ∧ w = .block g) : lift (τ k) w ≠ lift (τ k') w' := by
    have x := (spot lt e).2
    have y := (spot lt' e').2
    cases w <;> cases w' <;> simp only [lift, ne_eq, reduceCtorEq, not_false_eq_true, and_false, exists_false, or_false] at h ⊢ <;> try exact h
    rename_i b b'
    have x := x b rfl
    have y := y b' rfl
    simp only [Spot.block.injEq, exists_eq_right'] at h ⊢
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals obtain rfl | rfl : k' = 0 ∨ k' = 1 := by omega
    all_goals cases g : G b <;> cases g' : G b' <;> simp [τ, g, g'] at h ⊢ <;> first | omega | (rintro rfl; simp [g] at g')
  have spare {k k'} (lt : k < 2) (lt' : k' < 2) (d : k ≠ k') : Spare a64 p m G (σ k) (σ k') := fun g a hg e =>
    ⟨(c.low _ _ (spot lt e).1 :), fun w a' h e' => (c.apart _ _ _ _ (ne lt lt e e' (.inl h.symm)) (spot lt e).1 (spot lt e').1 (by simp [object]) :),
      fun w a' e' => (c.apart _ _ _ _ (ne lt lt' e e' (.inr ⟨d, g, hg, rfl⟩)) (spot lt e).1 (spot lt' e').1 (by simp [object]) :)⟩
  have word k v (h : ∀ q, v = .ptr q → G q.blk = false) : (σ k).word v = ρ.word v := by
    cases v <;> try rfl
    simp [Frame.word, σ, τ, h _ rfl]
  have less {k w a} (e : (σ k).spot a64 p (without G m) w = some a) : ∃ n, a.2.1 ≤ n ∧ (σ k).spot a64 p m w = some (a.1, n, a.2.2) := by
    cases w <;> try exact ⟨_, Nat.le_refl _, e⟩
    simp only [Frame.spot, get_without, Option.map_map, Option.map_eq_some_iff] at e ⊢
    obtain ⟨x, e, rfl⟩ := e
    exact ⟨x.cells.size, by dsimp; split <;> simp, x, e, by dsimp; split <;> rfl⟩
  have calls {k} (lt : k < 2) : (σ k).Calls a64 p (without G m) entry args s := by
    refine ⟨c.loaded, fun w a e => ?_, fun w w' a a' d e e' wr => ?_, fun b x e => ?_, c.data, fun b o => ?_, c.rip, fun i v e => ?_, c.sp, c.link, c.mxcsr⟩
    · obtain ⟨_, le, e⟩ := less e
      have := c.low _ _ (spot lt e).1
      dsimp only at this; omega
    · obtain ⟨_, le, e⟩ := less e
      obtain ⟨_, le', e'⟩ := less e'
      have := c.apart _ _ _ _ (ne lt lt e e' (.inl d)) (spot lt e).1 (spot lt e').1 (by simp [wr])
      dsimp only at this; omega
    · rw [get_without] at e
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      have := c.placed _ _ (get lt e')
      split <;> exact this
    · rw [cell_without]
      cases g : G b
      · by_cases u : m.cell b o = .unset
        · simp only [u]; trivial
        obtain ⟨x, e, -⟩ := inside u
        have t : τ k b = b := by simp [τ, g]
        have h := c.holds b o
        rw [show (n ++ n).cell b o = m.cell b o by simp only [NistP.Edge.Mem.cell, t ▸ get lt e, e]; rfl] at h
        simp only [Bool.false_eq_true, ite_false, show (σ k).block b = ρ.block b from congrArg _ t]
        split <;> rename_i e' <;> rw [e'] at h
        · exact h
        · rw [word k _ fun q a => free q (.inr ⟨b, o, _, g, a ▸ e'⟩)]; exact h
        · trivial
      · trivial
    · rw [word k v fun q a => free q (.inl (a ▸ List.mem_of_getElem? e))]; exact c.args i v e
  refine ⟨σ 0, (σ 1).block, s, ⟨fun b g => by simp [σ, τ, g], fun g x _ e => ?_, spare (k' := 1) (by decide) (by decide) (by decide),
    spare (k := 1) (by decide) (by decide) (by decide)⟩, calls (by decide)⟩
  have n := (hm x (Array.mem_of_getElem? e)).2.2
  exact ⟨n, by simpa only [n, Option.elim_none] using c.placed _ _ (get (k := 1) (by decide) e)⟩

/-- A buffer, and an object that holds a byte of a pointer to it. -/
def job : NistP.Edge.Mem := #[⟨#[.unset], true, 8, none, 0⟩, ⟨#[.part (.ptr ⟨0, 0, 1, 0⟩) 0], true, 8, none, 0⟩]

def put (a : Nat) : Frame := ⟨⟨fun _ => none, fun _ => 0⟩, fun b => if b = 1 then a else 1032, fun _ => 0, 512, 0⟩

def lacking : State := ⟨fun l => if l = (Frame.abi true).sp then 512 else if l = (Frame.abi true).arg 0 then 1032 else 0, fun _ => 0, 0⟩

theorem calls_lacking {a} (h : a = 2048 ∨ a = 4096) : (put a).Calls true ⟨[], [], []⟩ (without (· == 1) job) 0 [.ptr ⟨0, 0, 1, 0⟩] lacking := by
  have spots {w x} (e : (put a).spot true ⟨[], [], []⟩ (without (· == 1) job) w = some x) :
      w = .stack ∧ x = (0, 512, true) ∨ w = .block 0 ∧ x = (1032, 1, true) ∨ w = .block 1 ∧ x = (a, 0, true) := by
    rcases w with _ | _ | _ | _ | _ | _ <;> simp [Frame.spot, put, job, without] at e <;> simp [← e]
  refine ⟨by simp [Loaded], fun w x e => ?_, fun w w' x x' ne e e' _ => ?_, fun b x e => ?_, nofun, fun b o => ?_, rfl, fun i v e => ?_, ⟨rfl, ?_⟩, rfl, nofun⟩
  · rcases spots e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only <;> omega
  · rcases spots e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases spots e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact (ne rfl).elim | (dsimp only; omega)
  · rcases b with _ | _ | b <;> simp [job, without] at e <;> subst e <;> simp [put] <;> omega
  · rw [cell_without]; rcases b with _ | _ | b <;> rcases o with _ | o <;> trivial
  · cases i <;> cases e; rfl
  · exact (by decide : 512 ≤ (512 : W).toNat ∧ (512 : W).toNat % 16 = 0)

theorem spare_job {a a'} (h : a = 2048 ∧ a' = 4096 ∨ a = 4096 ∧ a' = 2048) : Spare true ⟨[], [], []⟩ job (· == 1) (put a) (put a') := fun g x hg e => by
  cases beq_iff_eq.1 hg
  have spots {a w x} (e : (put a).spot true ⟨[], [], []⟩ job w = some x) :
      w = .stack ∧ x = (0, 512, true) ∨ w = .block 0 ∧ x = (1032, 1, true) ∨ w = .block 1 ∧ x = (a, 1, true) := by
    rcases w with _ | _ | _ | _ | _ | _ <;> simp [Frame.spot, put, job] at e <;> simp [← e]
  obtain ⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩ | ⟨-, rfl⟩ := spots e
  refine ⟨by dsimp only; omega, fun w y ne e => ?_, fun w y e => ?_⟩
  · rcases spots e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> first | exact (ne rfl).elim | (simp only [Apart]; omega)
  · rcases spots e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (simp only [Apart]; omega)

theorem room_job : Room true ⟨[], [], []⟩ job (· == 1) (put 2048) (put 4096).block :=
  ⟨fun b g => by simp [put, beq_eq_false_iff_ne.1 g], fun g x k e => by cases beq_iff_eq.1 k; cases e; exact ⟨rfl, by decide⟩,
    spare_job (.inl ⟨rfl, rfl⟩), spare_job (.inr ⟨rfl, rfl⟩)⟩

theorem free_job : Free (· == 1) job [.ptr ⟨0, 0, 1, 0⟩] := by
  rintro q (a | ⟨_ | _ | b, _ | o, i, g, e⟩) <;> first | (cases List.mem_singleton.1 a; rfl) | (cases g; done) | cases e

/-- The state is a call without the second object, but not a call in the whole memory, wherever that object is placed. -/
theorem not_calls (a) : ¬(put a).Calls true ⟨[], [], []⟩ job 0 [.ptr ⟨0, 0, 1, 0⟩] lacking :=
  fun c => absurd (show (0 : Byte) = byteOf [.ofNat 64 (1032 + 0)] 0 from c.holds 1 0) (by decide)

end PQ.Join.Absent
