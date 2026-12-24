import Small.Lift
import Small.Mem
import Small.Permute
import Sponge.Machine
/-! Each move of the small machine is a move on the model. -/
open MlDsa
namespace Small.Bridge.Lift
open Lang Processor Sim Isa

def down (T : Small.Target) (V : View) (c : Processor.Call) (J : Small.State → Small.State) : Small.Call :=
  ⟨T, c.I, place V c.P, c.entry, c.work, c.head, c.lens, J, c.ideal⟩
def up (f : List Nat → List Nat) : Ev → Ev
  | .leak l => .leak (f l)
  | e => e
def map (T : Small.Target) (V : View) (c : Processor.Call) : Ev → Ev := up (lifted V (op T c.I.bytes.toArray) c.P.code)
/-- What holds of a call throughout, with n bytes of memory. -/
structure Set (T : Small.Target) (V : View) (c : Processor.Call) (n : Nat) : Prop where
  pair : Pair T V
  target : c.T = V.T
  within : Within c.rights n ∧ n < 2 ^ 64
  fixed : ∀ k < c.I.bytes.length, Fixed c.rights (c.P.code + k)
  stack : c.I.stack ≤ c.top ∧ 2 ≤ c.I.stack
  hooks : ∀ h ∈ c.I.hooks, h.2.2 < 30
structure Inv (V : View) (c : Processor.Call) (n : Nat) (s : Small.State) (σ : Core.State) : Prop where
  rel : Rel V s σ
  ip : s.ip = σ.rip.toNat
  size : s.mem.size = n
  image : ∀ k < c.I.bytes.length, (σ.mem (.ofNat 64 (c.P.code + k))).toNat = rd c.I.bytes.toArray k
  sp : val σ c.T.sp ≤ c.top + c.over

variable {T : Small.Target} {V : View} {c : Processor.Call} {n : Nat} {J : Small.State → Small.State} {s t : Small.State} {σ : Core.State}
theorem down_eq : (down T V c J).T = T ∧ (down T V c J).I = c.I ∧ (down T V c J).work = c.work ∧ (down T V c J).junk = J ∧
    (down T V c J).P.code = c.P.code ∧ (down T V c J).P.work = c.P.work ∧ (down T V c J).P.shell = c.P.shell ∧
    (down T V c J).P.regs = regs V c.P.regs ∧ (down T V c J).P.back = c.P.back ∧ (down T V c J).ideal = c.ideal := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem top_eq (f : Fits T V) (e : c.T = V.T) : (down T V c J).top = c.top := by
  have := f.sp
  show rd (regs V _) T.sp = _
  rw [rd_regs _ (by omega), f.sp.2.2, Processor.Call.top, e]
theorem over_eq (f : Fits T V) (e : c.T = V.T) : (down T V c J).over = c.over := by
  show (if T.pushes then 8 else 0) = if c.T.link = none then 8 else 0
  rw [e]
  rcases f.link with ⟨a, b, -⟩ | ⟨a, -, l, b, -⟩ <;> simp [a, b]
theorem args_len (f : Fits T V) : T.args.length = V.T.args.length := by simpa using congrArg List.length (f.args.2 fun _ => 0)
theorem rights_eq (f : Fits T V) (e : c.T = V.T) : (down T V c J).rights = c.rights := by
  unfold Small.Call.rights Processor.Call.rights
  rw [top_eq f e, over_eq f e, e, ← args_len f]; rfl
theorem Set.fits (S : Set T V c n) : Fits T V := S.pair.fits
theorem Set.sp (S : Set T V c n) (h : Rel V s σ) : s.reg T.sp = val σ c.T.sp := by
  have := S.fits.sp; rw [h.reg _ (by omega), this.2.2, S.target]; rfl
theorem Set.fp (S : Set T V c n) (h : Rel V s σ) : s.reg T.fp = val σ c.T.fp := by
  have := S.fits.fp; rw [h.reg _ (by omega), this.2, S.target]; rfl
theorem Set.arg (S : Set T V c n) (h : Rel V s σ) {j} (hj : j < 5) : s.reg (T.args.getD j 0) = val σ (c.T.args.getD j 0) := by
  have l : 5 ≤ T.args.length := by rcases S.pair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have l' := args_len S.fits
  have e := congrArg (·[j]?) (S.fits.args.2 σ.reg)
  have a : j < T.args.length := by omega
  have b : j < V.T.args.length := by omega
  simp only [List.getElem?_map, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.map_some, Option.some.injEq] at e
  rw [S.target, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.getD_some,
    Option.getD_some, h.reg _ (by have := S.fits.args.1 _ (List.getElem_mem a); omega), e]; rfl
theorem Set.code (S : Set T V c n) : c.P.code + c.I.bytes.length ≤ n := S.within.1 (c.P.code, c.I.bytes.length) (by simp [Processor.Call.rights])
theorem Set.nat (S : Set T V c n) {k} (h : k < c.I.bytes.length) : (BitVec.ofNat 64 (c.P.code + k)).toNat = c.P.code + k := by
  have := S.code; have := S.within.2; rw [BitVec.toNat_ofNat]; omega
theorem Set.read (S : Set T V c n) (I : Inv V c n s σ) {a k x} (e : (down T V c J).read s a k = some x) : c.read σ a k = some x ∧ a + k ≤ n := by
  unfold Small.Call.read at e
  rw [rights_eq S.fits S.target] at e
  split at e <;> cases e
  next i =>
  have le := Sim.inside_le S.within.1 (fun r m => List.mem_cons_of_mem _ (l := _ ++ _) m) i
  exact ⟨by rw [Processor.Call.read, if_pos i, ← bytes_eq I.rel (I.size ▸ le)]; rfl, le⟩

theorem jumped {R f off x} (e : Mop.run R s f (.jump none off) = some (t, x)) : ∃ ip, ip = (s.ip + off) % 2 ^ 64 ∧ t = { s with ip := ip } := by
  cases e; exact ⟨_, rfl, rfl⟩
theorem around {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (b + (a + 2 ^ 64 - b)) % 2 ^ 64 = a := by omega
theorem leave (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g) {l keep free}
    (hk : ∀ r < 64, ∀ x ∈ parts V r, x ∈ keep ↔ r ∉ l) (hs : T.sp ∉ l) (hk' : c.T.sp ∈ keep)
    (hf : ∀ a, free a = true → c.P.work ≤ a ∧ a < c.P.work + c.work ∨ c.foreign a = true) (e : (down T V c J).leave s l free = some t) :
    ∃ τ, c.leave σ keep free = some τ ∧ Inv V c n t τ ∧ t.ghost = g := by
  have f := S.fits
  unfold Small.Call.leave at e
  simp only [rights_eq f S.target, down_eq, hJ, S.sp I.rel] at e
  have R := junk_rel f I.rel (c.junk σ) 0 g hk hs (fun a => c.rights.stack.1 ≤ a ∧ a < val σ c.T.sp ∨ free a = true) σ.rip
  rw [I.size] at R
  dsimp only at R
  generalize hu : Small.State.mk _ _ _ _ _ _ = u at R e
  have u1 : u.ghost = g := by rw [← hu]; rfl
  have u2 : u.mem.size = n := by rw [← hu]; simpa using I.size
  have u3 : u.ip = s.ip := by rw [← hu]
  have u4 : u.reg T.sp = val σ c.T.sp := by rw [S.sp R, val, val]; dsimp only; rw [if_pos hk']
  have im : ∀ k < c.I.bytes.length, ¬ (c.rights.stack.1 ≤ (BitVec.ofNat 64 (c.P.code + k)).toNat ∧
      (BitVec.ofNat 64 (c.P.code + k)).toNat < val σ c.T.sp ∨ free (BitVec.ofNat 64 (c.P.code + k)).toNat = true) := fun k h => by
    rw [S.nat h]
    have a := S.fixed k h _ List.mem_cons_self
    have b := S.fixed k h (c.P.work, c.work) (by simp [Processor.Call.rights])
    have := I.sp; have := S.stack.1
    simp only [Processor.Call.rights] at a b ⊢
    rintro (z | z)
    · omega
    · rcases hf _ z with w | w
      · omega
      · rw [Processor.Call.foreign, inside_iff.2 ⟨(c.P.code, c.I.bytes.length), by simp [Processor.Call.rights], by simp only; omega, by simp only; omega⟩] at w; cases w
  replace e : ∃ x, Mop.run c.rights u none (if T.pushes then .ret (some T.sp) else .jump none (s.reg 30 + 2 ^ 64 - s.ip)) = some (t, x) := by
    obtain ⟨⟨x, xl⟩, e', z⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨xl, Option.some.inj z ▸ e'⟩
  obtain ⟨x, e⟩ := e
  unfold Processor.Call.leave
  rcases f.link with ⟨a, b, al⟩ | ⟨a, al, k, b, -, -, w⟩
  · rw [if_pos a] at e
    obtain ⟨y, e', z⟩ := Option.bind_eq_some_iff.1 e
    clear e
    simp only [popped, u4] at e'
    split at e' <;> cases e'
    next i =>
    cases z
    have le := Sim.inside_le S.within.1 (by simp) i
    have lt := S.within.2
    have e8 : (σ.reg c.T.sp + 8).toNat = val σ c.T.sp + 8 := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show val σ c.T.sp + 8 < _; omega)
    simp only [S.target.symm ▸ b, if_pos i]
    refine ⟨_, rfl, ⟨?_, ?_, u2, fun k h => ?_, ?_⟩, u1⟩
    · have := set_rel R (r := T.sp) (l := c.T.sp) (x := σ.reg c.T.sp + 8) (by have := f.sp; omega)
        (S.target ▸ (f.back _ (by simp [Machine.Target.held])).2.1) (S.target ▸ f.up _ _) ⟨by have := f.sp; omega, fun _ => by rw [al, Nat.mod_one]⟩
        (Small.load u.mem (val σ c.T.sp) 8) (.ofNat 64 (Machine.load (fun a => if c.rights.stack.1 ≤ a.toNat ∧ a.toNat < val σ c.T.sp ∨ free a.toNat = true
          then (c.junk σ).mem a else σ.mem a) (val σ c.T.sp) 8))
      rw [e8] at this
      have q : (fun l => if l = c.T.sp then σ.reg l + 8 else if l ∈ keep then σ.reg l else (c.junk σ).reg l) =
          fun l => if l = c.T.sp then σ.reg c.T.sp + 8 else if l ∈ keep then σ.reg l else (c.junk σ).reg l := funext fun y => by
        split
        · next q => rw [q]
        · rfl
      rw [q]; exact this
    · show Small.load u.mem _ 8 = _
      rw [BitVec.toNat_ofNat, ← load_eq R (by omega)]; exact (Nat.mod_eq_of_lt Small.load_lt).symm
    · exact (congrArg _ (if_neg (im k h))).trans (I.image k h)
    · show (ite _ _ _ : Isa.W).toNat ≤ _
      rw [if_pos rfl, e8]
      have := S.stack.1
      simp only [inside, Processor.Call.rights, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at i
      omega
  · rw [if_neg (by simp [a])] at e
    obtain ⟨ip, hp, rfl⟩ := jumped e
    simp only [S.target.symm ▸ b]
    refine ⟨_, rfl, ⟨⟨R.size, R.reg, R.mem, R.flag, R.align⟩, ?_, u2, fun k h => ?_, ?_⟩, u1⟩
    · show ip = (σ.reg k).toNat
      rw [hp, u3, I.rel.reg 30 (by decide), w, I.ip]; exact around (σ.reg k).isLt σ.rip.isLt
    · exact (congrArg _ (if_neg (im k h))).trans (I.image k h)
    · show (ite _ _ _ : Isa.W).toNat ≤ _
      rw [if_pos hk']; exact I.sp

theorem guard_some {p : Prop} [Decidable p] {x} (h : (guard p : Option Unit) = some x) : p := by
  unfold guard at h; split at h
  · assumption
  · cases h
theorem out (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g) {k l} (e : (down T V c J).out k s = some (l, t)) :
    ∃ τ, c.out k σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g := by
  have f := S.fits
  unfold Small.Call.out at e
  simp only [over_eq f S.target, down_eq, S.arg I.rel (j := 0) (by decide), S.arg I.rel (j := 1) (by decide), S.arg I.rel (j := 2) (by decide), S.arg I.rel (j := 3) (by decide),
    S.arg I.rel (j := 4) (by decide), S.sp I.rel] at e
  obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨a, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t', e3, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨u, v⟩, e4, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r2, le⟩ := S.read I (J := J) e2
  obtain ⟨τ, r3, i, gh⟩ := leave S I hJ (keep := c.T.held) (fun r h x m => S.target ▸ (f.held r h x m).1)
    (fun m => f.span.2.1 (List.mem_append_left _ m)) List.mem_cons_self (free := c.foreign) (fun _ => .inr)
    (by rw [← e3]; unfold Small.Call.foreign Processor.Call.foreign; rw [rights_eq f S.target])
  have sh : map T V c (.leak (s.ip :: u :: v :: s.r.toList)) = .leak (σ.rip.toNat :: c.T.seen.map (val σ)) := by
    have z : (s.ip :: u :: v :: s.r.toList).length = 67 := by simp [I.rel.size.1]
    show Ev.leak (lifted ..) = _
    rw [lifted.eq_def, if_neg (by omega), if_pos z, S.target, ← seen_eq f I.rel e4 (x := []), List.append_nil, ← I.ip]; rfl
  unfold Processor.Call.out
  simp only [e1, r2, r3, Option.bind_eq_bind, Option.bind_some]
  dsimp only at e
  split at e
  · next q =>
    cases e
    refine ⟨τ, ?_, i, gh⟩
    rw [if_pos q, List.map_cons, sh]
    refine congrArg (fun x => some ([_, Ev.reveal x], τ)) (List.map_congr_left fun j m => (load_eq I.rel ?_).symm)
    have := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (List.mem_range.1 m))) (Nat.mul_div_le _ _)
    rw [I.size]; rw [Nat.mul_succ] at this; omega
  · next q =>
    obtain ⟨b, e5, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    refine ⟨τ, ?_, i, gh⟩
    rw [if_neg q, (S.read I (J := J) e5).1, List.map_cons, sh]; rfl

theorem spliced (S : Set T V c n) (I : Inv V c n s σ) {a k} {y : List Nat} (i : inside c.rights.write a k = true) (hy : y.length ≤ k) :
    Inv V c n { s with mem := Lang.splice s.mem a y.toArray } { σ with mem := Machine.splice σ.mem a y } := by
  refine ⟨splice_rel I.rel size_splice fun j h => ?_, I.ip, size_splice.trans I.size, fun j h => ?_, I.sp⟩
  · rw [size_splice] at h
    rw [rd_splice, rd_toArray, List.size_toArray]; simp only [h, and_true]
  · have := (S.fixed j h).out (fun r m => List.mem_cons_of_mem _ m) i
    show BitVec.toNat (Machine.splice ..) = _
    rw [Machine.splice, S.nat h, if_neg (by omega)]; exact I.image j h
theorem lifted_same {ops code} {l : List Nat} (h : 4 < l.length ∧ l.length < 67) : lifted V ops code l = l := by
  rw [lifted.eq_def, if_neg (by omega), if_neg (by omega), if_pos h.1]
theorem inner (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g)
    (e : (down T V c J).leave s (T.free ++ T.own) (fun a => val σ c.T.fp ≤ a ∧ a < c.P.work + c.work) = some t) {k}
    (i : inside [(c.P.work, c.work)] (val σ c.T.fp) k = true) :
    (∃ τ, c.leave σ (c.T.sp :: c.T.fp :: c.T.kept) (fun a => val σ c.T.fp ≤ a ∧ a < c.P.work + c.work) = some τ ∧ Inv V c n t τ ∧ t.ghost = g) ∧
      val σ c.T.fp + k ≤ s.mem.size := by
  refine ⟨leave S I hJ (fun r h x m => S.target ▸ (S.fits.held r h x m).2.1) S.fits.span.2.1 List.mem_cons_self (fun a h => ?_) e,
    I.size ▸ Sim.inside_le S.within.1 (by simp [Processor.Call.rights]) i⟩
  simp only [inside, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at i h
  exact .inl (by omega)
theorem mapM_same {f g : Nat → Option Bytes} : ∀ {l : List Nat} {p}, (∀ j ∈ l, ∀ x, f j = some x → g j = some x) → l.mapM f = some p → l.mapM g = some p
  | [], _, _, e => e
  | a :: l, _, h, e => by
    rw [List.mapM_cons] at e ⊢
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e2, e⟩ := Option.bind_eq_some_iff.1 e
    rw [h a List.mem_cons_self x e1, mapM_same (fun j m => h j (List.mem_cons_of_mem _ m)) e2]; exact e
/-- The steps of a call of a hash function. -/
theorem hash_parts {c : Small.Call} {O : Oracle} {d k l} (e : (c.hash (m := Id) O d k s).run = some (l, t)) :
    let x (j : Nat) := Small.load s.mem (s.reg c.T.fp + 8 + 8 * j) 8
    ∃ p u, (List.range k).mapM (fun j => c.read s (x (2 * j)) (x (2 * j + 1))) = some p ∧
      (inside [(c.P.work, c.work)] (s.reg c.T.fp) (24 + 16 * k) ∧ inside c.rights.write (x (2 * k)) (x (2 * k + 1))) ∧
      c.leave s (c.T.free ++ c.T.own) (fun a => s.reg c.T.fp ≤ a ∧ a < c.P.work + c.work) = some u ∧
      l = [.leak (s.ip :: u.ip :: s.reg c.T.fp :: s.reg c.T.sp :: Small.load s.mem (s.reg c.T.fp) 8 :: (List.range (2 * k + 2)).map x),
        .hash d (p.map (·.length)) (x (2 * k + 1))] ∧
      t = { u with mem := Lang.splice u.mem (x (2 * k)) (Id.run (xof (m := Id) O d p.flatten (x (2 * k + 1)))).toArray } := by
  intro x
  unfold Small.Call.hash at e
  dsimp only at e
  generalize e1 : List.mapM (m := Option) _ (List.range k) = p at e
  generalize e3 : c.leave s _ _ = u at e
  unfold guard at e
  cases p; · cases e
  split at e
  case isFalse => cases e
  cases u <;> cases e
  exact ⟨_, _, rfl, ‹_›, rfl, rfl, rfl⟩
theorem hash (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g) {O : Oracle} {d k l} (hk : k < 30)
    (e : ((down T V c J).hash (m := Id) O d k s).run = some (l, t)) :
    ∃ τ, (c.hash (m := Id) O d k σ).run = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g := by
  obtain ⟨p, u, e1, e2, e3, rfl, rfl⟩ := hash_parts e
  simp only [rights_eq S.fits S.target, down_eq, S.fp I.rel] at e1 e2 e3 ⊢
  obtain ⟨⟨τ, r3, i, gh⟩, le⟩ := inner S I hJ e3 e2.1
  have x : ∀ j < 2 * k + 2, Small.load s.mem (val σ c.T.fp + 8 + 8 * j) 8 = Machine.load σ.mem (val σ c.T.fp + 8 + 8 * j) 8 :=
    fun j h => load_eq I.rel (by omega)
  have r1 := mapM_same (g := fun j => c.read σ (Machine.load σ.mem (val σ c.T.fp + 8 + 8 * (2 * j)) 8) (Machine.load σ.mem (val σ c.T.fp + 8 + 8 * (2 * j + 1)) 8))
    (fun j m y z => by have := List.mem_range.1 m; rw [← x _ (by omega), ← x _ (by omega)]; exact (S.read I (J := J) z).1) e1
  rw [List.map_congr_left fun j m => x j (List.mem_range.1 m)]
  rw [x (2 * k) (by omega), x (2 * k + 1) (by omega)] at *
  refine ⟨_, ?_, spliced S i e2.2 (List.length_take_le ..), gh⟩
  unfold Processor.Call.hash
  dsimp only
  rw [r1, r3, show guard _ = pure () from if_pos e2, List.map_cons, map, up, lifted_same (by simp; omega), load_eq I.rel (by omega), S.sp I.rel, I.ip, i.ip]
  rfl
theorem permute (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g) {π l}
    (e : (down T V c J).permute π s = some (l, t)) :
    ∃ τ, c.permute π σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g := by
  have f := S.fits
  unfold Small.Call.permute at e
  simp only [rights_eq f S.target, down_eq, S.fp I.rel] at e
  obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, e3, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have e2 := guard_some e1
  obtain ⟨⟨τ, r3, i, gh⟩, le⟩ := inner S I hJ e3 e2.1
  have a8 := load_eq I.rel (a := val σ c.T.fp + 8) (n := 8) (by omega)
  simp only [a8] at e1 e2 ⊢
  have le' := Sim.inside_le S.within.1 (fun r m => by simp [m]) e2.2
  have y : (fun j : Fin 200 => Fin.ofNat 256 (rd s.mem (Machine.load σ.mem (val σ c.T.fp + 8) 8 + j))) =
      fun j : Fin 200 => Fin.ofNat 256 (Machine.load σ.mem (Machine.load σ.mem (val σ c.T.fp + 8) 8 + j) 1) := funext fun j => by
    rw [← load_eq I.rel (n := 1) (by have := j.isLt; rw [I.size]; omega), load_one]; exact Fin.ext (Nat.mod_mod ..).symm
  have z : c.T.res ∉ V.marks ∧ c.T.res ≠ c.T.sp ∧ T.sp ≠ 0 := by rw [S.target]; rcases S.pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have i' : Inv V c n (u.set 0 0) { τ with reg := fun l => if l = c.T.res then 0 else τ.reg l } :=
    ⟨set_rel i.rel (x := 0) (by decide) z.1 (S.target ▸ f.res _ _) ⟨by have := f.sp; omega, fun h => absurd (f.sp.1.symm.trans h) z.2.2⟩ u.ip τ.rip,
      i.ip, i.size, i.image, by show (ite _ _ _ : Isa.W).toNat ≤ _; rw [if_neg z.2.1.symm]; exact i.sp⟩
  refine ⟨_, ?_, List.toArray_ofFn ▸ spliced S i' e2.2 (y := List.ofFn _) (Nat.le_of_eq List.length_ofFn), gh⟩
  unfold Processor.Call.permute
  simp only [e1, r3, Option.bind_eq_bind, Option.bind_some]
  rw [y, List.map_cons, List.map_cons, map, up, up, lifted_same (l := _ :: _) (by simp), load_eq I.rel (by omega), S.sp I.rel, I.ip, i.ip]
  rfl

theorem step (S : Set T V c n) (I : Inv V c n s σ) {l} (e : (down T V c J).step s = some (l, t)) :
    ∃ τ, c.step σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = s.ghost := by
  have f := S.fits
  unfold Small.Call.step at e
  simp only [rights_eq f S.target, top_eq f S.target, over_eq f S.target, down_eq] at e
  obtain ⟨⟨m, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨t', w⟩, e3, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, e4, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have e2 := guard_some e2
  have e4 := guard_some e4
  have st : c.rights.stack.1 + c.rights.stack.2 = c.top + c.over := by have := S.stack.1; simp only [Processor.Call.rights]; omega
  obtain ⟨τ, r, h, ip⟩ := bridge S.pair I.rel I.ip (I.size ▸ S.within.1) (code := (c.P.code, c.I.bytes.length)) (I.size ▸ S.code) e1 e2.1 e2.2 e3
    (by unfold Moves; rw [st]; exact e4) (c.junk σ).reg
  obtain ⟨a1, a2, -, a4⟩ := Sim.run_frame e3
  have ins := e2.1
  simp only [inside, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at ins
  have o : op T c.I.bytes.toArray (s.ip - c.P.code) = some m := by
    rw [op, ← load_congr (m := s.mem) (a := s.ip) fun j hj => ?_, e1]; rfl
    have := S.code
    rw [I.rel.mem _ (by rw [I.size]; omega), show s.ip + j = c.P.code + (s.ip - c.P.code + j) by omega, ← I.image _ (by omega)]
    exact (Nat.mod_eq_of_lt (σ.mem _).isLt).symm
  refine ⟨τ, ?_, ⟨h, ip, a1.trans I.size, fun j hj => ?_, ?_⟩, a2⟩
  · rw [Processor.Call.step, S.target, r, List.map_cons, map, up, lifted.eq_def, if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
    dsimp only
    rw [o]; rfl
  · rw [step_mem r S.within.1 S.within.2 (by rw [S.nat hj]; exact S.fixed j hj)]; exact I.image j hj
  · obtain ⟨_, -, r⟩ := Option.bind_eq_some_iff.1 r
    obtain ⟨⟨τ', ev⟩, -, r⟩ := Option.bind_eq_some_iff.1 r
    obtain ⟨_, q, r⟩ := Option.bind_eq_some_iff.1 r
    obtain rfl := (Prod.mk.inj (Option.some.inj r)).2
    have q := (guard_some q).2.2.1
    have := I.sp
    rw [S.target] at this ⊢
    have np : V.T.sp ≠ Machine.parity := by rcases S.pair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    rw [show val _ V.T.sp = val τ' V.T.sp from congrArg BitVec.toNat (if_neg np)]
    simp only [Machine.Rights.allow, st] at q
    split at q
    · omega
    · have := (of_decide_eq_true q).1; omega

theorem last (S : Set T V c n) (I : Inv V c n s σ) (h : (down T V c J).last s ≠ [.fault]) : c.last σ = ((down T V c J).last s).map (map T V c) := by
  have f := S.fits
  unfold Small.Call.last at h ⊢
  simp only [rights_eq f S.target, top_eq f S.target, over_eq f S.target, down_eq] at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next q =>
  obtain ⟨⟨u, v⟩, fl⟩ := Option.isSome_iff_exists.1 q.1
  have kept : ∀ r ∈ c.T.held.tail, σ.reg r = c.P.regs r := fun r m => by
    rw [S.target] at m
    obtain ⟨b1, b2, -⟩ := f.back r (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail m)))
    obtain ⟨c1, c2⟩ := f.cuts r b1 b2
    have := (q.2.2 _ c1).resolve_left (f.tail r m)
    rw [I.rel.reg _ c1, rd_regs _ c1] at this
    exact BitVec.eq_of_toNat_eq (by rw [← c2, ← c2, this])
  rw [if_pos q, Processor.Call.last, if_pos ⟨S.sp I.rel ▸ q.2.1, kept⟩, fl, List.map_cons, map, up]
  · have b : (((c.top - c.I.stack, c.I.stack) :: c.rights.write).flatMap fun r => Small.bytes s.mem r.1 r.2) =
        ((c.top - c.I.stack, c.I.stack) :: c.rights.write).flatMap fun r => Machine.bytes σ.mem r.1 r.2 := by
      have a := S.within.1 _ List.mem_cons_self
      have b := S.within.1 (c.P.work, c.work) (by simp [Processor.Call.rights])
      simp only [Processor.Call.rights, List.flatMap_cons, List.flatMap_nil] at a b ⊢
      rw [← bytes_eq I.rel (by rw [I.size]; omega), ← bytes_eq I.rel (by rw [I.size]; omega)]; rfl
    rw [b]
    have : 2 ≤ (((c.top - c.I.stack, c.I.stack) :: c.rights.write).flatMap fun r => Machine.bytes σ.mem r.1 r.2).length := by
      have := S.stack.2; simp [Machine.bytes]; omega
    generalize List.flatMap _ _ = x at this
    have z := I.rel.size.1
    rw [lifted.eq_def, if_pos (by simp; omega), S.target, ← seen_eq f I.rel fl (x := x)]
    show _ = [Ev.leak (seen V u v (s.r.toList ++ x) ++ (s.r.toList ++ x).drop 64)]
    rw [List.drop_left' (by simpa using z)]

end Small.Bridge.Lift
