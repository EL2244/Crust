import Spec.Real
import Proof.Twin.Fips202
import Spec.Sequences
import TCB.Standins
import Gen.Text.Api
import NistP.Edge.Lists
/-! # The initialization functions of SHA-3 -/
namespace PQ.Api
open NistP.Edge Sha3
open PQ.Top (u64 calling)

variable {P : Program} {X : Outside} {Λ : Leak} {v : Array Val} {m : Mem}

theorem Init.num {n} : Ev P X Λ (.code (.num n)) v m (.ok [.int n]) v m [] := .op (e := .ok _) (l2 := []) rfl .nil rfl

theorem Init.get {x a} (h : v[x]? = some a) (k : a ≠ .unset) : Ev P X Λ (.code (.get x)) v m (.ok [a]) v m [] :=
  .op (e := .ok _) (l2 := []) rfl .nil (by simp [action, act, h, Option.filter, k])

theorem Init.put {p l al} (h : m.room p l.length al = true) (s) :
    put p (bytes l) al ⟨v, m, s⟩ = some (.ok (), ⟨v, m.write p (bytes l), .touch p.blk p.off l.length :: s⟩) := by
  have : (m.room p l.length al && (bytes l).all (·.before (p.blk + 1))) = true := by rw [h]; exact before_bytes _ l
  simp only [NistP.Edge.put, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, need, act, this, ite_true, Option.map, Option.bind,
    see, change, length_bytes]
  rfl

/-- `h->field = c`, for the field at offset `o`. -/
theorem Init.field {x y o c p l} (hp : v[x]? = some (.ptr p)) (hc : v[y]? = some (.int c)) (h : m.room p 256 64 = true)
    (hl : l.length = 256) (ho : o + 4 ≤ 256) (al : o % 4 = 0) :
    Ev P X Λ (.code (.store 4 (.step 1 u64 (.get x) (.num o)) (.get y))) v (m.write p (bytes l)) (.ok [.int c]) v
      (m.write p (bytes (splice l o (le 4 c)))) [.touch p.blk (p.off + o) 4] := by
  obtain ⟨⟨a, b, c', d, e⟩, w⟩ := ((Mem.room_iff ..).1 h).imp_left (Mem.ok_iff ..).1
  have val : u64.val o = o := by simp [Ty.val, u64]
  have step : Ev P X Λ (.code (.step 1 u64 (.get x) (.num o))) v (m.write p (bytes l)) (.ok [.ptr (plus p o)]) v (m.write p (bytes l)) [] :=
    .op (e := .ok _) (l2 := []) rfl (.cons (Init.get hp nofun) (.cons Init.num .nil)) (by
      simp only [action, val]; rw [ite_eq_left (by omega)]; simp only [plus, Int.one_mul]; rfl)
  have room : (m.write p (bytes l)).room (plus p o) (le 4 c).length 4 = true := by
    have := Mem.aligned_of m (b' := p.blk) (o' := p.off + o) (al' := 4) e rfl rfl (by omega)
    simp only [Mem.room_iff, Mem.ok_iff, plus, length_le, Mem.size_write, Mem.extent_write, Mem.aligned_write, Mem.opened_write]
    exact ⟨⟨a, by omega, by omega, d, this⟩, w⟩
  have join := Mem.write_write_in m p (plus p o) (bytes l) (bytes (le 4 c)) rfl (by simp [plus]) (by simp [plus]; omega) (by simp; omega)
  rw [Mem.overlay_eq _ _ _ (by simp [plus]; omega), splice_bytes, plus, Nat.add_sub_cancel_left] at join
  rw [← join]
  refine .op (c := .store ..) (e := .ok _) (l1 := []) (l2 := [_]) rfl (.cons step (.cons (Init.get hc nofun) .nil)) ?_
  simp only [action, encode_int, must, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, act, Option.map, Option.bind, Init.put room]
  rfl

set_option maxRecDepth 10000

def image (cpu : Nat) (k : Nat × Nat) : List UInt8 :=
  splice (splice (splice (.replicate 256 0) 200 (le 4 cpu)) 204 (le 4 k.1)) 212 (le 4 k.2)

def initTrace (f : String) (p : Ptr) : List Event :=
  [.touch p.blk (p.off + 212) 4, .touch p.blk (p.off + 204) 4, .touch p.blk (p.off + 200) 4, .touch p.blk p.off 256, .call "init" [], .call f []]

def initBody : Code := .seq (.fill (.get 1) (.num 0) (.num 256)) (.seq (.store 4 (.step 1 u64 (.get 1) (.num 200)) (.get 0))
  (.seq (.store 4 (.step 1 u64 (.get 1) (.num 204)) (.get 2)) (.store 4 (.step 1 u64 (.get 1) (.num 212)) (.get 3))))

abbrev InitText (P : Program) : Prop := P.funcs.lookup "init" = some ⟨4, 4, initBody⟩ ∧
  ∀ e ∈ initNames.zip kinds, P.funcs.lookup e.1 = some ⟨2, 2, calling "init" [.get 0, .get 1, .num e.2.1, .num e.2.2]⟩

theorem init_text : InitText Text.init := by decide +kernel

theorem init_runs {e} (he : e ∈ initNames.zip kinds) {p} (cpu : Nat) (h : m.room p 256 64 = true) :
    Ev Text.init X Λ (.call e.1 [.int cpu, .ptr p]) #[] m (.ok [.unset]) #[] (m.write p (bytes (image cpu e.2))) (initTrace e.1 p) := by
  have one : m.room p (List.replicate 256 (0 : UInt8)).length 1 = true := by
    obtain ⟨⟨a, b, c, d, -⟩, w⟩ := ((Mem.room_iff ..).1 h).imp_left (Mem.ok_iff ..).1
    exact (Mem.room_iff ..).2 ⟨(Mem.ok_iff ..).2 ⟨a, b, by rwa [List.length_replicate], d, Mem.aligned_one _ _ _ a⟩, w⟩
  have fill : Ev Text.init X Λ (.code (.fill (.get 1) (.num 0) (.num 256))) #[.int cpu, .ptr p, .int e.2.1, .int e.2.2] m (.ok [.ptr p])
      #[.int cpu, .ptr p, .int e.2.1, .int e.2.2] (m.write p (bytes (.replicate 256 0))) [.touch p.blk p.off 256] := by
    refine .op (c := .fill ..) (e := .ok _) (l1 := []) (l2 := [_]) rfl (.cons (Init.get (a := .ptr p) rfl nofun) (.cons Init.num (.cons Init.num .nil))) ?_
    have := Init.put (v := #[.int cpu, .ptr p, .int e.2.1, .int e.2.2]) one []
    simp only [bytes_replicate, List.length_replicate] at this ⊢
    simp only [action, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, Option.bind, show UInt8.ofNat 0 = 0 from rfl, this]
    rfl
  have inner := Ev.inside (v := #[.int cpu, .ptr p]) (args := [.int cpu, .ptr p, .int e.2.1, .int e.2.2]) init_text.1 rfl (by decide)
    (.seq fill (.seq (Init.field rfl rfl h rfl (by decide) rfl) (.seq (Init.field rfl rfl h rfl (by decide) rfl) (Init.field rfl rfl h rfl (by decide) rfl)))) rfl
  have fn : Ev Text.init X Λ (.code (.fn "init")) #[.int cpu, .ptr p] m (.ok [.fn "init"]) #[.int cpu, .ptr p] m [] :=
    .op (e := .ok _) (l2 := []) rfl .nil rfl
  have := Ev.inside (v := #[]) (args := [.int cpu, .ptr p]) (init_text.2 e he) rfl (Nat.le_refl _)
    (.call fn rfl (.cons (Init.get (a := .int cpu) rfl nofun) (.cons (Init.get (a := .ptr p) rfl nofun) (.cons Init.num (.cons Init.num .nil)))) (by simp) inner) rfl
  rwa [Mem.shrink_of_le _ _ (by simp), Mem.shrink_of_le _ _ (by simp)] at this

theorem length_image (cpu k) : (image cpu k).length = 256 := rfl

/-- What a new object holds. -/
theorem read_image {p cpu k} (h : m.room p 256 64 = true) : let m' := m.write p (bytes (image cpu k))
    m'.read (plus p 0) 200 = cells (fresh k)[0]! ∧ m'.read (plus p 204) 16 = cells (fresh k)[1]! ∧ m'.read (plus p 200) 4 = bytes (le 4 cpu) := by
  obtain ⟨⟨-, -, c, d, -⟩, -⟩ := ((Mem.room_iff ..).1 h).imp_left (Mem.ok_iff ..).1
  have read (o n) (b : o + n ≤ 256) : (m.write p (bytes (image cpu k))).read (plus p o) n = ((bytes (image cpu k)).drop o).take n := by
    rw [Mem.read_write_in _ p (plus p o) _ _ rfl (by simp [plus]) (by simp [plus, length_image]; omega) (by simp [length_image]; omega)]; simp [plus]
  exact ⟨(read 0 200 (by decide)).trans rfl, (read 204 16 (by decide)).trans rfl, (read 200 4 (by decide)).trans rfl⟩

theorem frame (m : Mem) (p : Ptr) (l : List UInt8) (b o : Nat) : (m.write p (bytes l)).cell b o = m.cell b o ∨
    (b = p.blk ∧ p.off ≤ o ∧ o < p.off + l.length) ∧ plainCell ((m.write p (bytes l)).cell b o) := by
  rw [Mem.cell_write]
  split
  · rename_i h
    have hl : o - p.off < l.length := by simpa using h.2.2.1
    exact .inr ⟨by omega, .inr ⟨l[o - p.off], by simp [bytes, hl]⟩⟩
  · exact .inl rfl

theorem init : ∀ e ∈ initNames.zip kinds, ∀ X Λ, Steady Text.init X Λ e.1 (starting e.2) := by
  refine fun e he X Λ => ⟨fun _ a _ => initTrace e.1 ((a[1]!).place.getD default), ?_⟩
  rintro m args ins - ⟨len, l, q, ok, -⟩ - cs -
  match args, len with
  | [w, x], _ =>
  cases w <;> cases x <;> simp [starting, Param.areas] at q
  rename_i cpu p _
  have small : cpu < 2 ^ 64 := Classical.byContradiction fun h => by simp [h] at q
  simp only [small, ite_true, Option.bind_some, Option.some.injEq] at q
  subst q
  have room : m.room p 256 64 = true := (ok _ (List.mem_cons_self ..)).2 rfl
  obtain ⟨a, b, c⟩ := read_image (cpu := cpu) (k := e.2) room
  obtain ⟨i, rfl⟩ : ∃ i, ins = [i] := List.length_eq_one_iff.1 (by simpa [starting, Sig.inCells] using (congrArg List.length cs).symm)
  have hi : bytes (le 4 cpu) = cells (i.take 4) := by
    have : bytes (le 8 cpu) = cells i := by simpa [starting, Sig.inCells, encode_int] using cs
    rw [cells, List.map_take, ← cells, ← this]; rfl
  refine ⟨_, _, _, init_runs he cpu room, rfl, .inl ⟨_, rfl, ?_, rfl⟩, by simp, fun b => Mem.shape_write .., fun b o =>
    (frame m p _ b o).imp_right fun h => ⟨?_, h.2⟩⟩
  · simp only [starting, Sig.outCells, List.zip_cons_cons, List.flatMap_cons, List.map_cons, spanCells, a, b, c, hi]
    simp [fresh]
  · have := h.1; rw [length_image] at this
    have : ∃ s ∈ [(0, 200), (204, 220), (200, 204)] ++ [(220, 256)], p.off + s.1 ≤ o ∧ o < p.off + s.2 := by simp; omega
    obtain ⟨s, hs, k⟩ := this
    exact ⟨_, _, _, _, _, _, p, s, List.mem_cons_of_mem _ (List.mem_cons_self ..), hs, h.1.1, k⟩

end PQ.Api
