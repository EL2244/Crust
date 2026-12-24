import Refine.Frazil.Proof.List.Keeps
import Refine.Frazil.Proof.List.Pads
/-! # Loops that stop at the first refusal -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
set_option linter.unusedSectionVars false

/-- l' names the items of l. -/
def Same (l l' : list.List) : Prop := l'.coin = l.coin ∧ l'.positions = l.positions
/-- A call took l and out to l' and out' as the step x says, and J holds after a pass. -/
def Turn (J : list.List → alloc.vec.Vec U8 → Prop) (l : list.List) (out : alloc.vec.Vec U8) (x : Except Abort (Opened × Bytes))
    (r : core.result.Result Unit Abort) (l' : list.List) (out' : alloc.vec.Vec U8) : Prop :=
  Same l l' ∧ match r, x with
    | .Ok (), .ok y => opened l' = y.1 ∧ bytes out'.val = bytes out.val ++ y.2 ∧ J l' out'
    | .Err e, .error e' => e = e'
    | _, _ => False
theorem Turn.err {J l out e} : Turn J l out (.error e) (.Err e) l out := ⟨⟨rfl, rfl⟩, rfl⟩
theorem Turn.mono {J J' : list.List → alloc.vec.Vec U8 → Prop} {l out x r l' out'} (h : Turn J l out x r l' out')
    (hJ : J l' out' → J' l' out') : Turn J' l out x r l' out' := by
  refine ⟨h.1, ?_⟩
  have := h.2
  revert this
  cases r <;> cases x <;> simp only [imp_self]
  exact fun ⟨a, b, c⟩ => ⟨a, b, hJ c⟩

variable {α β : Type} {f : Opened → α → Try (Opened × Bytes)}
theorem inTurn_snoc (o : Opened) (l : List α) (a : α) :
    o.inTurn f (l ++ [a]) = (o.inTurn f l >>= fun y => f y.1 a >>= fun b => pure (b.1, y.2 ++ b.2)) := by
  simp [Opened.inTurn, List.foldlM_append]
theorem inTurn_prefix {o : Opened} {l : List α} {z} (e : o.inTurn f l = some z) (k : ℕ) : ∃ x, o.inTurn f (l.take k) = some x := by
  rw [← List.take_append_drop k l, Opened.inTurn, List.foldlM_append, bind_some] at e
  rcases e with ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> exact ⟨_, e⟩

abbrev State := list.List × alloc.vec.Vec U8 × core.result.Result Unit Abort
theorem turn_loop (items : List α) (body : Span × State → Result (ControlFlow (Span × State) β))
    (fin : core.result.Result Unit Abort → list.List → alloc.vec.Vec U8 → β) (J : ℕ → list.List → alloc.vec.Vec U8 → Prop)
    (a b : Usize) (l₀ : list.List) (out₀ : alloc.vec.Vec U8) {z} (hab : b.val = a.val + items.length) (h0 : J 0 l₀ out₀)
    (e : (opened l₀).inTurn f items = some z)
    (hs : ∀ k (hk : k < items.length) (i : Usize) it it' l out x, i.val = a.val + k → nextOf it = ok (some i, it') → J k l out →
      f (opened l) items[k] = some x → body (it, l, out, .Ok ()) ⦃ c => ∃ r l' out', c = .cont (it', l', out', r) ∧ Turn (J (k + 1)) l out x r l' out' ⦄)
    (he : ∀ i it it' l out e, nextOf it = ok (some i, it') → body (it, l, out, .Err e) = ok (.cont (it', l, out, .Err e)))
    (hd : ∀ it it' l out r, nextOf it = ok (none, it') → body (it, l, out, r) = ok (.done (fin r l out))) :
    loop body (⟨a, b⟩, l₀, out₀, .Ok ()) ⦃ y => ∃ r l out, y = fin r l out ∧ Turn (J items.length) l₀ out₀ z r l out ⦄ := by
  refine index_loop body (fun n (s : State) => a.val ≤ n ∧ ∃ x, (opened l₀).inTurn f (items.take (n - a.val)) = some x ∧
    Turn (J (n - a.val)) l₀ out₀ x s.2.2 s.1 s.2.1) _ a b _ (by omega)
    ⟨le_rfl, .ok (opened l₀, []), by simp [Opened.inTurn]; rfl, ⟨rfl, rfl⟩, rfl, by simp, by simpa using h0⟩ ?_ ?_
  · rintro i it it' ⟨l, out, r⟩ hi n ⟨h1, x, ex, hx⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = a.val + k := ⟨i.val - a.val, by omega⟩
    have lt : k < items.length := by omega
    rw [show i.val - a.val = k by omega] at ex hx
    obtain ⟨x', ex'⟩ := inTurn_prefix e (k + 1)
    have ex'' := ex'
    rw [List.take_succ_eq_append_getElem lt, inTurn_snoc, ex, bind_some] at ex''
    obtain ⟨same, hx⟩ := hx
    dsimp only at same hx
    cases r with
    | Err e' =>
      cases x with
      | ok => exact hx.elim
      | error e'' =>
        obtain ⟨_, e1, rfl⟩ | ⟨_, e1, -⟩ := ex''
        · cases try_inj.1 e1
          rw [he i it it' l out e' n]
          exact (spec_ok _).2 ⟨_, rfl, by omega, _, by rw [show i.val + 1 - a.val = k + 1 by omega]; exact ex', same, hx⟩
        · cases try_inj.1 e1
    | Ok =>
      cases x with
      | error => exact hx.elim
      | ok y =>
        obtain ⟨o, b1, j⟩ := hx
        obtain ⟨_, e1, -⟩ | ⟨_, e1, e2⟩ := ex''
        · cases try_inj.1 e1
        cases try_inj.1 e1
        rw [← o, bind_some] at e2
        obtain ⟨w, ew, hw⟩ : ∃ w, f (opened l) items[k] = some w ∧ x' = w.map fun b => (b.1, y.2 ++ b.2) := by
          obtain ⟨_, e3, rfl⟩ | ⟨_, e3, e4⟩ := e2
          · exact ⟨_, e3, rfl⟩
          · exact ⟨_, e3, pure_some.1 e4⟩
        refine spec_mono (hs k lt i it it' l out w hk n j ew) ?_
        rintro _ ⟨r', l', out', rfl, same', t⟩
        refine ⟨_, rfl, by omega, x', by rw [show i.val + 1 - a.val = k + 1 by omega]; exact ex',
          ⟨same'.1.trans same.1, same'.2.trans same.2⟩, ?_⟩
        rw [show i.val + 1 - a.val = k + 1 by omega, hw]
        revert t
        cases r' <;> cases w <;> simp only [Except.map, imp_self]
        exact fun ⟨a, b, c⟩ => ⟨a, by rw [b, b1, List.append_assoc], c⟩
  · rintro it it' ⟨l, out, r⟩ n ⟨-, x, ex, hx⟩
    rw [show b.val - a.val = items.length by omega] at ex hx
    rw [List.take_length, e] at ex
    obtain rfl := try_inj.1 ex
    rw [hd it it' l out r n]
    exact (spec_ok _).2 ⟨_, rfl, r, l, out, rfl, hx⟩

/-- The lengths and ranges of a list inside a step. -/
structure Mid (p : Profile) (j : ℕ) (l : list.List) : Prop where
  signers : Signs p j l.signers.val
  points : l.points.val.length = 2 + 3 * p.t.val
  picks : l.picks.val.length ≤ l.positions.val.length ∧ l.positions.val.length ≤ 16 ∧
    ∀ y ∈ l.picks.val, ∃ x : Chosen, IsPick y x ∧ MoulinTables.Fit x.pick.c
  numbers : l.numbers.val.length = l.picks.val.length ∧ ∀ v ∈ l.numbers.val, v.val < m₀ p
  shown : l.shown.val.length = 64

theorem attemptAt_eq (l : list.List) {i : ℕ} (h : i < l.positions.val.length) : (opened l).attemptAt i = ident l.positions.val[i].1 := by
  simp [Opened.attemptAt, opened, h]
theorem kitAt_eq (l : list.List) {i : ℕ} (h : i < l.positions.val.length) : (opened l).kitAt i = ident l.positions.val[i].2 := by
  simp [Opened.kitAt, opened, h]
theorem held_mem {m : Store} {first h} (e : m.held first = some h) : h ∈ m := by
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  exact List.mem_of_getElem? e
theorem join_some {α : Type} {l : List (Option α)} {i : ℕ} {a : α} (e : l[i]?.join = some a) : i < l.length ∧ some a ∈ l := by
  have : l[i]? = some (some a) := by cases h : l[i]? <;> simp_all
  exact ⟨(List.getElem?_eq_some_iff.1 this).1, List.mem_of_getElem? this⟩
theorem attempt_fit {p : Profile} {m : Store} (hm : FitStock p m) {x a} (e : m.attempt x = some a) :
    FitReady p a.1 ∧ FitHeld p a.2 ∧ x.2 < 128 := by
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  have fit := hm.2 h (held_mem eh)
  exact ⟨fit.attempts.2 y (join_some ey).2, fit, (join_some ey).1.trans_le fit.attempts.1⟩
theorem kit_fit {p : Profile} {m : Store} (hm : FitStock p m) {x a} (e : m.kit x = some a) : FitKit p (cells p) a.1.1 := by
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (hm.2 h (held_mem eh)).kits.2 y (join_some ey).2

theorem tail_mut {T : Type} (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s back => s.val = v.val.drop a.val ∧
      ∀ s' : Slice T, s'.val.length = v.val.length - a.val → (back s').val = v.val.take a.val ++ s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := eb s'
  rw [this, List.setSlice!, min_eq_left (by omega), List.take_of_length_le (l := s'.val) le_rfl, List.drop_of_length_le (by omega),
    List.append_nil]

end Refine.Frazil.Proof.Lists
