import Refine.Nunatak.Proof.Keygen.Game.Defs
import Refine.Nunatak.Proof.Keygen.Reads
import Refine.Nunatak.Proof.Keygen.Game.History
import Rust.Std.Spec
import Rust.Std.SpecFuns
/-! # Every call of the game returns -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function
open Wire (world)

theorem value_of_spec {α : Type} {r : Result α} {P : α → Prop} (h : spec r P) : ∃ a, value r = some a ∧ P a := by
  obtain ⟨a, e, p⟩ := spec_imp_exists h
  have x : ∃ b, r = ok b := ⟨a, e⟩
  refine ⟨a, ?_, p⟩
  rw [value, dif_pos x]
  simpa using x.choose_spec.symm.trans e
theorem slice_of_length {x : Bytes} (h : x.length < 2 ^ 32 - 1) : ∃ z, slice x = some z ∧ bytes z.val = x := by
  have l : x.length ≤ Usize.max := by scalar_tac
  obtain ⟨v, e, p⟩ := value_of_spec (r := vec x) (P := fun v => bytes v.val = x) (by
    rw [vec, dif_pos l]; exact (spec_ok _).2 (by simp [bytes_unbytes]))
  exact ⟨alloc.vec.Vec.deref v, by rw [slice, e]; rfl, by simpa [alloc.vec.Vec.deref] using p⟩
theorem slice_bind {x : Bytes} {β : Type} {f : Slice U8 → Option β} {P : β → Prop} (h : x.length < 2 ^ 32 - 1)
    (k : ∀ z, ∃ r ∈ f z, P r) : ∃ r ∈ (slice x).bind f, P r := by
  obtain ⟨z, e, -⟩ := slice_of_length h
  rw [e]; exact k z
theorem input_length (a : Fin 256) (c h : Party) {bad m : Bytes} (b : bad.length < 2 ^ 30) (l : m.length ≤ 2 ^ 16) :
    (a :: (List.finRange 3).flatMap fun j => if j = c then bad else if j = h then m else []).length < 2 ^ 32 - 1 := by
  rw [List.length_cons, List.length_flatMap]
  refine Nat.add_one_le_iff.1 (le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (List.sum_le_card_nsmul _ (2 ^ 30) fun n hn => ?_) 1) 1) (by simp))
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
  split
  · exact b.le
  · split
    · exact l.trans (by norm_num)
    · simp
theorem messageLength_le (ρ : Roles) (r : ℕ) (i j : Party) : messageLength ρ r i j ≤ 2 ^ 16 := by
  have b : bodyLength ρ r i j ≤ 40000 := by
    have := i.isLt
    unfold bodyLength openedT
    repeat' split
    all_goals first | omega | simp
  unfold messageLength
  split <;> omega
theorem party_val (p : Party) : (⟨BitVec.ofNat _ p⟩ : Usize).val = p :=
  usize_mk_val _ (by have := p.isLt; scalar_tac)
theorem isRoles_rust (ρ : Roles) : IsRoles (rustRoles ρ) ρ := ⟨party_val _, party_val _, party_val _⟩

variable {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
/-- Each live party of the run holds a state of the model, and the broadcasts are short. -/
def Live (t : Table B) : Prop := (∀ i x, t.phase i = .live x → ∃ own st, Holds (onto B (C.H T (t.fresh i) (t.coins i))) own x st) ∧
  ∀ r < 2, ∀ j, ∀ y ∈ t.sent r j, y.length ≤ 2 ^ 16
theorem broadcast_short {H : Hashes} {own early x} {st : State H} {o} (e : next H own st early x = .ok o) (l : st.stage < 2) :
    (sealed H o.2 st.stage o.1).length ≤ 2 ^ 16 := by
  unfold next at e
  cases p : opened H own st x with
  | error a => rw [p] at e; exact nomatch e
  | ok parts =>
    rw [p] at e
    cases s : run H own (st.step noExt expandA (inbox H own st parts)) with
    | none => simp only [Bind.bind, Except.bind, s] at e; exact nomatch e
    | some o' =>
      simp only [Bind.bind, Except.bind, s] at e
      obtain rfl := Except.ok.inj e
      rw [sealed, if_pos l, (stepped expandA s).same.1]
      cases m : o'.1 (st.me + 1) with
      | none => exact Nat.zero_le _
      | some m' =>
        have := ((reads H own st _ _ s (by omega) _ (succ_ne _)).2 m' m).1
        have := messageLength_le st.roles st.stage st.me (st.me + 1)
        rw [messageLength, if_neg (by omega)] at this
        simp only [Option.elim_some]; omega
variable {C T} (K : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs))
include K
theorem made_some (n cs) (i : Party) (ρ : Roles) : ∃ x, (value (@nunatak.keygen.Keygen.new (C.X T n cs) ⟨BitVec.ofNat _ i⟩
    (rustRoles ρ) zeros 0#u64)).join = some x ∧ ∃ own st, Holds (onto B (C.H T n cs)) own x st := by
  letI := C.X T n cs
  obtain ⟨r, e, p⟩ := value_of_spec ((K n cs).new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) zeros 0#u64)
  rw [e]
  cases r with
  | none => exact absurd ⟨(party_val i).trans_lt i.isLt, ρ, isRoles_rust ρ⟩ p
  | some x => obtain ⟨_, _, -, -, h⟩ := p; exact ⟨x, rfl, _, _, h⟩
theorem step_live {t : Table B} (h : Live C T t) {i x} (l : t.phase i = .live x) {bad : Bytes} (b : bad.length < 2 ^ 30)
    (honest : Bool) : ∃ r ∈ step C T c t i x bad honest, Live C T r.2 := by
  obtain ⟨own, st, held⟩ := h.1 i x l
  have other (ph : Phase) (sent) (hp : ∀ y, ph = .live y → ∃ own st, Holds (onto B (C.H T (t.fresh i) (t.coins i))) own y st)
      (hs : ∀ r < 2, ∀ j, ∀ y ∈ sent r j, y.length ≤ 2 ^ 16) :
      Live C T { t with phase := update t.phase i ph, sent := sent } := ⟨fun j y e => by
    by_cases ij : j = i
    · subst ij; exact hp y (by simpa using e)
    · exact h.1 j y (by simpa [update_of_ne ij] using e), hs⟩
  unfold step
  dsimp only
  refine slice_bind ?_ fun z => ?_
  · split
    · simp
    split
    · omega
    · cases e : (if honest = true then t.sent (x.step.val - 1) (third i c) else none) with
      | none => simp
      | some y =>
        refine input_length _ _ _ b (h.2 (x.step.val - 1) (by omega) (third i c) y ?_)
        split at e
        exacts [e, nomatch e]
  letI := C.X T (t.fresh i) (t.coins i)
  split
  · obtain ⟨r, e, -⟩ := value_of_spec ((K _ _).finish own x st z held)
    rw [e]
    cases r <;> exact ⟨_, rfl, other _ _ (fun y e => by cases e) h.2⟩
  · obtain ⟨r, e, p⟩ := value_of_spec ((K _ _).advance own x st z held)
    rw [e]
    cases r with
    | Err _ => exact ⟨_, rfl, other _ _ (fun y e => by cases e) h.2⟩
    | Ok y =>
      rename_i n
      rw [if_neg (held.place.2.1 ▸ n)] at p
      cases o : next _ own st (early _ x st) (bytes z.val) with
      | error => rw [o] at p; exact p.elim
      | ok o' =>
        rw [o] at p
        refine ⟨_, rfl, other _ _ (fun y' e => by cases e; exact ⟨own, o'.2, p.1⟩) fun r lo j w hw => ?_⟩
        by_cases a : r = x.step.val
        · subst a
          rw [update_self] at hw
          by_cases a : j = i
          · subst a
            rw [update_self] at hw
            obtain rfl := Option.some.inj hw
            rw [p.2]; exact broadcast_short o (held.place.2.1 ▸ lo)
          · rw [update_of_ne a] at hw; exact h.2 _ lo j w hw
        · rw [update_of_ne a] at hw; exact h.2 r lo j w hw
theorem host_live (m : Move B Yb) (w : World B) (h : w.broke = false ∧ ∀ t ∈ w.runs, Live C T t) :
    Leaves (fun r => r.2.broke = false ∧ ∀ t ∈ r.2.runs, Live C T t) (host C T F c m w) := by
  cases m with
  | start ρ =>
    intro fresh coins
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [h.1, Bool.false_or, decide_eq_false_iff_not, not_exists]
      intro i e
      obtain ⟨x, e', -⟩ := made_some K (fresh i) (coins i) i ρ
      cases e'.symm.trans e
    · rcases List.mem_append.1 ht with ht | ht
      · exact h.2 t ht
      · cases List.mem_singleton.1 ht
        refine ⟨fun i x e => ?_, fun _ _ _ _ e => nomatch e⟩
        obtain ⟨y, e', p⟩ := made_some K (fresh i) (coins i) i ρ
        dsimp only at e
        rw [e'] at e
        cases e
        exact p
  | deliver k i bad honest =>
    show (fun r : Option Bytes × World B => r.2.broke = false ∧ ∀ t ∈ r.2.runs, Live C T t) _
    split
    · exact h
    · rename_i t ht
      split
      · rename_i x l
        split
        · exact h
        · rename_i b
          obtain ⟨r, e, p⟩ := step_live c K (h.2 t (List.mem_of_getElem? ht)) l (by omega : bad.length < 2 ^ 30) honest
          rw [Option.mem_def.1 e]
          exact ⟨h.1, fun t' ht' => (List.mem_or_eq_of_mem_set ht').elim (h.2 t') fun e => e ▸ p⟩
      · exact h
  | _ => exact h
omit K in
theorem returns (G : Generates) : Returns := fun W B C T Yb F c A p => by
  have K (n cs) := (@G W (C.X T n cs) _ (C.runs T n cs p)).2.1
  refine (world_pr _ _).trans ((congrArg ENNReal.toReal (fixed_never (S := world.R) _ ?_)).trans ENNReal.toReal_zero)
  exact leaves_mono (leaves_serve (I := fun w : World B => w.broke = false ∧ ∀ t ∈ w.runs, Live C T t) (host_live F c K) A
    ⟨rfl, by simp⟩) fun a h => by simp [h.1]

end Refine.Nunatak.Keygen.Game
