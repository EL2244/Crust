import Refine.Nunatak.Statement.KeygenBound
import Refine.Nunatak.Proof.Keygen.Linked.Listed
/-! # Every public call of the game with bound broadcasts returns -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function
open Wire (world)
open Game (Tables onto Phase Rec value zeros rustRoles value_of_spec slice_bind broadcast_short party_val isRoles_rust stepped)
open Linked (Outside Identity called)

theorem host_start {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F) (c : Party) {keys : Identity}
    (short : ∀ p, (identityKeys keys p).length < 2 ^ 30) (ρ : Roles) (w) : host (Yb := Yb) c C T F keys (.start ρ) w =
      (fun r => ((), ⟨w.runs ++ r.2.runs.map fun t => ⟨⟨t, fun _ => none⟩, ρ, fun _ => none, fun _ => none,
        fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩, w.broke || r.2.broke⟩)) <$>
        Game.host C.toOutside T F c (.start ρ) ⟨[], false⟩ := by
  rw [host, Linked.start_eq C T F c short]
theorem next_stage {H : Hashes} {own early x} {st : State H} {o} (e : next H own st early x = .ok o) : o.2.stage = st.stage + 1 := by
  unfold next at e
  cases p : opened H own st x with
  | error a => rw [p] at e; exact nomatch e
  | ok parts =>
    rw [p] at e
    cases s : run H own (st.step noExt expandA (inbox H own st parts)) with
    | none => simp only [_root_.Bind.bind, Except.bind, s] at e; exact nomatch e
    | some o' =>
      simp only [_root_.Bind.bind, Except.bind, s] at e
      obtain rfl := Except.ok.inj e
      exact (stepped expandA s).stage.1
theorem gives_ok {α β : Type} {a : α} {v : Except nunatak.Abort β} {rel : α → β → Prop} (h : Gives (.Ok a) v rel) :
    ∃ b, v = .ok b ∧ rel a b := by
  cases v with
  | error e => exact h.elim
  | ok b => exact ⟨b, rfl, h⟩
theorem headOf_length (p : Party) (d : Bytes) : (headOf p d).length = 21 + d.length := by
  have : (ascii "nunatak/keygen-bound").length = 20 := by decide
  simp only [headOf, List.length_append, this, List.length_singleton]

variable {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
/-- Each live party holds a state of the model, with a digest at stage 2, and the replies of round 1 are short. -/
def Live (t : Linked.Table B) : Prop :=
  (∀ i x, t.phase i = .live x → (∃ own st, Holds (onto B (C.H T (t.fresh i) (t.coins i))) own x st) ∧
    (x.step.val = 2 → (t.bound i).isSome)) ∧ ∀ j, ∀ y ∈ t.sent 1 j, y.length ≤ 2 ^ 17
variable {C T} (G : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs))
  (K : ∀ n cs own, let H := onto B (C.H T n cs)
    @BindCalls H (C.X T n cs) (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
  {keys : Identity} (k : Linked.Keyed keys)
include G K k
theorem called_live {t : Linked.Table B} (h : Live C T t) {i x} (l : t.phase i = .live x) {z y : Bytes} (lz : z.length < 2 ^ 30)
    (ly : y.length ≤ 2 ^ 17) : ∃ r ∈ called c C T keys t i x z y, Live C T r.2 := by
  obtain ⟨⟨own, st, held⟩, two⟩ := h.1 i x l
  have xs : x.step.val = st.stage := held.place.2.1
  have stop (ph : Phase) (hp : ∀ y, ph ≠ .live y) : Live C T { t with phase := update t.phase i ph } := ⟨fun j y e => by
    by_cases ij : j = i
    · subst ij; exact absurd (by simpa using e) (hp y)
    · exact h.1 j y (by simpa [update_of_ne ij] using e), h.2⟩
  have live (x' : nunatak.keygen.Keygen) (w : Bytes) (d) (st') (hp : Holds (onto B (C.H T (t.fresh i) (t.coins i))) own x' st')
      (hd : x'.step.val = 2 → d.isSome) (hw : x.step.val = 1 → w.length ≤ 2 ^ 17) : Live C T { t with
        phase := update t.phase i (.live x'), sent := update t.sent x.step.val (update (t.sent x.step.val) i (some w))
        bound := update t.bound i d } := ⟨fun j y e => by
    by_cases ij : j = i
    · subst ij
      obtain rfl : x' = y := by simpa using e
      exact ⟨⟨own, st', hp⟩, by simpa using hd⟩
    · simpa [update_of_ne ij] using h.1 j y (by simpa [update_of_ne ij] using e), fun j y e => by
    by_cases a : 1 = x.step.val
    · rw [← a] at e
      dsimp only at e
      rw [update_self] at e
      by_cases b : j = i
      · subst b
        rw [update_self] at e
        obtain rfl := Option.some.inj e
        exact hw a.symm
      · rw [update_of_ne b] at e; exact h.2 j y e
    · dsimp only at e
      rw [update_of_ne a] at e; exact h.2 j y e⟩
  unfold called
  simp only [Linked.rounded_eq, listed_bind]
  refine slice_bind (by split <;> [simp; omega]) fun z => ?_
  letI := C.X T (t.fresh i) (t.coins i)
  split
  · rename_i one
    obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).bind x st keys z held k.2)
    rw [e]
    rcases r with ⟨b, reply⟩ | _
    swap; · exact ⟨_, rfl, stop _ nofun⟩
    obtain ⟨o, eo, p, -, -, rep⟩ := gives_ok p
    rw [if_neg (by omega), if_neg (not_not.2 k.1)] at eo
    refine ⟨_, rfl, live _ _ _ o.2 p (fun _ => rfl) fun _ => ?_⟩
    have := broadcast_short eo (by omega)
    rw [show st.stage = 1 by omega] at this
    dsimp only at rep ⊢
    rw [rep, List.length_append, headOf_length]
    have : (bytes b.digest.val).length = 64 := by simp [bytes]
    omega
  split
  · rename_i s2
    obtain ⟨d, ed⟩ := Option.isSome_iff_exists.1 (two s2)
    rw [ed, Option.bind_some]
    refine slice_bind (by omega) fun y => ?_
    obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).checked ⟨x, d⟩ st (if lower i = c then z else y) (if lower i = c then y else z)
      held (by omega))
    rw [e]
    rcases r with ⟨x', reply⟩ | _
    swap; · exact ⟨_, rfl, stop _ nofun⟩
    obtain ⟨o, eo, p, -⟩ := gives_ok p
    refine ⟨_, rfl, live _ _ _ o.2 p (fun a => ?_) (by omega)⟩
    generalize unbound _ _ _ _ = u at eo
    cases u with
    | error => exact nomatch eo
    | ok w =>
      have n : PState.stage o.2 = PState.stage st + 1 := next_stage (show next _ own st _ w = .ok o from eo)
      have s : x'.step.val = PState.stage o.2 := p.place.2.1
      have a : x'.step.val = 2 := a
      omega
  split
  · obtain ⟨r, e, -⟩ := value_of_spec ((G _ _).finish own x st z held)
    rw [e]
    cases r <;> exact ⟨_, rfl, stop _ nofun⟩
  · obtain ⟨r, e, p⟩ := value_of_spec ((K _ _ own).round x st z held)
    rw [e]
    rcases r with ⟨x', reply⟩ | _
    swap; · exact ⟨_, rfl, stop _ nofun⟩
    obtain ⟨o, eo, p, -⟩ := gives_ok p
    rw [if_neg (by omega)] at eo
    refine ⟨_, rfl, live _ _ _ o.2 p (fun a => ?_) (by omega)⟩
    have n : PState.stage o.2 = PState.stage st + 1 := next_stage eo
    have s : x'.step.val = PState.stage o.2 := p.place.2.1
    have a : x'.step.val = 2 := a
    omega
theorem host_live (m : Move B Yb) (w : World B) (h : w.broke = false ∧ ∀ t ∈ w.runs, Live C T t.toLinked) :
    Leaves (fun r => r.2.broke = false ∧ ∀ t ∈ r.2.runs, Live C T t.toLinked) (host c C T F keys m w) := by
  cases m with
  | start ρ =>
    rw [host_start C T F c k.2]
    intro fresh coins
    have made (i : Party) : ∃ x, (value (@nunatak.keygen.Keygen.new (C.X T (fresh i) (coins i)) ⟨BitVec.ofNat _ i⟩ (rustRoles ρ)
        Game.zeros 0#u64)).join = some x ∧ (∃ own st, Holds (onto B (C.H T (fresh i) (coins i))) own x st) ∧ x.step.val = 0 := by
      letI := C.X T (fresh i) (coins i)
      obtain ⟨r, e, p⟩ := value_of_spec ((G (fresh i) (coins i)).new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) Game.zeros 0#u64)
      rw [e]
      cases r with
      | none => exact absurd ⟨(party_val i).trans_lt i.isLt, ρ, isRoles_rust ρ⟩ p
      | some x => obtain ⟨_, _, -, -, p⟩ := p; exact ⟨x, rfl, ⟨_, _, p⟩, p.place.2.1⟩
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [h.1, Bool.false_or, decide_eq_false_iff_not, not_exists]
      intro i e
      obtain ⟨x, e', -⟩ := made i
      cases e'.symm.trans e
    · rcases List.mem_append.1 ht with ht | ht
      · exact h.2 t ht
      · cases List.mem_singleton.1 ht
        refine ⟨fun i x e => ?_, fun _ _ e => nomatch e⟩
        obtain ⟨y, e', p, s⟩ := made i
        dsimp only at e
        rw [e'] at e
        cases e
        exact ⟨p, by omega⟩
  | deliver j i z src =>
    show (fun r : Option Bytes × World B => r.2.broke = false ∧ ∀ t ∈ r.2.runs, Live C T t.toLinked) _
    split
    · exact h
    · rename_i t ht
      split
      · rename_i x l
        split
        · exact h
        · rename_i b
          have short : (((src.bind (w.runs[·]?)).bind fun u => u.sent 1 (third i c)).getD []).length ≤ 2 ^ 17 := by
            rcases a : src.bind (w.runs[·]?) with _ | u
            · simp
            obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a
            rw [Option.bind_some]
            rcases g : u.sent 1 (third i c) with _ | y
            · simp
            · exact (h.2 u (List.mem_of_getElem? a)).2 _ y g
          obtain ⟨r, e, p⟩ := called_live c G K k (h.2 t (List.mem_of_getElem? ht)) l (by omega : z.length < 2 ^ 30) short
          rw [Option.mem_def.1 e]
          exact ⟨h.1, fun t' ht' => (List.mem_or_eq_of_mem_set ht').elim (h.2 t') fun e => e ▸ p⟩
      · exact h
  | opens j i =>
    show (fun r : Option _ × World B => r.2.broke = false ∧ ∀ t ∈ r.2.runs, Live C T t.toLinked) _
    split
    · exact h
    · rename_i t ht
      split
      · exact h
      · exact ⟨h.1, fun t' ht' => (List.mem_or_eq_of_mem_set ht').elim (h.2 t') fun e => e ▸ h.2 t (List.mem_of_getElem? ht)⟩
  | _ => exact h
omit G K k in
theorem returns_of (G : Generates) (K : Keygen.Bound) : Returns := fun W B C T Yb α F c keys A p k => by
  have G (n cs) := (@G W (C.X T n cs) _ (C.runs T n cs p)).2.1
  have K (n cs) := (@K W (C.X T n cs) _ (C.runs T n cs p)).1
  refine (Game.world_pr _ _).trans ((congrArg ENNReal.toReal (Game.fixed_never (S := world.R) _ ?_)).trans ENNReal.toReal_zero)
  exact Game.leaves_mono (Game.leaves_serve (I := fun w : World B => w.broke = false ∧ ∀ t ∈ w.runs, Live C T t.toLinked)
    (host_live F c G K k) A ⟨rfl, by simp⟩) fun a h => by simp [h.1]

end Refine.Nunatak.Keygen.Bound
