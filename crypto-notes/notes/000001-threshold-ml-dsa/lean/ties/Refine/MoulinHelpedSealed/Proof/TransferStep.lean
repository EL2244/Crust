import Refine.MoulinHelpedSealed.Proof.Plan
import Refine.MoulinHelpedSealed.Proof.Still
/-! # One step of a machine keeps the mirror -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open MoulinHelped.Sessions (Still)
namespace Fixed
variable (F : Fixed G V) {B : moulin_helped.sealed.Prepare → Proc G → Prop} {R : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop}
/-- The order that a command or a bid gives. -/
def ordered (x : Command (types G V) ⊕ Bid) : Command (types G V) ⊕ Order G V :=
  x.map id fun b => Hop.eval F.octet (F.N.order (F.store.1.map (·.2.1)) b)
theorem mirrors_update {d : Bench G V} {d' : Desk G V} (h : Mirrors B R d d') (p : ℕ) {s a} (u : Option.Rel (Seated B R) s a) :
    Mirrors B R { d with procs := update d.procs p s } { d' with procs := update d'.procs p a } := ⟨h.1, fun q => by
  by_cases e : q = p
  · subst e; simpa only [update_self] using u
  · simpa only [update_of_ne e] using h.2 q⟩
theorem runs_give (d : Desk G V) {p a} (h : d.procs p = some a) (x) : F.runs (d.give F.i F.D F.store.1 p x) =
    match F.runs (a.take F.i F.D F.store.1 d.armed x) with
    | none => ((.nothing, none), d)
    | some (w, b) => ((w, if b.depth = 0 then none else some (b.t, b.rid, a.age)),
        { d with procs := update d.procs p (some { b with age := if b.depth = 0 then 0 else a.age + 1 }) }) := by
  simp only [Desk.give, h, runs, Hop.eval_bind]
  rcases Hop.eval F.asks (a.take F.i F.D F.store.1 d.armed x) with _ | ⟨w, b⟩ <;> rfl
theorem agrees_dropped {d : Bench G V} {p s a y} (hp : d.procs p = some s) (hs : s.stands = .dropped) (u : Seated B R s a) :
    F.Agrees B R d p a y (feeds F.N F.X F.i F.store d p s y) (F.takes d.armed a y) := by
  have dead : a.live = false := by have := u.2.2.2; rwa [hs] at this
  have e : F.takes d.armed a y = none := by simp only [takes, Proc.take, dead]; rfl
  rw [e]
  refine ⟨s, ?_, u, fun l => by simp [dead] at l⟩
  simp only [feeds, hs, ← hp, update_eq_self]
theorem step_mirrors (hO : F.Opens B R) (hB : F.Batches B R) (hS : F.Signs B R) {d : Bench G V} {d' : Desk G V} (h : Mirrors B R d d')
    (x : Command (types G V) ⊕ Bid) (short : Short x) : let z := F.runs (d'.step F.i F.D F.store.1 (F.ordered x))
    ∃ w, step F.N F.X F.i F.store d x = some w ∧ w.1 = z.1 ∧ Mirrors B R w.2 z.2 := by
  rcases x with c | b
  · cases c with
    | sign r => exact ⟨_, rfl, rfl, congrArg (r :: ·) h.1, h.2⟩
    | _ => exact ⟨_, rfl, rfl, h⟩
  cases b with
  | «open» p task period seed => exact hO d d' p task period seed short h
  | copy p p' =>
    refine ⟨_, rfl, rfl, ?_⟩
    show Mirrors B R (if _ then _ else _) (if _ then _ else _)
    have := h.2 p'
    by_cases c : d.procs p' = none
    · rw [c] at this
      rw [if_pos c, if_pos (by generalize d'.procs p' = o at this; cases this; rfl)]
      exact mirrors_update h p' (h.2 p)
    · rw [if_neg c, if_neg fun e => by rw [e] at this; generalize d.procs p' = o at this c; cases this; exact c rfl]
      exact h
  | feed p y =>
    have u := h.2 p
    have e : F.runs (d'.step F.i F.D F.store.1 (F.ordered (.inr (.feed p y)))) =
        let x := F.runs ((d'.procs p).elim (pure .pass) fun a => a.reads F.i F.D F.store.1 y); let z := F.runs (d'.give F.i F.D F.store.1 p x)
        ((printed F.i F.D (z.2.face p y) z.1.1, z.1.2), if (d'.procs p).any (·.falls F.i F.D x z.1.1) then z.2.erase p else z.2) := by
      show F.runs (d'.step F.i F.D F.store.1 (.inr (.feed p y))) = _
      simp only [Desk.step, runs, Hop.eval_bind]; rfl
    rw [e]
    rcases hs : d.procs p with _ | s <;> rcases ha : d'.procs p with _ | a <;> rw [hs, ha] at u <;> cases u
    · refine ⟨((.nothing, none), d), by simp only [step, hs]; rfl, ?_⟩
      simp only [Desk.give, ha]
      exact ⟨rfl, h⟩
    rename_i u
    have A : F.Agrees B R d p a y (feeds F.N F.X F.i F.store d p s y) (F.takes d.armed a y) := by
      rcases hst : s.stands with x | ⟨b, ph⟩ | _
      exacts [hB d p s x a y short hs hst u, hS d p s b ph a y short hs hst u, F.agrees_dropped hs hst u]
    simp only [step, hs, Option.elim_some, F.runs_give d' ha, ← h.1, Option.any_some]
    unfold takes at A
    rcases ht : F.runs (a.take F.i F.D F.store.1 d.armed (F.runs (a.reads F.i F.D F.store.1 y))) with _ | ⟨w, b⟩ <;> rw [ht] at A
    · obtain ⟨s', e', v, nf⟩ := A
      refine ⟨_, e', rfl, ?_⟩
      have := mirrors_update h p (s := some s') (.some v)
      rw [← ha, update_eq_self] at this
      dsimp only; split_ifs with c
      · have dead : a.live = false := by by_contra l; exact nf (by simpa using l) c
        have : d'.erase p = d' := by
          unfold Desk.erase; rw [ha]
          have : ({ a with live := false } : Proc G) = a := by cases a; cases dead; rfl
          rw [Option.map_some, this, ← ha, update_eq_self]
        rwa [this]
      · exact this
    · obtain ⟨s', e', v⟩ := A
      refine ⟨_, e', ?_, ?_⟩
      · simp only [Desk.face, update_self]; rfl
      · have := mirrors_update h p (s := some s') (.some v)
        rw [← h.1] at this
        dsimp only
        cases c : a.falls F.i F.D (F.runs (a.reads F.i F.D F.store.1 y)) w <;> rw [c] at this
        · simpa only [Bool.not_false, Bool.and_true, Bool.false_eq_true, if_false] using this
        · simp only [Desk.erase, update_self, update_idem, Option.map_some, if_true]
          simpa only [Bool.not_true, Bool.and_false] using this
end Fixed

theorem still_fn (f : Fun) : Still (fn (G := G) f) := ⟨fun _ => trivial⟩
theorem still_spare (x : Point G) : Still (spare x) := ⟨fun _ => trivial⟩
theorem still_value (N : Setting G V) (x : Point G) : Still (N.value x) := by
  have other : Still ((N.input x).elim (spare x) fun f => (fun y => x.cut (bytesOf f y)) <$> fn f) := by
    cases N.input x
    exacts [still_spare _, (still_fn _).map _]
  cases x with
  | streams rk a b =>
    rw [Setting.value]; split_ifs
    swap; · exact still_spare _
    have one (u h) : Still ((streamIn rk a b u h).elim (pure none) fun f =>
        (fun y => some fun n : Fin (2 ^ 21) => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn (G := G) f) := by
      cases streamIn rk a b u h
      exacts [.ret _, (still_fn _).map _]
    exact (still_spare _).bind fun _ => (Calm.still_mapM (fun u => ((one u false).map _).bind fun _ => (one u true).map _) _).bind fun _ => .ret _
  | keyed k u =>
    cases u with
    | pad v p =>
      rw [Setting.value]; split_ifs
      exacts [(still_fn _).bind fun _ => (still_fn _).bind fun _ => .ret _, still_spare _]
    | _ => exact other
  | dither =>
    rw [Setting.value]; split_ifs
    exacts [.each fun _ => still_fn _, still_spare _]
  | _ => exact other
theorem still_oracle (N : Setting G V) (z : Oracle G) : Still (N.oracle z) := by
  rcases z with z | x
  exacts [⟨fun _ => trivial⟩, still_value N x]
theorem still_real (i : Party G) (keys hedge) (x : Want G) : Still (Want.real i keys hedge x) := by
  have a (x : Point G) : Still (at' x) := ⟨fun _ => trivial⟩
  cases x with
  | ora => exact ⟨fun _ => trivial⟩
  | nonce => exact (a _).bind fun _ => a _
  | seeds => exact (a _).bind fun _ => (a _).bind fun _ => a _
  | check | expects => exact (a _).map _
  | deposit _ v s => exact (Calm.still_mapM (fun j => (a (.keyed (keys j) (.pad v (Sessions.pairOf i j)))).map _) _).map _
  | padded v s n own m => exact ((Calm.still_mapM (fun j => (a (.keyed (keys j) (.pad v (Sessions.pairOf i j)))).map _) _).map _).map _
  | verdict v s n m y => exact ((Calm.still_mapM (fun j => (a (.keyed (keys j) (.pad v (Sessions.pairOf i j)))).map _) _).map _).map _
  | due v s y => exact (Calm.still_mapM (fun j => a (.keyed (keys j) (.mark .view j i v))) _).map _
  | close l v s last m =>
    refine (Calm.still_mapM (fun j => a (.keyed (keys j) (.mark l i j v))) _).bind fun _ =>
      (Calm.still_mapM (fun j => a (.keyed (keys j) (.mark l j i v))) _).bind fun _ => ?_
    dsimp only; split_ifs
    exacts [(Calm.still_mapM (fun x : Party G × Mark => a (.markHash v x.1 i x.2)) _).bind fun _ => (a _).bind fun _ => .ret _,
      (Still.ret _).bind fun _ => (a _).bind fun _ => .ret _]
  | _ => exact a _
theorem still_order (N : Setting G V) (pub b) : Still (N.order pub b) := by
  cases b with
  | «open» p task period seed =>
    rw [Setting.order]; split
    · exact (still_fn _).bind fun _ => (Still.bind (p := (.ask (.inl (.a _)) .ret : Octets G Mat)) ⟨fun _ => trivial⟩ fun _ => (still_fn _).bind fun _ => (still_fn _).map _).bind fun _ => .ret _
    · exact .ret _
  | _ => exact .ret _
end Refine.MoulinHelpedSealed
