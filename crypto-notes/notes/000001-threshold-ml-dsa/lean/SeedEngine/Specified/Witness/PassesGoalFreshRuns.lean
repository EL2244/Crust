import SeedEngine.Specified.Witness.PassesGoalFreshHosts
import GyreHelped.Links.Proof.Kem
/-! # Under the simulator for a KEM all runs of an honest set-up store in the ideal step -/
noncomputable section
namespace SeedEngine.Specified.Witness.Marked
open Common Finset Function Classical
open Setup.Setting Setup.Proof Setup.Proof.Net
open Setup.Proof.Promise (next Le le_next)
open Setup.Witness.Passing (sending)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds owner owner_self)

variable {P : Setup.Setting} {u : Stored.Draws P} {g : (y : P.Origin × P.Plain) → y.2.Ans} {W : P.Wiring} (z : Seeds W.κ P.H P.Slot)
  (τ : P.Terms) (run : P.H → P.Id)

/-- The mark of a slot. -/
def mark (x : P.Slot) : P.Mark := .inl ((owner Slot.host (fun x => (z.links x).1) x.host (z.links x).1).getD x)
/-- What `j` sends toward `l`, with its mark. -/
def outOf (j l : P.H) : Option (W.κ.CT × P.Mark) :=
  if c : l ∈ (P.holders τ).erase j ∧ l ∉ P.corrupt then some ((z.links (run j, ⟨l, c.2⟩)).1, mark z (run j, ⟨l, c.2⟩)) else none
/-- The mark alone. -/
def secret (j l : P.H) : P.Mark := ((outOf z τ run j l).map Prod.snd).getD (.inr 0)
/-- The links under the name `n`. -/
def links (n : P.Dg) (j l : P.H) : P.Link P.Origin :=
  if l ∈ (P.holders τ).erase j then ((n, if j < l then (secret z τ run j l, secret z τ run l j) else (secret z τ run l j, secret z τ run j l)),
    Classical.arbitrary _) else Classical.arbitrary _

variable {τ} (hon : ∀ j ∈ P.holders τ, j ∉ P.corrupt)
include hon

theorem quiet {j l} (hj : j ∈ P.holders τ) (hl : l ∈ P.holders τ) : Quiet s(j, l) := fun i hi => by
  rcases Sym2.mem_iff.1 hi with rfl | rfl <;> apply hon <;> assumption

theorem twin (n y) : Twin (linked g) (τ, y) (links z τ run n) := fun j hj l hl ne k k' w => by
  have e : links z τ run n j l = links z τ run n l j := by
    rw [links, links, if_pos (mem_erase.2 ⟨ne.symm, hl⟩), if_pos (mem_erase.2 ⟨ne, hj⟩)]
    rcases ne.lt_or_gt with c | c
    · rw [if_pos c, if_neg c.not_gt]
    · rw [if_neg c.not_gt, if_pos c]
  have v (o o' : P.Origin) (a a' : Sym2 P.H) (e : o = o') (e' : a = a') :
    (g (o, (τ, y), a, .inl w) : P.K) = g (o', (τ, y), a', .inl w) := by subst e e'; rfl
  exact (if_pos (quiet hon hj hl)).trans ((v _ _ s(j, l) s(l, j) (congrArg Prod.fst e) Sym2.eq_swap).trans (if_pos (quiet hon hl hj)).symm)

omit hon in
theorem below (c : P.Step (P.Link P.Origin)) (s) : Sure (eager u g) (.ask (.inl (.inl c)) .ret) s fun a s' =>
    (∃ V, Move (linked g) s.1 (.inl c) a s'.1 V) ∧ ((), s'.2) ∈ (lawWith adv (tells c a s'.1) (begun c s.2)).support :=
  .ask fun r hr => by
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨Net.fixed_move (c := .inl c) hx, hw⟩

omit hon in
theorem on_wire {c : Wire W} {s} {A : c.Ans → P.Kept P.Mark × P.State (P.Link P.Origin) × P.Func → Prop}
    (a : Sure (eager u g) (layer (onMarks z) (.inl c) s.1) s.2 fun r x => A r.1 (r.2, x)) : Sure (wire u g z) (.ask c .ret) s A :=
  .ask fun r hr => by obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact a y hy

omit hon in
theorem told {a : P.Adv} {f f' : P.Func} (h : ((), f') ∈ (lawWith adv (call (R := fun _ => Unit) a) f).support) : f' = next (.inr a) f := by
  rw [lawWith_call] at h
  exact congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)

variable {run}

theorem sending_stores (ok : P.Ok) (inj : Set.InjOn run (P.holders τ)) (c₀ : W.κ.CT) (t) :
    Sure (wire u g z) (sending τ run c₀) (t, blank P _, Stored.empty P) fun _ s => ∃ n, ∀ j ∈ P.holders τ,
      s.2.2.opened (run j) = some (j, τ) ∧ s.2.2.name (run j) = some n ∧ s.2.2.stored (run j) ∧ (s.2.2.named n).isSome := by
  have fr {γ : Type} {j l} (hj : j ∈ P.holders τ) (hl : l ∈ P.holders τ) (ne : l ≠ j) (s : P.Id → γ) (v) :
      update s (run j) v (run l) = s (run l) := update_of_ne (fun e => ne (inj hl hj e)) ..
  refine (holders_inv (fun s => ∀ m, s.2.2.name m = none) (fun j s => s.2.1 (run j) = .unused ∧ s.2.2.opened (run j) = none)
    (fun j a s => s.2.1 (run j) = .salted j τ (a.getD (Classical.arbitrary _)) ∧ s.2.2.opened (run j) = some (j, τ))
    (fun j hj ⟨t, s, f⟩ i e => on_wire z (Sure.map ((below _ _).mono fun a ⟨s', f'⟩ ⟨⟨_, mv⟩, k⟩ => ?start))) (fun _ => rfl)
    fun _ _ => ⟨rfl, rfl⟩).bind fun salts s₁ ⟨i₁, k₁⟩ => ?_
  case start =>
    obtain ⟨y, rfl, rfl⟩ := move_of_start mv e.1 (hon j hj) hj
    obtain rfl : f' = { f with opened := update f.opened (run j) (some (j, τ)) } :=
      (congrArg Prod.snd (mem_lawWith_pure.1 k)).trans (if_pos ⟨e.2, hon j hj, hj⟩)
    exact ⟨i, ⟨update_self _ _ s, update_self _ _ f.opened⟩, fun l hl ne => ⟨fun a => ⟨(fr hj hl ne ..).trans a.1, (fr hj hl ne ..).trans a.2⟩,
      fun _ a => ⟨(fr hj hl ne ..).trans a.1, (fr hj hl ne ..).trans a.2⟩⟩⟩
  set y := fun l => (salts l).getD (Classical.arbitrary _)
  let n := P.hashName (Setup.Proof.naming τ y)
  refine (holders_inv (fun s => (∀ j ∈ P.holders τ, s.2.2.opened (run j) = some (j, τ)) ∧ ∀ m x, s.2.2.name m = some x → ∃ j ∈ P.holders τ, m = run j)
    (fun j s => s.2.1 (run j) = .salted j τ (y j) ∧ s.2.2.name (run j) = none)
    (fun j a s => a = some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.fst) ∧
      s.1 (run j) = some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd) ∧ s.2.1 (run j) = .named j (Setup.Proof.naming τ y) ∧
      s.2.2.name (run j) = some n)
    (fun j hj ⟨t, s, f⟩ i e => on_wire z (Sure.bind (below _ _) fun a ⟨s', f'⟩ ⟨⟨_, mv⟩, k⟩ => ?name))
    ⟨fun j hj => (k₁ j hj).2, fun m x e => by rw [i₁ m] at e; cases e⟩ fun j hj => ⟨(k₁ j hj).1, i₁ _⟩).bind
      fun cts s₂ ⟨i₂, k₂⟩ => ?_
  case name =>
    obtain ⟨rfl, rfl⟩ := move_of_name mv e.1
    obtain rfl : f' = { f with name := update f.name (run j) (some n) } := (told k).trans (if_pos ⟨e.2, j, τ, i.1 j hj, fun m' i' τ' a b => by
      obtain ⟨l, hl, rfl⟩ := i.2 m' _ a
      cases (i.1 l hl).symm.trans b
      exact ⟨rfl, fun c => by subst c; cases e.2.symm.trans a⟩⟩)
    refine (Sure.still (v := outOf z τ run j) (fun l s => ?_) _).bind fun out s' k => .pure ?_
    · unfold outOf
      by_cases a : l ∈ (P.holders τ).erase j
      · have b := hon l (mem_erase.1 a).2
        rw [if_pos a, dif_neg b, dif_pos ⟨a, b⟩]
        exact .pure ⟨rfl, rfl⟩
      · rw [if_neg a, dif_neg fun c => a c.1]; exact .pure ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine ⟨⟨i.1, fun m x a => ?_⟩, ⟨rfl, update_self _ _ t, update_self _ _ s, update_self _ _ f.name⟩, fun l hl ne =>
        ⟨fun a => ⟨(fr hj hl ne ..).trans a.1, (fr hj hl ne ..).trans a.2⟩, fun _ a =>
          ⟨a.1, (fr hj hl ne ..).trans a.2.1, (fr hj hl ne ..).trans a.2.2.1, (fr hj hl ne ..).trans a.2.2.2⟩⟩⟩
      by_cases c : m = run j
      exacts [⟨j, hj, c⟩, i.2 m x ((update_of_ne c ..).symm.trans a)]
  let x := Setup.Proof.naming τ y
  let lk := links z τ run n
  let J (s : P.Kept P.Mark × P.State (P.Link P.Origin) × P.Func) :=
    ∀ j ∈ P.holders τ, s.2.2.opened (run j) = some (j, τ) ∧ s.2.2.name (run j) = some n
  refine (holders_inv J (fun j s => s.1 (run j) = some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd) ∧ s.2.1 (run j) = .named j x)
    (fun j a s => a = some (padded (linked g) (dealtAt (linked g) x lk j)) ∧ s.2.1 (run j) = .dealt (dealtAt (linked g) x lk j))
    (fun j hj ⟨t, s, f⟩ i e => on_wire z ?deal) (fun j hj => ⟨i₂.1 j hj, (k₂ j hj).2.2.2⟩)
    fun j hj => ⟨(k₂ j hj).2.1, (k₂ j hj).2.2.1⟩).bind fun sent s₃ ⟨i₃, k₃⟩ => ?_
  case deal =>
    simp only [layer, show t (run j) = _ from e.1]
    refine (Sure.still (v := lk j) (fun l s => ?_) _).bind fun v s' k => ?_
    · by_cases a : l ∈ (P.holders τ).erase j
      · obtain ⟨ne, hl⟩ := mem_erase.1 a
        have a' : j ∈ (P.holders τ).erase l := mem_erase.2 ⟨ne.symm, hj⟩
        have o : outOf z τ run j l = some (_, mark z (run j, ⟨l, hon l hl⟩)) := dif_pos ⟨a, hon l hl⟩
        have o' : outOf z τ run l j = some (_, mark z (run l, ⟨j, hon j hj⟩)) := dif_pos ⟨a', hon j hj⟩
        obtain ⟨w, hw⟩ := owner_self Slot.host (fun x : P.Slot => (z.links x).1) (run l, ⟨j, hon j hj⟩)
        have hw' : owner Slot.host (fun x : P.Slot => (z.links x).1) j (z.links (run l, ⟨j, hon j hj⟩)).1 = some w := hw
        have m : mark z (run l, ⟨j, hon j hj⟩) = .inl w := congrArg (fun o => Sum.inl (Option.getD o _)) hw
        simp only [o, Option.map_some, (k₂ l hl).1, Option.bind_some, o', Option.getD_some, onMarks, pure_bind, hw', Option.elim,
          if_pos (quiet hon hj hl)]
        refine .pure ⟨?_, rfl⟩
        simp only [lk, links, if_pos a, secret, o, o', Option.map_some, Option.getD_some, m]
      · have o : outOf z τ run j l = none := dif_neg fun c => a c.1
        simp only [o, Option.map_none]
        exact .pure ⟨(if_neg a).symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine Sure.map ((below _ _).mono fun a ⟨s', f'⟩ ⟨⟨_, mv⟩, k⟩ => ?_)
      obtain ⟨rfl, rfl⟩ := move_of_deal mv e.2
      obtain rfl : f' = f := congrArg Prod.snd (mem_lawWith_pure.1 k)
      exact ⟨i, ⟨rfl, update_self _ _ s⟩, fun l hl ne => ⟨fun a => ⟨(fr hj hl ne ..).trans a.1, (fr hj hl ne ..).trans a.2⟩,
        fun _ a => ⟨a.1, (fr hj hl ne ..).trans a.2⟩⟩⟩
  have tw : Twin (linked g) x lk := twin z run hon n _
  have got (j) : taken (linked g) (dealtAt (linked g) x lk j) (fun U => (sent (P.maker τ U)).getD 0 j U) = takenAt (linked g) x lk j := by
    simp only [taken]
    congr 1
    funext U
    split_ifs with c
    · rw [(k₃ _ ((ok τ U).1 ((ok τ U).2 ⟨j, c.1⟩).1)).1]; rfl
    · rfl
  refine (holders_inv J (fun j s => s.2.1 (run j) = .dealt (dealtAt (linked g) x lk j))
    (fun j a s => a = some (tags (linked g) (takenAt (linked g) x lk j)) ∧ s.2.1 (run j) = .echoed (takenAt (linked g) x lk j))
    (fun j hj ⟨t, s, f⟩ i e => on_wire z (Sure.map ((below _ _).mono fun a ⟨s', f'⟩ ⟨⟨_, mv⟩, k⟩ => ?echo))) i₃
    fun j hj => (k₃ j hj).2).bind fun macs s₄ ⟨i₄, k₄⟩ => ?_
  case echo =>
    obtain ⟨rfl, rfl⟩ := move_of_echo mv e
    obtain rfl : f' = f := congrArg Prod.snd (mem_lawWith_pure.1 k)
    rw [got]
    exact ⟨i, ⟨rfl, update_self _ _ s⟩, fun l hl ne => ⟨fun a => (fr hj hl ne ..).trans a, fun _ a => ⟨a.1, (fr hj hl ne ..).trans a.2⟩⟩⟩
  refine (holders_inv J (fun j s => s.2.1 (run j) = .echoed (takenAt (linked g) x lk j))
    (fun j _ s => s.2.2.stored (run j) ∧ (s.2.2.named n).isSome)
    (fun j hj ⟨t, s, f⟩ i e => Sure.map (on_wire z (Sure.map ((below _ _).mono fun a ⟨s', f'⟩ ⟨⟨_, mv⟩, k⟩ => ?finish)))) i₄
    fun j hj => (k₄ j hj).2).bind fun _ s₅ ⟨i₅, k₅⟩ => .pure ⟨n, fun j hj => ⟨(i₅ j hj).1, (i₅ j hj).2, k₅ j hj⟩⟩
  case finish =>
    have p : Setup.Proof.Passes (linked g) (takenAt (linked g) x lk j) fun l => (macs l).getD 0 j := fun l hl => by
      obtain ⟨ne, hl⟩ : l ≠ j ∧ l ∈ P.holders τ := mem_erase.1 hl
      beta_reduce
      rw [(k₄ l hl).1, Option.getD_some, tags, if_pos (show j ∈ (takenAt (linked g) x lk l).peers from mem_erase.2 ⟨ne.symm, hj⟩),
        taken_both ok tw l j]
      exact tw l hl j hj ne ..
    have pass : a := by
      cases mv with
      | idle _ c => exact (c ⟨_, e⟩).elim
      | finish _ _ _ e' => cases e.symm.trans e'; exact p
    obtain rfl := move_of_finish mv e p
    simp only [tells, update_self, if_pos pass] at k
    have k' := told k
    simp only [begun, Promise.next, show f.opened (run j) = _ from (i j hj).1, show f.name (run j) = _ from (i j hj).2] at k'
    obtain rfl := k'.trans (if_pos fun l a _ => ⟨run l, i l a⟩)
    have v (o) : (update f.named n (some o) n).isSome := by rw [update_self]; rfl
    exact ⟨i, ⟨(update_self _ True f.stored).ge trivial, v _⟩, fun l hl ne => ⟨fun a => (fr hj hl ne ..).trans a,
      fun _ a => ⟨(fr hj hl ne f.stored True).ge a.1, v _⟩⟩⟩

end SeedEngine.Specified.Witness.Marked
