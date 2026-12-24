import Gyre.Late.Witness.Drive
/-! # Starting a batch of the late game -/
noncomputable section
namespace Gyre.Late.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open Gyre.Engine.Witness (honest listing Roomy Path)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ}
  {R : Share κ → Prop} {s : State κ}

def fresh (ω : Draws κ) (job : Job κ) (ek : κ.Spare) (n : ℕ) (j : Party p) : Proc κ :=
  ⟨⟨j, job, (if h : n < p.procs then ω.2 ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩
theorem starts (hF : ∀ a, NoDraw (F.code a)) (job : Job κ) (ek) (L : List (Party p)) (hL : ∀ i ∈ L, i ∉ p.C) (s : State κ)
    (hl : s.procs.length + L.length ≤ p.procs) (hs : ∀ c name w B, job = .sign c name w B → ∀ i ∈ L, (s.stored i name).isSome) :
    ∃ s', Later F Γ H E T ω s s' ∧ s'.disk = s.disk ∧ s'.procs = s.procs ++ L.mapIdx fun i j => fresh ω job ek (s.procs.length + i) j := by
  induction L generalizing s with
  | nil => exact ⟨s, .refl, rfl, by simp⟩
  | cons i L ih =>
    simp only [List.length_cons] at hl
    obtain ⟨l, nx⟩ := next_of (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.start i job ek) (s := s) (v := [])
      (s' := { s with procs := s.procs ++ [fresh ω job ek s.procs.length i] }) (by
        simp only [drive]
        rw [if_pos ⟨hL i (by simp), by omega, by cases job; trivial; exact hs _ _ _ _ rfl i (by simp)⟩]
        exact .pure _)
    obtain ⟨s', l', e, e'⟩ := ih (fun j hj => hL j (by simp [hj])) { s with procs := s.procs ++ [fresh ω job ek s.procs.length i], log := l }
      (by simp; omega) fun _ _ _ _ e j hj => hs _ _ _ _ e j (by simp [hj])
    exact ⟨s', .head nx l', e, by simp [e', List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]⟩
section
variable (F T ω) (job : Job κ) (ek : κ.Spare) (d : Digests κ) (base : ℕ) (key : Option (Rho × Vec 6 Fq))
def number (j : Party p) : ℕ := base + (honest p).toList.idxOf j
def hellos : Hellos κ := fun j => if j ∈ honest p then some (fresh ω job ek (number base j) j).hello else none
def named : κ.Digest := digest F T (.list job (hellos ω job ek base) ∅ key)
def heads (j : Party p) : Head κ := ⟨d, (κ.coeff (listed (hellos ω job ek base)) j).symm (header (rows job (hellos ω job ek base))
  (ω.1.of (number base j)) (T (.challenge (digest F T (.dealt (named F T ω job ek base key) j d))))).sigma⟩
/-- The batch in which all honest parties deal. -/
def whole (plan : Plan Fq[X]) : Bat κ where
  job := job
  sid := named F T ω job ek base key
  M := hellos ω job ek base
  J := honest p
  n := number base
  head := digest F T (.first (named F T ω job ek base key) (honest p)
    (fun i => if i ∈ honest p then some (heads F T ω job ek d base key i) else none) (F.aux key))
  points j i := if i ∈ honest p then fun t => (trim (rows job (hellos ω job ek base)) (ω.1.of (number base i)) t).at j else 0
  plan := plan
end
theorem number_inj (base : ℕ) : Set.InjOn (number (p := p) base) (honest p) := fun a ha _ _ e =>
  (List.idxOf_inj (mem_toList.2 ha)).1 (Nat.add_left_cancel e)
theorem count_eq (job : Job κ) (ek base) : ({i | (hellos ω job ek base i).isSome} : Finset (Party p)) = honest p := by
  ext i; by_cases h : i ∈ honest p <;> simp [hellos, h]
theorem begin (hF : ∀ a, NoDraw (F.code a)) (hp : Roomy p) (job : Job κ) (ek d key plan) (hl : s.procs.length + #(honest p) ≤ p.procs)
    (hs : ∀ c name w B, job = .sign c name w B → ∀ i ∈ honest p, (s.stored i name).isSome)
    (hk : ∀ s', Mono R s s' → ∀ x : Proc κ, x.party ∈ honest p → x.job = job → s'.named x = key)
    (new : ∀ y ∈ s.procs, y.batch.map (·.1) ≠ some (named F T ω job ek s.procs.length key)) :
    let b := whole F T ω job ek d s.procs.length key plan
    ∃ s', Later F Γ H E T ω s s' ∧ Mono R s s' ∧ s'.procs.length = s.procs.length + #(honest p) ∧ Alone b.n b.J b.sid s' ∧
      At b.n b.J s' (b.Is F T []) := by
  intro b
  have hh {i} (hi : i ∈ honest p) : i ∉ p.C := mem_compl.1 hi
  obtain ⟨s₀, l₀, e₀, p₀⟩ := starts (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF job ek (honest p).toList (fun i hi => hh (mem_toList.1 hi)) s
    (by simpa using hl) fun _ _ _ _ e i hi => hs _ _ _ _ e i (mem_toList.1 hi)
  have m₀ : Mono R s s₀ := .of e₀
  have o₀ : Alone b.n b.J b.sid s₀ := fun k y e _ => by
    rcases List.mem_append.1 (p₀ ▸ List.mem_of_getElem? e) with h | h
    · exact new y h
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 h
      nofun
  let x₁ (j : Party p) : Proc κ := { fresh ω job ek (b.n j) j with batch := some (b.sid, b.M), own := some (heads F T ω job ek d s.procs.length key j) }
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (number_inj s.procs.length) (s₀ := s₀)
    (a := fun j x => x = fresh ω job ek (b.n j) j) (b := fun j x => x = x₁ j) (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun s' m _ mid j hj x hx ax => by
      subst ax
      obtain ⟨l, nx⟩ := next_of (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.deal (b.n j) b.M ∅ d) (s := s')
        (s' := { s' with procs := s'.procs.set (b.n j) (x₁ j) }) (by
          simp only [drive, Move.proc, show s'.procs[b.n j]? = _ from hx]
          rw [if_pos ⟨rfl, if_pos hj, (count_eq job ek _).symm ▸ hp.quorum, (count_eq job ek _).symm ▸ hp.cap, fun i hi a ha => by
            obtain ⟨y, ey, hy⟩ := mid i (mem_compl.2 hi)
            obtain rfl : _ = a := Option.some.inj ((if_pos (mem_compl.2 hi)).symm.trans ha)
            exact ⟨y, List.mem_of_getElem? ey, by rcases hy with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩⟩, by simp⟩,
            hk s' (m₀.trans m) _ hj rfl]
          exact (Ev.hash _).bind ((Ev.hash _).bind ((Ev.look _).bind (.pure _))))
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, rfl⟩) fun j hj => ⟨_, by
        have h : j ∈ (honest p).toList := mem_toList.2 hj
        simp [p₀, number, List.getElem?_append_right, List.getElem?_mapIdx, List.getElem?_idxOf h, b, whole], rfl⟩
  obtain ⟨s₂, l₂, m₂, f₂, t₂, -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (number_inj s.procs.length) (s₀ := s₁)
    (a := fun j x => x = x₁ j) (b := fun j x => b.Is F T [] j x ∧ x.own = (x₁ j).own) (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun s' m f mid j hj x hx ax => by
      subst ax
      have mem {i} (hi : i ∈ honest p) : ∃ y, s'.member b.sid i = some (y, b.n i) ∧ y.own = (x₁ i).own := by
        obtain ⟨y, ey, hy⟩ := mid i hi
        exact ⟨y, member_at ((o₀.frame f₁).frame f) (fun i hi => (mid i hi).imp fun _ z => ⟨z.1, z.2.elim (· ▸ rfl) (·.1.party)⟩) hi ey
          (hy.elim (· ▸ rfl) fun w => by rw [w.1.batch]; rfl), hy.elim (· ▸ rfl) (·.2)⟩
      obtain ⟨l, nx⟩ := next_step (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.test (b.n j) (honest p)
        (fun i => if i ∈ honest p then some (heads F T ω job ek d s.procs.length key i) else none) (fun _ => none) default) (s := s') (v := [])
        (s' := { s' with procs := s'.procs.set (b.n j) { x₁ j with points := b.points j, pads := default, seen := some ⟨b.J, b.head, [], b.head⟩ } })
        hx rfl trivial (by
          simp only [step, Move.proc]
          rw [if_neg (by simp [x₁, fresh])]
          refine (Ev.each (v := fun i => if i ∈ honest p then some (b.points j i) else none) fun i => ?_).bind ?_
          · split
            · rename_i hi
              obtain ⟨y, ey, hy⟩ := mem hi
              rw [Option.elim_some, points, if_neg (hh hi), ey, Option.filter_some, if_pos (decide_eq_true hy)]
              simp only [b, whole, if_pos hi]
              exact .pure _
            · exact .pure _
          · rw [if_pos ⟨hj, hp.quorum, fun i => by split <;> simp_all [b, whole, hellos]⟩, hk s' ((m₀.trans m₁).trans m) _ hj rfl]
            rw [show (fun i => (if i ∈ honest p then some (b.points j i) else none).getD 0) = b.points j from
              funext fun i => by by_cases hi : i ∈ honest p <;> simp [b, whole, hi]]
            exact (Ev.hash _).map _)
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) t₁
  exact ⟨s₂, l₀.trans (l₁.trans l₂), m₀.trans (m₁.trans m₂), by rw [f₂.1, f₁.1, p₀]; simp, (o₀.frame f₁).frame f₂,
    fun j hj => (t₂ j hj).imp fun _ z => ⟨z.1, z.2.1⟩⟩
/-- The program of the batch on sharings, as `Gyre.Engine` names it. -/
def onPolys (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (base : ℕ) (task : Task p) (s1 : Vec 5 Fq[X]) : Plan Fq[X] :=
  programIn Γ H E (size (task, listing base ∅) (honest p)) s1
    (tapePoly ω (listing base ∅) (honest p) (Engine.Witness.whole ω task (listing base ∅)).h) task
theorem fine (G : Γ.Good) (hp : Roomy p) (job : Job κ) (ek d base key task s1) (low : ∀ i, (s1 i).natDegree ≤ p.f) :
    (whole F T ω job ek d base key (onPolys Γ H E ω.1 base task s1)).Fine :=
  ⟨number_inj base, fun j hj => by simp only [whole, hellos, if_pos (show j ∈ honest p from hj)]; rfl, hp.quorum, hp.ok.2.1.trans hp.quorum,
    low_programIn G H E _ _ _ _ low fun x => (Engine.Witness.tape_at (ω := ω.1) (Engine.Witness.whole ω.1 task (listing base ∅)) ⟨0, by have := hp.ok; have := hp.quorum.trans ((card_le_univ _).trans_eq (Fintype.card_fin _)); unfold Setup.Ok at *; omega⟩ x).1⟩
theorem runs (G : Γ.Good) (job : Job κ) (ek d base key rho t) (s1 : Vec 5 Fq[X]) (hk : ∀ s', Mono R s s' → ∀ x : Proc κ, x.party ∈ honest p → x.job = job →
      s'.key x = (rho, t, fun i => (s1 i).eval (point x.party))) :
    (whole F T ω job ek d base key (onPolys Γ H E ω.1 base (job.task rho t) s1)).Runs Γ H E R s := by
  intro s' m j hj x e₁ e₂ e₃ e₄ U
  have r : rows job (hellos ω job ek base) = rowsOf (job.task rho t, listing base ∅) := by
    have : ({i | (listed (hellos ω job ek base) i).isSome} : Finset (Party p)) = ({i | (listing (p := p) base ∅ i).isSome} : Finset (Party p)) := by
      ext i; by_cases h : i ∈ honest p <;> simp [listed, hellos, listing, h]
    cases job <;> simp only [rows, rowsOf, Job.task, this]
  subst e₁
  rw [node, hk s' m x hj e₂, e₂, e₃, e₄, program_eq, ← Plan.run_map]
  refine congrArg (·.run U) (Eq.trans ?_ (programIn_eval G H E _ s1 _ _ (point x.party)))
  congr 1
  · exact congrArg (· * _) r
  funext y
  refine Eq.trans ?_ (Engine.Witness.tape_at (ω := ω.1) (Engine.Witness.whole ω.1 (job.task rho t) (listing base ∅)) x.party y).2.symm
  refine sum_congr rfl fun i hi => ?_
  have hi : i ∈ honest p := hi
  simp only [whole, Engine.Witness.whole, pointsOf, if_pos hi, header, Option.bind_some, Option.elim_some, listing, Option.getD_some, r]
  rfl
theorem path_one {c : Plan Fq} {P} (h : Engine.Witness.Leads c P) (hc : ∀ k, c ≠ .lock k) :
    ∃ V : View p, Path False c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 ∧ ∀ r, .coin r ∈ V → r = Ext.of 1 := by
  have go {c k : Plan Fq} {e : Event p} (f : Engine.Witness.Fit False c false e) (hk : c.pre e = k) (h : Engine.Witness.Leads k P) (he : ∀ r, .coin r = e → r = Ext.of 1)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, Path False k false V ∧ (k.run V).2 = true ∧ P (k.run V).1 ∧ ∀ r, .coin r ∈ V → r = Ext.of 1) :
      ∃ V : View p, Path False c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 ∧ ∀ r, .coin r ∈ V → r = Ext.of 1 := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], ⟨f, trivial⟩, and_assoc.1 ⟨?_, fun r hr => he r (List.mem_singleton.1 hr)⟩⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (show P x from h)
    · obtain ⟨V, h1, h2, h3, h4⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, ⟨f, by simpa [e'] using h1⟩, by simpa [Plan.run_cons, e'] using h2, by simpa [Plan.run_cons, e'] using h3,
        fun r hr => (List.mem_cons.1 hr).elim (he r) (h4 r)⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ rfl h nofun (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl (h _ one) (fun _ e => Event.coin.inj e) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ rfl h nofun (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ rfl h nofun (ih v h)
    have : Engine.Witness.Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
end Gyre.Late.Witness
