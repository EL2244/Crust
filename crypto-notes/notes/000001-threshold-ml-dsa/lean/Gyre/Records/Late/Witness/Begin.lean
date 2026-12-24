import Gyre.Records.Late.Witness.Drive
/-! # Starting a batch of the late game with resharing -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Reshare (Task rowsOf tapePoly tapeClear pointsOf)
open Gyre.Reshare.Witness (honest mem_honest listing listing_some Roomy)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ}
  {R : Rule κ} {s : State κ}

def fresh (ω : Draws κ) (job : Job κ) (L : Option (Line κ)) (ek : κ.Spare) (n : ℕ) (j : Party p) : Proc κ :=
  ⟨⟨j, job, L, (if h : n < p.procs then ω.2 ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩
/-- The public checks of a job, whose key has the path `L`. -/
structure Open (F : Format κ) (job : Job κ) (L : Option (Line κ)) : Prop where
  (good : F.good job) (ok : job.com.Ok) (degree : 1 ≤ job.com.f) (next : ∀ c a, job = .reshare c a → (κ.next c).Ok)
  (held : job.name.isSome → ∃ a ∈ L, a.com = job.com)
theorem starts (hF : ∀ a, NoDraw (F.code a)) {job : Job κ} {L} (hj : Open F job L) (ek) (I : List (Party p))
    (hI : ∀ i ∈ I, i ∈ honest job.com) (s : State κ) (hl : s.procs.length + I.length ≤ p.procs)
    (hs : ∀ i ∈ I, (job.name.bind (s.stored i)).map (·.line) = L) :
    ∃ s', Later F Γ H E T ω s s' ∧ Mono R s s' ∧ s'.procs = s.procs ++ I.mapIdx fun i j => fresh ω job L ek (s.procs.length + i) j := by
  induction I generalizing s with
  | nil => exact ⟨s, .refl, .of rfl, by simp⟩
  | cons i I ih =>
    simp only [List.length_cons] at hl
    obtain ⟨l, nx⟩ := next_of (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.start i job ek) (s := s) (v := [])
      (s' := { s with procs := s.procs ++ [fresh ω job L ek s.procs.length i] }) (by
        simp only [drive, hs i (by simp)]
        rw [if_pos ⟨(mem_honest.1 (hI i (by simp))).2, by omega, hj.good, hj.ok, hj.degree, by cases job; trivial; trivial; exact hj.next _ _ rfl,
          (mem_honest.1 (hI i (by simp))).1, hj.held⟩]
        exact .pure _)
    obtain ⟨s', l', e, e'⟩ := ih (fun j hj => hI j (by simp [hj])) { s with procs := s.procs ++ [fresh ω job L ek s.procs.length i], log := l }
      (by simp; omega) fun j hj => hs j (by simp [hj])
    exact ⟨s', .head nx l', ⟨e.1, e.2, e.3, e.4, e.5⟩, by simp [e', List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]⟩
section
variable (F T ω) (job : Job κ) (L : Option (Line κ)) (ek : κ.Spare) (d : Digests κ) (base : ℕ)
def number (c : Committee p) (base : ℕ) (j : Party p) : ℕ := base + (honest c).toList.idxOf j
def hellos : Hellos κ := fun j => if j ∈ honest job.com then some (fresh ω job L ek (number job.com base j) j).hello else none
def named : κ.Digest := digest F T (.list job (hellos ω job L ek base) ∅ (L.map (·.key)))
def heads (j : Party p) : Head κ := ⟨d, (κ.coeff job.com (listed (hellos ω job L ek base)) j).symm (header (rows job (hellos ω job L ek base))
  (dealt ω.1 job.com (number job.com base j)) (T (.challenge (digest F T (.dealt (named F T ω job L ek base) (num job.com j) d))))).sigma⟩
/-- The batch in which all honest members of the committee deal. -/
def whole (plan : Plan Fq[X]) : Bat κ where
  job := job
  line := L
  sid := named F T ω job L ek base
  M := hellos ω job L ek base
  J := honest job.com
  n := number job.com base
  head := digest F T (.first (named F T ω job L ek base) job.com (count (hellos ω job L ek base)) (honest job.com)
    (fun i => if i ∈ honest job.com then some (heads F T ω job L ek d base i) else none) (F.aux (L.map (·.key))))
  points j i := if i ∈ honest job.com then
    fun t => job.com.at (trim (rows job (hellos ω job L ek base)) (dealt ω.1 job.com (number job.com base i)) t) j else 0
  plan := plan
end
theorem number_inj (c : Committee p) (base : ℕ) : Set.InjOn (number c base) (honest c) := fun a ha _ _ e =>
  (List.idxOf_inj (mem_toList.2 ha)).1 (Nat.add_left_cancel e)
theorem count_eq (job : Job κ) (L ek base) : count (hellos ω job L ek base) = #(honest job.com) := by
  unfold count; congr 1; ext i; by_cases h : i ∈ honest job.com <;> simp [hellos, h]
theorem sums_zero (job : Job κ) (L ek d base j) : ∀ e, job.com.f < e.val → (heads F T ω job L ek d base j).sums e = 0 := by
  refine (κ.cuts job.com (listed (hellos ω job L ek base)) j _).2 ?_
  simp only [heads, Equiv.apply_symm_apply]
  funext e
  unfold Committee.cut
  split
  · rfl
  · rename_i he
    have : (fun t => trim (rows job (hellos ω job L ek base)) (dealt ω.1 job.com (number job.com base j)) t e) = 0 := funext fun t => by
      unfold trim; split
      · rfl
      · exact if_neg he
    simp only [header, this]
    funext k; simp [Engine.total, Ext.read, nth]
theorem begin (hF : ∀ a, NoDraw (F.code a)) {job : Job κ} {L} (hj : Open F job L) (hT : job.com.T ≤ #(honest job.com))
    (hcap : #(honest job.com) ≤ job.com.T + job.com.f) (ek d plan) (hd : κ.sized #(honest job.com) d)
    (hl : s.procs.length + #(honest job.com) ≤ p.procs) (hs : ∀ i ∈ honest job.com, (job.name.bind (s.stored i)).map (·.line) = L)
    (new : ∀ y ∈ s.procs, y.batch.map (·.1) ≠ some (named F T ω job L ek s.procs.length)) :
    let b := whole F T ω job L ek d s.procs.length plan
    ∃ s', Later F Γ H E T ω s s' ∧ Mono R s s' ∧ s'.procs.length = s.procs.length + #(honest job.com) ∧
      (∀ k < s.procs.length, s'.procs[k]? = s.procs[k]?) ∧ Alone b.n b.J b.sid s' ∧ At b.n b.J s' (b.Is F T []) := by
  intro b
  have hh {i} (hi : i ∈ honest job.com) : i ∉ p.C := (mem_honest.1 hi).2
  have hc := count_eq (ω := ω) job L ek s.procs.length
  obtain ⟨s₀, l₀, m₀, p₀⟩ := starts (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) hF hj ek (honest job.com).toList (fun i hi => mem_toList.1 hi) s
    (by simpa using hl) fun i hi => hs i (mem_toList.1 hi)
  have o₀ : Alone b.n b.J b.sid s₀ := fun k y e _ => by
    rcases List.mem_append.1 (p₀ ▸ List.mem_of_getElem? e) with h | h
    · exact new y h
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 h
      nofun
  let x₁ (j : Party p) : Proc κ := { fresh ω job L ek (b.n j) j with batch := some (b.sid, b.M), own := some (heads F T ω job L ek d s.procs.length j) }
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (number_inj job.com s.procs.length) (s₀ := s₀)
    (a := fun j x => x = fresh ω job L ek (b.n j) j) (b := fun j x => x = x₁ j) (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun s' m _ mid j hj x hx ax => by
      subst ax
      obtain ⟨l, nx⟩ := next_of (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.deal (b.n j) b.M ∅ d) (s := s')
        (s' := { s' with procs := s'.procs.set (b.n j) (x₁ j) }) (by
          simp only [drive, Move.proc, show s'.procs[b.n j]? = _ from hx]
          rw [if_pos ⟨rfl, if_pos hj, fun i hi => (mem_honest (c := job.com).1 (by_contra fun h => by simp [b, whole, hellos, h] at hi)).1, hc.symm ▸ hT,
            hc.symm ▸ hcap, fun i hi a ha => by
            have hi' : i ∈ honest job.com := by_contra fun h => by simp [b, whole, hellos, h] at ha
            obtain ⟨y, ey, hy⟩ := mid i hi'
            obtain rfl : _ = a := Option.some.inj ((if_pos hi').symm.trans ha)
            exact ⟨y, List.mem_of_getElem? ey, by rcases hy with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩⟩, by simp, hc.symm ▸ hd⟩]
          exact (Ev.hash _).bind ((Ev.hash _).bind ((Ev.look _).bind (.pure _))))
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, rfl⟩) fun j hj => ⟨_, by
        have h : j ∈ (honest job.com).toList := mem_toList.2 hj
        simp [p₀, number, List.getElem?_append_right, List.getElem?_mapIdx, List.getElem?_idxOf h, b, whole], rfl⟩
  obtain ⟨s₂, l₂, m₂, f₂, t₂, -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (number_inj job.com s.procs.length) (s₀ := s₁)
    (a := fun j x => x = x₁ j) (b := fun j x => b.Is F T [] j x ∧ x.own = (x₁ j).own) (Q := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun s' m f mid j hj x hx ax => by
      subst ax
      have mem {i} (hi : i ∈ honest job.com) : ∃ y, s'.member b.sid i = some (y, b.n i) ∧ y.own = (x₁ i).own := by
        obtain ⟨y, ey, hy⟩ := mid i hi
        exact ⟨y, member_at ((o₀.frame f₁).frame f) (fun i hi => (mid i hi).imp fun _ z => ⟨z.1, z.2.elim (· ▸ rfl) (·.1.party)⟩) hi ey
          (hy.elim (· ▸ rfl) fun w => by rw [w.1.batch]; rfl), hy.elim (· ▸ rfl) (·.2)⟩
      obtain ⟨l, nx⟩ := next_step (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.test (b.n j) (honest job.com)
        (fun i => if i ∈ honest job.com then some (heads F T ω job L ek d s.procs.length i) else none) (fun _ => none) default) (s := s') (v := [])
        (s' := { s' with procs := s'.procs.set (b.n j) { x₁ j with points := b.points j, pads := default, seen := some ⟨b.J, b.head, [], b.head⟩ } })
        hx rfl trivial (by
          simp only [step, Move.proc]
          rw [if_neg (by simp [x₁, fresh])]
          refine (Ev.each (v := fun i => if i ∈ honest job.com then some (b.points j i) else none) fun i => ?_).bind ?_
          · split
            · rename_i hi
              obtain ⟨y, ey, hy⟩ := mem hi
              rw [Option.filter_some, if_pos (decide_eq_true ⟨by simp [b, whole, hellos, hi], hc.symm ▸ hd, sums_zero job L ek d _ i⟩),
                Option.elim_some, points, if_neg (hh hi), ey, Option.filter_some, if_pos (decide_eq_true hy)]
              simp only [b, whole, if_pos hi]
              exact .pure _
            · exact .pure _
          · rw [if_pos ⟨hj, hT, fun i => by split <;> simp_all [b, whole, hellos]⟩]
            rw [show (fun i => (if i ∈ honest job.com then some (b.points j i) else none).getD 0) = b.points j from
              funext fun i => by by_cases hi : i ∈ honest job.com <;> simp [b, whole, hi]]
            exact (Ev.hash _).map _)
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩) t₁
  refine ⟨s₂, l₀.trans (l₁.trans l₂), m₀.trans (m₁.trans m₂), by rw [f₂.1, f₁.1, p₀]; simp, fun k hk => ?_, (o₀.frame f₁).frame f₂,
    fun j hj => (t₂ j hj).imp fun _ z => ⟨z.1, z.2.1⟩⟩
  rw [(f₁.trans f₂).2 k fun j _ => by unfold number; omega, p₀, List.getElem?_append_left hk]

/-- The task of `Gyre.Reshare` with the same program, and its batch in which all honest members deal. -/
def task (job : Job κ) (L : Option (Line κ)) : Task p := ⟨job.kind ((L.map Line.key).getD 0).1 ((L.map Line.key).getD 0).2, job.setting⟩
theorem task_com (job : Job κ) (L) : (task job L).com = job.com := by cases job <;> rfl
abbrev twin (ω : Coins p) (job : Job κ) (L : Option (Line κ)) (base : ℕ) := Reshare.Witness.whole ω (task job L) (listing job.com base)
abbrev tapeOf (ω : Coins p) (job : Job κ) (L : Option (Line κ)) (base : ℕ) : ℕ → Fq[X] :=
  tapePoly ω (task job L, listing job.com base) (honest job.com) (twin ω job L base).h
/-- The program of the batch on sharings. -/
def onPolys (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (job : Job κ) (L : Option (Line κ)) (base : ℕ) (s1 : Vec 5 Fq[X]) : Plan Fq[X] :=
  program Γ H E (Reshare.size (task job L, listing job.com base) (honest job.com)) s1 (tapeOf ω job L base) (task job L).kind
theorem tapeOf_at (ω : Coins p) (job : Job κ) (L base j x) : (tapeOf ω job L base x).natDegree ≤ job.com.f ∧ (tapeOf ω job L base x).eval (job.com.point j) =
    tape job.com (honest job.com) (fun i => pointsOf ω (task job L, listing job.com base) (twin ω job L base).h i j) x := by
  have := Reshare.Witness.tape_at (ω := ω) (twin ω job L base) j x
  cases job <;> exact this
theorem size_ge {job : Job κ} {n} (hp : Roomy job.com job.setting n) (L base) : n ≤ Reshare.size (task job L, listing job.com base) (honest job.com) := by
  have := hp.values (task job L).kind base
  cases job <;> exact this
theorem fine (G : Γ.Good) {job : Job κ} {n} (hp : Roomy job.com job.setting n) (safe : Safe job) (L ek d base) {s1 : Vec 5 Fq[X]}
    (low : ∀ i, (s1 i).natDegree ≤ job.com.f) (hn : (honest job.com).Nonempty) :
    (whole F T ω job L ek d base (onPolys Γ H E ω.1 job L base s1)).Fine :=
  ⟨number_inj _ base, fun j hj => by simp only [whole, hellos, if_pos (show j ∈ honest job.com from hj)]; rfl, hp.quorum, hp.ok.2.1.trans hp.quorum,
    hp.ok.2.2.2.1, Reshare.program_low G H E _ _ _ _ low fun x => (tapeOf_at ω.1 job L base hn.choose x).1, safe⟩
theorem runs (G : Γ.Good) (job : Job κ) (L ek d base) (s1 : Vec 5 Fq[X]) (hk : ∀ s', Mono R s s' → ∀ j ∈ honest job.com,
      ((job.name.bind (s'.stored j)).map (·.s1)).getD 0 = fun i => (s1 i).eval (job.com.point j)) :
    (whole F T ω job L ek d base (onPolys Γ H E ω.1 job L base s1)).Runs Γ H E R s := by
  intro s' m j hj x e₁ e₂ e₀ e₃ e₄ U
  have r : rows job (hellos ω job L ek base) = rowsOf (task job L, listing job.com base) := by
    have : #{i | (listing job.com base i).isSome} = #(honest job.com) := by congr 1; ext i; simp [listing_some]
    simp only [rows, rowsOf, count_eq, this, task]
  subst e₁
  change x.job = job at e₂
  change x.line = L at e₀
  rw [node, State.share, Face.named, e₀, e₂, hk s' m _ hj, e₃, e₄, ← Plan.run_map]
  refine congrArg (·.run U) (Eq.trans ?_ (Reshare.program_eval G H E _ s1 _ _ (job.com.point x.party)))
  congr 1
  · rw [Reshare.size, task_com]; exact congrArg (· * _) r
  funext y
  refine Eq.trans ?_ (tapeOf_at ω.1 job L base x.party y).2.symm
  refine sum_congr rfl fun i hi => ?_
  have hi : i ∈ honest job.com := hi
  simp only [whole, Reshare.Witness.whole, pointsOf, task_com, if_pos hi, header, Option.bind_some, listing, Option.getD_some, r]
  rfl
end Gyre.Records.Late.Witness
