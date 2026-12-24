import Gyre.Records.Witness.TypedDeals
import Gyre.Records.Proof.TypedShape
/-! # The steps of the dealers after their test -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee program)
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records.Witness (Le)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {b : Book p.N π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π}

/-! ## Places -/
/-- The extracted values, as polynomials in the point of the committee. -/
def Bat.tape (w : Scene p π) (B : Bat p π) (x : ℕ) : Fq[X] :=
  ∑ i ∈ B.D, C (B.com.point i ^ (x % (#B.D - B.com.f))) * nth (fun t => (B.poly w i t).poly) (x / (#B.D - B.com.f))
abbrev Bat.size (B : Bat p π) : ℕ := B.rows * (#B.D - B.com.f)
variable (w Γ H E) in
def Bat.plan (B : Bat p π) (U : View p) : Plan Fq[X] × Bool := (program Γ H E B.size B.key (B.tape w) B.duty.kind).run U
theorem tape_low (x : ℕ) : (B.tape w x).natDegree ≤ B.com.f := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  unfold nth; split
  · exact B.com.natDegree_of_cut (cut_through ..)
  · simp
theorem tape_at (j : Party p) (x : ℕ) (U sd) : (B.tape w x).eval (B.com.point j) = Reshare.tape B.com B.D (B.proc w U sd j).points x := by
  simp only [Bat.tape, Reshare.tape, eval_finsetSum, eval_mul, eval_C]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  simp only [Bat.proc, if_pos hi]
  unfold nth; split
  · exact B.com.eval_poly ..
  · simp
theorem plan_snoc (U : View p) (e : Event p) : B.plan w Γ H E (U ++ [e]) =
    (((B.plan w Γ H E U).1.after e).1, (B.plan w Γ H E U).2 || ((B.plan w Γ H E U).1.after e).2) := Plan.run_snoc _ U e
theorem plan_append (U V : View p) : (B.plan w Γ H E (U ++ V)).1.map (eval 0) = (((B.plan w Γ H E U).1.map (eval 0)).run V).1 ∧
    (B.plan w Γ H E (U ++ V)).2 = ((B.plan w Γ H E U).2 || (((B.plan w Γ H E U).1.map (eval 0)).run V).2) := by
  rw [Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Plan.run_append _ U V), congrArg Prod.snd (Plan.run_append _ U V)⟩
variable (G : Γ.Good) {s : State p π}
include G in
theorem plan_low (ok : B.Ok w b) (U : View p) : (B.plan w Γ H E U).1.Low B.com.f :=
  (Reshare.program_low G H E _ _ _ _ ok.low tape_low).run U
include G in
theorem place_eq (j U sd) : place Γ H E (B.proc w U sd j) = ((B.plan w Γ H E U).1.map (eval (B.com.point j)), (B.plan w Γ H E U).2) := by
  show (program Γ H E _ (fun i => (B.key i).eval (B.com.point j)) (Reshare.tape B.com B.D (B.proc w U sd j).points) _).run U = _
  rw [show Reshare.tape B.com B.D (B.proc w U sd j).points = _ from (funext fun x => tape_at j x U sd).symm]
  exact Reshare.run_eval G H E ..
include G in
theorem place_is (j) {U d} (hd : (B.plan w Γ H E U).1 = d) (sd) :
    place Γ H E (B.proc w U sd j) = (d.map (eval (B.com.point j)), (B.plan w Γ H E U).2) := hd ▸ place_eq G j U sd

/-! ## One step of one member -/
/-- The batch signs. -/
def Bat.Signing (B : Bat p π) : Prop := ∃ name w n, B.duty.job = .sign name w n
/-- The marks that the batch can leave. Only a batch that signs counts attempts. -/
def Bat.marks (w : Scene p π) (B : Bat p π) : Set Mark := {x | ∃ V n, (n = 0 ∨ B.Signing) ∧ x = ⟨B.duty.job, B.sid w, V, n, B.duty.root,
  (B.duty.job matches .reshare ..) ∧ B.duty.fit ∧ ¬ B.duty.next.com.Fit⟩}
/-- Process `n` has become `y`, and the disk has grown by `W`. -/
structure Moved (T : Set Mark) (s : State p π) (n : ℕ) (y : Proc p π) (W : List (Held p π × Vec 5 Fq)) (s' : State p π) : Prop where
  procs : s'.procs = s.procs.set n y
  disk : s'.disk = s.disk ++ W
  seeds : s'.seeds = s.seeds
  old : s.first ⊆ s'.first
  new : ∀ x ∈ s'.first, x ∈ s.first ∨ x ∈ T
  approved : (∀ x ∈ T, x.count = 0) → s'.approved = s.approved
  kept : s.approved ⊆ s'.approved
theorem moved_set (T) (s : State p π) (n y) : Moved T s n y [] { s with procs := s.procs.set n y } :=
  ⟨rfl, by simp, rfl, fun _ h => h, fun _ h => .inl h, fun _ => rfl, fun _ h => h⟩
theorem moved_mark {T} (s : State p π) (n y) {x} (h : x ∈ T) : Moved T s n y [] { s with procs := s.procs.set n y, first := x :: s.first } :=
  ⟨rfl, by simp, rfl, List.subset_cons_self .., fun _ k => (List.mem_cons.1 k).elim (fun e => .inr (e ▸ h)) .inl, fun _ => rfl,
    fun _ h => h⟩
variable {n : ℕ} {j : Party p} {U : View p} {sd : Party p → List Digest}
theorem drive_at {mv : Move p π} {x : Proc p π} {a} (h : s.procs[n]? = some x) (hx : x.batch = some a) (hn : mv.proc = n)
    (hm : match mv with
      | .draw .. | .start .. | .receive .. | .deal .. | .status .. | .certify .. | .endorse .. | .approve .. => False | _ => True) :
    drive w.enc w.mat Γ H E w.z.public mv s = step w.enc w.mat Γ H E n x a mv s := by
  subst hn
  cases mv <;> first | exact hm.elim | (unfold drive; rw [h]; simp only [hx, Option.elim])
theorem proc_snoc (e) : B.proc w (U ++ [e]) sd j = { B.proc w U sd j with seen := some ⟨B.D, U ++ [e], w.hash (.next (B.view w U) e)⟩ } := by
  rw [← view_snoc]; rfl
/-- The tag of member `i` for member `j` on the statement `y`. -/
def Bat.tag (w : Scene p π) (B : Bat p π) (i j : Party p) (y : Digest) : Key :=
  w.g (.tag (w.g (.tagKey 0 (B.sid w) (B.no j) (B.no i))) (B.sid w) (B.no j) (B.no i) y)
/-- The tags that a member sends, and those that reach a member. -/
def Bat.tagsFrom (w : Scene p π) (B : Bat p π) (i : Party p) (y : Digest) : Tags p := fun j =>
  if j ∈ B.D ∧ j ≠ i then some (B.tag w i j y) else none
def Bat.tagsTo (w : Scene p π) (B : Bat p π) (j : Party p) (y : Party p → Digest) : Proofs p π := fun i =>
  if i ∈ B.D then (B.tagsFrom w i (y i) j).map .inl else none
theorem tags_sent (y) : Gives w b (tagsOn (B.proc w U sd j) (B.sid w) y) (B.tagsFrom w j y) := Gives.each fun l => by
  show Gives w b ((if _ then _ else _ : Option Key).elim _ _) (if _ then _ else _)
  split
  exacts [(gives_ask (.tagKey ..)).bind ((gives_ask (.tag ..)).map rfl), Gives.pure rfl]
theorem valid_all (h : B.Ok w b) (hj : j ∈ B.D) (y) :
    Gives w b (valid w.enc (B.proc w U sd j) ⟨B.sid w, B.M, ∅⟩ y (B.tagsTo w j y)) (B.D.erase j) := by
  refine (Gives.each (v := fun i => i ∈ B.D.erase j) fun i => ?_).map ?_
  · unfold Bat.tagsTo Bat.tagsFrom
    by_cases c : i ∈ B.D.erase j
    · rw [if_neg (by simp [h.dealers i (mem_erase.1 c).2]), if_pos (mem_erase.1 c).2, if_pos ⟨hj, (mem_erase.1 c).1.symm⟩, eq_true c]
      exact (gives_ask (.tagKey ..)).bind ((gives_ask (.tag ..)).map (eq_true rfl))
    · rw [eq_false c, show (if i ∈ B.D then _ else none) = none by by_cases d : i = j <;> simp_all, ite_self]; exact Gives.pure rfl
  · ext i; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; exact fun c => by simp [h.dealers i (mem_of_mem_erase c)]
variable (w Γ H E) in
/-- The statement on the view after `U`, and that on a vector there. -/
def Bat.echo (B : Bat p π) (U : View p) : Digest := w.hash (.statement (if (B.plan w Γ H E U).2 then 3 else 1) (B.sid w) (B.view w U) 0)
variable (w Γ H E) in
def Bat.shares (B : Bat p π) (U : View p) (v : List Fq) : Digest := w.hash (.statement
  (if (B.plan w Γ H E U).2 then 3 + opens (program Γ H E B.size (0 : Vec 5 Fq) 0 B.duty.kind) U else 2) (B.sid w) (B.view w U) (w.hash (.body v)))
include G in
theorem gives_sharing (v) : Gives w b (sharing (B.plan w Γ H E U).2 (opens ((B.proc w U sd j).plan Γ H E ⟨B.sid w, B.M, ∅⟩ ⟨B.D, U, B.view w U⟩) U)
    (B.sid w) (B.view w U) v) (B.shares w Γ H E U v) := by
  rw [Proc.plan, (shaped_of G p H E _ _ _ _ U).2]
  exact (gives_hash _).bind (gives_hash _)
section
variable (h : s.procs[n]? = some (B.proc w U sd j)) {l : Bool}
include h
theorem step_sums {v k} (hp : place Γ H E (B.proc w U sd j) = (.sum v k, l)) (o : List Fq) (ho : o.length = v.length) :
    Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.sums o]) sd j) [] r.2) (drive w.enc w.mat Γ H E w.z.public (.sums n o) s) := by
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  simp only [hp]
  show Ends w b _ (if _ then _ else _)
  rw [if_pos ho]
  exact Ends.map (Ends.map ((gives_hash _).imp fun _ _ _ e => e ▸ moved_set ..))
theorem step_coin {k} (hp : place Γ H E (B.proc w U sd j) = (.coin k, l)) :
    Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.coin (w.g (.coin (B.view w U)))]) sd j) [] r.2)
      (drive w.enc w.mat Γ H E w.z.public (.coin n) s) := by
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  simp only [hp]
  exact (gives_ask (.coin (B.view w U))).bind (Ends.map (Ends.map ((gives_hash _).imp fun _ _ _ e => e ▸ moved_set ..)))
theorem step_vouch {k} (hp : place Γ H E (B.proc w U sd j) = (.echo k, (B.plan w Γ H E U).2)) :
    Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w U (fun i => B.echo w Γ H E U :: sd i) j) [] r.2 ∧
      r.1.tags = B.tagsFrom w j (B.echo w Γ H E U)) (drive w.enc w.mat Γ H E w.z.public (.vouch n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  exact Gives.bind (a := B.echo w Γ H E U) (gives_hash _) (Ends.map ((tags_sent _).imp fun _ _ _ e => ⟨moved_set .., e⟩))
theorem step_pass (ok : B.Ok w b) (hj : j ∈ B.D) {k} (hp : place Γ H E (B.proc w U sd j) = (.echo k, (B.plan w Γ H E U).2))
    (hv : B.echo w Γ H E U ∈ sd j) : Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.echoed]) sd j) [] r.2)
      (drive w.enc w.mat Γ H E w.z.public (.pass n (B.tagsTo w j fun _ => B.echo w Γ H E U)) s) := by
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  simp only [hp]
  refine Gives.bind (a := B.echo w Γ H E U) (gives_hash _) ((valid_all ok hj _).bind ?_)
  rw [if_pos ⟨hv, ok.quorum.trans_eq (congrArg card (insert_erase hj).symm)⟩]
  exact Ends.map (Ends.map ((gives_hash _).imp fun _ _ _ e => e ▸ moved_set ..))
include G
theorem step_show {v note k} (hp : place Γ H E (B.proc w U sd j) = (.show v note k, (B.plan w Γ H E U).2))
    (hq : (B.plan w Γ H E U).2 → note = [] ∨ B.Signing) (v' : Party p → List Fq) (hv : v' j = v) :
    Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w U (fun i => B.shares w Γ H E U (v' i) :: sd i) j) [] r.2 ∧
      r.1.values = v ∧ r.1.tags = B.tagsFrom w j (B.shares w Γ H E U v)) (drive w.enc w.mat Γ H E w.z.public (.release n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  subst hv
  refine (gives_sharing G _).bind ((tags_sent _).bind (Ends.pure fun _ _ => ⟨?_, rfl, rfl⟩))
  dsimp only
  split
  · rename_i x; exact moved_mark _ _ _ ⟨_, _, (hq x.1).imp_left fun e => by rw [e]; rfl, rfl⟩
  · exact moved_set ..
theorem step_tell (hs : B.Signing) {v k} (hp : place Γ H E (B.proc w U sd j) = (.tell v k, (B.plan w Γ H E U).2)) (v' : Party p → List Fq)
    (hv : v' j = v) : Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.told]) (fun i => B.shares w Γ H E U (v' i) :: sd i) j) [] r.2 ∧
      r.1.values = v) (drive w.enc w.mat Γ H E w.z.public (.release n) s) := by
  obtain ⟨name, u, m, hk⟩ := hs
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  have hk' : (B.proc w U sd j).duty.job = .sign name u m := hk
  simp only [hp, hk']
  subst hv
  refine (gives_sharing G _).bind (((gives_hash _).map rfl).bind (Ends.pure fun _ _ => ⟨?_, rfl⟩))
  dsimp only; split
  exacts [moved_mark _ _ _ ⟨B.view w U, 0, .inl rfl, by simp only [hk]; rfl⟩, moved_set ..]
omit G in
/-- The caller approves a message. -/
theorem step_approve (hs : B.Signing) (m : Bytes) : Ends w b (fun r _ =>
      Moved (B.marks w) s n { B.proc w U sd j with approved := some (w.hash (.message m)) } [] r.2 ∧
      (j, B.duty.committee, (B.duty.key.1, B.duty.key.2.1), m) ∈ r.2.approved) (drive w.enc w.mat Γ H E w.z.public (.approve n m) s) := by
  obtain ⟨name, u, a, hk⟩ := id hs
  have hk' : (B.proc w U sd j).duty.job = .sign name u a := hk
  unfold drive
  simp only [Move.proc, h, hk']
  exact Ends.map ((gives_hash _).imp fun _ _ _ e => e ▸ ⟨⟨rfl, by simp, rfl, fun _ h => h, fun _ h => .inl h,
    fun z => absurd (z _ ⟨0, 1, .inr hs, rfl⟩) one_ne_zero, List.subset_cons_self ..⟩, List.mem_cons_self⟩)
omit h G in
/-- The member takes the message that its caller has approved. -/
theorem step_message {m k} (h : s.procs[n]? = some { B.proc w U sd j with approved := some (w.hash (.message m)) })
    (hp : place Γ H E (B.proc w U sd j) = (.ask k, l)) : Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.message m]) sd j) [] r.2)
      (drive w.enc w.mat Γ H E w.z.public (.message n m none) s) := by
  replace hp : place Γ H E { B.proc w U sd j with approved := some (w.hash (.message m)) } = (.ask k, l) := hp
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step
  simp only [hp]
  refine Gives.bind (a := True) (Gives.map (f := fun d => some (w.hash (.message m)) = some d) (gives_hash (.message m)) (eq_true rfl)) ?_
  beta_reduce
  rw [if_pos trivial]
  exact Ends.map (Ends.map ((gives_hash _).imp fun _ _ _ e => e ▸ moved_set ..))
omit h G in
/-- What a member stores when its program says so. -/
def Bat.stores (w : Scene p π) (B : Bat p π) (U : View p) (j : Party p) : Plan Fq → List (Held p π × Vec 5 Fq)
  | .store rho t s1 => let name := w.hash (.name (B.sid w) (B.view w U) (w.hash (.key rho t)))
    [(⟨j, name, rho, t, B.duty.who, B.duty.purpose, B.duty.committee, name, B.com.Fit⟩, s1)]
  | _ => []
theorem step_take (ok : B.Ok w b) (hj : j ∈ B.D) {v note k} (hp : place Γ H E (B.proc w U sd j) = (.show v note k, (B.plan w Γ H E U).2))
    (P : List (Poly p)) (hl : P.length = v.length) (hc : ∀ c ∈ P, B.com.cut c = c) (hs : B.shares w Γ H E U (P.map (B.com.at · j)) ∈ sd j) :
    Ends w b (fun r _ => Moved (B.marks w) s n (B.proc w (U ++ [.shown (P.map (· 0))]) sd j)
        (B.stores w (U ++ [.shown (P.map (· 0))]) j (k (P.map (· 0)))) r.2)
      (drive w.enc w.mat Γ H E w.z.public (.take n P (B.tagsTo w j fun i => B.shares w Γ H E U (P.map (B.com.at · i)))) s) := by
  rw [drive_at h rfl rfl trivial, proc_snoc]; unfold step Bat.stores
  simp only [hp, view_snoc]
  refine (Gives.each fun i => gives_sharing G _).bind ((valid_all ok hj _).bind ?_)
  rw [if_neg (not_not.2 ⟨hl, hc, hs, (ok.listed.ok.2.1.trans ok.quorum).trans_eq (congrArg card (insert_erase hj).symm)⟩)]
  refine ((gives_hash _).map rfl).bind ?_
  cases k (P.map (· 0))
  case store => exact (gives_hash _).bind ((gives_hash _).bind (Ends.pure fun _ _ => 
    ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ => rfl, fun _ h => h⟩))
  all_goals exact Ends.pure fun _ _ => moved_set ..
end

/-! ## All dealers take one step -/
def Bat.At (B : Bat p π) (a : Party p → Proc p π) (s : State p π) : Prop := ∀ j ∈ B.D, s.procs[B.num j]? = some (a j)
/-- After at most `n` moves in the batch, the dealers' processes are `a`. -/
structure Went (B : Bat p π) (n : ℕ) (c c' : Cfg w Γ H E) (a : Party p → Proc p π) : Prop where
  after : After n (B.marks w) c c'
  seeds : c'.s.seeds = c.s.seeds
  count : c'.s.procs.length = c.s.procs.length
  here : B.At a c'.s
theorem Went.trans {c₀ c₁ c₂ : Cfg w Γ H E} {n m a a'} (h : Went B n c₀ c₁ a) (h' : Went B m c₁ c₂ a') : Went B (n + m) c₀ c₂ a' :=
  ⟨h.after.trans h'.after, h'.seeds.trans h.seeds, h'.count.trans h.count, h'.here⟩
theorem group {a a' : Party p → Proc p π} (ha : ∀ j, (a j).party = j) (mv : Party p → Move p π)
    (W : Party p → List (Held p π × Vec 5 Fq)) (Q : Party p → Sent p π → State p π → Book p.N π → Prop)
    (hQ : ∀ j o k (c c' : Cfg w Γ H E), After k (B.marks w) c c' → Q j o c.s c.b → Q j o c'.s c'.b) {c₀ : Cfg w Γ H E} (h : B.At a c₀.s)
    (step : ∀ j ∈ B.D, ∀ k (c : Cfg w Γ H E), After k (B.marks w) c₀ c → c.s.seeds = c₀.s.seeds → c.s.procs[B.num j]? = some (a j) →
      Ends w c.b (fun r b => Moved (B.marks w) c.s (B.num j) (a' j) (W j) r.2 ∧ Q j r.1 r.2 b) (drive w.enc w.mat Γ H E w.z.public (mv j) c.s)) :
    ∃ c, Went B #B.D c₀ c a' ∧ c.s.disk = c₀.s.disk ++ B.D.toList.flatMap W ∧ ∀ j ∈ B.D, ∃ o, (mv j, o) ∈ c.log ∧ Q j o c.s c.b := by
  have ni {i j} (hi : i ∈ B.D) (hj : j ∈ B.D) (e : B.num i = B.num j) : i = j := by
    rw [← ha i, ← ha j, Option.some.inj ((h i hi).symm.trans (e ▸ h j hj))]
  suffices H' : ∀ L : List (Party p), L.Nodup → (∀ j ∈ L, j ∈ B.D) → ∃ c : Cfg w Γ H E, After L.length (B.marks w) c₀ c ∧
      c.s.seeds = c₀.s.seeds ∧ c.s.procs.length = c₀.s.procs.length ∧ (∀ j ∈ B.D, c.s.procs[B.num j]? = some (if j ∈ L then a' j else a j)) ∧
      c.s.disk = c₀.s.disk ++ L.flatMap W ∧ ∀ j ∈ L, ∃ o, (mv j, o) ∈ c.log ∧ Q j o c.s c.b by
    obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := H' B.D.toList (nodup_toList _) fun j hj => mem_toList.1 hj
    exact ⟨c, ⟨by simpa using h1, h2, h3, fun j hj => by simpa [hj] using h4 j hj⟩, h5, fun j hj => h6 j (mem_toList.2 hj)⟩
  intro L
  induction L using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨c₀, .refl _, rfl, rfl, fun j hj => h j hj, by simp, nofun⟩
  | append_singleton L j ih =>
    intro nd hL
    have hj := hL j (by simp)
    have nj : j ∉ L := fun x => (List.nodup_append.1 nd).2.2 j x j (by simp) rfl
    obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := ih (List.nodup_append.1 nd).1 fun i hi => hL i (by simp [hi])
    have e : c.s.procs[B.num j]? = some (a j) := by rw [h4 j hj, if_neg nj]
    obtain ⟨c', o, a1, lg, m, q⟩ := c.move (T := (B.marks w)) (mv j) (P := fun o s b => Moved (B.marks w) c.s (B.num j) (a' j) (W j) s ∧ Q j o s b)
      ((step j hj _ c h1 h2 e).imp fun r _ _ x => ⟨⟨x.1.disk ▸ List.prefix_append .., x.1.seeds ▸ List.prefix_refl _, x.1.old, x.1.new, x.1.approved, x.1.kept⟩, x⟩)
    refine ⟨c', by simpa using h1.trans a1, m.seeds.trans h2, by rw [m.procs, List.length_set, h3], fun i hi => ?_,
      by rw [m.disk, h5]; simp, fun i hi => ?_⟩
    · rw [m.procs]
      by_cases d : i = j
      · subst d; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]; simp
      · rw [List.getElem?_set_ne fun x => d (ni hj hi x).symm, h4 i hi]; simp [d]
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨o, x, y⟩ := h6 i hi; exact ⟨o, a1.logged x, hQ _ _ _ _ _ a1 y⟩
      · obtain rfl := List.mem_singleton.1 hi; exact ⟨o, lg, q⟩
/-- The same for steps that store nothing and whose replies are not read. -/
theorem group' {a a' : Party p → Proc p π} (ha : ∀ j, (a j).party = j) (mv : Party p → Move p π)
    {c₀ : Cfg w Γ H E} (h : B.At a c₀.s)
    (step : ∀ j ∈ B.D, ∀ k (c : Cfg w Γ H E), After k (B.marks w) c₀ c → c.s.procs[B.num j]? = some (a j) →
      Ends w c.b (fun r _ => Moved (B.marks w) c.s (B.num j) (a' j) [] r.2) (drive w.enc w.mat Γ H E w.z.public (mv j) c.s)) :
    ∃ c, Went B #B.D c₀ c a' ∧ c.s.disk = c₀.s.disk := by
  obtain ⟨c, h1, h2, -⟩ := group ha mv (fun _ => []) (fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) h
    fun j hj k c x _ e => (step j hj k c x e).imp fun _ _ _ y => ⟨y, trivial⟩
  exact ⟨c, h1, by rw [h2, Keyed.Witness.flat_nil, List.append_nil]⟩
end Gyre.Records.Typed.Witness
