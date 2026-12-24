import Gyre.Records.Witness.Deals
/-! # The steps of the dealers after their test -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Reshare (Committee program size)
open Gyre.Keyed (Key)
variable {p : Setup} {π : Primitives} {w : Scene p π} {b : Book p.N π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π}

/-! ## Places -/
/-- The extracted values, as polynomials in the point of the committee. -/
def Bat.tape (w : Scene p π) (B : Bat p π) (x : ℕ) : Fq[X] :=
  ∑ i ∈ B.D, C (B.job.com.point i ^ (x % (#B.D - B.job.com.f))) * nth (fun t => (w.poly B.sid i t).poly) (x / (#B.D - B.job.com.f))
variable (w Γ H E) in
def Bat.plan (B : Bat p π) (U : View p) : Plan Fq[X] × Bool :=
  (program Γ H E (size (B.job.task, B.M) B.D) B.key (B.tape w) B.job.task.kind).run U
/-- The dealers hold the shares of the batch's key. -/
structure Bat.Keyed (B : Bat p π) (s : State p π) : Prop where
  low : ∀ i, (B.key i).natDegree ≤ B.job.com.f
  none : B.job.name = none → B.key = 0
  some : ∀ n ∈ B.job.name, ∀ j ∈ B.D, s.stored j n = some fun i => (B.key i).eval (B.job.com.point j)
theorem Bat.Keyed.mono {c c' : Cfg w Γ H E} {n T} (k : B.Keyed c.s) (a : After n T c c') : B.Keyed c'.s :=
  ⟨k.low, k.none, fun n hn j hj => a.stored (k.some n hn j hj)⟩
theorem tape_low (x : ℕ) : (B.tape w x).natDegree ≤ B.job.com.f := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  unfold nth; split
  · exact B.job.com.natDegree_of_cut (through_cut ..)
  · simp
theorem tape_at (j : Party p) (x : ℕ) (U sd) :
    (B.tape w x).eval (B.job.com.point j) = Reshare.tape B.job.com B.D (B.proc w U sd j).points x := by
  simp only [Bat.tape, Reshare.tape, eval_finsetSum, eval_mul, eval_C]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  simp only [Bat.proc, if_pos hi]
  unfold nth; split
  · exact B.job.com.eval_poly ..
  · simp
theorem plan_snoc (U : View p) (e : Event p) : B.plan w Γ H E (U ++ [e]) =
    (((B.plan w Γ H E U).1.after e).1, (B.plan w Γ H E U).2 || ((B.plan w Γ H E U).1.after e).2) := Plan.run_snoc _ U e
theorem plan_append (U V : View p) : (B.plan w Γ H E (U ++ V)).1.map (eval 0) = (((B.plan w Γ H E U).1.map (eval 0)).run V).1 ∧
    (B.plan w Γ H E (U ++ V)).2 = ((B.plan w Γ H E U).2 || (((B.plan w Γ H E U).1.map (eval 0)).run V).2) := by
  rw [Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Plan.run_append _ U V), congrArg Prod.snd (Plan.run_append _ U V)⟩
variable (G : Γ.Good) {s : State p π}
include G in
theorem plan_low (k : B.Keyed s) (U : View p) : (B.plan w Γ H E U).1.Low B.job.com.f :=
  (Reshare.program_low G H E _ _ _ _ k.low tape_low).run U
include G in
theorem place_eq (k : B.Keyed s) {j} (hj : j ∈ B.D) (U sd) : place Γ H E s (B.proc w U sd j) =
    ((B.plan w Γ H E U).1.map (eval (B.job.com.point j)), (B.plan w Γ H E U).2) := by
  have hs : (B.job.name.bind (s.stored j)).getD 0 = fun i => (B.key i).eval (B.job.com.point j) := by
    cases e : B.job.name with
    | none => funext i; simp [k.none e]
    | some n => simp [k.some n e j hj]
  show (program Γ H E _ ((B.job.name.bind (s.stored j)).getD 0) (Reshare.tape B.job.com B.D (B.proc w U sd j).points) _).run U = _
  rw [hs, show Reshare.tape B.job.com B.D (B.proc w U sd j).points = _ from (funext fun x => tape_at j x U sd).symm]
  exact Reshare.run_eval G H E ..

/-! ## One step of one member -/
/-- Process `n` has become `y`, and the disk has grown by `W`. -/
structure Moved (T : Set (Job p π)) (s : State p π) (n : ℕ) (y : Proc p π) (W : List (Party p × Label p π × Vec 5 Fq)) (s' : State p π) :
    Prop where
  procs : s'.procs = s.procs.set n y
  disk : s'.disk = s.disk ++ W
  seeds : s'.seeds = s.seeds
  old : s.first ⊆ s'.first
  new : ∀ x ∈ s'.first, x ∈ s.first ∨ x.1.1 ∈ T
theorem moved_set (T) (s : State p π) (n y) : Moved T s n y [] { s with procs := s.procs.set n y } :=
  ⟨rfl, by simp, rfl, fun _ h => h, fun _ h => .inl h⟩
theorem moved_mark (s : State p π) (n y V k) : Moved {B.job} s n y [] { s with procs := s.procs.set n y, first := (B.sid, V, k) :: s.first } :=
  ⟨rfl, by simp, rfl, List.subset_cons_self .., fun _ h => (List.mem_cons.1 h).elim (fun e => .inr (e ▸ rfl)) .inl⟩
variable {n : ℕ} {j : Party p} {U : View p} {sd : Party p → List (Claim p π)}
theorem drive_at {mv : Move p π} {x : Proc p π} (h : s.procs[n]? = some x) (hx : x.members = some (B.M, fun _ => w.spare.1)) (hn : mv.proc = n)
    (hm : match mv with | .enrol .. | .draw .. | .start .. | .receive .. | .deal .. | .status .. => False | _ => True) :
    drive w.enc Γ H E mv s = step w.enc Γ H E n x (x.job, B.M) (fun _ => w.spare.1) mv s := by
  subst hn
  cases mv <;> first | exact hm.elim | (unfold drive; rw [h]; simp only [hx, Option.elim])
theorem tags_end (x : Proc p π) (sid y) : ∃ τ, Gives w b (tagsOn x sid y) τ :=
  ⟨_, Gives.each (v := fun l => (x.keys l).map fun k => w.g (.tag (w.g (.tagKey k sid l x.party)) sid l x.party y)) fun l => by
    cases x.keys l with
    | none => exact Gives.pure rfl
    | some k => exact (gives_ask _).bind ((gives_ask _).map rfl)⟩
/-- The tags of the other dealers for member `j`. -/
def Bat.tags (w : Scene p π) (B : Bat p π) (j : Party p) (y : Party p → Claim p π) : Proofs p π := fun i =>
  if i ∈ B.D.erase j then some (.inl (w.g (.tag (w.g (.tagKey 0 B.sid j i)) B.sid j i (y i)))) else none
theorem valid_all (h : B.Ok w b) (y) : Gives w b (valid w.enc (B.proc w U sd j) B.sid y (B.tags w j y)) (B.D.erase j) := by
  refine (Gives.each (v := fun i => i ∈ B.D.erase j) fun i => ?_).map ?_
  · unfold Bat.tags
    by_cases c : i ∈ B.D.erase j
    · rw [if_pos c, eq_true c]; exact (gives_ask _).bind ((gives_ask _).map (eq_true rfl))
    · rw [if_neg c, eq_false c]; exact Gives.pure rfl
  · ext i; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; exact fun c => h.dealers i (mem_of_mem_erase c)
section
variable (h : s.procs[n]? = some (B.proc w U sd j))
include h
theorem step_sums {v k l} (hp : place Γ H E s (B.proc w U sd j) = (.sum v k, l)) (o : List Fq) (ho : o.length = v.length) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.sums o]) sd j) [] r.2) (drive w.enc Γ H E (.sums n o) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  exact Ends.pure fun _ _ => (if_pos ho).symm ▸ moved_set ..
theorem step_coin {k l} (hp : place Γ H E s (B.proc w U sd j) = (.coin k, l)) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.coin (w.g (.coin B.sid ⟨B.D, B.heads w, U⟩))]) sd j) [] r.2)
      (drive w.enc Γ H E (.coin n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  refine Ends.map ((gives_ask (.coin B.sid ⟨B.D, B.heads w, U⟩)).imp fun _ _ _ e => ?_)
  subst e; exact moved_set ..
theorem step_message {k l} (hp : place Γ H E s (B.proc w U sd j) = (.ask k, l)) (m : Bytes) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.message m]) sd j) [] r.2) (drive w.enc Γ H E (.message n m) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  exact Ends.pure fun _ _ => moved_set ..
theorem step_vouch {k l} (hp : place Γ H E s (B.proc w U sd j) = (.echo k, l)) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w U (fun i => .vouch ⟨B.D, B.heads w, U⟩ :: sd i) j) [] r.2)
      (drive w.enc Γ H E (.vouch n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  obtain ⟨τ, e⟩ := tags_end (w := w) (b := b) (B.proc w U sd j) B.sid (.vouch ⟨B.D, B.heads w, U⟩)
  exact Ends.map (e.imp fun _ _ _ _ => moved_set ..)
theorem step_pass (ok : B.Ok w b) (hj : j ∈ B.D) {k l} (hp : place Γ H E s (B.proc w U sd j) = (.echo k, l))
    (hv : .vouch ⟨B.D, B.heads w, U⟩ ∈ sd j) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.echoed]) sd j) [] r.2)
      (drive w.enc Γ H E (.pass n (B.tags w j fun _ => .vouch ⟨B.D, B.heads w, U⟩)) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  refine Ends.map ((valid_all ok _).imp fun A _ _ e => ?_)
  subst e
  dsimp only
  rw [if_pos ⟨hv, ok.quorum.trans_eq (congrArg card (insert_erase hj).symm)⟩]
  exact moved_set ..
theorem step_show {v note k l} (hp : place Γ H E s (B.proc w U sd j) = (.show v note k, l)) (v' : Party p → List Fq) (hv : v' j = v) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w U (fun i => .shares ⟨B.D, B.heads w, U⟩ (v' i) :: sd i) j) [] r.2 ∧ r.1.values = v)
      (drive w.enc Γ H E (.release n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  subst hv
  obtain ⟨τ, e⟩ := tags_end (w := w) (b := b) (B.proc w U sd j) B.sid (.shares ⟨B.D, B.heads w, U⟩ (v' j))
  refine e.bind (Ends.pure fun _ _ => ⟨?_, rfl⟩)
  dsimp only
  split
  exacts [moved_mark .., moved_set ..]
theorem step_tell {v k l} (hp : place Γ H E s (B.proc w U sd j) = (.tell v k, l)) (v' : Party p → List Fq) (hv : v' j = v)
    (hk : ∀ old R r, B.job ≠ .reshare old R r) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.told]) (fun i => .shares ⟨B.D, B.heads w, U⟩ (v' i) :: sd i) j) [] r.2 ∧
      r.1.values = v) (drive w.enc Γ H E (.release n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  subst hv
  show Ends w b _ (match B.job with | .reshare _ R _ => _ | _ => _)
  split
  · exact (hk _ _ _ ‹_›).elim
  refine (Gives.pure rfl).bind (Ends.pure fun _ _ => ⟨?_, rfl⟩)
  dsimp only
  split
  exacts [moved_mark .., moved_set ..]
/-- What a member stores when its program says so. -/
def Bat.stores (w : Scene p π) (B : Bat p π) (U : View p) (j : Party p) : Plan Fq → List (Party p × Label p π × Vec 5 Fq)
  | .store rho t s1 => [(j, .born B.job.record B.job.rows.unpair.1 B.M ⟨B.D, B.heads w, U⟩ rho t, s1)]
  | _ => []
theorem step_take (ok : B.Ok w b) (hj : j ∈ B.D) {v note k l} (hp : place Γ H E s (B.proc w U sd j) = (.show v note k, l))
    (P : List (Poly p)) (hl : P.length = v.length) (hc : ∀ c ∈ P, B.job.com.cut c = c)
    (hs : .shares ⟨B.D, B.heads w, U⟩ (P.map (B.job.com.at · j)) ∈ sd j) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w (U ++ [.shown (P.map (· 0))]) sd j)
        (B.stores w (U ++ [.shown (P.map (· 0))]) j (k (P.map (· 0)))) r.2)
      (drive w.enc Γ H E (.take n P (B.tags w j fun i => .shares ⟨B.D, B.heads w, U⟩ (P.map (B.job.com.at · i)))) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  refine (valid_all ok _).bind (Ends.pure fun _ _ => ?_)
  dsimp only
  rw [if_pos ⟨hl, hc, hs, (ok.listed.ok.2.1.trans ok.quorum).trans_eq (congrArg card (insert_erase hj).symm)⟩]
  cases k (P.map (· 0))
  case store => exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h⟩
  all_goals exact moved_set ..
end

/-! ## All dealers take one step -/
/-- The number of a member's process. -/
def Bat.num (B : Bat p π) (j : Party p) : ℕ := (B.M j).getD 0
def Bat.At (B : Bat p π) (a : Party p → Proc p π) (s : State p π) : Prop := ∀ j ∈ B.D, s.procs[B.num j]? = some (a j)
/-- After at most `n` moves in the batch, the dealers' processes are `a`. -/
structure Went (B : Bat p π) (n : ℕ) (c c' : Cfg w Γ H E) (a : Party p → Proc p π) : Prop where
  after : After n {B.job} c c'
  seeds : c'.s.seeds = c.s.seeds
  count : c'.s.procs.length = c.s.procs.length
  here : B.At a c'.s
theorem Went.trans {c₀ c₁ c₂ : Cfg w Γ H E} {n m a a'} (h : Went B n c₀ c₁ a) (h' : Went B m c₁ c₂ a') : Went B (n + m) c₀ c₂ a' :=
  ⟨h.after.trans h'.after, h'.seeds.trans h.seeds, h'.count.trans h.count, h'.here⟩
theorem group {a a' : Party p → Proc p π} (ha : ∀ j, (a j).party = j) (mv : Party p → Move p π) (hm : ∀ j i vk, mv j ≠ .enrol i vk)
    (W : Party p → List (Party p × Label p π × Vec 5 Fq)) (Q : Party p → Sent p π → State p π → Book p.N π → Prop)
    (hQ : ∀ j o k (c c' : Cfg w Γ H E), After k {B.job} c c' → Q j o c.s c.b → Q j o c'.s c'.b) {c₀ : Cfg w Γ H E} (h : B.At a c₀.s)
    (step : ∀ j ∈ B.D, ∀ k (c : Cfg w Γ H E), After k {B.job} c₀ c → c.s.seeds = c₀.s.seeds → c.s.procs[B.num j]? = some (a j) →
      Ends w c.b (fun r b => Moved {B.job} c.s (B.num j) (a' j) (W j) r.2 ∧ Q j r.1 r.2 b) (drive w.enc Γ H E (mv j) c.s)) :
    ∃ c, Went B #B.D c₀ c a' ∧ c.s.disk = c₀.s.disk ++ B.D.toList.flatMap W ∧ ∀ j ∈ B.D, ∃ o, (mv j, o) ∈ c.log ∧ Q j o c.s c.b := by
  have ni {i j} (hi : i ∈ B.D) (hj : j ∈ B.D) (e : B.num i = B.num j) : i = j := by
    rw [← ha i, ← ha j, Option.some.inj ((h i hi).symm.trans (e ▸ h j hj))]
  suffices H' : ∀ L : List (Party p), L.Nodup → (∀ j ∈ L, j ∈ B.D) → ∃ c : Cfg w Γ H E, After L.length {B.job} c₀ c ∧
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
    obtain ⟨c', o, a1, lg, m, q⟩ := c.move (T := {B.job}) (mv j) (hm j) (P := fun o s b => Moved {B.job} c.s (B.num j) (a' j) (W j) s ∧ Q j o s b)
      ((step j hj _ c h1 h2 e).imp fun r _ _ x => ⟨⟨x.1.disk ▸ List.prefix_append .., x.1.seeds ▸ List.prefix_refl _, x.1.old, x.1.new⟩, x⟩)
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
theorem group' {a a' : Party p → Proc p π} (ha : ∀ j, (a j).party = j) (mv : Party p → Move p π) (hm : ∀ j i vk, mv j ≠ .enrol i vk)
    {c₀ : Cfg w Γ H E} (h : B.At a c₀.s)
    (step : ∀ j ∈ B.D, ∀ k (c : Cfg w Γ H E), After k {B.job} c₀ c → c.s.procs[B.num j]? = some (a j) →
      Ends w c.b (fun r _ => Moved {B.job} c.s (B.num j) (a' j) [] r.2) (drive w.enc Γ H E (mv j) c.s)) :
    ∃ c, Went B #B.D c₀ c a' ∧ c.s.disk = c₀.s.disk := by
  obtain ⟨c, h1, h2, -⟩ := group ha mv hm (fun _ => []) (fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) h
    fun j hj k c x _ e => (step j hj k c x e).imp fun _ _ _ y => ⟨y, trivial⟩
  exact ⟨c, h1, by rw [h2, Keyed.Witness.flat_nil, List.append_nil]⟩
end Gyre.Records.Witness
