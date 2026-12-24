import Graupel.Flat.Proof.Floods.Serve
import Graupel.Proof.Gauss.Core.ManyLateBase
import Graupel.Proof.Smudging
import Graupel.Proof.UpFitSum
/-! # Flat Graupel: the sums as requests to the smudging box, at a fixed table of the oracles -/
noncomputable section
namespace Graupel.Flat.Asks
open Classical Finset Function Common
open Graupel.Flat.Sums (Tries Stage Ready Reads draw block lead steerAt filled skipped matricesAt)
open Graupel.Lock (each_pmf_map unif_each)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Yields forgesOf)
open Graupel.Proof.Up (Fix Part beside host_on first_on fin_on val_call val_yields fix_comp avg_under first_under)
open Graupel.Proof.Up.Sums (sum_update)
open scoped ENNReal
variable {Y : Type} {E : Evaluator} {T : ℕ} {C : Finset Party}

/-! ## One request -/
section
variable {d : Dealt} {S : Finset Party} {m : Masked} {v : Party → RQ → Fin m.size → ZQ} {r : Fin m.size → ℝ}
  {b : E.Block} {k : Fin 7}
theorem sum_honest {β : Type} [AddCommMonoid β] (f : Party → β) : ∑ a, f (honest C S a) = ∑ j ∈ S \ C, f j := by
  rw [← sum_coe_sort (S \ C)]; exact ((S \ C).orderIsoOfFin rfl).toEquiv.sum_comp fun j => f j
theorem modulus_pos (m : Masked) : (0 : ℝ) < m.modulus := by cases m <;> norm_num [Masked.modulus, q]
theorem cut_aims (o i) (k : NoiseDraw) {n : ℕ} (hn : (n : ℝ) ≠ 0) (x : ZQ) : EqModOne x ((cut E o i k n x).1.1 / n) :=
  (Proof.Up.aims_val x).shift (E.centre_near o i k.bits n x).choose (by
    rw [Proof.Up.q6]; exact mul_div_cancel_left₀ _ hn)
theorem flood_centred (f : Fit C d S m v r) : Centred E C d S m v r b k (flood E C d S m v r b k).centre := by
  have : ∃ c, Centred E C d S m v r b k c := by
    obtain ⟨e, he, a⟩ := f
    have m0 := (modulus_pos m).ne'
    refine ⟨fun i => ∑ a, (inputs E C d S m v b k i a).1.1 - m.modulus * e i, by simpa only [sub_sub_cancel] using he, fun i => ?_⟩
    have := (EqModOne.sum univ fun n _ => cut_aims (E := E) (d.origin C b k S (honest C S n)) i (draw m i) m0
      (v (honest C S n) (d.share C (honest C S n)) i)).add (Proof.Up.aims_val (missing C d S m v i))
    rw [sum_honest fun j => v j (d.share C j) i] at this
    obtain ⟨z, hz⟩ := this.differ (a i)
    refine ⟨z, ?_⟩
    rw [← sum_div, ← eq_sub_iff_add_eq, div_eq_iff m0] at hz
    unfold inputs; linarith
  simp only [flood, dif_pos this]; exact this.choose_spec
theorem honest_pos (few : #C < T) (t : T ≤ #S) : 1 ≤ #(S \ C) :=
  card_pos.2 (sdiff_nonempty.2 fun e => absurd (few.trans_le t) (not_lt.2 (card_le_card e)))
theorem flood_fits (few : #C < T) (t : T ≤ #S) (f : Fit C d S m v r) : (flood E C d S m v r b k).Fits :=
  ⟨honest_pos few t, (card_le_univ _).trans (Fintype.card_fin _).le, (flood_centred f).1⟩
theorem noise_draw (m : Masked) (i : ℕ) : (m.noise i).draw = draw m i := by
  cases m <;> simp only [Masked.noise, draw] <;> first | rfl | (split_ifs <;> rfl)
/-- The real answer to a request sums the honest signers' noisy values on fresh bytes. -/
theorem real_law (G : (Fin m.size → ℤ) → ℝ≥0∞) : avg (flood E C d S m v r b k).real (fun y => G fun i => (y i).2) =
    avg (each _ fun _ => unif (Fin m.size → NoiseBytes)) fun u =>
      G (∑ a, noisy E (d.origin C b k S (honest C S a)) m (v (honest C S a) (d.share C (honest C S a))) (u a)) := by
  have e (i : Fin m.size) : (draw m i).noise = (unif NoiseBytes).map (m.noise i).value :=
    noise_draw m i ▸ (m.noise i).draw_eq.2.symm
  have bits (i : Fin m.size) : (m.noise i).bits = (draw m i).bits := noise_draw m i ▸ (m.noise i).draw_eq.1
  simp only [Flood.real, flood, shownSum, tableSampler, roundedDraw, e, each_pmf_map, PMF.map_comp, Hyb.avg_map, unif_each]
  refine (Proof.Hops.Core.Late.mean_each_swap ..).trans (congrArg _ (funext fun u => congrArg G (funext fun i => ?_)))
  rw [Finset.sum_apply]
  refine sum_congr (s₁ := (univ : Finset (Fin #(S \ C)))) rfl fun a _ => ?_
  simp only [noisy]; rw [bits]; rfl
end

/-! ## Counts of requests -/
/-- The requests that an attempt may still send. -/
def owes : Masked → Stage Y → ℕ
  | .key, .fixed _ | .value, .fixed _ | .lock, .fixed _ | .response, .fixed _ | .value, .opened .. | .lock, .opened ..
  | .response, .opened .. | .lock, .told .. | .response, .told .. => 1
  | _, _ => 0
def more (c : Masked → ℕ) (m : Masked) : Masked → ℕ := update c m (c m + 1)
def Live (Ok : Sums.Kept Y → Prop) (τ : Name) : Stage Y → Prop
  | .fixed h | .opened h .. => h.x.τ = τ ∧ Ok h
  | .told h _ r o => (h.x.τ = τ ∧ Ok h) ∧ r.Formed ∧ GoodChallenge o.2
  | _ => True
/-- Each open attempt meets Ok, and the requests sent and owed stay within the number of attempts. -/
structure Tidy (K : Caps) (Ok : Sums.Kept Y → Prop) (t : Tries Y) (c : Masked → ℕ) : Prop where
  kept : ∀ τ, Live Ok τ (t.stage τ)
  cap : t.used.length ≤ K.tries
  count : ∀ m, c m + ∑ τ, owes m (t.stage τ) ≤ t.used.length
section
variable {K : Caps} {Ok : Sums.Kept Y → Prop} {t : Tries Y} {c c' : Masked → ℕ} {τ : Name} {h : Sums.Kept Y} {μ : Bytes} {W : Rounded}
  {r : Report} {o : Pick} (s : Tidy K Ok t c)
theorem Tidy.start : Tidy K Ok (Tries.start : Tries Y) 0 :=
  ⟨fun _ => trivial, Nat.zero_le _, fun m => by cases m <;> simp [Tries.start, owes]⟩
include s
theorem Tidy.grown (g x u) : Tidy K Ok (t.grown g x u) c := ⟨s.kept, s.cap, s.count⟩
theorem Tidy.fixed (e : t.stage τ = .fixed h) : h.x.τ = τ ∧ Ok h := by have := s.kept τ; rwa [e] at this
theorem Tidy.opened (e : t.stage τ = .opened h μ W) : h.x.τ = τ ∧ Ok h := by have := s.kept τ; rwa [e] at this
theorem Tidy.told (e : t.stage τ = .told h μ r o) : (h.x.τ = τ ∧ Ok h) ∧ r.Formed ∧ GoodChallenge o.2 := by
  have := s.kept τ; rwa [e] at this
theorem Tidy.live {v : Stage Y} (l : Live Ok τ v) (a) : Live Ok a (update t.stage τ v a) := by
  by_cases n : a = τ
  · subst n; rwa [update_self]
  · rw [update_of_ne n]; exact s.kept a
theorem Tidy.after {table x b} (a : Ready E K T C table x t b) {y : Y} (ok : Ok ⟨x, b.1, b.2, y⟩) :
    c .w < K.tries ∧ Tidy K Ok (t.after x b y) (more c .w) := by
  obtain ⟨-, new, -, room, -⟩ := a
  refine ⟨by have := s.count .w; omega, s.live ⟨rfl, ok⟩, room, fun m => ?_⟩
  have a := s.count m
  have u := sum_update (owes m) t.stage x.τ (.fixed ⟨x, b.1, b.2, y⟩)
  have : more c .w m + owes m (.fixed ⟨x, b.1, b.2, y⟩) ≤ c m + owes m (.new : Stage Y) + 1 := by cases m <;> simp [owes, more]
  simp only [Tries.after, Tries.put, List.length_cons]
  rw [new] at u
  omega
theorem Tidy.put {v : Stage Y} (l : Live Ok τ v) (e : ∀ m, c' m + owes m v ≤ c m + owes m (t.stage τ)) :
    (∀ m, c' m ≤ K.tries) ∧ Tidy K Ok (t.put τ v) c' := by
  have all (m) : c' m + ∑ i, owes m (update t.stage τ v i) ≤ t.used.length := by
    have := s.count m; have := sum_update (owes m) t.stage τ v; have := e m; omega
  exact ⟨fun m => by have := all m; have := s.cap; omega, s.live l, s.cap, all⟩
theorem Tidy.opens (e : t.stage τ = .fixed h) : c .key < K.tries ∧ Tidy K Ok (t.put τ (.opened h μ W)) (more c .key) := by
  obtain ⟨a, b⟩ := s.put (v := .opened h μ W) (c' := more c .key) (s.fixed e) fun m => by cases m <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .key, b⟩
theorem Tidy.tells (e : t.stage τ = .opened h μ W) (f : r.Formed) (good : GoodChallenge o.2) :
    c .value < K.tries ∧ Tidy K Ok (t.put τ (.told h μ r o)) (more c .value) := by
  obtain ⟨a, b⟩ := s.put (v := .told h μ r o) (c' := more c .value) ⟨s.opened e, f, good⟩ fun m => by
    cases m <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .value, b⟩
omit s in
/-- The counts after the last request. -/
def last (c : Masked → ℕ) (agreed : Prop) : Masked → ℕ := more (if agreed then more c .lock else c) .response
theorem Tidy.closes (e : t.stage τ = .opened h μ W ∨ t.stage τ = .told h μ r o) (m : Mark) (agreed : Prop) :
    (c .lock < K.tries ∧ c .response < K.tries) ∧ Tidy K Ok (t.shut τ m agreed) (last c agreed) := by
  obtain ⟨a, b⟩ := s.put (τ := τ) (v := .over) (c' := more (more c .lock) .response) trivial fun m => by
    rcases e with e | e <;> cases m <;> simp [e, owes, more]
  refine ⟨⟨by simpa [more] using a .lock, by simpa [more] using a .response⟩, b.kept, b.cap, fun k => le_trans ?_ (b.count k)⟩
  refine add_le_add ?_ le_rfl
  unfold last; split_ifs
  · exact le_rfl
  · cases k <;> simp [more]
end

/-! ## The box at a fixed table -/
abbrev Over := Prog ((Top ⊕ Flood) ⊕ Empty) (Two (FloodReply Top.Ans) Nothing)
def up (z : Top) : Over z.Ans := call (Sum.inl (Sum.inl z))
variable (E C) in
def sought (d : Dealt) (x : Sums.Fix) (b : E.Block) (m : Masked) (_ : Context) (v : Party → RQ → Fin m.size → ZQ)
    (r : Fin m.size → ℝ) : Over (Fin m.size → ℤ) :=
  (fun (y : Option (flood E C d x.signers m v r b x.k).Value) i => y.elim 0 fun y => (y i).2) <$>
    call (Sum.inl (Sum.inr (flood E C d x.signers m v r b x.k)))
variable (E C) in
/-- The code of the layer asks. -/
def asking (d : Dealt) := summing E C d up (sought E C d)
variable (g : (z : Top) → z.Ans) (law : (x : Flood) → PMF x.Value)
def flooding : (y : (Top ⊕ Flood) ⊕ Empty) → (Masked → ℕ) → PMF (Two (FloodReply Top.Ans) Nothing y × (Masked → ℕ)) :=
  beside (V := Nothing) (fun e => e.elim) ((floods Top.dist law).fix g).host
theorem reads_up : Reads g (flooding g law) up := fun _ _ => (congrArg (PMF.bind · _) (host_on ..)).trans (PMF.pure_bind ..)
theorem val_asked (y : Flood) {c : Masked → ℕ} (f : y.Fits) (l : c y.m < 2 ^ 60) (fin) :
    Hop.val (flooding g law) fin (call (Sum.inl (Sum.inr y))) c = avg (law y) fun v => fin (some v) (more c y.m) := by
  refine (val_call (flooding g law) (Sum.inl (Sum.inr y)) _ c).trans ?_
  refine (congrArg (avg · _) (host_on Top.dist _ _ _ g (Sum.inr y) c)).trans ?_
  refine (congrArg (fun p => avg (fixed g p) _) (if_pos ⟨f, l⟩)).trans ?_
  refine (congrArg (avg · _) (Hop.fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_)
  exact congrArg (avg · _) (PMF.bind_pure _)
variable (E C) in
/-- The sums in the answer of the box. -/
def answer (d : Dealt) (x : Sums.Fix) (b : E.Block) (m : Masked) (v : Party → RQ → Fin m.size → ZQ) (r : Fin m.size → ℝ) :
    PMF (Fin m.size → ℤ) := (law (flood E C d x.signers m v r b x.k)).map fun y i => (y i).2
theorem val_sought {d x b m k v r} {c : Masked → ℕ} (few : #C < T) (t : T ≤ #x.signers) (f : Fit C d x.signers m v r)
    (l : c m < 2 ^ 60) (fin) : Hop.val (flooding g law) fin (sought E C d x b m k v r) c =
      avg (answer E C law d x b m v r) fun y => fin y (more c m) :=
  (val_map ..).trans ((val_asked g law _ (flood_fits few t f) l _).trans (Hyb.avg_map _ _ fun y => fin y (more c m)).symm)

/-! ## The five sums of an attempt -/
variable (E T C) in
def Passed (table : Table) (h : Sums.Kept Y) : Prop := T ≤ #h.x.signers ∧ E.passes (block E C table h.x h.α)
variable (E) in
/-- The keys are sound, and the table is the dealer's. -/
def Trusted (d : Dealt) : Prop := Sound E d.κ ∧ d.table.toTable = d.κ.table
section
variable (E C) (d : Dealt) (x : Sums.Fix) (α : Streams)
abbrev wValues := nonceValues E d.table (block E C d.table x α) x.k x.signers
abbrev kValues := keyValues E (block E C d.table x α) x.k x.signers
abbrev vValues (c : Challenge) (j : Party) (s : RQ) :=
  valueValues x.signers j s (E.value (lead C x.signers) d.table.toTable (block E C d.table x α) x.k c)
abbrev lValues (B : (Fin 4 → LockMatrix) × LastStream) (c : Challenge) (r : Report) (v' : Fin P4) (j : Party) (s : RQ) :=
  lockValues E (block E C d.table x α) x.k x.signers j s B.1 B.2
    (E.products d.table (block E C d.table x α) x.k (lead C x.signers) c r v')
abbrev zValues (c : Challenge) (j : Party) (s : RQ) := responseValues E d.table (block E C d.table x α) x.k x.signers j s c
end
/-- The reply to the last request, for the sums f and z. -/
def lastReply (h : Sums.Kept (Vec 5 Fq)) (f : Fin 1408 → ℤ) (z : Vec 5 ℤ) : LockShare × ResponseShare :=
  (fun π => if π.val < lockLength #h.x.signers then (f π : ZMod (2 ^ 11)) else 0, fun i => (2 ^ 8 * (h.y i).val : ℕ) + z i)
omit law in
/-- The last request under any host: the matrices, the sum of the locks if it was agreed, and the sum for z. -/
theorem val_closed {Q σ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {up} (rd : Reads g H up) (d : Dealt) (total)
    (h : Sums.Kept (Vec 5 Fq)) (m : Mark) (agreed : Prop) (fin s) : let B := matricesAt g h.x.τ h.id m.pick.1 m.report m.value
    Hop.val H fin ((summing E C d up total).closed h m agreed) s = Hop.val H (fun f s => Hop.val H
      (fun z s => fin (lastReply h f z) s) (total h.x (block E C d.table h.x h.α) .response m.response (zValues E C d h.x h.α m.pick.2)
        (d.plainZ h.α h.x.k m.pick.2)) s)
      (if agreed then total h.x (block E C d.table h.x h.α) .lock m.lock (lValues E C d h.x h.α B m.pick.2 m.report m.value)
        (d.plainLock h.α h.x.k #h.x.signers B m.pick.2 m.report m.value) else pure 0) s := by
  refine (Sums.yields_matrices (rd.yields _ _) _ _ _ _ _ _).trans ?_
  by_cases a : agreed
  · rw [if_pos a, if_pos a]; refine (val_bind ..).trans ?_
    exact congrArg (Hop.val H · _ s) (funext₂ fun _ _ => val_map ..)
  · rw [if_neg a, if_neg a]; refine (val_bind ..).trans ?_
    exact congrArg (Hop.val H · _ s) (funext₂ fun _ _ => val_map ..)
variable {d : Dealt} (fit : Fitted) (few : #C < T) (ok : Trusted E d)
include fit few ok
theorem fits {h : Sums.Kept Y} (p : Passed E T C d.table h) : let S := h.x.signers
    Fit C d S .w (wValues E C d h.x h.α) (d.plainW h.α h.x.k) ∧ Fit C d S .key (kValues E C d h.x h.α) (d.plainKey h.α h.x.k) ∧
    ∀ c, GoodChallenge c → Fit C d S .value (vValues E C d h.x h.α c) (d.plainValue h.α h.x.k c) ∧
      Fit C d S .response (zValues E C d h.x h.α c) (d.plainZ h.α h.x.k c) ∧
      ∀ B (r : Report) v', r.Formed → Fit C d S .lock (lValues E C d h.x h.α B c r v') (d.plainLock h.α h.x.k #S B c r v') :=
  fit E T C d _ h.α h.x.k _ few p.1 ok.1 ok.2 p.2
variable {K : Caps} (cap : K.tries ≤ 2 ^ 60) {t : Tries (Vec 5 Fq)} {c : Masked → ℕ} (s : Tidy K (Passed E T C d.table) t c)
  {τ : Name} {h : Sums.Kept (Vec 5 Fq)} {μ : Bytes} {W : Rounded} {r : Report} {o : Pick}
omit fit few ok in
theorem passed {table x b} {t : Tries Y} {Y' : Type} (a : Ready E K T C table x t b) (y : Y') :
    Passed E T C table ⟨x, b.1, b.2, y⟩ := a.2.2.2.2
theorem asks_closed {m : Mark} (agreed : Prop) (p : Passed E T C d.table h) (f : m.report.Formed) (good : GoodChallenge m.pick.2)
    (l : c .lock < 2 ^ 60 ∧ c .response < 2 ^ 60) (fin) : let B := matricesAt g h.x.τ h.id m.pick.1 m.report m.value
    Hop.val (flooding g law) fin ((asking E C d).closed h m agreed) c =
      avg (if agreed then answer E C law d h.x (block E C d.table h.x h.α) .lock (lValues E C d h.x h.α B m.pick.2 m.report m.value)
        (d.plainLock h.α h.x.k #h.x.signers B m.pick.2 m.report m.value) else .pure 0) fun f =>
      avg (answer E C law d h.x (block E C d.table h.x h.α) .response (zValues E C d h.x h.α m.pick.2)
        (d.plainZ h.α h.x.k m.pick.2)) fun z =>
        fin (lastReply h f z) (last c agreed) := by
  obtain ⟨-, fz, fl⟩ := (fits fit few ok p).2.2 _ good
  refine (val_closed g (reads_up g law) ..).trans ?_
  unfold last
  split_ifs with a
  · exact (val_sought g law few p.1 (fl _ _ _ f) l.1 _).trans (congrArg _ (funext fun f =>
      val_sought g law few p.1 fz (by simpa [more] using l.2) _))
  · rw [avg_pure]; exact (val_pure ..).trans (val_sought g law few p.1 fz l.2 _)
include cap s
theorem asks_fix {x b} (a : Ready E K T C d.table x t b) (fin) :
    Hop.val (flooding g law) fin ((asking E C d).serve E K T C d.table (.fix x) t) c =
      avg (answer E C law d x (block E C d.table x b.2) .w (wValues E C d x b.2) (d.plainW b.2 x.k)) fun y =>
        fin (some (Common.image d.table.A (halved y)), t.after x b (modq (halved y).1)) (more c .w) :=
  (Sums.val_fix c a fin).trans ((val_map ..).trans (val_sought g law few a.2.2.2.2.1 (fits fit few ok (passed a ())).1
    ((s.after a (passed a 0)).1.trans_le cap) _))
theorem asks_opens {k msg} (e : t.stage τ = .fixed h) (fin) :
    Hop.val (flooding g law) fin ((asking E C d).serve E K T C d.table (.opens τ k msg W) t) c =
      avg (answer E C law d h.x (block E C d.table h.x h.α) .key (kValues E C d h.x h.α) (d.plainKey h.α h.x.k)) fun y =>
        fin (some fun i => y i, t.put τ (.opened h (muOf (shakeAt g) d.table.pk msg) W)) (more c .key) :=
  have p := (s.fixed e).2
  (Sums.val_opens (reads_up g law) c e fin).trans ((val_map ..).trans (val_sought g law few p.1 (fits fit few ok p).2.1
    ((s.opens (μ := []) (W := 0) e).1.trans_le cap) _))
theorem asks_tell {k} (e : t.stage τ = .opened h μ W) (f : r.Formed) (a : steerAt g d.table μ W r = some o) (fin) :
    Hop.val (flooding g law) fin ((asking E C d).serve E K T C d.table (.tell τ k r) t) c =
      avg (answer E C law d h.x (block E C d.table h.x h.α) .value (vValues E C d h.x h.α o.2) (d.plainValue h.α h.x.k o.2)) fun y =>
        fin (some (y 0), t.put τ (.told h μ r o)) (more c .value) :=
  have p := (s.opened e).2
  have good := Sums.pickAt_good g a
  (Sums.val_tell (reads_up g law) c e f a fin).trans ((val_map ..).trans (val_sought g law few p.1
    ((fits fit few ok p).2.2 _ good).1 ((s.tells e f good).1.trans_le cap) _))
omit fit few ok cap s

/-! ## The layer over the box -/
variable (F : Primitives E) (T C)
def flooded : Fix (Table × (Party → RQ)) Sums.Call.Reply Signer.Output :=
  ((floods Top.dist law).fix g).under (asks F T C) fun e => e.elim
def floodedPart : Part ((asks F T C).comp (floods Top.dist law)) Top.dist :=
  have : IsEmpty (asks F T C).Z := inferInstanceAs (IsEmpty Empty)
  (Part.self (floods Top.dist law)).bare (asks F T C)
theorem flooded_eq : Game.fix ((asks F T C).comp (floods Top.dist law)) ((floodedPart T C law F).pull g) = flooded T C g law F :=
  (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem flooded_host (x d t c G) : avg ((flooded T C g law F).host x ((d, t), c)) G = Hop.val (flooding g law)
    (fun r c => G (r.1, (d, r.2), c)) ((asking E C d).serve E caps T C d.table x t) c := (avg_under ..).trans (val_map ..)
theorem flooded_first (G) : avg (flooded T C g law F).first G = avg (fixed g (dealing F T call)) fun d =>
    G ((d.table, d.z), (d, Tries.start), (0 : Masked → ℕ)) :=
  (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ((val_map ..).trans
    ((reads_up g law).dealing ..))))
theorem flooded_fin (a d t c) : (flooded T C g law F).fin a ((d, t), c) =
    PMF.pure (forgesOf (shakeAt g) d.table.pk a (freedOf d.κ t.closed) && decide (Sound E d.κ)) true :=
  (val_yields ((Sums.yields_forges ((reads_up g law).yields _ _) _ _ _).map _)).trans (fin_on ..)
omit law in
/-- At a fixed table, the dealer's second reading of A and of the halves gives the same values. -/
theorem dealt_tied {d} (h : d ∈ (fixed g (dealing F T call)).support) : d.table.toTable = d.κ.table := by
  iterate 10 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  rfl
theorem top_countable : ∀ z : Top, Countable z.Ans := by
  rintro ((((_ | _) | _) | (_ | _ | _)) | (_ | _ | _ | _ | _)) <;> infer_instance
end Graupel.Flat.Asks
