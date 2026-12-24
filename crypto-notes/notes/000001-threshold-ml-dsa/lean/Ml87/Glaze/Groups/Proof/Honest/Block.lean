import Ml87.Glaze.Groups.Proof.Honest.Laws
import Ml87.Glaze.Groups.Proof.Honest.Sweep
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Block` for keys on small groups.
/-! # The honest run of the joined form: blocks, for any way to answer the calls of the check -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {Z σ α β γ : Type} {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)} (g : Table Γ) (J : Job Γ) (P : Plan Γ)

/-- The inputs of a block before Answer. -/
def Early : In Γ → Prop | .commit .. | .reveal .. | .score .. | .prove .. => True | _ => False
/-- A host for the coordinator that acts as rounds of steps over a check that follows the plan, until a state is `Bad`. `Clear b i` says that `i` has proved nothing from block `b` on. -/
structure Bench (h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)) (Z : Type) where
  A : Party Γ.ρ → Host Γ Z
  I : Z → Prop
  Proved : Z → Claimed Γ → Prop
  View : σ → Both Γ Z → Prop
  Clear : ℕ → Party Γ.ρ → Z → Prop := fun _ _ _ => True
  Heard : σ → In Γ → (Party Γ.ρ → Option (Said Γ)) → Prop := fun _ _ _ => True
  Bad : σ → Prop := fun _ => False
  stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2 := by exact fun _ _ f => f.elim
  later : ∀ b i z, Clear b i z → Clear (b + 1) i z := by exact fun _ _ _ => id
  serves : ∀ i ∈ J.S, ∀ z, I z → Serves g J P (A i) i z
  prove : ∀ i ∈ J.S, ∀ z, I z → ∀ b < J.B.blocks, Clear b i z → ∀ (n : Fin J.B.K) ct x o r, Fit x.2 →
    let m := J.B.number b n; let y : Claimed Γ := ⟨m, i, ct, x, o, P.ℓ (m / 4) i⟩
    Cpl (fun a t => (a.1 = true ↔ (P.e i m).1.Proves J.B.line ((P.ω b i).at n) x.2 r (o - P.u m i) ∧ t = true) ∧ I a.2 ∧ (a.1 = true → Proved a.2 y) ∧
      Clear (b + 1) i a.2 ∧ (∀ x, x.who ≠ i → Proved z x → Proved a.2 x) ∧ ∀ b j, j ≠ i → Clear b j z → Clear b j a.2) (A i (.inr (.prove J.id y r)) z) (P.test i m)
  oracle : ∀ y s w, View s w → h (.oracle y) s = .pure (g y, s)
  round : ∀ x, Early x → ∀ s w, View s w → I w.2 → (∀ i : J.S, Holds J P i (w.1 i)) →
    Cpl (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ View r.2 r'.2 ∧ Heard r.2 x r.1) (h (.round (.inr x)) s) (sweep A J.S (.inr x) w)
  answer : ∀ b < J.B.blocks, ∀ (n : Fin J.B.K) ct x os ls sum path seeds y s w, View s w → I w.2 → Heard s (.prove J.id b n sum path seeds os) y →
    let m := J.B.number b n
    (∀ i ∈ J.S, y i = some (.proved (ls i)) ∧ ls i = P.ℓ (m / 4) i ∧ At J P i b (.proved ct n x os (ls i)) (w.1 i) ∧ Proved w.2 ⟨m, i, ct, x, os i, ls i⟩) →
    Bad s ∨ ∃ (A' : Party Γ.ρ → Host Γ Z) (c : Party Γ.ρ → Party Γ.ρ → Bool),
      (∀ i ∈ J.S, Hashing g (A' i) w.2 ∧ (∃ u, A' i (.inr (.link J.id (m / 4))) w.2 = .pure (some (∑ j ∈ J.S, ls j, u), w.2)) ∧
        ∀ j ∈ before J.S i, A' i (.inr (.check J.id ⟨m, j, ct, x, os j, ls j⟩)) w.2 = .pure (c i j, w.2)) ∧
      (P.checked ↔ ∀ i ∈ J.S, ∀ j ∈ before J.S i, c i j) ∧
      Cpl (fun r r' => r.1 = r'.1 ∧ View r.2 r'.2) (h (.round (.inr (.answer J.id b ls))) s) (sweep A' J.S (.inr (.answer J.id b ls)) w)
variable {g J P} (D : Bench g J P h Z)
/-- Block `b` and the later blocks are fresh. -/
def Bench.Before (b : ℕ) (s : σ) : Prop := ∃ w, D.View s w ∧ D.I w.2 ∧ ∀ i ∈ J.S, At J P i b .fresh (w.1 i) ∧ D.Clear b i w.2

theorem combine_shift (k : Public) (u : Pair) (p : Pick) (z : Response) : combine k u p z = combine k 0 p (z - scale p.c (modp u.1)) := by
  have : scale p.c (modp (0 : Pair).1) = (0 : Response) := by
    rw [show modp (0 : Pair).1 = (0 : Response) from funext fun _ => Int.cast_zero, scale_zero]
  simp only [combine, this, sub_zero, add_sub_assoc]
theorem sum_response (row : Γ.ρ ∈ keys) (hdl : Groups.Dealt P.d) (size : Γ.ρ.T ≤ #J.S) (x c) (y : J.S → Drawn) :
    ∑ i : J.S, response g J P i x c (y i) - scale c (modp (0 : Pair).1) = modp (∑ i, (y i).2.1) + scale c (modp P.d.secret.1) := by
  simp only [response, sum_add_distrib]
  rw [sum_coe_sort J.S fun i => signed J.S i fun l => g.G (.mask (P.K (min i l) (max i l)) x), sum_pairs J.S fun i l => g.G (.mask (P.K i l) x), add_zero,
    sum_coe_sort J.S fun i => timesShare (Γ := Γ) c ((P.d.heldBy i).share J.S i), add_sub_assoc, sum_timesShare row hdl size, modp_sum]
theorem cpl_unit {Rel : α → β → Prop} {p q} (c : Cpl Rel p ((PMF.pure ()).bind fun _ => q)) : Cpl Rel p q := by rwa [PMF.pure_bind] at c
theorem cpl_eq {Rel : α → β → Prop} {p p' q} (e : p = p') (c : Cpl Rel p' q) : Cpl Rel p q := e ▸ c
theorem of_called {K : ℕ} {f : Fin K → Option (ℤ × α)} {a} (h : called f = some a) : ∃ n c, f n = some (c, a) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨n, -, e⟩ := List.mem_filterMap.1 (List.argmin_mem hx)
  exact ⟨n, x.1, e⟩
section Reads
abbrev oraAct (z : Ora Γ) : Lead (scheme Γ) z.Ans := act (𝒮 := scheme Γ) (.oracle (.inr z))
abbrev hashAct (x : Bytes) : Lead (scheme Γ) Out := act (𝒮 := scheme Γ) (.oracle (.inl x))
variable {s : σ} (oracle : ∀ y, h (.oracle y) s = .pure (g y, s)) {b : ℕ} {sums : Block Γ (Pad 11)}
include oracle
theorem read_leaves : lawWith h (each J.B.K fun n => oraAct (.sumLeaf J.id b n (sums n))).run s = .pure (some fun n : Fin J.B.K => g.G (.sumLeaf J.id b n (sums n)), s) :=
  (reads_option h s).each fun _ => run_act (oracle _)
theorem read_tree : lawWith h (HashTree.grow (fun l r => oraAct (.sumTree l r)) J.B.depth (padWith 0 fun n : Fin J.B.K => g.G (.sumLeaf J.id b n (sums n)))).run s =
    .pure (some (tree g J b sums), s) := reads_grow (reads_option h s) (node := fun l r => oraAct (.sumTree l r)) (fun _ _ => run_act (oracle _)) ..
theorem read_ora (z) : lawWith h (oraAct z).run s = .pure (some (g.G z), s) := run_act (oracle _)
theorem read_mu (k) : lawWith h (digest hashAct k J.M).run s = .pure (some (muAt g.H k J.M), s) := (reads_option h s).digest (fun _ => run_act (oracle _)) ..
theorem read_picks {k m} {seeds : Party Γ.ρ → B32} : lawWith h (each J.B.K fun n => do
      let pads ← forMembers J.S 0 fun j => oraAct (.cellPad J.id j b (seeds j) n)
      steered J.B.rules (hashAct (Γ := Γ)) k m (sums n - ∑ j ∈ J.S, pads j)).run s =
    .pure (some fun n : Fin J.B.K => pickAt g.H J.B.rules k m (sums n - ∑ j ∈ J.S, g.G (.cellPad J.id j b (seeds j) n)), s) :=
  have ro := reads_option h s
  ro.each fun n => ro.bind (reads_members ro (v := fun j => g.G (.cellPad J.id j b (seeds j) n)) fun j _ => run_act (oracle _))
    (by rw [sum_congr rfl fun j hj => if_pos hj]; exact reads_steered ro (fun _ => run_act (oracle _)) ..)
end Reads

section Rounds
variable {b : ℕ} {st : Party Γ.ρ → State Γ} {z₀ : Z} (hI : D.I z₀) {sd : J.S → B32} {y : J.S → Tries J Drawn}
include hI
theorem sweep_commit (hb : b < J.B.blocks) (hs : ∀ i : J.S, At J P i b .fresh (st i)) :
    Cpl (fun r y => (∀ i : J.S, ∃ a, r.1 i = some a ∧ ∃ sd, a = .commit (g.G (.padCommit J.id i b sd)) (cellsSent g J P i b sd (y i)) ∧
      At J P i b .committed (r.2.1 i) ∧ Drew J b sd (y i) (r.2.1 i)) ∧ r.2.2 = z₀) (sweep D.A J.S (.inr (.commit J.id b)) (st, z₀)) (pi fun i : J.S => nonces J P i b) := by
  haveI : Nonempty (Tries J Drawn) := ⟨fun _ => ((0, 0), 0)⟩
  refine (sweep_cpl (A := D.A) (x := .inr (.commit J.id b)) (fun i : J.S => nonces J P i b) (fun i s _ => At J P i b .fresh s) (fun i y a s _ => ∃ sd,
      a = .commit (g.G (.padCommit J.id i b sd)) (cellsSent g J P i b sd y) ∧ At J P i b .committed s ∧ Drew J b sd y s) (· = z₀) (fun _ _ _ => True) (fun i s z a p => ?_)
    (fun _ _ _ _ _ _ _ => ⟨id, fun _ _ => id⟩) (w := (st, z₀)) rfl hs :)
  exact (step_commit (D.serves i i.2 z (a ▸ hI)) hb p).imp fun _ _ ⟨sd, e, p, d, q⟩ => ⟨⟨sd, e, p, d⟩, q.trans a, trivial⟩
theorem sweep_reveal {e} (hs : ∀ i : J.S, At J P i b .committed (st i) ∧ Drew J b (sd i) (y i) (st i)) :
    Cpl (fun r _ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = .seed (sd i) ∧
      At J P i b (.bound ⟨J.M, mu g J P, e, content g J P b e, sd i⟩) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i)) ∧ r.2.2 = z₀)
      (sweep D.A J.S (.inr (.reveal J.id b e)) (st, z₀)) (.pure ()) := by
  refine sweep_all (fun i s _ => At J P i b .committed s ∧ Drew J b (sd i) (y i) s) (fun i r s _ => r = .seed (sd i) ∧
      At J P i b (.bound ⟨J.M, mu g J P, e, content g J P b e, sd i⟩) s ∧ Drew J b (sd i) (y i) s) (· = z₀) (fun _ _ _ => True)
    (fun i s z a p => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) (w := (st, z₀)) rfl hs
  obtain ⟨_, e, p⟩ := step_reveal (D.serves i i.2 z (a ▸ hI)).hash p.1 p.2
  exact ⟨_, e, ⟨rfl, p⟩, a, trivial⟩
theorem sweep_score {v : J.S → View} {x} (hb : b < J.B.blocks) (hs : ∀ i : J.S, At J P i b (.bound (v i)) (st i) ∧ Drew J b (sd i) (y i) (st i))
    {c : Tries J _} (hc : (fun n : Fin J.B.K => kept g (x n)) = c) :
    Cpl (fun r θ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = .scores (sent J P i b c (θ i)) ∧
      At J P i b (.scored (v i) (padWith none c) (sent J P i b c (θ i))) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i)) ∧ r.2.2 = z₀)
      (sweep D.A J.S (.inr (.score J.id b x)) (st, z₀)) (pi fun i : J.S => scores J P i b c (y i)) := by
  refine sweep_cpl (fun i : J.S => scores J P i b c (y i)) (fun i s _ => At J P i b (.bound (v i)) s ∧ Drew J b (sd i) (y i) s)
    (fun i θ r s _ => r = .scores (sent J P i b c θ) ∧ At J P i b (.scored (v i) (padWith none c) (sent J P i b c θ)) s ∧ Drew J b (sd i) (y i) s)
    (· = z₀) (fun _ _ _ => True) (fun i s z a p => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ _ => id⟩) (w := (st, z₀)) rfl hs
  subst hc
  exact (step_score (D.serves i i.2 z (a ▸ hI)) hb p.1 p.2).imp fun _ _ ⟨e, p, d, q⟩ => ⟨⟨e, p, d⟩, q.trans a, trivial⟩
theorem sweep_prove {ct c p sums seeds} {n : Fin J.B.K} {os : Party Γ.ρ → Block Γ Score} {θ : J.S → ℤ} (hb : b < J.B.blocks)
    (hs : ∀ i : J.S, (At J P i b (.scored ⟨J.M, mu g J P, binding g J b (fun j => g.G (.padCommit J.id j b (seeds j))) sums, ct, seeds i⟩ c (os i)) (st i) ∧
      Drew J b (sd i) (y i) (st i)) ∧ D.Clear b i z₀) (hp : picks g J P b seeds sums n = some p) (hc : c n = some (p.seed, p.c))
    (own : ∀ i : J.S, os i n = P.u (J.B.number b n) i + θ i) (win : J.B.line.InWindow (∑ j ∈ J.S, os j n)) {ok : J.S → Prop}
    (hok : ∀ i : J.S, ok i = (P.e i (J.B.number b n)).1.Proves J.B.line ((P.ω b i).at n) p.c (y i n).1.1 (θ i)) : let ℓ := P.ℓ (J.B.number b n / 4)
    Cpl (fun r (t : J.S → Bool) => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = (if ok i ∧ t i then .proved (ℓ i) else .refused) ∧
      At J P i b (if ok i ∧ t i then .proved ct n (p.seed, p.c) (os · n) (ℓ i) else .used) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i) ∧ D.Clear (b + 1) i r.2.2 ∧
      (ok i ∧ t i → D.Proved r.2.2 ⟨J.B.number b n, i, ct, (p.seed, p.c), os i n, ℓ i⟩)) ∧ D.I r.2.2)
      (sweep D.A J.S (.inr (.prove J.id b n (sums n) ((tree g J b sums).path J.B.depth n) seeds (os · n))) (st, z₀)) (pi fun i : J.S => P.test i (J.B.number b n)) := by
  intro ℓ
  refine sweep_cpl _ (fun i s z => (At J P i b (.scored ⟨J.M, mu g J P, binding g J b (fun j => g.G (.padCommit J.id j b (seeds j))) sums, ct, seeds i⟩ c (os i)) s ∧
      Drew J b (sd i) (y i) s) ∧ D.Clear b i z)
    (fun i (t : Bool) r s z => r = (if ok i ∧ t then .proved (ℓ i) else .refused) ∧ At J P i b (if ok i ∧ t then .proved ct n (p.seed, p.c) (os · n) (ℓ i) else .used) s ∧
      Drew J b (sd i) (y i) s ∧ D.Clear (b + 1) i z ∧ (ok i ∧ t → D.Proved z ⟨J.B.number b n, i, ct, (p.seed, p.c), os i n, ℓ i⟩)) D.I
    (fun i z z' => (∀ x : Claimed Γ, x.who ≠ i.1 → D.Proved z x → D.Proved z' x) ∧ ∀ b j, j ≠ i.1 → D.Clear b j z → D.Clear b j z')
    (fun i s z a q => ?_) (fun i j _ _ _ ne le => have ne : j.1 ≠ i.1 := fun e => ne (Subtype.ext e).symm
      ⟨fun q => ⟨q.1, le.2 _ _ ne q.2⟩, fun _ _ q => ⟨q.1, q.2.1, q.2.2.1, le.2 _ _ ne q.2.2.2.1, fun o => le.1 _ ne (q.2.2.2.2 o)⟩⟩) (w := (st, z₀)) hI hs
  obtain ⟨F, hF, e⟩ := step_prove (os := (os · n)) (D.serves i i.2 z a) hb q.1.1 q.1.2 hp hc rfl win
  rw [e]
  refine Cpl.map_left ((D.prove i i.2 z a b hb q.2 n ct (p.seed, p.c) (os i n) (y i n).1.1 (fit_of_pick hp).1).imp fun r t ⟨e, a', pr, cl, le⟩ => ?_)
  rw [show os i n - P.u (J.B.number b n) i = θ i by rw [own, add_sub_cancel_left], ← hok] at e
  simp only [← e]
  exact ⟨⟨rfl, (hF _).1, (hF _).2, cl, pr⟩, a', le⟩
omit hI in
theorem sweep_answer {w : Both Γ Z} {A' : Party Γ.ρ → Host Γ Z} {ct x os ls} {n : Fin J.B.K} {c : Party Γ.ρ → Party Γ.ρ → Bool}
    (hs : ∀ i : J.S, At J P i b (.proved ct n x os (ls i)) (w.1 i) ∧ Drew J b (sd i) (y i) (w.1 i))
    (hA : ∀ i ∈ J.S, Hashing g (A' i) w.2 ∧ (∃ u, A' i (.inr (.link J.id (J.B.number b n / 4))) w.2 = .pure (some (∑ j ∈ J.S, ls j, u), w.2)) ∧
      ∀ j ∈ before J.S i, A' i (.inr (.check J.id ⟨J.B.number b n, j, ct, x, os j, ls j⟩)) w.2 = .pure (c i j, w.2)) :
    Cpl (fun r _ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = (if ∀ j ∈ before J.S i, c i j then
      .response (response g J P i (g.G (.label ct n (onSet J.S os) (onSet J.S ls))) x.2 (y i n)) else .refused) ∧ At J P i b .used (r.2.1 i)) ∧ r.2.2 = w.2)
      (sweep A' J.S (.inr (.answer J.id b ls)) w) (.pure ()) := by
  refine sweep_all (fun i s _ => At J P i b (.proved ct n x os (ls i)) s ∧ Drew J b (sd i) (y i) s) (fun i r s _ => r = (if ∀ j ∈ before J.S i, c i j then
    .response (response g J P i (g.G (.label ct n (onSet J.S os) (onSet J.S ls))) x.2 (y i n)) else .refused) ∧ At J P i b .used s) (· = w.2) (fun _ _ _ => True)
    (fun i s z a q => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) rfl hs
  subst a
  obtain ⟨hash, ⟨_, link⟩, checks⟩ := hA i i.2
  obtain ⟨_, e, q⟩ := step_answer hash q.1 q.2 link checks
  exact ⟨_, e, ⟨rfl, q⟩, rfl, trivial⟩
/-- A round before Answer, and the rest of the program. -/
theorem Bench.go [Zero α] {x} (hx : Early x) {read : Said Γ → Option α} {f : (Party Γ.ρ → α) → Lead (scheme Γ) β} {s} {δ : Type} {q : PMF γ} {k : γ → PMF δ}
    {Rel₁ : (Party Γ.ρ → Option (Said Γ)) × Both Γ Z → γ → Prop} {Rel : Option β × σ → δ → Prop} (vw : D.View s (st, z₀)) (held : ∀ i : J.S, Holds J P i (st i))
    (c : Cpl Rel₁ (sweep D.A J.S (.inr x) (st, z₀)) q)
    (no : ∀ r s w a (i : J.S), D.View s w → Rel₁ (r, w) a → (r i).bind read = none → Cpl (fun r o => D.Bad r.2 ∨ Rel r o) (.pure (none, s)) (k a))
    (yes : ∀ r s w a v, D.View s w → D.Heard s x r → Rel₁ (r, w) a → (∀ i : J.S, (r i).bind read = some (v i)) →
      Cpl (fun r o => D.Bad r.2 ∨ Rel r o) (lawWith h (f v).run s) (k a)) :
    Cpl (fun r o => D.Bad r.2 ∨ Rel r o) (lawWith h (J.round (.inr x) read >>= f).run s) (q.bind k) := by
  refine round_cpl ((D.round x hx s _ vw hI held).trans c) ?_ ?_
  · rintro r s a i ⟨⟨_, w⟩, bad | ⟨rfl, vw, -⟩, e⟩
    exacts [fun _ => Cpl.of_left fun _ m _ => .inl ((PMF.mem_support_pure_iff ..).1 m ▸ bad), no _ s w a i vw e]
  · rintro r s a v ⟨⟨_, w⟩, bad | ⟨rfl, vw, heard⟩, e⟩
    exacts [fun _ => Cpl.of_left fun r m _ => .inl (lawWith_inv D.stays _ bad r m), yes _ s w a v vw heard e]
end Rounds

theorem Bench.block (row : Γ.ρ ∈ keys) (hdl : Groups.Dealt P.d) (size : Γ.ρ.T ≤ #J.S) {b} (hb : b < J.B.blocks) {s} (hs : D.Before b s) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o ∧ D.Before (b + 1) r.2) (lawWith h (J.block (P.k, (0 : Pair)) b).run s) (blockLaw g J P b) := by
  obtain ⟨⟨st, z⟩, vw, hI, hs⟩ := hs
  replace hI : D.I z := hI
  have clear (i : J.S) : D.Clear b i z := (hs i i.2).2
  rw [Job.block, blockLaw]
  dsimp only
  -- Commit
  refine D.go hI (by trivial) vw (fun i => (hs i i.2).1.1) (sweep_commit D hI hb fun i => (hs i i.2).1) ?_ ?_
  · rintro r s w y i - ⟨hs, -⟩ no
    obtain ⟨_, e, _, rfl, -⟩ := hs i
    cases read_eq e no
  clear hs vw
  rintro r s ⟨st, z'⟩ y cm vw - ⟨hs, (rfl : z' = z)⟩ hcm
  choose _ e sd e' hs hd using hs
  replace hcm (i : J.S) : (g.G (.padCommit J.id i b (sd i)), cellsSent g J P i b (sd i) (y i)) = cm i := Option.some.inj (e' i ▸ read_eq (e i) (hcm i) :)
  generalize hsum : ∑ i ∈ J.S, (cm i).2 = sums
  have o y := D.oracle y _ _ vw
  refine cpl_eq (run_read (read_leaves o)) (cpl_eq (run_read (read_tree o)) (cpl_eq (run_read (read_ora o _)) (cpl_eq (run_read (read_ora o _)) ?_)))
  -- Reveal
  refine cpl_unit (D.go hI (by trivial) vw (fun i => (hs i).1) (sweep_reveal D hI (e := binding g J b (fun i => (cm i).1) sums) fun i => ⟨hs i, hd i⟩) ?_ ?_)
  · rintro r s w _ i - ⟨hs, -⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    cases read_eq e no
  clear hs hd vw e e' o
  rintro r s ⟨st, z⟩ _ seeds vw - ⟨hs, (rfl : z = z')⟩ hsd
  choose _ e e' hs hd using hs
  replace hsd (i : J.S) : sd i = seeds i := Option.some.inj (e' i ▸ read_eq (e i) (hsd i) :)
  have pk : picks g J P b seeds sums = chosen g J P y := funext fun n => by
    rw [picks, chosen, ← hsum, Finset.sum_apply, ← sum_sub_distrib, ← sum_coe_sort]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [← hcm, ← hsd]; simp only [cellsSent, padWith_coe]; exact add_sub_cancel_right ..)
  rw [show binding g J b (fun i => (cm i).1) sums = binding g J b (fun j => g.G (.padCommit J.id j b (seeds j))) sums by
    rw [binding, binding, onSet_congr (f' := fun j => g.G (.padCommit J.id j b (seeds j))) fun i hi => by rw [← hcm ⟨i, hi⟩, hsd]]] at hs
  simp only [hsd] at hs
  generalize content g J P b _ = ct at hs
  have o y := D.oracle y _ _ vw
  refine cpl_eq (run_read (read_mu o _)) (cpl_eq (run_read ((read_picks o).trans (congrArg (fun x => PMF.pure (some x, s)) pk))) ?_)
  -- Score
  refine D.go hI (by trivial) vw (fun i => (hs i).1) (sweep_score D hI hb (fun i => ⟨hs i, hd i⟩) (c := asked g J P y) (funext fun n => by rw [padWith_coe]; rfl)) ?_ ?_
  · rintro r s w θ i - ⟨hs, -⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    cases read_eq e no
  clear hs hd vw e e' o
  rintro r s ⟨st, z'⟩ θ os vw - ⟨hs, (rfl : z' = z)⟩ hos
  choose _ e e' hs hd using hs
  replace hos (i : J.S) : sent J P i b (asked g J P y) (θ i) = os i := Option.some.inj (e' i ▸ read_eq (e i) (hos i) :)
  have ask {n p} (hp : chosen g J P y n = some p) : asked g J P y n = some (p.seed, p.c) := by rw [asked, hp]; exact kept_pick hp
  have own {n p} (hp : chosen g J P y n = some p) (i : J.S) : os i n = P.u (J.B.number b n) i + θ i n := by rw [← hos, sent, padWith_coe, ask hp]; rfl
  have call : callOf g J P b y θ = called fun n : Fin J.B.K => if J.B.line.InWindow (∑ j ∈ J.S, os j n) then (chosen g J P y n).map fun p => (p.cost, n, p) else none :=
    congrArg called (funext fun n => by
      cases hp : chosen g J P y n with
      | none => simp
      | some p => rw [← sum_coe_sort J.S (os · n), sum_congr rfl fun i _ => own hp i, sum_add_distrib, sum_coe_sort J.S (P.u _), Int.cast_sum])
  rw [call]
  cases hf : called fun n : Fin J.B.K => if J.B.line.InWindow (∑ j ∈ J.S, os j n) then (chosen g J P y n).map fun p => (p.cost, n, p) else none with
  | none => exact Coupled.pure (.inr ⟨rfl, _, vw, hI, fun i hi => ⟨(hs ⟨i, hi⟩).next, D.later _ _ _ (clear ⟨i, hi⟩)⟩⟩)
  | some x =>
  obtain ⟨n, p⟩ := x
  obtain ⟨m, _, hm⟩ := of_called hf
  split_ifs at hm with win
  obtain ⟨p', hp, eq⟩ := Option.map_eq_some_iff.1 hm
  cases eq
  -- Prove
  obtain ⟨ok, hok⟩ : ∃ ok : J.S → Prop, ∀ i, ok i = (P.e i (J.B.number b n)).1.Proves J.B.line ((P.ω b i).at n) p.c (y i n).1.1 (θ i n) := ⟨_, fun _ => rfl⟩
  refine D.go hI (by trivial) vw (fun i => (hs i).1) (sweep_prove D hI hb (fun i => ⟨⟨hos i ▸ hs i, hd i⟩, clear i⟩) (pk ▸ hp) (by rw [padWith_coe, ask hp]) (own hp) win hok) ?_ ?_
  · rintro r s w t i vw ⟨hs, hI⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    refine Coupled.pure (.inr ⟨(if_neg fun all => ?_).symm, w, vw, hI, fun i hi => let ⟨_, _, _, a, _, c, _⟩ := hs ⟨i, hi⟩; ⟨a.next, c⟩⟩)
    have := read_eq e no
    rw [if_pos (hok i ▸ all.1 i)] at this; cases this
  clear hs hd hI vw e e' clear
  rintro r s w t ls vw heard ⟨hs, hI⟩ hls
  choose _ e e' hs hd clear pr using hs
  have all (i : J.S) : ok i ∧ t i := not_not.1 fun no => by have := read_eq (e i) (hls i); rw [e' i, if_neg no] at this; cases this
  simp only [all, and_self, if_true] at e' hs
  replace hls (i : J.S) : P.ℓ (J.B.number b n / 4) i = ls i := Option.some.inj (e' i ▸ read_eq (e i) (hls i) :)
  simp only [hls] at e' hs pr
  simp only [Function.comp, finish, ← hok, all, and_self, implies_true, true_and]
  -- Answer
  obtain bad | ⟨A', c, hA, checked, cp⟩ := D.answer b hb n ct _ (os · n) ls _ _ _ r s w vw hI heard fun i hi =>
    ⟨(e ⟨i, hi⟩).trans (congrArg _ (e' _)), (hls ⟨i, hi⟩).symm, hs ⟨i, hi⟩, pr ⟨i, hi⟩ (all _)⟩
  · exact Cpl.of_left fun r hr _ => .inl (lawWith_inv D.stays _ bad r hr)
  refine round_skip (cp.trans (sweep_answer (fun i => ⟨hs i, hd i⟩) hA)) ?_ ?_
  · rintro r s i ⟨⟨_, w'⟩, ⟨rfl, vw⟩, hs, hI'⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    refine Coupled.pure (.inr ⟨(if_neg fun all => ?_).symm, w', vw, hI' ▸ hI, fun i hi => let ⟨_, _, _, a⟩ := hs ⟨i, hi⟩; ⟨a.next, hI' ▸ clear ⟨i, hi⟩⟩⟩)
    have := read_eq e no
    rw [if_pos (checked.1 all i i.2)] at this; cases this
  clear hs hd vw e e' cp hA heard
  rintro r s z ⟨⟨_, w'⟩, ⟨rfl, vw⟩, hs, hI'⟩ hz
  choose _ e e' hs using hs
  have pass (i : J.S) : ∀ j ∈ before J.S i, c i j := not_not.1 fun no => by have := read_eq (e i) (hz i); rw [e' i, if_neg no] at this; cases this
  replace hz (i : J.S) : response g J P i (g.G (.label ct n (onSet J.S (os · n)) (onSet J.S ls))) p.c (y i n) = z i := by
    have := read_eq (e i) (hz i); rw [e' i, if_pos (pass i)] at this; exact Option.some.inj this
  rw [if_pos (checked.2 fun i hi => pass ⟨i, hi⟩), combine_shift, ← sum_coe_sort, sum_congr rfl fun i _ => (hz i).symm, sum_response row hdl size]
  generalize combine _ _ _ _ = o
  cases o <;> exact Coupled.pure (.inr ⟨rfl, w', vw, hI' ▸ hI, fun i hi => ⟨(hs ⟨i, hi⟩).next, hI' ▸ clear ⟨i, hi⟩⟩⟩)
theorem Bench.from (row : Γ.ρ ∈ keys) (hdl : Groups.Dealt P.d) (size : Γ.ρ.T ≤ #J.S) (n : ℕ) {b} (hb : b + n ≤ J.B.blocks) {s} (hs : D.Before b s) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o) (lawWith h ((List.range' b n).firstM (J.block (P.k, (0 : Pair)))).run s) (blocksLaw g J P (List.range' b n)) := by
  induction n generalizing b s with
  | zero => exact Coupled.pure (.inr rfl)
  | succ n ih =>
    change Cpl _ (lawWith h ((J.block _ b).run >>= _) s) (PMF.bind _ _)
    rw [lawWith_seq]
    refine (D.block row hdl size (by omega) hs).bind ?_
    rintro ⟨o, s⟩ _ (bad | ⟨rfl, hs⟩)
    · exact Cpl.of_left fun r hr _ => .inl (lawWith_inv D.stays _ bad r hr)
    cases o
    · exact ih (by omega) hs
    · exact Coupled.pure (.inr rfl)
/-- **All blocks in turn.** -/
theorem Bench.blocks (row : Γ.OnLines) (hdl : Groups.Dealt P.d) (size : #J.S = J.B.line.T') {s} (hs : D.Before 0 s) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o) (lawWith h ((List.range J.B.blocks).firstM (J.block (P.k, (0 : Pair)))).run s) (blocksLaw g J P (List.range J.B.blocks)) := by
  rw [List.range_eq_range']
  exact D.from row.1 hdl ((lines_signers _ (row.2 _)).2.1.trans size.ge) _ (by omega) hs

end Glaze.Game.Joined.Run
