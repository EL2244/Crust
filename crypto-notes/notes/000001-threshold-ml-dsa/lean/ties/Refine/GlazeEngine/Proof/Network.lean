import Refine.GlazeEngine.Proof.Truly
import Refine.GlazeEngine.Proof.Turn
import Refine.MoulinUnaided.Proof.HonestBatch
/-! # An honest network runs a pool to its end -/
noncomputable section
namespace Refine.GlazeEngine.Truly
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Form
open Refine.MoulinUnaided.Wire.Run hiding Done On Next' Either onward step_eq Keeps final_next proceed_next none_handed some_handed
variable {ε ω : Type} {H : Glaze.Hash} {O : Calls} {G : Moulin.Engine.Setup} {read : List (Moulin.Engine.Form × Fp) → ω}

/-- Some call of the engine refuses. -/
def Errs (A : Engine ε ω) : Prop := ∃ a, (∃ e l i t f, A.multiply e l i t f = .error a) ∨ (∃ e l i, A.projected e l i = .error a) ∨
  (∃ e t w f, A.commit e t w f = .error a) ∨ (∃ e l i t, A.respond e l i t = .error a) ∨ ∃ e l i, A.check e l i = .error a
/-- The values o came back in the round of products, in which place j sent what its engine gave, and the holders have their shares from the engines. -/
def Gave (O : Calls) (N : Network ε ω) (fresh products : ℕ → List Fp) (o : List Fp) : Prop := let m := N.a.set.length
  ∃ data L own ch c nx, Read O N.c.ch.parties (N.C.fields .multiply m) data L own ch c nx ∧ o = L.values P 0 ∧
    Handed N.c.ch.parties (N.C.fields .multiply m) (N.C.handOut m) L own ∧ ∀ j < m,
    (∃ crs S f, fresh j = ((N.A j).upload crs S j f).2.2) ∧ ∃ e l i t f e' v, (N.A j).multiply e l i t f = .ok (e', data j, v) ∧
      products j = (((N.A j).held j m).zip (readMod P ((own j).getD 0 []))).foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) v
/-- How an honest run ends. -/
def Done (H : Glaze.Hash) (O : Calls) (N : Network ε ω) : Except Abort (Bytes × (ℕ → Except Abort (Step (Option Glaze.Coins × Given)))) → Prop
  | .error a => Tested a ∧ ((∃ j < N.a.set.length, Errs (N.A j)) ∨ ∃ fresh products o, Gave O N fresh products o ∧ ¬ Rooted N.a.model o)
  | .ok x => ∃ fresh products o kept sid dg, let mine j : Mine := some (fresh j, products j, decide (j = 0))
      Gave O N fresh products o ∧ Told N.a.model N.a.set.length mine o kept ∧ x.1 = poolId H dg ∧ ∀ j < N.a.set.length,
        x.2 j = .ok (.done (padded H N.a N.a.set[j]! (N.key N.a.set[j]!).pairs (kept j) sid dg, (mine j, o)))

/-! ## Refusals of the final check -/
theorem err_bind {α β} {x : Except Abort α} {f : α → Except Abort β} {a} (h : x >>= f = .error a) : x = .error a ∨ ∃ y, f y = .error a := by
  cases x; exacts [.inl (by cases h; rfl), .inr ⟨_, h⟩]
theorem due_err {α} {x : Option α} {a} (h : due x = .error a) : ¬ Tested a := by cases x <;> cases h; simp [Tested]
theorem coin_err {p : Prep ε} {ch l ι a} (h : p.coin O ch l ι = .error a) : ¬ Tested a := by
  obtain h | ⟨_, h⟩ := err_bind h
  · exact due_err h
  obtain h | ⟨_, h⟩ := err_bind h
  · unfold check at h; split_ifs at h; cases h; simp [Tested]
  · cases h
theorem draws_err {ch c a} (h : Prep.draws O ch c = .error a) : ¬ Tested a := (err_bind h).elim due_err nofun
theorem final_errs {A : Engine ε ω} {p : Prep ε} {ch c l w r a} (h : p.finalCheck O A ch c l w r = .error a) (t : Tested a) : Errs A := by
  unfold Prep.finalCheck at h
  dsimp only at h
  split_ifs at h
  · obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (coin_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (due_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (draws_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    exacts [⟨a, .inr (.inr (.inl ⟨_, _, _, _, h⟩))⟩, nomatch h]
  · obtain h | ⟨_, h⟩ := err_bind h
    exacts [absurd t (coin_err h), nomatch h]
  all_goals try cases h
  · obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (coin_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (due_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (due_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    exacts [⟨a, .inr (.inr (.inr (.inl ⟨_, _, _, _, h⟩)))⟩, nomatch h]
  · obtain h | ⟨_, h⟩ := err_bind h
    · exact absurd t (due_err h)
    obtain h | ⟨_, h⟩ := err_bind h
    exacts [⟨a, .inr (.inr (.inr (.inr ⟨_, _, _, h⟩)))⟩, nomatch h]

/-! ## The program and the final check -/
section
variable {A : ℕ → Engine ε ω} {E : Engine ε ω} {run : Run ω} {ps : Parties} {a : Ask} {me : ℕ → ℕ × List Bytes} {given : ℕ → Given}
  {Goal : Except Abort (Bytes × (ℕ → Except Abort (Step (Option Glaze.Coins × Given)))) → Prop} {rnds : ℕ → List Bytes}
variable (H O A E run ps Goal) in
abbrev On := Runs O ps (fun j => pooling H O (A j) run) (pooling H O E run) Goal
variable (H O A E run ps Goal) in
abbrev Either := Fork O ps (fun j => pooling H O (A j) run) (pooling H O E run) Goal
variable (O ps a me given rnds) in
/-- What a member keeps until the end. -/
structure Keeps (sid : Bytes) (j r : ℕ) (s : Pooling ε ω) : Prop where
  (before : Before O ps sid 3 rnds j r s.prep s.coins) (fixed : s.ask = a ∧ s.own = some (me j) ∧ s.given = given j)
theorem onward {fs data L own ch₁ c₁ nx} (h : Read O ps fs data L own ch₁ c₁ nx) {x : ℕ → Except Abort (Next × Chan × Pooling ε ω)} {y fs' data' dc}
    {st' : ℕ → Pooling ε ω} {sc'} (hx : ∀ j ∈ ps.places .all, x j = .ok (.round ⟨fs', data' j⟩, ch₁ j, st' j) ∧ List.Forall₂ (Formed ps j) fs' (data' j))
    (hy : y = .ok (.round ⟨fs', dc⟩, c₁, sc')) (f : ∀ f ∈ fs', f.Fine ps) (snd : senders fs' ≠ .new)
    (on : On H O A E run ps Goal fs' data' (fun j => (ch₁ j).sent) st' c₁ sc' ((nx + 1) % 2 ^ 16)) :
    Onward O ps (fun j => pooling H O (A j) run) (pooling H O E run) Goal x y :=
  ⟨fs', data', ch₁, st', c₁, sc', dc, _, fun j hj => .inl (hx j hj).1, .inl hy, h.core f snd fun j hj => (hx j hj).2, on⟩
variable (hE : E.Shaped ps) (hA : ∀ j ∈ ps.places .all, (A j).Formed E ps.signers.length) (fine : ps.Fine) (old : ps.new = 0)
  (bad : ∀ j ∈ ps.places .all, Errs (A j) → ∀ a, Tested a → Goal (.error a))
include hE in
theorem handed {c : Chan} {sc} {g : Gather} (par : c.parties = ps) (p : g.parties = ps)
    (h : ∀ f ∈ g.fields, (∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h) :
    Hands g ((pooling H O E run).handOut c sc g.products) := by
  show Hands g (E.handOut c.parties.signers.length g.products)
  rw [par]; exact hands_of hE p h
include hE hA fine old bad
theorem final_next {k : ℕ → Kept} {w : ℕ → ω} {kc wc} (good : ∀ sid dg out, (∀ j ∈ ps.places .all,
      out j = .ok (.done (padded H a (me j).1 (me j).2 (k j) sid dg, given j))) → Goal (.ok (poolId H dg, out))) :
    ∀ (m r : ℕ), r + m = 4 → ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Pooling ε ω} {sc : Pooling ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Keeps O ps a me given rnds c₁.sid j r (st j)) → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 3 rnds l) →
      ((r = 1 ∨ r = 3) → ∀ i ∈ ps.places .signers, L.entry 0 i = (rnds i).getD ((r + 1) / 2) []) →
      Either H O A E run ps Goal (fun j => (st j).final O (A j) (ch₁ j) { L with own := own j } r (k j) (w j)) (sc.final O E c₁ L r kc wc) := by
  have all := all_eq (ps := ps) old
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro r hr fs data L own ch₁ c₁ nx st sc read keeps listed entries
  have one j (hj : j ∈ ps.places .all) := by
    obtain ⟨e1, e2, e3, -⟩ := read.alike j hj
    have := final_party (O := O) hE (hA j hj) (ch := ch₁ j) (n := 3) (rnds := rnds) (r := r) (p := (st j).prep) (c := (st j).coins) (w := w j)
      (l := { L with own := own j }) le_rfl (by omega) e1 e3 (e2.symm ▸ all ▸ hj) (by rw [e2, (read.same j hj).2.1]; exact (keeps j hj).before) entries
    rw [e2, (read.same j hj).2.1] at this
    exact this
  have : Nonempty (Prep ε) := ⟨.start⟩
  have : Nonempty Coins := ⟨.empty⟩
  obtain ⟨pc, cc, dc, ec, el⟩ := final_coordinator (O := O) (E := E) (r := r) (c := sc.coins) (w := wc) (l := L) le_rfl read.par read.np listed
    fun e => by subst e; exact entries (.inl rfl)
  refine (parties_or (G := Goal) (fun j hj => (one j hj).imp
      (fun ⟨a, e, t⟩ => ⟨a, by simp only [Pooling.final, e]; rfl, bad j hj (final_errs e t) a t⟩) id)
    (fun j _ ⟨_, _, _, e, _⟩ => ⟨_, _, _, by simp only [Pooling.final, e, ok_bind', pure_ok]; rfl⟩)
    (.inl (by simp only [Pooling.final, ec, ok_bind', pure_ok]; rfl))).elim .inr fun one => ?_
  choose! p' c' d h1 h2 h3 h4 using one
  refine .inl <| onward read (st' := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) }) (fun j hj => ⟨by
      simp only [Pooling.final, h1 j hj, ok_bind', pure_ok], h2 j hj⟩)
    (sc' := { sc with prep := pc, coins := cc, phase := .final r kc wc }) (dc := dc) (by simp only [Pooling.final, ec, ok_bind', pure_ok])
    (fun f hf => ((check_fine hE r).1 f hf).1) (check_fine hE r).2 ?_
  have hands (g : Gather) (e : g.fields = Prep.checkFields E ps.signers.length r) (p : g.parties = ps) (s) := handed (H := H) (O := O) (run := run) (sc := s) hE read.par p
    fun f hf => ((check_fine hE r).1 f (e ▸ hf)).2
  rcases m with _ | m
  · obtain rfl : r = 4 := hr
    refine Runs.last fine old (fun g e p => hands g e p _) fun L' own' ch₂ c₂ read' _ => ⟨c₂, _, _, rfl, rfl, fun out ho => good c₂.sid _ out fun j hj => ?_⟩
    obtain ⟨e1, e2, e3⟩ := (keeps j hj).fixed
    rw [ho j hj]
    simp only [pooling, Pooling.step, if_true, pure_ok, e1, e2, e3, (read'.same j hj).2.1, (read'.alike j hj).2.2.2.1]
    rfl
  refine Runs.step fine old (fun g e p => hands g e p _) fun L' own' ch₂ c₂ read' sid => ?_
  have := ih m (by omega) (r + 1) (by omega) (st := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) })
    (sc := { sc with prep := pc, coins := cc, phase := .final r kc wc }) read' (fun j hj => sid read.task ▸ ⟨h3 j hj, (keeps j hj).fixed⟩)
    (by rw [sid read.task]; exact el ▸ listed) fun e i hi => by
      have r02 : r = 0 ∨ r = 2 := by omega
      rw [← (h4 i (all ▸ hi)).1 r02]
      rcases r02 with rfl | rfl <;> exact read'.entry 0 _ rfl trivial i hi
  have ne : r ≠ 4 := by omega
  exact this.congr (fun j _ => by simp only [pooling, Pooling.step, if_neg ne]) (by simp only [pooling, Pooling.step, if_neg ne])
theorem proceed_next {x : ℕ → Steps (Kept × ω)} {y End} (along : Joint (ps.places .signers) End x y) (good : ∀ b, End b → ∀ sid dg out,
      (∀ j ∈ ps.places .all, out j = .ok (.done (padded H a (me j).1 (me j).2 (b j).1 sid dg, given j))) → Goal (.ok (poolId H dg, out))) :
    ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Pooling ε ω} {sc : Pooling ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Keeps O ps a me given rnds c₁.sid j 0 (st j)) → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 3 rnds l) →
      Either H O A E run ps Goal (fun j => (st j).proceed O (A j) (ch₁ j) { L with own := own j } (x j)) (sc.proceed O E c₁ L y) := by
  have all := all_eq (ps := ps) old
  induction along with
  | @done s b z hs e =>
    intro fs data L own ch₁ c₁ nx st sc read keeps listed
    exact (final_next (run := run) hE hA fine old bad (w := fun j => (b j).2) (kc := z.1) (wc := z.2) (good b e) 4 0 rfl read keeps listed (by omega)).congr
      (fun j hj => by rw [hs j (all ▸ hj)]; rfl) rfl
  | @round s v next u on hs few _ ih =>
    intro fs data L own ch₁ c₁ nx st sc read keeps listed
    have pend j (hj : j ∈ ps.places .all) : Prep.pending O (ch₁ j) (v j) = (ch₁ j).pad O "prep" [le 2 nx, c₁.dg] (v j) := by
      rw [Prep.pending, (read.same j hj).2.2, (read.alike j hj).2.2.2.1]
    refine .inl <| onward read (fs' := [.values u.length]) (data' := fun j => [packMod (Prep.pending O (ch₁ j) (v j))])
      (st' := fun j => { st j with phase := .program (next j) }) (fun j hj => ⟨by
        rw [(hs j (all ▸ hj)).1, ← (hs j (all ▸ hj)).2]; rfl, .cons ?_ .nil⟩) (sc' := { sc with phase := .program on }) rfl
      (by simpa using fine_values few) (by simp [senders, Field.values]) ?_
    · have := formed_values (ps := ps) (j := j) (Prep.pending O (ch₁ j) (v j))
      rwa [Prep.pending, pad_length, (hs j (all ▸ hj)).2] at this
    refine Runs.step fine old (fun g e p => handed hE read.par p fun f hf => .inr (by rw [e] at hf; simp_all [Field.values]))
      fun L' own' ch₂ c₂ read' sid => ?_
    have sums : L'.values P 0 = Wire.Run.total (ps.places .signers) v u.length := by
      rw [read'.sums 0 _ _ (fun j => (ch₁ j).pad O "prep" [le 2 nx, c₁.dg] (v j)) rfl rfl rfl rfl fun j hj =>
        ⟨(pad_length _).trans (hs j hj).2, by rw [← pend j (all ▸ hj)]; rfl⟩, total_pad read.alike _ _ fun j hj => (hs j hj).2]
    have := ih (st := fun j => { st j with phase := .program (next j) }) (sc := { sc with phase := .program on }) read'
      (fun j hj => sid read.task ▸ ⟨(keeps j hj).before, (keeps j hj).fixed⟩) (sid read.task ▸ listed)
    rw [← sums] at this
    exact this
end

/-! ## The start and the engine's rounds -/
theorem checked {α} {p : Prop} {b} {f : Unit → Except Abort α} {y} (h : check b p >>= f = .ok y) : p ∧ f () = .ok y := by
  unfold check at h; split_ifs at h with c; exacts [⟨c, h⟩, nomatch h]
theorem ok_round' {fs : List Field} {d : List Bytes} {R} (h : List.Forall₂ R fs d) (c : Chan) (s : Pooling ε ω) :
    (Except.ok (Next.round (withFirst fs d), c, s) : Except Abort _) = .ok (.round ⟨fs, d⟩, c, s) := by rw [full_round h]
theorem no_store {A : Engine ε ω} {ch l y r c s'} {s : Pooling ε ω} (x) : s.proceed O A ch l x ≠ .ok (.store y r, c, s') := by
  rintro h
  rcases x with (_ | ⟨k, w⟩) | _
  · cases h
  · replace h : s.final O A ch l 0 k w = _ := h
    unfold Pooling.final at h
    generalize s.prep.finalCheck O A ch s.coins l w 0 = x at h
    cases x <;> cases h
  · cases h
theorem placed {N : Network ε ω} (h : N.Starts H O) : N.a.Placed := (checked h.opens).1
set_option maxHeartbeats 800000 in
theorem reached {N : Network ε ω} (h : N.Starts H O) : ∃ n, Done H O N (N.relay H O G read n) := by
  obtain ⟨a, key, seed, A, E, p, y, c, task⟩ := N
  obtain ⟨⟨hE, hA⟩, shared, opens, joins⟩ := h
  dsimp only at hE hA shared joins opens
  obtain ⟨pl, opens⟩ := checked opens
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj opens)
  let ps : Parties := ⟨false, a.indices, 0⟩
  let z : Pooling ε ω := ⟨a, none, .empty, .start, (none, []), .nonces⟩
  let c := a.channel H 0 (fun _ => []) false
  let N : Network ε ω := ⟨a, key, seed, A, E, p, y, Wire.opens c z (nonces .signers), encode (a.task H)⟩
  let run := GlazeEngine.run a.model G read
  have len : ps.signers.length = a.set.length := List.length_map _
  have old : ps.new = 0 := rfl
  have all := all_eq (ps := ps) old
  have mem {j} : j ∈ ps.places .all ↔ j < a.set.length := by rw [all, Parties.places, List.mem_range, len]
  have nodup : a.set.Nodup := (List.isChain_iff_pairwise.1 pl.2.2.1).imp ne_of_lt
  have fine : ps.Fine := ⟨len ▸ by
    simpa using (List.subperm_of_subset nodup (l₂ := List.range 128) fun i hi => List.mem_range.2 (pl.2.2.2.1 i hi).1).length_le, Nat.zero_le _, fun _ => rfl⟩
  replace hE : E.Shaped ps := hE
  clear opens
  replace hA j (hj : j ∈ ps.places .all) : (A j).Formed E ps.signers.length := len ▸ hA j (mem.1 hj)
  have bad j (hj : j ∈ ps.places .all) (e : Errs (A j)) b (t : Tested b) : Done H O N (.error b) := ⟨t, .inl ⟨j, mem.1 hj, e⟩⟩
  have : Nonempty (Prep ε) := ⟨.start⟩
  have : Nonempty Coins := ⟨.empty⟩
  have : Nonempty Chan := ⟨c⟩
  have : Nonempty (Pooling ε ω) := ⟨z⟩
  have notNew {j} (hj : j ∈ ps.places .all) : ¬ ps.IsNew j := by simpa [Parties.places, Parties.IsNew, old] using hj
  have start j (hj : j ∈ ps.places .all) : ∃ (k : Coins) (x : Bytes), let ch := (a.channel H j (fun i =>
        Mldsa.read (Glaze.stream H "glaze/engine-pair" [(key a.set[j]!).pairs[a.set[i]!]!]) 0 32) true).sent
      p j = ⟨ch, ⟨a, some (a.set[j]!, (key a.set[j]!).pairs), k, .start, (none, []), .nonces⟩, ⟨nonces .signers, [x]⟩⟩ ∧
        y j = ch.message O ⟨nonces .signers, [x]⟩ ∧ x.length = 64 ∧ k.st ≠ none := by
    obtain ⟨id, e⟩ := joins j (mem.1 hj)
    obtain ⟨-, e⟩ := checked e
    rw [id, getElem!_pos a.set j (mem.1 hj), nodup.idxOf_getElem, ← getElem!_pos a.set j (mem.1 hj)] at e
    obtain ⟨-, e⟩ := checked e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj e)
    exact ⟨_, _, e1.symm, e2.symm, Run.first_length .., nofun⟩
  choose! k₀ x₀ hp hy lx st₀ using start
  let me (j : ℕ) : ℕ × List Bytes := (a.set[j]!, (key a.set[j]!).pairs)
  let s j : Pooling ε ω := ⟨a, some (me j), k₀ j, .start, (none, []), .nonces⟩
  have inSet j (hj : j ∈ ps.places .all) : a.set[j]! ∈ a.set.toFinset := by
    rw [getElem!_pos a.set j (mem.1 hj)]; exact List.mem_toFinset.2 (List.getElem_mem _)
  suffices On H O A E run ps (Done H O N) (nonces .signers) (fun j => [x₀ j]) (fun j => (p j).ch) s c z 1 from
    this ⟨fun j hj => by
        simp only [hp j hj]
        exact ⟨rfl, rfl, rfl, rfl, fun i hi => by rw [hp i hi]; exact congrArg (fun k => Mldsa.read (Glaze.stream H _ [k]) 0 32) (shared _ (inSet j hj) _ (inSet i hi))⟩,
      rfl, nofun, by simpa [nonces] using fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)),
      by simp [nonces, senders, plain], fun j hj => by simp only [hp j hj]; exact ⟨rfl, nofun, rfl⟩,
      fun j hj => .cons (formed_plain nofun (fits_bytes (lx j hj))) .nil⟩ (fun j => some (p j)) y fun j hj => by
        simp only [hy j hj, hp j hj]; exact ⟨rfl, trivial⟩
  /- The nonces come back, and the upload goes out. -/
  refine Runs.next fine old (fun g e p => handed hE rfl p fun f hf => .inr (by rw [e] at hf; simp_all [nonces, plain])) fun L own ch₁ c₁ read₀ _ => ?_
  have f1 := engine_round hE .upload (f := [commitments 3 .signers .signers]) (by
    simpa using ⟨fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩)
  have one j (hj : j ∈ ps.places .all) : ∃ (p : Prep ε) (k : Coins) (x : Bytes) (d : List Bytes),
      (s j).step O (A j) run (ch₁ j) { L with own := own j } = .ok (.round ⟨[commitments 3 .signers .signers] ++ E.fields .upload ps.signers.length, x :: d⟩,
        ch₁ j, { s j with coins := k, prep := p, phase := .upload }) ∧
      List.Forall₂ (Formed ps j) ([commitments 3 .signers .signers] ++ E.fields .upload ps.signers.length) (x :: d) ∧ (∀ t, k.key t ≠ none) ∧
      (∃ e, p.engine = some e ∧ Uploaded (A j) E ps.signers.length e) ∧ (∃ crs S f, p.fresh = ((A j).upload crs S j f).2.2) ∧
      ∀ ι < 3, (uncommit O c₁.sid (ps.number j) (tossName (ι + 1)) ((x.drop (128 * ι)).take 128) (p.rnds.getD ι []) 64).isSome ∧
        (p.rnds.getD ι []).length = 64 := by
    obtain ⟨e1, e2, e3, -⟩ := read₀.alike j hj
    obtain ⟨u, eu⟩ := Option.ne_none_iff_exists'.1 (st₀ j hj)
    let k : Coins := ⟨(k₀ j).hk, none, fun t => some ((O.prf (k₀ j).hk (purpose "coins") [u, (ch₁ j).sid, t.title]).first 64)⟩
    obtain ⟨x, r, et, lx, opens⟩ := tossing_ok (O := O) (ch := ch₁ j) (c := k) nofun 3
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₁ j) (c := k) nofun
    have formed := List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .listed) nofun (fits_many lx))
      (formed_engine hE (notNew hj) ((hA j hj).early (ch₁ j).crs ps.signers j f).1)
    rw [e1, e2, (read₀.same j hj).2.1] at opens
    refine ⟨{ (s j).prep with rnds := r, engine := some ((A j).upload (ch₁ j).crs ps.signers j f).1, fresh := ((A j).upload (ch₁ j).crs ps.signers j f).2.2 },
      k, x, _, ?_, formed, fun _ => Option.some_ne_none _, ⟨_, rfl, ((hA j hj).early ..).2⟩, ⟨_, _, _, rfl⟩, opens⟩
    simp only [Pooling.step, s, e3, if_true, Coins.derive, eu, due, ok_bind', pure_ok, Prep.upload, (hA j hj).fields]
    rw [et, ok_bind', ef, ok_bind', e1, e2]
    exact ok_round' formed _ _
  choose! p₁ k₁ x₁ d₁ h1 h2 h3 h4 h6 h5 using one
  let rnds j := (p₁ j).rnds
  refine onward read₀ (fun j hj => ⟨h1 j hj, h2 j hj⟩) (dc := _) (sc' := { z with phase := .upload })
    (by simp only [pooling, Pooling.step, z, read₀.np, read₀.par]; rfl) (fun f hf => (f1.1 f hf).1) f1.2 ?_
  /- The upload comes back, and the key step goes out. -/
  refine Runs.next fine old (fun g e p => handed hE read₀.par p fun f hf => (f1.1 f (e ▸ hf)).2) fun L₁ own₁ ch₂ c₂ read₁ sid₁ => ?_
  replace sid₁ := sid₁ read₀.task
  have opens (o) : Opens O ps c₂.sid 3 rnds { L₁ with own := o } := ⟨read₁.parties, ⟨_, by rw [read₁.fields]; rfl, rfl⟩, fun i hi ι hι => by
    rw [sid₁, show Landed.entry { L₁ with own := o } 0 i = x₁ i from read₁.entry 0 _ rfl trivial i hi]; exact h5 i (all ▸ hi) ι hι⟩
  have f2 := engine_round hE .jointKey (f := [tossing' 1 .signers .signers]) (by
    simpa using ⟨fine_plain (r := .echo _) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩)
  have two j (hj : j ∈ ps.places .all) : ∃ (e : ε) (d : List Bytes),
      Pooling.step O (A j) run (ch₂ j) { s j with coins := k₁ j, prep := p₁ j, phase := .upload } { L₁ with own := own₁ j } =
        .ok (.round ⟨[tossing' 1 .signers .signers] ++ E.fields .jointKey ps.signers.length, (rnds j).getD 0 [] :: d⟩, ch₂ j, { s j with
          coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e }, phase := .key }) ∧
      List.Forall₂ (Formed ps j) ([tossing' 1 .signers .signers] ++ E.fields .jointKey ps.signers.length) ((rnds j).getD 0 [] :: d) ∧
      ∀ l i t f, Passes ((A j).multiply e l i t f) (E.Sends ps.signers.length .multiply ·.2.1) := by
    obtain ⟨e1, e2, e3, -⟩ := read₁.alike j hj
    obtain ⟨e, ee, up⟩ := h4 j hj
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₂ j) (h3 j hj .early)
    simp only [Pooling.step, e3, if_true, Prep.key, ee, due, ef, ok_bind', pure_ok, e1, (hA j hj).fields]
    have formed (pad) := List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .echo (tossName 1)) nofun
      (fits_bytes (h5 j hj 0 (by omega)).2)) (formed_engine hE (notNew hj) (up { L₁ with own := own₁ j } 1 f pad).1)
    exact ⟨_, _, ok_round' (formed _) _ _, formed _, (up ..).2⟩
  have : Nonempty ε := ⟨(E.upload none [] 0 default).1⟩
  choose! e₂ d₂ g1 g2 g3 using two
  refine onward read₁ (fun j hj => ⟨g1 j hj, g2 j hj⟩) (dc := _) (sc' := { z with prep := { z.prep with listed := some (L₁, 0) }, phase := .key })
    (by simp only [pooling, Pooling.step, read₁.np, read₁.par]; rfl) (fun f hf => (f2.1 f hf).1) f2.2 ?_
  /- The key step comes back, and the products go out. -/
  refine Runs.step fine old (fun g e p => handed hE read₁.par p fun f hf => (f2.1 f (e ▸ hf)).2) fun L₂ own₂ ch₃ c₃ read₂ sid₂ => ?_
  replace sid₂ := sid₂ read₁.task
  have f3 := engine_round hE .multiply (f := []) nofun
  let x₃ j := Pooling.step O (A j) run (ch₃ j) { s j with
    coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₂ j) }, phase := .key } { L₂ with own := own₂ j }
  have three j (hj : j ∈ ps.places .all) : (∃ a, x₃ j = .error a ∧ Done H O N (.error a)) ∨ ∃ (e : ε) (d : List Bytes) (v : List Fp), x₃ j =
        .ok (.round ⟨[] ++ E.fields .multiply ps.signers.length, d⟩, ch₃ j, { s j with
          coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e, products := v }, phase := .products }) ∧
      List.Forall₂ (Formed ps j) ([] ++ E.fields .multiply ps.signers.length) d ∧ ∃ e₀ l i t f, (A j).multiply e₀ l i t f = .ok (e, d, v) := by
    obtain ⟨e1, e2, e3, -⟩ := read₂.alike j hj
    obtain ⟨t, et⟩ := coin_ok (O := O) (ch := ch₃ j) (n := 3) (rnds := rnds) (p := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₂ j) })
      ⟨_, rfl, by rw [(read₂.same j hj).2.1, sid₂]; exact opens _⟩ (ι := 0) (by omega) (l := { L₂ with own := own₂ j })
      fun i hi => read₂.entry 0 _ rfl trivial i hi
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₃ j) (h3 j hj .early)
    rcases (g3 j hj { L₂ with own := own₂ j } 1 t f).or with ⟨a, ex, ta⟩ | ⟨x, ex, fit⟩ <;>
      simp only [x₃, Pooling.step, e3, if_true, Prep.multiply, show Prep.coin _ _ _ _ 1 = _ from et, due, ef, ex, ok_bind', pure_ok, e1, (hA j hj).fields]
    · exact .inl ⟨a, rfl, bad j hj ⟨a, .inl ⟨_, _, _, _, _, ex⟩⟩ a ta⟩
    have formed := formed_engine hE (notNew hj) fit
    exact .inr ⟨_, _, _, ok_round' formed _ _, formed, _, _, _, _, _, ex⟩
  refine (parties_or (G := Done H O N) (x := x₃) three (fun j _ ⟨_, _, _, e, _⟩ => ⟨_, _, _, e⟩)
    (.inl (by simp only [pooling, Pooling.step, read₂.np]; rfl))).elim .inr fun three => ?_
  choose! e₃ d₃ v₃ i1 i2 i3 using three
  refine .inl <| onward read₂ (fun j hj => ⟨i1 j hj, i2 j hj⟩) (dc := _) (sc' := { z with prep := { z.prep with listed := some (L₁, 0) }, phase := .products })
    (by simp only [pooling, Pooling.step, read₂.np, read₂.par]; rfl) (fun f hf => (f3.1 f hf).1) f3.2 ?_
  /- The products come back, and the program begins. -/
  refine step_handed fine old (fun g e p => handed hE read₂.par p fun f hf => (f3.1 f (e ▸ hf)).2) fun L₃ own₃ ch₄ c₄ out₃ read₃ sid₃ => ?_
  replace sid₃ := sid₃ read₂.task
  let v₄ j := (((A j).held j a.set.length).zip (readMod P ((own₃ j).getD 0 []))).foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) (v₃ j)
  let o := L₃.values P 0
  let mine j : Mine := some ((p₁ j).fresh, v₄ j, decide (j = 0))
  have gave : Gave O N (fun j => (p₁ j).fresh) v₄ o := ⟨d₃, L₃, own₃, ch₄, c₄, _, len ▸ read₃, rfl,
    by simp only [pooling, read₂.par, len, List.nil_append] at out₃; exact out₃, fun j hj =>
    let ⟨_, _, _, _, _, e⟩ := i3 j (mem.2 hj); ⟨h6 j (mem.2 hj), _, _, _, _, _, _, _, e, rfl⟩⟩
  let sc : Pooling ε ω := { z with prep := { z.prep with listed := some (L₁, 0), products := [] }, given := (none, o), phase := .products }
  have coord : (pooling H O E run).step c₄ { z with prep := { z.prep with listed := some (L₁, 0) }, phase := .products } L₃ =
      sc.proceed O E c₄ L₃ (run none o) := by
    simp only [pooling, Pooling.step, Prep.takeProducts, read₃.np, ok_bind', pure_ok]; rfl
  rcases joint (G := G) (read := read) pl.2.2.2.2.2 a.set.length mine o with ⟨no, e⟩ | along
  · exact .inr (.inl ⟨.OpenedValue, coord.trans (by rw [show run none o = _ from e]; rfl), by simp [Tested], .inr ⟨_, _, _, gave, no⟩⟩)
  let st j (e : ε) : Pooling ε ω := { s j with
    coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e, products := [] }, given := (mine j, o), phase := .products }
  let x₄ j := Pooling.step O (A j) run (ch₄ j) { s j with
    coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₃ j), products := v₃ j }, phase := .products }
    { L₃ with own := own₃ j }
  have four j (hj : j ∈ ps.places .all) : ∃ e, (∃ a, x₄ j = .error a ∧ Done H O N (.error a)) ∨
      x₄ j = (st j e).proceed O (A j) (ch₄ j) { L₃ with own := own₃ j } (run (mine j) o) := by
    obtain ⟨e1, e2, e3, -⟩ := read₃.alike j hj
    rcases ((hA j hj).projected (e₃ j) { L₃ with own := own₃ j } 0).or with ⟨a, ex, ta⟩ | ⟨x, ex, -⟩ <;>
      simp only [x₄, Pooling.step, Prep.takeProducts, e1, e2, e3, len, if_true, due, ex, ok_bind', pure_ok]
    exacts [⟨e₃ j, .inl ⟨a, rfl, bad j hj ⟨a, .inr (.inl ⟨_, _, _, ex⟩)⟩ a ta⟩⟩, ⟨_, .inr rfl⟩]
  choose! e₄ j1 using four
  have go := proceed_next (H := H) (run := run) (a := a) (me := me) (given := fun j => (mine j, o)) (rnds := rnds) hE hA fine old bad
    (by rw [Parties.places, len]; exact along) (fun b told sid dg out ho => ⟨_, _, _, _, sid, dg, gave, told, rfl, fun j hj => ho j (mem.2 hj)⟩) read₃
    (st := fun j => st j (e₄ j)) (sc := sc) (fun j hj => ⟨⟨⟨_, rfl, by rw [sid₃, sid₂]; exact opens _⟩, rfl, fun _ => h3 j hj _, fun _ => nofun, nofun⟩, rfl, rfl, rfl⟩)
    ⟨_, rfl, by rw [sid₃, sid₂]; exact opens L₁.own⟩
  rw [coord]
  by_cases ok : ∀ j ∈ ps.places .all, x₄ j = (st j (e₄ j)).proceed O (A j) (ch₄ j) { L₃ with own := own₃ j } (run (mine j) o)
  · exact go.congr ok rfl
  push Not at ok
  obtain ⟨j, hj, no⟩ := ok
  obtain ⟨b, eb, -⟩ := (j1 j hj).resolve_right no
  rcases go with ⟨fs, d, ch, st, c, sc, dc, nx, a1, a2, -⟩ | a | ⟨a1, -, a3⟩
  · refine .inr (.inr ⟨⟨_, _, _, a2⟩, ⟨j, hj, b, eb⟩, fun i hi => (j1 i hi).imp id fun e => ?_⟩)
    rcases a1 i hi with g | ⟨_, g⟩
    · exact ⟨_, _, _, e.trans g⟩
    · exact absurd g (no_store _)
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨a1, ⟨j, hj, b, eb⟩, fun i hi => (j1 i hi).elim .inl fun e => (a3 i hi).imp (fun ⟨u, v, w⟩ => ⟨u, e.trans v, w⟩) fun ⟨_, _, _, v⟩ => ⟨_, _, _, e.trans v⟩⟩)
end Refine.GlazeEngine.Truly
