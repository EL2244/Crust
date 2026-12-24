import Refine.MoulinBlock.Statement.Honest
import Refine.MoulinBlock.Proof.BlockLoad
import Refine.MoulinUnaided.Proof.HonestBatch
/-! # An honest block runs to its end -/
noncomputable section
namespace Refine.MoulinBlock.Honest
open Common _root_.Moulin Classical
open _root_.MoulinUnaided (Auth)
open Refine.MoulinUnaided (authValues)
open Refine.MoulinUnaided.Wire hiding signing outcome outcomes Finishes Possible Begin first_load
open Refine.MoulinUnaided.Wire.Run hiding Done Akin On Next' Either onward step_eq none_handed some_handed on_commit on_load Keeps final_next
  proceed_next named Goes Runs
open _root_.Block (Fetched Fetched.attempt)
open MoulinTracked.Signer (Slot)
variable [set : Grade] {ε ω : Type} {O : Calls} {A : ℕ → Engine ε ω} {E : Engine ε ω} {run : BlockRun ω} {ps : Parties} {sh : ℕ → Auth}
  {Q : (ℕ → BlockKept) → Prop}

variable (O ps sh Q) in
def Done (x : Except Abort (Batch × (ℕ → Except Abort (Step Batch)))) : Prop := Passes x fun x => ∃ k, Q k ∧
  let D := ((ps.places .signers).map fun j => ps.weight Fp j • sh j - (k j).1.batch.1).sum
  if ((ps.places .signers).map fun i => (k i).1.batch.check D).sum = 0 then ∃ b : ℕ → Batch, (∀ j ∈ ps.places .signers, x.2 j = .ok (.done (b j))) ∧
    ∀ ns msg c y, x.1.ch.sid.length < 2 ^ 61 → msg.length < 2 ^ 61 → (x.1.request O ns msg).1 = .ok (c, y) → OneBatch O b x.1 ns msg c y
  else ∀ j ∈ ps.places .signers, x.2 j = .error .MacCheck
/-- The two states have one key. -/
def Akin (s z : Blocking ε ω) : Prop := s.pk = z.pk
variable (O A E run ps sh Q) in
abbrev On := MoulinUnaided.Wire.Run.Runs O ps (fun j => blocking O (A j) run) (blocking O E run) (Done O ps sh Q)
variable (O A E run ps sh Q) in
abbrev Next' := Onward O ps (fun j => blocking O (A j) run) (blocking O E run) (Done O ps sh Q)
variable (O A E run ps sh Q) in
abbrev Either := Fork O ps (fun j => blocking O (A j) run) (blocking O E run) (Done O ps sh Q)
variable (hE : E.Shaped ps) (hA : ∀ j ∈ ps.places .all, (A j).Formed E ps.signers.length) (fine : ps.Fine) (old : ps.new = 0)
  {data : ℕ → List Bytes} {ch ch₁ : ℕ → Chan} {st : ℕ → Blocking ε ω} {c c₁ : Chan} {sc : Blocking ε ω} {nx : ℕ} {fs L own}
/-- The steps that open a round and keep the channels. -/
theorem onward (h : Read O ps fs data L own ch₁ c₁ nx) {x : ℕ → Except Abort (Round × Blocking ε ω)} {y fs' data' dc} {st' : ℕ → Blocking ε ω} {sc'}
    (hx : ∀ j ∈ ps.places .all, x j = .ok (⟨fs', data' j⟩, st' j) ∧ List.Forall₂ (Formed ps j) fs' (data' j)) (hy : y = .ok (⟨fs', dc⟩, sc'))
    (f : ∀ f ∈ fs', f.Fine ps) (snd : senders fs' ≠ .new) (on : On O A E run ps sh Q fs' data' (fun j => (ch₁ j).sent) st' c₁ sc' ((nx + 1) % 2 ^ 16)) :
    Next' O A E run ps sh Q (fun j => do let (r, s) ← x j; pure (.round r, ch₁ j, s)) (do let (r, s) ← y; pure (.round r, c₁, s)) :=
  ⟨fs', data', ch₁, st', c₁, sc', dc, _, fun j hj => .inl (by dsimp only; rw [(hx j hj).1]; rfl), .inl (by rw [hy]; rfl),
    h.core f snd fun j hj => (hx j hj).2, on⟩
theorem step_eq {s : Blocking ε ω} (h : ∀ k l b, s.phase ≠ .open k l b) (h' : s.phase ≠ .nonces) (ch l) :
    (blocking O E run).step ch s l = (do let (r, s) ← s.next O E run ch l; pure (.round r, ch, s)) := by
  cases e : s.phase <;> first | exact absurd e (h _ _ _) | exact absurd e h' | simp only [blocking, e]; rfl
theorem step_first {s : Blocking ε ω} (h : s.phase = .nonces) (ch : Chan) (l) : (blocking O E run).step ch s l =
    (do let (r, s') ← s.next O E run ({ ch with task := some s.task }.absorb O l) l; pure (.round r, { ch with task := some s.task }.absorb O l, s')) := by
  simp only [blocking, h]; rfl
include hE fine old
theorem none_handed {g : Gather} (e : g.fields = fs) (par : g.parties = ps) (h : ∀ f ∈ fs, ∀ o h, f.route ≠ .products o h) :
    Hands g ((blocking O E run).handOut c sc g.products) := fun f hf o held r => absurd r (h f (e ▸ hf) o held)
omit fine old in
theorem some_handed {g : Gather} (par : c.parties = ps) (p : g.parties = ps)
    (h : ∀ f ∈ g.fields, (∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h) :
    Hands g ((blocking O E run).handOut c sc g.products) := by
  show Hands g (E.handOut c.parties.signers.length g.products)
  rw [par]; exact hands_of hE p h
/-- The two rounds of the check on the loaded key. -/
theorem on_commit {k : ℕ → BlockKept} {pads : ℕ → Chan} {dg} {rnd : ℕ → Bytes} {bc} (q : Q k) (same : Alike ps dg pads) (task : c.task = none)
    (h : ∀ j ∈ ps.places .all, (∃ b, (st j).phase = .commit ⟨"load-open", some (rnd j)⟩ b ∧ Kin b bc) ∧ (rnd j).length = 64 ∧
      data j = [commit O c.sid (ps.number j) (ascii "load-open") (packMod ((pads j).pad O "check" [dg] (List.ofFn (coords
        ((k j).1.batch.check ((ps.places .signers).map fun j => ps.weight Fp j • sh j - (k j).1.batch.1).sum))))) (rnd j)])
    (ec : sc.phase = .commit ⟨"load-open", none⟩ bc) :
    On O A E run ps sh Q [echo "load-commit" [.bytes 81] .signers .signers] data ch st c sc nx := by
  have all := all_eq (ps := ps) old
  refine MoulinUnaided.Wire.Run.Runs.next fine old (fun g e p => none_handed hE fine old e p (by simp [echo])) fun L own ch₁ c₁ read sid => ?_
  have : Nonempty Batch := ⟨bc⟩
  choose! b hb kin using fun j hj => (h j hj).1
  let fs := [echo "load-open" [.bytes 64] .signers .signers]
  refine ⟨fs, fun j => [rnd j], ch₁, fun j => { st j with phase := .open ⟨"load-open", some (rnd j)⟩ { L with own := own j } (b j) }, c₁,
    { sc with phase := .open ⟨"load-open", none⟩ L bc }, [[]], _, fun j hj => .inl (by simp only [blocking, Blocking.next, hb j hj]; rfl),
    .inl (by simp only [blocking, Blocking.next, ec]; rfl), read.core (by simpa [fs] using fine_echo (by norm_num)) (by simp [fs, senders, echo])
      fun j hj => .cons (formed_plain (r := .echo _) nofun (fits_bytes (h j hj).2.1)) .nil, ?_⟩
  refine MoulinUnaided.Wire.Run.Runs.last fine old (fun g e p => none_handed hE fine old e p (by simp [fs, echo])) fun L' own' ch₂ c₂ read' sid' => ?_
  refine ⟨c₂, _, _, rfl, rfl, fun out ho => ⟨k, q, ?_⟩⟩
  have e j (hj : j ∈ ps.places .signers) := by
    have e := ho j (all ▸ hj)
    simp only [blocking] at e
    rw [settle_eq (l₀ := { L with own := own j }) (l := { L' with own := own' j }) (rnd := rnd) same read'.parties fun i hi => ⟨by
      rw [(read'.same j (all ▸ hj)).2.1, sid' read.task, sid task]
      exact (read.entry 0 _ rfl trivial i hi).trans (by rw [(h i (all ▸ hi)).2.2]; rfl), read'.entry 0 _ rfl trivial i hi⟩, check] at e
    exact e
  dsimp only
  split_ifs with sum
  · refine ⟨fun j => { b j with ch := { ch₂ j with task := none, next := 1 } }, fun j hj => by have := e j hj; rwa [if_pos sum] at this,
      fun ns msg c y l1 l2 r => ?_⟩
    have par : c₂.parties = ps := read'.par
    exact ⟨par ▸ fine, par ▸ old, par ▸ read'.alike, l1, l2, fun i hi => ⟨(read'.same i (par ▸ hi)).2.1, kin i (par ▸ hi)⟩, r⟩
  · exact fun j hj => by have := e j hj; rwa [if_neg sum] at this
theorem on_load {k : ℕ → BlockKept} {live : List Slot} {pads : ℕ → Chan} {dg} {rest : ℕ → List Fp} {x : Fetched} (q : Q k) (same : Alike ps dg pads)
    (h : ∀ j ∈ ps.places .all, (∃ me, (st j).phase = .load (me, live) ∧ me.batch = (k j).1.batch ∧ me.pub = x.pub ∧ Akin (st j) sc) ∧ (st j).coins.key .check ≠ none ∧
      (rest j).length = 768 * live.length ∧ data j = [packMod ((pads j).pad O "load" [dg, ps.lw O]
        (List.ofFn (authValues (ps.weight Fp j • sh j - (k j).1.batch.1)) ++ rest j))]) (ec : sc.phase = .load (x, live)) :
    On O A E run ps sh Q [.values (5895 + 768 * live.length)] data ch st c sc nx := by
  have all := all_eq (ps := ps) old
  refine MoulinUnaided.Wire.Run.Runs.next fine old (fun g e p => none_handed hE fine old e p (by simp [Field.values])) fun L own ch₁ c₁ read _ => ?_
  choose! me hme using fun j hj => (h j hj).1
  have len j (hj : j ∈ ps.places .signers) : (List.ofFn (authValues (ps.weight Fp j • sh j - (k j).1.batch.1)) ++ rest j).length =
      5895 + 768 * live.length := by rw [List.length_append, List.length_ofFn, (h j (all ▸ hj)).2.2.1]
  have D : authOf (L.values P 0) = ((ps.places .signers).map fun j => ps.weight Fp j • sh j - (k j).1.batch.1).sum := by
    rw [read.sums 0 _ _ _ rfl rfl rfl rfl fun j hj => ⟨(pad_length _).trans (len j hj), by rw [(h j (all ▸ hj)).2.2.2]; rfl⟩,
      total_pad same _ _ len, auth_total _ _ _ (by omega)]
  let δ j := (k j).1.batch.check ((ps.places .signers).map fun j => ps.weight Fp j • sh j - (k j).1.batch.1).sum
  let msg j r := commit O c₁.sid (ps.number j) (ascii "load-open") (packMod ((ch₁ j).pad O "check" [c₁.dg] (List.ofFn (coords (δ j))))) r
  let bc : Batch := ⟨⟨c₁.party, c₁.party ∧ c₁.place = 0, set.size, sc.pk, (authOf (L.values P 0)).1, c₁.parties.weight Fq c₁.place • sc.sq + x.pads.2⟩,
    { c₁ with task := none, next := 1 }, (List.range 238).map fun i => (live.find? (·.val = i)).map fun a =>
      ⟨chunk 768 ((L.values P 0).drop 5895) (live.idxOf a), liftVec set.size.lift₁ (x.pub a).1 0, x.attempt (c₁.party ∧ c₁.place = 0) sc.pk.A a⟩, sc.keyFile⟩
  have one j (hj : j ∈ ps.places .all) : ∃ s' r, (blocking O (A j) run).step (ch₁ j) (st j) { L with own := own j } =
      .ok (.round ⟨[echo "load-commit" [.bytes 81] .signers .signers], [msg j r]⟩, ch₁ j, s') ∧
      (∃ b, s'.phase = .commit ⟨"load-open", some r⟩ b ∧ Kin b bc) ∧ r.length = 64 := by
    obtain ⟨e1, e2, e3, e4, -⟩ := read.alike j hj
    obtain ⟨r, lr, e⟩ := start_ok (O := O) (ch := ch₁ j) (h j hj).2.1 "load-commit" "load-open" ((me j).batch.check (authOf (L.values P 0)))
    rw [step_eq (by simp [(hme j hj).1]) (by simp [(hme j hj).1])]
    simp only [Blocking.next, (hme j hj).1, Blocking.checkKey, e3, if_true, show Landed.values { L with own := own j } P 0 = L.values P 0 from rfl, e,
      ok_bind', pure_ok]
    rw [e1, e2, e4, (read.same j hj).2.1, D, (hme j hj).2.1]
    obtain ⟨-, -, pub, a3⟩ := hme j hj
    simp only [msg, δ]
    refine ⟨_, r, rfl, ⟨_, rfl, a3, ?_⟩, lr⟩
    simp only [bc, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    cases live.find? _
    exacts [.none, .some (by simp only [Fetched.attempt, show (st j).pk = sc.pk from a3, pub])]
  have : Nonempty (Blocking ε ω) := ⟨sc⟩
  choose! st' rnd h1 h2 h3 using one
  simp only [step_eq (s := sc) (by simp [ec]) (by simp [ec]), Blocking.next, ec, Blocking.checkKey, read.np, Checking.start, ok_bind', pure_ok, if_false]
  exact ⟨_, fun j => [msg j (rnd j)], ch₁, st', c₁, _, _, _, fun j hj => .inl (h1 j hj), .inl rfl, read.core (by simpa using fine_echo (by norm_num))
    (by simp [senders, echo]) fun j hj => .cons (formed_plain (r := .echo _) nofun (fits_bytes (by rw [commit_length, share_length]))) .nil,
    on_commit hE fine old (k := k) (rnd := rnd) q read.alike read.task (fun j hj => ⟨h2 j hj, h3 j hj, by simp only [msg, δ]⟩) (by simp only [bc, read.np])⟩
variable {rnds : ℕ → List Bytes}
variable (O ps sh rnds) in
/-- What a signer keeps until the loading round. -/
structure Keeps (z : Blocking ε ω) (sid : Bytes) (j r : ℕ) (s : Blocking ε ω) : Prop where
  (before : Before O ps sid 3 rnds j r s.prep s.coins) (share : s.sh = sh j ∧ Akin s z) (dither : s.coins.key .dither ≠ none) (check : s.coins.key .check ≠ none)
include hA
theorem final_next {k : ℕ → BlockKept} {w : ℕ → ω} {kc wc} (q : Q k) (live : ∀ j ∈ ps.places .signers, (k j).2 = kc.2 ∧ (k j).1.pub = kc.1.pub) (few : kc.2.length ≤ 238) :
    ∀ (m r : ℕ), r + m = 5 → ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Blocking ε ω} {sc : Blocking ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Keeps O ps sh rnds sc c₁.sid j r (st j)) → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 3 rnds l) →
      ((r = 1 ∨ r = 3) → ∀ i ∈ ps.places .signers, L.entry 0 i = (rnds i).getD ((r + 1) / 2) []) →
      Either O A E run ps sh Q (fun j => do let (x, s) ← (st j).final O (A j) (ch₁ j) { L with own := own j } r (k j) (w j); pure (.round x, ch₁ j, s))
        (do let (x, s) ← sc.final O E c₁ L r kc wc; pure (.round x, c₁, s)) := by
  have all := all_eq (ps := ps) old
  intro m
  induction m with
  | zero =>
    rintro _ rfl fs data L own ch₁ c₁ nx st sc read keeps - -
    have one j (hj : j ∈ ps.places .all) : ∃ me rest, (me.batch = (k j).1.batch ∧ me.pub = (k j).1.pub) ∧ rest.length = 768 * kc.2.length ∧
        (st j).final O (A j) (ch₁ j) { L with own := own j } 5 (k j) (w j) = .ok (⟨[.values (5895 + 768 * kc.2.length)],
          [packMod ((ch₁ j).pad O "load" [c₁.dg, ps.lw O] (List.ofFn (authValues (ps.weight Fp j • sh j - (k j).1.batch.1)) ++ rest))]⟩,
          { st j with coins := (st j).coins.erase .dither, phase := .load (me, kc.2) }) := by
      obtain ⟨e1, e2, e3, e4, -⟩ := read.alike j hj
      obtain ⟨d, ed⟩ := Option.ne_none_iff_exists'.1 (keeps j hj).dither
      obtain ⟨me, em, eb⟩ : ∃ me, (st j).loadedShares O (ch₁ j) (k j) = .ok me ∧ me.batch = (k j).1.batch ∧ me.pub = (k j).1.pub := by
        simp only [Blocking.loadedShares, ed, due]; split_ifs <;> exact ⟨_, rfl, rfl, rfl⟩
      simp only [Blocking.final, if_true, Blocking.load, e3, em, ok_bind', pure_ok, first_load, e1, e2, e4, (keeps j hj).share.1, eb.1, (live j (all ▸ hj)).1]
      refine ⟨me, _, eb, ?_, rfl⟩
      simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    choose! me rest h1 h2 h3 using one
    refine .inl <| onward read (fun j hj => ⟨h3 j hj, .cons ?_ .nil⟩) (dc := _) (sc' := { sc with phase := .load kc })
      (by simp only [Blocking.final, if_true, Blocking.load, read.np]; rfl)
      (by simpa using fine_values (by omega)) (by simp [senders, Field.values])
      (on_load hE fine old q read.alike (x := kc.1) (fun j hj => ⟨⟨_, rfl, (h1 j hj).1, (h1 j hj).2.trans (live j (all ▸ hj)).2, (keeps j hj).share.2⟩,
        by simpa [Coins.erase] using (keeps j hj).check, h2 j hj, rfl⟩) rfl)
    have := formed_values (ps := ps) (j := j) ((ch₁ j).pad O "load" [c₁.dg, ps.lw O] (List.ofFn (authValues (ps.weight Fp j • sh j - (k j).1.batch.1)) ++ rest j))
    rwa [pad_length, List.length_append, List.length_ofFn, h2 j hj] at this
  | succ m ih =>
    intro r hr fs data L own ch₁ c₁ nx st sc read keeps listed entries
    have one j (hj : j ∈ ps.places .all) := by
      obtain ⟨e1, e2, e3, -⟩ := read.alike j hj
      have := final_party (O := O) hE (hA j hj) (ch := ch₁ j) (n := 3) (rnds := rnds) (r := r) (p := (st j).prep) (c := (st j).coins) (w := w j)
        (l := { L with own := own j }) le_rfl (by omega) e1 e3 (e2.symm ▸ all ▸ hj) (by rw [e2, (read.same j hj).2.1]; exact (keeps j hj).before) entries
      rw [e2, (read.same j hj).2.1] at this
      exact this
    have : Nonempty (MoulinUnaided.Wire.Prep ε) := ⟨.start⟩
    have : Nonempty Coins := ⟨.empty⟩
    obtain ⟨pc, cc, dc, ec, el⟩ := final_coordinator (O := O) (E := E) (r := r) (c := sc.coins) (w := wc) (l := L) le_rfl read.par read.np listed
      fun e => by subst e; exact entries (.inl rfl)
    have ne : r ≠ 5 := by omega
    refine (parties_or (G := Done O ps sh Q) (fun j hj => (one j hj).imp (fun ⟨a, e, t⟩ => ⟨a, by simp only [Blocking.final, if_neg ne, e]; rfl, t⟩) id)
      (fun j _ ⟨_, _, _, e, _⟩ => ⟨_, _, _, by simp only [Blocking.final, if_neg ne, e, ok_bind', pure_ok]; rfl⟩)
      (.inl (by simp only [Blocking.final, if_neg ne, ec, ok_bind', pure_ok]; rfl))).elim .inr fun one => ?_
    choose! p' c' d h1 h2 h3 h4 h5 h6 using one
    refine .inl <| onward read (st' := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) }) (fun j hj => ⟨by
        simp only [Blocking.final, if_neg ne, h1 j hj, ok_bind', pure_ok], h2 j hj⟩)
      (sc' := { sc with prep := pc, coins := cc, phase := .final r kc wc }) (dc := dc) (by simp only [Blocking.final, if_neg ne, ec, ok_bind', pure_ok])
      (fun f hf => ((check_fine hE r).1 f hf).1) (check_fine hE r).2 ?_
    refine MoulinUnaided.Wire.Run.Runs.step fine old (fun g e p => some_handed hE read.par p fun f hf => ((check_fine hE r).1 f (e ▸ hf)).2) fun L' own' ch₂ c₂ read' sid => ?_
    have := ih (r + 1) (by omega) (st := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) })
      (sc := { sc with prep := pc, coins := cc, phase := .final r kc wc }) read' (fun j hj => sid read.task ▸ ⟨h3 j hj, (keeps j hj).share,
        (h5 j hj).symm ▸ (keeps j hj).dither, (h6 j hj).symm ▸ (keeps j hj).check⟩) (by rw [sid read.task]; exact el ▸ listed) fun e i hi => by
        have r02 : r = 0 ∨ r = 2 := by omega
        rw [← h4 i (all ▸ hi) r02]
        rcases r02 with rfl | rfl <;> exact read'.entry 0 _ rfl trivial i hi
    exact this
theorem proceed_next {x : ℕ → Steps (BlockKept × ω)} {y} (along : Along (ps.places .signers)
      (fun k x => (∀ j ∈ ps.places .signers, (k j).1.2 = x.1.2 ∧ (k j).1.1.pub = x.1.1.pub) ∧ x.1.2.length ≤ 238 ∧ Q fun j => (k j).1) x y) :
    ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Blocking ε ω} {sc : Blocking ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Keeps O ps sh rnds sc c₁.sid j 0 (st j)) → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 3 rnds l) →
      Either O A E run ps sh Q (fun j => do let (r, s) ← (st j).proceed O (A j) (ch₁ j) { L with own := own j } (x j); pure (.round r, ch₁ j, s))
        (do let (r, s) ← sc.proceed O E c₁ L y; pure (.round r, c₁, s)) := by
  have all := all_eq (ps := ps) old
  induction along with
  | @done s b z hs e =>
    intro fs data L own ch₁ c₁ nx st sc read keeps listed
    exact (final_next (run := run) hE hA fine old (w := fun j => (b j).2) (wc := z.2) e.2.2 e.1 e.2.1 5 0 rfl read keeps listed (by omega)).congr
      (fun j hj => by dsimp only; rw [hs j (all ▸ hj)]; rfl) rfl
  | stop t => exact fun _ _ _ => .inr (.inl ⟨_, rfl, t⟩)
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
    refine MoulinUnaided.Wire.Run.Runs.step fine old (fun g e p => none_handed hE fine old e p (by simp [Field.values])) fun L' own' ch₂ c₂ read' sid => ?_
    have sums : L'.values P 0 = total (ps.places .signers) v u.length := by
      rw [read'.sums 0 _ _ (fun j => (ch₁ j).pad O "prep" [le 2 nx, c₁.dg] (v j)) rfl rfl rfl rfl fun j hj =>
        ⟨(pad_length _).trans (hs j hj).2, by rw [← pend j (all ▸ hj)]; rfl⟩, total_pad read.alike _ _ fun j hj => (hs j hj).2]
    have := ih (st := fun j => { st j with phase := .program (next j) }) (sc := { sc with phase := .program on }) read'
      (fun j hj => sid read.task ▸ ⟨(keeps j hj).before, (keeps j hj).share, (keeps j hj).dither, (keeps j hj).check⟩) (sid read.task ▸ listed)
    rw [← show total _ v _ = List.ofFn _ from rfl, ← sums] at this
    exact this
omit hA hE fine old
omit set in
/-- The reply to the nonces fixes sid on the task T. -/
theorem named (h : Read O ps fs data L own ch₁ c₁ nx) (T) : Read O ps fs data L own
    (fun j => { ch₁ j with task := some T }.absorb O { L with own := own j }) ({ c₁ with task := some T }.absorb O L) nx :=
  ⟨h.fields, h.parties, fun j hj => let ⟨a, b, d, _, k⟩ := h.alike j hj; ⟨a, b, d, rfl, k⟩, h.par, h.np, rfl,
    fun j hj => ⟨rfl, rfl, (h.same j hj).2.2⟩, h.common, h.entry, h.sums, h.count, h.routed⟩
omit set in
set_option maxHeartbeats 800000 in
theorem ends [set : Grade] : Ends := by
  rintro ε ω O A E run ps ch c s z y Q S hE hA along ⟨fine, old, same, par, np, task, begun⟩ ⟨phc, ph⟩
  have all := all_eq (ps := ps) old
  replace hA j (hj : j ∈ ps.places .all) := hA j (show j ∈ ps.places .signers from all ▸ hj)
  have akin j (hj : j ∈ ps.places .all) : Akin (s j) z := (ph j (show j ∈ ps.places .signers from all ▸ hj)).2.2
  have tasks j (hj : j ∈ ps.places .all) := (ph j (show j ∈ ps.places .signers from all ▸ hj)).2.1
  replace ph j (hj : j ∈ ps.places .all) := (ph j (show j ∈ ps.places .signers from all ▸ hj)).1
  have : Nonempty (MoulinUnaided.Wire.Prep ε) := ⟨.start⟩
  have : Nonempty Coins := ⟨.empty⟩
  have notNew {j} (hj : j ∈ ps.places .all) : ¬ ps.IsNew j := by simpa [Parties.places, Parties.IsNew, old] using hj
  suffices On O A E run ps (fun j => (s j).sh) Q (nonces .signers) (fun j => [y j]) ch s c z 1 by
    obtain ⟨n, e⟩ := this ⟨same, par, np, by simpa [nonces] using fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)),
      by simp [nonces, senders, plain], fun j hj => ⟨(begun j hj).1, fun e => absurd e task, (begun j hj).2.1⟩,
      fun j hj => .cons (formed_plain nofun (fits_bytes (begun j hj).2.2.2)) .nil⟩ (fun j => some ⟨ch j, s j, ⟨nonces .signers, [y j]⟩⟩) y
      fun j hj => ⟨rfl, by
        obtain ⟨e1, e2, -⟩ := same j hj
        simp [Chan.message, nonces, plain, e1, e2, show j ∈ ps.places .signers from all ▸ hj]⟩
    refine ⟨n, ?_⟩
    rw [opens, par]; exact e
  /- The nonces come back, and the upload goes out. -/
  refine MoulinUnaided.Wire.Run.Runs.next fine old (fun g e p => none_handed hE fine old e p (by simp [nonces, plain])) fun L own ch₀ c₀ read₀ _ => ?_
  have read := named read₀ z.task
  generalize ec₁ : ({ c₀ with task := some z.task } : Chan).absorb O L = c₁ at read
  generalize ech₁ : (fun j => ({ ch₀ j with task := some z.task } : Chan).absorb O { L with own := own j }) = ch₁ at read
  have f1 := engine_round hE .upload (f := [commitments 3 .signers .signers]) (by
    simpa using ⟨fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩)
  have one j (hj : j ∈ ps.places .all) : ∃ (p : MoulinUnaided.Wire.Prep ε) (k : Coins) (x : Bytes) (d : List Bytes),
      (s j).next O (A j) run (ch₁ j) { L with own := own j } = .ok (⟨[commitments 3 .signers .signers] ++ E.fields .upload ps.signers.length, x :: d⟩,
        { s j with coins := k, prep := p, phase := .upload }) ∧
      List.Forall₂ (Formed ps j) ([commitments 3 .signers .signers] ++ E.fields .upload ps.signers.length) (x :: d) ∧ (∀ t, k.key t ≠ none) ∧
      (∃ e, p.engine = some e ∧ Uploaded (A j) E ps.signers.length e) ∧ ∀ ι < 3, (uncommit O c₁.sid (ps.number j) (tossName (ι + 1)) ((x.drop (128 * ι)).take 128) (p.rnds.getD ι []) 64).isSome ∧
        (p.rnds.getD ι []).length = 64 := by
    obtain ⟨e1, e2, e3, -⟩ := read.alike j hj
    obtain ⟨u, eu⟩ := Option.ne_none_iff_exists'.1 (begun j hj).2.2.1
    let k : Coins := ⟨(s j).coins.hk, none, fun t => some ((O.prf (s j).coins.hk (purpose "coins") [u, (ch₁ j).sid, t.title]).first 64)⟩
    obtain ⟨x, r, et, lx, opens⟩ := tossing_ok (O := O) (ch := ch₁ j) (c := k) nofun 3
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₁ j) (c := k) nofun
    have formed := List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .listed) nofun (fits_many lx))
      (formed_engine hE (notNew hj) ((hA j hj).early (ch₁ j).crs ps.signers j f).1)
    rw [e1, e2, (read.same j hj).2.1] at opens
    refine ⟨{ (s j).prep with rnds := r, engine := some ((A j).upload (ch₁ j).crs ps.signers j f).1, fresh := ((A j).upload (ch₁ j).crs ps.signers j f).2.2 },
      k, x, _, ?_, formed, fun _ => Option.some_ne_none _, ⟨_, rfl, ((hA j hj).early ..).2⟩, opens⟩
    simp only [Blocking.next, ph j hj, e3, if_true, Coins.derive, eu, due, ok_bind', pure_ok, Prep.upload, Batching.opening, (hA j hj).fields]
    rw [et, ok_bind', ef, ok_bind', e1, e2]
    dsimp only [ok_bind', pure_ok]
    exact ok_round formed _
  choose! p₁ k₁ x₁ d₁ h1 h2 h3 h4 h5 using one
  let rnds j := (p₁ j).rnds
  suffices h : On O A E run ps (fun j => (s j).sh) Q _ (fun j => x₁ j :: d₁ j) (fun j => (ch₁ j).sent)
      (fun j => { s j with coins := k₁ j, prep := p₁ j, phase := .upload }) c₁ { z with phase := .upload } ((1 + 1) % 2 ^ 16) by
   obtain ⟨fs', data', ch', st', c', sc', dc, nx', a1, a2⟩ := onward (run := run) (sh := fun j => (s j).sh) (Q := Q) read
    (fun j hj => ⟨h1 j hj, h2 j hj⟩) (y := z.next O E run c₁ L) (sc' := { z with phase := .upload }) (dc := _)
    (by simp only [Blocking.next, phc, read.np, Batching.opening, read.par]; rfl) (fun f hf => (f1.1 f hf).1) f1.2 h
   exact ⟨fs', data', ch', st', c', sc', dc, nx', fun j hj => by
      dsimp only; rw [step_first (ph j hj), tasks j hj, congrFun ech₁ j]; exact a1 j hj, by rw [step_first phc, ec₁]; exact a2.1, a2.2⟩
  /- The upload comes back, and the key step goes out. -/
  refine MoulinUnaided.Wire.Run.Runs.next fine old (fun g e p => some_handed hE read.par p fun f hf => (f1.1 f (e ▸ hf)).2) fun L₁ own₁ ch₂ c₂ read₁ sid₁ => ?_
  replace sid₁ := sid₁ read.task
  have opens (o) : Opens O ps c₂.sid 3 rnds { L₁ with own := o } := ⟨read₁.parties, ⟨_, by rw [read₁.fields]; rfl, rfl⟩, fun i hi ι hι => by
    rw [sid₁, show Landed.entry { L₁ with own := o } 0 i = x₁ i from read₁.entry 0 _ rfl trivial i hi]; exact h5 i (all ▸ hi) ι hι⟩
  have f2 := engine_round hE .jointKey (f := [tossing' 1 .signers .signers]) (by
    simpa using ⟨fine_plain (r := .echo _) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩)
  have two j (hj : j ∈ ps.places .all) : ∃ (e : ε) (d : List Bytes),
      Blocking.next O (A j) run (ch₂ j) { s j with coins := k₁ j, prep := p₁ j, phase := .upload } { L₁ with own := own₁ j } =
        .ok (⟨[tossing' 1 .signers .signers] ++ E.fields .jointKey ps.signers.length, (rnds j).getD 0 [] :: d⟩, { s j with
          coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e }, phase := .key }) ∧
      List.Forall₂ (Formed ps j) ([tossing' 1 .signers .signers] ++ E.fields .jointKey ps.signers.length) ((rnds j).getD 0 [] :: d) ∧
      ∀ l i t f, Passes ((A j).multiply e l i t f) (E.Sends ps.signers.length .multiply ·.2.1) := by
    obtain ⟨e1, e2, e3, -⟩ := read₁.alike j hj
    obtain ⟨e, ee, up⟩ := h4 j hj
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₂ j) (h3 j hj .early)
    simp only [Blocking.next, e3, if_true, Prep.key, ee, due, ef, ok_bind', pure_ok, Batching.opening, e1, (hA j hj).fields]
    have formed (pad) := List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .echo (tossName 1)) nofun
      (fits_bytes (h5 j hj 0 (by omega)).2)) (formed_engine hE (notNew hj) (up { L₁ with own := own₁ j } 1 f pad).1)
    exact ⟨_, _, ok_round (formed _) _, formed _, (up ..).2⟩
  have : Nonempty ε := ⟨(E.upload none [] 0 default).1⟩
  choose! e₂ d₂ g1 g2 g3 using two
  refine onward read₁ (fun j hj => ⟨g1 j hj, g2 j hj⟩) (dc := _) (sc' := { z with prep := { z.prep with listed := some (L₁, 0) }, phase := .key })
    (by simp only [Blocking.next, Bool.false_eq_true, if_false, read₁.np, Batching.opening, read₁.par]; rfl) (fun f hf => (f2.1 f hf).1) f2.2 ?_
  /- The key step comes back, and the products go out. -/
  refine MoulinUnaided.Wire.Run.Runs.step fine old (fun g e p => some_handed hE read₁.par p fun f hf => (f2.1 f (e ▸ hf)).2) fun L₂ own₂ ch₃ c₃ read₂ sid₂ => ?_
  replace sid₂ := sid₂ read₁.task
  have f3 := engine_round hE .multiply (f := []) nofun
  obtain ⟨t, et⟩ := coin_ok (O := O) (ch := c₃) (n := 3) (rnds := rnds) (p := { z.prep with listed := some (L₁, 0) })
    ⟨_, rfl, by rw [sid₂]; exact opens L₁.own⟩ (ι := 0) (by omega) (l := L₂) fun i hi => read₂.entry 0 _ rfl trivial i hi
  let x₃ j := Blocking.next O (A j) run (ch₃ j) { s j with
    coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₂ j) }, phase := .key } { L₂ with own := own₂ j }
  have three j (hj : j ∈ ps.places .all) : (∃ a, x₃ j = .error a ∧ Tested a) ∨ ∃ (e : ε) (d : List Bytes) (v : List Fp), x₃ j =
        .ok (⟨[] ++ E.fields .multiply ps.signers.length, d⟩, { s j with
          coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e, products := v }, phase := .products t }) ∧
      List.Forall₂ (Formed ps j) ([] ++ E.fields .multiply ps.signers.length) d := by
    obtain ⟨e1, e2, e3, -⟩ := read₂.alike j hj
    have et : ({ p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₂ j) } : MoulinUnaided.Wire.Prep ε).coin O (ch₃ j)
        { L₂ with own := own₂ j } 1 = .ok t := by
      rw [← et, Prep.coin, Prep.coin, (read₂.same j hj).2.1]; rfl
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₃ j) (h3 j hj .early)
    rcases (g3 j hj { L₂ with own := own₂ j } 1 t f).or with ⟨a, ex, ta⟩ | ⟨x, ex, fit⟩ <;>
      simp only [x₃, Blocking.next, e3, if_true, Prep.multiply, et, due, ef, ex, ok_bind', pure_ok, Batching.opening, e1,
        (hA j hj).fields]
    · exact .inl ⟨a, rfl, ta⟩
    have formed := formed_engine hE (notNew hj) fit
    exact .inr ⟨_, _, _, ok_round formed _, formed⟩
  refine (parties_or (G := Done O ps (fun j => (s j).sh) Q) (x := fun j => do let (r, s) ← x₃ j; pure (.round r, ch₃ j, s))
    (fun j hj => (three j hj).imp (fun ⟨a, e, t⟩ => ⟨a, by rw [e]; rfl, t⟩) id) (fun j _ ⟨_, _, _, e, _⟩ => ⟨_, _, _, by rw [e]; rfl⟩)
    (.inl (by simp only [blocking, Blocking.next, Bool.false_eq_true, if_false, read₂.np, show Prep.coin _ _ _ _ 1 = _ from et]; rfl))).elim .inr fun three => ?_
  choose! e₃ d₃ v₃ i1 i2 using three
  refine .inl <| onward read₂ (fun j hj => ⟨i1 j hj, i2 j hj⟩) (dc := _) (sc' := { z with prep := { z.prep with listed := some (L₁, 0) }, phase := .products t })
    (by simp only [Blocking.next, Bool.false_eq_true, if_false, read₂.np, Batching.opening, read₂.par, show Prep.coin _ _ _ _ 1 = _ from et]; rfl) (fun f hf => (f3.1 f hf).1) f3.2 ?_
  /- The products come back, and the program begins. -/
  refine MoulinUnaided.Wire.Run.Runs.step fine old (fun g e p => some_handed hE read₂.par p fun f hf => (f3.1 f (e ▸ hf)).2) fun L₃ own₃ ch₄ c₄ read₃ sid₃ => ?_
  replace sid₃ := sid₃ read₂.task
  let y₄ j := Prep.takeProducts (A j) (ch₄ j)
    { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₃ j), products := v₃ j } { L₃ with own := own₃ j } 0
  have four j (hj : j ∈ ps.places .all) : ∃ (e : ε) (v : List Fp), (∃ a, y₄ j = .error a ∧ Tested a) ∨
      y₄ j = .ok { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e, products := v } := by
    rcases ((hA j hj).projected (e₃ j) { L₃ with own := own₃ j } 0).or with ⟨a, ex, ta⟩ | ⟨x, ex, -⟩ <;>
      simp only [y₄, Prep.takeProducts, (read₃.alike j hj).2.2.1, if_true, due, ex, ok_bind', pure_ok]
    exacts [⟨e₃ j, [], .inl ⟨a, rfl, ta⟩⟩, ⟨_, _, .inr rfl⟩]
  choose! e₄ v₄ j1 using four
  refine Fork.congr (y' := _) (Fork.masked (proceed_next (run := run) (sh := fun j => (s j).sh) (rnds := rnds) hE hA fine old
    (along t (fun j => (p₁ j).fresh) v₄ (L₃.values P 0)) read₃ (st := fun j => { s j with
      coins := k₁ j, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some (e₄ j), products := [] }, phase := .products t })
    (sc := { z with prep := { z.prep with listed := some (L₁, 0), products := [] }, phase := .products t })
    (fun j hj => ⟨⟨⟨_, rfl, by rw [sid₃, sid₂]; exact opens _⟩, rfl, fun _ => h3 j hj _, fun _ => nofun, nofun⟩, ⟨rfl, akin j hj⟩, h3 j hj _, h3 j hj _⟩)
    ⟨_, rfl, by rw [sid₃, sid₂]; exact opens L₁.own⟩) (f := fun j p => (ch₄ j, p.2)) fun j hj => ?_) (fun _ _ => rfl) ?_
  · obtain ⟨-, e2, e3, -⟩ := read₃.alike j hj
    rcases j1 j hj with ⟨a, e, ta⟩ | e <;> simp only [y₄] at e <;> simp only [blocking, Blocking.next, Bool.false_eq_true, if_false, e, ok_bind', e3, e2, if_true]
    exacts [.inr ⟨a, rfl, ta⟩, .inl rfl]
  · simp only [blocking, Blocking.next, Bool.false_eq_true, if_false, Prep.takeProducts, read₃.np, ok_bind', pure_ok]
theorem begin_ok : Begin := fun ε ω => by
  let k : Coins := ⟨[], some [], fun _ => none⟩
  let z : Blocking ε ω := ⟨[], ⟨0, 0, 0⟩, [], 0, 0, k, .start, .nonces, none⟩
  let ch (p : Bool) (i : ℕ) : Chan := ⟨⟨false, [1, 2], 0⟩, i, fun _ => [], [], [], p, some [], 1, none⟩
  exact ⟨⟨false, [1, 2], 0⟩, ch true, ch false 0, fun _ => z, z, fun _ => List.replicate 64 0, rfl,
    ⟨by simp [Parties.Fine], rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, by simp [ch], by simp [ch],
      fun _ _ => ⟨rfl, rfl, by simp [z, k], by simp⟩⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
end Refine.MoulinBlock.Honest
