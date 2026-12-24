import Refine.MoulinUnaided.Proof.HonestBatch
/-! # An honest key generation, from the program on -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {ε ω : Type} {O : Calls} {expand : Rho → Mat} {K : Kem} {A : ℕ → Engine ε ω} {E : Engine ε ω} {R : KeyRun ω} {ps : Parties} {N : Com}

variable (ps) in
def Ended : Except Abort (Group × (ℕ → Except Abort (Step Share))) → Prop
  | .ok (G, out) => ∀ j ∈ ps.places .signers, ∃ x, out j = .ok (.done x) ∧ x.group.pk = G.pk
  | .error a => Tested a
variable (O expand K A E R ps) in
abbrev Go := Runs O ps (fun j => making O expand K (A j) R) (making O expand K E R) (Ended ps)
variable (O expand K A E R ps) in
abbrev Ahead := Onward O ps (fun j => making O expand K (A j) R) (making O expand K E R) (Ended ps)
variable (O expand K A E R ps) in
abbrev Branch := Fork O ps (fun j => making O expand K (A j) R) (making O expand K E R) (Ended ps)
variable (fine : ps.Fine) (old : ps.new = 0)
  {data : ℕ → List Bytes} {ch ch₁ : ℕ → Chan} {st : ℕ → Making ε ω} {c c₁ : Chan} {sc : Making ε ω} {nx : ℕ} {fs L own}
theorem ahead (h : Read O ps fs data L own ch₁ c₁ nx) {x : ℕ → Except Abort (Next × Chan × Making ε ω)} {y fs' data' dc} {st' : ℕ → Making ε ω} {sc'}
    (hx : ∀ j ∈ ps.places .all, Goes (x j) ⟨fs', data' j⟩ (ch₁ j) (st' j) ∧ List.Forall₂ (Formed ps j) fs' (data' j)) (hy : Goes y ⟨fs', dc⟩ c₁ sc')
    (f : ∀ f ∈ fs', f.Fine ps) (snd : senders fs' ≠ .new) (on : Go O expand K A E R ps fs' data' (fun j => (ch₁ j).sent) st' c₁ sc' ((nx + 1) % 2 ^ 16)) :
    Ahead O expand K A E R ps x y := ⟨fs', data', ch₁, st', c₁, sc', dc, _, fun j hj => (hx j hj).1, hy, h.core f snd fun j hj => (hx j hj).2, on⟩
theorem plain_hands {g : Gather} (e : g.fields = fs) (h : ∀ f ∈ fs, ∀ o h, f.route ≠ .products o h) (x) : Hands g x :=
  fun f hf o held r => absurd r (h f (e ▸ hf) o held)
theorem Read.bind (h : Read O ps fs data L own ch₁ c₁ nx) (g) : Read O ps fs data L own (fun j => (ch₁ j).bind O g) (c₁.bind O g) nx :=
  ⟨h.fields, h.parties, fun j hj => let ⟨a, b, d, e, k⟩ := h.alike j hj; ⟨a, b, d, by simp only [Chan.bind, e], k⟩, h.par, h.np, h.task, h.same,
    h.common, h.entry, h.sums, h.count, h.routed⟩
theorem Read.tossed (h : Read O ps fs data L own ch₁ c₁ nx) (g) : Read O ps fs data L own (fun j => (ch₁ j).tossed O g) (c₁.tossed O g) nx :=
  ⟨h.fields, h.parties, fun j hj => let ⟨a, b, d, e, k⟩ := h.alike j hj; ⟨a, b, d, by simp only [Chan.tossed, e], k⟩, h.par, h.np, h.task, h.same,
    h.common, h.entry, h.sums, h.count, h.routed⟩
/-- The commitment of signer j to its padded check share. -/
def bound (O : Calls) (ps : Parties) (sid dg : Bytes) (ch : ℕ → Chan) (b : String) (δ : ℕ → F) (rnd : ℕ → Bytes) (j : ℕ) : Bytes :=
  commit O sid (ps.number j) (ascii b) (packMod ((ch j).pad O "check" [dg] (List.ofFn (coords (δ j))))) (rnd j)
theorem started (h : Read O ps fs data L own ch₁ c₁ nx) {k : ℕ → Coins} (key : ∀ j ∈ ps.places .all, (k j).key .check ≠ none) (a b : String) (δ : ℕ → F) :
    ∃ rnd : ℕ → Bytes, ∀ j ∈ ps.places .all, (rnd j).length = 64 ∧ Checking.start O (ch₁ j) a b (some (k j, δ j)) =
      .ok (⟨b, some (rnd j)⟩, ⟨[echo a [.bytes 81] .signers .signers], [bound O ps c₁.sid c₁.dg ch₁ b δ rnd j]⟩) := by
  choose! rnd h1 h2 using fun j (hj : j ∈ ps.places .all) => start_ok (O := O) (ch := ch₁ j) (key j hj) a b (δ j)
  refine ⟨rnd, fun j hj => ⟨h1 j hj, ?_⟩⟩
  obtain ⟨e1, e2, -, e4, -⟩ := h.alike j hj
  rw [h2 j hj, e1, e2, e4, (h.same j hj).2.1]; rfl
theorem formed_bound {sid dg b δ rnd j a} : List.Forall₂ (Formed ps j) [echo a [.bytes 81] .signers .signers] [bound O ps sid dg ch b δ rnd j] :=
  .cons (formed_plain (r := .echo _) nofun (fits_bytes (by rw [bound, commit_length, share_length]))) .nil
theorem sane_mod {m n} (hm : m = Moulin.P ∨ m = q) (h : n ≤ 2 ^ 20) : (Form.mod m n).Sane := by
  rcases hm with rfl | rfl <;> simp only [Form.Sane, Form.mod, bitsOf_P, bitsOf_q] <;> simp only [Moulin.P, q] <;> omega
theorem fine_all {n} (h : n ≤ 2 ^ 20) : (toAll n).Fine ps := fine_plain (r := .summed) nofun (by simp) (by simpa using sane_mod (.inl rfl) h)
theorem formed_all {j n} {v : List Fp} (h : v.length = n) : Formed ps j (toAll n) (packMod v) := formed_plain (r := .summed) nofun (h ▸ fits_pack v)
/-- A holder in key generation. -/
def Gen (N : Com) (s : Making ε ω) : Prop := s.old = none ∧ s.new = N
include fine old
theorem go_stored {G : Group} (h : ∀ j ∈ ps.places .all, ∃ G' x, (st j).phase = .stored G' (some x) ∧ x.group.pk = G.pk) (hc : ∃ z, sc.phase = .stored G z) :
    Go O expand K A E R ps (stored .signers).fields data ch st c sc nx := by
  refine Runs.last fine old (fun g e _ => plain_hands e (by simp [stored, echo]) _) fun L own ch₁ c₁ read _ => ?_
  obtain ⟨z, e⟩ := hc
  refine ⟨c₁, sc, G, by simp only [making, Making.step, e]; rfl, by simp only [making, e], fun out ho j hj => ?_⟩
  obtain ⟨G', x, e, pk⟩ := h j (all_eq old ▸ hj)
  have := ho j (all_eq old ▸ hj)
  simp only [making, Making.step, e, pure_ok] at this
  exact ⟨x, this, pk⟩
variable {x : ℕ → KeyKept} {xc : KeyKept} {u : Sums} {sd : LateSeed} {pads : ℕ → Chan} {dg : Bytes} {δ : ℕ → F} {rnd : ℕ → Bytes}
/-- The check on the last opening, the tests of the key and the stored shares. -/
theorem go_claims {Y : Landed} {oy : ℕ → List Bytes} (same : Alike ps dg pads) (task : c.task = none)
    (h : ∀ j ∈ ps.places .all, Gen N (st j) ∧ (st j).phase = .claimsCommit (x j) u sd { Y with own := oy j } ⟨"key-open", some (rnd j)⟩ ∧
      (rnd j).length = 64 ∧ data j = [bound O ps c.sid dg pads "key-open" δ rnd j])
    (hc : Gen N sc ∧ sc.phase = .claimsCommit xc u sd Y ⟨"key-open", none⟩) :
    Go O expand K A E R ps [echo "key-commit" [.bytes 81] .signers .signers] data ch st c sc nx := by
  have all := all_eq (ps := ps) old
  refine Runs.next fine old (fun g e _ => plain_hands e (by simp [echo]) _) fun L own ch₁ c₁ read sid => ?_
  refine ahead read (fs' := [echo "key-open" [.bytes 64] .signers .signers]) (data' := fun j => [rnd j])
    (st' := fun j => { st j with phase := .claimsOpen (x j) u sd { Y with own := oy j } ⟨"key-open", some (rnd j)⟩ { L with own := own j } })
    (fun j hj => ⟨.inl (by simp only [making, Making.step, Making.next, (h j hj).2.1, Making.gen, (h j hj).1.1]; rfl),
      .cons (formed_plain (r := .echo _) nofun (fits_bytes (h j hj).2.2.1)) .nil⟩) (dc := _)
    (sc' := { sc with phase := .claimsOpen xc u sd Y ⟨"key-open", none⟩ L }) (.inl (by simp only [making, Making.step, Making.next, hc.2, Making.gen, hc.1.1]; rfl))
    (by simpa using fine_echo (by norm_num)) (by simp [senders, echo]) ?_
  refine Runs.either fine old (fun g e _ => plain_hands e (by simp [echo]) _) fun L' own' ch₂ read' _ => ?_
  have sid' : (c₁.absorb O L').sid = c.sid := by simp only [Chan.absorb, read.task, sid task]
  generalize c₁.absorb O L' = c₂ at *
  have settle j (hj : j ∈ ps.places .all) : Checking.settle O ⟨"key-open", some (rnd j)⟩ (ch₂ j).sid { L with own := own j } { L' with own := own' j } =
      check .MacCheck (((ps.places .signers).map δ).sum = 0) :=
    settle_eq (rnd := rnd) same read'.parties (fun i hi => ⟨by
      rw [(read'.same j hj).2.1, sid']
      exact (read.entry 0 _ rfl trivial i hi).trans (by rw [(h i (all ▸ hi)).2.2.2]; rfl), read'.entry 0 _ rfl trivial i hi⟩) _
  let v := Y.values P 0
  by_cases acc : Accepted (coords.symm (chunk 3 v 0)) (tildeOf (chunk 1536 (v.drop 24) 0))
  swap
  · exact .inr (.inl ⟨.KeyRefused, by
      simp only [making, Making.step, Making.close, Making.opened, Making.gen, hc.1.1, Checking.settle, check, Option.isNone_none, if_true]
      rw [if_neg acc]; rfl, by simp [Ended, Tested]⟩)
  by_cases con : Conforms N.model (weightsOf O c₂.sid sd) (chunk 21 (v.drop 3) 0) (dqOf u.D u.a) (listsOf (Y.listed q 1))
  swap
  · exact .inr (.inl ⟨.DegreeModQ, by
      simp only [making, Making.step, Making.close, Making.opened, Making.gen, hc.1.1, hc.1.2, Checking.settle, check, Option.isNone_none, if_true]
      rw [if_pos acc, if_neg con]; rfl, by simp [Ended, Tested]⟩)
  obtain ⟨G, z, eG, pk⟩ : ∃ G z, Goes ((making O expand K E R).step c₂ { sc with phase := .claimsOpen xc u sd Y ⟨"key-open", none⟩ L } L')
      ⟨(stored .signers).fields, [[]]⟩ c₂ { sc with phase := .stored G z } ∧
      G.pk = ⟨sd.rho, expand sd.rho, high (reduceQ (tildeOf (chunk 1536 (v.drop 24) 0)))⟩ := ⟨_, _, .inr ⟨_, by
    simp only [making, Making.step, Making.close, Making.opened, Making.gen, hc.1.1, hc.1.2, Checking.settle, check, Option.isNone_none, if_true]
    rw [if_pos acc, if_pos con]; rfl⟩, rfl⟩
  by_cases sum : ((ps.places .signers).map δ).sum = 0
  swap
  · have no j (hj : j ∈ ps.places .all) : (making O expand K (A j) R).step (ch₂ j) { st j with phase := (.claimsOpen (x j) u sd { Y with own := oy j }
        ⟨"key-open", some (rnd j)⟩ { L with own := own j }) } { L' with own := own' j } = .error .MacCheck := by
      simp only [making, Making.step, Making.close, settle j hj, check, if_neg sum]; rfl
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil (ps.places .signers) fun e => sum (by rw [e]; rfl)
    exact .inr (.inr ⟨⟨_, _, _, eG⟩, ⟨i, all ▸ hi, _, no i (all ▸ hi)⟩, fun j hj => .inl ⟨_, no j hj, by simp [Ended, Tested]⟩⟩)
  have one j (hj : j ∈ ps.places .all) : ∃ s', Goes ((making O expand K (A j) R).step (ch₂ j) { st j with phase := (.claimsOpen (x j) u sd { Y with own := oy j }
      ⟨"key-open", some (rnd j)⟩ { L with own := own j }) } { L' with own := own' j }) ⟨(stored .signers).fields, [[]]⟩ (ch₂ j) s' ∧
      ∃ G' y, s'.phase = .stored G' (some y) ∧ y.group.pk = G.pk := by
    have ok := settle j hj
    rw [(read'.same j hj).2.1] at ok
    simp only [making, Making.step, Making.close, ok, check, if_pos sum, Making.opened, Making.gen, (h j hj).1.1, (h j hj).1.2,
      Option.isNone_none, if_true, (read'.same j hj).2.1, (read'.alike j hj).2.2.1]
    rw [if_pos (by exact acc), if_pos (by exact con)]
    refine ⟨_, .inr ⟨_, rfl⟩, ?_⟩
    exact ⟨_, _, rfl, pk.symm⟩
  have : Nonempty (Making ε ω) := ⟨sc⟩
  choose! s' h1 h2 using one
  exact .inl (ahead read' (fun j hj => ⟨h1 j hj, .cons (formed_plain (e := []) (r := .echo _) nofun fits_nil) .nil⟩) eG
    (fun f hf => List.mem_singleton.1 hf ▸ fine_plain (r := .echo _) (e := []) nofun (by simp) (by simp)) (by simp [stored, senders, echo]) (go_stored fine old h2 ⟨_, rfl⟩))
/-- The check on the late seed, and the last opening. -/
theorem go_seed (same : Alike ps dg pads) (task : c.task = none)
    (h : ∀ j ∈ ps.places .all, Gen N (st j) ∧ (st j).coins.key .check ≠ none ∧ (st j).phase = .seedCommit (x j) u sd ⟨"seed-open", some (rnd j)⟩ ∧
      (rnd j).length = 64 ∧ data j = [bound O ps c.sid dg pads "seed-open" δ rnd j])
    (hc : Gen N sc ∧ sc.phase = .seedCommit xc u sd ⟨"seed-open", none⟩) :
    Go O expand K A E R ps [echo "seed-commit" [.bytes 81] .signers .signers] data ch st c sc nx := by
  have all := all_eq (ps := ps) old
  refine Runs.next fine old (fun g e _ => plain_hands e (by simp [echo]) _) fun L own ch₁ c₁ read sid => ?_
  refine ahead read (fs' := [echo "seed-open" [.bytes 64] .signers .signers]) (data' := fun j => [rnd j])
    (st' := fun j => { st j with phase := .seedOpen (x j) u sd ⟨"seed-open", some (rnd j)⟩ { L with own := own j } })
    (fun j hj => ⟨.inl (by simp only [making, Making.step, Making.next, (h j hj).2.2.1]; rfl),
      .cons (formed_plain (r := .echo _) nofun (fits_bytes (h j hj).2.2.2.1)) .nil⟩) (dc := _)
    (sc' := { sc with phase := .seedOpen xc u sd ⟨"seed-open", none⟩ L }) (.inl (by simp only [making, Making.step, Making.next, hc.2]; rfl))
    (by simpa using fine_echo (by norm_num)) (by simp [senders, echo]) ?_
  refine Runs.either fine old (fun g e _ => plain_hands e (by simp [echo]) _) fun L' own' ch₂ read' _ => ?_
  have sid' : (c₁.absorb O L').sid = c.sid := by simp only [Chan.absorb, read.task, sid task]
  generalize c₁.absorb O L' = c₂ at *
  have settle j (hj : j ∈ ps.places .all) : Checking.settle O ⟨"seed-open", some (rnd j)⟩ (ch₂ j).sid { L with own := own j } { L' with own := own' j } =
      check .MacCheck (((ps.places .signers).map δ).sum = 0) :=
    settle_eq (rnd := rnd) same read'.parties (fun i hi => ⟨by
      rw [(read'.same j hj).2.1, sid']
      exact (read.entry 0 _ rfl trivial i hi).trans (by rw [(h i (all ▸ hi)).2.2.2.2]; rfl), read'.entry 0 _ rfl trivial i hi⟩) _
  have opens {E : Engine ε ω} (ch : Chan) (s : Making ε ω) (g : s.old = none) (x k l₀ l) (ok : Checking.settle O k ch.sid l₀ l = .ok ()) : ∃ (v : List Fp) (w : List Fq),
      v.length = 1560 ∧ w.length = 21 ∧ (making O expand K E R).step ch { s with phase := .seedOpen x u sd k l₀ } l =
        .ok (.round ⟨[toAll 1560, listedQ .signers], [packMod v, packMod w]⟩, ch, { s with phase := .claims x u sd }) := by
    simp only [making, Making.step, Making.next, ok, Making.gen, g, Option.isNone_none, if_true, ok_bind', pure_ok, Making.reveal, withFirst,
      List.length_append, List.length_ofFn]
    exact ⟨_, _, by simp only [pad_length, List.length_append, List.length_ofFn], List.length_ofFn, rfl⟩
  obtain ⟨vc, wc, -, -, ec⟩ := opens (E := E) c₂ sc hc.1.1 xc ⟨"seed-open", none⟩ L L' rfl
  by_cases sum : ((ps.places .signers).map δ).sum = 0
  swap
  · have no j (hj : j ∈ ps.places .all) : (making O expand K (A j) R).step (ch₂ j) { st j with phase := (.seedOpen (x j) u sd
        ⟨"seed-open", some (rnd j)⟩ { L with own := own j }) } { L' with own := own' j } = .error .MacCheck := by
      simp only [making, Making.step, Making.next, settle j hj, check, if_neg sum]; rfl
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil (ps.places .signers) fun e => sum (by rw [e]; rfl)
    exact .inr (.inr ⟨⟨_, _, _, .inl ec⟩, ⟨i, all ▸ hi, _, no i (all ▸ hi)⟩, fun j hj => .inl ⟨_, no j hj, by simp [Ended, Tested]⟩⟩)
  choose! v w h1 h2 h3 using fun j (hj : j ∈ ps.places .all) => opens (ch₂ j) (st j) (h j hj).1.1 (x j) _ _ _ ((settle j hj).trans (if_pos sum))
  refine .inl (ahead read' (fun j hj => ⟨.inl (h3 j hj), .cons (formed_all (h1 j hj)) (.cons (formed_plain (r := .listed) nofun (h2 j hj ▸ fits_pack _)) .nil)⟩)
    (.inl ec) (by simpa using ⟨fine_all (by norm_num), fine_plain (r := .listed) nofun (by simp) (by simpa using sane_mod (.inr rfl) (by norm_num))⟩)
    (by simp [senders, toAll, listedQ, plain]) ?_)
  refine Runs.next fine old (fun g e _ => plain_hands e (by simp [toAll, listedQ, plain]) _) fun Y oy ch₃ c₃ read₃ _ => ?_
  let z := Y.values P 0; let g := weightsOf O c₃.sid sd
  let δ j := (x j).1.openedCheck true g (expand sd.rho)
    (chunk 21 (z.drop 3) 0 - shift g u.D u.db) (coords.symm (chunk 3 z 0)) (tildeOf (chunk 1536 (z.drop 24) 0))
  obtain ⟨r, hr⟩ := started read₃ (fun j hj => (h j hj).2.1) "key-commit" "key-open" δ
  refine ahead read₃ (data' := fun j => [bound O ps c₃.sid c₃.dg ch₃ "key-open" δ r j]) (st' := fun j => { st j with
      coins := (st j).coins.erase .check, phase := .claimsCommit (x j) u sd { Y with own := oy j } ⟨"key-open", some (r j)⟩ })
    (fun j hj => ⟨.inl ?_, formed_bound⟩) (dc := _) (sc' := { sc with coins := sc.coins.erase .check, phase := .claimsCommit xc u sd Y ⟨"key-open", none⟩ })
    (.inl (by simp only [making, Making.step, Making.next, Making.gen, hc.1.1, Making.mine, read₃.np, Option.isNone_none, if_true]; rfl))
    (by simpa using fine_echo (by norm_num)) (by simp [senders, echo])
    (go_claims fine old (N := N) read₃.alike read₃.task (fun j hj => ⟨(h j hj).1, rfl, (hr j hj).1, rfl⟩) ⟨hc.1, rfl⟩)
  have e := (hr j hj).2
  simp only [making, Making.step, Making.next, Making.gen, (h j hj).1.1, Making.mine, (read₃.alike j hj).2.2.1, Option.isNone_none, if_true,
    Making.opened, (read₃.same j hj).2.1]
  rw [show Landed.values { Y with own := oy j } P 0 = z from rfl, e]; rfl
/-- Conversion and the late seed. -/
theorem go_convert {n} (h : ∀ j ∈ ps.places .all, Gen N (st j) ∧ (st j).coins.key .check ≠ none ∧ (st j).phase = .convert (x j))
    (hc : Gen N sc ∧ sc.phase = .convert xc) : Go O expand K A E R ps [toAll n] data ch st c sc nx := by
  refine Runs.next fine old (fun g e _ => plain_hands e (by simp [toAll, plain]) _) fun L own ch₁ c₁ read _ => ?_
  let u := sumsOf true (L.values P 0)
  refine ahead read (fs' := [toAll 12]) (data' := fun j => [packMod ((ch₁ j).pad O "reveal" [(ch₁ j).dg] (List.ofFn (ungroup (m := 12) ((x j).1.seed .seed))))])
    (st' := fun j => { st j with phase := .seed (x j) u }) (fun j hj => ⟨.inl (by
      simp only [making, Making.step, Making.next, (h j hj).2.2, Making.gen, (h j hj).1.1]; rfl), .cons (formed_all (by rw [pad_length, List.length_ofFn])) .nil⟩)
    (dc := _) (sc' := { sc with phase := .seed xc u }) (.inl (by simp only [making, Making.step, Making.next, hc.2, Making.gen, hc.1.1]; rfl))
    (by simpa using fine_all (by norm_num)) (by simp [senders, toAll, plain]) ?_
  refine Runs.next fine old (fun g e _ => plain_hands e (by simp [toAll, plain]) _) fun L' own' ch₂ c₂ read' _ => ?_
  let sd := chunk 12 (L'.values P 0) 0
  have read₂ := read'.bind (weightsOf O c₂.sid sd)
  let δ j := (x j).1.seedCheck true sd u.D
  obtain ⟨r, hr⟩ := started read₂ (fun j hj => (h j hj).2.1) "seed-commit" "seed-open" δ
  refine ahead read₂ (data' := fun j => [bound O ps c₂.sid (c₂.bind O (weightsOf O c₂.sid sd)).dg
      (fun j => (ch₂ j).bind O (weightsOf O c₂.sid sd)) "seed-open" δ r j]) (st' := fun j => { st j with phase := .seedCommit (x j) u sd ⟨"seed-open", some (r j)⟩ })
    (fun j hj => ⟨.inl ?_, formed_bound⟩) (dc := _) (sc' := { sc with phase := .seedCommit xc u sd ⟨"seed-open", none⟩ })
    (.inl (by simp only [making, Making.step, Making.mine, show (c₂.bind O _).party = c₂.party from rfl, read'.np]; rfl))
    (by simpa using fine_echo (by norm_num)) (by simp [senders, echo])
    (go_seed fine old (N := N) read₂.alike read₂.task (fun j hj => ⟨(h j hj).1, (h j hj).2.1, rfl, (hr j hj).1, rfl⟩) ⟨hc.1, rfl⟩)
  have e := (hr j hj).2
  simp only [making, Making.step, Making.gen, (h j hj).1.1, Making.mine, show ((ch₂ j).bind O _).party = (ch₂ j).party from rfl,
    (read'.alike j hj).2.2.1, Option.isNone_none, if_true, (read'.same j hj).2.1]
  rw [show chunk 12 (Landed.values { L' with own := own' j } P 0) 0 = sd from rfl, e]; rfl
end Refine.MoulinUnaided.Wire.Run
