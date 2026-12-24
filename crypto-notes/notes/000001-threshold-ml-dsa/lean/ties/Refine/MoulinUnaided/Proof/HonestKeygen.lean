import Refine.MoulinUnaided.Proof.HonestLate
import Refine.MoulinUnaided.Proof.HonestMet
/-! # An honest key generation -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {ε ω : Type} {O : Calls} {expand : Rho → Mat} {K : Kem} {A : ℕ → Engine ε ω} {E : Engine ε ω} {R : KeyRun ω} {ps : Parties} {N : Com} {rnds : ℕ → List Bytes}

/-- A step that only a short stream refuses. -/
def Fair {α} (x : Except Abort α) : Prop := ∀ a, x = .error a → a = .Draw
theorem Fair.ok {α} (a : α) : Fair (.ok a : Except Abort α) := nofun
theorem Fair.bind {α β} {x : Except Abort α} {f : α → Except Abort β} (h : Fair x) (k : ∀ a, Fair (f a)) : Fair (x >>= f) := by
  cases x with
  | error b => exact fun a e => h a (by cases e; rfl)
  | ok b => exact k b
theorem Fair.mapM {α β} {f : α → Except Abort β} (h : ∀ a, Fair (f a)) : ∀ l : List α, Fair (l.mapM f)
  | [] => .ok _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Fair.mapM h l).bind fun _ => .ok _
theorem Fair.foldlM {α β} {f : β → α → Except Abort β} (h : ∀ b a, Fair (f b a)) : ∀ (l : List α) b, Fair (l.foldlM f b)
  | [], _ => .ok _
  | a :: l, b => by rw [List.foldlM_cons]; exact (h b a).bind fun b => Fair.foldlM h l b
theorem Fair.or {α} {x : Except Abort α} (h : Fair x) : x = .error .Draw ∨ ∃ a, x = .ok a := by
  cases x with
  | error b => exact .inl (h b rfl ▸ rfl)
  | ok b => exact .inr ⟨b, rfl⟩
theorem fair_uniform (m n s) : Fair (uniform m n s) := by unfold uniform; split; exacts [.ok _, fun a e => by cases e; rfl]
theorem fair_share {m w} (x : Fin w → ZMod m) (t n s) : Fair (shareOut x t n s) :=
  (Fair.foldlM (fun _ _ => (fair_uniform _ _ _).bind fun _ => .ok _) _ _).bind fun _ => .ok _
theorem fair_veils (ch : Chan) (i j) : Fair (veils O ch i j) := (fair_uniform _ _ _).bind fun _ => (fair_uniform _ _ _).bind fun _ => .ok _
theorem fair_dealt (ch : Chan) (x y) : Fair (addDealt O ch x y) := (Fair.mapM (fun _ => (fair_veils ch _ _).bind fun _ => .ok _) _).bind fun _ => .ok _
theorem fits_flat {α} {e : List Form} {g : α → Bytes} : ∀ {l : List α}, (∀ a ∈ l, Fits e (g a)) → Fits (List.replicate l.length e).flatten (l.map g).flatten
  | [], _ => fits_nil
  | a :: l, h => fits_app (h a (by simp)) (fits_flat fun b hb => h b (by simp [hb]))
theorem deal_or {ch : Chan} {c : Coins} (key : c.key .early ≠ none) (com masks wide) : dealOut O ch c .signers com masks wide = .error .Draw ∨
    ∃ y p, dealOut O ch c .signers com masks wide = .ok (y, p) ∧
      Fits (List.replicate (ch.parties.others .signers ch.place).length (dealt .signers).entry).flatten y := by
  obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 key
  simp only [dealOut, Coins.stream, ek, due, ok_bind', pure_ok]
  rcases (fair_share masks com.T com.N _).or with e | ⟨p, e⟩ <;> rw [e]
  · exact .inl rfl
  rw [ok_bind']
  rcases (fair_share (fun i => (wide i : Fq)) com.T com.N _).or with e | ⟨r, e⟩ <;> rw [e]
  · exact .inl rfl
  rw [ok_bind']
  generalize hx : List.mapM (m := Except Abort) _ (ch.parties.others .signers ch.place) = x
  rcases (hx ▸ Fair.mapM (fun j => (fair_veils ch ch.place j).bind fun _ => .ok _) _ : Fair x).or with rfl | ⟨y, rfl⟩
  · exact .inl rfl
  obtain ⟨g, rfl, hg⟩ := of_mapM hx
  refine .inr ⟨_, _, rfl, fits_flat fun j hj => ?_⟩
  have := hg j hj
  rcases e : veils O ch ch.place j with _ | v <;> rw [e] at this
  · cases this
  rw [← Except.ok.inj this]
  have a := fits_pack (List.ofFn (v.1 + p (j - (ch.parties.places .signers).headD 0)))
  have b := fits_pack (List.ofFn (v.2 + r (j - (ch.parties.places .signers).headD 0)))
  rw [List.length_ofFn] at a b
  exact fits_app a b
set_option maxRecDepth 20000 in
theorem fair_vectors (t) : Fair (dealWeights O t) :=
  Fair.mapM (fun l => show Fair ((·.1) <$> uniform P 5895 (t.stream O l 0)) from (fair_uniform _ _ _).bind fun _ => .ok _) _
set_option maxRecDepth 20000 in
theorem test_or (t x) : testValues O t x = .error .Draw ∨ ∃ v : List Fp, testValues O t x = .ok (packMod v) ∧ v.length = 6 := by
  unfold testValues
  rcases (fair_vectors (O := O) t).or with e | ⟨y, e⟩ <;> rw [e]
  · exact .inl rfl
  obtain ⟨g, rfl, -⟩ := of_mapM e
  exact .inr ⟨_, rfl, by rw [List.length_map, List.length_zipIdx, List.length_map, List.length_range']⟩
theorem keys_only {ch ch' : Chan} {seed ctx mine got} (h : setKeys O K ch seed ctx mine got = .ok ch') : ch' = { ch with key := ch'.key } := by
  unfold setKeys at h
  generalize List.mapM (m := Except Abort) _ _ = x at h
  cases x <;> cases h; rfl
variable (hE : E.Shaped ps) (hA : ∀ j ∈ ps.places .all, (A j).Formed E ps.signers.length) (fine : ps.Fine) (old : ps.new = 0)
variable (O ps N rnds) in
structure Holds (sid : Bytes) (j r : ℕ) (s : Making ε ω) : Prop where
  (before : Before O ps sid 4 rnds j r s.prep s.coins) (gen : Gen N s) (check : s.coins.key .check ≠ none)
include hE in
theorem made_hands {c : Chan} {sc} {g : Gather} (par : c.parties = ps) (p : g.parties = ps)
    (h : ∀ f ∈ g.fields, (∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h) :
    Hands g ((making O expand K E R).handOut c sc g.products) := by
  show Hands g (E.handOut c.parties.signers.length g.products)
  rw [par]; exact hands_of hE p h
include hE hA fine old
theorem final_ahead {k : ℕ → KeyKept} {w : ℕ → ω} {kc wc} :
    ∀ (m r : ℕ), r + m = 5 → ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Making ε ω} {sc : Making ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Holds O ps N rnds c₁.sid j r (st j)) → Gen N sc → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 4 rnds l) →
      ((r = 1 ∨ r = 3) → ∀ i ∈ ps.places .signers, L.entry 0 i = (rnds i).getD ((r + 1) / 2) []) →
      Branch O expand K A E R ps (fun j => do let (x, s) ← (st j).final O (A j) (ch₁ j) { L with own := own j } r (k j) (w j); pure (.round x, ch₁ j, s))
        (do let (x, s) ← sc.final O E c₁ L r kc wc; pure (.round x, c₁, s)) := by
  have all := all_eq (ps := ps) old
  intro m
  induction m with
  | zero =>
    rintro _ rfl fs data L own ch₁ c₁ nx st sc read keeps gen - -
    have one (E : Engine ε ω) (ch : Chan) (s : Making ε ω) (g : s.old = none) (l x w) : ∃ d, (ch.party → ∃ v : List Fp, v.length = 1301 ∧ d = [packMod v]) ∧
        (do let (x, s) ← s.final O E ch l 5 x w; pure (Next.round x, ch, s)) = .ok (.round ⟨[toAll 1301], d⟩, ch, { s with phase := .convert x }) := by
      simp only [Making.final, if_true, Making.convert, Making.gen, g, Option.isNone_none, List.nil_append, List.length_ofFn, ok_bind', pure_ok]
      refine ⟨_, fun p => ?_, rfl⟩
      rw [if_pos p]
      exact ⟨_, by rw [pad_length, List.length_ofFn], rfl⟩
    choose! d h1 h2 using fun j (hj : j ∈ ps.places .all) => one (A j) (ch₁ j) (st j) (keeps j hj).gen.1 { L with own := own j } (k j) (w j)
    obtain ⟨dc, -, ec⟩ := one E c₁ sc gen.1 L kc wc
    refine .inl <| ahead read (fun j hj => ⟨.inl (h2 j hj), ?_⟩) (.inl ec) (by simpa using fine_all (by norm_num)) (by simp [senders, toAll, plain])
      (go_convert fine old (N := N) (fun j hj => ⟨(keeps j hj).gen, (keeps j hj).check, rfl⟩) ⟨gen, rfl⟩)
    obtain ⟨v, lv, e⟩ := h1 j hj (read.alike j hj).2.2.1
    exact e ▸ .cons (formed_all lv) .nil
  | succ m ih =>
    intro r hr fs data L own ch₁ c₁ nx st sc read keeps gen listed entries
    have one j (hj : j ∈ ps.places .all) := by
      obtain ⟨e1, e2, e3, -⟩ := read.alike j hj
      have := final_party (O := O) hE (hA j hj) (ch := ch₁ j) (n := 4) (rnds := rnds) (r := r) (p := (st j).prep) (c := (st j).coins) (w := w j)
        (l := { L with own := own j }) (by omega) (by omega) e1 e3 (e2.symm ▸ all ▸ hj) (by rw [e2, (read.same j hj).2.1]; exact (keeps j hj).before) entries
      rw [e2, (read.same j hj).2.1] at this
      exact this
    have : Nonempty (Prep ε) := ⟨.start⟩
    have : Nonempty Coins := ⟨.empty⟩
    obtain ⟨pc, cc, dc, ec, el⟩ := final_coordinator (O := O) (E := E) (r := r) (c := sc.coins) (w := wc) (l := L) (by omega) read.par read.np listed
      fun e => by subst e; exact entries (.inl rfl)
    have ne : r ≠ 5 := by omega
    refine (parties_or (G := Ended ps) (fun j hj => (one j hj).imp (fun ⟨a, e, t⟩ => ⟨a, by simp only [Making.final, if_neg ne, e]; rfl, t⟩) id)
      (fun j _ ⟨_, _, _, e, _⟩ => ⟨_, _, _, by simp only [Making.final, if_neg ne, e, ok_bind', pure_ok]; rfl⟩)
      (.inl (by simp only [Making.final, if_neg ne, ec, ok_bind', pure_ok]; rfl))).elim .inr fun one => ?_
    choose! p' c' d h1 h2 h3 h4 h5 h6 using one
    refine .inl <| ahead read (st' := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) }) (fun j hj => ⟨.inl (by
        simp only [Making.final, if_neg ne, h1 j hj, ok_bind', pure_ok]), h2 j hj⟩)
      (sc' := { sc with prep := pc, coins := cc, phase := .final r kc wc }) (dc := dc) (.inl (by simp only [Making.final, if_neg ne, ec, ok_bind', pure_ok]))
      (fun f hf => ((check_fine hE r).1 f hf).1) (check_fine hE r).2 ?_
    refine Runs.step fine old (fun g e p => made_hands hE read.par p fun f hf => ((check_fine hE r).1 f (e ▸ hf)).2) fun L' own' ch₂ c₂ read' sid => ?_
    exact ih (r + 1) (by omega) (st := fun j => { st j with prep := p' j, coins := c' j, phase := .final r (k j) (w j) })
      (sc := { sc with prep := pc, coins := cc, phase := .final r kc wc }) read' (fun j hj => sid read.task ▸ ⟨h3 j hj, (keeps j hj).gen,
        (h6 j hj).symm ▸ (keeps j hj).check⟩) gen (by rw [sid read.task]; exact el ▸ listed) fun e i hi => by
        have r02 : r = 0 ∨ r = 2 := by omega
        rw [← h4 i (all ▸ hi) r02]
        rcases r02 with rfl | rfl <;> exact read'.entry 0 _ rfl trivial i hi
theorem proceed_ahead {x : ℕ → Steps (KeyKept × ω)} {y} (along : Along (ps.places .signers) (fun _ _ => True) x y) :
    ∀ {fs data L own ch₁ c₁ nx} {st : ℕ → Making ε ω} {sc : Making ε ω}, Read O ps fs data L own ch₁ c₁ nx →
      (∀ j ∈ ps.places .all, Holds O ps N rnds c₁.sid j 0 (st j)) → Gen N sc → (∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c₁.sid 4 rnds l) →
      Branch O expand K A E R ps (fun j => do let (r, s) ← (st j).proceed O (A j) (ch₁ j) { L with own := own j } (x j); pure (.round r, ch₁ j, s))
        (do let (r, s) ← sc.proceed O E c₁ L y; pure (.round r, c₁, s)) := by
  have all := all_eq (ps := ps) old
  induction along with
  | @done s b z hs _ =>
    intro fs data L own ch₁ c₁ nx st sc read keeps gen listed
    exact (final_ahead (expand := expand) (K := K) (R := R) hE hA fine old (k := fun j => (b j).1) (w := fun j => (b j).2) (kc := z.1) (wc := z.2)
      5 0 rfl read keeps gen listed (by omega)).congr (fun j hj => by dsimp only; rw [hs j (all ▸ hj)]; rfl) rfl
  | stop t => exact fun _ _ _ _ => .inr (.inl ⟨_, rfl, t⟩)
  | @round s v next u on hs few _ ih =>
    intro fs data L own ch₁ c₁ nx st sc read keeps gen listed
    have pend j (hj : j ∈ ps.places .all) : Prep.pending O (ch₁ j) (v j) = (ch₁ j).pad O "prep" [le 2 nx, c₁.dg] (v j) := by
      rw [Prep.pending, (read.same j hj).2.2, (read.alike j hj).2.2.2.1]
    refine .inl <| ahead read (fs' := [.values u.length]) (data' := fun j => [packMod (Prep.pending O (ch₁ j) (v j))])
      (st' := fun j => { st j with phase := .program (next j) }) (fun j hj => ⟨.inl (by
        rw [(hs j (all ▸ hj)).1, ← (hs j (all ▸ hj)).2]; rfl), .cons ?_ .nil⟩) (sc' := { sc with phase := .program on }) (dc := _) (.inl rfl)
      (by simpa using fine_values few) (by simp [senders, Field.values]) ?_
    · have := formed_values (ps := ps) (j := j) (Prep.pending O (ch₁ j) (v j))
      rwa [Prep.pending, pad_length, (hs j (all ▸ hj)).2] at this
    refine Runs.step fine old (fun g e _ => plain_hands e (by simp [Field.values]) _) fun L' own' ch₂ c₂ read' sid => ?_
    have sums : L'.values P 0 = total (ps.places .signers) v u.length := by
      rw [read'.sums 0 _ _ (fun j => (ch₁ j).pad O "prep" [le 2 nx, c₁.dg] (v j)) rfl rfl rfl rfl fun j hj =>
        ⟨(pad_length _).trans (hs j hj).2, by rw [← pend j (all ▸ hj)]; rfl⟩, total_pad read.alike _ _ fun j hj => (hs j hj).2]
    have := ih (st := fun j => { st j with phase := .program (next j) }) (sc := { sc with phase := .program on }) read'
      (fun j hj => sid read.task ▸ ⟨(keeps j hj).before, (keeps j hj).gen, (keeps j hj).check⟩) gen (sid read.task ▸ listed)
    rw [← show total _ v _ = List.ofFn _ from rfl, ← sums] at this
    exact this
/-- The test on dealt shares, and the program. -/
theorem go_test {data ch c nx n} {st : ℕ → Making ε ω} {sc : Making ε ω} {next : ℕ → List Fp → Steps (KeyKept × ω)} {on}
    (along : ∀ v, Along (ps.places .signers) (fun _ _ => True) (next · v) (on v)) (task : c.task = none)
    (h : ∀ j ∈ ps.places .all, Holds O ps N rnds c.sid j 0 (st j) ∧ (st j).phase = .dealTest (next j)) (gen : Gen N sc) (ec : sc.phase = .dealTest on)
    (listed : ∃ l, sc.prep.listed = some (l, 0) ∧ Opens O ps c.sid 4 rnds l) : Go O expand K A E R ps (dealFields .signers n) data ch st c sc nx := by
  refine Runs.either fine old (fun g e _ => plain_hands e (by simp [dealFields, toAll, plain, Field.values]) _) fun L own ch₁ read _ => ?_
  have sid : (c.absorb O L).sid = c.sid := by simp only [Chan.absorb, task]
  generalize c.absorb O L = c₁ at *
  rcases e : testDegree L N.T with a | _
  · refine .inr (.inl ⟨a, by simp only [making, Making.step, Making.next, ec, gen.2, e]; rfl, ?_⟩)
    simp only [testDegree, check] at e
    split_ifs at e; cases e; simp [Ended, Tested]
  refine (proceed_ahead (expand := expand) (K := K) (R := R) hE hA fine old
    (along (L.values P 0 ++ L.values P 2)) read (fun j hj => sid ▸ (h j hj).1) gen (sid ▸ listed)).congr (fun j hj => ?_) ?_
  · simp only [making, Making.step, Making.next, (h j hj).2, (h j hj).1.gen.2, show testDegree { L with own := own j } N.T = _ from e, ok_bind']
    rfl
  · simp only [making, Making.step, Making.next, ec, gen.2, e, ok_bind']
omit hE hA fine old
theorem drawn : Tested .Draw := by simp [Tested]
theorem ok_next {α} {fs : List Field} {d : List Bytes} {R} (h : List.Forall₂ R fs d) (a : α) :
    (Except.ok (Next.round (withFirst fs d), a) : Except Abort _) = .ok (.round ⟨fs, d⟩, a) := by rw [full_round h]
theorem last_own {l : Landed} {fs : List Field} {f} (e : l.fields = fs ++ [f]) (n : l.own.length = fs.length + 1) : l.tail 1 = l.own.getD fs.length [] := by
  rw [Landed.tail, e, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  simp
set_option maxHeartbeats 800000 in
theorem keygenEnds : KeygenEnds := by
  rintro ε ω O expand K A E R ps ch c s z y S hE hA along ⟨⟨fine, old, same, par, np, -, begun⟩, gen, phc, gc, task, et, both⟩
  have ph j hj := (both j hj).1
  have kem j hj := (both j hj).2
  have all := all_eq (ps := ps) old
  replace hA j (hj : j ∈ ps.places .all) := hA j (show j ∈ ps.places .signers from all ▸ hj)
  replace ph j (hj : j ∈ ps.places .all) := ph j (show j ∈ ps.places .signers from all ▸ hj)
  have : Nonempty (Prep ε) := ⟨.start⟩
  have : Nonempty Coins := ⟨.empty⟩
  have : Nonempty ε := ⟨(E.upload none [] 0 default).1⟩
  have notNew {j} (hj : j ∈ ps.places .all) : ¬ ps.IsNew j := by simpa [Parties.places, Parties.IsNew, old] using hj
  have kf j (hj : j ∈ ps.places .all) : keyFields (A j) = keyFields E := by funext a b c; unfold keyFields; rw [(hA j hj).fields]
  have keyed j : ps.keyed j = ps.others .signers j := by
    rw [Parties.keyed, List.filter_eq_self.2 (by simp [gen]), Parties.others, Parties.others, all]
  suffices Go O expand K A E R ps (nonces .signers) (fun j => [y j]) ch s c z 1 by
    obtain ⟨n, e⟩ := this ⟨same, par, np, by simpa [nonces] using fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)),
      by simp [nonces, senders, plain], fun j hj => ⟨(begun j hj).1, fun e => by simp [et] at e, (begun j hj).2.1⟩,
      fun j hj => .cons (formed_plain nofun (fits_bytes (begun j hj).2.2.2)) .nil⟩ (fun j => some ⟨ch j, s j, ⟨nonces .signers, [y j]⟩⟩) y
      fun j hj => ⟨rfl, by
        obtain ⟨e1, e2, -⟩ := same j hj
        simp [Chan.message, nonces, plain, e1, e2, show j ∈ ps.places .signers from all ▸ hj]⟩
    refine ⟨n, ?_⟩
    rw [opens, par]
    generalize relayAll _ _ _ _ _ _ _ = r at e
    rcases r with _ | ⟨_, _⟩ <;> exact e
  choose! k₁ mine hk using fun j (hj : j ∈ ps.places .all) => kem j (show j ∈ ps.places .signers from all ▸ hj)
  let x i j := (mine i).getD ((ps.keyed i).idxOf j) default
  have ex i (hi : i ∈ ps.places .all) : mine i = (ps.keyed i).map (x i) := by
    obtain ⟨g, eg, -⟩ := of_mapM (hk i hi).2.1
    rw [(same i hi).1, (same i hi).2.1] at eg
    refine eg.trans (List.map_congr_left fun j hj => ?_)
    have lt := List.idxOf_lt_length_of_mem hj
    simp only [x]
    rw [eg, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  have keys i (hi : i ∈ ps.places .all) (t) (ne : t ≠ .dither) : ((k₁ i).erase .dither).key t ≠ none := by
    have := (hk i hi).1
    unfold Coins.derive at this
    rcases e : (s i).coins.st with _ | u <;> rw [e] at this
    · cases this
    rw [← Except.ok.inj this]; simp [Coins.erase, ne]
  /- The nonces come back, and the upload goes out. -/
  refine Runs.either fine old (fun g e _ => plain_hands e (by simp [nonces, plain]) _) fun L own ch₁ read ech => .inl ?_
  have sid : (c.absorb O L).sid = O.digest "sid" (task ++ S.map y) := by
    have com : L.common.getD 0 [] = S.flatMap y := read.common 0 _ rfl trivial
    have len j (hj : j ∈ ps.places .signers) := (begun j (all ▸ hj)).2.2.2
    simp only [Chan.absorb, et]
    rw [com, List.length_flatMap, List.map_congr_left len,
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_div_cancel _ (by norm_num), ← List.map_const', cut_map' _ _ _ len]
  generalize c.absorb O L = c₁ at *
  let fs₁ := commitments 4 .signers .signers :: E.fields .upload ps.signers.length
  have tail {s a b} (ha : a.Fine ps ∧ a.src = .signers ∧ ∀ o h, a.route ≠ .products o h) (hb : b.Fine ps ∧ b.src = .signers ∧ ∀ o h, b.route ≠ .products o h) :
      (∀ f ∈ a :: E.fields s ps.signers.length ++ [b], f.Fine ps ∧ ((∃ s, f ∈ E.fields s ps.signers.length) ∨ ∀ o h, f.route ≠ .products o h)) ∧
        senders (a :: E.fields s ps.signers.length ++ [b]) ≠ .new := by
    refine ⟨fun f hf => (List.mem_append.1 hf).elim ((engine_round hE s (f := [a]) (by simpa using ha)).1 f)
      fun e => List.mem_singleton.1 e ▸ ⟨hb.1, .inr hb.2.2⟩, ?_⟩
    rw [List.cons_append, senders, ha.2.1]; split_ifs <;> nofun
  have f1 := tail (s := .upload) (a := commitments 4 .signers .signers) (b := ciphertexts .signers .signers)
    ⟨fine_plain (r := .listed) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩
    ⟨fine_plain (r := .handed) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩
  have one j (hj : j ∈ ps.places .all) : ∃ (p : Prep ε) (u : Bytes) (d : List Bytes), d.length + 1 = fs₁.length ∧
      (making O expand K (A j) R).step (ch₁ j) (s j) { L with own := own j } = .ok (.round ⟨fs₁ ++ [ciphertexts .signers .signers],
        u :: d ++ [(mine j).flatMap (·.1)]⟩, ch₁ j, { s j with coins := (k₁ j).erase .dither, prep := p, phase := .upload (mine j) }) ∧
      List.Forall₂ (Formed ps j) (fs₁ ++ [ciphertexts .signers .signers]) (u :: d ++ [(mine j).flatMap (·.1)]) ∧
      (∃ e, p.engine = some e ∧ Uploaded (A j) E ps.signers.length e) ∧ ∀ ι < 4, (uncommit O c₁.sid (ps.number j) (tossName (ι + 1)) ((u.drop (128 * ι)).take 128) (p.rnds.getD ι []) 64).isSome ∧
        (p.rnds.getD ι []).length = 64 := by
    obtain ⟨e1, e2, e3, -⟩ := read.alike j hj
    obtain ⟨u, r, et, lu, opens⟩ := tossing_ok (O := O) (ch := ch₁ j) (keys j hj .early nofun) 4
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₁ j) (keys j hj .early nofun)
    obtain ⟨fit, up⟩ := (hA j hj).early (ch₁ j).crs ps.signers j f
    have last : Formed ps j (ciphertexts .signers .signers) ((mine j).flatMap (·.1)) := fun m => by
      have := fits_flat (e := [.bytes 1568]) (g := fun i => (x j i).1) (l := ps.keyed j) fun i hi => fits_bytes ((hk j hj).2.2 i hi).2
      rw [ex j hj, List.flatMap_map, List.flatMap_def]
      simpa only [ciphertexts, plain, Field.sent, show j ∈ ps.places .signers from m, if_true, Field.entryOf, ite_self, keyed] using this
    have formed := List.rel_append (List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .listed) nofun (fits_many lu))
      (formed_engine hE (notNew hj) fit)) (.cons last .nil)
    rw [e1, e2, (read.same j hj).2.1] at opens
    refine ⟨{ (s j).prep with rnds := r, engine := some ((A j).upload (ch₁ j).crs ps.signers j f).1, fresh := ((A j).upload (ch₁ j).crs ps.signers j f).2.2 },
      u, _, by simp [fs₁, fit.length_eq], ?_, formed, ⟨_, rfl, up⟩, opens⟩
    have enc : encapsulate O K (ch₁ j) ((k₁ j).erase .dither) z.new z.new = .ok (mine j) := by
      rw [← (hk j hj).2.1, encapsulate, encapsulate, e1, e2, (same j hj).1, (same j hj).2.1]
    simp only [making, Making.step, Making.next, (ph j hj).1, e3, if_true, (read.same j hj).2.1, sid, show (s j).coins.derive O (O.digest "sid" (task ++ S.map y)) = _ from (hk j hj).1, ok_bind', pure_ok, (ph j hj).2.1,
      (ph j hj).2.2.1, Option.map_none, Option.getD_none, enc, Making.gen, Option.isNone_none, Prep.upload, et, ef, e1, e2, Making.opening, Making.gap,
      List.nil_append, kf j hj]
    exact ok_next formed _
  choose! p₁ u₁ d₁ h0 h1 h2 h4 h5 using one
  let rnds j := (p₁ j).rnds
  refine ahead read (fun j hj => ⟨.inl (h1 j hj), h2 j hj⟩) (dc := _) (sc' := { z with phase := .upload [] }) (.inl (by
    simp only [making, Making.step, Making.next, phc, read.np, Making.opening, Making.gen, gc, read.par]; rfl)) (fun f hf => (f1.1 f hf).1) f1.2 ?_
  /- The upload comes back. The pair keys are set, and the key step goes out with the dealt points. -/
  refine Runs.either fine old (fun g e p => made_hands hE read.par p fun f hf => (f1.1 f (e ▸ hf)).2) fun L₁ own₁ ch₂ read₁ _ => ?_
  have sid₁ : (c₁.absorb O L₁).sid = c₁.sid := by simp only [Chan.absorb, read.task]
  generalize c₁.absorb O L₁ = c₂ at *
  have opens (o) : Opens O ps c₂.sid 4 rnds { L₁ with own := o } := ⟨read₁.parties, ⟨_, by rw [read₁.fields]; rfl, rfl⟩, fun i hi ι hι => by
    rw [sid₁, show Landed.entry { L₁ with own := o } 0 i = u₁ i from read₁.entry 0 _ rfl trivial i hi]; exact h5 i (all ▸ hi) ι hι⟩
  have got j (hj : j ∈ ps.places .all) : Landed.tail { L₁ with own := own₁ j } 1 = (ps.keyed j).flatMap fun k => (x k j).1 := by
    let x' (k i : ℕ) : Bytes := if (x k i).1.length = 1568 then (x k i).1 else List.replicate 1568 0
    have eq k (hk' : k ∈ ps.places .all) i (hi : i ∈ ps.keyed k) : x' k i = (x k i).1 := if_pos ((hk k hk').2.2 i hi).2
    rw [last_own (l := { L₁ with own := own₁ j }) (fs := fs₁) read₁.fields (by simpa using read₁.count j hj), show ({ L₁ with own := own₁ j } : Landed).own = own₁ j from rfl,
      read₁.routed fs₁.length (ciphertexts .signers .signers) x' (by simp) rfl (fun k i => by
        rw [show len ((ciphertexts .signers .signers).entryOf ps k) = 1568 by simp [ciphertexts, plain, Field.entryOf, len, Form.len, Form.bytes]]
        simp only [x']; split_ifs with h; exacts [h, List.length_replicate]) (fun k hk' => by
        have m : k ∈ ps.places .all := all ▸ hk'
        rw [← h0 k m, show (d₁ k).length + 1 = (u₁ k :: d₁ k).length from rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
          ex k m, List.flatMap_map, show (ciphertexts .signers .signers).dst = .signers from rfl, ← keyed]
        exact List.flatMap_congr fun i hi => (eq k m i hi).symm) j hj (show j ∈ ps.places .signers from all ▸ hj),
      show (ciphertexts .signers .signers).src = .signers from rfl, ← keyed]
    refine List.flatMap_congr fun k hk' => eq k (mem_keyed.1 hk').2.1 j ?_
    obtain ⟨a, -, b⟩ := mem_keyed.1 hk'; exact mem_keyed.2 ⟨a.symm, hj, by tauto⟩
  obtain ⟨ch', hch⟩ := paired O K ps ch₂ (fun j => (k₁ j).erase .dither) z.new z.new (fun j => (s j).kem) z.ctx mine fun i hi =>
    ⟨(read₁.alike i hi).1, (read₁.alike i hi).2.1, by
      rw [← (hk i hi).2.1, encapsulate, encapsulate, (read₁.alike i hi).1, (read₁.alike i hi).2.1, (same i hi).1, (same i hi).2.1], (hk i hi).2.2⟩
  have kept j (hj : j ∈ ps.places .all) := keys_only (hch j hj).1
  have read₁' : Read O ps _ _ L₁ own₁ ch' c₂ _ := ⟨read₁.fields, read₁.parties, fun j hj => by
      obtain ⟨a, b, d, e, -⟩ := read₁.alike j hj
      refine ⟨by rw [kept j hj]; exact a, by rw [kept j hj]; exact b, by rw [kept j hj]; exact d, by rw [kept j hj]; exact e, fun k hk' => ?_⟩
      by_cases ne : k = j
      · rw [ne]
      · exact (hch j hj).2 k (mem_keyed.2 ⟨ne, hk', .inl gen⟩), read₁.par, read₁.np, read₁.task,
    fun j hj => by rw [kept j hj]; exact read₁.same j hj, read₁.common, read₁.entry, read₁.sums, read₁.count, read₁.routed⟩
  have f2 := tail (s := .jointKey) (a := tossing' 1 .signers .signers) (b := dealt .signers)
    ⟨fine_plain (r := .echo _) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩
    ⟨fine_plain (r := .handed) nofun (by simp) (by simpa using ⟨sane_mod (.inl rfl) (by norm_num), sane_mod (.inr rfl) (by norm_num)⟩), rfl, nofun⟩
  let fs₂ := tossing' 1 .signers .signers :: E.fields .jointKey ps.signers.length ++ [dealt .signers]
  let s₂ j (e : ε) (pts : Points) (wide : Fin 1301 → ℤ) (ph : KeyPhase ω) (v : List Fp) : Making ε ω := { s j with
    coins := (k₁ j).erase .dither, prep := { p₁ j with listed := some ({ L₁ with own := own₁ j }, 0), engine := some e, products := v }
    fourth := some ({ L₁ with own := own₁ j }, 0), points := pts, wide := wide, phase := ph }
  let z₂ (ph : KeyPhase ω) (v : List Fp) : Making ε ω :=
    { z with prep := { z.prep with listed := some (L₁, 0), products := v }, fourth := some (L₁, 0), phase := ph }
  have c2 : Goes ((making O expand K E R).step c₂ { z with phase := .upload [] } L₁) ⟨fs₂, _⟩ c₂ (z₂ .key z.prep.products) := .inl (by
    simp only [making, Making.step, Making.keys, z₂, read₁.np, Making.opening, Making.gen, gc, read₁.par]; rfl)
  refine (parties_or (x := fun j => (making O expand K (A j) R).step (ch₂ j) { s j with coins := (k₁ j).erase .dither, prep := p₁ j, phase := .upload (mine j) }
      { L₁ with own := own₁ j }) (P := fun j => ∃ e pts wide d, (making O expand K (A j) R).step (ch₂ j)
        { s j with coins := (k₁ j).erase .dither, prep := p₁ j, phase := .upload (mine j) } { L₁ with own := own₁ j } =
        .ok (.round ⟨fs₂, (rnds j).getD 0 [] :: d⟩, ch' j, s₂ j e pts wide .key (p₁ j).products) ∧ List.Forall₂ (Formed ps j) fs₂ ((rnds j).getD 0 [] :: d) ∧
        ∀ l i t f, Passes ((A j).multiply e l i t f) (E.Sends ps.signers.length .multiply ·.2.1))
      (fun j hj => ?_) (fun j _ ⟨_, _, _, _, e, _⟩ => ⟨_, _, _, e⟩) c2).elim .inr fun two => ?_
  · obtain ⟨e1, e2, -⟩ := read₁'.alike j hj
    obtain ⟨e, ee, up⟩ := h4 j hj
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch' j) (keys j hj .early nofun)
    obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 (keys j hj .early nofun)
    have set : setKeys O K (ch₂ j) (s j).kem z.ctx (mine j) ((ps.keyed j).flatMap fun k => (x k j).1) = .ok (ch' j) := (hch j hj).1
    simp only [making, Making.step, Making.keys, s₂, (read₁.alike j hj).2.2.1, if_true, Making.gen, (ph j hj).2.1, Option.isNone_none, got j hj,
      (ph j hj).2.2.2, set, ok_bind', pure_ok, Coins.stream, ea, due, Making.dst]
    rcases deal_or (O := O) (ch := ch' j) (keys j hj .early nofun) (s j).new (R.masks (p₁ j).fresh ((ch' j).place = 0))
      (wideMasks O (O.prf a (purpose "draw") [ascii "wide", le 2 0])) with e' | ⟨u, pts, e', fit⟩ <;> rw [e']
    · exact .inl ⟨_, rfl, drawn⟩
    have last : Formed ps j (dealt .signers) u := fun m => by
      rw [e1, e2] at fit
      simpa only [dealt, plain, Field.sent, show j ∈ ps.places .signers from m, if_true, Field.entryOf, ite_self] using fit
    have formed (pad) := List.rel_append (List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .echo (tossName 1)) nofun
      (fits_bytes (h5 j hj 0 (by omega)).2)) (formed_engine hE (notNew hj) (up { L₁ with own := own₁ j } 1 f pad).1)) (.cons last .nil)
    simp only [ok_bind', Prep.key, ee, due, ef, pure_ok, Making.opening, Making.gen, (ph j hj).2.1, Option.isNone_none, e1, kf j hj]
    exact .inr ⟨_, pts, _, _, ok_next (formed _) _, formed _, (up ..).2⟩
  choose! e₂ pts₂ wide d₂ g1 g2 g3 using two
  refine .inl (ahead read₁' (fun j hj => ⟨.inl (g1 j hj), g2 j hj⟩) c2 (fun f hf => (f2.1 f hf).1) f2.2 ?_)
  /- The key step comes back, and the products go out with the opening of toss 4. -/
  refine Runs.either fine old (fun g e p => made_hands hE read₁.par p fun f hf => (f2.1 f (show f ∈ fs₂ from e ▸ hf)).2) fun L₂ own₂ ch₃ read₂ _ => ?_
  have sid₂ : (c₂.absorb O L₂).sid = c₂.sid := by simp only [Chan.absorb, read₁.task]
  generalize c₂.absorb O L₂ = c₃ at *
  have f3 := engine_round hE .multiply (f := [tossing' 4 .signers .signers]) (by
    simpa using ⟨fine_plain (r := .echo _) nofun (by simp) (by simpa using sane_bytes (by norm_num)), rfl, nofun⟩)
  let fs₃ := [tossing' 4 .signers .signers] ++ E.fields .multiply ps.signers.length
  have c3 : Goes ((making O expand K E R).step c₃ (z₂ .key z.prep.products) L₂) ⟨fs₃, _⟩ c₃ (z₂ .products z.prep.products) := .inl (by
    simp only [making, Making.step, Making.next, z₂, read₂.np, Making.opening, Making.gen, gc, read₂.par]; rfl)
  refine (parties_or (x := fun j => (making O expand K (A j) R).step (ch₃ j) (s₂ j (e₂ j) (pts₂ j) (wide j) .key (p₁ j).products) { L₂ with own := own₂ j })
      (P := fun j => ∃ e pts v d, (making O expand K (A j) R).step (ch₃ j) (s₂ j (e₂ j) (pts₂ j) (wide j) .key (p₁ j).products) { L₂ with own := own₂ j } =
        .ok (.round ⟨fs₃, (rnds j).getD 3 [] :: d⟩, ch₃ j, s₂ j e pts (wide j) .products v) ∧ List.Forall₂ (Formed ps j) fs₃ ((rnds j).getD 3 [] :: d))
      (fun j hj => ?_) (fun j _ ⟨_, _, _, _, e, _⟩ => ⟨_, _, _, e⟩) c3).elim .inr fun three => ?_
  · obtain ⟨e1, e2, e3, -⟩ := read₂.alike j hj
    obtain ⟨t, et⟩ := coin_ok (O := O) (ch := ch₃ j) (n := 4) (rnds := rnds) (p := (s₂ j (e₂ j) (pts₂ j) (wide j) .key (p₁ j).products).prep)
      ⟨_, rfl, by rw [(read₂.same j hj).2.1, sid₂]; exact opens _⟩ (ι := 0) (by omega) (l := { L₂ with own := own₂ j })
      fun i hi => read₂.entry 0 _ rfl trivial i hi
    obtain ⟨f, ef⟩ := draws_ok (O := O) (ch := ch₃ j) (keys j hj .early nofun)
    simp only [s₂] at et
    rcases (g3 j hj { L₂ with own := own₂ j } 1 t f).or with ⟨a, eu, ta⟩ | ⟨u, eu, fit⟩ <;>
      simp only [making, Making.step, Making.next, s₂, e3, if_true, Prep.multiply, show Prep.coin _ _ _ _ 1 = _ from et, due, ef, eu, ok_bind', pure_ok,
        Making.gen, (ph j hj).2.1, Option.isNone_none, Making.opening, e1, kf j hj] <;>
      rcases (fair_dealt (O := O) (ch₃ j) (pts₂ j) (Landed.tail { L₂ with own := own₂ j } 1)).or with e' | ⟨pts, e'⟩ <;> rw [e']
    · first | exact .inl ⟨_, rfl, drawn⟩ | exact .inl ⟨_, rfl, ta⟩
    · exact .inl ⟨_, rfl, ta⟩
    · exact .inl ⟨_, rfl, drawn⟩
    have formed := List.Forall₂.cons (R := Formed ps j) (formed_plain (a := .signers) (b := .signers) (r := .echo (tossName 4)) nofun
      (fits_bytes (h5 j hj 3 (by omega)).2)) (formed_engine hE (notNew hj) fit)
    exact .inr ⟨_, pts, _, _, ok_next formed _, formed⟩
  choose! e₃ pts₃ v₃ d₃ i1 i2 using three
  refine .inl (ahead read₂ (fun j hj => ⟨.inl (i1 j hj), i2 j hj⟩) c3 (fun f hf => (f3.1 f hf).1) f3.2 ?_)
  /- The products come back, and the test on dealt shares goes out with the program's first round. -/
  refine Runs.either fine old (fun g e p => made_hands hE read₂.par p fun f hf => (f3.1 f (show f ∈ fs₃ from e ▸ hf)).2) fun L₃ own₃ ch₄ read₃ _ => ?_
  have sid₃ : (c₃.absorb O L₃).sid = c₂.sid := by simp only [Chan.absorb, read₂.task, sid₂]
  generalize c₃.absorb O L₃ = c₄ at *
  obtain ⟨t, et⟩ := (opens L₁.own).toss (ι := 3) (by omega) (l' := L₃) fun i hi => read₃.entry 0 _ rfl trivial i hi
  let y₄ j := Prep.takeProducts (A j) (ch₄ j) (s₂ j (e₃ j) (pts₃ j) (wide j) .products (v₃ j)).prep { L₃ with own := own₃ j } 1
  have four j (hj : j ∈ ps.places .all) : ∃ (e : ε) (v : List Fp), (∃ a, y₄ j = .error a ∧ Tested a) ∨
      y₄ j = .ok (s₂ j e (pts₃ j) (wide j) .products v).prep := by
    rcases ((hA j hj).projected (e₃ j) { L₃ with own := own₃ j } 1).or with ⟨a, eu, ta⟩ | ⟨u, eu, -⟩ <;>
      simp only [y₄, Prep.takeProducts, s₂, (read₃.alike j hj).2.2.1, if_true, due, eu, ok_bind', pure_ok]
    exacts [⟨e₃ j, [], .inl ⟨a, rfl, ta⟩⟩, ⟨_, _, .inr rfl⟩]
  choose! e₄ v₄ j1 using four
  rcases (along (fun j => (p₁ j).fresh) v₄ (L₃.values P 1) t).or with ⟨a, hu, ta⟩ | ⟨⟨u, on⟩, hu, w, next, hw, three, few, rest⟩
  · refine .inr (.inl ⟨a, ?_, ta⟩)
    simp only [making, Making.step, Making.next, z₂, due, ok_bind', Making.gen, gc, Option.isNone_none, if_true, sid₃, show toss O c₂.sid L₁ 0 3 L₃ 0 4 = _ from et,
      Prep.takeProducts, read₃.np, Bool.false_eq_true, pure_ok, if_false, hu]
    rfl
  dsimp only at hw three few rest
  rcases (fair_vectors (O := O) t).or with eg | ⟨g, eg⟩
  · refine .inr (.inl ⟨.Draw, ?_, drawn⟩)
    simp only [making, Making.step, z₂, due, ok_bind', Making.gen, gc, Option.isNone_none, if_true, sid₃, show toss O c₂.sid L₁ 0 3 L₃ 0 4 = _ from et,
      Prep.takeProducts, read₃.np, Bool.false_eq_true, pure_ok, if_false, hu, eg]
    rfl
  have read₄ := read₃.tossed g
  have c4 : Goes ((making O expand K E R).step c₄ (z₂ .products z.prep.products) L₃) ⟨dealFields .signers (u.length - 6), _⟩ (c₄.tossed O g) (z₂ (.dealTest on) []) := .inl (by
    simp only [making, Making.step, Making.next, z₂, due, ok_bind', Making.gen, gc, Option.isNone_none, if_true, sid₃, show toss O c₂.sid L₁ 0 3 L₃ 0 4 = _ from et,
      Prep.takeProducts, read₃.np, Bool.false_eq_true, pure_ok, if_false, hu, eg, show (c₄.tossed O g).party = c₄.party from rfl, false_and, Making.dst, testRound, Prep.pending, pad_length]
    rfl)
  refine (parties_or (x := fun j => (making O expand K (A j) R).step (ch₄ j) (s₂ j (e₃ j) (pts₃ j) (wide j) .products (v₃ j)) { L₃ with own := own₃ j })
      (P := fun j => ∃ d, (making O expand K (A j) R).step (ch₄ j) (s₂ j (e₃ j) (pts₃ j) (wide j) .products (v₃ j)) { L₃ with own := own₃ j } =
        .ok (.round ⟨dealFields .signers (u.length - 6), d⟩, (ch₄ j).tossed O g, s₂ j (e₄ j) (pts₃ j) (wide j) (.dealTest (next j)) []) ∧
        List.Forall₂ (Formed ps j) (dealFields .signers (u.length - 6)) d)
      (fun j hj => ?_) (fun j _ ⟨_, e, _⟩ => ⟨_, _, _, e⟩) c4).elim .inr fun five => ?_
  · obtain ⟨e1, e2, e3, -⟩ := read₃.alike j hj
    obtain ⟨ew, lw⟩ := hw j (show j ∈ ps.places .signers from all ▸ hj)
    rcases j1 j hj with ⟨a, tp, ta⟩ | tp <;> simp only [y₄, s₂] at tp
    · refine .inl ⟨a, ?_, ta⟩
      simp only [making, Making.step, Making.next, s₂, due, ok_bind', Making.gen, (ph j hj).2.1, Option.isNone_none, if_true, (read₃.same j hj).2.1, sid₃,
        show toss O c₂.sid { L₁ with own := own₁ j } 0 3 { L₃ with own := own₃ j } 0 4 = _ from et, tp]
      rfl
    simp only [making, Making.step, Making.next, s₂, due, ok_bind', Making.gen, (ph j hj).2.1, Option.isNone_none, if_true, (read₃.same j hj).2.1, sid₃,
      show toss O c₂.sid { L₁ with own := own₁ j } 0 3 { L₃ with own := own₃ j } 0 4 = _ from et, tp, e3, e2,
      show Landed.values { L₃ with own := own₃ j } P 1 = L₃.values P 1 from rfl, ew, eg, show ((ch₄ j).tossed O g).party = (ch₄ j).party from rfl, and_self, Making.dst]
    rcases test_or (O := O) t (pts₃ j) with e' | ⟨v, e', lv⟩ <;> rw [e']
    · exact .inl ⟨_, rfl, drawn⟩
    have lp : (Prep.pending O ((ch₄ j).tossed O g) (w j)).length = u.length := (pad_length _).trans lw
    refine .inr ⟨[packMod ((Prep.pending O ((ch₄ j).tossed O g) (w j)).take 6), packMod v, packMod ((Prep.pending O ((ch₄ j).tossed O g) (w j)).drop 6)],
      by simp only [ok_bind', pure_ok, testRound, lp], .cons (formed_all (by rw [List.length_take]; omega))
      (.cons (formed_plain (r := .listed) nofun (lv ▸ fits_pack v)) (.cons ?_ .nil))⟩
    have := formed_values (ps := ps) (j := j) ((Prep.pending O ((ch₄ j).tossed O g) (w j)).drop 6)
    rwa [List.length_drop, lp] at this
  choose! d₄ l1 l2 using five
  refine .inl (ahead read₄ (fun j hj => ⟨.inl (l1 j hj), l2 j hj⟩) c4 (by
      simpa [dealFields] using ⟨fine_all (by norm_num), fine_plain (r := .listed) nofun (by simp) (by simpa using sane_mod (.inl rfl) (by norm_num)),
        fine_values (by omega)⟩) (by simp [dealFields, senders, toAll, plain, Field.values])
    (go_test hE hA fine old (N := z.new) (rnds := rnds) rest read₃.task (fun j hj => ⟨⟨⟨⟨_, rfl, sid₃ ▸ opens _⟩, rfl, fun _ => keys j hj _ nofun, fun _ => nofun, nofun⟩,
      ⟨(ph j hj).2.1, (ph j hj).2.2.1⟩, keys j hj _ nofun⟩, rfl⟩) ⟨gc, rfl⟩ rfl ⟨_, rfl, sid₃ ▸ opens L₁.own⟩))
theorem begin_met : Begin := fun ε ω O => by
  let s (k : Coins) : Making ε ω := ⟨none, ⟨[]⟩, [], [], k, .start, none, 0, 0, .nonces⟩
  let x : Bytes × Bytes := (List.replicate 1568 0, [])
  let ps : Parties := ⟨false, [1, 2], 0⟩
  refine ⟨⟨fun _ => [], fun _ _ => some x, fun _ _ => some []⟩, ps, fun j => ⟨ps, j, fun _ => [], [], [], true, some [], 1, none⟩,
    ⟨ps, 0, fun _ => [], [], [], false, some [], 1, none⟩, fun _ => s ⟨[], some [], fun _ => none⟩, s .empty, fun _ => List.replicate 64 0, rfl,
    ⟨by simp [Parties.Fine, ps], rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, nofun, nofun,
      fun _ _ => ⟨rfl, rfl, nofun, List.length_replicate⟩⟩, nofun, rfl, rfl, [], rfl, fun i _ => ⟨⟨rfl, rfl, rfl, rfl⟩, _, (ps.keyed i).map fun _ => x, rfl,
      mapM_ok fun j _ => by simp only [Coins.stream, Coins.erase, Function.update_of_ne (show Key.early ≠ .dither from nofun)]; rfl, fun j hj => ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hj), List.getElem_map]
  exact ⟨rfl, List.length_replicate⟩
theorem honestPrep : HonestPrep := ⟨batchEnds, keygenEnds, begin_met⟩
end Refine.MoulinUnaided.Wire.Run
