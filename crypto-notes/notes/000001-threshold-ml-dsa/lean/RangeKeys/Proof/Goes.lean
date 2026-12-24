import RangeKeys.Proof.Decode
import RangeKeys.Witness.Run
import Nilas.Proof.CorrectOutputs
/-! # Key generation and signing beside corrupt dealers, and the signature -/
noncomputable section
namespace RangeKeys.Progress
open Common ShortLived Witness Classical Finset Function
variable {G : Setting} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U} {E : Fin G.f ↪ Party G} {n : ℕ} {π : Plan G}

/-- Each honest party `l` in turn passes from `p l` to `p' l`. -/
theorem sweepEach {p p' : Party G → Process G} (x : Party G → (x : Ask G) × x.Value)
    (step : ∀ l s, l ∉ G.C → s.proc κ l = p l → (∀ j ∉ G.C, s.proc κ j = p j ∨ s.proc κ j = p' j) → ∃ s',
      fixed (ans g a.2) (act s κ l a (x l).1) = .pure (some (x l).2, s') ∧ s'.proc = (s.put κ l (p' l)).proc)
    {s : State G} (hs : ∀ l ∉ G.C, s.proc κ l = p l) :
    ∃ s', Runs g a κ (G.Cᶜ.toList.map fun l => ⟨l, x l⟩) s s' ∧ ∀ l ∉ G.C, s'.proc κ l = p' l := by
  obtain ⟨s', r, h⟩ := phase (g := g) (a := a) (κ := κ) (fun l => ⟨l, x l⟩)
    (fun done s => ∀ l ∉ G.C, s.proc κ l = if done l then p' l else p l) G.Cᶜ.toList (nodup_toList _)
    (fun done l s hl hd h1 => by
      have hl := mem_hs.1 hl
      obtain ⟨s', e1, e2⟩ := step l s hl (by rw [h1 l hl, if_neg hd]) fun j hj => by rw [h1 j hj]; split <;> simp
      refine ⟨s', ⟨hl, e1⟩, fun j hj => ?_⟩
      rw [e2, put_proc, h1 j hj]; by_cases e : j = l <;> simp [e])
    (fun _ => False) (fun _ _ => id) s fun l hl => by simpa using hs l hl
  exact ⟨s', r, fun l hl => by rw [h l hl, if_pos (.inl (mem_hs.2 hl))]⟩
/-- A process that has taken the digests of the deal from the dealers that meet `done`. -/
def took (d : Deal G) (done : Party G → Prop) : Process G :=
  ⟨fun i => if done i then some (d.cm i) else none, none, none, none, fun _ => none, fun _ => none⟩
theorem give_phase (d : Deal G) (hd : ∀ i ∈ d.counted, i ∉ G.C → ∀ b, d.cm i b = (cover g a κ (i, b)).1) {s : State G}
    (h1 : ∀ l, s.proc κ l = Witness.taking g a κ fun _ => False) (h2 : ∀ l ∈ d.counted, l ∉ G.C → s.dealt κ l) :
    ∃ s', Runs g a κ ((G.Cᶜ.toList ×ˢ d.counted.toList).map (taking d)) s s' ∧
      (∀ l ∉ G.C, s'.proc κ l = took d (· ∈ d.counted)) ∧ s'.dealt = s.dealt := by
  obtain ⟨s', r, h3, h4⟩ := phase (g := g) (a := a) (κ := κ) (taking d)
    (fun done s' => (∀ l, s'.proc κ l = took d fun i => done (l, i)) ∧ s'.dealt = s.dealt)
    (G.Cᶜ.toList ×ˢ d.counted.toList) ((nodup_toList _).product (nodup_toList _))
    (fun done x s hx hn ⟨h1, h3⟩ => by
      obtain ⟨l, i⟩ := x
      obtain ⟨hl, hc⟩ := List.mem_product.1 hx
      have no : (s.proc κ l).got i = none := by rw [h1]; exact if_neg hn
      refine ⟨s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (some (d.cm i)) }, ?_, fun j => ?_, h3⟩
      · unfold taking; split
        · rename_i hi
          refine ⟨mem_hs.1 hl, ?_⟩
          simp only [act]
          rw [if_pos ⟨hi, no⟩]; rfl
        · rename_i hi
          refine ⟨mem_hs.1 hl, ?_⟩
          simp only [act]
          rw [if_pos ⟨hi, h3 ▸ h2 i (mem_toList.1 hc) hi, no⟩, show d.cm i = _ from funext (hd i (mem_toList.1 hc) hi)]
          exact fixed_then (fixed_each (v := fun b => sealedAt g a.2 (κ, i, b)) fun _ => rfl) _
      · rw [put_proc]
        by_cases e : j = l
        · subst e
          rw [if_pos ⟨rfl, rfl⟩, h1]
          simp only [took, Process.mk.injEq, and_true]
          funext n
          by_cases e' : n = i <;> simp [e']
        · rw [if_neg fun x => e x.2, h1]; simp [e])
    (fun _ => False) (fun _ _ => id) s ⟨fun l => by rw [h1]; simp [Witness.taking, took], rfl⟩
  refine ⟨s', r, fun l hl => ?_, h4⟩
  rw [h3]; congr 1; funext i
  simp [List.mem_product, hl]
theorem Sound.pads {w} (h : Sound g a κ π w) : fixed (ans g a.2) (pads κ π w (openings g κ π w)) =
    .pure (some (∑ i, (commitAt g (κ, π.place w i) (coinsAt g (κ, π.place w i)).op).2)) := fixed_pads π w h.2.2
theorem whole (w l i) : shareAt g κ l π w i + theirs g κ π w l i = (lot g κ (π.place w i)).share l := by
  unfold shareAt theirs; split
  exacts [zero_add _, add_zero _]
theorem share_poly (c : Coins G) (l) : c.share l = poly (c.op, modq c.x.1) c.coef l := rfl
theorem ops_yield (hG : G.Fit E n) (w) :
    Yields (fun l i => (shareAt g κ l π w i).1 + (theirs g κ π w l i).1) (openings g κ π w) :=
  yields_of hG (fun k i => ((lot g κ (π.place w i)).coef k).1) fun l _ => funext fun i => by
    rw [← Prod.fst_add, whole, share_poly]
    simp only [poly, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, openings]
theorem vec_poly (w l) : ∑ i, (shareAt g κ l π w i).2 + ∑ i, (theirs g κ π w l i).2 =
    poly (modq (total g κ π w).1) (fun k => ∑ i, ((lot g κ (π.place w i)).coef k).2) l := by
  simp only [← sum_add_distrib, ← Prod.snd_add, whole, share_poly]
  simp only [poly, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, sum_add_distrib, total, Prod.fst_sum, modq_sum, smul_sum]
  rw [sum_comm]; rfl
theorem poly_add {M : Type} [AddCommGroup M] [Module Fq M] (v v' : M) (u u' : Fin G.f → M) (l : Party G) :
    poly (v + v') (fun k => u k + u' k) l = poly v u l + poly v' u' l := by
  simp only [poly, smul_add, sum_add_distrib]; exact add_add_add_comm ..
theorem scale_poly (c : Fin 256 → ℤ) (v : Vec 5 Fq) (u : Fin G.f → Vec 5 Fq) (l : Party G) :
    scale c (poly v u l) = poly (scale c v) (fun k => scale c (u k)) l := by
  simp only [poly, scale_add, scale_sum, scale_smul]
theorem response_yields (hG : G.Fit E n) (v c) :
    Yields (fun l => ans g a.2 (.response κ π v l c) +
      (∑ i, (theirs g κ π (some v) l i).2 + scale c (∑ i, (theirs g κ π none l i).2)))
      (modq ((total g κ π (some v)).1 + scale c (total g κ π none).1)) :=
  yields_of hG (fun k => ∑ i, ((lot g κ (π.place (some v) i)).coef k).2 +
      scale c (∑ i, ((lot g κ (π.place none i)).coef k).2)) fun l _ => by
    show ∑ i, (shareAt g κ l π (some v) i).2 + scale c (∑ i, (shareAt g κ l π none i).2) + _ = _
    rw [add_add_add_comm, ← scale_add, vec_poly, vec_poly, modq_add, modq_scale]
    rw [scale_poly, poly_add]

theorem makesKey : MakesKey := by
  intro G E w hG g a κ π terms hπ hon hsum hs
  let d := π.deal
  let t := image a.2 (total g κ π none)
  let m := G.str (PK.of a t) terms
  have key : π.sum - (∑ i, (commitAt g (κ, π.place none i) (coinsAt g (κ, π.place none i)).op).2).1 = t := by
    rw [hsum]
    simp only [t, total, Prod.fst_sum, image_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (π.place none i).2.val < G.ks := (hπ.2.1.2 (π.K i)).1
    simp only [cover, content, if_pos this, Prod.fst_add]
    exact add_sub_cancel_right _ _
  let p1 := took d (· ∈ d.counted)
  let p2 : Process G := { p1 with deal := some d }
  let p3 : Process G := { p2 with plan := some π }
  let p4 : Process G := { p3 with t := some t }
  obtain ⟨s1, r1, a1, b1⟩ := deal_phase (g := g) (a := a) (κ := κ)
  obtain ⟨s2, r2, a2, b2⟩ := give_phase d hon a1 fun l _ => b1 l
  have l2 : Like κ m p1 False s2 := ⟨a2, b2 ▸ b1, False.elim⟩
  obtain ⟨s3, r3, l3⟩ := sweep (g := g) (a := a) (p' := p2) (W' := False) (fun _ => ⟨.echoDeal d, ()⟩) (fun l s hl h _ =>
    ⟨s.put κ l p2, by
      simp only [act, h]
      rw [if_pos ⟨rfl, hπ.2.1, fun i hi => if_pos hi⟩]
      rfl, rfl, rfl, fun _ => id, False.elim⟩) l2
  let spare (l : Party G) : (Ask.spares (G := G)).Value := fun i b =>
    if i ∉ G.C ∧ d.Spare i b then ans g a.2 (.spare (κ, i, b) l) else 0
  obtain ⟨s4, r4, l4⟩ := sweep (g := g) (a := a) (p' := p2) (W' := False) (fun l => ⟨.spares, spare l⟩) (fun l s hl h all =>
    ⟨s, by
      simp only [act, h, p2]
      rw [if_pos ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩]
      exact fixed_then (fixed_each (v := spare l) fun i => fixed_each fun b => by
        simp only [spare]; split <;> rfl) _, put_self h, rfl, fun _ => id, False.elim⟩) l3
  obtain ⟨s5, r5, l5⟩ := sweep (g := g) (a := a) (p' := p3) (W' := False) (fun _ => ⟨.echoPlan π, ()⟩) (fun l s hl h all =>
    ⟨s.put κ l p3, by
      simp only [act]
      rw [if_pos ⟨by rw [h]; rfl, ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩, hπ.1⟩, h]
      rfl, rfl, rfl, fun _ => id, False.elim⟩) l4
  obtain ⟨s6, r6, l6⟩ := sweep (g := g) (a := a) (p' := p3) (W' := False)
    (fun l => ⟨.openKey, fun i => (shareAt g κ l π none i).1⟩) (fun l s hl h all =>
    ⟨s, by
      simp only [act, h, p3]
      rw [if_pos ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩]
      rfl, put_self h, rfl, fun _ => id, False.elim⟩) l5
  obtain ⟨s7, r7, l7⟩ := sweep (g := g) (a := a) (p' := p4) (W' := True)
    (fun _ => ⟨.vouch (openings g κ π none) terms, ()⟩) (fun l s hl h all =>
    ⟨{ s.put κ l p4 with vouched := (l, m) :: s.vouched }, by
      simp only [act, h, p3]
      rw [if_pos ⟨⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩, rfl⟩]
      refine (fixed_then hπ.pads _).trans ?_
      simp only [Option.elim, key]; rfl, rfl, rfl, fun _ => List.mem_cons_of_mem _, fun _ => .inr List.mem_cons_self⟩) l6
  obtain ⟨who, hw⟩ : ∃ who : Fin G.D ↪ Party G, ∀ i, who i ∈ G.Cᶜ := by
    have : G.D ≤ #G.Cᶜ := le_trans (by unfold Setting.D; omega) (robust G E w hG).1
    exact ⟨(Fin.castLEEmb this).trans ((G.Cᶜ.equivFin.symm.toEmbedding).trans (.subtype _)), fun i => (G.Cᶜ.equivFin.symm _).2⟩
  exact ⟨dealtAt g a κ, spare, fun l i => (shareAt g κ l π none i).1, s7,
    (((((r1.append r2).append r3).append r4).append r5).append r6).append r7, fun _ _ => rfl, ops_yield hG none,
    fun l hl => by rw [l7.proc l hl]; exact ⟨rfl, rfl⟩,
    ⟨who, fun i => ⟨mem_compl.1 (hw i), .inl (l7.vouched trivial _ (mem_compl.1 (hw i)))⟩⟩, fun l hl => ⟨l7.vouched trivial l hl, by rw [l7.proc l hl]; exact ⟨rfl, rfl⟩⟩⟩
theorem load_mono (p : Process G) (v j) : p.load 0 j ≤ p.load v j :=
  sum_le_sum fun u _ => by cases p.known u; exacts [Nat.zero_le _, le_rfl]
theorem answers : Answers := by
  intro G E w hG g a κ π s v msg mu ct c hπ ready hv hmu hc after room hs sum
  have emu : fixed (ans g a.2) (digest needHash (PK.of a (image a.2 (total g κ π none))) msg) = .pure mu := hmu
  have ec : fixed (ans g a.2) (challengeOf needHash mu (steered G.R a.2 (dec (rounded g a κ π v)))) = .pure (ct, c) := hc
  let rq : Request G := ⟨msg, mu, sum⟩
  have nonce : sum - (∑ i, (commitAt g (κ, π.place (some v) i) (coinsAt g (κ, π.place (some v) i)).op).2).2 =
      rounded g a κ π v := by
    simp only [sum, rounded, Prod.snd_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ¬ (π.place (some v) i).2.val < G.ks := not_lt.2 ((hπ.2.1.2 _).2.1 _)
    simp only [cover, content, if_neg this, Prod.snd_add]
    exact add_sub_cancel_right _ _
  let p5 (l : Party G) : Process G := { s.proc κ l with req := update (s.proc κ l).req v (some rq) }
  let p6 (l : Party G) : Process G := after (p5 l)
  have e5 (l) : (p5 l).req v = some rq := update_self ..
  have e5' (l) (hl : l ∉ G.C) : (p5 l).plan = some π := (ready l hl).1
  obtain ⟨s8, r8, l8⟩ := sweepEach (g := g) (a := a) (p := s.proc κ) (p' := p5) (fun _ => ⟨.request v msg sum, ()⟩)
    (fun l s' hl h _ => ⟨s'.put κ l (p5 l), by
      simp only [act, h, (ready l hl).1, (ready l hl).2]
      rw [if_pos ⟨hv, (room l hl).1⟩]
      refine (fixed_then emu _).trans ?_
      simp only [p5, (ready l hl).1, (ready l hl).2]; rfl, rfl⟩) fun _ _ => rfl
  have holds : ∀ (s : State G) l, l ∉ G.C → (∀ j ∉ G.C, s.proc κ j = p5 j ∨ s.proc κ j = p6 j) → s.HoldsRequest κ l π v rq :=
    fun s l hl all => by
      have e : ∀ j ∉ G.C, (s.proc κ j).plan = some π ∧ (s.proc κ j).req v = some rq := fun j hj => by
        rcases all j hj with e | e <;> rw [e] <;> exact ⟨e5' j hj, e5 j⟩
      exact ⟨(e l hl).1, (e l hl).2, quorum_all fun j hj => ⟨(e j hj).1, rq, (e j hj).2, rfl, rfl⟩⟩
  obtain ⟨s9, r9, l9⟩ := sweepEach (g := g) (a := a) (p := p5) (p' := p5)
    (fun l => ⟨.open v, fun i => (shareAt g κ l π (some v) i).1⟩) (fun l s' hl h all => ⟨s', by
      simp only [act, h, e5, e5' l hl]
      rw [if_pos (holds s' l hl fun j hj => .inl ((all j hj).elim id id))]
      rfl, put_self h⟩) l8
  obtain ⟨s10, r10, l10⟩ := sweepEach (g := g) (a := a) (p := p5) (p' := p6)
    (fun l => ⟨.answer v (openings g κ π (some v)), ans g a.2 (.response κ π v l c)⟩) (fun l s' hl h all =>
    ⟨s'.put κ l (p6 l), by
      have fits : ∀ j, (p6 l).load v j ≤ G.B * 2 ^ 32 := (room l hl).2.2
      have f1 : ∀ j, ((s'.put κ l (p6 l)).proc κ l).load v j ≤ G.B * 2 ^ 32 := by rw [put_same]; exact fits
      have f2 := fixed_respond (u := ans g a.2) (π := π) (c := c) f1
      have x : act s' κ l a (.answer v (openings g κ π (some v))) = pads κ π (some v) (openings g κ π (some v)) >>= fun o =>
          o.elim (pure (none, s')) fun pad => challengeOf needHash mu (steered G.R a.2 (dec (sum - pad.2))) >>= fun y =>
            if ∀ j, ({ p5 l with known := update (p5 l).known v (some y.2) } : Process G).load 0 j ≤ G.B * 2 ^ 32 then
              respond (s'.put κ l { p5 l with known := update (p5 l).known v (some y.2) }) κ l π v y.2 else pure (none, s') := by
        have h1 : (s'.proc κ l).plan = some π := h ▸ e5' l hl
        have h2 : (s'.proc κ l).req v = some rq := h ▸ e5 l
        have h3 : (s'.proc κ l).known v = none := h ▸ (room l hl).2.1
        rw [← h]
        simp only [act]
        split
        · rename_i π' r' y1 y2
          obtain rfl : π = π' := Option.some.inj (h1.symm.trans y1)
          obtain rfl : rq = r' := Option.some.inj (h2.symm.trans y2)
          rw [if_pos (holds s' l hl all), h3]; rfl
        · rename_i no; exact absurd h2 (no _ _ h1)
      rw [x]
      refine (fixed_then hπ.pads _).trans ?_
      simp only [Option.elim, nonce]
      refine (fixed_then ec _).trans ?_
      rw [if_pos fun j => (load_mono (p6 l) v j).trans (fits j)]
      exact f2, rfl⟩) l9
  exact ⟨_, _, s10, (r8.append r9).append r10, ops_yield hG (some v), response_yields hG v c,
    fun l hl => by rw [l10 l hl]; exact ready l hl, l10⟩

theorem signs : Signs := by
  intro G g a κ π v msg mu ct c s y W z h
  refine ⟨?_, fun hmu hc hn hz hh => ?_⟩
  · have := dec_sum_enc G.b (List.ofFn fun i => image a.2 (lot g κ (π.place (some v) i)).x)
    rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at this
    simpa only [W, y, rounded, total, image_sum, Function.comp_def, lot] using this
  · let H (x : Bytes) : Out := g (.h x)
    have pure_inj {β : Type} {x x' : β} (e : PMF.pure x = PMF.pure x') : x = x' :=
      (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
    have emu : take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg)) = mu := pure_inj hmu
    have ec : (take 48 (H (mu ++ w1Encode (steered G.R a.2 W))),
        sampleInBall (H (take 48 (H (mu ++ w1Encode (steered G.R a.2 W)))))) = (ct, c) := pure_inj hc
    obtain ⟨e1, e2⟩ := Prod.mk.inj ec
    rw [e1] at e2
    set r := a.2.app z - scale c (scaleUp (high (image a.2 s))) with hr
    have gap : W + rot (pick G.R a.2 W).val (column a.2) - r = noise a.2 c s y W := by
      have := gap_of_response a.2 c y s
      rw [hr, noise, add_sub_assoc (W - _), ← this]
      simp only [z, app_add, Nilas.app_unit]
      abel
    have reach : (fun i => useHint (h i) (r i)) = steered G.R a.2 W := funext fun i => by
      have := congrFun (useHint_makeHint_vec (r := r) (gap ▸ hn)) i
      rw [add_sub_cancel] at this
      simpa only [h, steered, Nilas.hintsFor, makeHint_form, add_sub_cancel] using this
    have fin : ct = take 48 (H (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg)) ++ w1Encode fun i =>
        useHint (h i) ((a.2.app z - scale (sampleInBall (H ct)) (scaleUp (high (image a.2 s)))) i))) := by
      rw [emu, e2, reach, e1]
    have out := Nilas.fixed_accepts H 55 (PK.of a (image a.2 s)) msg ⟨ct, z, h⟩
    rw [show (PK.of a (image a.2 s)).A = a.2 from rfl, show (PK.of a (image a.2 s)).t1 = high (image a.2 s) from rfl] at out
    dsimp only at out
    rw [eq_true (And.intro (And.intro hz fin) hh)] at out
    exact (fixed_via g (h := hash) (u := H) (fun _ => rfl) (accepts call 55 _ msg _)).trans out
theorem quietly : Quietly := by
  intro G g a κ π v c h s y W z
  have t0 (w) : total g κ π w = 0 := sum_eq_zero fun i _ => h _
  have i0 : image a.2 0 = 0 := by simp only [Common.image, Prod.fst_zero, Prod.snd_zero, modq_zero, app_zero, add_zero]
  have e0 : enc G.b 0 = 0 := funext fun i => by
    simp only [enc, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add]; rw [Nat.div_eq_of_lt (by norm_num [q]), Nat.cast_zero]
  have W0 : W = 0 := by
    have : rounded g a κ π v = 0 := sum_eq_zero fun i _ => by rw [h, i0, e0]
    funext i
    simp only [W, this, ShortLived.dec, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add]
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))]; rfl
  have l0 : modq (low (0 : Vec 6 Fq)) = 0 := funext fun i => by simp only [modq, low_form, Pi.zero_apply]; decide
  have h0 : scaleUp (high (0 : Vec 6 Fq)) = 0 := by have := scaleUp_high_add_low (0 : Vec 6 Fq); rwa [l0, add_zero] at this
  have z0 : z = modq (Nilas.unit (pick G.R a.2 W)) := by
    simp only [z, s, y, t0, Prod.fst_zero, scale_zero, add_zero, modq_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [noise, s, y, t0, W0, i0, l0, Prod.snd_zero, scale_zero, add_zero, sub_zero, modq_zero]
    rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  · rw [z0, size_lt_iff (by norm_num)]; intro i
    simp only [centred, modq, Nilas.unit]; split <;> decide
  · have : Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W) = fun _ => false := by
      funext i
      rw [z0, Nilas.app_unit, show s = 0 from t0 none, i0, h0, scale_zero, sub_zero, steered]
      generalize pick G.R a.2 W = k
      simp only [Nilas.hintsFor, W0, zero_add, ne_eq, not_true, decide_false]
    rw [this]; simp [weight]
end RangeKeys.Progress
