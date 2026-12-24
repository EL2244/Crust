import RangeKeys.Witness.Steps
/-! # An honest run -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function
variable {G : Setting} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U}

/-- The process that has done nothing, and one that has taken the digests of the dealers that meet `done`. -/
def taking (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (done : Party G → Prop) : Process G :=
  ⟨fun i => if done i then some fun b => (sealedAt g a.2 (κ, i, b)).1 else none, none, none, none, fun _ => none, fun _ => none⟩
def dealtAt (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (l : Party G) : (Ask.deal (G := G)).Value :=
  (fun b => sealedAt g a.2 (κ, l, b), fun b j => if j ∈ G.C then (coinsAt g (κ, l, b)).share j else 0)
theorem deal_phase : ∃ s, Runs g a κ (G.Cᶜ.toList.map fun l => ⟨l, .deal, dealtAt g a κ l⟩) .empty s ∧
    (∀ l, s.proc κ l = taking g a κ fun _ => False) ∧ ∀ l ∉ G.C, s.dealt κ l := by
  obtain ⟨s, r, h1, h2⟩ := phase (g := g) (a := a) (κ := κ) (fun l => ⟨l, .deal, dealtAt g a κ l⟩)
    (fun done s => (∀ l, s.proc κ l = taking g a κ fun _ => False) ∧ ∀ l, s.dealt κ l ↔ done l) G.Cᶜ.toList (nodup_toList _)
    (fun done l s hl hd ⟨h1, h2⟩ => by
      refine ⟨{ s with dealt := update s.dealt κ (update (s.dealt κ) l True) }, ⟨mem_hs.1 hl, ?_⟩, h1, fun j => ?_⟩
      · simp only [act]
        rw [if_neg (mt (h2 l).1 hd)]
        exact (fixed_then (fixed_each (v := fun b => sealedAt g a.2 (κ, l, b)) fun _ => rfl) _).trans
          (fixed_then (fixed_each (v := fun b => (coinsAt g (κ, l, b)).share) fun _ => rfl) _)
      · by_cases e : j = l <;> simp [e, h2])
    (fun _ => False) (fun _ _ => id) .empty ⟨fun l => by simp [State.empty, taking], fun l => Iff.rfl⟩
  exact ⟨s, r, h1, fun l hl => (h2 l).2 (.inl (mem_hs.2 hl))⟩
theorem take_phase {s : State G} (h1 : ∀ l, s.proc κ l = taking g a κ fun _ => False) (h2 : ∀ l ∉ G.C, s.dealt κ l) (m) :
    ∃ s', Runs g a κ ((G.Cᶜ.toList ×ˢ G.Cᶜ.toList).map fun x => ⟨x.1, .take x.2, ()⟩) s s' ∧
      Like κ m (taking g a κ (· ∉ G.C)) False s' := by
  obtain ⟨s', r, h3, h4⟩ := phase (g := g) (a := a) (κ := κ) (fun x : Party G × Party G => ⟨x.1, .take x.2, ()⟩)
    (fun done s => (∀ l, s.proc κ l = taking g a κ fun i => done (l, i)) ∧ ∀ l ∉ G.C, s.dealt κ l)
    (G.Cᶜ.toList ×ˢ G.Cᶜ.toList) ((nodup_toList _).product (nodup_toList _))
    (fun done x s hx hd ⟨h1, h2⟩ => by
      obtain ⟨l, i⟩ := x
      obtain ⟨hl, hi⟩ := List.mem_product.1 hx
      refine ⟨s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (some fun b => (sealedAt g a.2 (κ, i, b)).1) },
        ⟨mem_hs.1 hl, ?_⟩, fun j => ?_, h2⟩
      · simp only [act]
        rw [if_pos ⟨mem_hs.1 hi, h2 i (mem_hs.1 hi), by rw [h1]; exact if_neg hd⟩]
        exact fixed_then (fixed_each (v := fun b => sealedAt g a.2 (κ, i, b)) fun _ => rfl) _
      · rw [put_proc]
        by_cases e : j = l
        · subst e
          rw [if_pos ⟨rfl, rfl⟩, h1]
          simp only [taking, Process.mk.injEq, and_true]
          funext n
          by_cases e' : n = i <;> simp [e']
        · rw [if_neg fun x => e x.2, h1]; simp [e])
    (fun _ => False) (fun _ _ => id) s ⟨h1, h2⟩
  refine ⟨s', r, fun l hl => ?_, h4, False.elim⟩
  rw [h3]; congr 1; funext i
  simp [List.mem_product, hl]
theorem fixed_respond {u : (x : Need G) → x.Ans} {s : State G} {l π v c} (h : ∀ j, (s.proc κ l).load v j ≤ G.B * 2 ^ 32) :
    fixed u (respond s κ l π v c) = .pure (some (u (.response κ π v l c)), s) := by rw [respond, if_pos h]; rfl

theorem honestRun : HonestRun := by
  intro G E w hG g a κ d₀ r P K S terms msg v hd₀ hP hK hS hv hB hs
  have hN := hG.size.2
  let d : Deal G := { d₀ with counted := G.Cᶜ, cm := fun i b => (sealedAt g a.2 (κ, i, b)).1 }
  let π : Plan G := ⟨d, r, P, K, ∑ i, (sealedAt g a.2 (κ, K i, d.key (K i))).2.1⟩
  let sum := ∑ i, (sealedAt g a.2 (κ, π.place (some v) i)).2.2
  let H (x : Bytes) : Out := g (.h x)
  let t := image a.2 (total g κ π none)
  let W := ∑ i, enc G.b (image a.2 (coinsAt g (κ, π.place (some v) i)).x)
  let mu := take 64 (H (take 64 (H (PK.of a t).encode) ++ msg))
  let ct := take 48 (H (mu ++ w1Encode (steered G.R a.2 (dec W))))
  let c := sampleInBall (H ct)
  let rq : Request G := ⟨msg, mu, sum⟩
  let m := G.str (PK.of a t) terms
  have hd : d.Ok := ⟨by
    have := hG.card_le; have := hG.three
    show G.f + 1 ≤ #G.Cᶜ; rw [card_compl, Fintype.card_fin]; omega, hd₀.2⟩
  have hπ : π.Ok := ⟨fun i => mem_compl.2 (hP i), hK⟩
  have honest : ∀ w i, (π.place w i).1 ∉ G.C := fun w i => by
    cases w with
    | none => obtain ⟨k, e⟩ := hK i; exact (show K i ∉ G.C from e ▸ hP k)
    | some v => exact hP _
  have sh : ∀ l w i, shareAt g κ l π w i = (coinsAt g (κ, π.place w i)).share l := fun l w i => if_neg (honest w i)
  have ops : ∀ w, atZero S (fun l i => (shareAt g κ l π w i).1) = fun i => (coinsAt g (κ, π.place w i)).op := fun w => by
    funext i; rw [atZero_apply]; simp only [sh]; exact atZero_op S hN _
  have key : π.sum - (∑ i, (commitAt g (κ, π.place none i) (coinsAt g (κ, π.place none i)).op).2).1 = t := by
    simp only [π, t, total, Prod.fst_sum, image_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [sealedAt, content, if_pos (hd.2 (K i)).1, Prod.fst_add]
    exact add_sub_cancel_right _ _
  have nonce : sum - (∑ i, (commitAt g (κ, π.place (some v) i) (coinsAt g (κ, π.place (some v) i)).op).2).2 = W := by
    simp only [sum, W, Prod.snd_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ¬ (π.place (some v) i).2.val < G.ks := not_lt.2 ((hd.2 _).2.1 _)
    simp only [sealedAt, content, if_neg this, Prod.snd_add]
    exact add_sub_cancel_right _ _
  let p1 := taking g a κ (· ∉ G.C)
  let p2 : Process G := { p1 with deal := some d }
  let p3 : Process G := { p2 with plan := some π }
  let p4 : Process G := { p3 with t := some t }
  let p5 : Process G := { p4 with req := update p4.req v (some rq) }
  let p6 : Process G := { p5 with known := update p5.known v (some c) }
  obtain ⟨s1, r1, a1, b1⟩ := deal_phase (g := g) (a := a) (κ := κ)
  obtain ⟨s2, r2, l2⟩ := take_phase a1 b1 m
  obtain ⟨s3, r3, l3⟩ := sweep (g := g) (a := a) (p' := p2) (W' := False) (fun _ => ⟨.echoDeal d, ()⟩) (fun l s hl h _ =>
    ⟨s.put κ l p2, by
      simp only [act, h]
      rw [if_pos ⟨rfl, hd, fun i hi => if_pos (mem_compl.1 hi)⟩]; rfl, rfl, rfl, fun _ => id, False.elim⟩) l2
  let spare (l : Party G) : (Ask.spares (G := G)).Value := fun i b =>
    if i ∉ G.C ∧ d.Spare i b then ((coinsAt g (κ, i, b)).share l, (coinsAt g (κ, i, b)).x, (coinsAt g (κ, i, b)).op) else 0
  obtain ⟨s4, r4, l4⟩ := sweep (g := g) (a := a) (p' := p2) (W' := False) (fun l => ⟨.spares, spare l⟩) (fun l s hl h all =>
    ⟨s, by
      simp only [act, h, p2]
      rw [if_pos ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩]
      exact fixed_then (fixed_each (v := spare l) fun i => fixed_each fun b => by
        simp only [spare]; split <;> rfl) _, put_self h, rfl, fun _ => id, False.elim⟩) l3
  obtain ⟨s5, r5, l5⟩ := sweep (g := g) (a := a) (p' := p3) (W' := False) (fun _ => ⟨.echoPlan π, ()⟩) (fun l s hl h all =>
    ⟨s.put κ l p3, by
      simp only [act]
      rw [if_pos ⟨by rw [h]; rfl, ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩, hπ⟩, h]
      rfl, rfl, rfl, fun _ => id, False.elim⟩) l4
  obtain ⟨s6, r6, l6⟩ := sweep (g := g) (a := a) (p' := p3) (W' := False)
    (fun l => ⟨.openKey, fun i => (shareAt g κ l π none i).1⟩) (fun l s hl h all =>
    ⟨s, by
      simp only [act, h, p3]
      rw [if_pos ⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩]
      rfl, put_self h, rfl, fun _ => id, False.elim⟩) l5
  obtain ⟨s7, r7, l7⟩ := sweep (g := g) (a := a) (p' := p4) (W' := True)
    (fun _ => ⟨.vouch (atZero S fun l i => (shareAt g κ l π none i).1) terms, ()⟩) (fun l s hl h all =>
    ⟨{ s.put κ l p4 with vouched := (l, m) :: s.vouched }, by
      simp only [act, h, p3]
      rw [if_pos ⟨⟨by rw [h], quorum_all fun j hj => by rcases all j hj with e | e <;> rw [e]⟩, rfl⟩, ops]
      refine (fixed_then (fixed_pads π none fun _ => rfl) _).trans ?_
      simp only [Option.elim, key]; rfl, rfl, rfl, fun _ => List.mem_cons_of_mem _, fun _ => .inr List.mem_cons_self⟩) l6
  obtain ⟨s8, r8, l8⟩ := sweep (g := g) (a := a) (p' := p5) (W' := True) (fun _ => ⟨.request v msg sum, ()⟩)
    (fun l s hl h all => ⟨s.put κ l p5, by
      simp only [act, h, p4, p3]
      rw [if_pos ⟨hv, rfl⟩]; rfl, rfl, rfl, fun _ => id, .inl⟩) l7
  have holds : ∀ (s : State G) l, l ∉ G.C → (∀ j ∉ G.C, s.proc κ j = p5 ∨ s.proc κ j = p6) → s.HoldsRequest κ l π v rq :=
    fun s l hl all => by
      have e : ∀ j ∉ G.C, (s.proc κ j).plan = some π ∧ (s.proc κ j).req v = some rq := fun j hj => by
        rcases all j hj with e | e <;> rw [e] <;> exact ⟨rfl, update_self ..⟩
      exact ⟨(e l hl).1, (e l hl).2, quorum_all fun j hj => ⟨(e j hj).1, rq, (e j hj).2, rfl, rfl⟩⟩
  have e5 : p5.req v = some rq := update_self ..
  have e5' : p5.plan = some π := rfl
  obtain ⟨s9, r9, l9⟩ := sweep (g := g) (a := a) (p' := p5) (W' := True)
    (fun l => ⟨.open v, fun i => (shareAt g κ l π (some v) i).1⟩) (fun l s hl h all =>
    ⟨s, by
      simp only [act, h, e5, e5']
      rw [if_pos (holds s l hl fun j hj => .inl ((all j hj).elim id id))]
      rfl, put_self h, rfl, fun _ => id, .inl⟩) l8
  let z (l : Party G) : Vec 5 Fq := ans g a.2 (.response κ π v l c)
  have fits : ∀ u ≤ v, ∀ j, p6.load u j ≤ G.B * 2 ^ 32 := fun u hu j =>
    (load_le (o := H ct) rfl hu j).trans (by rw [worst, ← mul_assoc]; exact Nat.mul_le_mul_right _ hB)
  obtain ⟨s10, r10, l10⟩ := sweep (g := g) (a := a) (p' := p6) (W' := True)
    (fun l => ⟨.answer v (atZero S fun l i => (shareAt g κ l π (some v) i).1), z l⟩) (fun l s hl h all =>
    ⟨s.put κ l p6, by
      simp only [act, h, e5, e5']
      rw [if_pos (holds s l hl all), ops, show p5.known v = none from rfl, Option.elim]
      refine (fixed_then (fixed_pads π (some v) fun _ => rfl) _).trans ?_
      simp only [Option.elim, rq, nonce]
      refine (fixed_then (x := (ct, c)) rfl _).trans ?_
      have f1 : ∀ j, ((s.put κ l p6).proc κ l).load v j ≤ G.B * 2 ^ 32 := by rw [put_same]; exact fits v le_rfl
      have f2 := fixed_respond (u := ans g a.2) (π := π) (c := c) f1
      dsimp only
      split
      · exact f2
      · rename_i hn; exact absurd (fits 0 (Nat.zero_le _)) hn, rfl, rfl, fun _ => id, .inl⟩) l9
  refine ⟨dealtAt g a κ, spare, fun l i => (shareAt g κ l π none i).1, fun l i => (shareAt g κ l π (some v) i).1, z, s10,
    ((((((((r1.append r2).append r3).append r4).append r5).append r6).append r7).append r8).append r9).append r10,
    mu, ct, c, rfl, rfl, fun l hl => ⟨l10.vouched trivial l hl, by rw [l10.proc l hl]; rfl,
      holds s10 l hl fun j hj => .inr (l10.proc j hj), by rw [l10.proc l hl]; exact update_self ..⟩, ?_⟩
  show atZero S (fun l => ∑ i, (shareAt g κ l π (some v) i).2 + scale c (∑ i, (shareAt g κ l π none i).2)) = _
  rw [atZero_add, atZero_scale, atZero_sum, atZero_sum, modq_add, modq_scale]
  simp only [sh, atZero_vec S hN, total, Prod.fst_sum, modq_sum]; rfl
end RangeKeys.Witness
