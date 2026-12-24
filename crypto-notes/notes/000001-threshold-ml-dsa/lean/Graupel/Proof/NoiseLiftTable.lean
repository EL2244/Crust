import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Lift
open Graupel.Proof.Rows

theorem own {r a l f e v} (h : Has r a l f e v) : Has r a l a.factor e v := h.cast rfl h.factor.symm rfl
theorem horner_cons {B : Type} [CommRing B] (k c) (z : B) : horner (k :: c) z = horner c z * z + k := rfl
theorem horner_at (c : List ℕ) (z : Values) (s) : horner c z s = horner c (z s) := by
  induction c with
  | nil => rfl
  | cons k c ih => rw [horner_cons, horner_cons, ← ih]; rfl
theorem horner_split {K B : Type} [CommRing K] [CommRing B] [Algebra K B] {c : List ℕ} (hc : c.length = 16) (z : B) :
    let part (i : ℕ) := (List.zipWith (fun v k => k • v) ((List.range' 1 7).map (z ^ ·))
      ((List.range' (i + 1) 7).map fun n => (c.getD n 0 : K))).sum + algebraMap K B (c.getD i 0)
    part 8 * z ^ 8 + part 0 = horner c z := by
  match c, hc with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp [horner_cons, show horner [] z = 0 from rfl, List.range', Algebra.smul_def]
    ring
theorem zeros_at (y : Values) (s) : zeros y s = zeros (y s) := by simp [zeros, List.range']
theorem cancel (a g s : U) : a * a / g * (s / (a / g * (a / g)) / g) = s := by
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
theorem entries {G : Type} {f : Fin 4 → G} {a b c d : G} (h : ∀ i, f i = ![a, b, c, d] i) : f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d :=
  ⟨h 0, h 1, h 2, h 3⟩
variable [hF : Fact First]
theorem part_gives {r : Run} {base : List Ct} {top : Ct} {Z : Values} (hb : base.map r.val = (List.range' 1 7).map (Z ^ ·))
    (ht : r.val top = Z ^ 8) {c : List ℕ} (hc : c.length = 16) (f : U) {n} (hn : n ≤ 4) (d) : Gives r (do
      let upper ← lincomb (base.zip ((List.range' 9 7).map fun n => (c.getD n 0 : ZMod P4))) (c.getD 8 0) 13 (f / top.factor) 4 n
      let lower ← lincomb (base.zip ((List.range' 1 7).map fun n => (c.getD n 0 : ZMod P4))) (c.getD 0 0) 13 f 4 n
      mulSum [(upper, top)] lower 13 f 4 mid d)
    fun x => Near n (r.val x) (horner c Z) ∧ Has r x (13 - d) (f / gone 13 d) 4 (r.val x) := by
  refine (gives_lincomb_mod _ _ _ _ _ hn).bind fun u ⟨_, fu, _, hu⟩ => (gives_lincomb_mod _ _ _ _ _ hn).bind fun l ⟨_, fl, _, hl⟩ =>
    (gives_mulSum _ _ _ _ _ _ le_rfl (by simp [fu]) (by simp [fl])).mono fun x hx => ⟨?_, hx.cast rfl rfl hx.val.symm⟩
  have zip (k : List (ZMod P4)) : (base.zip k).map (fun x => x.2 • r.val x.1) =
      List.zipWith (fun v k => k • v) ((List.range' 1 7).map (Z ^ ·)) k := by
    rw [← hb, List.zipWith_map_left, List.zip, List.map_zipWith]
  rw [zip] at hu hl
  refine .trans (.of_eq ?_) (((hu.mul (.refl n (Z ^ 8))).add hl).trans (.of_eq (horner_split hc Z)))
  simp [hx.val, ht]
attribute [local irreducible] mul each rescale lincomb mulSum Gives gone
theorem table_gives {r t y v} (h : Has r y 18 1 1 v) : Gives r (liftTable t y) fun c => ∃ (Y : Values) (p : Fin 4 → Values),
    Near 1 Y v ∧ (∀ j, Near (4 - j.val) (p j) (horner (lifts t j) (Y * Y))) ∧
    Has r c 9 1 4 (zeros Y * zeros Y * (zeros Y * p 3 + Y * p 2) + zeros Y * p 1 + Y * p 0) := by
  refine (gives_widen h).bind fun y ⟨Y, hY, hy⟩ => (gives_mul hy hy le_rfl 0 _).bind fun z hz => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y * Y := ⟨_, rfl⟩
  replace hz : Has r z 18 1 4 Z := hz.cast rfl (by simp) hZ.symm
  refine (gives_mul hz hz le_rfl 0 _).bind fun zz hzz => (gives_lincomb _ _ _ _ le_rfl).bind fun a ha =>
    (gives_mul hy ha le_rfl 2 _).bind fun last hlast => (Gives.each (p := fun (i : Fin 7) c =>
      Has r c 16 c.factor 4 ((Z - (i + 1) ^ 2) * (Z - (14 - i) ^ 2))) fun i => ?_).bind fun leaf hleaf =>
    (gives_rescale hzz le_rfl 2).bind fun z2 h2 => (gives_rescale hz le_rfl 2).bind fun z1 h1 => ?_
  · dsimp only
    refine (gives_lincomb _ _ _ _ le_rfl).bind fun x hx =>
      (gives_rescale hx le_rfl 2).mono fun c hc => (own hc).cast (by rw [hz.level]) rfl ?_
    simp [hz.val, hzz.val, Algebra.smul_def, map_ofNat]; ring
  extract_lets +onlyGivenNames nd
  let N (i : ℕ) : Values := if i < 7 then (Z - (i + 1) ^ 2) * (Z - (14 - i) ^ 2) else Y * (Z - 225)
  have node (i : ℕ) : Has r (nd i) 16 (nd i).factor 4 (N i) := by
    dsimp only [N, nd]; split_ifs with k
    exacts [hleaf ⟨i, k⟩, (own hlast).cast (by rw [hz.level]; rfl) rfl (by simp [hz.val, map_ofNat, sub_eq_add_neg])]
  clear_value nd
  refine (Gives.each fun i : Fin 4 => gives_mul (node (2 * i)) (node (2 * i + 1)) le_rfl 1 _).bind fun four h4 =>
    (gives_mul h2 h1 le_rfl 1 _).bind fun z3 h3 => (gives_mul h2 h2 le_rfl 1 _).bind fun z4 hz4 =>
    (gives_mul (h4 0) (h4 1) le_rfl 2 _).bind fun n0 k0 => (gives_mul (h4 2) (h4 3) le_rfl 2 _).bind fun n1 k1 =>
    (Gives.each (p := fun (i : Fin 4) c => r.val c = Z ^ (5 + i.val)) fun i => ?_).bind fun high hh =>
    (gives_rescale h3 le_rfl 2).bind fun z3' h3' => (gives_rescale hz4 le_rfl 2).bind fun z4' h4' => ?_
  · have : ∃ l f, Has r (![z1, z2, z3, z4] i) l f 4 (Z ^ (i.val + 1)) := by
      fin_cases i
      exacts [⟨_, _, h1.cast rfl rfl (by simp)⟩, ⟨_, _, h2.cast rfl rfl (by simp [sq])⟩,
        ⟨_, _, h3.cast rfl rfl (by simp; ring)⟩, ⟨_, _, hz4.cast rfl rfl (by simp; ring)⟩]
    obtain ⟨_, _, k⟩ := this
    exact (gives_mul hz4 k le_rfl 2 _).mono fun c hc => hc.val.trans (by ring)
  dsimp only
  generalize ef : n0.factor * n1.factor / gone 13 1 = wf
  generalize ed : wf / gone 12 2 = wd
  generalize es : gone 10 1 = stop
  generalize ei : stop / (wd * wd) = inner
  have hb : [z1, z2, z3', z4', high 0, high 1, high 2].map r.val = (List.range' 1 7).map (Z ^ ·) := by
    simp [List.range', h1.val, h2.val, h3'.val, h4'.val, hh]
    exact ⟨by ring, by ring, by ring⟩
  refine (Gives.each (p := fun (i : Fin 4) x => Near (4 - i.val) (r.val x) (horner (lifts t i) Z) ∧
    x.factor = ![stop, stop / wd, inner, inner / wf] i) fun i => ?_).bind fun part hp => ?_
  · exact (part_gives hb (hh 3) ((by decide +kernel : ∀ t i, (lifts t i).length = 16) t i) _ (Nat.sub_le ..) _).mono
      fun x hx => ⟨hx.1, by simpa using hx.2.factor⟩
  obtain ⟨p0, p1, p2, p3⟩ := entries (fun i => (hp i).2)
  have k0 := (own k0).cast (show _ = 13 from rfl) rfl rfl
  have k1 := (own k1).cast (show _ = 13 from rfl) rfl rfl
  refine (gives_mul k0 k1 le_rfl 1 _).bind fun w hw => ?_
  replace hw : Has r w 12 wf 4 (zeros Y) := hw.cast rfl (by simp [ef]) (by simp [N, zeros, List.range', hZ]; ring)
  refine (gives_mul hw hw le_rfl 2 _).bind fun w2 hw2 => (gives_rescale hw le_rfl 2).bind fun w1 hw1 =>
    (gives_mulSum _ _ _ _ _ _ le_rfl (by simp [hw.factor, hy.factor, p2, p3]) (by simp)).bind fun both hboth =>
    (gives_mulSum _ _ _ _ _ _ le_rfl ?_ (by simp)).mono fun c hc =>
      ⟨Y, fun j => r.val (part j), hY, fun j => hZ ▸ (hp j).1, hc.cast rfl (by simp [es]) ?_⟩
  · have k : w2.factor * both.factor = stop := by rw [hw2.factor, hboth.factor, min_self, ← ei, ← ed, cancel]
    simp [k, hw1.factor.trans ed, hy.factor, p0, p1]
  · simp [hw2.val, hw1.val, hboth.val, hw.val, hy.val, add_assoc]
theorem lift_gives : Lifted := fun r t y n hn h => (table_gives h).mono fun c ⟨Y, p, hY, hp, hc⟩ =>
  hc.cast rfl rfl (funext fun s => by
    have := hF.out.2.1.2.2.2 t (n s) (Y s) (p · s) (hn s) (by simpa [whole] using near_iff.1 hY s)
      fun j => by simpa [horner_at] using near_iff.1 (hp j) s
    simpa [zeros_at, whole] using this)
end Graupel.Proof.Noise.Slots.Lift
