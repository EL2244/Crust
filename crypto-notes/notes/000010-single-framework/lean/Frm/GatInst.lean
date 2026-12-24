import Frm.GatJoin
namespace Frm.Sum
open Skel Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
section
variable {Pt K L X O : Type} [CommRing K] [Mod K O]
noncomputable def coM {R : Type} (S : Par Pt R K) (W : List Pt) : Pt × R → K :=
  if h : ∃ a c, (∀ j ∈ W, S.com j = c) ∧ Mult S c (allRows S W) a then choose h else fun _ => 0
theorem shamir_mult {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt}
    (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {Q' : GReq Pt L X O → Prop}
    (h : ∀ x, Q' x → x.r.W.Nodup ∧ ∃ c, (∀ j ∈ x.r.W, com j = c) ∧ 2 * deg c + 1 ≤ x.r.W.length) :
    MultSets (shamir com deg pt inv bad) (coM (shamir com deg pt inv bad)) Q' := fun x q => by
  obtain ⟨n, c, h1, h2⟩ := h x q
  obtain ⟨a, ha⟩ := weights pt 0 x.r.W n fun i hi j hj e => hu i j e ((h1 i hi).trans (h1 j hj).symm)
  have z : ∀ m, m + 1 < x.r.W.length → ksum x.r.W (fun b => a b * pt b ^ (m + 1)) = 0 := fun m hm => by
    rw [ha _ hm, Semiring.pow_succ (0 : K)]; grind
  have e : allRows (shamir com deg pt inv bad) x.r.W = x.r.W.map fun i => (i, i) := by
    simp only [allRows, shamir, List.map_cons, List.map_nil]; exact List.map_eq_flatMap.symm
  have ex : ∃ a c, (∀ j ∈ x.r.W, (shamir com deg pt inv bad).com j = c) ∧
      Mult (shamir com deg pt inv bad) c (allRows (shamir com deg pt inv bad) x.r.W) a := by
    refine ⟨fun b => a b.1, c, h1, e ▸ ⟨⟨?_, fun j hj => ?_⟩, fun _ => rfl, fun j j' hj hj' => ?_⟩⟩
    · rw [ksum_map]; have := ha 0 (by omega); simp only [Semiring.pow_zero] at this; exact this
    · rw [ksum_map]; exact z j (by simp only [shamir] at hj; omega)
    · rw [ksum_map, ← z (j + (j' + 1)) (by simp only [shamir] at hj hj'; omega)]
      exact ksum_congr fun b _ => by
        show a b * pt b ^ (j + 1) * pt b ^ (j' + 1) = a b * pt b ^ (j + (j' + 1) + 1)
        rw [show j + (j' + 1) + 1 = (j + 1) + (j' + 1) by omega, Semiring.pow_add (pt b) (j + 1) (j' + 1), Semiring.mul_assoc]
  refine ⟨n, ?_⟩
  rw [coM, dif_pos ex]; exact choose_spec ex
end

section
variable {K X : Type} [Field K]
/-- The inner product of a mask with the errors. -/
def dot : (Nat → K) → List K → K
  | _, [] => 0
  | a, y :: e => a 0 * y + dot (fun t => a (t + 1)) e
theorem dot_zero : ∀ (a : Nat → K) (e : List K), (∀ y ∈ e, y = 0) → dot a e = 0
  | _, [], _ => rfl
  | a, y :: e, h => by
    rw [dot, h y (List.mem_cons_self ..), dot_zero _ e fun z m => h z (List.mem_cons_of_mem _ m)]; grind
theorem dot_left (r : K) : ∀ (e : List K) (a b : Nat → K), dot (fun t => a t + r * b t) e = dot a e + r * dot b e
  | [], _, _ => by simp only [dot]; grind
  | y :: e, a, b => by simp only [dot, dot_left r e]; grind
theorem dot_right {ι : Type} (r : K) (E E' : ι → K) : ∀ (l : List ι) (a : Nat → K),
    dot a (l.map fun i => E i + r * E' i) = dot a (l.map E) + r * dot a (l.map E')
  | [], _ => by simp only [List.map_nil, dot]; grind
  | i :: l, a => by simp only [List.map_cons, dot, dot_right r E E' l]; grind
theorem dot_onto : ∀ (e : List K), (∃ y ∈ e, y ≠ 0) → ∃ b : Nat → K, dot b e = 1
  | [], ⟨_, m, _⟩ => by cases m
  | y :: e, h => by
    by_cases z : y = 0
    · obtain ⟨b, hb⟩ := dot_onto e (h.imp fun w ⟨m, n⟩ => ⟨(List.mem_cons.1 m).resolve_left fun q => n (q.trans z), n⟩)
      exact ⟨fun t => match t with | 0 => 0 | t + 1 => b t, by simp only [dot]; rw [hb]; grind⟩
    · refine ⟨fun t => match t with | 0 => y⁻¹ | _ + 1 => 0, ?_⟩
      have := dot_left (-1 : K) e (fun _ => 0) fun _ => 0
      have e0 : (fun _ : Nat => (0 : K) + -1 * 0) = fun _ => 0 := funext fun _ => by grind
      rw [e0] at this
      simp only [dot]; grind
theorem dot_cut (n : Nat) : ∀ (e : List K) (k : Nat) (b : Nat → K), k + e.length ≤ n →
    dot (fun t => if k + t < n then b t else 0) e = dot b e
  | [], _, _, _ => rfl
  | y :: e, k, b, h => by
    simp only [dot, List.length_cons] at h ⊢
    rw [if_pos (by omega), ← dot_cut n e (k + 1) (fun t => b (t + 1)) (by omega)]
    simp only [Nat.add_assoc, Nat.add_comm 1]
abbrev Covers (K : Type) (N n : Nat) := Fin N → Fin n → K
def covAt {N n : Nat} (u : Covers K N n) (g t : Nat) : K := if h : g < N ∧ t < n then u ⟨g, h.1⟩ ⟨t, h.2⟩ else 0
noncomputable def bump {N n : Nat} (g : Nat) (e : List K) (δ : K) : Covers K N n := fun g' t =>
  if g'.val = g then δ * (if h : ∃ b, dot b e = 1 then choose h t.val else 0) else 0
/-- **Masks in a field**: n elements for each of N records, from any distribution that shifts do not change. -/
noncomputable def fieldCover {N n : Nat} {D : Dist (Covers K N n)} (hD : Flat K D) (d : Dist K) : Cover K (Covers K N n) (Nat → K) D d where
  cov := covAt
  mul := dot
  m0 := fun _ => 0
  zero := dot_zero
  fit g e := g < N ∧ e.length ≤ n
  sh g e δ u := (Mod.toAdd (K := K)).add (bump g e δ) u
  pres g e δ G := hD.shift (bump g e δ) G
  own g e δ u f ne := by
    have ex := dot_onto e ne
    have : covAt ((Mod.toAdd (K := K)).add (bump g e δ) u) g = fun t => covAt u g t + δ * (if 0 + t < n then choose ex t else 0) :=
      funext fun t => by
        unfold covAt
        by_cases c : t < n
        · rw [dif_pos ⟨f.1, c⟩, dif_pos ⟨f.1, c⟩, if_pos (by omega)]
          show bump g e δ ⟨g, f.1⟩ ⟨t, c⟩ + u _ _ = _
          simp only [bump, if_true, dif_pos ex]; grind
        · rw [dif_neg fun z => c z.2, dif_neg fun z => c z.2, if_neg (by omega)]; grind
    rw [this, dot_left, dot_cut n e 0 _ (by have := f.2; omega), choose_spec ex]
    show dot _ e + δ * 1 = dot _ e + δ
    rw [Semiring.mul_one]
  keep g e δ u g' ne := funext fun t => by
    unfold covAt; split
    · next c =>
      show bump g e δ ⟨g', c.1⟩ ⟨t, c.2⟩ + u _ _ = _
      simp only [bump, if_neg ne]; grind
    · rfl
theorem fieldCover_bilinear [Mod K X] {N n : Nat} {D : Dist (Covers K N n)} (hD : Flat K D) (d : Dist K) :
    Bilinear (X := X) (fieldCover hD d) := ⟨fun e a b r => dot_left r e a b, fun l a E E' r => dot_right r E E' l a⟩
theorem fieldCover_covered {Pt L : Type} {N n : Nat} {D : Dist (Covers K N n)} (hD : Flat K D) (d : Dist K) (γ : GReq Pt L X K → Nat)
    (W : Nat → List Pt) {Q' : GReq Pt L X K → Prop}
    (h : ∀ x, Q' x → x.gate = true → γ x ∈ x.r.G ∧ γ x < N ∧ x.chk.length ≤ n ∧ x.r.W = W (γ x)) : Covered (fieldCover hD d) γ Q' :=
  fun x q g => let ⟨a, b, c, e⟩ := h x q g
    ⟨a, fun _ => ⟨b, by simp only [errs, List.length_map]; exact c⟩, fun y q' g' e' => by rw [(h y q' g').2.2.2, e', e]⟩
end

end Frm.Sum
