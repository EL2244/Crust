import Frm.MacMutExact
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Res Realizes E_call E_out E_ret E_ask iid_mass)
variable {Pt Rw K L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat} {B : BoxPar Pt X O}

abbrev Low (Pt L X O A C : Type) (lam : Nat) := Res (GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) (BB Unit (Au Pt lam O)) A C
/-- The MPC layer for verified sums on tags that are valid for each sender in tc and for what an honest sender has sent. -/
noncomputable def engineT (B : BoxPar Pt X O) (tc : Pt → Bool) (n : Nat) (a0 : Al Pt K) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Low Pt L X O A C lam) :=
  mix Ω fun a => mix D fun β => (parties B n (keyOf B.cor a0 a) β).on ((R (keyOf B.cor a0 a) β).par (tags tc (Req Pt L X O)))
/-- **Verified sums without tags**: each tag is valid. -/
noncomputable def untagged (B : BoxPar Pt X O) (n : Nat) (a0 : Al Pt K) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Low Pt L X O A C lam) := engineT B (fun _ => true) n a0 Ω D R
/-- R starts in one state and takes the request x from each party in H. -/
def Takes (R : Low Pt L X O A C lam) (H : List Pt) (x : Rq Pt L X O lam) : Prop :=
  (∃ s, ∀ G, R.init.E G = G s) ∧ ∀ s, ∀ j ∈ H, ∃ s', ∀ G, (R.hon s (.inr (j, x))).E G = G (.bit true, s')

section
variable {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
include ok hi
theorem runs {R : Low Pt L X O A C lam} (hR : Takes R H (low lam r)) (tc : Pt → Bool) (ht : ∀ j ∈ r.W, tc j = true ∨ j ∈ H)
    (n : Nat) (α : Al Pt K) (β : Be Pt X lam) (v : O) (l : List (Fin lam → O)) (hn : l.length ≤ n)
    (hit : ∃ μ ∈ l, Tst α β (i, r, v, μ)) (t : BB Unit O → Bool) :
    ((thenTest (askThen H r (l.map fun μ => .inl (i, r, v, μ))) (.get i r) t).out
      ((parties B n α β).on (R.par (tags tc (Req Pt L X O)))).sys).E ind = ind (t (.val (some v))) := by
  obtain ⟨⟨s0, h0⟩, hs⟩ := hR
  let st : Step ((Nat × (Pt → PS Pt L X O)) × (R.σ × List (Pt × Req Pt L X O)))
      (BH Pt L X O ⊕ (VQ Pt L X O lam ⊕ (A ⊕ Unit))) (BB Unit O ⊕ (VA K X lam ⊕ (C ⊕ List (Pt × Req Pt L X O)))) :=
    two (wrap (pH B n α β) (both R.hon (tgH tc))) (onAdv (pN Unit B n α β) (both R.hon (tgH tc)) (both R.adv tgA))
  have e : ((parties B n α β).on (R.par (tags tc (Req Pt L X O)))).sys.step = st := by
    funext s q
    rcases q with q | (q | (q | q)) <;> rfl
  obtain ⟨s, z, a, -, run⟩ := calls_each (st := st) (fun s => s.1.1 = n) (fun s j => (j, r) ∈ s.2.2 ∧ r ∈ (s.1.2 j).1)
    (fun j => .inl (.opn j r)) H (fun ⟨⟨m, ps⟩, u, T⟩ j mj z => by
      obtain ⟨u', e⟩ := hs u j mj
      refine ⟨.inl (.bit true), ((m, put ps j (r :: (ps j).1, (ps j).2)), u', (j, r) :: T), z, ⟨List.mem_cons_self, ?_⟩,
        fun k x => ⟨List.mem_cons_of_mem _ x.1, ?_⟩, fun G => ?_⟩
      · dsimp only; rw [put_self]; exact List.mem_cons_self
      · by_cases y : k = j
        · subst y; dsimp only; rw [put_self]; exact List.mem_cons_of_mem _ x.2
        · dsimp only; rw [put_ne _ _ y]; exact x.2
      · simp only [st, two, wrap, pH, parties, E_map,
          if_pos (And.intro (ok.1 j mj).1 (And.intro (ok.1 j mj).2 (And.intro ok.2.1 ok.2.2.1))), E_run_bind, E_bothL, E_call, e,
          E_run_map, E_bothR, tgH_send, E_pure]) ((n, fun _ => ([], [])), (s0, [])) rfl
  obtain ⟨s', got, run'⟩ := calls_try (st := st) (fun m s => s.1.1 = m ∧ (∀ j ∈ H, (j, r) ∈ s.2.2) ∧ r ∈ (s.1.2 i).1)
    (fun s => lookup (s.1.2 i).2 r = some v) (fun μ => .inr (.inl (.inl (i, r, v, μ)))) (fun μ => Tst α β (i, r, v, μ))
    (fun m ⟨⟨m', ps⟩, u, T⟩ μ ⟨x1, x2, x3⟩ => by
      dsimp only at x1 x2 x3
      subst x1
      have tg : ∀ j ∈ r.W.filter (· ≠ i), tc j = true ∨ (j, r) ∈ T := fun j mj => (ht j (List.mem_filter.1 mj).1).imp id (x2 j)
      by_cases p : Tst α β (i, r, v, μ)
      · refine ⟨.inr (.inl (.inl true)), ((m, put ps i ((ps i).1, (r, v) :: (ps i).2)), u, T), ⟨rfl, x2, ?_⟩, fun _ => ?_, fun G => ?_⟩
        · dsimp only; rw [put_self]; exact x3
        · dsimp only; rw [put_self]; simp [lookup]
        · simp only [st, two, onAdv, wrap, pN, parties, E_map, Nat.add_one_ne_zero, if_false, if_pos (And.intro x3 p), E_run_map,
            E_bothR, E_checkEach, eq_true tg, decide_true, if_true, Nat.add_sub_cancel]
      · refine ⟨.inr (.inl (.inl false)), ((m, ps), u, T), ⟨rfl, x2, x3⟩, fun y => y.resolve_right p, fun G => ?_⟩
        simp only [st, two, onAdv, wrap, pN, parties, E_map, Nat.add_one_ne_zero, if_false, eq_false p, and_false, E_ret,
          Nat.add_sub_cancel]) l n s hn ⟨z, fun j m => (a j m).1, (a i hi).2⟩ (.inr hit)
  have fin : ((thenTest (askThen H r (l.map fun μ => .inl (i, r, v, μ))) (.get i r) t).run st ((n, fun _ => ([], [])), (s0, []))).E
      (fun x => ind x.1) = ind (t (.val (some v))) := by
    rw [thenTest, askThen, E_run_bind, E_run_bind, run, List.map_map]
    refine (run' _).trans ?_
    simp only [E_ask, E_ret, st, two, wrap, pH, parties, E_map, got]
  rw [E_out, e]
  refine (E_map _ _ _).trans ?_
  refine (E_bind R.init (fun s => (Dist.pure ([] : List (Pt × Req Pt L X O))).map fun t => (s, t)) _).trans ((h0 _).trans ?_)
  exact (E_map _ _ _).trans ((E_pure _ _).trans fin)
omit hi in
theorem fn_zero (hG : r.G = []) (y : Nat → X) : r.fn y = 0 := (ok.2.2.2.reads y _ fun _ m => by rw [hG] at m; cases m).trans ok.2.2.2.zero

variable (hG : r.G = []) {R : Al Pt K → Be Pt X lam → Low Pt L X O A C lam} (hR : ∀ α β, Takes (R α β) H (low lam r)) {n : Nat}
  {a0 : Al Pt K} {Ω : Dist (Al Pt K)} {D : Dist (Be Pt X lam)} (hD : D.mass = 1) {δ : Rat}
include hG hR hD
/-- **A guess of the receiver's key passes a false sum.** All honest members request the zero map, and the adversary reports
v ≠ 0 with MAC values for the keys in As. -/
theorem guess_passes (hH : ∀ j ∈ r.W, B.cor j = false → j ∈ H) {v : O} (hv : v ≠ 0) (As : List (Nat → K)) (hn : As.length ≤ n) {τ}
    (h : Realizes δ (engine B n a0 Ω D R) τ ((Ad.vbox B).on (const Pt B.x0))) :
    Ω.Pr (fun a => decide (∃ b ∈ As, ∀ t, t < lam → a i t = b t)) ≤ δ := by
  refine Rat.le_trans ?_ (false_le_v h
    (askThen H r ((As.map fun b (t : Fin lam) => Mod.smul (b t) v).map fun μ => .inl (i, r, v, μ))) i r)
  rw [engine, out_mix]
  refine E_mono _ fun a => ?_
  rw [out_mix]
  by_cases x : ∃ b ∈ As, ∀ t, t < lam → a i t = b t
  · rw [E_congr D fun β => runs ok hi (hR _ β) B.cor (fun j m => by
        cases c : B.cor j with
        | true => exact .inl rfl
        | false => exact .inr (hH j m c)) n _ β v _ (by rw [List.length_map]; exact hn) (by
        obtain ⟨b, m, e⟩ := x
        refine ⟨_, List.mem_map_of_mem m, fun t => ?_⟩
        simp only [fn_zero ok hG, keyOf, (ok.1 i hi).1, Bool.false_eq_true, if_false, e t t.2, Mod.zero_add (K := K)]) _,
      E_const, hD, fn_zero ok hG]
    simp only [isOther, decide_eq_true x, decide_eq_true hv, Rat.one_mul]; exact Rat.le_refl
  · show ind (decide _) ≤ _
    rw [decide_eq_false x]; exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
/-- **Verified sums need the tags.** The pair (0, 0) is valid for the zero map, so without tags a member gets a value on a
request that the honest member j did not make, and every simulator errs by 1. -/
theorem tags_needed (hΩ : Ω.mass = 1) (hn : 1 ≤ n) {j : Pt} (m : j ∈ r.W) (c : B.cor j = false) (hj : j ∉ H) {τ}
    (h : Realizes δ (untagged B n a0 Ω D R) τ ((Ad.vbox B).on (const Pt B.x0))) : 1 ≤ δ := by
  refine Rat.le_trans (le_of_eq' ?_) (early_le_v h m c
    (only_askThen hj r ([fun _ : Fin lam => (0 : O)].map fun μ => .inl (i, r, 0, μ))) i)
  rw [untagged, engineT, out_mix, E_congr Ω fun a => (out_mix _ _ _ _).trans (E_congr D fun β =>
    runs ok hi (hR _ β) _ (fun _ _ => .inl rfl) n _ β 0 [fun _ => 0] hn ⟨_, List.mem_cons_self, fun t => by
      simp only [fn_zero ok hG, smul_zero, Mod.zero_add (K := K)]⟩ _)]
  simp only [E_const, hD, hΩ, isValue, ind_true, Rat.one_mul]
end

theorem takes_belowAll (S : Par Pt Rw K) (co) (d : Dist (Au Pt lam O)) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H)
    (hG : r.G = []) (α : Al Pt K) (β : Be Pt X lam) : Takes (belowAll S co B d (const Pt B.x0) α β) H (low lam r) := by
  refine ⟨⟨_, fun G => (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_bind _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans
    ((E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _))))))))⟩, fun s j m => ?_⟩
  have c : (lowB K lam B).cor j = false ∧ j ∈ (low lam r).r.W ∧ lowQ B (low lam r) ∧ (low lam r).Ok (lowB K lam B) :=
    ⟨(ok.1 j m).1, (ok.1 j m).2, ⟨r, rfl, ok.2.1⟩, low_lin ok.2.2.2, fun _ x => nomatch x⟩
  have e : ∀ t, sumH (Pb := Unit) S (lowB K lam B) (lowQ B) t (.inr (j, low lam r)) = .ret (.bit true,
      (put t.1 j { t.1 j with sh := (t.1 j).sh }, put t.2 j { t.2 j with asked := put (t.2 j).asked (low lam r) true })) := fun t => by
    rw [sumH, if_pos c, show (low lam r).r.G = [] from hG]; rfl
  have fin : ∀ {Q Z σ τ β : Type} (st : Step σ Q Z) (P : Prog Q Z (β × τ)) (b t) (y : σ), P = .ret (b, t) →
      ∀ G, ((P.run st y).map fun r => (r.1.1, (r.1.2, r.2))).E G = G (b, (t, y)) := fun st P b t y e G => by rw [e, E_map, E_ret]
  exact ⟨_, fin _ _ _ _ s.2 (e s.1)⟩

theorem key_hits {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {u : List K} (hn : u.Nodup) (hu : u ≠ []) {k : Nat}
    (hk : k ≤ u.length ^ lam) (i : Pt) : k * ((u.length : Rat)⁻¹) ^ lam ≤
      (alLaw all u lam).Pr fun a => decide (∃ b ∈ firstKeys u lam k, ∀ t, t < lam → a i t = b t) := by
  simp only [alLaw, Pr, E_map]
  rw [prodF_extract _ _ ha (hm i) [], ← (some_words hn hk).2]
  refine E_mono _ fun x => ?_
  simp only [setAt_self, E_const, prodF_mass _ (mass_setAt (fun _ : Pt => iid_mass (mass_unif hu) lam) i []), Rat.one_mul]
  refine ind_imp fun m => ?_
  exact ⟨_, List.mem_map_of_mem m, fun _ _ => rfl⟩
/-- **The error of verified sums is attained** on shares, pads over all of W and tags: with uniform keys of lam coordinates in u
and a cap of n deliveries, every simulator errs by at least k |u|^(-lam) for each k ≤ n with k ≤ |u|^lam. -/
theorem vsum_attained (S : Par Pt Rw K) (co) (d : Dist (Au Pt lam O)) {r : Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W)
    (ha : B.adm r.G r.fn) (hr : Lin K r.G r.fn) {i : Pt} (mi : i ∈ r.W) (ci : B.cor i = false) {v : O} (hv : v ≠ 0)
    {all : List Pt} (hall : all.Nodup) (hm : ∀ i, i ∈ all) {u : List K} (hu : u.Nodup) (hu' : u ≠ []) {n k : Nat} (hk : k ≤ n)
    (hk' : k ≤ u.length ^ lam) {a0 : Al Pt K} {D : Dist (Be Pt X lam)} (hD : D.mass = 1) {δ : Rat} {τ}
    (h : Realizes δ (engine (L := L) B n a0 (alLaw all u lam) D (belowAll S co B d (const Pt B.x0))) τ
      ((Ad.vbox B).on (const Pt B.x0))) : k * ((u.length : Rat)⁻¹) ^ lam ≤ δ :=
  have mem : ∀ j ∈ r.W, B.cor j = false → j ∈ r.W.filter fun j => !B.cor j := fun j m x => List.mem_filter.2 ⟨m, by simp [x]⟩
  have ok : May K B r (r.W.filter fun j => !B.cor j) :=
    ⟨fun j m => ⟨by simpa using (List.mem_filter.1 m).2, (List.mem_filter.1 m).1⟩, hq, ha, hr⟩
  Rat.le_trans (key_hits hall hm hu hu' hk' i) (guess_passes ok (mem i mi ci) hG (takes_belowAll S co d ok hG) hD mem hv _
    (by rw [firstKeys, List.length_map, (some_words hu hk').1]; exact hk) h)
/-- **Verified sums on shares and pads realize nothing without tags** if a set has two honest members. -/
theorem vsum_untagged (S : Par Pt Rw K) (co) (d : Dist (Au Pt lam O)) {r : Req Pt L X O} (hG : r.G = []) (hq : B.Q r.W)
    (ha : B.adm r.G r.fn) (hr : Lin K r.G r.fn) {i j : Pt} (mi : i ∈ r.W) (ci : B.cor i = false) (mj : j ∈ r.W)
    (cj : B.cor j = false) (ne : j ≠ i) {n : Nat} (hn : 1 ≤ n) {a0 : Al Pt K} {Ω : Dist (Al Pt K)} (hΩ : Ω.mass = 1)
    {D : Dist (Be Pt X lam)} (hD : D.mass = 1) {δ : Rat} {τ}
    (h : Realizes δ (untagged (L := L) B n a0 Ω D (belowAll S co B d (const Pt B.x0))) τ ((Ad.vbox B).on (const Pt B.x0))) : 1 ≤ δ :=
  have ok : May K B r [i] := ⟨fun j m => by rw [List.mem_singleton.1 m]; exact ⟨ci, mi⟩, hq, ha, hr⟩
  tags_needed ok List.mem_cons_self hG (takes_belowAll S co d ok hG) hD hΩ hn mj cj (fun m => ne (List.mem_singleton.1 m)) h

end Frm.Mac.Vs
