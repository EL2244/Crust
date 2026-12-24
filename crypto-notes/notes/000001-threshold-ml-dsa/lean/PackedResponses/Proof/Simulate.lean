import PackedResponses.Proof.Algebra
/-! # Lemma 2: the real game and the simulator have one law -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
variable {P : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L) (K : Secrets L)

/-- Each state's nonce lies on its class. -/
def OnClass (ω : Streams L) : Prop := ∀ t ∈ G.St, res _ (K.y t) = (G.mix ω).classOf t.1 t.2
/-- The value that the ideal game hands on. -/
def leak (log : Log L) : Call L → Option (Vec 5 (ZMod (ρ.p₁ * ρ.p₂)))
  | .respond x i => if G.Others log x i then some (G.shown K x) else none | _ => none
/-- Streams and fresh values that give the same messages, when piv x responds last or never and R holds the released labels. -/
structure Match (ω : Streams L) (φ : Fresh L) (piv : L.Lab → P) (R : L.Lab → Prop) : Prop where
  sum : ∀ ν, φ.1 ν = hOf G K ω ν
  opening : ∀ ν W, L.workers W → ∀ i ∈ W \ G.C, (¬ ∀ g ∈ W \ G.C, g ≤ i) → φ.2.1 ν W i = (G.mix ω).opened (K.share W i) ν W i
  high : ∀ x, L.Ok x → ∀ i ∈ (L.W x \ G.C).erase (piv x),
    φ.2.2.1 x i = ((G.mix ω).response (K.y (i, L.cls x i)) (K.share (L.W x) i) x i).1
  point : ∀ x, L.Ok x → ∀ l ∉ G.C, l ≠ piv x → φ.2.2.2.1 x l = (G.mix ω).locked x l
  cover : ∀ x l g, g ≠ piv x → simCover G φ x l g = (G.mix ω).cover x l g
  sums : ∀ x, L.Ok x → R x → ∀ U, G.C ⊆ U.1 → U ≠ G.U₀ → φ.2.2.2.2.2 x U = (G.mix ω).sums x U
variable {G K}

theorem agree (h : ρ.Fits) (hs : G.Shares K) {ω φ piv} {final : Log L} (m : Match G K ω φ piv (Rel G final)) (cl : OnClass G K ω)
    (hp : ∀ x, L.Ok x → piv x ∈ L.W x \ G.C) (inv : Inv G final) {s : Log L} {c : Call L} (last : Last G piv s c)
    (sub : nx G s c ⊆ final) (p : G.Passes s c) : G.code K ω s c = G.simulate φ c (leak G K s c) := by
  cases c with
  | openMask ν W i =>
    have hi : i ∈ W \ G.C := mem_sdiff.2 ⟨p.2.2, p.1⟩
    rw [sim_open]
    split_ifs with t
    · rw [m.sum, ← sum_opened ω h hs ν p.2.1, ← add_sum_erase _ _ hi, sum_congr rfl fun g hg => m.opening ν W p.2.1 g
        (mem_erase.1 hg).2 fun t' => (mem_erase.1 hg).1 (le_antisymm (t g (mem_erase.1 hg).2) (t' i hi)), add_sub_cancel_right]
      rfl
    · exact (m.opening ν W p.2.1 i hi t).symm
  | carry x l =>
    exact (m.point x p.2.1 l p.1 fun e => (mem_sdiff.1 p.2.2).2 (e ▸ (mem_sdiff.1 (hp x p.2.1)).1)).symm
  | respond x i =>
    have hi := worker G p
    have l := last x i rfl p
    rw [leak]
    split_ifs with o
    · obtain rfl := l.1 o
      have rel : Rel G final x := fun g hg => sub (by
        by_cases e : g = piv x
        · simp [nx, p, Setting.next, e]
        · exact sub_nx G _ _ (o g (mem_erase.2 ⟨e, hg⟩)))
      have all : simSums G φ x (G.shown K x) = (G.mix ω).sums x := by
        have off U (ne : U ≠ G.U₀) : simSums G φ x (G.shown K x) U = (G.mix ω).sums x U := by
          rw [simSums, if_neg ne]
          split_ifs with a
          exacts [m.sums x p.1 rel U a ne, (sums_known G ω x a).symm]
        have e := sum_simSums G φ x (G.shown K x)
        rw [simTotal, m.sum, ← sum_sums ω fun g hg => cl _ (inv.1 x g (rel g hg))] at e
        have u : G.U₀ ∈ ({U | G.C ⊆ U.1} : Finset ρ.Sets) := by simpa using G.holds
        rw [← add_sum_erase _ _ u, ← add_sum_erase _ _ u, sum_congr rfl fun U hU => off U (mem_erase.1 hU).1] at e
        funext U
        by_cases t : U = G.U₀
        exacts [t ▸ add_right_cancel e, off U t]
      rw [sim_some, all, ← sum_high ω h hs p.1, ← add_sum_erase _ _ hi, sum_congr rfl (m.high x p.1), add_sub_cancel_right,
        sum_congr rfl fun g hg => m.cover x (piv x) g (mem_erase.1 hg).1]
      refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
      show (if l ∈ (L.O x).erase (piv x) then (G.mix ω).cover x l (piv x) else 0) = _
      by_cases a : l ∈ (L.O x).erase (piv x)
      swap
      · simp only [if_neg a]
      by_cases b : l ∈ G.C
      · simp only [if_pos a, cover_mix, pair, b, not_true_eq_false, false_and, if_false, if_true]
      · have u : piv x ∈ (L.W x).erase l := mem_erase.2 ⟨(mem_erase.1 a).1.symm, (mem_sdiff.1 hi).1⟩
        simp only [if_pos a, if_neg b]
        rw [m.point x p.1 l b (mem_erase.1 a).1, sum_congr rfl fun g hg => m.cover x l g (mem_erase.1 hg).1, Streams.locked,
          ← add_sum_erase _ _ u]
        abel
    · have ne : i ≠ piv x := fun e => o (l.2 e)
      rw [sim_none, m.high x p.1 i (mem_erase.2 ⟨ne, hi⟩), m.point x p.1 i (mem_sdiff.1 hi).2 ne]
      simp only [m.cover x _ i ne]
      rfl

theorem match_of (ω : Streams L) (piv R) : ∃ φ, Match G K ω φ piv R :=
  ⟨(hOf G K ω, fun ν W i => (G.mix ω).opened (K.share W i) ν W i,
    fun x i => ((G.mix ω).response (K.y (i, L.cls x i)) (K.share (L.W x) i) x i).1, (G.mix ω).locked, ω.cover, (G.mix ω).sums),
    fun _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun x l g _ => by
      simp only [simCover, cover_mix, pair]; split_ifs <;> rfl, fun _ _ _ _ _ _ => rfl⟩

theorem exists_match (h : ρ.Fits) (φ : Fresh L) {piv} {final : Log L} (hp : ∀ x, L.Ok x → piv x ∈ L.W x \ G.C)
    (inv : Inv G final) : ∃ ω, OnClass G K ω ∧ Match G K ω φ piv (Rel G final) := by
  let σ : L.Mask → ρ.Sets → ρ.Low := fun ν U => if U = G.U₀ then φ.1 ν - res _ K.s else 0
  have hσ ν : ∑ U with G.C ⊆ U.1, σ ν U = φ.1 ν - res _ K.s := by
    rw [sum_ite_eq', if_pos (by simpa using G.holds)]
  let r i n := res ρ.p₁ (K.y (i, n)) - (G.mix 0).classOf i n
  have ex x (ok : L.Ok x) := exists_pieces h.members (few G) (L.many _ ok.1) (fun i => r i (L.cls x i))
    (fun U => simSums G φ x (G.shown K x) U + scale (L.c x) (σ (L.mask x) U)) (by
      rw [sum_add_distrib, sum_simSums, ← scale_sum, hσ, simTotal, Setting.shown, cast_res (dvd_mul_right _ _)]
      simp only [r, sum_sub_distrib, res_add, res_sum, res_scale, scale_sub]
      abel)
  choose! M row col using ex
  have one i (hi : i ∉ G.C) : ∃ U : ρ.Sets, G.C ⊆ U.1 ∧ i ∉ U.1 :=
    (exists_hidden h.members (few G) hi hi).imp fun _ t => ⟨t.1, t.2.1⟩
  have _ : Nonempty ρ.Sets := ⟨G.U₀⟩
  choose! U₁ hU₁ using one
  let m : P → L.Cls → ρ.Sets → ρ.Low := fun i n =>
    if t : ∃ x, L.Ok x ∧ Rel G final x ∧ i ∈ L.W x \ G.C ∧ L.cls x i = n then M t.choose i
    else fun U => if U = U₁ i then r i n else 0
  let ω₀ : Streams L := (m, σ, 0, 0, 0)
  have top W (w : L.workers W) : ∃ g ∈ W \ G.C, ∀ i ∈ W \ G.C, i ≤ g :=
    exists_max_image _ id (sdiff_nonempty_of_card_lt_card ((few G).trans_lt (L.many W w)))
  have _ : Nonempty P := Fintype.card_pos_iff.1 (by have := h.members; omega)
  choose! g₀ hg₀ using top
  choose! om hom using fun ν W (w : L.workers W) => exists_pairs (G.κ.openMask ν W) (hg₀ W w).1 fun i =>
    φ.2.1 ν W i - (ρ.frac _ (K.share W i) + ∑ U with i ∉ U.1 ∧ ∀ j ∈ W \ U.1, i ≤ j, (G.mix ω₀).lasting ν U)
  choose! hm hhm using fun x (ok : L.Ok x) => exists_pairs (G.κ.highMask x) (hp x ok) fun i =>
    φ.2.2.1 x i - (res _ (K.y (i, L.cls x i)) + scale (L.c x) (ρ.frac _ (K.share (L.W x) i)))
  let cv x l g := if g = piv x then φ.2.2.2.1 x l - ρ.point ((G.mix ω₀).sums x) l -
    ∑ g' ∈ ((L.W x).erase l).erase (piv x), simCover G φ x l g' else φ.2.2.2.2.1 x l g
  have cover x l g (ne : g ≠ piv x) : simCover G φ x l g = (G.mix (m, σ, om, hm, cv)).cover x l g := by
    simp only [simCover, cover_mix, pair, Streams.cover, cv, if_neg ne]
    split_ifs <;> rfl
  refine ⟨(m, σ, om, hm, cv), fun t ht => ?_, fun ν => ?_, fun ν W w i hi t => ?_, fun x ok i hi => ?_, fun x ok l hl ne => ?_,
    cover, fun x ok rel U a ne => ?_⟩
  · rw [classOf_mix, ← sub_eq_iff_eq_add]
    show r t.1 t.2 = ∑ U with G.C ⊆ U.1 ∧ t.1 ∉ U.1, m t.1 t.2 U
    simp only [m]
    split_ifs with e
    · rw [row _ e.choose_spec.1 _ e.choose_spec.2.2.1, e.choose_spec.2.2.2]
    · rw [sum_ite_eq', if_pos (by simpa using hU₁ _ (G.honest t ht))]
  · rw [hOf, show ∑ U with G.C ⊆ U.1, Streams.lasting (m, σ, om, hm, cv) ν U = _ from hσ ν, add_sub_cancel]
  · have := hom ν W w i (mem_erase.2 ⟨fun e => t (e ▸ (hg₀ W w).2), hi⟩)
    rw [eq_sub_iff_add_eq'] at this
    exact this.symm
  · have := hhm x ok i hi
    rw [eq_sub_iff_add_eq'] at this
    exact this.symm
  · have u : piv x ∈ (L.W x).erase l := mem_erase.2 ⟨ne.symm, (mem_sdiff.1 (hp x ok)).1⟩
    rw [Streams.locked, ← add_sum_erase _ _ u, ← sum_congr rfl fun g hg => cover x l g (mem_erase.1 hg).1]
    have : (G.mix (m, σ, om, hm, cv)).cover x l (piv x) = cv x l (piv x) := if_pos ⟨hl, (mem_sdiff.1 (hp x ok)).2⟩
    rw [this, show (G.mix (m, σ, om, hm, cv)).sums x = (G.mix ω₀).sums x from rfl]
    simp only [cv, if_true]
    abel
  · rw [sums_hidden G _ x a]
    have e i (hi : i ∈ L.W x \ U.1) : m i (L.cls x i) U = M x i U := by
      have hi' := sdiff_subset_sdiff Subset.rfl a hi
      have t : ∃ x', L.Ok x' ∧ Rel G final x' ∧ i ∈ L.W x' \ G.C ∧ L.cls x' i = L.cls x i := ⟨x, ok, rel, hi', rfl⟩
      simp only [m, dif_pos t]
      rw [inv.2 _ x i (t.choose_spec.2.1 i t.choose_spec.2.2.1) (rel i hi') t.choose_spec.2.2.2]
    show _ = ∑ i ∈ L.W x \ U.1, m i (L.cls x i) U - scale (L.c x) (σ (L.mask x) U)
    rw [sum_congr rfl e, col x ok U a, add_sub_cancel_right, simSums, if_neg ne, if_pos a]

theorem onClass_affine {a b c : Streams L} (ha : OnClass G K a) (hb : OnClass G K b) (hc : OnClass G K c) :
    OnClass G K (a + c - b) := fun t ht => by
  have e : (G.mix (a + c - b)).classOf t.1 t.2 = (G.mix a).classOf t.1 t.2 + (G.mix c).classOf t.1 t.2 - (G.mix b).classOf t.1 t.2 := by
    simp only [mix_aff G a b c, Streams.classOf, Streams.piece, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib]
  rw [e, ← ha t ht, ← hb t ht, ← hc t ht, add_sub_cancel_right]

theorem ideal_eq (α : Type) (A : Adversary L α) : G.ideal K A =
    (unif (Fresh L)).bind fun φ => G.play (fun log x => G.simulate φ x (leak G K log x)) A := by
  unfold Setting.ideal
  congr 1

theorem simulated : Simulated := by
  intro P _ _ ρ h L G K hs α A
  have _ : Nonempty P := Fintype.card_pos_iff.1 (by have := h.members; omega)
  rw [ideal_eq, Setting.real, ← given_true (unif (Fresh L))]
  simp only [play_eq]
  refine adaptive (nx G) (fun ω => wrap G (G.code K ω)) (fun φ => wrap G fun log x => G.simulate φ x (leak G K log x)) _ _ []
    (fun xs => ?_) A
  obtain ⟨piv, hp, last⟩ := exists_last G xs []
  have hp' x (ok : L.Ok x) : piv x ∈ L.W x \ G.C := (hp x fun t => by
    obtain ⟨g, hg⟩ := sdiff_nonempty_of_card_lt_card ((few G).trans_lt (L.many _ ok.1))
    simpa using t g hg).1
  have inv := inv_final G xs [] (inv_nil G)
  have same {ω φ} (cl : OnClass G K ω) (m : Match G K ω φ piv (Rel G (xs.foldl (nx G) []))) :
      trace (nx G) (wrap G (G.code K ω)) [] xs = trace (nx G) (wrap G fun log x => G.simulate φ x (leak G K log x)) [] xs :=
    Along.trace ((last.and (along_final G xs []).2).mono (fun _ => True) (fun _ _ _ => trivial) (fun s c _ t => by
      unfold wrap
      split_ifs with p
      exacts [congrArg some (agree h hs m cl hp' inv t.1 t.2 p), rfl]) trivial)
  refine Affine.law_eq (E := OnClass G K) (fun a b c ha hb hc => ⟨onClass_affine ha hb hc, trace_affine _ (fun ω => wrap G (G.code K ω)) ?_ a b c xs []⟩)
    (fun a b c _ _ _ => ⟨trivial, trace_affine _ (fun φ => wrap G fun log x => G.simulate φ x (leak G K log x)) ?_ a b c xs []⟩) ((exists_match h 0 hp' inv).imp fun _ => And.left)
    (fun ω cl => (match_of ω piv _).imp fun φ m => ⟨trivial, (same cl m).symm⟩)
    fun φ _ => (exists_match h φ hp' inv).imp fun ω m => ⟨m.1, same m.1 m.2⟩
  all_goals
    intro a b c s x e
    unfold wrap at e ⊢
    split_ifs at e ⊢
  exacts [congrArg some (code_same G K a b c s x (Option.some.inj e)), rfl,
    congrArg some (simulate_same G a b c x _ (Option.some.inj e)), rfl]
end PackedResponses.Proof
