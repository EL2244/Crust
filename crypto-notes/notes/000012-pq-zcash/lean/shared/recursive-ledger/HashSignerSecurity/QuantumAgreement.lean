import HashSignerSecurity.HonestRelabel
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem gone_up (ω : Oq t Q) {η θ : Hist t} (s : η <:+ θ) {u} (h : gone A ω η u) : gone A ω θ u :=
  h.imp (asked_up s) fun k => lt_of_lt_of_le k (lstR_prefix_mono _ s u).1.length_le
theorem edgeKid {ω : Oq t Q} (g : Good A ω.1) {ζ : Hist t} {u T c} (hc : ¬ gone A ω ζ u)
    (h1 : c ∈ A.kids T) (h2 : hidc A ω.1 u c) : S2 A mk ω ζ (.evH (ptH A mk ω.1 (u, T))) := by
  have k := A.hid_single _ _ _ h1 h2.1
  rcases c with c | c
  · exact .inl ⟨(u, c), ⟨hc, h2⟩, g.2.2.2.1, T, k, by simp [ptH, Graph.msg, k, Graph.cell]⟩
  · exact .inr (.inl ⟨(u, c), ⟨hc, h2⟩, g.2.2.2.1, T, k, by simp [ptH, Graph.msg, k, Graph.cell]⟩)
theorem gen_H (ω : Om t Q) (H H8 Z8) {zp rB rH r8 bH b8 hp} (q : Qry t) :
    gen A mk {ω with H := H, H8 := H8, Z8 := Z8} zp rB rH r8 bH b8 hp q = gen A mk ω zp rB rH r8 bH b8 hp q := by
  cases q <;> rfl
theorem sw_off {Out : Type} {Y : Set Out} {g : Out} (c : Cz Out) (h : g ∉ Y) : (sw Y (g, c)).1 = (c Y).1 := by
  simp [sw, h]
theorem sw_in {Out : Type} {Y : Set Out} {g : Out} {c : Cz Out} (h : (sw Y (g, c)).1 ∈ Y) : g ∈ Y := by
  by_contra z
  rw [sw_off c z] at h
  exact (c Y).2.elim (fun k => k h) fun e => z (by rw [e]; trivial)
theorem ansL2 {ω : Oq t Q} (g : Good A ω.1) {θ q} (h : ¬ S2 A mk ω θ q) :
    ansL A mk (theta A ω) θ q = ans2 A mk ω θ q := by
  refine (gen_H A mk ω.1 _ _ _ q).trans (gen_rel A mk _ q (fun _ _ => Iff.rfl) (fun i k => ?_)
    (fun _ _ _ _ _ => Iff.rfl) (fun x k => ?_) (fun x k => ?_) fun u o m k => rfl)
  · refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_contra z
    push Not at z
    obtain ⟨z, c, h1, h2⟩ := z
    exact h (k ▸ edgeKid A mk g z h1 h2)
  · exact sw_off _ fun z => h (.inr (.inr (.inl ⟨x, trivial, k, g.2.2.2.1, z⟩)))
  · exact sw_off _ fun z => h (.inr (.inr (.inr ⟨x, trivial, k, g.2.2.2.1, z⟩)))

theorem E1_false [Finite t.O] [Finite t.M] (hm : MkInj A mk) {ω : Oq t Q} {θ : Hist t}
    (h : E1 A mk (theta A ω).1 θ) (cl : Clean (S2 A mk ω) θ) : False := by
  obtain ⟨g, u, m, hQ, hc, h⟩ := h
  have g : Good A ω.1 := g
  have ng : ¬ gone A ω θ u := fun k => k.elim hc fun k => absurd (lstR_length_le (pq A ω) u hQ) (not_le.2 k)
  set w := allH A mk (theta A ω).1 with hw
  have off : ∀ x, asked θ (.evH x) → w x ∈ YH A ω.1 x → ∃ i, ptH A mk ω.1 i = x := fun x a hx => by
    by_contra z
    have : w x = (theta A ω).1.H x := ovr_off fun i k => z ⟨i, k.2⟩
    rw [this] at hx
    obtain ⟨η, b, s⟩ := asked_suf a
    exact cl η _ b s (.inr (.inr (.inl ⟨x, trivial, rfl, g.2.2.2.1, sw_in hx⟩)))
  have key : ∀ T M o, (asked θ (.evH (ω.1.p u, T, mk T M)) ∧ w (ω.1.p u, T, mk T M) = o) →
      A.hit (ω.1.V u) T o → ¬ A.hid (ω.1.V u) (.inl T) →
      mk T M = mk T (A.msg (ω.1.V u) (ω.1.S u) T) ∧ ∀ c ∈ A.kids T, ¬ hidc A ω.1 u c := by
    rintro T M o ⟨a, b⟩ hit pub
    obtain ⟨⟨u', T'⟩, k⟩ := off _ a (by
      by_cases k : T = A.top
      · subst k; exact .inl ⟨rfl, u, b.trans ((A.hit_top _ _).1 hit)⟩
      · exact .inr ⟨k, u, rfl, pub, b ▸ hit⟩)
    simp only [ptH, Prod.mk.injEq] at k
    obtain ⟨k1, rfl, k3⟩ := k
    rw [g.2.2.2.1 k1] at k3
    obtain ⟨η, b, s⟩ := asked_suf a
    refine ⟨k3.symm, fun c h1 h2 => cl η _ b s ?_⟩
    rw [← k3]
    exact edgeKid A mk g (fun k => ng (gone_up A _ (suf_tail s) k)) h1 h2
  rcases h with ⟨p, M, hp, a, b⟩ | ⟨r, a, z0, ⟨T, M, o, ev, hit, op, len, ne⟩ | ⟨T, z, o, ev, hit, pub, c, h1, h2, h3⟩ | h⟩
  · obtain ⟨⟨u', T'⟩, k⟩ := off _ a (.inl ⟨rfl, u, b⟩)
    have e : w (ptH A mk ω.1 (u', T')) = ω.1.V u' T' :=
      ovr_at (i := (u', T')) ⟨trivial, rfl⟩ fun i' h => by
        have h : ptH A mk ω.1 i' = _ := h.2
        simp only [ptH, Prod.mk.injEq] at h
        exact Prod.ext (g.2.2.2.1 h.1) h.2.1
    rw [← k, e] at b
    simp only [ptH, Prod.mk.injEq] at k
    obtain ⟨k1, rfl, -⟩ := k
    exact hp (k1.symm.trans (congrArg ω.1.p (g.2.2.2.2 b)))
  · exact ne (hm T _ _ len (by simp [Graph.msg]) (key T M o ev hit op).1)
  · exact (key T _ o ev hit pub).2 c h1 ⟨h2, fun s e k => h3 s e (covd_F A k)⟩
  · obtain ⟨η, b, sf⟩ := asked_suf a
    refine cl η _ b sf (.inr (.inr (.inr ⟨_, trivial, rfl, g.2.2.2.1, sw_in (c := ω.2.c8 (ω.1.p u, r, m)) ⟨z0, u, rfl, fun s hs => ?_⟩⟩)))
    obtain ⟨z, o, ev, hit⟩ := h s hs
    have F := A.sel_F _ _ hs
    by_contra k
    refine (key _ _ o ev hit fun k => ?_).2 (.inr s) (by simp [A.leaf_kids s F])
      ⟨A.hid_F _ _ F, fun s' e => by injection e with e; exact e ▸ k⟩
    obtain ⟨c, h1, -, h3⟩ := A.hid_up _ _ k
    exact h3 s (by simpa [A.leaf_kids s F] using h1) F

theorem agree1 (ω : Oq t Q) (sd k1 k2 R) {θ q}
    (c : ∀ u, q = .corrupt u ∨ cor θ u → sd u = ω.1.seed u ∧ k1 u = ω.1.k1 u ∧ k2 u = ω.1.k2 u ∧ R u = ω.1.R u)
    (r : ∀ u o m, q = .sign u m ∨ asked θ (.sign u m) → R u (o, m) = ω.1.R u (o, m)) :
    ans1 A mk ({ω.1 with seed := sd, k1 := k1, k2 := k2, R := R}, ω.2) θ q = ans1 A mk ω θ q := by
  cases q with
  | pub u => rfl
  | sign u m => simp only [ans1, gen, fun o => r u o m (.inl rfl)]
  | corrupt u => simp only [ans1, gen, (c u (.inl rfl)).1]
  | evH x => rfl
  | ev8 x =>
    have : ∀ i, own ({ω.1 with seed := sd, k1 := k1, k2 := k2, R := R} : Om t Q) (sgd θ) i x ↔ own ω.1 (sgd θ) i x := fun i =>
      and_congr (and_congr_left fun k => exists_congr fun o => by
        show R _ _ = _ ↔ _
        rcases k with k | k
        · rw [(c _ (.inr k)).2.2.2]
        · rw [r _ _ _ (.inr k)]) Iff.rfl
    simp only [ans1, gen]; congr 1 <;> exact ovr_congr this (fun _ _ => rfl) rfl
  | b11 s =>
    simp only [ans1, gen]; congr 1
    refine ovr_congr (fun u => and_congr_right fun k => by rw [(c u (Or.inr k)).1]) (fun u k => ?_) rfl
    obtain ⟨-, a, b, -⟩ := c _ (Or.inr k.1)
    rw [a, b]
  | b9 s =>
    simp only [ans1, gen]; congr 1
    exact ovr_congr (fun u => and_congr_right fun k => by rw [(c u (Or.inr k)).2.1]) (fun u k => rfl) rfl
  | b12 s =>
    simp only [ans1, gen]; congr 1
    exact ovr_congr (fun u => and_congr_right fun k => by rw [(c u (Or.inr k)).2.2.1])
      (fun u k => (c _ (Or.inr k.1)).2.2.2) rfl

theorem agree2 (ω : Oq t Q) (S V) {θ q a}
    (c : ∀ u, gone A ω ((q, a) :: θ) u → S u = ω.1.S u ∧ V u = ω.1.V u)
    (gV : ∀ u T, ¬ A.hid (ω.1.V u) (.inl T) → V u T = ω.1.V u T)
    (gS : ∀ u s, ¬ hidc A ω.1 u (.inr s) → S u s = ω.1.S u s) :
    ans2 A mk ({ω.1 with S := S, V := V}, ω.2) θ q = ans2 A mk ω θ q := by
  have up : ∀ u, gone A ω θ u → gone A ω ((q, a) :: θ) u := fun u => gone_up A _ (List.suffix_cons _ _)
  have hh : ∀ u, A.hid (V u) = A.hid (ω.1.V u) := fun u => A.hid_congr _ _ (gV u)
  have ht : ∀ u, V u A.top = ω.1.V u A.top := fun u => gV u _ (top_pub A _)
  have hv : ∀ u (Op : Set t.Sec), (∀ s ∈ Op, gone A ω ((q, a) :: θ) u ∨ covd A ω.1 u s) →
      A.view (V u) (S u) Op = A.view (ω.1.V u) (ω.1.S u) Op := by
    intro u Op hO
    simp only [AbsDig.view, hh]
    congr 1
    · funext T; split_ifs with k
      · rfl
      · rw [gV u T k]
    · funext s; split_ifs with k
      · rfl
      · by_cases k2 : gone A ω ((q, a) :: θ) u
        · rw [(c u k2).1]
        · rw [gS u s fun k3 => k ⟨k3.1, fun k4 => k3.2 s rfl ((hO s k4).resolve_left k2)⟩]
  cases q with
  | pub u => simp only [ans2, gen, hv u ∅ (by simp)]
  | sign u m =>
    simp only [ans2, gen]
    cases e : A.pick _ _ with
    | none => simp only [hv u ∅ (by simp)]
    | some r =>
    refine congrArg (Ans.sig _ · _ _) (hv u _ fun s hs => ?_)
    by_contra z
    obtain ⟨z, z2⟩ := not_or.1 z
    obtain ⟨z0, z1⟩ := not_or.1 z
    obtain ⟨i, b⟩ := List.getElem?_of_mem (lstR_sign_mem (pq A ω) _ z0 ((asked_cons _ _ _).2 (.inl rfl)) e)
    have hi : i < Q u := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 b).1 (not_lt.1 z1)
    have := hpl_at ω (l := lstR (pq A ω) ((.sign u m, a) :: θ)) (R1 _ _ u) (j := ⟨i, hi⟩) b
    exact z2 ⟨⟨i, hi⟩, this ▸ hs⟩
  | corrupt u => rfl
  | evH x =>
    simp only [ans2, gen]; congr 1
    have key : ∀ i : t.U × t.Ad, (gone A ω θ i.1 ∨ ∀ c ∈ A.kids i.2, ¬ hidc A ω.1 i.1 c) →
        ptH A mk ({ω.1 with S := S, V := V} : Om t Q) i = ptH A mk ω.1 i ∧ V i.1 i.2 = ω.1.V i.1 i.2 := by
      rintro i (k | k)
      · obtain ⟨a, b⟩ := c _ (up _ k)
        simp only [ptH, a, b, and_self]
      · refine ⟨?_, gV _ _ (open_pub A k)⟩
        simp only [ptH]
        rw [A.msg_congr]
        rintro (c | c) hc
        · simp only [Graph.cell]; rw [gV _ _ fun z => k _ hc ⟨z, by simp⟩]
        · exact gS _ _ (k _ hc)
    have eY : YH A ({ω.1 with S := S, V := V} : Om t Q) x = YH A ω.1 x := by
      ext o
      simp only [YH, Set.mem_setOf_eq, ht, hh]
      refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => and_congr Iff.rfl
        (and_congr_right fun k => ?_)))
      rw [A.hit_congr _ _ _ (gV u) k]
    refine ovr_congr (fun i => ?_) (fun i hi => (key i hi.1).2) (by rw [eY])
    rw [hidc_congr A (ω := ω.1) (ω' := {ω.1 with S := S, V := V}) rfl gV]
    exact and_congr_right fun k => by rw [(key i k).1]
  | ev8 x =>
    rfl
  | b11 s => rfl
  | b9 s =>
    simp only [ans2, gen]; congr 1
    exact ovr_congr (fun u => Iff.rfl) (fun u k => (c _ (up _ (.inl k.1))).1) rfl
  | b12 s => rfl
end HashSigs.OracleWorlds
