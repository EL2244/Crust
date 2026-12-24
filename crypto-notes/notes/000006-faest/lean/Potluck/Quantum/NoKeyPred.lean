import Faest.QProof.HopFSLeaf
import Faest.QProof.HopFSPred
import Faest.QProof.RecDefs
import Faest.Proof.AmbH0
import Faest.Proof.SufMisc
import Potluck.Single.Sound
/-! The three families of patterns, and the chance that one new entry completes a pattern. The chains are those
of `Faest/QProof/HopFSPred.lean`, with `μ` in the last hash. -/
namespace Faest.Quantum.NoKey
open Prog hiding pure bind
open Ctx Single.Forge
variable {C : Ctx}

/-- A collision, or a chain that ends in a first bad challenge. -/
def Chained (C : Ctx) (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (c : Cache C.P.M) : Prop :=
  ¬ C.Guard c ∨
  (∃ ch1 z T, C.Link1 c ch1 z T ∧ ¬ C.Good1 ((C.famOf G z T).resp H) ch1) ∨
  (∃ ch2 y z T, C.Link2 c ch2 y ∧ C.Link1 c y.ch1 z T ∧ ¬ C.Good2 top pk ((C.famOf G z T).resp H) y ch2) ∨
  (∃ (x : Msg3 C) (a : C.Ans), ∃ mu y z T, ((⟨.H23, C.z3' x.ch2 (x.a0 :: x.a.toList) mu x.ctr⟩ : Query), a) ∈ c
    ∧ C.Link2 c x.ch2 y ∧ C.Link1 c y.ch1 z T ∧
    C.Good1 ((C.famOf G z T).resp H) y.ch1 ∧ C.Good2 top pk ((C.famOf G z T).resp H) y x.ch2 ∧
    C.grindOk (a.setWidth _) = true ∧
    C.Acc pk ((C.famOf G z T).resp H) y x ((a.setWidth C.P.lam).setWidth _))

variable {top : C.Top} {pk : PK C.P} {G : C.F04} {H : C.F5}

theorem Chained.sub {c c' : Cache C.P.M} (hs : ∀ e ∈ c, e ∈ c') (he : Ext c c')
    (h : Chained C top pk G H c) : Chained C top pk G H c' := by
  rcases h with h | ⟨ch, z, T, l, b⟩ | ⟨ch, y, z, T, l2, l1, b⟩ | ⟨x, a, mu, y, z, T, m, l2, l1, r⟩
  · exact Or.inl fun g => h ⟨noColl_sub hs g.1, noColl_sub hs g.2.1, noColl_sub hs g.2.2⟩
  · exact Or.inr (Or.inl ⟨ch, z, T, l.sub hs he, b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ch, y, z, T, l2.sub hs, l1.sub hs he, b⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, a, mu, y, z, T, hs _ m, l2.sub hs, l1.sub hs he, r⟩))

theorem chained_step (hC : C.OK) (hpk : ∀ k, C.validKey pk k = false) {c : Cache C.P.M} {q : Query} {a}
    (hq : c.lookup q = none) (h0 : ¬ Chained C top pk G H c) (h : Chained C top pk G H ((q, a) :: c)) :
    bad' C top pk G H q a c := by
  apply Classical.byContradiction; intro hb
  have g : C.Guard c := Classical.byContradiction fun hn => h0 (Or.inl hn)
  have g' : C.Guard ((q, a) :: c) :=
    ⟨noColl_cons g.1 fun ht hh => hb (by unfold bad'; rw [ht]; exact Or.inl hh),
     noColl_cons g.2.1 fun ht hh => hb (by unfold bad'; rw [ht]; exact Or.inl hh),
     noColl_cons g.2.2 fun ht hh => hb (by unfold bad'; rw [ht]; exact Or.inl hh)⟩
  have L1 : ∀ {ch z T}, C.Link1 ((q, a) :: c) ch z T → C.Link1 c ch z T ∨
      (q = ⟨.H21, z.bits⟩ ∧ a.setWidth _ = ch ∧ C.IsTree c z.com T) := by
    rintro ch z T ⟨⟨a1, m, e⟩, ht⟩
    rcases List.mem_cons.1 m with m | m
    · cases m
      exact Or.inr ⟨rfl, e, ht.of_cons (by simp)⟩
    · refine Or.inl ⟨⟨a1, m, e⟩, ?_⟩
      by_cases t1 : q.tag = .H1
      · have : C.HasTree c z.com := Classical.byContradiction fun hn => hb (by
          unfold bad'; rw [t1]; exact Or.inr ⟨g.1, z, ⟨a1, m⟩, hn, ⟨T, ht⟩⟩)
        obtain ⟨T', hT'⟩ := this
        have := (hT'.ext (Ext.cons hq a)).unique hC.params g'.1 ht
        exact this ▸ hT'
      · exact ht.of_cons t1
  have L2 : ∀ {ch y}, C.Link2 ((q, a) :: c) ch y → C.Link2 c ch y ∨
      (q = ⟨.H22, y.bits⟩ ∧ a.setWidth _ = ch) := by
    rintro ch y ⟨a1, m, e⟩
    rcases List.mem_cons.1 m with m | m
    · cases m; exact Or.inr ⟨rfl, e⟩
    · exact Or.inl ⟨a1, m, e⟩
  have P1 : ∀ {ch y z T}, C.Link2 c ch y → C.Link1 ((q, a) :: c) y.ch1 z T → C.Link1 c y.ch1 z T := by
    rintro ch y z T ⟨a2, m, _⟩ l1
    rcases L1 l1 with l | ⟨rfl, e, _⟩
    · exact l
    · exact absurd (Or.inr (Or.inl ⟨_, m, rfl, by rw [e]; exact (isPrefixOf_z2 ..).2 rfl⟩)) hb
  rcases h with h | ⟨ch, z, T, l, b⟩ | ⟨ch, y, z, T, l2, l1, b⟩ | ⟨x, a3, mu, y, z, T, m, l2, l1, r⟩
  · exact h g'
  · rcases L1 l with l | ⟨rfl, e, ht⟩
    · exact h0 (Or.inr (Or.inl ⟨ch, z, T, l, b⟩))
    · exact hb (Or.inr (Or.inr ⟨g.1, z, T, rfl, ht, by rw [e]; exact b⟩))
  · rcases L2 l2 with l2 | ⟨rfl, e⟩
    · exact h0 (Or.inr (Or.inr (Or.inl ⟨ch, y, z, T, l2, P1 l2 l1, b⟩)))
    · rcases L1 l1 with l | ⟨e', _⟩
      · exact hb (Or.inr (Or.inr ⟨g, y, z, T, rfl, l, by rw [e]; exact b⟩))
      · cases e'
  · rcases List.mem_cons.1 m with m' | m'
    · cases m'
      rcases L2 l2 with l2 | ⟨e', _⟩
      · exact hb ⟨g, x, y, z, T, strip_z3 _ _ _ _ _, l2, P1 l2 l1, r.1, r.2.1, r.2.2.1,
          ⟨hpk _, fun _ _ _ _ _ => hpk _⟩, r.2.2.2⟩
      · cases e'
    · rcases L2 l2 with l2 | ⟨rfl, e⟩
      · exact h0 (Or.inr (Or.inr (Or.inr ⟨x, a3, mu, y, z, T, m', l2, P1 l2 l1, r⟩)))
      · exact hb (Or.inr (Or.inl ⟨_, m', rfl, by rw [e]; exact ch2_prefix _ _ _ _⟩))

def Pattern (C : Ctx) (top : C.Top) (pk : PK C.P) (F : Fn C.P.M) (c : Cache C.P.M) : Prop :=
  ∃ c', KeysNodup c' ∧ (∀ e ∈ c', e ∈ c ∧ fsT e.1 = true) ∧ Chained C top pk (C.gOf F) (C.h5Of F) c'

theorem fsT_iff (q : Query) : fsT q = true ↔ q.tag ∈ [Tag.H1, .H21, .H22, .H23] := by
  simp [fsT, or_assoc]

theorem Pattern.of_nodup {F} {c : Cache C.P.M} (hk : KeysNodup c) (h : Pattern C top pk F c) :
    Chained C top pk (C.gOf F) (C.h5Of F) c :=
  let ⟨_, _, s, h⟩ := h
  h.sub (fun e he => (s e he).1) fun _ _ e => hk.lookup_of_mem (s _ (mem_of_lookup e)).1

theorem recP_pattern (hC : C.OK) (hcs : C.CSOK top) (hpk : ∀ k, C.validKey pk k = false) (n : Nat) {δ : Tag → Rat}
    (hδ : ∀ t, C.fsDelta n t ≤ δ t) : RecP [.H1, .H21, .H22, .H23] (Pattern C top pk) n δ where
  off F F' c h := by
    have e1 : C.gOf F = C.gOf F' := funext fun x => h _ (by cases x <;> simp [enc04])
    have e2 : C.h5Of F = C.h5Of F' := funext fun x => h _ (by simp [enc5])
    unfold Pattern; rw [e1, e2]; exact id
  mono _ _ _ s := fun ⟨D, k, t, h⟩ => ⟨D, k, fun e he => ⟨s e (t e he).1 ((fsT_iff _).1 (t e he).2), (t e he).2⟩, h⟩
  nil F h := by
    have := Pattern.of_nodup (c := []) List.nodup_nil h
    simp [Chained, Guard, NoColl, Link1] at this
  step F c x _ hk hT hl hx h0 := by
    have hq : c.lookup x = none := lookup_eq_none_iff'.2 fun a k => hx (List.mem_map.2 ⟨_, k, rfl⟩)
    refine Rat.le_trans (avg_mono fun a => ind_mono fun h => chained_step hC hpk hq
      (fun k => h0 ⟨c, hk, fun e he => ⟨he, (fsT_iff _).2 (hT e he)⟩, k⟩)
      (Pattern.of_nodup (KeysNodup.cons hk hq a) h)) (Rat.le_trans ?_ (hδ _))
    have := bad_avg (G := C.gOf F) (H := C.h5Of F) hC hcs hpk hk hl hq
    obtain ⟨t, x⟩ := x
    cases t
    case H23 => exact bad3_seven hC hcs hpk _ c
    all_goals exact this

theorem recP_digest (C : Ctx) (n : Nat) {δ : Rat} (hδ : (n : Rat) / 2 ^ (2 * C.P.lam) ≤ δ) :
    RecP [.H20] (fun _ => C.CollT .H20 (2 * C.P.lam)) n fun _ => δ where
  off _ _ _ _ h := h
  mono _ _ _ s := fun ⟨e, he, e', he', t, t', h⟩ => ⟨e, s e he (by simp [t]), e', s e' he' (by simp [t']), t, t', h⟩
  nil _ := fun ⟨_, h, _⟩ => nomatch h
  step _ c x _ _ _ hl _ h0 := by
    refine Rat.le_trans (avg_mono fun a => ind_mono fun h => ?_) (Rat.le_trans
      (hitAns_bound (n := 2 * C.P.lam) (by unfold Params.M; omega) .H20 c) (Rat.le_trans (count_div_le _ hl _) hδ))
    obtain ⟨e, he, k⟩ := List.mem_map.1 ((collT_cons h).resolve_left h0).2
    exact ⟨e, (List.mem_filter.1 he).1, by simpa using (List.mem_filter.1 he).2, k⟩

theorem recP_leaf (hC : C.OK) (n : Nat) {δ : Rat} (h0 : 0 ≤ δ) (hδ : (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) ≤ δ) :
    RecP [.H0] (fun _ c => C.P.em = false ∧ C.AmbH0 c) n fun _ => δ where
  off _ _ _ _ h := h
  mono _ _ _ s := fun ⟨e, iv, a, he, h⟩ => ⟨e, iv, a, s _ he (by simp), h⟩
  nil _ := fun ⟨_, _, _, h, _⟩ => nomatch h
  step _ c x _ _ _ _ _ hn := by
    by_cases hem : C.P.em = false
    case neg => exact avg_le fun a => ind_le_of h0 fun h => absurd h.1 hem
    refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (Rat.le_trans (badU_avg hC hem (ofBits 128 x.inp)) hδ)
    rintro ⟨_, iv, b, he, h⟩
    rcases List.mem_cons.1 he with he | he
    · cases he; dsimp only; rw [ofBits_toBits]; exact h
    · exact absurd ⟨hem, iv, b, he, h⟩ hn

variable {F : Fn C.P.M} {c : Cache C.P.M}

theorem pattern_of_colS (top pk) (hc : LogOK F c) (h : C.ColS c) :
    C.CollT .H20 (2 * C.P.lam) c ∨ Pattern C top pk F c := by
  refine h.imp_right fun h => ?_
  obtain ⟨D, kD, sD, tD⟩ := exists_dedup fsT hc
  refine ⟨D, kD, sD, .inl fun g => ?_⟩
  have k {t n} (ht : t ∈ [Tag.H1, .H21, .H22, .H23]) (g : NoColl t n D) : ¬ C.CollT t n c :=
    fun ⟨e, he, e', he', a, b, ne, h⟩ =>
      ne (g e (tD e he ((fsT_iff _).2 (a ▸ ht))) e' (tD e' he' ((fsT_iff _).2 (b ▸ ht))) a b h)
  exact h.elim (k (by simp) g.1) fun h => h.elim (k (by simp) g.2.1) (k (by simp) g.2.2)

/-- An accepted signature that opens no ambiguous commitment contains a bad challenge. -/
theorem pattern_of_reads (top) (hc : LogOK F c) {σ dg} {v : Single.Forge.View C} (hr : Single.Forge.Reads c pk σ v)
    (hg : C.grindOk σ.ch3 = true) (e3 : evalIn c (C.hash .H23 (lastInput pk σ v dg) C.P.lam) = some σ.ch3)
    (hamb : ¬ Ambiguous σ v) : Pattern C top pk F c := by
  have hG : Consistent C.enc04 c (C.gOf F) := fun y a h => (hc _ (mem_of_lookup h)).symm
  have hH : Consistent C.enc5 c (C.h5Of F) := fun y a h => (hc _ (mem_of_lookup h)).symm
  obtain ⟨D, kD, sD, tD⟩ := exists_dedup fsT hc
  refine ⟨D, kD, sD, ?_⟩
  generalize C.gOf F = G at *
  generalize C.h5Of F = H at *
  obtain ⟨mu, iv, uh, rc, ch1, ch2⟩ := v
  obtain ⟨-, e4, eu, er, e1, e2⟩ := hr
  dsimp only [lastInput] at e4 eu er e1 e2 e3
  generalize hδ : (σ.ch3.setWidth C.P.nD : C.Chal) = δ at *
  have hiv : C.ivOf G σ.ivpre mu = iv := by
    obtain ⟨a, ha, hv⟩ := sf_hash.1 e4
    rw [ivOf, hG (.inr (σ.ivpre, mu)) a ha, hv]
  have huh : C.uhOf G iv = uh := by
    unfold uhOf; unfold uhash at eu
    split
    · rename_i h; rw [ite_eq_left h] at eu; simpa using eu
    · rename_i h; rw [ite_eq_right h] at eu
      obtain ⟨a, ha, hv⟩ := sf_hash.1 eu
      rw [hG (.inl iv) a ha, hv]
  unfold reconstruct at er
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at er
  obtain ⟨com, ec, hl, eh, hrc⟩ := er
  generalize hks : C.openedKeys iv δ σ.nodes.toList = ks at *
  let T := C.openedComs δ σ.coms (C.leaves uh iv ks)
  let z : Z1 C := ⟨mu, com, σ.c, σ.cmult, σ.ivpre⟩
  have hT0 : C.IsTree c com T := ⟨shaped_openedComs uh iv δ σ.coms ks, ec⟩
  have tr : ∀ y v, C.h1v c y = some v → C.h1v D y = some v := by
    intro y v h
    unfold h1v at h ⊢
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [kD.lookup_of_mem (tD _ (mem_of_lookup ha) (by simp [fsT]))]; rfl
  have hT : C.IsTree D com T := by
    obtain ⟨s, hs, l, i, r⟩ := isTree_iff.1 hT0
    exact isTree_iff.2 ⟨s, hs, l, fun j hj => tr _ _ (i j hj), tr _ _ r⟩
  have hFiv : (C.famOf G z T).iv = iv := hiv
  have hY : (C.famOf G z T).Y δ = C.verifierCols δ σ.c (C.streams iv (C.leaves uh iv ks)) := by
    refine verifierCols_congr δ σ.c (by simp [famOf, (shaped_streams uh iv ks).1]) ?_
    intro i j hi hj hne
    have hi : i < C.P.tau := by simpa [famOf] using hi
    simp only [famOf, ent, T, z]
    rw [hiv, huh, streams_leaves, openedComs_leaves, range_map_getD _ _ hi, range_map_getD _ _ hj,
      range_map_getD _ _ hi, range_map_getD _ _ hj, range_map_getD _ _ hi, range_map_getD _ _ hj,
      ite_eq_right hne, leafAt, sf_seed]
    intro r' hr'
    apply Classical.byContradiction; intro hn
    refine hamb ⟨i, j, hi, hj, hδ ▸ hne, r', ?_⟩
    dsimp only
    rw [hδ, hks]; exact ⟨hr', hn⟩
  have hresp : (C.famOf G z T).resp H δ = rc := by
    rw [← hrc, sf_h5 hH iv eh, Fam.resp, hY, hFiv]; rfl
  have hcom : rc.com = com := by rw [← hrc]
  rw [hcom] at e1
  obtain ⟨a1, l1, v1⟩ := sf_hash.1 e1
  obtain ⟨a2, l2, v2⟩ := sf_hash.1 e2
  obtain ⟨a3, l3, v3⟩ := sf_hash.1 e3
  let y : Msg2 C := ⟨ch1, σ.ut, C.dTilde ch1 rc (C.delta δ) σ.ut, σ.d⟩
  let x : Msg3 C := ⟨ch2, C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) (C.addMu dg σ.a), C.addMu dg σ.a, σ.ctr⟩
  have m1 := tD _ (mem_of_lookup l1) (by simp [fsT])
  have m2 := tD _ (mem_of_lookup l2) (by simp [fsT])
  have m3 := tD _ (mem_of_lookup l3) (by simp [fsT])
  have L1 : C.Link1 D ch1 z T := ⟨⟨a1, m1, v1⟩, hT⟩
  have L2 : C.Link2 D ch2 y := ⟨a2, m2, v2⟩
  by_cases g1 : C.Good1 ((C.famOf G z T).resp H) ch1
  case neg => exact Or.inr (Or.inl ⟨ch1, z, T, L1, g1⟩)
  by_cases g2 : C.Good2 top pk ((C.famOf G z T).resp H) y ch2
  case neg => exact Or.inr (Or.inr (Or.inl ⟨ch2, y, z, T, L2, L1, g2⟩))
  refine Or.inr (Or.inr (Or.inr ⟨x, a3, dg, y, z, T, m3, L2, L1, g1, g2, by rw [v3]; exact hg, ?_⟩))
  rw [v3, hδ]
  exact ⟨by unfold InA; rw [hresp], by rw [hresp]⟩

end Faest.Quantum.NoKey
