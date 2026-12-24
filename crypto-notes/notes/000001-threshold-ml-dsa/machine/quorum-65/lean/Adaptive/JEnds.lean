import Adaptive.JBlind
/-! At the end: the premise and the message, at the final family. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {w w' : World Lang.Store} {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {u : Lim} {v : Nat}

section
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {β : Num → List Nat} {R : Option SP → Lang.Store → Prop} {s : Shadow} {t : RWorld K}
  {κ : Nat → Fin 128 → Bool} {gk : ∀ d, (((setup W hW).com d).parties.filter (κ d)).length ≤ ((setup W hW).com d).f}
theorem Facts.honest_two {σ : Type} {Q : Proc σ} {P : SP} (h : Facts W Q P) (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d)) {j : Place}
    (hj : Honest (rebad W β) (idOf Q.run j)) : (((setup W hW).recor κ gk).par P.hd).C j = false := by
  have r := h.run
  simp only [Setup.par, Setup.recor, ← r.2.1, ← r.2.2.1, Cmt.bad, cor]
  unfold idOf at hj
  split
  · next c => rw [if_pos c] at hj; have : j.val ∉ β Q.run.2.1 := hj.2; simp [this]
  · next c => rw [if_neg c] at hj; have : j.val - 128 ∉ β Q.run.2.2.1 := hj.2; simp [this]
theorem borne_two (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d))
    (hc : ¬ Coll b.1.ro) (hb : ¬ w.NoGood (rebad W β)) : Borne ((setup W hW).recor κ gk) t := by
  intro hd rid L ⟨hne, ho⟩ hL
  have own : ∀ {v i}, v ∈ t.log → names v = some (rid, i) → ∃ Q P c, Owns W hW E Ω R w s t b Q P v ∧ P.i = i ∧
      Joined (setup W hW) b Q P rid c := fun {v i} hv hn => by
    obtain ⟨Q, P, k⟩ := owner h hv (fun _ _ e => by rw [e] at hn; cases hn) (fun _ _ _ e => by rw [e] at hn; cases hn)
    obtain ⟨a, c, j⟩ := k.joined hn
    exact ⟨Q, P, c, k, a, j⟩
  have ev : ∀ i ∈ (((setup W hW).recor κ gk).par hd).hon ((setup W hW).par hd).places, ∃ v Q P c, Owns W hW E Ω R w s t b Q P v ∧ P.i = i ∧
      Joined (setup W hW) b Q P rid c ∧ P.hd = hd ∧ (names v).isSome := fun i hi => by
    rcases ho with ⟨r, th, ho⟩ | ho <;>
    · obtain ⟨Q, P, c, k, a, j⟩ := own (ho i hi) rfl
      obtain ⟨x, l⟩ := k.link
      exact ⟨_, Q, P, c, k, a, j, (logged_names _ l.started.inv _ k.logs).1.symm, rfl⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨v₀, Q₀, P₀, c₀, k₀, -, j₀, rfl, -⟩ := ev i₀ hi₀
  obtain ⟨x₀, l₀⟩ := k₀.link
  have pl := k₀.facts.places_eq l₀.started.inv
  have len : (places W Q₀.run).length = ((setup W hW).par P₀.hd).places.length := by rw [pl, List.length_map]
  have inn : ∀ {v Q P c}, Owns W hW E Ω R w s t b Q P v → Joined (setup W hW) b Q P rid c → (names v).isSome →
      Q.In W (idOf Q₀.run P.i) Q₀.run (c₀.inp.take (64 * (places W Q₀.run).length)) := fun k j hn => by
    obtain ⟨a1, a2, -, a4⟩ := joined_same hc j₀ j
    have r := (k₀.facts.same k.facts a1).2.2 a2
    exact ⟨by rw [r]; exact k.facts.who, r.symm, _, k.said j hn, by rw [len]; exact a4.symm⟩
  refine Classical.byContradiction fun hn => hb ⟨Q₀.run, c₀.inp.take (64 * (places W Q₀.run).length), L.map (idOf Q₀.run), ?_,
    fun p hp hh => ?_, fun p hp hh => ?_⟩
  · change RO.Supports (setup W hW) P₀.hd L at hL
    show Supports W Q₀.run _
    unfold RO.Supports at hL
    unfold Supports
    dsimp only
    rw [k₀.facts.run.1]
    by_cases c : P₀.hd.kind = .batch
    · rw [if_pos c, k₀.facts.com_eq, (need_eq ..).2] at hL
      obtain ⟨g1, g2, g3⟩ := (k₀.facts.sign c).2.1
      have he := k₀.facts.holders_eq (hW := hW) c
      have hl := congrArg List.length he
      have lo := fun j m => l₀.started.inv.ok.S_old j (hL.2.1 m)
      rw [List.length_map, List.length_map] at hl
      rw [if_pos (decide_eq_true c), he, hl, List.length_map]
      rw [← k₀.facts.run.2.2.2.2] at g1 g2 g3
      refine ⟨g1, g2, hl ▸ g3, List.pairwise_map.2 (hL.1.imp_of_mem fun ha hb ne e => ne (Fin.ext ?_)), List.map_subset _ hL.2.1, hL.2.2⟩
      rw [idOf_low _ (lo _ ha), idOf_low _ (lo _ hb)] at e
      exact (Prod.mk.inj e).2
    · rw [if_neg c] at hL
      rw [if_neg (by simpa using c), pl, hL]
  · change p ∈ places W Q₀.run at hp
    rw [pl] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    obtain ⟨v, Q, P, c, k, rfl, j, -, hn⟩ := ev j (List.mem_filter.2 ⟨hj, by rw [k₀.facts.honest_two cor hh]; rfl⟩)
    exact ⟨Q, k.mem, inn k j hn⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    refine Classical.byContradiction fun hs => hn ⟨j, List.mem_filter.2 ⟨hj, by rw [k₀.facts.honest_two cor hh]; rfl⟩, ?_⟩
    have two : ∀ {v v'}, v ∈ t.log → v' ∈ t.log → names v = some (rid, j) → names v' = some (rid, j) →
        ∃ l, Line (setup W hW) l ∧ v ∈ l ∧ v' ∈ l := fun hv hv' n n' => by
      obtain ⟨Q, P, c, k, a, e⟩ := own hv n
      obtain ⟨Q', P', c', k', a', e'⟩ := own hv' n'
      obtain ⟨x, l⟩ := k.link
      obtain ⟨x', l'⟩ := k'.link
      obtain ⟨a1, a2, a3, -⟩ := joined_same hc e e'
      have ei := a.trans a'.symm
      obtain ⟨t1, t2⟩ := twins hc l.started l'.started a1 a2 ei (a3 ei)
      by_cases c1 : Q.said <+: Q'.calls
      · exact ⟨_, line l.started.inv l'.started.inv t2 l.started.fresh.1 c1 (l.loud.pre l.said.1) l'.loud, List.mem_append_left _ (l.said.2 k.logs), List.mem_append_right _ k'.logs⟩
      by_cases c2 : Q'.said <+: Q.calls
      · exact ⟨_, line l'.started.inv l.started.inv t2.symm l'.started.fresh.1 c2 (l'.loud.pre l'.said.1) l.loud, List.mem_append_right _ k.logs,
          List.mem_append_left _ (l'.said.2 k'.logs)⟩
      exact absurd ⟨Q, k.mem, Q', k'.mem, a ▸ inn k e (by rw [n]; rfl), a' ▸ inn k' e' (by rw [n']; rfl), t1, c1, c2⟩ hs
    refine ⟨fun _ _ _ _ _ a a' => ?_, fun _ _ _ a a' => ?_, fun _ _ _ a a' => ?_⟩ <;> obtain ⟨l, m, m1, m2⟩ := two a a' rfl rfl
    · exact m.1 _ _ _ _ _ _ _ _ _ m1 m2
    · exact m.2.1 _ _ _ _ _ _ _ m1 m2
    · exact m.2.2 _ _ _ _ _ _ _ m1 m2

theorem signed_two (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d))
    {k : Key} {M : Bytes} (hs : RSigned ((setup W hW).recor κ gk) t k M) : w.Signed (rebad W β) k.pk M := by
  obtain ⟨hd, rid, k', th, I, ms, L, hb, hk, e, hm, nd, sub, n1, n2, hne, ha⟩ := hs
  have ev : ∀ i ∈ (((setup W hW).recor κ gk).par hd).hon L, ∃ Q P, Facts W Q P ∧ P.hd = hd ∧ P.i = i ∧ ((setup W hW).par hd).Ok ∧
      (Q.who, asked ms, (Q.task.msg.drop 1248).take 1952, M) ∈ w.begun := fun i hi => by
    obtain ⟨Q, P, o⟩ := owner h (ha i hi) nofun nofun
    obtain ⟨x, l⟩ := o.link
    have a := logged_names _ l.started.inv _ o.logs
    exact ⟨Q, P, o.facts, a.1.symm, a.2.2.symm, a.1 ▸ l.started.inv.ok, l.begun _ _ _ _ _ _ _ hm o.logs⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨Q₀, P₀, f₀, rfl, -, ok, -⟩ := ev i₀ hi₀
  have lo := fun j m => idOf_low Q₀.run (ok.S_old j (sub m))
  change ((setup W hW).com P₀.hd.desc).need ((setup W hW).par P₀.hd).S.length ≤ _ at n1
  change ((setup W hW).com P₀.hd.desc).t ≤ _ at n2
  change L ⊆ ((setup W hW).par P₀.hd).S at sub
  rw [f₀.com_eq] at n1 n2
  refine ⟨Q₀.run.2.1, asked ms, L.map (·.val), ⟨by rw [List.length_map]; exact Nat.le_trans (need_eq (W Q₀.run.2.1) _ _).1 n1, Nat.le_trans n2 ?_,
    List.pairwise_map.2 (nd.imp fun ne e => ne (Fin.ext e)), fun i hi => ?_⟩, fun i hi hh => ?_⟩
  · rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun j _ a => decide_eq_true (mem_asked (of_decide_eq_true a))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have m := List.mem_map_of_mem (f := idOf Q₀.run) (sub hj)
    rw [← f₀.holders_eq (hW := hW) hb, lo j hj, f₀.run.2.2.2.2] at m
    obtain ⟨u, hu, z⟩ := List.mem_map.1 m
    exact (f₀.sign hb).2.1.2.1 _ ((Prod.mk.inj z).2 ▸ hu)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [← lo j hj] at hh ⊢
    obtain ⟨Q, P, f, a1, a2, -, a3⟩ := ev j (List.mem_filter.2 ⟨hj, by rw [f₀.honest_two cor hh]; rfl⟩)
    have sm := f.same f₀ a1
    rw [f.who, (f.sign (a1 ▸ hb)).2.2 k' (a1 ▸ hk), e, a2, idOf, sm.1, sm.2.1] at a3
    exact a3

end
theorem RelA.borne (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) (hc : ¬ Coll b.1.ro) (hb : ¬ w.NoGood x.W) : Borne z.U z.s := by
  obtain ⟨c, g, e⟩ := h.partySlots.typ
  have k := h.partySlots.cor
  rw [e] at k ⊢
  exact borne_two h.rel k hc (h.kept.like ▸ hb)
theorem RelA.signed (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {k : Key} {M : Bytes} (hs : RSigned z.U z.s k M) : w.Signed x.W k.pk M := by
  obtain ⟨c, g, e⟩ := h.partySlots.typ
  have a := h.partySlots.cor
  rw [e] at a hs
  rw [h.kept.like]
  exact signed_two h.rel a hs
end Threshold.Moulin
