import Gyre.Keyed.Quantum.Proof.FollowTakeRun
/-! # The move take of Follows -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) {Γ : Suite} (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

theorem opens_shadow (G : Γ.Good) (x : Proc p π) (a b c) (bt V) (W : View p) :
    opens (({ x with s1 := a, mine := b, points := c } : Proc p π).plan Γ H E bt V) W = opens (x.plan Γ H E bt V) W :=
  (shaped_of G p H E _ _ _ _ W).2.trans (shaped_of G p H E _ _ _ _ W).2.symm
theorem shareNode_shadow (G : Γ.Good) (s) (x : Proc p π) (a b c) (bt V w) :
    shareNode Γ H E (cut T s) { x with s1 := a, mine := b, points := c } bt V w = shareNode Γ H E T x bt V w := by
  unfold shareNode; rw [(place_shadow G H E x a b c).1, opens_shadow H E G]; rfl
theorem shareD_shadow (G : Γ.Good) (s) (x : Proc p π) (a b c) (bt V P) :
    shareD Γ H E (cut T s) { x with s1 := a, mine := b, points := c } bt V P = shareD Γ H E T x bt V P := by
  funext i; unfold shareD; rw [shareNode_shadow H E G]; rfl
theorem sievedT_shadow (G : Γ.Good) (R : Rel T z ω u v) {n x a b c} (hx : u.1.state.procs[n]? = some x)
    (hx' : v.1.state.procs[n]? = some { x with s1 := a, mine := b, points := c }) {bt V} (hb : x.batch = some bt) (hs : x.seen = some V) (s P τ) :
    sievedT Γ H E (cut T s) v.1 n P τ = sievedT Γ H E T u.1 n P τ := by
  have e₁ := shareD_shadow (T := T) H E G s x a b c bt V P
  have ep : ({ x with s1 := a, mine := b, points := c } : Proc p π).party = x.party := rfl
  have eb : ({ x with s1 := a, mine := b, points := c } : Proc p π).batch = some bt := hb
  have es : live ({ x with s1 := a, mine := b, points := c } : Proc p π) = live x := rfl
  generalize ({ x with s1 := a, mine := b, points := c } : Proc p π) = x' at e₁ hx' ep eb es
  have hl : live x = none ∨ live x = some V := by unfold live; split <;> simp [hs]
  rcases hl with hl | hl <;> simp only [sievedT, hx, hx', hb, hl, eb, es]
  rw [R.opened, e₁, valid'_shadow R x x' ep, ep]
theorem show_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) {v note k} (e : c = .show v note k) :
    ∃ v' k', c' = .show v' note k' ∧ v'.length = v.length ∧ ∀ o, (k o).map (fun _ => PUnit.unit) = (k' o).map fun _ => PUnit.unit := by
  subst e
  cases c' <;> simp only [Plan.map, reduceCtorEq] at h
  obtain ⟨h₁, rfl, h₃⟩ := Plan.show.inj h
  exact ⟨_, _, rfl, by simpa using (congrArg List.length h₁).symm, congrFun h₃⟩
theorem store_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) (o) :
    (storeOf c o).map (fun k => (k.1, k.2.1)) = (storeOf c' o).map fun k => (k.1, k.2.1) := by
  by_cases a : ∃ v note k, c = .show v note k
  · obtain ⟨v, note, k, e⟩ := a
    obtain ⟨v', k', e', -, h₃⟩ := show_shape h e
    have := h₃ o
    simp only [storeOf, e, e']
    generalize k o = d at this; generalize k' o = d' at this
    cases d <;> cases d' <;> simp only [Plan.map, reduceCtorEq] at this <;> try rfl
    obtain ⟨rfl, rfl, -⟩ := Plan.store.inj this; rfl
  · have a' : ¬ ∃ v note k, c' = .show v note k := fun ⟨_, _, _, e⟩ => let ⟨_, _, e', _⟩ := show_shape h.symm e; a ⟨_, _, _, e'⟩
    cases c <;> cases c' <;> first | rfl | exact (a ⟨_, _, _, rfl⟩).elim | exact (a' ⟨_, _, _, rfl⟩).elim
theorem takeOk_shadow (G : Γ.Good) (R : Rel T z ω u v) (x : Proc p π) (a b c) (ν ν' s bt V P τ) :
    TakeOk enc Γ H E (cut T s) z ν True v.1 v.1.book { x with s1 := a, mine := b, points := c } bt V P τ ↔
      TakeOk enc Γ H E T z ν' True u.1 u.1.book x bt V P τ := by
  unfold TakeOk
  rw [shareD_shadow H E G, R.book, validV_cut enc s u.1 v.1 ν ν' u.1.book (x := x) (x' := { x with s1 := a, mine := b, points := c }) rfl rfl]
  refine and_congr ⟨fun ⟨_, _, _, e, l⟩ => ?_, fun ⟨_, _, _, e, l⟩ => ?_⟩ Iff.rfl
  · obtain ⟨_, _, e', l', -⟩ := show_shape (place_shadow G H E x a b c).2 e; exact ⟨_, _, _, e', l.trans l'.symm⟩
  · obtain ⟨_, _, e', l', -⟩ := show_shape (place_shadow G H E x a b c).2.symm e; exact ⟨_, _, _, e', l.trans l'.symm⟩
theorem says_shares {l l' : Log p π} (sub : l ⊆ l') (hc : ¬ Clash l') {sid d V k b w} {a : Late.Claim (kinds p π)}
    (hN : (.statement k sid V b, d) ∈ l') (hb : (.body w, b) ∈ l') (h : Says l sid d a) : a = .shares V b := by
  cases a with
  | vouch V' =>
    obtain ⟨k', h', -⟩ := h
    obtain ⟨-, -, -, e⟩ := Node.statement.inj (same hc (sub h') hN)
    subst e; exact (nonzero hc hb).elim
  | shares V' b' =>
    obtain ⟨k', w', h₁, -⟩ := h
    obtain ⟨-, -, e, e'⟩ := Node.statement.inj (same hc (sub h₁) hN)
    rw [e, e']
  | vote =>
    obtain ⟨-, -, -, e⟩ := Node.statement.inj (same hc (sub h) hN)
    subst e; exact (nonzero hc hb).elim
variable {enc} in
/-- A process of game 3 that said the digest makes its party count for the claim in the late game. -/
theorem said_counts (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (hν : Function.Injective ω.2)
    (hc : ¬ Clash u.2) {sid M i w d} {a : Late.Claim (kinds p π)} (hM : (M i).isSome) (hw : Dealer u.1.state sid i w) (hd : d ∈ w.said)
    (ha : ∀ a', Says u.2 sid d a' → a' = a) : v.2.valid sid M a i := by
  obtain ⟨kk, hkk⟩ := List.getElem?_of_mem hw.1
  obtain ⟨bw, hbw, e⟩ := Option.map_eq_some_iff.1 hw.2.2
  obtain ⟨yw, hyw, tw⟩ := R.procs kk w hkk
  refine ⟨hM, .inr ⟨(yw, kk), ?_, ?_⟩⟩
  · rw [← hw.2.1, ← e]; exact R.member S hν hc hkk hyw hbw
  · obtain ⟨a', ha', b', hb', e'⟩ := forall₂_left tw.said hd
    cases hbw.symm.trans hb'
    exact List.mem_map.2 ⟨a', ha', ha _ (e ▸ e')⟩
theorem twins_went {c : Digest} {l l' : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y : Late.Proc (kinds p π)} (tw : Twins c l s x y)
    (sub : l ⊆ l') {V : Seen p} {VL : Late.Seen (kinds p π)} (hs : x.seen = some V) (hys : y.seen = some VL) (e ps ll) :
    Twins c l' { s with procs := ps, log := ll } (went T x V e) (lwent T y VL e) := by
  have hsee := tw.seen
  rw [hs, hys] at hsee
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsee
  obtain ⟨e₁, e₂, e₃⟩ := hsee
  refine { tw.mono sub with key := tw.key, seen := ?_, views := ?_ }
  · simp only [lwent, went, Option.map_some, e₁, e₂, e₃]
  · intro a ha
    have := tw.views a ha
    rw [hys] at this
    exact this.trans (List.prefix_append _ _)
variable {enc} in
/-- New shares on all three disks. -/
theorem Rel.keep (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) {l' : Log p π} (sub : u.2 ⊆ l')
    {d d' : List (Share p)} {dL : List (Late.Share (kinds p π))} (h₁ : List.Forall₂ (fun k k' => k' = { k with s1 := k'.s1 }) d d')
    (h₂ : dL.map (fun k => (k.party, k.name, k.rho, k.t, k.s1)) = d.map fun k => (k.party, k.name, k.rho, k.t, k.s1))
    (h₃ : ∀ k ∈ d, ∃ sid V, (.name sid V (T.hash (.key k.rho k.t)), k.name) ∈ l' ∧ (.key k.rho k.t, T.hash (.key k.rho k.t)) ∈ l') :
    Rel T z ω ({ u.1 with state := { u.1.state with disk := u.1.state.disk ++ d } }, l')
      ({ v.1 with state := { v.1.state with disk := v.1.state.disk ++ d' } }, { v.2 with disk := v.2.disk ++ dL }) := by
  have R' := Rel.mono_log (m := u.1) sub R
  refine { R' with state := ?_, shares := List.rel_append R.shares h₁, procs := fun n x hx => ?_, disk := ?_, names := fun k hk => ?_ }
  · have := R.state; simp only at this ⊢; rw [this]
  · obtain ⟨y, hy, tw⟩ := R'.procs n x hx
    refine ⟨y, hy, { tw with key := ?_ }⟩
    rw [← tw.key]
    unfold Late.State.key
    obtain ⟨c, -, ht⟩ := (S.procs n x hx).task
    rw [tw.job]
    cases hj : x.job with
    | keygen => rfl
    | sign a w B =>
      rw [hj] at ht
      obtain ⟨-, -, k, hk, -⟩ := ht
      have := R.late_stored x.party a
      rw [Option.mem_def.1 hk] at this
      obtain ⟨k', hk', -⟩ := Option.map_eq_some_iff.1 this
      simp only [job', tw.party]
      unfold Late.State.stored at hk' ⊢
      rw [List.find?_append, hk']; rfl
  · simp only [List.map_append, R.disk, h₂]
  · exact (List.mem_append.1 hk).elim (R'.names k) (h₃ k)
theorem step_take : Step.Take := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hν n P τ u v hc S R
  refine mirrors_of T z ω enc mat Γ H E (.take n P τ) hc ?_
  rw [moveAt_take, mimic_take, sim_bind, sim_run T z ω mat Γ H E v.1 _ 0 v.2 []]
  rcases R.active n with ⟨c, x, a, bb, cc, b, V, r₁, r₂, hx, hx', hb, hh, hs⟩ | idle
  swap
  · obtain ⟨l₁, e₁, s₁, -⟩ := gives_take_idle (T := T) (z := z) (ν := nth ω.2) (inlaid := True) enc mat Γ H E z.public P τ (idle _ (.inl rfl)) u.2
    obtain ⟨l₂, e₂, -⟩ := gives_take_idle (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) enc mat Γ H E z.public P τ (idle _ (.inr rfl)) []
    rw [e₁, e₂]; simp only [map_pure, pure_bind]
    exact after_cp mat Γ H E _ ({}, u.1.state) ({}, v.1.state) l₁ fun _ => ⟨rfl, .inl ⟨rfl, R.mono_log s₁.subset⟩⟩
  obtain ⟨l₁, e₁, s₁, a₁, b₁⟩ := gives_take (T := T) (z := z) (ν := nth ω.2) (inlaid := True) enc mat Γ H E z.public P τ r₁ hx hb hh hs u.2
  obtain ⟨l₂, e₂, -⟩ := gives_take (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) enc mat Γ H E z.public P τ r₂ hx' hb hh hs []
  rw [e₁, e₂]; simp only [map_pure, pure_bind]
  refine after_cp mat Γ H E _ _ _ l₁ fun hc' => ?_
  rw [sievedT_shadow H E G R hx hx' hb hs]
  have iff := takeOk_shadow enc H E G R x a bb cc 0 (nth ω.2) v.2 b V P (sievedT Γ H E T u.1 n P τ)
  by_cases ok : TakeOk enc Γ H E T z (nth ω.2) True u.1 u.1.book x b V P (sievedT Γ H E T u.1 n P τ)
  swap
  · rw [if_neg ok, if_neg (mt iff.1 ok)]; exact ⟨rfl, .inl ⟨rfl, R.mono_log s₁.subset⟩⟩
  rw [if_pos ok, if_pos (iff.2 ok)]
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨VL, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  have hVL : VL.V = V.V := (Prod.mk.inj (Prod.mk.inj eV).2).2
  have hpl : Late.place Γ H E v.2 y = place Γ H E x := place_twin Γ H E tw fun _ => by rw [hb]; rfl
  have hxm := List.mem_of_getElem? hx
  have F := S.procs n x hx
  have cl (i) (a') (h : Says u.2 b.sid (shareD Γ H E T x b V P i) a') : a' = .shares V.V (T.hash (.body (P.map (·.at i)))) :=
    says_shares s₁.subset hc' (a₁ _ (.inl ⟨i, .inr rfl⟩)) (a₁ _ (.inl ⟨i, .inl rfl⟩)) h
  obtain ⟨⟨w, note, k, hk, hl⟩, hd, hcount⟩ := id ok
  have own : v.2.valid b.sid b.M (.shares V.V (T.hash (.body (P.map (·.at x.party))))) x.party :=
    said_counts R S hν hc (Option.isSome_iff_exists.2 ⟨_, (F.listed b hb).2.1⟩) ⟨hxm, rfl, by rw [hb]; rfl⟩ hd (cl _)
  have q := lq_take (T := T) mat Γ H E ω (sid := b.sid) (M := b.M) P hy (by rw [tw.batch, hb]; rfl) (tw.halted.trans hh) hys (hpl ▸ hk) (by
    rw [hVL, tw.party]
    refine ⟨hl, own, hcount.trans (card_le_card fun i hi => ?_)⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_insert.1 hi with rfl | hi
    · exact own
    obtain ⟨hM, hτ⟩ := (mem_filter.1 hi).2
    by_cases hC : i ∈ p.C
    · exact ⟨hM, .inl hC⟩
    have hop : (b.sid, x.party) ∉ u.1.opened := fun h => by
      have := S.halted (apart_of hν) hc hxm hb h; rw [hh] at this; cases this
    simp only [sievedT, hx, hb, live, hh, hs, Bool.false_eq_true, if_false, if_neg hop] at hτ
    rcases hv : valid' u.1.state x b (shareD Γ H E T x b V P) τ i with _ | t | sg
    · rw [hv] at hτ; exact hτ.elim
    · rcases valid'_inl hv with c | ⟨w, hw, h₁, h₂, h₃, -⟩
      · exact (hC c).elim
      · exact said_counts R S hν hc hM ⟨hw, h₁, h₂⟩ h₃ (cl i)
    · rw [hv] at hτ
      obtain ⟨w, hw, hw'⟩ := S.statement he ⟨s₁, a₁, b₁⟩ hc' hC (.inl ⟨i, .inr rfl⟩) hτ
      exact said_counts R S hν hc hM hw hw' (cl i))
  refine ⟨rfl, .inr ⟨set_ne hx' fun e => ?_, _, _, q, fun ll => ?_⟩⟩
  · have := congrArg (fun w : Proc p π => w.seen.map (·.rest.length)) e
    simp [went, hs] at this
  have st := store_shape (place_shadow G H E x a bb cc).2 (P.map (· 0))
  have K := R.keep S s₁.subset
    (d := (storeOf (place Γ H E x).1 (P.map (· 0))).toList.map fun k => ⟨x.party, T.hash (nameOf T b.sid V.V (P.map (· 0)) k), k.1, k.2.1, k.2.2⟩)
    (d' := (storeOf (place Γ H E { x with s1 := a, mine := bb, points := cc }).1 (P.map (· 0))).toList.map fun k =>
      ⟨x.party, T.hash (nameOf T b.sid V.V (P.map (· 0)) k), k.1, k.2.1, k.2.2⟩)
    (dL := (storeOf (Late.place Γ H E v.2 y).1 (P.map (· 0))).toList.map fun k =>
      ⟨y.party, T.hash (nameOf T b.sid VL.V (P.map (· 0)) k), b.sid, k.1, k.2.1, k.2.2⟩) ?_ ?_ ?_
  · obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    refine K.advance hx hx' hy (List.Subset.refl _) rfl rfl rfl rfl rfl rfl (twins_went tw' (List.Subset.refl _) hs hys _ _ ll)
      (fun b' hb' _ i hi => K.pads n x y hx hy b' hb' (by rw [hs]; rfl) i hi) fun W hW msg hm => ?_
    cases hW
    exact R.backed x hxm V hs msg (by simpa using hm)
  · generalize storeOf (place Γ H E x).1 _ = o at st
    generalize storeOf (place Γ H E _).1 _ = o' at st
    rcases o with _ | ⟨r, t, s⟩ <;> rcases o' with _ | ⟨r', t', s'⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at st
    · exact .nil
    · cases st; exact .cons rfl .nil
  · rw [hpl, hVL, tw.party]; simp only [List.map_map]; rfl
  · intro k hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    have hk' := Option.mem_toList.1 hk'
    exact ⟨_, _, a₁ _ (.inr ⟨ok, k', hk', .inr rfl⟩), a₁ _ (.inr ⟨ok, k', hk', .inl rfl⟩)⟩
end Gyre.Keyed.Typed.Lifted
