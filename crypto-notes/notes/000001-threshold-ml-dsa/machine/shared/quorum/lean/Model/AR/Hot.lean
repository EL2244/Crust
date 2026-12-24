import Model.AR.Face
/-! Keys that the adversary can know, and those that it cannot. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {x y : SB K} {n a b : KN K}

theorem LGrow.refl (k : Nat) (L : AK.LSt K) : LGrow k L L :=
  ⟨fun _ => ⟨id, fun _ => id⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => id, fun _ h => .inl h, fun _ _ => id⟩
theorem LGrow.trans {k k' : Nat} {L L' L'' : AK.LSt K} (g : LGrow k L L') (g' : LGrow k' L' L'') (h : k ≤ k') : LGrow k L L'' :=
  ⟨fun m => ⟨fun q => (g'.opn m).1 ((g.opn m).1 q), fun q r => (g'.opn m).2 (Nat.lt_of_lt_of_le q h) ((g.opn m).2 q r)⟩,
    g'.corrupted.trans g.corrupted, g'.lab.trans g.lab, fun u q => (g'.mk' u (Nat.lt_of_lt_of_le q h)).trans (g.mk' u q),
    fun a v q => g'.memo a v (g.memo a v q), fun e q => (g'.cool e q).elim
      (fun r => (g.cool e r).imp_right fun ⟨u, s, t⟩ => ⟨u, g'.keep _ _ s, t⟩) fun ⟨u, s, t⟩ => .inr ⟨u, s, g.lab ▸ t⟩,
    fun u v q => g'.keep u v (g.keep u v q)⟩
theorem hot_mem {X Z : Type} [DecidableEq X] {τ : Table X Z} {u : X} (h : (look τ u).isSome) : ∃ v, (u, v) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨p, q⟩ := e
    simp only [look] at h; split at h
    · rename_i e; exact ⟨q, e ▸ List.mem_cons_self⟩
    · exact let ⟨v, m⟩ := ih h; ⟨v, List.mem_cons_of_mem _ m⟩
theorem hot_zip {α β : Type} : ∀ {l : List α} {r : List β}, r.length = l.length →
    (∀ u ∈ l, ∃ v, (u, v) ∈ l.zip r) ∧ ∀ v ∈ r, ∃ u, (u, v) ∈ l.zip r
  | [], [], _ => ⟨nofun, nofun⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | p :: l, q :: r, h => let ih := hot_zip (l := l) (r := r) (Nat.succ.inj h)
    ⟨fun u m => (List.mem_cons.1 m).elim (fun e => ⟨q, e ▸ List.mem_cons_self⟩) fun m =>
      let ⟨v, w⟩ := ih.1 u m; ⟨v, List.mem_cons_of_mem _ w⟩,
     fun u m => (List.mem_cons.1 m).elim (fun e => ⟨p, e ▸ List.mem_cons_self⟩) fun m =>
      let ⟨v, w⟩ := ih.2 u m; ⟨v, List.mem_cons_of_mem _ w⟩⟩
theorem pair_lt {h : Nat} (p : isPair (x.1.name h) = true) : h < x.1.names.length := Nat.lt_of_not_le fun q => by
  simp only [ISt.name, List.getD_eq_getElem?_getD, List.getElem?_eq_none q] at p; cases p
theorem pair_sec (p : isPair n = true) : isVal n = false := by cases n <;> first | rfl | cases p
theorem hot_name (g : Grow x y) {h : Nat} (q : h < x.1.names.length) : y.1.name h = x.1.name h ∧ h < y.1.names.length := by
  obtain ⟨l, nm⟩ := g.names
  exact ⟨by simp only [ISt.name, nm, List.getD_eq_getElem?_getD, List.getElem?_append_left q], by rw [nm, List.length_append]; omega⟩
theorem hot_keep (g : Grow x y) {h : Nat} (q : h < x.1.names.length) : y.2.L.hot h = x.2.L.hot h ∧ y.2.L.shut h = x.2.L.shut h := by
  unfold AK.LSt.shut AK.LSt.hot; rw [g.lg.mk' h q, g.lg.lab]; exact ⟨rfl, rfl⟩
theorem Hot.ofVal (h : isVal n = true) : Hot x n := by cases n <;> first | trivial | cases h
theorem Under.hot (h : Under x n) : Hot x n := by
  induction n using KN.rec (motive_2 := fun _ => True) with
  | der k c ih => exact ih h
  | hedge => exact h
  | nil => trivial
  | cons => trivial
  | _ => exact h.elim
theorem under_corrupted (e : y.2.L.n.corrupted = x.2.L.n.corrupted) : ∀ {n : KN K}, Under y n ↔ Under x n
  | .hedge _ => by unfold Under; rw [e]
  | .der k _ => under_corrupted e (n := k)
  | .val _ => Iff.rfl | .base _ => Iff.rfl | .pair .. => Iff.rfl | .vk .. => Iff.rfl
theorem Under.grow (h : Under x n) (g : Grow x y) : Under y n := (under_corrupted g.lg.corrupted).2 h
theorem HotB.grow (h : HotB x n) (g : Grow x y) : HotB y n := h.imp_right fun ⟨m, p, q⟩ => ⟨m, p, (g.lg.opn m).1 q⟩
theorem ColdB.grow (h : ColdB x n) (g : Grow x y) : ColdB y n := let ⟨m, p, q, r⟩ := h; ⟨m, p, (hot_name g q).2, (g.lg.opn m).2 q r⟩
theorem hot_grow (g : Grow x y) : ∀ {n : KN K}, Hot x n → Hot y n
  | .val _, _ => trivial
  | .pair .., h => ⟨h.1.grow g, h.2.grow g⟩
  | .der k _, h => hot_grow g (n := k) h
  | .hedge _, h => by unfold Hot at h ⊢; rw [g.lg.corrupted]; exact h
  | .base _, h => h
  | .vk .., h => h
theorem Hot.grow (h : Hot x n) (g : Grow x y) : Hot y n := hot_grow g h
theorem Cold.grow (h : Cold x n) (g : Grow x y) : Cold y n := by
  cases n <;> first | exact h | exact Or.imp (·.grow g) (·.grow g) h
theorem Gone.grow (h : Gone x n) (g : Grow x y) : Gone y n :=
  let ⟨th, i, w, ids, l, e, q⟩ := h; ⟨th, i, w, ids, l, e, fun k m => (q k m).grow g⟩
theorem HotB.not_cold (h : HotB x n) (c : ColdB x n) : False := by
  obtain ⟨m, rfl, _, r⟩ := c
  rcases h with h | ⟨_, e, q⟩
  · cases h
  · cases e; rw [r] at q; cases q
theorem Hot.not_cold (h : Hot x n) (c : Cold x n) : False := by
  cases n <;> first | exact c | exact Or.elim c h.1.not_cold h.2.not_cold
theorem Cold.sec (c : Cold x n) : isVal n = false ∧ isPair n = true := by cases n <;> first | exact ⟨rfl, rfl⟩ | exact False.elim c
theorem ColdB.sec (c : ColdB x n) : isVal n = false := by obtain ⟨_, rfl, _⟩ := c; rfl
theorem Leaf.or (h : Leaf x n) : HotB x n ∨ ColdB x n := by
  rcases h with h | ⟨m, e, q⟩
  · exact .inl (.inl h)
  · cases r : look x.2.L.n.opn m with
    | none => exact .inr ⟨m, e, q, r⟩
    | some u => exact .inl (.inr ⟨m, e, by rw [r]; rfl⟩)
theorem felt_grow {U : Setup} (h : ∀ q ∈ x.2.L.n.corrupted, Corrupted U q) (g : Grow x y) : ∀ q ∈ y.2.L.n.corrupted, Corrupted U q := g.lg.corrupted ▸ h
theorem C_eq (U : Setup) (hd : Head) (j : Id) : (U.par hd).C j = (U.com (partyAt hd j).1).bad (partyAt hd j).2 := by
  unfold partyAt Setup.par; dsimp only; split <;> rfl
theorem HalfN.heat {c u} (h : HalfN x a c u) : (HotB x u ↔ HotB x a) ∧ (ColdB x u ↔ ColdB x a) ∧ isVal u = isVal a := by
  cases a with
  | val v =>
    obtain ⟨z, _, rfl⟩ := h
    exact ⟨⟨fun _ => .inl rfl, fun _ => .inl rfl⟩, ⟨fun q => (nomatch q.sec), fun q => nomatch q.sec⟩, rfl⟩
  | _ => cases (show u = _ from h); exact ⟨Iff.rfl, Iff.rfl, rfl⟩
theorem PairN.heat {i j cx lo hi} (h : PairN x a b i j cx lo hi n) : (isVal a = true ∧ isVal b = true ∧ isVal n = true) ∨
    (isPair n = true ∧ (Hot x n ↔ HotB x a ∧ HotB x b) ∧ (Cold x n ↔ ColdB x a ∨ ColdB x b)) := by
  obtain ⟨u, v, p, q, e⟩ := h
  have p := p.heat; have q := q.heat
  split at e
  · exact .inl ⟨p.2.2.symm, q.2.2.symm, by rw [e]; rfl⟩
  · refine .inr ?_
    split at e <;> subst e
    · exact ⟨rfl, and_congr p.1 q.1, or_congr p.2.1 q.2.1⟩
    · exact ⟨rfl, (and_congr q.1 p.1).trans And.comm, (or_congr q.2.1 p.2.1).trans Or.comm⟩
theorem PairM.fn {i j cx lo hi n'} (h : PairM x a b i j cx lo hi n) (h' : PairM x a b i j cx lo hi n') : n = n' := by
  obtain ⟨_, _, p, _, rfl, _⟩ := h; obtain ⟨_, _, q, _, rfl, _⟩ := h'
  rw [p] at q; cases q; rfl
theorem PairM.cold {i j cx lo hi} (h : PairM x a b i j cx lo hi n) (c : ColdB x a ∨ ColdB x b) : PairN x a b i j cx lo hi n ∧ Cold x n := by
  obtain ⟨_, _, _, _, _, p | p⟩ := h
  · refine ⟨p, p.heat.elim (fun q => ?_) fun q => q.2.2.2 c⟩
    rcases c with c | c
    · rw [c.sec] at q; cases q.1
    · rw [c.sec] at q; cases q.2.1
  · exact (c.elim p.1.not_cold p.2.1.not_cold).elim
theorem PairM.shape {i j cx lo hi} (h : PairM x a b i j cx lo hi n) : isVal n = true ∨ isPair n = true := by
  obtain ⟨_, _, _, _, _, p | p⟩ := h
  · exact p.heat.imp (·.2.2) (·.1)
  · exact p.2.2.2
/-- A ciphertext between parties that are not corrupted. -/
theorem Sound.coldB (so : Sound x) {k i j q v} (e : look x.1.encs (k, i, j, .inl q) = some v) (hq : q ∉ x.2.L.n.corrupted) (hk : ¬ Under x k.1) :
    ColdB x v.2 := by
  obtain ⟨ct, u⟩ := v
  obtain ⟨m, lt, em⟩ := so.made _ (so.enc _ _ _ _ _ e).1
  cases (show u = _ from em)
  refine ⟨m, rfl, lt, ?_⟩
  cases r : look x.2.L.n.opn m with
  | none => rfl
  | some _ => exact (((so.lab.opn m (by rw [r]; rfl)).2 _ _ _ _ _ e).elim hq hk).elim
theorem Sound.hot_iff (so : Sound x) {h : Nat} (p : isPair (x.1.name h) = true) :
    (x.2.L.hot h = true ↔ Hot x (x.1.name h)) ∧ (x.2.L.shut h = true ↔ Cold x (x.1.name h)) ∧ (Hot x (x.1.name h) ∨ Cold x (x.1.name h)) := by
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 (so.lab.pairs h p)
  have f := (so.lab.fits h m e).2
  cases m with
  | pair u v i j cx lo hi =>
    obtain ⟨_, lu, lv, _, pn⟩ := f
    obtain ⟨_, h1, h2⟩ := pn.heat.resolve_left fun q => by rw [pair_sec p] at q; cases q.2.2
    have o : Hot x (x.1.name h) ∨ Cold x (x.1.name h) := lu.or.elim
      (fun s => lv.or.imp (fun t => h1.2 ⟨s, t⟩) fun t => h2.2 (.inr t)) fun s => .inr (h2.2 (.inl s))
    have k : x.2.L.hot h = true ↔ Hot x (x.1.name h) := by
      unfold AK.LSt.hot; rw [e, h1]
      exact ⟨fun q => let ⟨_, m⟩ := hot_mem q; (so.lab.lab _ m).1, fun q => so.lab.hot h _ e rfl q⟩
    refine ⟨k, ?_, o⟩
    unfold AK.LSt.shut; rw [e]
    simp only [Bool.and_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, k]
    exact ⟨o.resolve_left, fun c q => q.not_cold c⟩
  | _ =>
    obtain ⟨_, f⟩ := f
    rw [f] at p; cases p
theorem Sound.val_not (so : Sound x) {h : Nat} (p : isVal (x.1.name h) = true) : x.2.L.hot h = false ∧ x.2.L.shut h = false := by
  unfold AK.LSt.shut AK.LSt.hot
  cases e : look x.2.L.mk' h with
  | none => exact ⟨rfl, rfl⟩
  | some m =>
    have f := (so.lab.fits h m e).2
    cases m with
    | pair => rw [pair_sec f.2.2.2.1] at p; cases p
    | val v =>
      refine ⟨Bool.eq_false_iff.2 fun q => ?_, Bool.and_false _⟩
      obtain ⟨_, m⟩ := hot_mem q
      rcases (so.lab.lab _ m).2 with ⟨_, q⟩ | ⟨_, _, q⟩
      · cases q
      · exact q.2
    | _ => obtain ⟨_, f⟩ := f; rw [f] at p; cases p
theorem cool_new (g : Grow x y) {e : AK.Await} (m : e ∈ y.2.L.cold) : e ∈ x.2.L.cold ∨ y.2.L.hot e.x.2 = false :=
  (g.lg.cool e m).imp_right fun ⟨u, p, q⟩ => by unfold AK.LSt.hot; rw [p, g.lg.lab, Option.bind_some, q]; rfl
theorem Cool.grow (h : Cool x) (so : Sound x) (g : Grow x y) : Cool y := fun e m =>
  (cool_new g m).elim (fun o => (hot_keep g (pair_lt (so.lab.cold e o).2.1)).1.trans (h e o)) id
theorem Warm.grow (h : Warm x) (so : Sound x) (g : Grow x y) : Warm y := fun e m q r => by
  have o := (cool_new g m).resolve_right fun s => by rw [s] at q; cases q
  obtain ⟨_, p, _, _, f, _⟩ := so.lab.cold e o
  obtain ⟨v, s⟩ := Option.isSome_iff_exists.1 (h e o ((hot_keep g (pair_lt p)).1 ▸ q)
    (r.imp_right fun r u hu => (hot_keep g (f u hu).1).2 ▸ r u hu))
  unfold keyAt at s ⊢
  rw [(hot_name g (pair_lt p)).1, g.priv _ _ s]; rfl
theorem Cool.at (h : Cool x) (so : Sound x) (th : Y) (w : Wt) : WarmAt x th w := fun i ids l m u hu =>
  (so.lab.cover th i w ids l m u hu).imp_right fun ⟨e, o, _, _, q⟩ => by
    have k := so.hot_iff (so.lab.cold e o).2.1
    rw [← q]; exact k.2.2.resolve_left fun s => by have := k.1.2 s; rw [h e o] at this; cases this
/-- The awaited tag has been sent. -/
theorem For.known {e th i w ids l} {u : Id × KN K} (f : For x e (.vk th i w ids l)) (p : e.x.1 = u.1) (q : x.1.name e.x.2 = u.2)
    (s : (look x.1.priv (keyAt x e)).isSome) : x.1.Known th i w u := by
  obtain ⟨_, _, _, _, f⟩ := f
  cases f; unfold keyAt at s; rw [p, q] at s; exact .inr s
theorem For.party {e th i w ids l} (f : For x e (.vk th i w ids l)) {u} (m : u ∈ e.l) :
    isVal (x.1.name u.2) = true ∨ (isPair (x.1.name u.2) = true ∧ x.1.name u.2 ∈ l) := by
  obtain ⟨f, r, r1, r2, r3⟩ := f
  refine (f u m).2.imp_right fun p => ⟨p, ?_⟩
  obtain ⟨v, hv⟩ := (hot_zip (l := e.l.map fun y => (y.1, x.1.name y.2)) (r := r) (by rw [r1, List.length_map])).1 _ (List.mem_map_of_mem m)
  have c := r2 _ hv
  cases r3
  refine List.mem_map.2 ⟨v, (List.of_mem_zip hv).2, ?_⟩
  unfold CompN at c; dsimp only at c
  generalize x.1.name u.2 = k at c p
  cases k <;> first | (cases p; done) | (cases c; rfl)
theorem Warm.at (h : Warm x) (so : Sound x) (th : Y) : WarmAt x th (some false) := fun i ids l m u hu =>
  (so.lab.cover th i _ ids l m u hu).elim .inl fun ⟨e, o, f, p, q⟩ => by
    have k := so.hot_iff (so.lab.cold e o).2.1
    refine k.2.2.imp (fun s => f.known p q (h e o (k.1.2 s) (.inl ?_))) fun s => q ▸ s
    obtain ⟨_, _, _, _, f⟩ := f
    injection f with _ _ f; exact f.symm
theorem Sound.open_of (so : Sound x) {th i w ids l} (m : .vk th i w ids l ∈ x.1.names) (k : ∀ u ∈ ids.zip l, x.1.Known th i w u) :
    (look x.1.opened (.vk th i w ids l)).isSome := Option.isSome_iff_ne_none.2 fun q => by
  have : KN.vk th i w ids l ∈ x.1.due := List.mem_eraseDups.2 (List.mem_filter.2 ⟨m, decide_eq_true ⟨q, k⟩⟩)
  rw [so.due] at this; cases this
theorem Warm.gone (h : Warm x) (so : Sound x) (m : n ∈ x.1.names) (g : Gone x n) : (look x.1.opened n).isSome := by
  obtain ⟨th, i, w, ids, l, rfl, g⟩ := g
  refine so.open_of m fun u hu => (so.lab.cover th i w ids l m u hu).elim id fun ⟨e, o, f, p, q⟩ => f.known p q (h e o
    ((so.hot_iff (so.lab.cold e o).2.1).1.2 (q ▸ g _ (List.of_mem_zip hu).2)) (.inr fun v hv => ?_))
  exact (f.party hv).elim (fun s => (so.val_not s).2) fun s =>
    Bool.eq_false_iff.2 fun t => (g _ s.2).not_cold ((so.hot_iff s.1).2.1.1 t)
theorem Inv.gone {c cur s σ z} (I : Inv (K := K) c cur s x σ z) : ∀ n ∈ x.1.names, Gone x n → (look x.1.opened n).isSome :=
  fun _ m g => I.warm.gone I.sound m g
theorem CompN.heat {th i w} {u r : Id × KN K} (c : CompN x th i w u r) : (isVal u.2 = true ∧ isVal r.2 = true) ∨ r = u := by
  obtain ⟨j, k⟩ := u
  cases k <;> first | exact .inr c | (obtain ⟨_, _, rfl⟩ := c; exact .inl ⟨rfl, rfl⟩)
/-- A sum with a key that is cold is not gone. -/
theorem SealedAt.not_gone {P : RProc K} {th w G k j} (h : SealedAt x P th w G k) (m : j ∈ G) (c : Cold x (x.1.name (P.pk j))) :
    ¬ Gone x (x.1.name k) := fun ⟨_, _, _, _, _, e, g⟩ => by
  obtain ⟨r, r1, r2, r3⟩ := h.name
  rw [r3] at e; cases e
  obtain ⟨v, hv⟩ := (hot_zip r1).1 j m
  rcases (r2 _ hv).heat with q | q
  · rw [c.sec.1] at q; cases q.1
  · exact (g _ (List.mem_map.2 ⟨v, (List.of_mem_zip hv).2, congrArg (·.2) q⟩)).not_cold c
theorem SealedAt.gone {P : RProc K} {th w G k} (h : SealedAt x P th w G k) (c : ∀ j ∈ G, Hot x (x.1.name (P.pk j))) : Gone x (x.1.name k) := by
  obtain ⟨r, r1, r2, r3⟩ := h.name
  refine ⟨_, _, _, _, _, r3, fun n m => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 m
  obtain ⟨j, hj⟩ := (hot_zip r1).2 v hv
  rcases (r2 _ hj).heat with q | q
  · exact .ofVal q.2
  · have := c j (List.of_mem_zip hj).1
    rw [show v = _ from q]; exact this

end E2E.AR
