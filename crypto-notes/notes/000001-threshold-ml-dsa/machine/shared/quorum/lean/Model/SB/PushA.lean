import Model.SB.Cong
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {G G' : Gv K}

def Live (s : ISt K) (n : KN K) : Prop :=
  Hid s n ∧ (∀ th i w ids l, n = .vk th i w ids l → ∃ x ∈ ids.zip l, ¬ s.Known th i w x) ∧
    ∀ a c, n = .der a c → vtagCall c → look s.priv (a, c) = none
theorem Hid.live (H : Inv s g) (hc : Calm s) {n : KN K} (hn : n ∈ s.names) (h : Hid s n) : Live s n :=
  ⟨h, fun th i w ids l e => hc th i w ids l (e ▸ h.1.wait hn (e ▸ trivial)), fun a c e t =>
    Classical.byContradiction fun z => H.sent a c (e ▸ hn) t z (e ▸ h.2)⟩

theorem ent_slot {x : Ent K} (hv : ¬ isVk x.1) (h1 : ¬ runCall x.2) (h2 : ¬ seedCall x.2) (h : G' (x.1, some x.2) = G (x.1, some x.2)) :
    ent s g G' x = ent s g G x := by
  unfold ent; rw [strm_none hv, strm_none hv, hidB_plain h1 h2, hidB_plain h1 h2, h]
theorem vtag_not_run {c : KCall K} (h : vtagCall c) : ¬ runCall c ∧ ¬ seedCall c := by
  cases c <;> first | exact h.elim | exact ⟨id, id⟩
def reads (u v : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) : List (Sl K) :=
  [(u, some (.pair i j cx lo hi)), (v, some (.pair j i cx lo hi))]
theorem hv_slot {u : KN K} {i j cx lo hi} (hh : Half g u (.pair i j cx lo hi))
    (h : G' (u, some (.pair i j cx lo hi)) = G (u, some (.pair i j cx lo hi))) :
    hv s g G' u (.pair i j cx lo hi) = hv s g G u (.pair i j cx lo hi) := by
  cases u <;> first | exact hh.elim | rfl | exact congrArg (tk 64) (ent_slot (x := (_, .pair i j cx lo hi)) id id id h)
theorem hv_base (H : Inv s g) {m : Nat} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT} (h : (KN.base m, KCall.pair i j cx lo hi) ∈ g.hid) :
    hv s g G (.base m) (.pair i j cx lo hi) = (G (.base m, some (.pair i j cx lo hi))).take 64 := by
  show tk 64 (ent s g G (.base m, .pair i j cx lo hi)) = _
  rw [ent_live (priv_none H _ rfl) id h, hidB_plain (x := (.base m, .pair i j cx lo hi)) id id]; rfl
theorem half_cases {u : KN K} {c : KCall K} (h : Half g u c) : (∃ x, u = .val x ∧ x.length = 64) ∨ ∃ m, u = .base m ∧ (u, c) ∈ g.hid := by
  cases u <;> first | exact h.elim | exact .inl ⟨_, rfl, h⟩ | exact .inr ⟨_, rfl, h⟩

def KeySlot (s : ISt K) (g : Gh K) (n : KN K) (σ : Sl K) (m : Nat) : Prop :=
  σ ∈ g.sl ∧ ∀ G₁ G₂ : Gv K, (∀ τ, τ ≠ σ → G₁ τ = G₂ τ) → val s g G₁ n = val s g G₂ n → (G₁ σ).take m = (G₂ σ).take m
theorem KeySlot.hit {n : KN K} {σ : Sl K} {m : Nat} (h : KeySlot s g n σ m) (hm : m ≤ 2 ^ 25) (y : Gv K → Bytes)
    (hy : ∀ G₁ G₂ : Gv K, (∀ τ, τ ≠ σ → G₁ τ = G₂ τ) → y G₁ = y G₂) :
    P (slots g.sl) (fun G => val s g G n = y G) ≤ 1 / 2 ^ (8 * m) :=
  slots_hit' h.1 m hm _ fun G₁ G₂ e h1 h2 => h.2 G₁ G₂ e (by rw [h1, h2]; exact hy G₁ G₂ e)
theorem KeySlot.other {n u v : KN K} {i j cx lo hi} {σ : Sl K} {m : Nat} (h : KeySlot s g n σ m) (hm : m ≤ 2 ^ 25)
    (hw : WF s g (.pair u v i j cx lo hi)) (hσ : σ ∉ reads u v i j cx lo hi) :
    P (slots g.sl) (fun G => val s g G n = val s g G (.pair u v i j cx lo hi)) ≤ 1 / 2 ^ (8 * m) :=
  h.hit hm _ fun _ _ e => by
    simp only [val]
    rw [hv_slot hw.2.1 (e _ fun z => hσ (z ▸ List.mem_cons_self)),
      hv_slot hw.2.2.1 (e _ fun z => hσ (z ▸ List.mem_cons_of_mem _ List.mem_cons_self))]
theorem key_base {m : Nat} (hw : WF s g (.base m)) : KeySlot s g (.base m) (.base m, none) 32 := ⟨hw, fun _ _ _ e => e⟩
def slotOf : KN K → Sl K | .der n c => (n, some c) | n => (n, none)
theorem raw_slot {n : KN K} (h : isKey n) (G : Gv K) : raw G n = (G (slotOf n)).take 64 := by
  cases n <;> first | exact h.elim | rfl
theorem slotOf_inj {a b : KN K} (ha : isKey a) (hb : ∃ n c, b = .der n c) (e : slotOf a = slotOf b) : a = b := by
  obtain ⟨n, c, rfl⟩ := hb
  cases a <;> first | exact ha.elim | skip
  simp only [slotOf, Prod.mk.injEq, Option.some.injEq] at e; rw [e.1, e.2]
theorem key_in (H : Inv s g) {n : KN K} (hw : WF s g n) (h : isKey n) : slotOf n ∈ g.sl := by
  cases n <;> first | exact h.elim | skip
  rcases hw with w | w | w | w
  · exact (key_not_tree h w).elim
  · exact (H.hid _ w.2.2).2.1
  · exact (H.hid _ w.2.2).2.1
  · exact (key_not_vtag h w.2.1).elim
theorem root_key (H : Inv s g) {n : KN K} (h : isKey n) : isKey (s.root n).1 ∧ ((s.root n).1 = n ∨ (s.root n).1 ∈ s.names) := by
  unfold ISt.root
  cases e : look s.link n with
  | none => exact ⟨h, .inl rfl⟩
  | some x => have := H.link _ (look_mem e); exact ⟨this.2.2.2.1, .inr this.2.1⟩
theorem sval_root (H : Inv s g) {n : KN K} (h : isKey n) (e : G' (slotOf (s.root n).1) = G (slotOf (s.root n).1)) :
    sval s G' n = sval s G n := by
  have r := (root_key H h).1
  rw [sval_key (key_not_val h), sval_key (key_not_val h)]
  unfold ISt.root at e r
  cases q : look s.link n with
  | none => rw [q] at e r; simp only [raw_slot h]; exact congrArg (fun z => (look s.opened n).getD (Big.take z 64)) e
  | some x =>
    rw [q] at e r
    have e' : G' (slotOf x.1) = G (slotOf x.1) := e
    have r' : isKey x.1 := r
    simp only [raw_slot r', e']
theorem key_key (H : Inv s g) {n : KN K} (hw : WF s g n) (h : isKey n) (ho : look s.opened n = none) :
    KeySlot s g n (slotOf (s.root n).1) 64 := by
  have r := root_key H h
  refine ⟨key_in H (r.2.elim (fun e => e.symm ▸ hw) (H.wf _)) r.1, fun G₁ G₂ _ e => ?_⟩
  rw [val_key (.inr h), val_key (.inr h), sval_key (key_not_val h), sval_key (key_not_val h), ho] at e
  unfold ISt.root
  cases q : look s.link n with
  | none => rw [q] at e; simp only [Option.getD_none, raw_slot h] at e ⊢; exact e
  | some x =>
    have l := H.link _ (look_mem q)
    rw [q] at e
    simp only [Option.getD_none, Option.getD_some, raw_slot l.2.2.2.1] at e ⊢
    exact xorB_cancel (by rw [take_length, l.2.2.2.2.1.1]) (by rw [take_length, l.2.2.2.2.1.1]) e
theorem tag_live (H : Inv s g) {n : KN K} {c : KCall K} (hp : isPair n) (t : vtagCall c) (r : Read s g (n, c))
    (h : look s.priv (n, c) = none) : (n, some c) ∈ g.sl ∧ ∀ G, ent s g G (n, c) = some (G (n, some c)) :=
  have m : (n, c) ∈ g.hid := r.resolve_right fun z => z h
  ⟨(H.hid _ m).2.1, fun _ => by rw [ent_live h (pair_not_vk hp) m, hidB_vtag (x := (n, c)) t]⟩
theorem key_tag (H : Inv s g) {n : KN K} {c : KCall K} (hp : isPair n) (t : vtagCall c) (r : Read s g (n, c))
    (h : look s.priv (n, c) = none) : KeySlot s g (.der n c) (n, some c) 64 :=
  have l := tag_live H hp t r h
  ⟨l.1, fun G₁ G₂ _ e => by rwa [val_tag t, val_tag t, l.2, l.2] at e⟩
theorem sumOf_len {l : List Bytes} (h : ∀ a ∈ l, a.length = 64) : (sumOf l).length = 64 := by
  induction l with
  | nil => simp [sumOf]
  | cons a l ih =>
    show (xorB a (sumOf l)).length = 64
    rw [xorB_length, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem sum_cancel {α : Type} {x : α} (f₁ f₂ : α → Bytes) : ∀ (L : List α), x ∈ L → (L.Pairwise fun a b => a = x → b ≠ x) →
    (∀ y ∈ L, (f₁ y).length = 64 ∧ (f₂ y).length = 64) → (∀ y ∈ L, y ≠ x → f₁ y = f₂ y) →
    sumOf (L.map f₁) = sumOf (L.map f₂) → f₁ x = f₂ x
  | [], hx, _, _, _, _ => nomatch hx
  | a :: L, hx, nd, hl, h, e => by
    rw [List.pairwise_cons] at nd
    have e' : xorB (f₁ a) (sumOf (L.map f₁)) = xorB (f₂ a) (sumOf (L.map f₂)) := e
    have l1 : (sumOf (L.map f₁)).length = 64 := sumOf_len fun b hb => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb; exact (hl y (List.mem_cons_of_mem _ hy)).1
    have l2 : (sumOf (L.map f₂)).length = 64 := sumOf_len fun b hb => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb; exact (hl y (List.mem_cons_of_mem _ hy)).2
    have la := hl a List.mem_cons_self
    by_cases q : a = x
    · subst q
      rw [List.map_congr_left fun y hy => h y (List.mem_cons_of_mem _ hy) (nd.1 y hy rfl)] at e'
      exact xorB_cancel (la.1.trans l2.symm) (la.2.trans l2.symm) e'
    · rw [h a List.mem_cons_self q, xorB_comm, xorB_comm (f₂ a)] at e'
      exact sum_cancel f₁ f₂ L ((List.mem_cons.1 hx).resolve_left (Ne.symm q)) nd.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (fun y hy => h y (List.mem_cons_of_mem _ hy)) (xorB_cancel (l1.trans la.2.symm) (l2.trans la.2.symm) e')
theorem key_vk (H : Inv s g) {th i w ids l} (hw : WF s g (.vk th i w ids l)) {x : Id × KN K} (hx : x ∈ ids.zip l)
    (hk : ¬ s.Known th i w x) : KeySlot s g (.vk th i w ids l) (x.2, some (.vtag x.1 i th w)) 64 := by
  obtain ⟨p, r⟩ := (hw.2.1 x hx).resolve_left fun ⟨t, e, _⟩ => hk (.inl ⟨t, by rw [e]⟩)
  have h0 : look s.priv (x.2, .vtag x.1 i th w) = none := by
    cases e : look s.priv (x.2, .vtag x.1 i th w) with
    | none => rfl
    | some b => exact absurd (.inr (by rw [e]; rfl)) hk
  have lv := tag_live H p (c := .vtag x.1 i th w) trivial r h0
  refine ⟨lv.1, fun G₁ G₂ ag e => ?_⟩
  have := sum_cancel (ctag s g G₁ th i w) (ctag s g G₂ th i w) _ hx
    (hw.2.2.imp fun {a b} z (ea : a = x) (eb : b = x) => z (ea ▸ p) (eb ▸ p) (by rw [ea, eb]))
    (fun y hy => ⟨ctag_len (hw.2.1 y hy), ctag_len (hw.2.1 y hy)⟩) (fun y hy ne => by
      rcases hw.2.1 y hy with ⟨t, rfl, _⟩ | ⟨py, _⟩
      · rfl
      · rw [ctag_pair py, ctag_pair py, ent_slot (x := (y.2, .vtag y.1 i th w)) (pair_not_vk py) id id (ag _ fun z => ne ?_)]
        simp only [Prod.mk.injEq, Option.some.injEq, KCall.vtag.injEq] at z
        exact Prod.ext z.2.1 z.1) e
  rwa [ctag_pair p, ctag_pair p, lv.2, lv.2] at this
section pair
variable {u v : KN K} {i j : Id} {cx : Nat ⊕ Y} {lo hi : K.CT}
theorem key_left (H : Inv s g) {m : Nat} (hw : WF s g (.pair (.base m) v i j cx lo hi)) :
    KeySlot s g (.pair (.base m) v i j cx lo hi) (.base m, some (.pair i j cx lo hi)) 64 := by
  obtain ⟨hij, h1, h2, _⟩ := hw
  refine ⟨(H.hid _ h1).2.1, fun G₁ G₂ ag e => ?_⟩
  have hne : ((v, some (.pair j i cx lo hi)) : Sl K) ≠ (.base m, some (.pair i j cx lo hi)) := fun c => by
    have := congrArg Prod.snd c
    simp only [Option.some.injEq, KCall.pair.injEq] at this
    rw [this.1] at hij; exact absurd hij (Fin.lt_irrefl _)
  simp only [val] at e
  rw [hv_slot h2 (ag _ hne), hv_base H h1, hv_base H h1] at e
  exact xorB_cancel (by rw [take_length, half_len h2]) (by rw [take_length, half_len h2]) e
theorem key_right (H : Inv s g) {m : Nat} (hw : WF s g (.pair u (.base m) i j cx lo hi)) :
    KeySlot s g (.pair u (.base m) i j cx lo hi) (.base m, some (.pair j i cx lo hi)) 64 := by
  obtain ⟨hij, h1, h2, _⟩ := hw
  refine ⟨(H.hid _ h2).2.1, fun G₁ G₂ ag e => ?_⟩
  have hne : ((u, some (.pair i j cx lo hi)) : Sl K) ≠ (.base m, some (.pair j i cx lo hi)) := fun c => by
    have := congrArg Prod.snd c
    simp only [Option.some.injEq, KCall.pair.injEq] at this
    rw [this.1] at hij; exact absurd hij (Fin.lt_irrefl _)
  simp only [val] at e
  rw [hv_slot h1 (ag _ hne), hv_base H h2, hv_base H h2, xorB_comm, xorB_comm (hv s g G₂ u _)] at e
  exact xorB_cancel (by rw [take_length, half_len h1]) (by rw [take_length, half_len h1]) e
theorem key_pair (H : Inv s g) (hw : WF s g (.pair u v i j cx lo hi)) :
    ∃ w a b, KeySlot s g (.pair u v i j cx lo hi) (w, some (.pair a b cx lo hi)) 64 := by
  rcases half_cases hw.2.1 with ⟨x, rfl, _⟩ | ⟨m, rfl, _⟩
  · rcases half_cases hw.2.2.1 with ⟨y, rfl, _⟩ | ⟨m, rfl, _⟩
    · exact absurd ⟨trivial, trivial⟩ hw.2.2.2
    · exact ⟨_, _, _, key_right H hw⟩
  · exact ⟨_, _, _, key_left H hw⟩
end pair
theorem le384 {x : Rat} (h : x ≤ 1 / 2 ^ (8 * 64)) : x ≤ w384 := Rat.le_trans h (w64 ▸ w512_le)
theorem P_symm {α : Type} (d : Dist α) (x y : α → Bytes) : P d (fun a => x a = y a) ≤ P d (fun a => y a = x a) :=
  P_mono _ fun _ e => e.symm
theorem der_cases {n : KN K} {c : KCall K} (hw : WF s g (.der n c)) (ht : ¬ isTree (.der n c)) :
    isKey (.der n c) ∨ (isPair n ∧ vtagCall c ∧ Read s g (n, c)) := by
  rcases hw with w | w | w | w
  · exact (ht w).elim
  · exact .inl (Or.inr w.2.1)
  · exact .inl (Or.inl w.2.1)
  · exact .inr w

theorem val_point (H : Inv s g) {n : KN K} (hw : WF s g n) (hl : Live s n) (x : Bytes) :
    P (slots g.sl) (fun G => val s g G n = x) ≤ if isBase n then w256 else w384 := by
  cases n with
  | val v => exact (hl.1.1.1 trivial).elim
  | hedge p => exact (hl.1.1.2.1 trivial).elim
  | base m =>
    rw [if_pos (show isBase (KN.base m : KN K) from trivial), ← w32]
    exact (key_base hw).hit (by decide) (fun _ => x) fun _ _ _ => rfl
  | der n c =>
    rw [if_neg (show ¬ isBase (KN.der n c) from id)]
    rcases der_cases hw hl.1.1.2.1 with q | ⟨p, t, r⟩
    · exact le384 ((key_key H hw q hl.1.2).hit (by decide) (fun _ => x) fun _ _ _ => rfl)
    · rw [← w48]; exact (key_tag H p t r (hl.2.2 n c rfl t)).hit (by decide) (fun _ => x) fun _ _ _ => rfl
  | pair u v i j cx lo hi =>
    obtain ⟨_, _, _, h⟩ := key_pair H hw
    rw [if_neg (show ¬ isBase (KN.pair u v i j cx lo hi) from id)]; exact le384 (h.hit (by decide) (fun _ => x) fun _ _ _ => rfl)
  | vk th i w ids l =>
    obtain ⟨y, hy, hk⟩ := hl.2.1 _ _ _ _ _ rfl
    rw [if_neg (show ¬ isBase (KN.vk th i w ids l) from id), ← w48]
    exact (key_vk H hw hy hk).hit (by decide) (fun _ => x) fun _ _ _ => rfl

theorem reads_left {u v u' : KN K} {i j i' j' : Id} {cx cx' : Nat ⊕ Y} {lo hi lo' hi' : K.CT} (h : i < j) (h' : i' < j')
    (e : ((u', some (.pair i' j' cx' lo' hi')) : Sl K) ∈ reads u v i j cx lo hi) :
    u' = u ∧ i' = i ∧ j' = j ∧ cx' = cx ∧ lo' = lo ∧ hi' = hi := by
  simp only [reads, List.mem_cons, Prod.mk.injEq, Option.some.injEq, KCall.pair.injEq, List.not_mem_nil, or_false] at e
  rcases e with e | e
  · exact e
  · obtain ⟨_, rfl, rfl, _⟩ := e; exact absurd h (Fin.lt_asymm h')
theorem reads_right {u v v' : KN K} {i j i' j' : Id} {cx cx' : Nat ⊕ Y} {lo hi lo' hi' : K.CT} (h : i < j) (h' : i' < j')
    (e : ((v', some (.pair j' i' cx' lo' hi')) : Sl K) ∈ reads u v i j cx lo hi) :
    v' = v ∧ i' = i ∧ j' = j ∧ cx' = cx ∧ lo' = lo ∧ hi' = hi := by
  simp only [reads, List.mem_cons, Prod.mk.injEq, Option.some.injEq, KCall.pair.injEq, List.not_mem_nil, or_false] at e
  rcases e with e | e
  · obtain ⟨_, rfl, rfl, _⟩ := e; exact absurd h (Fin.lt_asymm h')
  · exact ⟨e.1, e.2.2.1, e.2.1, e.2.2.2⟩

theorem pair_coll (H : Inv s g) {u v u' v' : KN K} {i j i' j' : Id} {cx cx' : Nat ⊕ Y} {lo hi lo' hi' : K.CT}
    (hw : WF s g (.pair u v i j cx lo hi)) (hw' : WF s g (.pair u' v' i' j' cx' lo' hi'))
    (hne : KN.pair u v i j cx lo hi ≠ .pair u' v' i' j' cx' lo' hi') :
    P (slots g.sl) (fun G => val s g G (.pair u v i j cx lo hi) = val s g G (.pair u' v' i' j' cx' lo' hi')) ≤ 1 / 2 ^ (8 * 64) := by
  have zero : (∀ G, val s g G (.pair u v i j cx lo hi) ≠ val s g G (.pair u' v' i' j' cx' lo' hi')) →
      P (slots g.sl) (fun G => val s g G (.pair u v i j cx lo hi) = val s g G (.pair u' v' i' j' cx' lo' hi')) ≤ 1 / 2 ^ (8 * 64) :=
    fun h => by rw [P_false _ h]; exact w_nonneg _
  rcases half_cases hw'.2.1 with ⟨x', rfl, hx'⟩ | ⟨m', rfl, _⟩
  · rcases half_cases hw'.2.2.1 with ⟨y', rfl, _⟩ | ⟨m', rfl, _⟩
    · exact absurd ⟨trivial, trivial⟩ hw'.2.2.2
    · by_cases r : ((.base m', some (.pair j' i' cx' lo' hi')) : Sl K) ∈ reads u v i j cx lo hi
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := reads_right hw.1 hw'.1 r
        rcases half_cases hw.2.1 with ⟨x, rfl, hx⟩ | ⟨m, rfl, _⟩
        · refine zero fun G e => hne ?_
          simp only [val] at e
          have l := half_len (s := s) (G := G) hw.2.2.1
          have : x = x' := xorB_cancel (hx.trans l.symm) (hx'.trans l.symm) e
          rw [this]
        · refine (key_left H hw).other (by decide) hw' fun r' => ?_
          cases (reads_left hw.1 hw.1 r').1
      · exact Rat.le_trans (P_symm _ _ _) ((key_right H hw').other (by decide) hw r)
  · by_cases r : ((.base m', some (.pair i' j' cx' lo' hi')) : Sl K) ∈ reads u v i j cx lo hi
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := reads_left hw.1 hw'.1 r
      have hv' : v ≠ v' := fun e => hne (by rw [e])
      rcases half_cases hw'.2.2.1 with ⟨y', rfl, hy'⟩ | ⟨n', rfl, _⟩
      · rcases half_cases hw.2.2.1 with ⟨y, rfl, hy⟩ | ⟨n, rfl, _⟩
        · refine zero fun G e => hv' ?_
          simp only [val] at e
          have l := half_len (s := s) (G := G) hw.2.1
          rw [xorB_comm, xorB_comm (hv s g G (.base m') _)] at e
          have : y = y' := xorB_cancel (hy.trans l.symm) (hy'.trans l.symm) e
          rw [this]
        · refine (key_right H hw).other (by decide) hw' fun r' => ?_
          cases (reads_right hw.1 hw.1 r').1
      · refine Rat.le_trans (P_symm _ _ _) ((key_right H hw').other (by decide) hw fun r' => ?_)
        exact hv' (reads_right hw.1 hw.1 r').1.symm
    · exact Rat.le_trans (P_symm _ _ _) ((key_left H hw').other (by decide) hw r)

theorem opens_ne_pair (n : KN K) : n.opens ≠ some .pair := by
  intro e
  cases n with
  | der a c => cases c <;> cases e
  | _ => cases e
theorem val_coll (H : Inv s g) {n n₀ : KN K} (hw : WF s g n) (hl : Live s n) (hn : n ∉ s.names) (h₀ : n₀ ∈ s.names) (t₀ : ¬ isTree n₀)
    (hk : kls n ≠ none) (e : kls n₀ = kls n) : P (slots g.sl) (fun G => val s g G n₀ = val s g G n) ≤ w384 := by
  have w₀ := H.wf n₀ h₀
  have ne : n₀ ≠ n := fun z => hn (z ▸ h₀)
  cases n with
  | val v => exact (hk rfl).elim
  | hedge p => exact (hk rfl).elim
  | base m => exact (hk rfl).elim
  | vk => exact (hk rfl).elim
  | pair u' v' i' j' cx' lo' hi' =>
    cases n₀ with
    | pair u v i j cx lo hi => exact le384 (pair_coll H w₀ hw ne)
    | der a c => exact absurd e (opens_ne_pair _)
    | _ => cases e
  | der a c =>
    cases n₀ with
    | pair => exact absurd e.symm (opens_ne_pair _)
    | der a₀ c₀ =>
      have ind : ∀ G₁ G₂ : Gv K, (∀ τ, τ ≠ (a, some c) → G₁ τ = G₂ τ) → val s g G₁ (.der a₀ c₀) = val s g G₂ (.der a₀ c₀) :=
        fun G₁ G₂ ag => by
          rcases der_cases w₀ t₀ with q | ⟨p, t, _⟩
          · have r := root_key H q
            rw [val_key (.inr q), val_key (.inr q)]
            refine sval_root H q (ag _ fun z => ?_)
            have z' := slotOf_inj (b := .der a c) r.1 ⟨_, _, rfl⟩ z
            exact r.2.elim (fun y => ne (y.symm.trans z')) fun y => hn (z' ▸ y)
          · rw [val_tag t, val_tag t, ent_slot (x := (a₀, c₀)) (pair_not_vk p) (vtag_not_run t).1 (vtag_not_run t).2 (ag _ fun z => ne ?_)]
            simp only [Prod.mk.injEq, Option.some.injEq] at z; rw [z.1, z.2]
      refine Rat.le_trans (P_symm _ _ _) ?_
      rcases der_cases hw hl.1.1.2.1 with q | ⟨p, t, r⟩
      · have ks := key_key H hw q hl.1.2
        have : s.root (.der a c) = (.der a c, zeros64) := by
          unfold ISt.root; rw [look_none fun z m => hn (H.link _ m).1]; rfl
        rw [this] at ks
        exact le384 (ks.hit (by decide) _ ind)
      · rw [← w48]; exact (key_tag H p t r (hl.2.2 a c rfl t)).hit (by decide) _ ind
    | _ => exact (hk e.symm).elim

def Meets (s : ISt K) (g : Gh K) (n : KN K) (G : Gv K) : Prop :=
  (∃ n₀ ∈ s.names, ¬ isTree n₀ ∧ kls n ≠ none ∧ kls n₀ = kls n ∧ val s g G n₀ = val s g G n) ∨
    ∃ e ∈ s.ro, ∃ c, e.1 = .key (val s g G n) c
theorem cost_new (H : Inv s g) {n : KN K} (hw : WF s g n) (hl : Live s n) (hb : ¬ isBase n) (hn : n ∉ s.names) :
    P (slots g.sl) (Meets s g n) ≤ (s.names.length + s.ro.length) * w384 := by
  have h1 := P_exists (slots g.sl) s.names
    (fun n₀ G => ¬ isTree n₀ ∧ kls n ≠ none ∧ kls n₀ = kls n ∧ val s g G n₀ = val s g G n) (w := w384) fun n₀ h => by
      by_cases c : ¬ isTree n₀ ∧ kls n ≠ none ∧ kls n₀ = kls n
      · exact Rat.le_trans (P_mono _ fun _ h => h.2.2.2) (val_coll H hw hl hn h c.1 c.2.1 c.2.2)
      · rw [P_false _ fun _ h => c ⟨h.1, h.2.1, h.2.2.1⟩]; exact w384_nn
  have h2 := P_exists (slots g.sl) s.ro (fun e G => ∃ c, e.1 = .key (val s g G n) c) (w := w384) fun e _ => by
    cases q : e.1 with
    | pub c => rw [P_false _ fun _ ⟨_, z⟩ => by cases z]; exact w384_nn
    | key v c =>
      have := val_point H hw hl v
      rw [if_neg hb] at this
      exact Rat.le_trans (P_mono _ fun _ ⟨_, z⟩ => (Call.key.inj z).1.symm) this
  have h3 := P_or (slots g.sl)
    (fun G => ∃ n₀ ∈ s.names, ¬ isTree n₀ ∧ kls n ≠ none ∧ kls n₀ = kls n ∧ val s g G n₀ = val s g G n)
    (fun G => ∃ e ∈ s.ro, ∃ c, e.1 = .key (val s g G n) c)
  rw [Rat.add_mul]
  exact Rat.le_trans h3 (Rat.le_trans (Rat.add_le_add_right.2 h1) (Rat.add_le_add_left.2 h2))

end E2E.SB
