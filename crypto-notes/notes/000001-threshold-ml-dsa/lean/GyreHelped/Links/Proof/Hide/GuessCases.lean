import GyreHelped.Links.Proof.Hide.GuessStep
/-! # How two reads can part -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Function Common Common.Channels Net
variable [Slots] {N : Net} {κ : Capsule Key} (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))
  (τ : N.R → Option (Fin Slots.n)) (ρ : Ix N → Key) (k : GK N → Key)

/-- The hidden key of a MAC of step 2, in a run that started. -/
def linkKeyAt (r : N.R) (a b : N.P) (n : Option (κ.CT × κ.CT)) : GK N := (τ r).elim (shared r false a b) fun σ => linkKey z r σ a b n
/-- The real input of a well-formed read. -/
def Read.canon : Read N κ → Raw N κ
  | .pub x _ => x
  | .key e m t | .gk e m t _ => ordered e.2.1 e.1 e.2.2.1 e.2.2.2 (m.eval ρ 0) (t.eval ρ 0)
  | .link _ r a b n e e' c => .link (k (linkKeyAt z τ r a b n)) r a b e e' c
  | .use _ r a b y => .use (pairVal ρ k r (!N.lasting (.inl y)) a b) a b y
  | .tag _ r a b y => .tag (pairVal ρ k r (!N.lasting (.inr y)) a b) a b y
  | .nonce K a s _ w => .nonce (K.eval ρ 0) a s w
def Read.hidden : Read N κ → Prop | .pub .. => False | _ => True
/-- A hidden read has the input `x`. -/
def Guess (l : Log₃ N κ) (x : Raw N κ) : Prop := ∃ y ∈ l, y.1.hidden ∧ y.1.canon z τ ρ k = x
/-- The receiver of a link took another secret, which equals the link's. -/
def Meets (l : Log₃ N κ) (x : (N.Link Slots.n)) : Prop := ∃ r, τ r = some x.1.1 ∧ ∃ y ∈ l, ∃ m t h,
  y.1 = .gk (r, x.1.2.1, x.1.2.2.2, x.1.2.2.1) m t h ∧
  t ≠ secSym z x ∧ t.eval ρ 0 = (secSym z x).eval ρ 0
/-- Two hidden keys of a pair are equal. -/
def Equal (x : (N.Link Slots.n)) : Prop := ∃ r, τ r = some x.1.1 ∧
  k (if x.1.2.1 then ((r, false, x.1.2.2.2, x.1.2.2.1), true) else shared r false x.1.2.2.1 x.1.2.2.2) =
    k ((r, false, x.1.2.2.1, x.1.2.2.2), true)
variable {z τ ρ k}
theorem owner_some {K c x} (h : Kem.owner N.host (ct z) K c = some x) : N.host x = K ∧ ct z x = c := by
  simpa using List.find?_some h
theorem owner_self (x : (N.Link Slots.n)) : ∃ y, Kem.owner N.host (ct z) (N.host x) (ct z x) = some y :=
  Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, by simp, by simp⟩)
theorem openSym_eval (K c v) : (openSym z K c).eval ρ v = (openSym z K c).eval ρ 0 := by
  unfold openSym; cases Kem.owner N.host (ct z) K c <;> rfl
theorem openSym_link (x : (N.Link Slots.n)) : openSym z (N.host x) (ct z x) = secSym z x := by
  obtain ⟨y, hy⟩ := owner_self (z := z) x
  simp [openSym, secSym, hy]
theorem openSym_eq {x : (N.Link Slots.n)} {K c} (h : openSym z K c = secSym z x) : c = ct z x := by
  obtain ⟨y, hy⟩ := owner_self (z := z) x
  unfold openSym secSym at h
  rw [hy] at h
  cases e : Kem.owner N.host (ct z) K c with
  | none => rw [e] at h; cases h
  | some w => rw [e] at h; cases h; exact (owner_some e).2.symm.trans (owner_some hy).2
theorem raw_canon {used l} {a : Read N κ} {h : Hd N} (g : Good z τ used l (a, h)) : a.raw ρ (h.keys k) = a.canon z τ ρ k := by
  cases a <;> simp only [Good] at g
  · rfl
  · obtain ⟨-, -, ⟨v, rfl⟩, x, rfl⟩ := g; rfl
  · obtain ⟨σ, -, x, c, -, rfl, rfl, -⟩ := g
    simp only [Read.raw, Read.canon]; rw [openSym_eval]; rfl
  · obtain ⟨-, -, -, σ, hσ, g, -⟩ := g
    simp only [Read.raw, Read.canon, g, linkKeyAt, hσ, Option.elim]
  · simp only [Read.raw, Read.canon, g.2.2.2]
  · simp only [Read.raw, Read.canon, g.2.2.2]
  · obtain ⟨r, rfl, -⟩ := g; rfl
theorem minmax {a b c d : N.P} (h1 : min a b = min c d) (h2 : max a b = max c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] at h1 h2 <;> simp [h1, h2]
theorem ordered_swap {f r} {a b : N.P} (ne : a ≠ b) (m t : Key) : (ordered f r a b m t : Raw N κ) = ordered f r b a t m := by
  rcases lt_or_gt_of_ne ne with h | h <;> simp [ordered, h, h.le, not_lt_of_gt h]
theorem ordered_inj {f r f' r'} {a b a' b' : N.P} {m t m' t' : Key} (ne : a ≠ b)
    (h : (ordered f r a b m t : Raw N κ) = ordered f' r' a' b' m' t') :
    f = f' ∧ r = r' ∧ (a = a' ∧ b = b' ∧ m = m' ∧ t = t' ∨ a = b' ∧ b = a' ∧ m = t' ∧ t = m') := by
  have h0 := h
  simp only [ordered, Raw.pair.injEq] at h
  obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := h
  refine ⟨rfl, rfl, (minmax h1 h2).imp (fun ⟨e1, e2⟩ => ?_) fun ⟨e1, e2⟩ => ?_⟩ <;> subst e1 e2 <;>
    rcases lt_or_gt_of_ne ne with h | h <;> simp_all [not_lt_of_gt h]
theorem gk_facts {used l} {r f} {a p : N.P} {m t g} {h : Hd N} (G : Good z τ used l (.gk (r, f, a, p) m t g, h)) :
    ∃ (ha : a ∈ N.honest) (hp : p ∈ N.honest) (ne : a ≠ p), ∃ σ, τ r = some σ ∧ m = secSym z ⟨(σ, f, a, p), ha, hp, ne⟩ ∧
      ∃ c, t = openSym z (N.pair σ f a) c ∧
      g = if ct z ⟨(σ, f, p, a), hp, ha, ne.symm⟩ = c then shared r f a p else ((r, f, a, p), true) := by
  obtain ⟨σ, hσ, x, c, hx, rfl, rfl, rfl⟩ := G
  obtain ⟨x, ha, hp, ne⟩ := x
  cases link_eq hx
  refine ⟨ha, hp, ne, σ, hσ, rfl, c, rfl, ?_⟩
  dsimp only at ha hp ne
  rw [handle, link_some hp ha ne.symm]
  exact if_congr (by simp) rfl rfl
variable {s : SBook N κ} {u : Marks N κ}
/-- Reads at one place have one input. -/
theorem same_place (h : Inv z s u) {x y} (hx : x ∈ u.2) (hy : y ∈ u.2) (e : x.1.tgt = y.1.tgt) : x.1.canon z s.τ ρ k = y.1.canon z s.τ ρ k := by
  have gx := h.good x hx; have gy := h.good y hy; have un := h.uniq x hx y hy
  obtain ⟨a, ha⟩ := x; obtain ⟨b, hb⟩ := y
  cases a <;> cases b <;> simp only [Read.tgt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Hidden.key.injEq, Hidden.link.injEq,
    Hidden.use.injEq, Hidden.tag.injEq, Hidden.nonce.injEq] at e
  · exact e
  · rename_i e₁ _ _ e₂ _ _
    have : e₁ = e₂ := Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext e.2.2.1 e.2.2.2))
    subst this; cases un _ rfl rfl; rfl
  · rename_i e₁ m t g e₂ m' t' g'
    obtain ⟨r, f, a, p⟩ := e₁; obtain ⟨r', f', a', p'⟩ := e₂
    by_cases c : (r, f, a, p) = (r', f', a', p')
    · cases c; cases un _ rfl rfl; rfl
    obtain ⟨ha, hp, ne, σ, hσ, rfl, c₁, rfl, h1⟩ := gk_facts gx
    obtain ⟨ha', hp', ne', σ', hσ', rfl, c₂, rfl, h2⟩ := gk_facts gy
    rw [h1, h2] at e
    split_ifs at e with d1 d2 d2
    · simp only [shared, Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl, e1, e2⟩ := e
      cases hσ.symm.trans hσ'
      rcases minmax e1 e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (c rfl).elim
      · subst d1 d2
        have q1 := openSym_link (z := z) ⟨(σ, f, p, a), hp, ha, ne.symm⟩
        have q2 := openSym_link (z := z) ⟨(σ, f, a, p), ha, hp, ne⟩
        simp only [Read.canon]
        rw [ordered_swap ne]
        exact congrArg₂ _ (congrArg _ q1) (congrArg _ q2.symm)
    · simp [shared] at e
    · simp [shared] at e
    · exact (c (congrArg Prod.fst e)).elim
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨rfl, rfl⟩ := e; cases un _ rfl rfl; rfl
theorem foreign_not {x : Raw N κ} (f : Foreign x) {y : Read N κ × Hd N} (gy : Good z s.τ s.1.used s.2 y) (hid : y.1.hidden)
    (e : x = y.1.canon z s.τ ρ k) : ∃ e m t, y.1 = .key e m t := by
  obtain ⟨b, hb⟩ := y
  subst e
  cases b
  · exact hid.elim
  · exact ⟨_, _, _, rfl⟩
  · rename_i e m t g
    obtain ⟨r, f', a, p⟩ := e
    obtain ⟨ha, hp, -⟩ := gk_facts gy
    rcases le_total a p with h | h <;> simp [Read.canon, Foreign, h, ha, hp] at f
  · exact (f.elim (· gy.1) (· gy.2.1)).elim
  · exact (f.elim (· gy.1) (· gy.2.1)).elim
  · exact (f.elim (· gy.1) (· gy.2.1)).elim
  · exact f.elim
theorem seeds_eq {l : List (N.R × N.P × Key)} (h : ¬ Repeats l) {n n' : ℕ} {r r' a s} (e : l.reverse[n]? = some (r, a, s))
    (e' : l.reverse[n']? = some (r', a, s)) : n = n' ∧ r = r' := by
  have nd : ((l.reverse).map (·.2)).Nodup := by rw [List.map_reverse, List.nodup_reverse]; exact not_not.1 h
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 e'
  have : n = n' := (List.Nodup.getElem_inj_iff nd (hi := by simpa using h1) (hj := by simpa using h2)).1 (by
    simp only [List.getElem_map, e1, e2])
  subst this
  exact ⟨rfl, congrArg Prod.fst (e1.symm.trans e2)⟩
theorem used_eq (hc : ¬ s.1.Clash) {r r' a b y} (e : (r, a, b, y) ∈ s.1.used) (e' : (r', a, b, y) ∈ s.1.used) : r = r' := by
  by_contra c; exact hc ⟨_, e, _, e', rfl, c⟩
theorem pub_hidden (h : Inv z s u) {x b hd y} (hx : (Read.pub x b, hd) ∈ u.2) (hy : y ∈ u.2) (hid : y.1.hidden)
    (e : x = y.1.canon z s.τ ρ k) : b = true ∧ Guess z s.τ ρ k u.2 x := by
  refine ⟨by_contra fun nb => ?_, y, hy, hid, e.symm⟩
  obtain rfl : b = false := by simpa using nb
  obtain ⟨⟨r, f, a, p⟩, m, t, ey⟩ := foreign_not ((h.good _ hx).resolve_left nb) (h.good y hy) hid e
  have gy := h.good y hy
  have un := h.uniq y hy _ hx (.inl ((r, f, a, p), false))
  obtain ⟨y, hd'⟩ := y
  dsimp only at ey; subst ey e
  have ha : a ∈ N.honest := gy.1
  have hp : p ∉ N.honest := gy.2.1
  have := un rfl (by rcases le_total a p with c | c <;> simp [Read.canon, Read.endOf, c, ha, hp])
  cases this
theorem link_keys (h : Inv z s u) {K K' r σ a b n n' e e' c hd hd'} (hσ : s.τ r = some σ) (hx : (Read.link K r a b n e e' c, hd) ∈ u.2)
    (hy : (Read.link K' r a b n' e e' c, hd') ∈ u.2) (hK : K = .endKey (r, false, a, b) ∧ n.map (·.1) = lct z σ false a b)
    (hK' : K' = .endKey (r, false, b, a) ∧ n'.map (·.2) = lct z σ false b a)
    (eq : k (linkKey z r σ a b n) = k (linkKey z r σ a b n')) : n = n' ∨ ∃ x, Equal s.τ k x := by
  obtain ⟨ha, hb, ne, -⟩ := h.good _ hx
  unfold linkKey at eq
  rw [if_pos hK.2, if_pos hK'.2] at eq
  split_ifs at eq with d1 d2 d2
  · left
    have e1 := hK.2.trans d2.symm; have e2 := d1.trans hK'.2.symm
    rw [lct, link_some ha hb ne] at d2
    cases n <;> cases n' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e1 e2 d2
    exact congrArg some (Prod.ext e1 e2)
  · exact .inr ⟨⟨(σ, false, b, a), hb, ha, ne.symm⟩, r, hσ, by rw [shared_comm]; exact eq⟩
  · exact .inr ⟨⟨(σ, false, a, b), ha, hb, ne⟩, r, hσ, eq.symm⟩
  · exact .inr ⟨⟨(σ, true, a, b), ha, hb, ne⟩, r, hσ, eq.symm⟩
/-- Reads with one input have one place, but for a guess or a coincidence. -/
theorem same_input (h : Inv z s u) (hc : ¬ s.1.Clash) (hr : ¬ Repeats s.2) {x y} (hx : x ∈ u.2) (hy : y ∈ u.2)
    (e : x.1.canon z s.τ ρ k = y.1.canon z s.τ ρ k) : x.1.tgt = y.1.tgt ∨ (∃ w hd, (Read.pub w true, hd) ∈ u.2 ∧ Guess z s.τ ρ k u.2 w) ∨
      (∃ x, Meets z s.τ ρ u.2 x) ∨ ∃ x, Equal s.τ k x := by
  have gx := h.good x hx; have gy := h.good y hy; have un := h.uniq x hx y hy
  obtain ⟨a, ha⟩ := x; obtain ⟨b, hb⟩ := y
  by_cases pa : a.hidden
  swap
  · cases a <;> try exact (pa trivial).elim
    by_cases pb : b.hidden
    · obtain ⟨rfl, g⟩ := pub_hidden h hx hy pb e; exact .inr (.inl ⟨_, _, hx, g⟩)
    · cases b <;> try exact (pb trivial).elim
      exact .inl (congrArg (fun x => Sum.inl (Sum.inl x)) e)
  by_cases pb : b.hidden
  swap
  · cases b <;> try exact (pb trivial).elim
    obtain ⟨rfl, g⟩ := pub_hidden h hy hx pa e.symm; exact .inr (.inl ⟨_, _, hy, g⟩)
  cases a <;> (try exact pa.elim) <;> cases b <;> (try exact pb.elim) <;> (try (simp only [Read.canon, ordered, reduceCtorEq] at e; done))
  · rename_i e₁ _ _ e₂ _ _
    obtain ⟨r, f, a, p⟩ := e₁; obtain ⟨r', f', a', p'⟩ := e₂
    have ne : a ≠ p := fun c => gx.2.1 (c ▸ gx.1)
    obtain ⟨rfl, rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := ordered_inj ne e
    · exact .inl rfl
    · exact (gy.2.1 gx.1).elim
  · rename_i e₁ _ _ e₂ _ _ _
    obtain ⟨r, f, a, p⟩ := e₁; obtain ⟨r', f', a', p'⟩ := e₂
    have ne : a ≠ p := fun c => gx.2.1 (c ▸ gx.1)
    obtain ⟨ha', hp', -⟩ := gk_facts gy
    obtain ⟨rfl, rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := ordered_inj ne e
    exacts [(gx.2.1 hp').elim, (gx.2.1 ha').elim]
  · rename_i e₁ _ _ _ e₂ _ _
    obtain ⟨r, f, a, p⟩ := e₁; obtain ⟨r', f', a', p'⟩ := e₂
    obtain ⟨ha', hp', ne, -⟩ := gk_facts gx
    obtain ⟨rfl, rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := ordered_inj ne e
    exacts [(gy.2.1 hp').elim, (gy.2.1 ha').elim]
  · rename_i e₁ m t g e₂ m' t' g'
    obtain ⟨r, f, a, p⟩ := e₁; obtain ⟨r', f', a', p'⟩ := e₂
    obtain ⟨ha₁, hp₁, ne, σ, hσ, h1, c₁, h2, h3⟩ := gk_facts gx
    obtain ⟨ha₂, hp₂, ne', σ', hσ', h4, c₂, h5, h6⟩ := gk_facts gy
    obtain ⟨rfl, rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, e1, e2⟩⟩ := ordered_inj ne e
    · cases un _ rfl rfl; exact .inl rfl
    cases hσ.symm.trans hσ'
    by_cases d1 : t' = m
    swap; · exact .inr (.inr (.inl ⟨⟨(σ, f, a, p), ha₁, hp₁, ne⟩, r, hσ, _, hy, _, _, _, rfl, h1 ▸ d1, h1 ▸ e1.symm⟩))
    by_cases d2 : t = m'
    swap; · exact .inr (.inr (.inl ⟨⟨(σ, f, p, a), hp₁, ha₁, ne.symm⟩, r, hσ, _, hx, _, _, _, rfl, h4 ▸ d2, h4 ▸ e2⟩))
    left
    rw [h3, h6, if_pos (openSym_eq (h2.symm.trans (d2.trans h4))).symm, if_pos (openSym_eq (h5.symm.trans (d1.trans h1))).symm,
      shared_comm]
  · simp only [Read.canon, Raw.link.injEq] at e
    obtain ⟨e, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    rename_i n _ _ _ _ n'
    have key : n = n' ∨ ∃ x, Equal s.τ k x := by
      obtain ⟨-, -, -, σ, hσ, -, gx⟩ := gx; obtain ⟨-, -, -, σ', hσ', -, gy⟩ := gy
      cases hσ.symm.trans hσ'
      simp only [linkKeyAt, hσ, Option.elim] at e
      rcases gx with d | d <;> rcases gy with d' | d'
      · obtain ⟨rfl, -⟩ := d; obtain ⟨rfl, -⟩ := d'; exact .inl (Sum.inr.inj (un _ rfl rfl))
      · exact link_keys h hσ hx hy d d' e
      · exact (link_keys h hσ hy hx d' d e.symm).imp Eq.symm id
      · obtain ⟨rfl, -⟩ := d; obtain ⟨rfl, -⟩ := d'; exact .inl (Sum.inr.inj (un _ rfl rfl))
    exact key.elim (fun c => .inl (by rw [c])) fun c => .inr (.inr (.inr c))
  · simp only [Read.canon, Raw.use.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    cases used_eq hc gx.2.2.1 gy.2.2.1; exact .inl rfl
  · simp only [Read.canon, Raw.tag.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    cases used_eq hc gx.2.2.1 gy.2.2.1; exact .inl rfl
  · simp only [Read.canon, Raw.nonce.injEq] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    obtain ⟨r, -, e1⟩ := gx; obtain ⟨r', -, e2⟩ := gy
    cases (seeds_eq hr e1 e2).1; exact .inl rfl
theorem parts_cases (h : Inv z s u) (hc : ¬ s.1.Clash) (hr : ¬ Repeats s.2) (hp : Parts ρ (u.2.fill k)) :
    (∃ w hd, (Read.pub w true, hd) ∈ u.2 ∧ Guess z s.τ ρ k u.2 w) ∨ (∃ x, Meets z s.τ ρ u.2 x) ∨ ∃ x, Equal s.τ k x := by
  obtain ⟨_, ma, _, mb, n⟩ := hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ma
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mb
  dsimp only at n
  rw [raw_canon (h.good x hx), raw_canon (h.good y hy)] at n
  by_contra c
  exact n ⟨fun e => (same_input h hc hr hx hy e).resolve_right c, same_place h hx hy⟩
end GyreHelped.Links.Hide
