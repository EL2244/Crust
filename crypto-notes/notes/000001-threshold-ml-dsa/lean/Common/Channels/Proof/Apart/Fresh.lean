import Common.Channels.Proof.Apart.Stops
/-! # The pads and tags of a cut side are fresh values -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {τ : Types} [LinearOrder τ.Id] {β Q σ : Type} {R : Q → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  (g : (z : Fix Γ) → z.Ans) {i : τ.Id} {cut : Cut Γ} (H : (x : Q) → σ → PMF (R x × σ))

theorem cp_of_map {α γ : Type} {p : PMF α} {q : PMF β} {φ : α → γ} {ψ : β → γ} {P : α → Prop} (e : p.map φ = q.map ψ)
    (h : ∀ a ∈ p.support, P a) : Cp (fun a b => φ a = ψ b ∧ P a) p q := Cp.left (Coupled.of_eq e).of_map h
theorem not_alone (a j) : ¬ Alone (Γ := Γ) bad ⊥ i a j := fun h => h.2
/-- The table has new entries only for party `i`, under the label `l` and the view `v`. -/
def Framed (i : τ.Id) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (T T' : Points Γ) : Prop :=
  ∀ y, T' y = T y ∨ y.1 = some i ∧ y.2.2.1 = l ∧ y.2.2.2.2.2 = v
theorem framed (al) (x : τ.Id → Γ.Input) {l v} (hx : ∀ j, (x j).1 = l ∧ (x j).2.2.2 = v) (u L T) :
    ∀ r ∈ (reads al (fun j => ((some i, Γ.handle i j (x j), x j) : Point Γ)) u L T).support, Framed i l v T r.2 := fun r hr y =>
  (Classical.em (∃ j, y = (some i, Γ.handle i j (x j), x j))).elim (fun ⟨j, e⟩ => .inr (e ▸ ⟨rfl, hx j⟩))
    fun n => .inl (reads_frame _ _ r hr y fun j _ e => n ⟨j, e⟩)
section
variable {M : Type} [AddCommGroup M] [Fintype M] (hi : ¬ bad i) (read : Γ.Stream → M) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View)
variable (bad i) in
/-- The zero-share of a party that is not cut. -/
def share (k : Γ.Net) : M := let L := (v.1.2.erase i).sort (· ≤ ·)
  (L.zipWith (fun j y => if i < j then read y else -read y) (L.map fun j => val bad g k i j (l, min i j, max i j, v))).sum
include hi
omit [Fintype M] in
theorem share_plain (h : ¬ Lonely bad cut i v.1) (z : Γ.Net × Points Γ) :
    lawWith (prims bad g cut (some i)) (zeroShare i read l v v.1.2) z = .pure (share bad g i read l v z.1, z) := by
  rw [zeroShare, lawWith_map, law_streams g hi _ (fun j => (l, min i j, max i j, v)) v.1 fun _ => rfl,
    reads_none _ fun j hj q => h ⟨j, (mem_sort _).1 hj, q⟩, PMF.pure_map, PMF.pure_map]; rfl
theorem share_fresh (hr : (unif Γ.Stream).map read = unif M) (h : Lonely bad cut i v.1) (z : Γ.Net × Points Γ)
    (new : ∀ k a b, z.2 (some i, k, l, a, b, v) = none) (c c' : M) :
    Cp (fun r b => c + r.1 = b + c' ∧ r.2.1 = z.1 ∧ Framed i l v z.2 r.2.2) (lawWith (prims bad g cut (some i)) (zeroShare i read l v v.1.2) z) (unif M) := by
  rw [zeroShare, lawWith_map, law_streams g hi _ (fun j => (l, min i j, max i j, v)) v.1 fun _ => rfl, PMF.map_comp, ← PMF.map_id (unif M)]
  have fr := framed (i := i) (Alone bad cut i v.1) (fun j => (l, min i j, max i j, v)) (fun _ => ⟨rfl, rfl⟩)
    (fun j => val bad g z.1 i j (l, min i j, max i j, v)) ((v.1.2.erase i).sort (· ≤ ·)) z.2
  have key := fun e => cp_of_map (q := unif M) (ψ := (· + c')) (φ := fun r : List Γ.Stream × Points Γ => c + (((v.1.2.erase i).sort (· ≤ ·)).zipWith
    (fun j y => if i < j then read y else -read y) r.1).sum) e fr
  refine Coupled.map ((key ?_).imp fun _ _ q => ⟨q.1, rfl, q.2⟩)
  obtain ⟨j, hj, al⟩ := h
  rw [show (unif M).map (· + c') = unif M from unif_map_equiv (Equiv.addRight c'), ← fresh_sum (f := fun j y => if i < j then read y else -read y)
    (fun j => ?_) c ⟨j, (mem_sort (· ≤ ·)).2 hj, al⟩, ← reads_fresh ?_ z.2 (sort_nodup ..) fun _ _ _ => new .., PMF.map_comp]
  · rfl
  · intro a b e
    have e₁ : min i a = min i b := congrArg (·.2.2.2.1) e
    have e₂ : max i a = max i b := congrArg (·.2.2.2.2.1) e
    rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
  · split_ifs
    exacts [hr, (PMF.map_comp read _ Neg.neg).symm.trans (hr ▸ unif_map_equiv (Equiv.neg M))]
end
variable (hi : ¬ bad i) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (T : Finset τ.Id)
variable (bad i) in
def plainTags (k : Γ.Net) : List Γ.Tag := ((T.erase i).sort (· ≤ ·)).map ((·.2.2) ∘ fun j => val bad g k i j (l, i, j, v))
include hi
theorem law_tags (z : Γ.Net × Points Γ) : lawWith (prims bad g cut (some i)) (tagsTo i l v T) z =
    (reads (Alone bad cut i v.1) (fun j => (some i, Γ.handle i j (l, i, j, v), l, i, j, v)) (fun j => val bad g z.1 i j (l, i, j, v))
      ((T.erase i).sort (· ≤ ·)) z.2).map fun r => (((T.erase i).sort (· ≤ ·)).zipWith (fun _ y => y.2.2) r.1, z.1, r.2) :=
  law_streams g hi (fun _ y => y.2.2) (fun j => (l, i, j, v)) v.1 (fun _ => rfl) _ z
theorem tags_plain (z : Γ.Net × Points Γ) : lawWith (prims bad g ⊥ (some i)) (tagsTo i l v T) z = .pure (plainTags bad g i l v T z.1, z) := by
  rw [law_tags g hi, reads_none _ fun j _ => not_alone _ j, PMF.pure_map, List.zipWith_map_right, List.zipWith_self]; rfl
theorem tags_fresh (z : Γ.Net × Points Γ) (new : ∀ k b, z.2 (some i, k, l, i, b, v) = none) (u : σ) :
    Cp (fun r r' => r' = (r.1, u) ∧ r.2.1 = z.1 ∧ Framed i l v z.2 r.2.2) (lawWith (prims bad g cut (some i)) (tagsTo i l v T) z)
      (lawWith H (afresh bad cut i v.1 T (plainTags bad g i l v T z.1)) u) := by
  rw [law_tags g hi, afresh, plainTags, fresh_draws unif_tag]
  have fr := framed (i := i) (Alone bad cut i v.1) (fun j => (l, i, j, v)) (fun _ => ⟨rfl, rfl⟩)
    (fun j => val bad g z.1 i j (l, i, j, v)) ((T.erase i).sort (· ≤ ·)) z.2
  have key := fun e => cp_of_map (q := fresh (Alone bad cut i v.1) (fun j => val bad g z.1 i j (l, i, j, v)) ((T.erase i).sort (· ≤ ·)))
    (φ := Prod.fst) (ψ := id) e fr
  refine Coupled.map ((key ?_).imp fun _ _ q => ⟨?_, rfl, q.2⟩)
  · rw [PMF.map_id]; exact reads_fresh (fun _ _ e => congrArg (·.2.2.2.2.1) e) _ (sort_nodup ..) fun _ _ _ => new ..
  · rw [q.1]; rfl
omit hi
theorem again_cp (a : ρ.At) (rs) {pt : τ.Id → Point Γ} (hp : Injective pt) (f : τ.Id → Γ.Stream) (u : σ) : ∀ (L : List τ.Id) (T : Points Γ) (w : Extra Γ),
    (∀ j, w.tags (i, j, a, rs) = (T (pt j)).map (·.2.2)) →
    Cp (fun r r' => r'.1.1 = L.zipWith (fun _ y => y.2.2) r.1 ∧ r'.1.2.cut = w.cut ∧ r'.2 = u ∧ (∀ j, r'.1.2.tags (i, j, a, rs) = (r.2 (pt j)).map (·.2.2)) ∧
        ∀ k, (∀ j, k ≠ (i, j, a, rs)) → r'.1.2.tags k = w.tags k)
      (reads (Alone bad w.cut i a) pt f L T) (lawWith H (again bad i a rs (L.zip (L.map ((·.2.2) ∘ f))) w) u)
  | [], _, _, h => Coupled.pure ⟨rfl, rfl, rfl, h, fun _ _ => rfl⟩
  | j :: L, T, w, h => by
    have next (y : Γ.Stream) (T') (U) (h' : ∀ j, U (i, j, a, rs) = (T' (pt j)).map (·.2.2)) (fr : ∀ k, (∀ j, k ≠ (i, j, a, rs)) → U k = w.tags k) :
        Cp (fun r r' => r'.1.1 = (j :: L).zipWith (fun _ y => y.2.2) r.1 ∧ r'.1.2.cut = w.cut ∧ r'.2 = u ∧
          (∀ j, r'.1.2.tags (i, j, a, rs) = (r.2 (pt j)).map (·.2.2)) ∧ ∀ k, (∀ j, k ≠ (i, j, a, rs)) → r'.1.2.tags k = w.tags k)
        ((reads (Alone bad w.cut i a) pt f L T').map fun z => (y :: z.1, z.2))
        (lawWith H ((fun z => (y.2.2 :: z.1, z.2)) <$> again bad i a rs (L.zip (L.map ((·.2.2) ∘ f))) { w with tags := U }) u) := by
      rw [lawWith_map]
      exact Coupled.map ((again_cp a rs hp f u L T' { w with tags := U } h').imp fun _ _ q =>
        ⟨congrArg (y.2.2 :: ·) q.1, q.2.1, q.2.2.1, q.2.2.2.1, fun k hk => (q.2.2.2.2 k hk).trans (fr k hk)⟩)
    rw [reads, List.map_cons, List.zip_cons_cons, again]
    split_ifs
    · rw [lawWith_seq, lawWith_lookup, peek_eq, peek_eq, h j, PMF.map_comp, PMF.bind_map, PMF.bind_map]
      refine Cp.bind (Rel := fun y t => t = y.2.2) ?_ ?_
      · cases T (pt j) with
        | some y => exact Coupled.pure rfl
        | none => exact (cp_of_map (φ := fun y : Γ.Stream => y.2.2) (ψ := id) (P := fun _ => True) (unif_tag.trans (PMF.map_id _).symm)
            fun _ _ => trivial).imp fun _ _ q => q.1.symm
      rintro y _ rfl
      refine next y _ _ (fun k => ?_) fun k hk => update_of_ne (hk j) ..
      dsimp only [comp_apply]
      by_cases e : k = j
      · subst e; simp only [update_self, Option.map_some]
      · rw [update_of_ne fun q => e (congrArg (·.2.1) q), update_of_ne fun q => e (hp q), h]
    · rw [PMF.pure_bind]; exact next (f j) T w.tags h fun _ _ => rfl

/-! ## What the tables hold for one party -/
def Done (l : Γ.Local) (x : Γ.Input) : Prop := match x.1 with
  | .pad => l.sent x.2.2.2.1 | .check | .commitment _ => l.own x.2.2.2.1 ≠ none | _ => l.got x.2.2.2.1 ≠ none
def base (l : Γ.Local) (a : ρ.At) : Option Γ.Hist := (l.own a).bind fun o => (l.got a).map fun L => o.1 ++ [.inl (listOf a.2 L)]
def passedAt (i j : τ.Id) (a : ρ.At) (h : Γ.Hist) : Point Γ := (some i, (Γ.keyOf a.1, min i j, max i j), .passed, i, j, a, h)
structure Good (i : τ.Id) (l : Γ.Local) (c : Option Γ.Proof) (T : Points Γ) (U : τ.Id × τ.Id × ρ.At × List Γ.Rnd → Option Γ.Tag) : Prop where
  used : ∀ a, l.own a ≠ none → l.used (ρ.ctx a.1)
  got : ∀ a, l.got a ≠ none → l.own a ≠ none
  opened : ∀ a r t, c = some (.openings a r t) → (l.basis i a r).isSome
  watched : ∀ a t p, c = some (.passed a t p) → i ∉ a.2
  fresh : ∀ h x, T (some i, h, x) ≠ none → Done l x
  link : ∀ j a rs, U (i, j, a, rs) = (base l a).bind fun h => (T (passedAt i j a (h ++ [.inr rs]))).map (·.2.2)
variable {l l' : Γ.Local} {c : Option Γ.Proof} {T T' : Points Γ} {U U' : τ.Id × τ.Id × ρ.At × List Γ.Rnd → Option Γ.Tag}
theorem Good.frame (G : Good i l c T U) (h : ∀ y : Point Γ, y.1 = some i → T' y = T y) (h' : ∀ k, k.1 = i → U' k = U k) : Good i l c T' U' :=
  ⟨G.used, G.got, G.opened, G.watched, fun k x n => G.fresh k x (h (some i, k, x) rfl ▸ n), fun j a rs => by
    rw [h' _ rfl, G.link]; exact congrArg _ (funext fun k => by rw [h (passedAt i j a _) rfl])⟩
theorem Good.step (G : Good i l c T U) (used : ∀ a, l'.own a ≠ none → l'.used (ρ.ctx a.1)) (got : ∀ a, l'.got a ≠ none → l'.own a ≠ none)
    (own' : ∀ a o, l.own a = some o → l'.own a = some o) (got' : ∀ a o, l.got a = some o → l'.got a = some o) (sent : ∀ a, l.sent a → l'.sent a)
    (h : ∀ y, T' y = T y ∨ y.2.2.1 ≠ .passed ∧ Done l' y.2.2) : Good i l' c T' U := by
  have keep {β : Type} {f f' : ρ.At → Option β} (k : ∀ a o, f a = some o → f' a = some o) (a) (n : f a ≠ none) : f' a ≠ none := by
    obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 n; rw [k a o e]; nofun
  refine ⟨used, got, fun a r t e => ?_, G.watched, fun k x n => (h (some i, k, x)).elim (fun q => ?_) And.right, fun j a rs => ?_⟩
  · have := G.opened a r t e
    simp only [Local.basis] at this ⊢
    split_ifs at this ⊢; · cases this
    rcases e₁ : l.own a with _ | o <;> rcases e₂ : l.got a with _ | L <;> simp_all [own' a, got' a]
  · have := G.fresh k x (q ▸ n)
    unfold Done at this ⊢
    split at this <;> first | exact sent _ this | exact keep own' _ this | exact keep got' _ this
  · have same (k) : T' (passedAt i j a k) = T (passedAt i j a k) := (h _).resolve_right fun q => q.1 rfl
    simp only [same, G.link]
    rcases e₂ : l.got a with _ | L
    · have z (k) : T (passedAt i j a k) = none := by_contra fun n => G.fresh _ _ n e₂
      simp [base, e₂, z]
    · obtain ⟨o, e₁⟩ := Option.ne_none_iff_exists'.1 (G.got a (by rw [e₂]; nofun))
      simp only [base, e₁, e₂, own' a o e₁, got' a L e₂]
theorem Good.same (G : Good i l c T U) (h1 : l'.own = l.own) (h2 : l'.got = l.got) (h3 : l'.used = l.used) (h4 : l'.sent = l.sent) : Good i l' c T U :=
  G.step (h1 ▸ h3 ▸ G.used) (h1 ▸ h2 ▸ G.got) (fun _ _ e => h1 ▸ e) (fun _ _ e => h2 ▸ e) (fun _ e => h4 ▸ e) fun _ => .inl rfl
end Common.Channels.Apart
