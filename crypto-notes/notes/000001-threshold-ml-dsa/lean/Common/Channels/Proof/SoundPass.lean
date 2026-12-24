import Common.Channels.Proof.SoundInv
/-! # A release keeps the invariant, and openings that pass the tests meet the board's verdict -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  {loc : τ.Id → Γ.Local} {cur : τ.Id → Option Γ.Proof} {b b' : Board ρ} {G : GTable Γ} {T T' : Table Γ}
  {opened : Γ.View → τ.Id → Option ρ.D} {side : ρ.At → τ.Id → ρ.D} {S : Finset Γ.Fp} {i : τ.Id}
  {shown : Γ.View → τ.Id → Option ρ.V} {w : Extra Γ}
  (h : Sure bad loc cur b G T opened side S) (sh : Shape loc cur b shown opened w)
include h sh
theorem Sure.release {a : ρ.At} {hist c r₀ L tags σ} (o : (loc i).own a = some (hist, c, r₀)) (g : (loc i).got a = none)
    (hc : cur i = some (.commitments a L tags)) (ho : b.offer i = some (a, σ))
    (hb : b'.vowed = b.vowed ∧ b'.counted = put b.counted a i σ ∧ b'.offer = b.offer) {l : Γ.Local} {r} {m : ρ.D}
    (hl : l.own = update (loc i).own a (some (hist, c, r)) ∧ l.got = update (loc i).got a (some L) ∧ l.dead = (loc i).dead)
    (hm : (∀ j ∈ (honest bad a.2).erase i, (opened (a, hist) j).isSome) →
      m = (b'.check bad a).getD 0 - ∑ j ∈ (honest bad a.2).erase i, (opened (a, hist) j).getD 0)
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨
      x.2.1 = .opening r ∧ x.2.2.1 = i ∧ x.2.2.2.2 = (a, hist ++ [.inl (listOf a.2 L)])) :
    Sure bad (update loc i l) cur b' (update G (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + side a i)))) T'
      (put opened (a, hist) i m) side S := by
  have hi := h.good i a (by rw [o]; rfl)
  have hH : i ∈ honest bad a.2 := mem_filter.2 ⟨(sh.own _ _ _ _ _ o).1.1, hi⟩
  have e (j) : let l := update loc i l j
      (∀ a', l.own a' = if a' = a ∧ j = i then some (hist, c, r) else (loc j).own a') ∧
        ∀ a', l.got a' = if a' = a ∧ j = i then some L else (loc j).got a' := by
    by_cases k : j = i
    · subst k; simp [hl, update_apply]
    · simp [k]
  have k := later_update (loc := loc) (i := i) (l := l) fun a' => by
    rw [hl.1, hl.2.1, hl.2.2]
    by_cases c' : a' = a
    · subst c'
      rw [update_self, o, g]
      exact ⟨fun _ _ _ e => by cases e; exact ⟨r, rfl, nofun⟩, nofun, id⟩
    · rw [update_of_ne c', update_of_ne c']
      exact ⟨fun _ _ r e => ⟨r, e, fun _ => rfl⟩, fun _ => id, id⟩
  have far {x : ρ.Cx × τ.Id × Γ.Rnd} (m : bad x.2.1) (y) : update G (ρ.ctx a.1, i, r) y x = G x :=
    update_of_ne (fun e => hi (by rw [e] at m; exact m)) ..
  have ag {a' L σ} (x : Agrees bad loc G side S a' L σ) := x.later (G' := update G (ρ.ctx a.1, i, r)
    (some (c.1, c.2 - Γ.enc (m + side a i)))) k subset_rfl (fun _ _ => rfl) fun j _ m _ =>
      extract_congr fun _ _ => exists_congr fun _ => by rw [far m]
  refine ⟨fun j a' o' => ?_, tags_later h k fun x hx => (hT x hx).imp id fun mm => .inl ?_, fun j a' h' c' r' o' g' => ?_,
    fun v hv => ?_, fun j a' L' g' => ?_, fun j a' L' tags' m => ?_, fun c' j r' y m e => ?_⟩
  · rw [(e j).1] at o'
    split_ifs at o' with m
    exacts [m.2 ▸ hi, h.good j a' o']
  · rw [mm.1, mm.2.1, mm.2.2]
    exact ⟨hist, c, L, by rw [(e i).1, if_pos ⟨rfl, rfl⟩], by rw [(e i).2, if_pos ⟨rfl, rfl⟩], rfl⟩
  · rw [(e j).1] at o'
    rw [(e j).2] at g'
    split_ifs at o' g' with n
    · obtain ⟨rfl, rfl⟩ := n
      cases o'
      exact ⟨m, put_self .., update_self ..⟩
    · obtain ⟨m', h1, h2⟩ := h.prog j a' h' c' r' o' g'
      refine ⟨m', (put_of_ne _ _ fun x => n ⟨congrArg Prod.fst x.1, x.2⟩).trans h1, (update_of_ne (fun x => n ?_) ..).trans h2⟩
      obtain ⟨x1, x2⟩ := Prod.mk.inj x
      obtain rfl := (Prod.mk.inj x2).1
      exact ⟨sh.uniq j _ _ (by rw [o']; rfl) (by rw [o]; rfl) x1, rfl⟩
  · rw [hb.1]
    by_cases n : v = (a, hist)
    swap
    · have eq (j) : put opened (a, hist) i m v j = opened v j := put_of_ne _ _ fun x => n x.1
      simp only [eq] at hv ⊢
      exact h.sum v hv
    subst n
    have eq {j} (hj : j ∈ (honest bad a.2).erase i) : put opened (a, hist) i m (a, hist) j = opened (a, hist) j :=
      put_of_ne _ _ fun x => ne_of_mem_erase hj x.2
    have all (j) (hj : j ∈ (honest bad a.2).erase i) : (opened (a, hist) j).isSome := eq hj ▸ hv j (mem_of_mem_erase hj)
    rw [← add_sum_erase _ _ hH, put_self, sum_congr rfl fun j hj => by rw [eq hj], hm all, Board.check, total, if_pos, hb.1]
    · simp
    · intro j hj
      rw [hb.2.1]
      by_cases n : j = i
      · rw [n, put_self]; rfl
      · exact put_some _ ((sh.opened _ j).1 (all j (mem_erase.2 ⟨n, hj⟩))).2
  · rw [(e j).2] at g'
    rw [hb.2.1]
    split_ifs at g' with n
    · obtain ⟨rfl, rfl⟩ := n
      cases g'
      obtain ⟨σ', h1, h2⟩ := h.offered _ _ _ _ hc
      obtain rfl : σ' = σ := (Prod.mk.inj (Option.some.inj (h1.symm.trans ho))).2
      exact ⟨_, put_self .., ag h2⟩
    · obtain ⟨σ', h1, h2⟩ := h.got j a' L' g'
      exact ⟨σ', (put_of_ne _ _ n).trans h1, ag h2⟩
  · obtain ⟨σ', h1, h2⟩ := h.offered j a' L' tags' m
    exact ⟨σ', hb.2.2 ▸ h1, ag h2⟩
  · rw [far m] at e
    exact ⟨(h.apart _ _ _ _ m e).1, fun r'' y' e' => (h.apart _ _ _ _ m e).2 r'' y' (by rwa [far m] at e')⟩
theorem Sure.passes {a : ρ.At} {hist : Γ.Hist} {L : τ.Id → Γ.Com} {r : τ.Id → Γ.Rnd}
    (made : ∀ j ∈ honest bad a.2, Made (loc j) (a, hist ++ [.inl (listOf a.2 L)]) (.opening (r j)))
    (all : ∀ j ∈ a.2, (valueAt G a j (L j) (r j)).isSome) (zero : ∑ j ∈ a.2, (valueAt G a j (L j) (r j)).getD 0 = 0) :
    b.Passes bad a := by
  have each (j) (hj : j ∈ honest bad a.2) : (loc j).own a = some (hist, L j, r j) ∧ ((loc j).got a).isSome ∧
      ∃ σ, b.counted a j = some σ ∧ σ = ∑ k ∈ a.2.filter bad, extract G a k (L k) + ∑ k ∈ honest bad a.2, side a k := by
    obtain ⟨h', c, L', o, g, e⟩ := made j hj
    obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
    subst e₁
    have same (k) (hk : k ∈ a.2) : L k = L' k :=
      List.map_inj_left.1 (Sum.inl.inj (List.cons.inj e₂).1) k ((mem_sort _).2 hk)
    obtain ⟨σ, h1, ⟨_, h2⟩, -, h3⟩ := h.got j a L' g
    obtain ⟨r', o'⟩ := h2 j hj
    obtain rfl : c = L' j := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (o.symm.trans o'))).2).1
    exact ⟨same j (mem_filter.1 hj).1 ▸ o, by rw [g]; rfl, σ, h1, h3.trans (congrArg (· + _)
      (sum_congr rfl fun k hk => by rw [same k (mem_filter.1 hk).1]))⟩
  have val (j) (hj : j ∈ honest bad a.2) : (opened (a, hist) j).isSome ∧
      (valueAt G a j (L j) (r j)).getD 0 = (opened (a, hist) j).getD 0 + side a j := by
    obtain ⟨m, h1, h2⟩ := h.prog j a _ _ _ (each j hj).1 (each j hj).2.1
    simp [valueAt, h1, h2, Γ.dec_enc]
  refine ⟨_, if_pos fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨σ, e, -⟩ := (each j hj).2.2; rw [e]; rfl
  obtain ⟨σ, e, rfl⟩ := (each j hj).2.2
  refine ⟨_, e, .trans ?_ zero⟩
  rw [← h.sum (a, hist) fun k hk => (val k hk).1, ← sum_filter_add_sum_filter_not a.2 bad, add_assoc, ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k hk => ?_)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (all k (mem_filter.1 hk).1)
    rw [h.apart.extract (mem_filter.1 hk).2 hx, hx]; rfl
  · rw [(val k hk).2, add_comm]
end Common.Channels
