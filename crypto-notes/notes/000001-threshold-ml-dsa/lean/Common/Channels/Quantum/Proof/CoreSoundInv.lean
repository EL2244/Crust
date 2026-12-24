import Common.Channels.Quantum.Proof.CoreMid
/-! # The facts that make a passed check true, when commitments hold what `g` gives -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (g : Whole Γ) (bad : τ.Id → Prop)

/-- The table is full, and factored at corrupt parties. -/
def Pinned (G : GTable Γ) : Prop := (∀ x, (G x).isSome) ∧ ∀ c j r, bad j → G (c, j, r) = some (gval g (c, j, r))
/-- The list `L` holds each honest party's commitment at one history, and `σ` is the part that it fixes. -/
def Agrees (loc : τ.Id → Γ.Local) (side : ρ.At → τ.Id → ρ.D) (a : ρ.At) (L : τ.Id → Γ.Com) (σ : ρ.D) : Prop :=
  (∃ h, ∀ j ∈ honest bad a.2, ∃ r, (loc j).own a = some (h, L j, r)) ∧
    σ = ∑ j ∈ a.2.filter bad, held g a j (L j) + ∑ j ∈ honest bad a.2, side a j
structure Sure (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (b : Board ρ) (G : GTable Γ) (T : Table Γ)
    (opened : Γ.View → τ.Id → Option ρ.D) (side : ρ.At → τ.Id → ρ.D) : Prop where
  good : ∀ j a, ((loc j).own a).isSome → ¬ bad j
  tags : ∀ k, (T k).isSome → Made (loc k.2.2.1) k.2.2.2.2 k.2.1 ∨ (loc k.2.2.2.1).dead k.2.2.2.2.1
  prog : ∀ j a h c r, (loc j).own a = some (h, c, r) → ((loc j).got a).isSome →
    ∃ m, opened (a, h) j = some m ∧ G (ρ.ctx a.1, j, r) = some (c.1, c.2 - Γ.enc (m + side a j))
  sum : ∀ v : Γ.View, (∀ j ∈ honest bad v.1.2, (opened v j).isSome) →
    ∑ j ∈ honest bad v.1.2, (opened v j).getD 0 = ∑ j ∈ honest bad v.1.2, (b.vowed v.1 j).getD 0
  got : ∀ k a L, (loc k).got a = some L → ∃ σ, b.counted a k = some σ ∧ Agrees g bad loc side a L σ
  offered : ∀ k a L tags, cur k = some (.commitments a L tags) → ∃ σ, b.offer k = some (a, σ) ∧ Agrees g bad loc side a L σ
  pinned : Pinned g bad G
variable {g bad} {loc loc' : τ.Id → Γ.Local} {cur cur' : τ.Id → Option Γ.Proof} {b b' : Board ρ} {G : GTable Γ} {T T' : Table Γ}
  {opened : Γ.View → τ.Id → Option ρ.D} {side side' : ρ.At → τ.Id → ρ.D} {i : τ.Id}
omit [LinearOrder τ.Id] in
/-- A corrupt party's opening opens its commitment to what the commitment holds. -/
theorem Pinned.held (h : Pinned g bad G) {a j c r x} (b : bad j) (e : valueAt G a j c r = some x) : held g a j c = x := by
  rw [valueAt, h.2 _ _ _ b, Option.bind_some] at e
  split_ifs at e with m
  rw [Fixed.held, ← show g (.fp (ρ.ctx a.1) j r) = c.1 from m]
  exact (congrArg (·.getD 0) e).trans rfl
omit [LinearOrder τ.Id] in
theorem Agrees.later {a L σ} (h : Agrees g bad loc side a L σ) (k : ∀ j, Later (loc j) (loc' j))
    (hs : ∀ j, ((loc j).own a).isSome → side' a j = side a j) : Agrees g bad loc' side' a L σ := by
  obtain ⟨⟨h₀, h1⟩, h3⟩ := h
  refine ⟨⟨h₀, fun j hj => ?_⟩, h3.trans (congrArg _ (sum_congr rfl fun j hj => ?_))⟩
  · obtain ⟨r, e⟩ := h1 j hj; obtain ⟨r', e', -⟩ := (k j a).1 _ _ _ e; exact ⟨r', e'⟩
  · obtain ⟨r, e⟩ := h1 j hj; exact (hs j (by rw [e]; rfl)).symm
theorem tags_later (h : Sure g bad loc cur b G T opened side) (k : ∀ j, Later (loc j) (loc' j))
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ Made (loc' x.2.2.1) x.2.2.2.2 x.2.1 ∨ (loc' x.2.2.2.1).dead x.2.2.2.2.1) (x)
    (hx : (T' x).isSome) : Made (loc' x.2.2.1) x.2.2.2.2 x.2.1 ∨ (loc' x.2.2.2.1).dead x.2.2.2.2.1 :=
  (hT x hx).elim (fun o => (h.tags x o).imp (·.later (k _)) (k _ _).2.2) id
theorem Sure.init : Sure g bad (fun _ => .init Γ) (fun _ => none) (.init ρ) (tableOf g fun _ => none) (fun _ => none)
    (fun _ _ => none) (fun _ _ => 0) := by
  constructor <;> simp [Local.init, Board.init, Pinned, tableOf]
/-- Changes that leave commitments, accepted lists and the counted shares as they are. -/
theorem Sure.same (h : Sure g bad loc cur b G T opened side) {l : Γ.Local}
    (hl : l.own = (loc i).own ∧ l.got = (loc i).got ∧ ∀ a, (loc i).dead a → l.dead a)
    (hb : b'.vowed = b.vowed ∧ b'.counted = b.counted)
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ Made (update loc i l x.2.2.1) x.2.2.2.2 x.2.1 ∨
      (update loc i l x.2.2.2.1).dead x.2.2.2.2.1)
    (ho : ∀ j a L tags, cur' j = some (.commitments a L tags) → (cur j = cur' j ∧ b'.offer j = b.offer j) ∨
      ∃ σ, b'.offer j = some (a, σ) ∧ Agrees g bad (update loc i l) side a L σ) :
    Sure g bad (update loc i l) cur' b' G T' opened side := by
  have e (j) : (update loc i l j).own = (loc j).own ∧ (update loc i l j).got = (loc j).got := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact ⟨hl.1, hl.2.1⟩
    · rw [update_of_ne c]; exact ⟨rfl, rfl⟩
  have k := later_update (loc := loc) (i := i) (l := l) fun a =>
    ⟨fun _ _ r e => ⟨r, hl.1 ▸ e, fun _ => rfl⟩, fun _ e => hl.2.1 ▸ e, hl.2.2 a⟩
  have ag {a L σ} (x : Agrees g bad loc side a L σ) : Agrees g bad (update loc i l) side a L σ := x.later k fun _ _ => rfl
  refine ⟨fun j a => (e j).1 ▸ h.good j a, tags_later h k hT, fun j a h' c r o gt => h.prog j a h' c r ((e j).1 ▸ o) ((e j).2 ▸ gt),
    hb.1 ▸ h.sum, fun j a L gt => ?_, fun j a L tags c => ?_, h.pinned⟩
  · obtain ⟨σ, h1, h2⟩ := h.got j a L ((e j).2 ▸ gt)
    exact ⟨σ, hb.2 ▸ h1, ag h2⟩
  · refine (ho j a L tags c).elim (fun ⟨c1, c2⟩ => ?_) id
    obtain ⟨σ, h1, h2⟩ := h.offered j a L tags (c1.trans c)
    exact ⟨σ, c2.trans h1, ag h2⟩
variable {shown : Γ.View → τ.Id → Option ρ.V} {w : Extra Γ}
theorem Sure.commit (h : Sure g bad loc cur b G T opened side) (sh : Shape loc cur b shown opened w) (hi : ¬ bad i) {a : ρ.At}
    (hm : ρ.Member i a) (hu : ¬ (loc i).used (ρ.ctx a.1)) (δ z : ρ.D) (n : ℕ) (c : Γ.Com)
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ x.2.1 = .check ∨ x.2.1 = .commitment c ∧ x.2.2.1 = i ∧ x.2.2.2.2 = (a, (loc i).hist n)) :
    Sure g bad (update loc i ((loc i).vow n a c default)) cur (b.act bad i (.commit a δ)).2 G T' opened
      (update side a (update (side a) i z)) := by
  have no : (loc i).own a = none := by_contra fun o => by
    obtain ⟨⟨h', c', r'⟩, o⟩ := Option.ne_none_iff_exists'.1 o
    exact hu (sh.own _ _ _ _ _ o).2.1
  have keep {j a'} (o : ((loc j).own a').isSome) : ¬ (a' = a ∧ j = i) := fun ⟨e, e'⟩ => by simp [e, e', no] at o
  have e (j) : let l := update loc i ((loc i).vow n a c default) j
      l.got = (loc j).got ∧ ∀ a', l.own a' = if a' = a ∧ j = i then some ((loc i).hist n, c, default) else (loc j).own a' := by
    by_cases k : j = i
    · subst k; simp [Local.vow, update_apply]
    · simp [k]
  have k := later_update (loc := loc) (i := i) (l := (loc i).vow n a c default) fun a' =>
    ⟨fun _ _ r e => ⟨r, (update_of_ne (fun m => keep (by rw [e]; rfl) ⟨m, rfl⟩) ..).trans e, fun _ => rfl⟩, fun _ => id, id⟩
  have sd {j a'} (o : ((loc j).own a').isSome) : update side a (update (side a) i z) a' j = side a' j := by
    by_cases m : a' = a
    · rw [m, update_self, update_of_ne fun m' => keep o ⟨m, m'⟩]
    · rw [update_of_ne m]
  have ag {a' L σ} (x : Agrees g bad loc side a' L σ) := x.later k fun _ => sd
  refine ⟨fun j a' o => ?_, tags_later h k fun x hx => (hT x hx).imp id fun m => .inl ?_, fun j a' h' c' r o gt => ?_,
    fun v hv => (h.sum v hv).trans (sum_congr rfl fun j hj => ?_), fun j a' L gt => ?_, fun j a' L tags m => ?_, h.pinned⟩
  · rw [(e j).2] at o
    split_ifs at o with m
    exacts [m.2 ▸ hi, h.good j a' o]
  · rcases m with m | ⟨m1, m2, m3⟩
    · rw [m]; trivial
    · rw [m1, m2, m3]; exact ⟨default, by rw [(e i).2, if_pos ⟨rfl, rfl⟩]⟩
  · rw [(e j).1] at gt
    rw [(e j).2, if_neg (keep (sh.got j a' gt))] at o
    rw [sd (sh.got j a' gt)]
    exact h.prog j a' h' c' r o gt
  · have o := sh.got _ _ ((sh.counted ..).2 ((sh.opened v j).1 (hv j hj)).2)
    simp only [Board.act]
    split_ifs
    · rw [put_of_ne _ _ (keep o)]
    · rfl
  · obtain ⟨σ, h1, h2⟩ := h.got j a' L ((e j).1 ▸ gt)
    exact ⟨σ, h1, ag h2⟩
  · obtain ⟨σ, h1, h2⟩ := h.offered j a' L tags m
    exact ⟨σ, h1, ag h2⟩
variable (h : Sure g bad loc cur b G T opened side) (sh : Shape loc cur b shown opened w)
include h sh
theorem Sure.release {a : ρ.At} {hist c r₀ L tags σ} (o : (loc i).own a = some (hist, c, r₀)) (gt : (loc i).got a = none)
    (hc : cur i = some (.commitments a L tags)) (ho : b.offer i = some (a, σ))
    (hb : b'.vowed = b.vowed ∧ b'.counted = put b.counted a i σ ∧ b'.offer = b.offer) {l : Γ.Local} {r} {m : ρ.D}
    (hl : l.own = update (loc i).own a (some (hist, c, r)) ∧ l.got = update (loc i).got a (some L) ∧ l.dead = (loc i).dead)
    (hm : (∀ j ∈ (honest bad a.2).erase i, (opened (a, hist) j).isSome) →
      m = (b'.check bad a).getD 0 - ∑ j ∈ (honest bad a.2).erase i, (opened (a, hist) j).getD 0)
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨
      x.2.1 = .opening r ∧ x.2.2.1 = i ∧ x.2.2.2.2 = (a, hist ++ [.inl (listOf a.2 L)])) :
    Sure g bad (update loc i l) cur b' (update G (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + side a i)))) T'
      (put opened (a, hist) i m) side := by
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
      rw [update_self, o, gt]
      exact ⟨fun _ _ _ e => by cases e; exact ⟨r, rfl, nofun⟩, nofun, id⟩
    · rw [update_of_ne c', update_of_ne c']
      exact ⟨fun _ _ r e => ⟨r, e, fun _ => rfl⟩, fun _ => id, id⟩
  have far {x : ρ.Cx × τ.Id × Γ.Rnd} (m : bad x.2.1) (y) : update G (ρ.ctx a.1, i, r) y x = G x :=
    update_of_ne (fun e => hi (by rw [e] at m; exact m)) ..
  have ag {a' L σ} (x : Agrees g bad loc side a' L σ) := x.later k fun _ _ => rfl
  refine ⟨fun j a' o' => ?_, tags_later h k fun x hx => (hT x hx).imp id fun mm => .inl ?_, fun j a' h' c' r' o' g' => ?_,
    fun v hv => ?_, fun j a' L' g' => ?_, fun j a' L' tags' m => ?_, fun x => ?_, fun c' j r' m => (far (x := (c', j, r')) m _).trans (h.pinned.2 _ _ _ m)⟩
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
  · by_cases e : x = (ρ.ctx a.1, i, r)
    · rw [e, update_self]; rfl
    · rw [update_of_ne e]; exact h.pinned.1 x
omit sh in
theorem Sure.passes {a : ρ.At} {hist : Γ.Hist} {L : τ.Id → Γ.Com} {r : τ.Id → Γ.Rnd}
    (made : ∀ j ∈ honest bad a.2, Made (loc j) (a, hist ++ [.inl (listOf a.2 L)]) (.opening (r j)))
    (all : ∀ j ∈ a.2, (valueAt G a j (L j) (r j)).isSome) (zero : ∑ j ∈ a.2, (valueAt G a j (L j) (r j)).getD 0 = 0) :
    b.Passes bad a := by
  have each (j) (hj : j ∈ honest bad a.2) : (loc j).own a = some (hist, L j, r j) ∧ ((loc j).got a).isSome ∧
      ∃ σ, b.counted a j = some σ ∧ σ = ∑ k ∈ a.2.filter bad, held g a k (L k) + ∑ k ∈ honest bad a.2, side a k := by
    obtain ⟨h', c, L', o, gt, e⟩ := made j hj
    obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
    subst e₁
    have same (k) (hk : k ∈ a.2) : L k = L' k :=
      List.map_inj_left.1 (Sum.inl.inj (List.cons.inj e₂).1) k ((mem_sort _).2 hk)
    obtain ⟨σ, h1, ⟨_, h2⟩, h3⟩ := h.got j a L' gt
    obtain ⟨r', o'⟩ := h2 j hj
    obtain rfl : c = L' j := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (o.symm.trans o'))).2).1
    exact ⟨same j (mem_filter.1 hj).1 ▸ o, by rw [gt]; rfl, σ, h1, h3.trans (congrArg (· + _)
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
    rw [h.pinned.held (mem_filter.1 hk).2 hx, hx]; rfl
  · rw [(val k hk).2, add_comm]
end Common.Channels.Fixed
