import Common.Channels.Quantum.Proof.CoreMid
/-! # The tables of the last real world against the parts -/
noncomputable section
namespace Common.Channels.Fixed.Rx
open Classical Finset Function Common.Threshold Suite
open _root_.Common.Channels.Real (IsTag pairs_congr slot_ne Good)
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

/-- What the instance of a commitment holds of its party's commitment, until the release. -/
def Held (l : Γ.Local) (lt : ρ.At → Option Γ.Com) (c : ρ.Cx) (o : Option (Γ.Com × Option Γ.W × Option Γ.Rnd)) : Prop :=
  (o ≠ none → l.used c) ∧ ∀ a h cm r, ρ.ctx a.1 = c → l.own a = some (h, cm, r) → l.got a = none →
    ∃ x, o = some (cm, some x, none) ∧ lt a = some (cm.1, cm.2 - x)
structure Inv (loc : τ.Id → Γ.Local) (late : ρ.At → τ.Id → Option Γ.Com) (k : Named Γ) (z : Γ.Net × Table Γ)
    (u : Ix Γ → Part Γ) : Prop where
  named : z.1.named = k
  tag : ∀ y, IsTag y.2.1 → u (.tag y) = .tag (z.2 y)
  com : ∀ c j, ∃ o, u (.com c j) = .com false (fun r => z.1.G (c, j, r), o) ∧ Held (loc j) (late · j) c o
  padV : ∀ v, ∃ m, u (.padV v) = .realV (honest bad v.1.2) (pairs (·.1) .pad v z.2, m) ∧ ∀ j, (m j).isSome → (loc j).sent v.1
  padD : ∀ v, ∃ m, u (.padD v) = .realD (honest bad v.1.2) (pairs (·.2.1) .check v z.2, m) ∧
    ∀ j, (m j).isSome → (loc j).used (ρ.ctx v.1.1)
  used : ∀ j a, ((loc j).own a).isSome → (loc j).used (ρ.ctx a.1)
  uniq : ∀ j a a', ((loc j).own a).isSome → ((loc j).own a').isSome → ρ.ctx a.1 = ρ.ctx a'.1 → a = a'
variable {bad} {loc : τ.Id → Γ.Local} {late : ρ.At → τ.Id → Option Γ.Com} {k : Named Γ} {z : Γ.Net × Table Γ} {u : Ix Γ → Part Γ}
  {i : τ.Id} {l : Γ.Local}
theorem Inv.set (I : Inv bad loc late k z u) (ho : l.own = (loc i).own) (hu : l.used = (loc i).used)
    (hs : ∀ a, (loc i).sent a → l.sent a) (hg : l.got = (loc i).got) : Inv bad (update loc i l) late k z u := by
  have e (j) : (update loc i l j).own = (loc j).own ∧ (update loc i l j).used = (loc j).used ∧
      (update loc i l j).got = (loc j).got ∧ ∀ a, (loc j).sent a → (update loc i l j).sent a := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact ⟨ho, hu, hg, hs⟩
    · rw [update_of_ne c]; exact ⟨rfl, rfl, rfl, fun _ => id⟩
  refine ⟨I.named, I.tag, fun c j => ?_, fun v => (I.padV v).imp fun m h => ⟨h.1, fun j k => (e j).2.2.2 _ (h.2 j k)⟩, ?_, ?_, ?_⟩ <;>
    simp only [Held, (e _).1, (e _).2.1, (e _).2.2.1]
  exacts [I.com c j, I.padD, I.used, I.uniq]
theorem Inv.setTag (I : Inv bad loc late k z u) {y : Γ.Handle × Γ.Input} (hy : IsTag y.2.1) (w) :
    Inv bad loc late k (z.1, update z.2 y (some w)) (update u (.tag y) (.tag (some w))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v => ?_, fun v => ?_, I.used, I.uniq⟩
  · by_cases e : x = y
    · subst e; simp
    · rw [update_of_ne (by simpa using e), I.tag x hx]; exact congrArg _ (update_of_ne e ..).symm
  · rw [update_of_ne (by simp), pairs_congr _ fun e => update_of_ne (by rintro rfl; exact hy) ..]; exact I.padV v
  · rw [update_of_ne (by simp), pairs_congr _ fun e => update_of_ne (by rintro rfl; exact hy) ..]; exact I.padD v
theorem Inv.setCom (I : Inv bad loc late k z u) (c j r y) {o} (h : Held (loc j) (late · j) c o) :
    Inv bad loc late k ({ z.1 with G := update z.1.G (c, j, r) (some y) }, z.2)
      (update u (.com c j) (.com false (update (fun r => z.1.G (c, j, r)) r (some y), o))) := by
  refine ⟨I.named, fun x hx => by rw [update_of_ne (by simp)]; exact I.tag x hx, fun c' j' => ?_,
    fun v => by rw [update_of_ne (by simp)]; exact I.padV v, fun v => by rw [update_of_ne (by simp)]; exact I.padD v, I.used, I.uniq⟩
  by_cases e : (c', j') = (c, j)
  · cases e
    refine ⟨o, (update_self ..).trans (congrArg (fun T => Part.com false (T, o)) (funext fun r' => ?_)), h⟩
    by_cases e : r' = r
    · subst e; simp
    · simp [e]
  · obtain ⟨o', h1, h2⟩ := I.com c' j'
    refine ⟨o', ?_, h2⟩
    rw [update_of_ne (by simpa using e), h1]
    exact congrArg (fun T => Part.com false (T, o')) (funext fun r' =>
      (update_of_ne (fun c => e (Prod.ext (congrArg (·.1) c) (congrArg (·.2.1) c))) ..).symm)
theorem Inv.setV (I : Inv bad loc late k z u) (v) {T : Table Γ} (hT : ∀ y, (∀ e, y ≠ slot .pad v e) → T y = z.2 y) {m}
    (hm : ∀ j, (m j).isSome → (loc j).sent v.1) :
    Inv bad loc late k (z.1, T) (update u (.padV v) (.realV (honest bad v.1.2) (pairs (·.1) .pad v T, m))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v' => ?_, fun v' => ?_, I.used, I.uniq⟩
  · rw [update_of_ne (by simp), I.tag x hx]; exact congrArg _ (hT x (by rintro e rfl; exact hx)).symm
  · by_cases e : v' = v
    · subst e; exact ⟨m, update_self .., hm⟩
    · rw [update_of_ne (by simpa using e), pairs_congr _ fun e' => hT _ (slot_ne (.inr e) e')]; exact I.padV v'
  · rw [update_of_ne (by simp), pairs_congr _ fun e' => hT _ (slot_ne (.inl (by simp)) e')]; exact I.padD v'
theorem Inv.setD (I : Inv bad loc late k z u) (v) {T : Table Γ} (hT : ∀ y, (∀ e, y ≠ slot .check v e) → T y = z.2 y) {m}
    (hm : ∀ j, (m j).isSome → (loc j).used (ρ.ctx v.1.1)) :
    Inv bad loc late k (z.1, T) (update u (.padD v) (.realD (honest bad v.1.2) (pairs (·.2.1) .check v T, m))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v' => ?_, fun v' => ?_, I.used, I.uniq⟩
  · rw [update_of_ne (by simp), I.tag x hx]; exact congrArg _ (hT x (by rintro e rfl; exact hx)).symm
  · rw [update_of_ne (by simp), pairs_congr _ fun e' => hT _ (slot_ne (.inl (by simp)) e')]; exact I.padV v'
  · by_cases e : v' = v
    · subst e; exact ⟨m, update_self .., hm⟩
    · rw [update_of_ne (by simpa using e), pairs_congr _ fun e' => hT _ (slot_ne (.inr e) e')]; exact I.padD v'
abbrev Rel (bad : τ.Id → Prop) (loc : τ.Id → Γ.Local) (late : ρ.At → τ.Id → Option Γ.Com) (k : Named Γ) {β : Type} (r : β × Γ.Net × Table Γ) (r' : β × (Ix Γ → Part Γ)) : Prop :=
  r.1 = r'.1 ∧ Inv bad loc late k r.2 r'.2
theorem hash_cp (I : Inv bad loc late k z u) (c a j r) :
    Cp (Rel bad loc late k) (tabH bad c (.G a j r) z) (lawWith (par part') (Prod.fst <$> op (.com a j) (.com (.G r))) u) := by
  obtain ⟨o, h1, h2⟩ := I.com a j
  rw [tab_hash, lawWith_map, law_oneOp, h1, part', Commit.host, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact Cp.maps _ fun y _ => ⟨rfl, I.setCom a j r y h2⟩
theorem code_cp {β : Type} {i} (hi : ¬ bad i) {p : Γ.Code β} (hp : Only (Good bad) p) (I : Inv bad loc late k z u) :
    Cp (Rel bad loc late k) (lawWith (tabH bad (some i)) p z) (lawWith (par part') (p.via (prims bad k i)) u) := by
  rw [lawWith_via]
  refine Cp.run (I := Inv bad loc late k) (fun y z u hy I => ?_) hp I
  cases y with
  | stream j x =>
    by_cases hj : bad j
    · rw [tab_bad hi hj, prims, if_pos hj, I.named]; exact Coupled.pure ⟨rfl, I⟩
    · have ht := hy.resolve_left hj
      rw [tab_honest hi hj, prims, if_neg hj, law_oneOp, I.tag _ ht, part', PMF.map_comp]
      exact Cp.maps _ fun w _ => ⟨rfl, I.setTag (y := (Γ.handle i j x, x)) ht w⟩
  | G c j r => exact hash_cp I _ c j r
  | key => exact hy.elim
/-- The state after a commitment. -/
theorem Inv.vow (I : Inv bad loc late k z u) {a} (hn : ¬ (loc i).used (ρ.ctx a.1)) (n) (c : Γ.Com) (x) :
    Inv bad (update loc i ((loc i).vow n a c default)) (put late a i (c.1, c.2 - x)) k z
      (update u (.com (ρ.ctx a.1) i) (.com false (fun r => z.1.G (ρ.ctx a.1, i, r), some (c, some x, none)))) := by
  have far {a' : ρ.At} (o : ((loc i).own a').isSome) : ρ.ctx a'.1 ≠ ρ.ctx a.1 := fun e => hn (e ▸ I.used i a' o)
  have e (j) : let l := update loc i ((loc i).vow n a c default) j
      l.sent = (loc j).sent ∧ l.got = (loc j).got ∧ (∀ x, l.used x ↔ (loc j).used x ∨ j = i ∧ x = ρ.ctx a.1) ∧
        ∀ a', l.own a' = if a' = a ∧ j = i then some ((loc i).hist n, c, default) else (loc j).own a' := by
    by_cases k : j = i
    · subst k; simp [Local.vow, update_apply]
    · simp [k]
  refine ⟨I.named, fun y hy => by rw [update_of_ne (by simp)]; exact I.tag y hy, fun c' j => ?_, fun v => ?_, fun v => ?_,
    fun j a' => ?_, fun j a₁ a₂ => ?_⟩ <;> simp only [Held, (e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2]
  · by_cases m : c' = ρ.ctx a.1 ∧ j = i
    · obtain ⟨rfl, rfl⟩ := m
      refine ⟨_, update_self .., fun _ => .inr ⟨rfl, rfl⟩, fun a' h cm r e' o _ => ?_⟩
      split_ifs at o with m
      · cases o; exact ⟨x, rfl, by rw [m.1, put_self]⟩
      · exact absurd e' (far (by rw [o]; rfl))
    · obtain ⟨o, h1, h2⟩ := I.com c' j
      refine ⟨o, by rwa [update_of_ne (by simpa using m)], fun k => .inl (h2.1 k), fun a' h cm r e' o' gt => ?_⟩
      have n' : ¬ (a' = a ∧ j = i) := fun k => m ⟨by rw [← e', k.1], k.2⟩
      rw [if_neg n'] at o'
      rw [put_of_ne _ _ n']
      exact h2.2 a' h cm r e' o' gt
  · rw [update_of_ne (by simp)]; exact I.padV v
  · rw [update_of_ne (by simp)]; exact (I.padD v).imp fun m h => ⟨h.1, fun j k => .inl (h.2 j k)⟩
  · intro o
    split_ifs at o with m
    exacts [.inr ⟨m.2, by rw [m.1]⟩, .inl (I.used j a' o)]
  · intro o₁ o₂ e
    split_ifs at o₁ o₂ with k₁ k₂ k₂
    · rw [k₁.1, k₂.1]
    · exact absurd (k₁.1 ▸ e).symm (far (k₁.2 ▸ o₂))
    · exact absurd (k₂.1 ▸ e) (far (k₂.2 ▸ o₁))
    · exact I.uniq j _ _ o₁ o₂ e
/-- The state after a release. -/
theorem Inv.release (I : Inv bad loc late k z u) {a h c r₀} (o : (loc i).own a = some (h, c, r₀)) {r L} (y x)
    (hl : l.sent = (loc i).sent ∧ l.used = (loc i).used ∧ l.own = update (loc i).own a (some (h, c, r)) ∧
      l.got = update (loc i).got a (some L)) :
    Inv bad (update loc i l) late k ({ z.1 with G := update z.1.G (ρ.ctx a.1, i, r) (some y) }, z.2)
      (update u (.com (ρ.ctx a.1) i) (.com false (update (fun r => z.1.G (ρ.ctx a.1, i, r)) r (some y), some (c, x, some r)))) := by
  have e (j) : let l := update loc i l j
      l.sent = (loc j).sent ∧ l.used = (loc j).used ∧
        (∀ a', l.own a' = if a' = a ∧ j = i then some (h, c, r) else (loc j).own a') ∧
        ∀ a', l.got a' = if a' = a ∧ j = i then some L else (loc j).got a' := by
    by_cases k : j = i
    · subst k; simp [hl, update_apply]
    · simp [k]
  have iso (j a') : (if a' = a ∧ j = i then some (h, c, r) else (loc j).own a').isSome ↔ ((loc j).own a').isSome := by
    split_ifs with k
    · simp [k.1, k.2, o]
    · rfl
  refine ⟨I.named, fun y hy => by rw [update_of_ne (by simp)]; exact I.tag y hy, fun c' j => ?_, fun v => ?_, fun v => ?_, ?_, ?_⟩ <;>
    simp only [Held, (e _).1, (e _).2.1, (e _).2.2.1, (e _).2.2.2, iso]
  · by_cases m : c' = ρ.ctx a.1 ∧ j = i
    · obtain ⟨rfl, rfl⟩ := m
      refine ⟨_, (update_self ..).trans (congrArg (fun T => Part.com false (T, _)) (funext fun r' => ?_)),
        fun _ => I.used j a (by rw [o]; rfl), fun a' h' cm r' e' o' gt => ?_⟩
      · by_cases e : r' = r
        · subst e; simp
        · simp [e]
      · split_ifs at o' gt with m
        exact absurd ⟨I.uniq j a' a (by rw [o']; rfl) (by rw [o]; rfl) e', rfl⟩ m
    · obtain ⟨o', h1, h2⟩ := I.com c' j
      refine ⟨o', ?_, h2.1, fun a' h cm r e' o'' gt => ?_⟩
      · rw [update_of_ne (by simpa using m), h1]
        exact congrArg (fun T => Part.com false (T, o')) (funext fun r' =>
          (update_of_ne (fun c => m ⟨congrArg (·.1) c, congrArg (·.2.1) c⟩) ..).symm)
      · have n' : ¬ (a' = a ∧ j = i) := fun k => m ⟨by rw [← e', k.1], k.2⟩
        rw [if_neg n'] at o'' gt
        exact h2.2 a' h cm r e' o'' gt
  · rw [update_of_ne (by simp)]; exact I.padV v
  · rw [update_of_ne (by simp)]; exact I.padD v
  exacts [I.used, I.uniq]
end Common.Channels.Fixed.Rx
