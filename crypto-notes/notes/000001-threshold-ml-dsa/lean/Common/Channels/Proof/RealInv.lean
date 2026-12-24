import Common.Channels.Proof.RealShare
/-! # The tables of the real host against the parts -/
noncomputable section
namespace Common.Channels.Real
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

def IsTag : Label Γ.Fp Γ.W Γ.Rnd → Prop | .commitment _ | .opening _ | .passed => True | _ => False
/-- What the instance of a commitment holds of its party's commitment. -/
def Held (l : Γ.Local) (c : ρ.Cx) (o : Option (Γ.Com × Option Γ.W × Option Γ.Rnd)) : Prop := (o ≠ none → l.used c) ∧
  ∀ a h cm r, ρ.ctx a.1 = c → l.own a = some (h, cm, r) → ∃ x, o = some (cm, x, some r)
structure Inv (loc : τ.Id → Γ.Local) (k : Named Γ) (z : Γ.Net × Table Γ) (u : Ix Γ → Part Γ) : Prop where
  named : z.1.named = k
  tag : ∀ y, IsTag y.2.1 → u (.tag y) = .tag (z.2 y)
  com : ∀ c j, ∃ o, u (.com c j) = .com true (fun r => z.1.G (c, j, r), o) ∧ Held (loc j) c o
  padV : ∀ v, ∃ m, u (.padV v) = .realV (honest bad v.1.2) (pairs (·.1) .pad v z.2, m) ∧ ∀ j, (m j).isSome → (loc j).sent v.1
  padD : ∀ v, ∃ m, u (.padD v) = .realD (honest bad v.1.2) (pairs (·.2.1) .check v z.2, m) ∧
    ∀ j, (m j).isSome → (loc j).used (ρ.ctx v.1.1)
  used : ∀ j a, ((loc j).own a).isSome ∨ ((loc j).got a).isSome → (loc j).used (ρ.ctx a.1)
variable {bad} {loc loc' : τ.Id → Γ.Local} {k : Named Γ} {z : Γ.Net × Table Γ} {u : Ix Γ → Part Γ}
theorem Inv.mono (I : Inv bad loc k z u) (ho : ∀ j, (loc' j).own = (loc j).own) (hu : ∀ j c, (loc j).used c → (loc' j).used c)
    (hs : ∀ j a, (loc j).sent a → (loc' j).sent a)
    (hg : ∀ j a, ((loc' j).got a).isSome → ((loc j).own a).isSome ∨ ((loc j).got a).isSome) : Inv bad loc' k z u :=
  ⟨I.named, I.tag, fun c j => let ⟨o, h1, h2⟩ := I.com c j
    ⟨o, h1, fun e => hu _ _ (h2.1 e), fun a h cm r e o' => h2.2 a h cm r e (ho j ▸ o')⟩,
    fun v => let ⟨m, h1, h2⟩ := I.padV v; ⟨m, h1, fun j h => hs _ _ (h2 j h)⟩,
    fun v => let ⟨m, h1, h2⟩ := I.padD v; ⟨m, h1, fun j h => hu _ _ (h2 j h)⟩,
    fun j a h => hu _ _ (I.used j a (h.elim (fun h => .inl (ho j ▸ h)) (hg j a)))⟩
theorem pairs_congr {M : Type} (read : Γ.Stream → M) {l v} {T T' : Table Γ} (h : ∀ e, T' (slot l v e) = T (slot l v e)) :
    pairs read l v T' = pairs read l v T := funext fun e => by rw [pairs, h, pairs]
theorem Inv.setTag (I : Inv bad loc k z u) {y : Γ.Handle × Γ.Input} (hy : IsTag y.2.1) (w) :
    Inv bad loc k (z.1, update z.2 y (some w)) (update u (.tag y) (.tag (some w))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v => ?_, fun v => ?_, I.used⟩
  · by_cases e : x = y
    · subst e; simp
    · rw [update_of_ne (by simpa using e), I.tag x hx]; exact congrArg _ (update_of_ne e ..).symm
  · rw [update_of_ne (by simp), pairs_congr _ fun e => update_of_ne (by rintro rfl; exact hy) ..]; exact I.padV v
  · rw [update_of_ne (by simp), pairs_congr _ fun e => update_of_ne (by rintro rfl; exact hy) ..]; exact I.padD v
theorem Inv.setCom (I : Inv bad loc k z u) (c j r y) {o} (h : Held (loc j) c o) :
    Inv bad loc k ({ z.1 with G := update z.1.G (c, j, r) (some y) }, z.2)
      (update u (.com c j) (.com true (update (fun r => z.1.G (c, j, r)) r (some y), o))) := by
  refine ⟨I.named, fun x hx => by rw [update_of_ne (by simp)]; exact I.tag x hx, fun c' j' => ?_,
    fun v => by rw [update_of_ne (by simp)]; exact I.padV v, fun v => by rw [update_of_ne (by simp)]; exact I.padD v, I.used⟩
  by_cases e : (c', j') = (c, j)
  · cases e
    refine ⟨o, (update_self ..).trans (congrArg (fun T => Part.com true (T, o)) (funext fun r' => ?_)), h⟩
    by_cases e : r' = r
    · subst e; simp
    · simp [update_of_ne e, e]
  · obtain ⟨o', h1, h2⟩ := I.com c' j'
    refine ⟨o', ?_, h2⟩
    rw [update_of_ne (by simpa using e), h1]
    exact congrArg (fun T => Part.com true (T, o')) (funext fun r' =>
      (update_of_ne (fun c => e (Prod.ext (congrArg (·.1) c) (congrArg (·.2.1) c))) ..).symm)
theorem slot_ne {l l' : Label Γ.Fp Γ.W Γ.Rnd} {v v' : Γ.View} (h : l' ≠ l ∨ v' ≠ v) (e' e) : slot l' v' e' ≠ slot l v e :=
  fun c => h.elim (· (congrArg (·.2.1) c)) (· (congrArg (·.2.2.2.2) c))
theorem Inv.setV (I : Inv bad loc k z u) (v) {T : Table Γ} (hT : ∀ y, (∀ e, y ≠ slot .pad v e) → T y = z.2 y) {m}
    (hm : ∀ j, (m j).isSome → (loc j).sent v.1) :
    Inv bad loc k (z.1, T) (update u (.padV v) (.realV (honest bad v.1.2) (pairs (·.1) .pad v T, m))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v' => ?_, fun v' => ?_, I.used⟩
  · rw [update_of_ne (by simp), I.tag x hx]; exact congrArg _ (hT x (by rintro e rfl; exact hx)).symm
  · by_cases e : v' = v
    · subst e; exact ⟨m, update_self .., hm⟩
    · rw [update_of_ne (by simpa using e), pairs_congr _ fun e' => hT _ (slot_ne (.inr e) e')]; exact I.padV v'
  · rw [update_of_ne (by simp), pairs_congr _ fun e' => hT _ (slot_ne (.inl (by simp)) e')]; exact I.padD v'
theorem Inv.setD (I : Inv bad loc k z u) (v) {T : Table Γ} (hT : ∀ y, (∀ e, y ≠ slot .check v e) → T y = z.2 y) {m}
    (hm : ∀ j, (m j).isSome → (loc j).used (ρ.ctx v.1.1)) :
    Inv bad loc k (z.1, T) (update u (.padD v) (.realD (honest bad v.1.2) (pairs (·.2.1) .check v T, m))) := by
  refine ⟨I.named, fun x hx => ?_, fun c j => by rw [update_of_ne (by simp)]; exact I.com c j, fun v' => ?_, fun v' => ?_, I.used⟩
  · rw [update_of_ne (by simp), I.tag x hx]; exact congrArg _ (hT x (by rintro e rfl; exact hx)).symm
  · rw [update_of_ne (by simp), pairs_congr _ fun e' => hT _ (slot_ne (.inl (by simp)) e')]; exact I.padV v'
  · by_cases e : v' = v
    · subst e; exact ⟨m, update_self .., hm⟩
    · rw [update_of_ne (by simpa using e), pairs_congr _ fun e' => hT _ (slot_ne (.inr e) e')]; exact I.padD v'
abbrev Rel (bad : τ.Id → Prop) (loc : τ.Id → Γ.Local) (k : Named Γ) {β : Type} (r : β × Γ.Net × Table Γ) (r' : β × (Ix Γ → Part Γ)) : Prop :=
  r.1 = r'.1 ∧ Inv bad loc k r.2 r'.2
theorem hash_cp (I : Inv bad loc k z u) (c a j r) :
    Cp (Rel bad loc k) (tabH bad c (.G a j r) z) (lawWith (par part') (Prod.fst <$> op (.com a j) (.com (.G r))) u) := by
  obtain ⟨o, h1, h2⟩ := I.com a j
  rw [tab_hash, lawWith_map, law_oneOp, h1, part', Commit.host, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact Cp.maps _ fun y _ => ⟨rfl, I.setCom a j r y h2⟩
variable (bad) in
/-- Calls for tags, for pads with corrupt peers, and of `G`. -/
def Good : Γ.Prim → Prop | .stream j x => bad j ∨ IsTag x.1 | .G .. => True | .key .. => False
theorem code_cp {β : Type} {i} (hi : ¬ bad i) {p : Γ.Code β} (hp : Only (Good bad) p) (I : Inv bad loc k z u) :
    Cp (Rel bad loc k) (lawWith (tabH bad (some i)) p z) (lawWith (par part') (p.via (prims bad k i)) u) := by
  rw [lawWith_via]
  refine Cp.run (I := Inv bad loc k) (fun y z u hy I => ?_) hp I
  cases y with
  | stream j x =>
    by_cases hj : bad j
    · rw [tab_bad hi hj, prims, if_pos hj, I.named]; exact Coupled.pure ⟨rfl, I⟩
    · have ht := hy.resolve_left hj
      rw [tab_honest hi hj, prims, if_neg hj, law_oneOp, I.tag _ ht, part', PMF.map_comp]
      exact Cp.maps _ fun w _ => ⟨rfl, I.setTag (y := (Γ.handle i j x, x)) ht w⟩
  | G c j r => exact hash_cp I _ c j r
  | key => exact hy.elim
theorem only_tags {β : Type} (L : List τ.Id) (f : Γ.Stream → β) {x : τ.Id → Γ.Input} (hx : ∀ j, IsTag (x j).1) :
    Only (Good bad) (L.mapM fun j => f <$> stream j (x j)) := Only.mapM fun j _ => ⟨.inr (hx j), fun _ => trivial⟩
theorem only_hear (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : Only (Good bad) (hear i l e) := by
  cases e with
  | none => trivial
  | commitments a L tags =>
    rw [hear]
    split
    · split_ifs
      · trivial
      · exact ((only_tags _ _ fun _ => by trivial).map _).bind fun _ => trivial
    · trivial
  | passed a tags past =>
    rw [hear]
    split_ifs
    exacts [trivial, ((only_tags _ _ fun _ => by trivial).map _).map _]
  | openings a r tags =>
    rw [hear]
    split
    · split_ifs
      · trivial
      · exact ((only_tags _ _ fun _ => by trivial).map _).bind fun _ =>
          (Only.mapM fun j _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ => trivial
    · trivial

/-! ## The parties' states on both sides -/
/-- The layer learns the opening of a commitment when it is shown. -/
structure Same (l l' : Γ.Local) : Prop where
  (hist : l'.hist = l.hist) (sent : l'.sent = l.sent) (used : l'.used = l.used) (got : l'.got = l.got) (dead : l'.dead = l.dead)
  own : ∀ a, (l.own a = none ∧ l'.own a = none) ∨
    ∃ h c r r', l.own a = some (h, c, r) ∧ l'.own a = some (h, c, r') ∧ ((l.got a).isSome → r' = r)
variable {l l' : Γ.Local}
theorem Same.eq (S : Same l l') : l' = { l with own := l'.own } := by
  cases l'; cases l; obtain ⟨a, b, c, d, e, -⟩ := S; simp_all
theorem Same.basis (S : Same l l') (i a r) : l'.basis i a r = l.basis i a r := by
  simp only [Local.basis, S.got]
  rcases S.own a with ⟨h1, h2⟩ | ⟨h, c, r₁, r₂, h1, h2, h3⟩ <;> rw [h1, h2]
  cases hg : l.got a with
  | none => simp
  | some L' => rw [h3 (by simp [hg])]
theorem Same.hear (S : Same l l') (i e) : hear i l' e = (fun r => (r.1, { r.2 with own := l'.own })) <$> hear i l e := by
  cases e with
  | none => exact congrArg (fun l => pure (False, l)) S.eq
  | commitments a L tags =>
    simp only [Suite.hear, S.got, S.dead, S.hist, S.sent, S.used]
    rcases S.own a with ⟨h1, h2⟩ | ⟨h, c, r₁, r₂, h1, h2, -⟩ <;> simp only [h1, h2]
    · exact congrArg (fun l => pure (False, l)) S.eq
    · split_ifs
      · exact congrArg (fun l => pure (False, l)) S.eq
      · simp only [map_bind, map_pure]
  | passed a tags past =>
    simp only [Suite.hear, S.got, S.dead, S.hist, S.sent, S.used]
    split_ifs
    · exact congrArg (fun l => pure (False, l)) S.eq
    · simp only [Functor.map_map]
  | openings a r tags =>
    simp only [Suite.hear, S.basis, S.got, S.dead, S.hist, S.sent, S.used]
    split
    · split_ifs
      · exact congrArg (fun l => pure (False, l)) S.eq
      · simp only [map_bind, map_pure]
    · exact congrArg (fun l => pure (False, l)) S.eq
theorem leaves_dead (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : Leaves (fun r => r.2 = { l with dead := r.2.dead }) (hear i l e) := by
  cases e with
  | none => exact rfl
  | commitments a L tags =>
    simp only [Suite.hear]
    split
    · split_ifs
      exacts [rfl, leaves_bind _ fun _ => rfl]
    · exact rfl
  | passed a tags past =>
    simp only [Suite.hear]
    split_ifs
    exacts [rfl, leaves_bind _ fun _ => rfl]
  | openings a r tags =>
    simp only [Suite.hear]
    split
    · split_ifs
      exacts [rfl, leaves_bind _ fun _ => leaves_bind _ fun _ => rfl]
    · exact rfl
end Common.Channels.Real
