import Glaze.Game.Proof.Pool.PrivateTools
/-! # A base that reads no key of an honest pair

In the blind base the pads and the masks of honest pairs are private cells, and a list holds each key at which a table was read. Read
through `view`, it is the base with keyed or private pads, until the list holds a key of an honest pair. -/
noncomputable section
namespace Glaze.Game.Hybrid.Pads
open Common hiding Vec
open Common.Threshold Classical Function
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev Pr (Γ : Setting) := Party Γ.ρ × Party Γ.ρ
abbrev Keys (Γ : Setting) := Party Γ.ρ → Party Γ.ρ → B32
abbrev Masks (Γ : Setting) := Pr Γ × Dig × ℕ → Option Response
/-- An ordered pair of honest parties. -/
def Honest (p : Pr Γ) : Prop := p.1 < p.2 ∧ p.1 ∉ C ∧ p.2 ∉ C
theorem honest_iff {a b : Party Γ.ρ} : Honest C (min a b, max a b) ↔ a ≠ b ∧ a ∉ C ∧ b ∉ C := by
  unfold Honest
  rcases lt_trichotomy a b with h | h | h
  · simp [h.le, h, h.ne]
  · simp [h]
  · simp [h.le, h, h.ne', and_comm]
/-- The keys that a public call names. -/
def guess : KeyOp Γ → List B32
  | .ora (.mask key ..) | .pub (.pads key ..) | .pub (.checkPad key ..) => [key]
  | _ => []
abbrev Blind (Γ : Setting) := KeySt Γ × Masks Γ × List B32
def keyBlind : (x : KeyOp Γ) → Blind Γ → PMF (x.Ans × Blind Γ)
  | .mask a b ct n, t => if Honest C (min a b, max a b) then
      (ro (V := fun _ => Response) (fun _ => Common.unif Response) ((min a b, max a b), ct, n) t.2.1).map fun r => (r.1, t.1, r.2, t.2.2)
    else (keyHost C true (.mask a b ct n) t.1).map fun r => (r.1, r.2, t.2.1, t.1.pair a b :: t.2.2)
  | x, t => (keyHost C true x t.1).map fun r => (r.1, r.2, t.2.1, guess x ++ t.2.2)
abbrev BlindSt (Γ : Setting) := Blind Γ × SecSt Γ × TossSt Γ
def blind (set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → BlindSt Γ → PMF (Two (fun _ => Coin) Rest.Ans x × BlindSt Γ)
  | .inl x, s => (padHost C true x s.1.1).map fun r => (r.1, (r.2, s.1.2), s.2)
  | .inr (.inl x), s => (keyBlind C x s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inr (.inl x)), s => (secHost x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | .inr (.inr (.inr x)), s => (tossHost set x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)

variable (K : Keys Γ)
/-- A mask at the key of an honest pair. -/
def HitMask : Ora Γ → Prop | .mask key .. => ∃ p, Honest C p ∧ K p.1 p.2 = key | _ => False
/-- A pad at the key of the honest pair that it names. -/
def HitPad : Ora₂ Γ → Prop
  | .pads key _ a b _ | .checkPad key _ _ a b => Honest C (a, b) ∧ K a b = key
  | _ => False
def masksAt (M : Masks Γ) : Tab (Ora.Ans (Γ := Γ))
  | .mask key ct n => if h : ∃ p, Honest C p ∧ K p.1 p.2 = key then M (h.choose, ct, n) else none
  | _ => none
def padsAt (T : Tab (Ora₂.Ans (Γ := Γ))) : Tab (Ora₂.Ans (Γ := Γ))
  | .pads _ id a b n => T (.pads 0 id a b n)
  | .checkPad _ id v a b => T (.checkPad 0 id v a b)
  | _ => none
/-- The state of the keys in the base, for the keys `K` of honest pairs. -/
def view (priv : Bool) (s : KeySt Γ) (M : Masks Γ) : KeySt Γ where
  K a b := if Honest C (a, b) then K a b else s.K a b
  ora := laid (HitMask C K) (masksAt C K M) s.ora
  pub := laid (fun z => priv = false ∧ HitPad C K z) (padsAt s.hidden) s.pub
  hidden := if priv then s.hidden else fun _ => none
/-- A key of an honest pair is in the list, or is the key of another honest pair. -/
def Found (G : List B32) : Prop := ∃ p, Honest C p ∧ (K p.1 p.2 ∈ G ∨ ∃ p', Honest C p' ∧ p' ≠ p ∧ K p'.1 p'.2 = K p.1 p.2)

variable {C K} (priv : Bool) (s : KeySt Γ) (M : Masks Γ)
theorem view_ora {z : Ora Γ} (h : ¬ HitMask C K z) :
    (s.readOra z).map (fun r => (r.1, view C K priv r.2 M)) = (view C K priv s M).readOra z := by
  refine (PMF.map_comp ..).trans ((ro_rd _ z s.ora fun T => view C K priv { s with ora := T } M).trans (Eq.trans ?_
    (ro_rd _ z _ fun T => { view C K priv s M with ora := T }).symm))
  congr 1
  · exact (if_neg h).symm
  · funext v; simp only [view, laid_update _ _ h]
theorem view_pub {z : Ora₂ Γ} (h : ¬ (priv = false ∧ HitPad C K z)) :
    (s.readPub z).map (fun r => (r.1, view C K priv r.2 M)) = (view C K priv s M).readPub z := by
  refine (PMF.map_comp ..).trans ((ro_rd _ z s.pub fun T => view C K priv { s with pub := T } M).trans (Eq.trans ?_
    (ro_rd _ z _ fun T => { view C K priv s M with pub := T }).symm))
  congr 1
  · exact (if_neg h).symm
  · funext v; simp only [view, laid_update (H := fun z => priv = false ∧ HitPad C K z) _ _ h]
theorem view_hidden (z : Ora₂ Γ) :
    (s.readHidden z).map (fun r => (r.1, view C K true r.2 M)) = (view C K true s M).readHidden z := by
  refine (PMF.map_comp ..).trans ((ro_rd _ z s.hidden fun T => view C K true { s with hidden := T } M).trans (Eq.trans ?_
    (ro_rd _ z _ fun T => { view C K true s M with hidden := T }).symm))
  congr 1
  funext v; simp only [view, if_true]; congr 1; funext y; simp [laid]
theorem view_pads {a b : Party Γ.ρ} (h : Honest C (a, b)) (id : B32) (n : ℕ) :
    (s.readHidden (.pads 0 id a b n)).map (fun r => (r.1, view C K false r.2 M)) = (view C K false s M).readPub (.pads (K a b) id a b n) := by
  have hit : false = false ∧ HitPad C K (.pads (K a b) id a b n) := ⟨rfl, h, rfl⟩
  refine (PMF.map_comp ..).trans ((ro_rd _ _ s.hidden fun T => view C K false { s with hidden := T } M).trans (Eq.trans ?_
    (ro_rd Ora₂.law (.pads (K a b) id a b n) _ fun T => { view C K false s M with pub := T }).symm))
  congr 1
  · exact (if_pos hit).symm
  · funext v; unfold view; dsimp only; congr 1
    refine laid_set (H := fun z => false = false ∧ HitPad C K z) _ hit (by simp [padsAt]) fun y hy ne => ?_
    cases y <;> try exact hy.2.elim
    · simp only [padsAt]
      refine update_of_ne (fun e => ne ?_) _ _
      cases e; rw [hy.2.2]
    · simp only [padsAt]; exact update_of_ne (by simp) _ _
theorem view_check {a b : Party Γ.ρ} (h : Honest C (a, b)) (id : B32) (w : Dig) :
    (s.readHidden (.checkPad 0 id w a b)).map (fun r => (r.1, view C K false r.2 M)) =
      (view C K false s M).readPub (.checkPad (K a b) id w a b) := by
  have hit : false = false ∧ HitPad C K (.checkPad (K a b) id w a b) := ⟨rfl, h, rfl⟩
  refine (PMF.map_comp ..).trans ((ro_rd _ _ s.hidden fun T => view C K false { s with hidden := T } M).trans (Eq.trans ?_
    (ro_rd Ora₂.law (.checkPad (K a b) id w a b) _ fun T => { view C K false s M with pub := T }).symm))
  congr 1
  · exact (if_pos hit).symm
  · funext v; unfold view; dsimp only; congr 1
    refine laid_set (H := fun z => false = false ∧ HitPad C K z) _ hit (by simp [padsAt]) fun y hy ne => ?_
    cases y <;> try exact hy.2.elim
    · simp only [padsAt]; exact update_of_ne (by simp) _ _
    · simp only [padsAt]
      refine update_of_ne (fun e => ne ?_) _ _
      cases e; rw [hy.2.2]
theorem view_mask {G : List B32} (new : ¬ Found C K G) {p : Pr Γ} (h : Honest C p) (ct : Dig) (n : ℕ) :
    (ro (V := fun _ => Response) (fun _ => Common.unif Response) (p, ct, n) M).map (fun r => (r.1, view C K priv s r.2)) =
      (view C K priv s M).readOra (.mask (K p.1 p.2) ct n) := by
  have at' (M : Masks Γ) {p : Pr Γ} (h : Honest C p) (ct n) : masksAt C K M (.mask (K p.1 p.2) ct n) = M (p, ct, n) := by
    have e : ∃ p', Honest C p' ∧ K p'.1 p'.2 = K p.1 p.2 := ⟨p, h, rfl⟩
    have : e.choose = p := by_contra fun ne => new ⟨p, h, .inr ⟨_, e.choose_spec.1, ne, e.choose_spec.2⟩⟩
    simp only [masksAt, dif_pos e, this]
  have hit : HitMask C K (.mask (K p.1 p.2) ct n) := ⟨p, h, rfl⟩
  refine (ro_rd (V := fun _ => Response) _ _ M fun T => view C K priv s T).trans (Eq.trans ?_
    (ro_rd Ora.law (.mask (K p.1 p.2) ct n) _ fun T => { view C K priv s M with ora := T }).symm)
  congr 1
  · exact ((if_pos hit).trans (at' M h ct n)).symm
  · funext v; simp only [view]; congr 1
    refine laid_set _ hit ((at' _ h ct n).trans (by simp)) fun y hy ne => ?_
    cases y <;> try exact hy.elim
    obtain ⟨p', h', rfl⟩ := hy
    rw [at' _ h', at' _ h']
    simp only [update_apply]
    refine if_neg fun e => ne ?_
    cases e; rfl
theorem view_pair (a b : Party Γ.ρ) :
    (view C K priv s M).pair a b = if Honest C (min a b, max a b) then K (min a b) (max a b) else s.pair a b := rfl
theorem view_pad (x : PadOp Γ) :
    (padHost C true x s).map (fun r => (r.1, view C K priv r.2 M)) = padHost C priv x (view C K priv s M) := by
  obtain ⟨id, a, b, n⟩ := x
  unfold padHost; dsimp only
  by_cases e : a = b
  · rw [if_pos e, if_pos e]; exact PMF.pure_map ..
  rw [if_neg e, if_neg e, view_pair]
  by_cases h : a ∉ C ∧ b ∉ C
  · have h' := (honest_iff C).2 ⟨e, h⟩
    rw [if_pos ⟨rfl, h⟩, if_pos h']
    cases priv
    · rw [if_neg (by simp)]; exact view_pads s M h' id n
    · rw [if_pos ⟨rfl, h⟩]; exact view_hidden s M _
  · have h' : ¬ Honest C (min a b, max a b) := fun c => h ((honest_iff C).1 c).2
    rw [if_neg (h ·.2), if_neg (h ·.2), if_neg h']
    exact view_pub priv s M (h' ·.2.1)
theorem view_key (x : KeyOp Γ) (t : Blind Γ) (new : ¬ Found C K t.2.2) : (∀ r ∈ (keyBlind C x t).support, Found C K r.2.2.2) ∨
    (keyBlind C x t).map (fun r => (r.1, view C K priv r.2.1 r.2.2.1)) = keyHost C priv x (view C K priv t.1 t.2.1) := by
  obtain ⟨s, M, G⟩ := t
  have bad {A : Type} {q : PMF (A × KeySt Γ)} {G' : List B32} (p : Pr Γ) (h : Honest C p) (m : K p.1 p.2 ∈ G') :
      ∀ r ∈ (q.map fun r => (r.1, r.2, M, G')).support, Found C K r.2.2.2 := fun r hr => by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨p, h, .inl m⟩
  cases x with
  | ora z =>
    by_cases h : HitMask C K z
    · cases z <;> try exact h.elim
      obtain ⟨p, hp, rfl⟩ := h
      exact .inl (bad p hp (by simp [guess]))
    · exact .inr ((PMF.map_comp ..).trans (view_ora priv s M h))
  | pub z =>
    by_cases h : HitPad C K z
    · cases z <;> try exact h.elim
      all_goals exact .inl (bad _ h.1 (by simp [guess, h.2]))
    · exact .inr ((PMF.map_comp ..).trans (view_pub priv s M (h ·.2)))
  | key a b =>
    refine .inr ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans ?_))
    unfold keyHost; dsimp only [comp]
    by_cases h : a ∈ C ∨ b ∈ C
    · rw [if_pos h, if_pos h, view_pair, if_neg fun c => by have := (honest_iff C).1 c; tauto]
    · rw [if_neg h, if_neg h]
  | mask a b ct n =>
    unfold keyBlind; dsimp only
    by_cases h : Honest C (min a b, max a b)
    · rw [if_pos h]
      refine .inr ((PMF.map_comp ..).trans ((view_mask priv s M new h ct n).trans ?_))
      unfold keyHost; dsimp only; rw [if_neg ((honest_iff C).1 h).1, view_pair, if_pos h]
    rw [if_neg h]
    by_cases hit : HitMask C K (.mask (s.pair a b) ct n)
    · obtain ⟨p, hp, e⟩ := hit
      exact .inl (bad p hp (by simp [e]))
    refine .inr ((PMF.map_comp ..).trans ?_)
    unfold keyHost; dsimp only; rw [view_pair, if_neg h]
    split
    · exact PMF.pure_map ..
    · exact view_ora priv s M hit
  | check id w a b =>
    refine .inr ((PMF.map_comp ..).trans ?_)
    unfold keyHost; dsimp only
    by_cases e : a = b
    · rw [if_pos e, if_pos e]; exact PMF.pure_map ..
    rw [if_neg e, if_neg e, view_pair]
    by_cases h : a ∉ C ∧ b ∉ C
    · have h' := (honest_iff C).2 ⟨e, h⟩
      rw [if_pos ⟨rfl, h⟩, if_pos h']
      cases priv
      · rw [if_neg (by simp)]; exact view_check s M h' id w
      · rw [if_pos ⟨rfl, h⟩]; exact view_hidden s M _
    · have h' : ¬ Honest C (min a b, max a b) := fun c => h ((honest_iff C).1 c).2
      rw [if_neg (h ·.2), if_neg (h ·.2), if_neg h']
      exact view_pub priv s M (h' ·.2.1)
  | known id a b n =>
    refine .inr ((PMF.map_comp ..).trans ?_)
    unfold keyHost; dsimp only
    split
    · exact view_pad priv s M _
    · exact PMF.pure_map ..

end Glaze.Game.Hybrid.Pads
