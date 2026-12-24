import Gyre.Keyed.Quantum.Proof.RedrawPath
/-! # Games 2 and 3 read alike while their tables match

The tables of game 2 and game 3 agree except at the streams of dealt addresses, where game 2 holds what game 3 shows after it
inlays the points of the dealer's polynomials and items. Reads of anything else, and reads of streams at dealt addresses, then
give equal answers and keep the tables matched. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The place of a stream in the table of honest code, and of the keys of an address. -/
abbrev PS (k : Key) (sid : Digest) (i l : Party p) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inl (.stream k sid i l)))
abbrev KE (a : Address p) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inr a))
def Hid (e : Late.In (kinds p π) ⊕ Side p π) : Prop := ∃ k sid i l, e = PS k sid i l
/-- The tables of game 2 (`U`) and game 3 (`U'`) agree but at streams of dealt addresses, where game 2 holds the value of
game 3 with the points `st` inlaid. A stream is read only at a dealt address and at its key. -/
structure Match (D : Digest → Party p → Prop) (st : Address p → ℕ × (Party p → Rows p Fq)) (U U' : Part p π) : Prop where
  same : ∀ e, ¬ Hid e → U e = U' e
  set : ∀ k sid i l, ((U' (PS k sid i l)).isSome ∨ (U (PS k sid i l)).isSome) →
    i ∉ p.C ∧ D sid i ∧ ∃ K, U' (KE (sid, i)) = some K ∧ K.1 l = k
  dealt : ∀ sid i, i ∉ p.C → D sid i → ∃ K, U' (KE (sid, i)) = some K ∧ ∀ l, ∃ w : Long,
    U' (PS (K.1 l) sid i l) = some w ∧ U (PS (K.1 l) sid i l) = some (inlay (st (sid, i)).1 ((st (sid, i)).2 l) w)

theorem nh_inl (x : Late.In (kinds p π)) : ¬ Hid (.inl x : Late.In (kinds p π) ⊕ Side p π) := fun ⟨_, _, _, _, e⟩ => by cases e
theorem nh_adv (x : In p π) : ¬ Hid (.inr (.inl x) : Late.In (kinds p π) ⊕ Side p π) := fun ⟨_, _, _, _, e⟩ => by cases e
theorem nh_key (a : Address p) : ¬ Hid (KE (π := π) a) := fun ⟨_, _, _, _, e⟩ => by cases e
theorem nh_priv {x : In p π} (hx : ∀ k sid i l, x ≠ .stream k sid i l) : ¬ Hid (.inr (.inr (.inl x)) : Late.In (kinds p π) ⊕ Side p π) :=
  fun ⟨k, sid, i, l, e⟩ => hx k sid i l (by injection e with e; injection e with e; injection e)
/-- A program on the tables that reads no stream of honest code. -/
abbrev Open {β : Type} (c : Tabs p π β) : Prop := Path (fun e => ¬ Hid e) (fun _ _ => True) (fun _ => True) c
theorem open_call {e : Late.In (kinds p π) ⊕ Side p π} (h : ¬ Hid e) : Open (call (R := Two Late.In.Out Side.Out) e) := ⟨h, fun _ _ => trivial⟩
attribute [local irreducible] column in
theorem open_pub (x : In p π) : Open (pub x) := by
  cases x with
  | pad k sid i l d b =>
    unfold pub; dsimp only; split
    · unfold column; exact Path.each' fun _ => open_call (nh_inl _)
    · exact open_call (nh_adv _)
  | hash _ => exact open_call (nh_inl _)
  | kappa => exact open_call (nh_inl _)
  | coin _ => exact open_call (nh_inl _)
  | stream => exact open_call (nh_inl _)
  | _ => exact open_call (nh_adv _)

section
variable (z : Seeds p.N π) (ν : ℕ → Digest)
theorem ne_stream {x : In p π} (h : ∀ k sid i l, x ≠ .stream k sid i l) : ∀ k sid i l, x ≠ .stream k sid i l := h
theorem open_look (all inlaid : Prop) (m : Mem p π) {x : In p π} (hx : ∀ k sid i l, x ≠ .stream k sid i l) :
    Open (look z ν all inlaid m x) := by
  have dr (a : Address p) : Open (drawn (π := π) a) := open_call (nh_key a)
  cases x with
  | stream k sid i l => exact (hx k sid i l rfl).elim
  | mask =>
    unfold look; dsimp only; split
    · exact open_call (nh_priv fun _ _ _ _ e => by cases e)
    · exact open_pub _
  | kappa | half | tagKey =>
    unfold look; dsimp only; split
    · refine (dr _).bind fun _ _ => ?_
      split
      · exact (open_call (nh_priv fun _ _ _ _ e => by cases e)).map fun _ _ => trivial
      · exact open_pub _
    · exact open_pub _
  | tag =>
    unfold look; dsimp only; split
    · refine (dr _).bind fun _ _ => (open_call (nh_priv fun _ _ _ _ e => by cases e)).bind fun _ _ => ?_
      split
      · exact open_call (nh_priv fun _ _ _ _ e => by cases e)
      · exact open_pub _
    · exact open_pub _
  | pad =>
    unfold look; dsimp only; split
    · refine (dr _).bind fun _ _ => (open_call (nh_priv fun _ _ _ _ e => by cases e)).bind fun _ _ =>
        (dr _).bind fun _ _ => (open_call (nh_priv fun _ _ _ _ e => by cases e)).bind fun _ _ => ?_
      split
      · unfold column; exact Path.each' fun _ => open_call (nh_inl _)
      · exact open_pub _
    · exact open_pub _
  | nonce => trivial
  | coin => exact open_pub _
  | hash => exact open_pub _
theorem look_same {m m' : Mem p π} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (all inlaid inlaid' : Prop)
    {x : In p π} (hx : ∀ k sid i l, x ≠ .stream k sid i l) : look z ν all inlaid m x = look z ν all inlaid' m' x := by
  cases x
  case stream => exact (hx _ _ _ _ rfl).elim
  all_goals simp only [look, Mem.Shown, hs, ho]
  all_goals congr
end

section
variable {s : Digest → Party p → Prop} {st : Address p → ℕ × (Party p → Rows p Fq)}
/-- A value drawn at a place that no table held keeps the tables matched. -/
theorem Match.fresh {U U' : Part p π} (h : Match s st U U') {a : Late.In (kinds p π) ⊕ Side p π} (ha : ¬ Hid a) (e : U a = none)
    (v : Two Late.In.Out Side.Out a) : Match s st (update U a (some v)) (update U' a (some v)) := by
  have keyOk {sid : Digest} {i : Party p} {K} (hK : U' (KE (sid, i)) = some K) : (KE (sid, i) : Late.In (kinds p π) ⊕ Side p π) ≠ a :=
    fun e' => by
      subst e'
      have := h.same _ (nh_key (sid, i))
      rw [e, hK] at this; cases this
  refine ⟨fun b hb => ?_, fun k sid i l hk => ?_, fun sid i hi hd => ?_⟩
  · by_cases eb : b = a
    · subst eb; simp
    · rw [update_of_ne eb, update_of_ne eb]; exact h.same b hb
  · have ne : (PS k sid i l : Late.In (kinds p π) ⊕ Side p π) ≠ a := fun e' => ha ⟨_, _, _, _, e'.symm⟩
    rw [update_of_ne ne, update_of_ne ne] at hk
    obtain ⟨h1, h2, K, hK, hK'⟩ := h.set k sid i l hk
    exact ⟨h1, h2, K, by rw [update_of_ne (keyOk hK)]; exact hK, hK'⟩
  · obtain ⟨K, hK, hw⟩ := h.dealt sid i hi hd
    refine ⟨K, by rw [update_of_ne (keyOk hK)]; exact hK, fun l => ?_⟩
    have ne : (PS (K.1 l) sid i l : Late.In (kinds p π) ⊕ Side p π) ≠ a := fun e' => ha ⟨_, _, _, _, e'.symm⟩
    rw [update_of_ne ne, update_of_ne ne]; exact hw l
/-- A program that reads no stream of honest code runs alike on matched tables. -/
theorem match_runs {β : Type} {c : Tabs p π β} (hc : Open c) {U U' : Part p π} (h : Match s st U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match s st r.2 r'.2) 1 0 (lawWith (ro law₂) c U) (lawWith (ro law₂) c U') := by
  refine (Path.couples (Rel := Match s st) (fun a V V' ha hV => ?_) hc h).mono (fun _ _ h => ⟨h.1, h.2.2⟩) le_rfl le_rfl
  cases e : V a with
  | some v =>
    rw [ro_some _ e, ro_some _ ((hV.same a ha).symm.trans e)]
    exact Coupled.pure ⟨rfl, trivial, hV⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((hV.same a ha).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    exact ⟨rfl, trivial, by convert hV.fresh ha e v⟩
end

/-- A read of the tables, by honest code or the adversary, in games 2 and 3. A stream is read only at a dealt address. -/
theorem look_couples (z : Seeds p.N π) (ν : ℕ → Digest) {m m' : Mem p π} {s : State p π} (hs : m.state = s) (hs' : m'.state = s)
    (ho : m.opened = m'.opened) {D : Digest → Party p → Prop} (hD : ∀ sid i, Dealt s sid i → D sid i) (all : Prop) (x : In p π)
    (hx : ∀ k sid i l, x = .stream k sid i l → all → i ∈ p.C ∨ D sid i) {U U' : Part p π} (h : Match D m'.streams U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match D m'.streams r.2 r'.2) 1 0
      (lawWith (ro law₂) (look z ν all False m x) U) (lawWith (ro law₂) (look z ν all True m' x) U') := by
  by_cases e : ∀ k sid i l, x ≠ .stream k sid i l
  · rw [look_same z ν (hs.trans hs'.symm) ho all False True e]; exact match_runs (open_look z ν all True m' e) h
  push Not at e
  obtain ⟨k, sid, i, l, rfl⟩ := e
  have hx := hx k sid i l rfl
  unfold look
  simp only [Mem.Shown, hs, hs', ho, if_false, if_true]
  split_ifs with hc
  · have hd : D sid i := by
      rcases hc.2 with ha | ⟨hd, -⟩
      · exact (hx ha).resolve_left hc.1
      · exact hD _ _ hd
    obtain ⟨K, hK, hw⟩ := h.dealt sid i hc.1 hd
    have hK₂ : U (KE (sid, i)) = some K := (h.same _ (nh_key _)).trans hK
    simp only [drawn, side, lawWith_seq, lawWith_call]
    rw [ro_some _ hK₂, ro_some _ hK]
    simp only [PMF.pure_bind]
    by_cases ek : K.1 l = k
    · rw [if_pos ek, if_pos ek]
      subst ek
      obtain ⟨w, h1, h2⟩ := hw l
      simp only [priv, side, lawWith_map, lawWith_call]
      rw [ro_some _ h1, ro_some _ h2]
      simp only [PMF.pure_map]
      exact Coupled.pure ⟨rfl, h⟩
    · simp only [if_neg ek]; exact match_runs (open_pub _) h
  · exact match_runs (open_pub _) h
end Gyre.Keyed.Typed.Lifted
