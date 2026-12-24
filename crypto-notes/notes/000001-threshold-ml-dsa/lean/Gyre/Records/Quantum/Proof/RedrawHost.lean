import Gyre.Records.Quantum.Proof.RedrawBase
/-! # Games 2 and 3 read alike while their tables match

The tables of game 2 and game 3 agree except at streams and gifts in the table of honest code. There game 2 holds what game 3 shows after it
inlays the points of the dealer's polynomials and items, or takes away the noted share. Each read then gives equal answers and keeps the
tables matched. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The place of a stream and of a gift in the table of honest code, and of the keys of an address. -/
abbrev PS (k : Key) (sid : Digest) (i l : ℕ) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inl (.stream k sid i l)))
abbrev PG (K : Key) (ct : π.kem.CT) (sid V : Digest) (i j : ℕ) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inl (.give K ct sid V i j)))
abbrev KE (a : Address) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inr a))
/-- The inputs whose private values the two games show in different ways. -/
def Mended : In p π → Prop | .stream .. | .give .. => True | _ => False
def Hid (e : Late.In (kinds p π) ⊕ Side p π) : Prop := ∃ x, e = .inr (.inr (.inl x)) ∧ Mended x
/-- A stream with the points of its address inlaid, and a stream less a share. -/
def mendS (st : ℕ × (ℕ → Option (Rows p Fq))) (l : ℕ) : Long → Long := (st.2 l).elim id (inlay st.1)
def less (v : Vec 5 Fq) (w : Long) : Long := fun c => w c - nth v c
/-- The tables of game 2 (`U`) and game 3 (`U'`). Streams are read only at dealt addresses, and those with points are drawn. -/
structure Match (D : Address → Prop) (st : Address → ℕ × (ℕ → Option (Rows p Fq))) (gf : Address → ℕ → π.kem.CT → Vec 5 Fq)
    (U U' : Part p π) : Prop where
  same : ∀ e, ¬ Hid e → U e = U' e
  free : ∀ k sid i l, ¬ D (sid, i) → U' (PS k sid i l) = none
  stream : ∀ k sid i l, U (PS k sid i l) = (U' (PS k sid i l)).map (mendS (st (sid, i)) l)
  full : ∀ sid i l, D (sid, i) → ((st (sid, i)).2 l).isSome → ∃ K, U' (KE (sid, i)) = some K ∧ U' (PS (nth K l) sid i l) ≠ none
  give : ∀ K ct sid V i j, U (PG K ct sid V i j) = (U' (PG K ct sid V i j)).map (less (gf (sid, i) j ct))

theorem nh_inl (x : Late.In (kinds p π)) : ¬ Hid (.inl x : Late.In (kinds p π) ⊕ Side p π) := fun ⟨_, e, _⟩ => by cases e
theorem nh_adv (x : In p π) : ¬ Hid (.inr (.inl x) : Late.In (kinds p π) ⊕ Side p π) := fun ⟨_, e, _⟩ => by cases e
theorem nh_key (a : Address) : ¬ Hid (KE (p := p) (π := π) a) := fun ⟨_, e, _⟩ => by cases e
theorem nh_priv {x : In p π} (hx : ¬ Mended x) : ¬ Hid (.inr (.inr (.inl x)) : Late.In (kinds p π) ⊕ Side p π) :=
  fun ⟨_, e, h⟩ => by cases e; exact hx h
/-- A program on the tables that reads no stream and no gift of honest code. -/
abbrev Open {β : Type} (c : Tabs p π β) : Prop := Path (fun e => ¬ Hid e) (fun _ _ => True) (fun _ => True) c
theorem open_call {e : Late.In (kinds p π) ⊕ Side p π} (h : ¬ Hid e) : Open (call (R := Two Late.In.Out Side.Out) e) := ⟨h, fun _ _ => trivial⟩
theorem open_drawn (a : Address) : Open (drawn (p := p) (π := π) a) := (open_call (nh_key a)).map fun _ _ => trivial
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
theorem open_look (honest all inlaid : Prop) (m : Mem p π) {x : In p π} (hx : ¬ Mended x) : Open (look z ν honest all inlaid m x) := by
  cases x with
  | stream | give => exact (hx trivial).elim
  | mask =>
    unfold look; dsimp only; split
    · exact open_call (nh_priv id)
    · exact open_pub _
  | kappa | half | tagKey =>
    unfold look; dsimp only
    refine iteInduction (motive := Open) (fun _ => (open_drawn _).bind fun _ _ => ?_) fun _ => open_pub _
    split
    · exact (open_call (nh_priv id)).map fun _ _ => trivial
    · exact open_pub _
  | tag =>
    unfold look; dsimp only
    refine iteInduction (motive := Open) (fun _ => (open_drawn _).bind fun _ _ => (open_call (nh_priv id)).bind fun _ _ => ?_) fun _ => open_pub _
    split
    · exact open_call (nh_priv id)
    · exact open_pub _
  | pad k sid i l d b =>
    unfold look; dsimp only
    by_cases h : b < p.N + 1 ∧ i ≠ l ∧ (l ≤ p.T ∧ if honest then m.Dealt sid i else all ∨ m.Shown sid i l) ∧
      (i ≤ p.T ∧ if honest then m.Dealt sid l else all ∨ m.Shown sid l i)
    · rw [dif_pos h]
      refine (open_drawn _).bind fun _ _ => (open_call (nh_priv id)).bind fun _ _ =>
        (open_drawn _).bind fun _ _ => (open_call (nh_priv id)).bind fun _ _ => ?_
      split
      · unfold column; exact Path.each' fun _ => open_call (nh_inl _)
      · exact open_pub _
    · rw [dif_neg h]; exact open_pub _
  | nonce => trivial
  | coin => exact open_pub _
  | hash => exact open_pub _
theorem look_same {m m' : Mem p π} (hd : m.dealt = m'.dealt) (ho : m.opened = m'.opened) (honest all inlaid inlaid' : Prop)
    {x : In p π} (hx : ¬ Mended x) : look z ν honest all inlaid m x = look z ν honest all inlaid' m' x := by
  cases x
  case stream | give => exact (hx trivial).elim
  all_goals simp only [look, Mem.Shown, Mem.Dealt, hd, ho]
  all_goals congr
/-- Only honest code reads a gift in its own table, and only at a hidden key. -/
theorem look_gives (honest inlaid : Prop) (m : Mem p π) (x : In p π) :
    Path (fun e => ∀ K ct sid V i j, e = PG K ct sid V i j → x = .give K ct sid V i j ∧ honest ∧ secret z ct = some K) (fun _ _ => True)
      (fun _ => True) (look z ν honest False inlaid m x) := by
  have op {β : Type} {c : Tabs p π β} (h : Open c) : Path (fun e => ∀ K ct sid V i j, e = PG K ct sid V i j →
      x = .give K ct sid V i j ∧ honest ∧ secret z ct = some K) (fun _ _ => True) (fun _ => True) c :=
    h.mono (fun _ h _ _ _ _ _ _ e => (h ⟨_, e, trivial⟩).elim) fun _ => id
  by_cases hx : Mended x
  swap; · exact op (open_look z ν _ _ _ m hx)
  cases x with
  | stream =>
    unfold look; dsimp only
    refine path_ite (fun _ => Path.bind (op (open_drawn _)) fun _ _ => ?_) fun _ => op (open_pub _)
    split
    · exact (Path.call (by intro _ _ _ _ _ _ e; cases e)).map fun _ _ => trivial
    · exact op (open_pub _)
  | give =>
    unfold look; dsimp only; split
    · next h => exact (Path.call (by intro _ _ _ _ _ _ e; cases e; exact ⟨rfl, h.1.resolve_right id, h.2⟩)).map fun _ _ => trivial
    · exact op (open_pub _)
  | _ => exact hx.elim
end

section
variable {D : Address → Prop} {st : Address → ℕ × (ℕ → Option (Rows p Fq))} {gf : Address → ℕ → π.kem.CT → Vec 5 Fq} {U U' : Part p π}
/-- Values drawn at a place that no table held keep the tables matched. -/
theorem Match.fresh (h : Match D st gf U U') {a : Late.In (kinds p π) ⊕ Side p π} (e : U' a = none)
    (v v' : Two Late.In.Out Side.Out a) (h₁ : ¬ Hid a → v = v') (h₂ : ∀ k sid i l, a = PS k sid i l → D (sid, i))
    (h₃ : ∀ k sid i l, a ≠ PS k sid i l ∨
      update U a (some v) (PS k sid i l) = (update U' a (some v') (PS k sid i l)).map (mendS (st (sid, i)) l))
    (h₄ : ∀ K ct sid V i j, a ≠ PG K ct sid V i j ∨
      update U a (some v) (PG K ct sid V i j) = (update U' a (some v') (PG K ct sid V i j)).map (less (gf (sid, i) j ct))) :
    Match D st gf (update U a (some v)) (update U' a (some v')) := by
  refine ⟨fun b hb => ?_, fun k sid i l hk => ?_, fun k sid i l => ?_, fun sid i l hd hl => ?_, fun K ct sid V i j => ?_⟩
  · by_cases eb : b = a
    · subst eb; simp [h₁ hb]
    · rw [update_of_ne eb, update_of_ne eb]; exact h.same b hb
  · rw [update_of_ne fun e' => hk (h₂ _ _ _ _ e'.symm)]; exact h.free _ _ _ _ hk
  · by_cases eb : PS k sid i l = a
    · exact (h₃ k sid i l).resolve_left fun c => c eb.symm
    · rw [update_of_ne eb, update_of_ne eb]; exact h.stream ..
  · obtain ⟨K, hK, hw⟩ := h.full sid i l hd hl
    refine ⟨K, by rw [update_of_ne fun e' => by subst e'; rw [e] at hK; cases hK]; exact hK, ?_⟩
    rw [update_of_ne fun e' => by subst e'; exact hw e]; exact hw
  · by_cases eb : PG K ct sid V i j = a
    · exact (h₄ K ct sid V i j).resolve_left fun c => c eb.symm
    · rw [update_of_ne eb, update_of_ne eb]; exact h.give ..
/-- A program that reads no stream and no gift of honest code runs alike on matched tables. -/
theorem match_runs {β : Type} {c : Tabs p π β} (hc : Open c) (h : Match D st gf U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Match D st gf r.2 r'.2) 1 0 (lawWith (ro law₂) c U) (lawWith (ro law₂) c U') := by
  refine (Path.couples (Rel := Match D st gf) (fun a V V' ha hV => ?_) hc h).mono (fun _ _ h => ⟨h.1, h.2.2⟩) le_rfl le_rfl
  cases e : V a with
  | some v =>
    rw [ro_some _ e, ro_some _ ((hV.same a ha).symm.trans e)]
    exact Coupled.pure ⟨rfl, trivial, hV⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((hV.same a ha).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    exact ⟨rfl, trivial, by
      convert hV.fresh ((hV.same a ha).symm.trans e) v v (fun _ => rfl) (fun _ _ _ _ c => (ha ⟨_, c, trivial⟩).elim)
        (fun _ _ _ _ => .inl fun c => ha ⟨_, c, trivial⟩) fun _ _ _ _ _ _ => .inl fun c => ha ⟨_, c, trivial⟩⟩
/-- A uniform stream less a share is uniform. -/
theorem couple_less (v : Vec 5 Fq) : Coupled (fun y w => y = less v w) 1 0 (unif Long) (unif Long) := by
  have e : less v = Equiv.subRight (G := Long) fun c => nth v c.val := by funext w c; simp only [less, Equiv.subRight_apply, Pi.sub_apply]
  have := Coupled.of_eq (p := (unif Long).map id) (p' := (unif Long).map (less v))
    (by rw [PMF.map_id, e, unif_map_equiv])
  exact (Coupled.of_map this).mono (fun _ _ e => e) le_rfl le_rfl
/-- A read of a gift. -/
theorem give_couples (h : Match D st gf U U') (K ct sid V i j) :
    Coupled (fun r r' => r.1 = less (gf (sid, i) j ct) r'.1 ∧ Match D st gf r.2 r'.2) 1 0
      (ro law₂ (PG K ct sid V i j) U) (ro law₂ (PG K ct sid V i j) U') := by
  have g := h.give K ct sid V i j
  cases e : U' (PG K ct sid V i j) with
  | some w => rw [e] at g; rw [ro_some _ e, ro_some _ g]; exact Coupled.pure ⟨rfl, h⟩
  | none =>
    rw [e] at g; rw [ro_none _ e, ro_none _ g]
    refine Coupled.map ((couple_less (gf (sid, i) j ct)).mono ?_ le_rfl le_rfl)
    rintro _ w rfl
    refine ⟨rfl, ?_⟩
    convert h.fresh e (less (gf (sid, i) j ct) w) w (fun c => (c ⟨_, rfl, trivial⟩).elim) (fun _ _ _ _ c => by cases c)
      (fun _ _ _ _ => .inl fun c => by cases c) fun K' ct' sid' V' i' j' => ?_
    by_cases c : (PG K ct sid V i j : Late.In (kinds p π) ⊕ Side p π) = PG K' ct' sid' V' i' j'
    · cases c; exact .inr (by simp)
    · exact .inl c
/-- A read of a stream at a dealt address and at its key. -/
theorem stream_couples (h : Match D st gf U U') {sid i K} (hd : D (sid, i)) (hK : U' (KE (sid, i)) = some K) (l) :
    Coupled (fun r r' => r.1 = mendS (st (sid, i)) l r'.1 ∧ Match D st gf r.2 r'.2) 1 0
      (ro law₂ (PS (nth K l) sid i l) U) (ro law₂ (PS (nth K l) sid i l) U') := by
  have g := h.stream (nth K l) sid i l
  cases e : U' (PS (nth K l) sid i l) with
  | some w => rw [e] at g; rw [ro_some _ e, ro_some _ g]; exact Coupled.pure ⟨rfl, h⟩
  | none =>
    rw [e] at g; rw [ro_none _ e, ro_none _ g]
    have n : mendS (st (sid, i)) l = id := by
      unfold mendS
      cases c : (st (sid, i)).2 l with
      | none => rfl
      | some v =>
        obtain ⟨K', hK', hw⟩ := h.full sid i l hd (by rw [c]; rfl)
        cases hK.symm.trans hK'; exact (hw e).elim
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro w _ rfl
    refine ⟨by rw [n]; rfl, ?_⟩
    convert h.fresh e w w (fun _ => rfl) (fun _ _ _ _ c => by cases c; exact hd) (fun k' sid' i' l' => ?_)
      fun _ _ _ _ _ _ => .inl fun c => by cases c
    by_cases c : (PS (nth K l) sid i l : Late.In (kinds p π) ⊕ Side p π) = PS k' sid' i' l'
    · cases c; exact .inr (by simp [n])
    · exact .inl c
end

/-- The addresses that have dealt. -/
def DealtAt (m : Mem p π) (a : Address) : Prop := m.Dealt a.1 a.2
/-- The tables match for the memory of game 3. -/
abbrev Matches (m : Mem p π) := Match (DealtAt m) m.streams m.gifts
/-- The read of the keys of an address leaves them in the table. -/
theorem drawn_sets (a : Address) (U : Part p π) : ∀ r ∈ (lawWith (ro law₂) (drawn a) U).support, ∃ K, r.2 (KE a) = some K ∧ r.1 = nth K := by
  intro r hr
  rw [drawn, lawWith_map, side, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨y.1, by simpa using congrFun (mem_ro law₂ hy).1 (KE a), rfl⟩
/-- A read of the tables, by honest code or the adversary, in games 2 and 3. -/
theorem look_couples (z : Seeds p.N π) (ν : ℕ → Digest) {m m' : Mem p π} (hd : m.dealt = m'.dealt) (ho : m.opened = m'.opened)
    (honest : Prop) (x : In p π) {U U' : Part p π} (h : Matches m' U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Matches m' r.2 r'.2) 1 0
      (lawWith (ro law₂) (look z ν honest False False m x) U) (lawWith (ro law₂) (look z ν honest False True m' x) U') := by
  by_cases e : Mended x
  swap; · rw [look_same z ν hd ho honest False False True e]; exact match_runs (open_look z ν _ _ _ m' e) h
  cases x with
  | stream k sid i l =>
    unfold look
    simp only [Mem.Shown, Mem.Dealt, hd, ho, if_false, if_true]
    refine iteInduction (motive := fun c => Coupled _ 1 0 (lawWith _ c U) _) (fun hc => ?_) fun hc => ?_
    swap; · rw [if_neg hc]; exact match_runs (open_pub _) h
    rw [if_pos hc, lawWith_seq, lawWith_seq]
    have dd : DealtAt m' (sid, i) := by
      have := hc.2
      split at this
      · exact this
      · obtain ⟨x, h1, h2, -⟩ := this.resolve_left id; exact ⟨x, h1, h2⟩
    refine Coupled.then' (Coupled.supp (match_runs (open_drawn (sid, i)) h)) ?_
    rintro ⟨k₁, V⟩ ⟨_, V'⟩ ⟨⟨rfl, hV⟩, -, hs⟩
    obtain ⟨K, hK, rfl⟩ := drawn_sets _ _ _ hs
    dsimp only at hK hV ⊢
    split
    · next ek =>
      subst ek
      simp only [priv, side, lawWith_map, lawWith_call]
      exact Coupled.map ((stream_couples hV dd hK l).mono (fun _ _ c => c) le_rfl le_rfl)
    · exact match_runs (open_pub _) hV
  | give K ct sid V i j =>
    unfold look
    simp only [if_false, if_true]
    split
    · simp only [priv, side, lawWith_map, lawWith_call]
      exact Coupled.map ((give_couples h K ct sid V i j).mono (fun _ _ c => c) le_rfl le_rfl)
    · exact match_runs (open_pub _) h
  | _ => exact e.elim
end Gyre.Records.Typed.Lifted.Redraw
