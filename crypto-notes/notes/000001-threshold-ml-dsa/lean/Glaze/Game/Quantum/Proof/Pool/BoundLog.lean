import Glaze.Game.Quantum.Proof.Pool.BoundDesk
import Glaze.Game.Quantum.Databases.Main
/-! # A raised flag shows in each database that holds the queries -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Binding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Paid)
open Sides (Hosts Obeys)
open scoped ENNReal
open Databases (noted)
section General
variable {P Q Q₀ C T X Y W α β γ σ : Type} {RP : P → Type} {R : Q → Type} {R₀ : Q₀ → Type} {S : Regs}
/-- The extractions and the queries so far. -/
abbrev Logs (C T Y : Type) := List (T × Option C) × List (C × Y)
def logged : (x : Call C T Q) → x.Reply Y R → Logs C T Y → Logs C T Y
  | .hash c, y, g => (g.1, (c, y) :: g.2) | .extract t, c, g => ((t, c) :: g.1, g.2) | .other _, _, g => g
abbrev Keeps (E : α → Logs C T Y → Prop) (p : Extract.Code C T Y R α) (g : Logs C T Y) : Prop := Obeys (fun _ _ => True) logged E p g
theorem keeps_any {I : Logs C T Y → Prop} (up : ∀ (x : Call C T Q) (r : x.Reply Y R) g, I g → I (logged x r g)) (p : Extract.Code C T Y R α) {g} (h : I g) :
    Keeps (fun _ => I) p g := by
  induction p generalizing g with
  | ret a => exact h
  | draw l k ih => exact fun b _ => ih b h
  | ask x k ih => exact ⟨trivial, fun r => ih r (up x r g h)⟩
theorem keeps_serve {h : (x : Q₀) → σ → Extract.Code C T Y R (R₀ x × σ)} {J : σ → Logs C T Y → Prop}
    (step : ∀ x s g, J s g → Keeps (fun r => J r.2) (h x s) g) (p : Prog Q₀ R₀ α) {s g} (j : J s g) : Keeps (fun r => J r.2) (p.serve h s) g := by
  induction p generalizing s g with
  | ret a => exact j
  | draw l k ih => exact fun b _ => ih b j
  | ask x k ih => exact (step x s g j).bind fun r _ j => ih r.1 j
variable {E : β × List (T × Option C) × List (C × Y) × List (X × W) → Prop}
theorem ends_after {I : α → Logs C T Y → Prop} {p : Extract.Code C T Y (Two R fun _ : X => W) α} {k : α → Databases.Twofold S C T Y X W R β} {g}
    (h : Keeps I p g) (next : ∀ a g G, I a g → Extract.Ends E (noted (k a) g.1 g.2 G)) (G) : Extract.Ends E (noted (_root_.Quantum.after p k) g.1 g.2 G) := by
  induction p generalizing g G with
  | ret a => exact next a g G h
  | draw l f ih => exact fun b hb => ih b (h b hb) G
  | ask x f ih => rcases x with c | t | x | x <;> exact fun r => ih r (h.2 r) _
theorem ends_serve {F : Extract.Front RP α C T Y (Two R fun _ : X => W) β} {J : F.σ → Logs C T Y → Prop}
    (step : ∀ x s g, J s g → Keeps (fun r => J r.2) (F.host x s) g) (last : ∀ a s g, J s g → Keeps (fun b g => ∀ G, E (b, g.1, g.2, G)) (F.last a s) g)
    (t : Tree S P RP α) {s g} (j : J s g) (G) : Extract.Ends E (noted (t.serve F.host F.last s) g.1 g.2 G) := by
  induction t generalizing s g G with
  | ret a => exact ends_after (k := .ret) (last a s g j) (fun _ _ G h => h G) G
  | draw l k ih => exact fun b _ => ih b j G
  | ask x k ih => exact ends_after (step x s g j) (fun r _ G h => ih r.1 h G) G
  | act m op k ih => exact fun i => ih i j G
  | layer l f k ih => exact ih j G
theorem ends_imp {E E' : α → Prop} {t : Tree S Q R α} (h : Extract.Ends E t) (i : ∀ a, E a → E' a) : Extract.Ends E' t := by
  induction t with
  | ret a => exact i a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
  | act m op k ih => exact fun j => ih j (h j)
  | layer l f k ih => exact ih h
variable [Fintype C] [LinearOrder C] {mark : C → Y → T} {D : Extract.DB C Y}
theorem first_some {c y} (h : D c = some y) : ∃ c' y', Extract.first mark (mark c y) D = some c' ∧ D c' = some y' ∧ mark c' y' = mark c y := by
  obtain ⟨c', e⟩ := Finset.min_of_mem (s := univ.filter fun x => ∃ v, D x = some v ∧ mark x v = mark c y) (a := c) (mem_filter.2 ⟨mem_univ _, y, h, rfl⟩)
  obtain ⟨y', hy, same⟩ := (mem_filter.1 (Finset.mem_of_min e)).2
  exact ⟨c', y', e, hy, same⟩
theorem first_congr {D' : Extract.DB C Y} {t} (h : ∀ c, (∃ y, D c = some y ∧ mark c y = t) ↔ ∃ y, D' c = some y ∧ mark c y = t) :
    Extract.first mark t D = Extract.first mark t D' := congrArg Finset.min (filter_congr fun c _ => h c)
end General
variable {Γ : Setting} {α Z Q : Type} {V : Z → Type} {R : Q → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} (T : Label Γ → Dig)

/-- An entry holds the honest commitment of its label, two entries have one value, or an extraction would now give another point. -/
def Spoilt (E : List ((Label Γ × Dig) × Option (Cell₂ Γ))) (D : Extract.DB (Cell₂ Γ) Dig) : Prop :=
  (∃ c, D c = some (T c.1)) ∨ (∃ c c' y, c ≠ c' ∧ D c = some y ∧ D c' = some y) ∨ ∃ e ∈ E, Extract.first mark₂ e.1 D ≠ e.2
structure Sound (b : Bureau Γ) (g : Logs (Cell₂ Γ) (Label Γ × Dig) Dig) : Prop where
  made : ∀ h v, b.made h = some v → v = T h
  opened : ∀ h o, b.opened h = some o → b.made h = some o.2.2
  found : ∀ t y, b.found t = some y → ∃ c, (t, c) ∈ g.1 ∧ y = c.map (·.2)
  bad : b.bad → ∀ D, (∀ v ∈ g.2, D v.1 = some v.2) → Spoilt T g.1 D
variable {T} {b : Bureau Γ} {g : Logs (Cell₂ Γ) (Label Γ × Dig) Dig}
theorem Sound.up (x : Call (Cell₂ Γ) (Label Γ × Dig) Q) (r : x.Reply Dig R) (g) (h : Sound T b g) : Sound T b (logged x r g) := by
  cases x with
  | hash c => exact ⟨h.1, h.2, h.3, fun u D v => h.4 u D fun y hy => v y (List.mem_cons_of_mem _ hy)⟩
  | extract t =>
    exact ⟨h.1, h.2, fun t y u => let ⟨c, m, e⟩ := h.3 t y u; ⟨c, List.mem_cons_of_mem _ m, e⟩,
      fun u D v => (h.4 u D v).imp_right (.imp_right fun ⟨e, m, w⟩ => ⟨e, List.mem_cons_of_mem _ m, w⟩)⟩
  | other => exact h
theorem Sound.any (h : Sound T b g) (p : On Γ R α) : Keeps (fun _ => Sound T b) p g := keeps_any Sound.up p h
/-- A query that raises the flag. -/
theorem Sound.hit (h : Sound T b g) {c : Cell₂ Γ} {v : Dig} (u : b.made c.1 = some v ∨ ∃ y ∈ b.found (c.1, v), y ≠ some c.2) {D}
    (held : D c = some v) : Spoilt T g.1 D := by
  rcases u with u | ⟨y, u, ne⟩
  · exact .inl ⟨c, h.made _ _ u ▸ held⟩
  obtain ⟨c', m, rfl⟩ := h.found _ _ u
  obtain ⟨c'', y, e, hy, same⟩ := first_some (mark := mark₂) held
  by_cases eq : c'' = c
  · exact .inr (.inr ⟨_, m, fun w => ne (by rw [show c' = some c from w.symm.trans (e.trans (congrArg _ eq))]; rfl)⟩)
  · exact .inr (.inl ⟨c'', c, v, eq, (show y = v from (Prod.ext_iff.1 same).2) ▸ hy, held⟩)
variable {G : (y : Base Γ Z) → Ground V y}
/-- The desk at the tables T and G. -/
abbrev fixedAt (C : Finset (Party Γ.ρ)) (R : Q → Type) (T : Label Γ → Dig) (G : (y : Base Γ Z) → Ground V y) : Desk Γ V R :=
  noting C (fun h => pure (T h)) fun y => pure (G y)
theorem keeps_commitment (h : Sound T b g) (l x salt) : Keeps (fun v g => Sound T b g ∧ (b.opened l = some (salt, x, v) ∨
      ((l, x, if ∃ o ∈ b.opened l, o.1 = salt then none else some salt), v) ∈ g.2))
    ((lifted (V := V) (b.commitment l x salt)).via (route (R := R) fun y => pure (G y))) g := by
  have cell (o) (e : o = if ∃ o ∈ b.opened l, o.1 = salt then none else some salt) : Keeps (fun v g => Sound T b g ∧ (b.opened l = some (salt, x, v) ∨
      ((l, x, if ∃ o ∈ b.opened l, o.1 = salt then none else some salt), v) ∈ g.2)) (call (R := Call.Reply Dig R) (.hash (l, x, o)) : On Γ R Dig) g :=
    ⟨trivial, fun v => ⟨h.up (R := R) (.hash (l, x, o)) v g, .inr (e ▸ List.mem_cons_self)⟩⟩
  unfold Lists.commitment
  dsimp only
  generalize e : Option.filter _ _ = o
  rcases o with _ | o
  · exact cell _ (if_neg fun ⟨o, m, s⟩ => by simp [show b.opened l = some o from m, s] at e).symm
  obtain ⟨m, s⟩ := Option.filter_eq_some_iff.1 e
  rw [Option.elim_some]
  by_cases c : o.2.1 = x
  · rw [if_pos c]; exact ⟨h, .inl (by rw [m, ← c, ← of_decide_eq_true s])⟩
  · rw [if_neg c]; exact cell _ (if_pos ⟨o, m, of_decide_eq_true s⟩).symm
theorem keeps_look (h : Sound T b g) (l x salt) :
    Keeps (fun r => Sound T r.2) ((b.look (V := V) 4 l x salt).via (route (R := R) fun y => pure (G y))) g := by
  rw [Bureau.look, via_map]
  refine .map ((keeps_commitment h l x salt).imp fun v g ⟨h, m⟩ => ⟨h.1, h.2, h.3, fun u D w => u.elim (h.4 · D w) fun u => m.elim (fun m => ?_) fun m =>
    h.hit (c := (l, x, _)) (u.2.imp (·.1) (·.2)) (w _ m)⟩)
  exact (u.2.elim (·.2 m) fun u => u.1 (h.2 _ _ m)).elim
theorem keeps_show (h : Sound T b g) (l) : Keeps (fun r => Sound T r.2) ((b.show (V := V) 4 l).via (route (R := R) fun y => pure (G y))) g := by
  simp only [Bureau.show, via_map]
  refine .map ((h.any _).imp fun r g h => ⟨h.1, fun l' o u => ?_, h.3, fun u => h.4 (u.resolve_right fun u => absurd u.1 (by decide))⟩)
  simp only [show 2 ≤ 4 by decide, if_true] at u
  by_cases c : l' = l
  · subst c
    rw [update_self, Option.map_eq_some_iff] at u
    obtain ⟨v, e, rfl⟩ := u; exact e
  · exact h.2 _ _ (by rwa [update_of_ne c] at u)
theorem keeps_plain (x) (h : Sound T b g) (ne : ∀ l y, x ≠ .inr (.inr (.inl (.make l y)))) :
    Keeps (fun r => Sound T r.2) ((Bureau.serve (V := V) C 4 x b).via (route (R := R) fun y => pure (G y))) g := by
  have pad (i l z) {β : Type} (e : ∀ k, (z k).Ans = β) :
      Keeps (fun r => Sound T r.2) ((Bureau.pad (V := V) C 4 b i l z e).via (route (R := R) fun y => pure (G y))) g := by
    unfold Bureau.pad; split_ifs
    · cases Bureau.pairs b (z 0)
      exacts [fun _ _ => ⟨h.1, h.2, h.3, h.4⟩, h]
    · rw [via_map]; exact .map (h.any _)
  have plain {β γ : Type} (p : Work V Γ β) (f : β → γ × Bureau Γ) (u : ∀ v g, Sound T b g → Sound T (f v).2 g) :
      Keeps (fun r => Sound T r.2) ((f <$> p).via (route (R := R) fun y => pure (G y))) g := by
    rw [via_map]; exact .map ((h.any _).imp u)
  rcases x with ⟨id, i, l, n⟩ | x | x | x
  · rw [Bureau.serve]; split_ifs; exacts [h, pad ..]
  · cases x <;> rw [Bureau.serve]
    · exact plain _ _ fun _ _ h => h
    · exact plain _ _ fun _ _ h => h
    · exact h
    · split_ifs; exacts [h, plain _ _ fun _ _ h => ⟨h.1, h.2, h.3, h.4⟩, plain _ _ fun _ _ h => h]
    · split_ifs; exacts [h, pad ..]
    · split_ifs; exacts [h, pad ..]
  · cases x with
    | ask z => exact keeps_look h ..
    | make l x => exact absurd rfl (ne _ _)
    | «show» l => exact keeps_show h _
    | seen => exact h
  · cases x
    exacts [plain _ _ fun _ _ h => h, h, h]
theorem keeps_bureau (x b g) (h : Sound T b g) : Keeps (fun r => Sound T r.2) ((fixedAt C R T G).serve x b) g := by
  by_cases c : ∃ l y, x = .inr (.inr (.inl (.make l y)))
  · obtain ⟨l, x, rfl⟩ := c
    refine ⟨fun l' v u => ?_, fun l' o u => ?_, h.3, fun u => h.4 (u.resolve_right fun u => absurd u.1 (by decide))⟩ <;> by_cases c : l' = l
    · subst c; exact (Option.some.inj ((update_self l' _ (Bureau.toLists b).made).symm.trans u)).symm
    · exact h.1 _ _ ((update_of_ne c ..).symm.trans u)
    · subst c; exact (update_self ..).trans (congrArg some (h.1 _ _ (h.2 _ _ u)).symm)
    · exact (update_of_ne c ..).trans (h.2 _ _ u)
  · rw [((serve_noting x b).resolve_left c).1]; exact keeps_plain x h fun l y e => c ⟨l, y, e⟩
theorem keeps_hold (k id S cms) (h : Sound T b g) : Keeps (Sound T) ((fixedAt C R T G).hold k id S cms b) g := by
  show Keeps _ ((b.hold 4 k id S cms).via _) g
  simp only [Bureau.hold, show 3 ≤ 4 by decide, if_true]
  generalize S.toList = L
  induction L generalizing b g with
  | nil => exact h
  | cons l L ih =>
    rw [List.foldlM_cons, via_bind]
    refine Obeys.bind (E := Sound T) ?_ fun _ _ h => ih h
    unfold Lists.find; split_ifs
    · exact ⟨h.1, h.2, h.3, h.4⟩
    · refine ⟨trivial, fun c => ?_⟩
      have u := h.up (R := R) (.extract ((k, id, l), cms l)) c g
      refine ⟨u.1, u.2, fun t y e => ?_, u.4⟩
      by_cases s : t = ((k, id, l), cms l)
      · subst s; exact ⟨c, List.mem_cons_self, (Option.some.inj ((update_self ((k, id, l), cms l) _ b.found).symm.trans e)).symm⟩
      · exact u.3 _ _ ((update_of_ne s ..).symm.trans e)
theorem keeps_opening (k w id i) (h : Sound T b g) : Keeps (fun r => Sound T r.2) ((fixedAt C R T G).opening k w id i b) g := by
  show Keeps _ ((b.show 4 (kind k, id, i) >>= fun r => (r.1, ·) <$> settle 4 k w id r.2).via _) g
  simp only [settle_low le_rfl, via_bind, map_pure, via_pure]
  exact (keeps_show h _).bind fun _ _ h => h
theorem keeps_middle (x s g) (h : Sound T s.2.2 g) : Keeps (fun r => Sound T r.2.2.2) ((fixedAt C R T G).middle C Qa Qr x s) g := by
  have through (x s g) (h : Sound T s.2.2 g) : Keeps (fun r => Sound T r.2.2.2) ((fixedAt C R T G).through C Qa Qr x s) g :=
    .map (keeps_serve (J := Sound T) keeps_bureau _ h)
  rcases x with x | y
  swap
  · exact .map (h.any _)
  have plain := through x s g h
  cases x with
  | ora z => exact .map (h.any _)
  | ora₂ z => exact .map (h.any _)
  | pool i tr id x =>
    rw [Desk.middle]
    rcases s.1.seats i id with _ | p
    · exact h
    rw [Option.elim_some]
    cases x <;> dsimp only <;> try split
    case pool2.isTrue => exact .map ((keeps_hold _ _ _ _ h).bind fun _ _ h => (keeps_hold _ _ _ _ h).bind fun _ _ h => keeps_opening _ _ _ _ h)
    case pool4.isTrue => exact .map (keeps_opening _ _ _ _ h)
    case pool6.isTrue => exact (keeps_hold _ _ _ _ h).bind fun t _ h => through (.pool i tr id _) (s.1, s.2.1, t) _ h
    case pool3.isTrue | pool5.isTrue | pool7.isTrue => exact through (.pool i tr id _) _ _ h
    all_goals exact h
  | _ => exact plain
/-- On each branch, a raised flag spoils each database that holds the queries. -/
theorem ends_flag {X W : Type} (u : Setup Γ) (𝒜 : Quantal (scheme₂ Γ) V) (i) : Extract.Ends (fun r => r.1 → ∀ D, (∀ v ∈ r.2.2.1, D v.1 = some v.2) → Spoilt T r.2.1 D)
    (noted (((fixedAt C (Two R fun _ : X => W) T G).world C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u).player 𝒜 i) [] [] []) := by
  have start : Sound T (opens C 4 u) ([], []) := ⟨fun _ _ e => (Option.some_ne_none _ e.symm).elim, fun _ _ e => (Option.some_ne_none _ e.symm).elim,
    fun _ _ e => (Option.some_ne_none _ e.symm).elim, fun u => absurd u.1 (by decide)⟩
  refine ends_serve (F := (fixedAt C (Two R fun _ : X => W) T G).world C Qa Qs Qr (opens C 4 u) (fun _ b => Bureau.bad b) u)
    (J := fun s => Sound T s.2.2.2) (g := ([], [])) (fun x s g h => ?_) (fun f s g h => .map ((h.any _).imp fun _ _ h _ => h.4)) (𝒜.tree i) (s := Extract.Front.start _)
    start _
  rcases x with x | z
  exacts [.map (keeps_serve (J := fun s : Up Γ × CoinSt Γ × Bureau Γ => Sound T s.2.2) keeps_middle _ h), .map (h.any _)]

end Glaze.Game.Quantum.Pool.Seeds.Binding
