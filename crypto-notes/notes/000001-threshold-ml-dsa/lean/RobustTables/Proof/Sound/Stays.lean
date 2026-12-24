import RobustTables.Proof.Sound.Parts

/-! # Progress: what stays along a run -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' u'' : Both' Z} {α : Type}

/-! ## What stays -/
theorem Later.refl (s : X.State) : Later s s :=
  ⟨fun _ h => h, subset_rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩
theorem Later.trans {s t w : X.State} (h : Later s t) (h' : Later t w) : Later s w where
  key k e := h'.key k (h.key k e)
  made := h.made.trans h'.made
  names y m e := h'.names y m (h.names y m e)
  points a n := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
    rw [h'.points a (by rw [h.names _ m e]; exact Option.some_ne_none _), h.points a n]
  desk y m e := h'.desk y m (h.desk y m e)
  nonces a m := (h'.nonces a (h.made m)).trans (h.nonces a m)
  kits a m := (h'.kits a (h.made m)).trans (h.kits a m)
  coins a m := (h'.coins a (h.made m)).trans (h.coins a m)
  shifts x y e := h'.shifts x y (h.shifts x y e)
  called j := (h.called j).trans (h'.called j)
  seen j n o e := by
    obtain ⟨o', e', l, c⟩ := h.seen j n o e
    obtain ⟨o'', e'', l', c'⟩ := h'.seen j n o' e'
    exact ⟨o'', e'', l'.trans l, c.trans c'⟩
theorem Sane.plays (k : Sound.Keeps) {ε : ℝ} (fine : X.Fine C C' ε) {A : X.Player α} {a} {s t : X.State} (h : Plays C C' Q key g A s a t) (i : Sane C key s) :
    Sane C key t ∧ Later s t :=
  Path.keeps (I := Sane C key) (L := Later) Later.refl (fun _ _ _ => Later.trans) (k p X C C' Q ε key g fine).2 h i
/-- From the key on, runs keep the facts. -/
theorem Set.runs' (k : Sound.Keeps) (k' : Sound.KeepsNet) {ε : ℝ} (fine : X.Fine C C' ε) {A : X.Office' α} {a} (s : Firm.Set C key g Z u)
    (h : Runs' C C' Q key g Z A u a u') : Firm.Set C key g Z u' ∧ Later u.2 u'.2 ∧ u.1.fixed ⊆ u'.1.fixed ∧ ∀ z, u.1.asked z ≠ none → u'.1.asked z ≠ none := by
  refine Path.keeps (I := Firm.Set C key g Z)
    (L := fun u u' => Later u.2 u'.2 ∧ u.1.fixed ⊆ u'.1.fixed ∧ ∀ z, u.1.asked z ≠ none → u'.1.asked z ≠ none)
    (fun u => ⟨Later.refl _, subset_rfl, fun _ h => h⟩) (fun _ _ _ a b => ⟨a.1.trans b.1, a.2.1.trans b.2.1, fun z h => b.2.2 z (a.2.2 z h)⟩)
    (fun x u r u' d s => ?_) h s
  have n := k' p X C C' Q ε key g Z fine x u r u' d.1 s.sane (by rw [s.key]; exact Option.some_ne_none _) s.named s.net
  have l : Sane C key u'.2 ∧ Later u.2 u'.2 := by
    cases x with
    | inl z => exact Sane.plays k fine d.1 s.sane
    | inr x => rw [d.1.2]; exact ⟨s.sane, Later.refl _⟩
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 s.named
  exact ⟨⟨l.1, n.1, l.2.key _ s.key, by rw [l.2.names _ m e]; exact Option.some_ne_none _⟩, l.2, n.2⟩
theorem Set.runs (k : Sound.Keeps) (k' : Sound.KeepsNet) {ε : ℝ} (fine : X.Fine C C' ε) {A : X.Office α} {a} (s : Firm.Set C key g Z u)
    (h : Runs C C' Q key g Z A u a u') : Firm.Set C key g Z u' ∧ Later u.2 u'.2 ∧ u.1.fixed ⊆ u'.1.fixed ∧ ∀ z, u.1.asked z ≠ none → u'.1.asked z ≠ none :=
  s.runs' k k' fine (runs_plain.2 h)
section Stay
variable {H : Bytes → Out} {V V' : Vault p} {l : Listing p} {e : Name → Vec 5 Fq}
/-- The vault keeps the items of the list and the shifts that were drawn. -/
def Kept (l : Listing p) (V V' : Vault p) : Prop := V'.coins l.coin = V.coins l.coin ∧
  (∀ x ∈ l.positions, V'.nonces x.attempt = V.nonces x.attempt ∧ V'.kits x.kit = V.kits x.kit) ∧ ∀ x y, V.shifts x = some y → V'.shifts x = some y
theorem Beside.kept {l' : Listing p} (h : Beside Z l' u u') (l : Listing p) : Kept l u.2.2.2 u'.2.2.2 := by
  obtain ⟨T, e, ext⟩ := h.vault
  rw [e]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, ext⟩
theorem Quiet.kept (h : Quiet g Z u u') (l : Listing p) : Kept l u.2.2.2 u'.2.2.2 := (h.beside l).kept l
theorem Later.kept {s t : X.State} (h : Later s t) (m : ∀ y ∈ .coin l.coin :: l.items, y ∈ s.2.1.desk.book.made) : Kept l s.2.2 t.2.2 :=
  ⟨h.coins _ (m _ List.mem_cons_self), fun x hx =>
    ⟨h.nonces _ (m _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))),
      h.kits _ (m _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩)))⟩, h.shifts⟩
theorem Kept.shift (h : Kept l V V') {i : ℕ} {y : Plus} (e : V.shift l i = some y) : V'.shift l i = some y := by
  rw [Vault.shift, h.1]; exact h.2.2 _ _ e
theorem Kept.picked (h : Kept l V V') {i x y j} (r : Picked H key V l i x y j) : Picked H key V' l i x y j := ⟨r.1, h.shift r.2.1, r.2.2⟩
theorem Kept.passes (h : Kept l V V') {x : Position} (hx : x ∈ l.positions) (c : Chal) : V'.Passes key x c ↔ V.Passes key x c := by
  rw [Vault.Passes, Vault.Passes, (h.2.1 x hx).1, (h.2.1 x hx).2]
theorem Refused.kept (h : Kept l V V') {i : ℕ} (r : Refused H key V l i) : Refused H key V' l i := by
  obtain ⟨x, y, j, a, b⟩ := r
  exact ⟨x, y, j, h.picked a, fun c => b ((h.passes (List.mem_of_getElem? a.1) _).1 c)⟩
theorem First.kept (h : Kept l V V') {i : ℕ} {σ : Sig} (r : First H key V l e i σ) : First H key V' l e i σ := by
  obtain ⟨f, x, y, j, a, b, c⟩ := r
  refine ⟨fun k hk => (f k hk).kept h, x, y, j, h.picked a, (h.passes (List.mem_of_getElem? a.1) _).2 b, ?_⟩
  rw [c, sigAt, sigAt, (h.2.1 x (List.mem_of_getElem? a.1)).1]
theorem Ending.Sound.kept (h : Kept l V V') {x : Ending p} (r : x.Sound C H key V l e) : x.Sound C H key V' l e := by
  cases x with
  | signed i n σ => exact ⟨r.1, r.2.imp fun _ f => f.kept h⟩
  | missed i n => exact r.imp fun _ f => ⟨f.1.kept h, f.2⟩
  | refused => exact fun k hk => (r k hk).kept h
  | unpicked a i =>
    obtain ⟨f, le, x, hx, y, hy, n⟩ := r
    exact ⟨fun k hk => (f k hk).kept h, le, x, hx, y, h.shift hy, n⟩
  | stalled => exact r
  | event x made => exact ⟨r.1, r.2.1, fun y hy => (r.2.2 y hy).kept h⟩
end Stay
/-- More than `f` signers lie outside `C⁺`. -/
theorem Fine.outside {ε : ℝ} (fine : X.Fine C C' ε) {S : Finset p.Party} (h : p.T ≤ #S) : p.f < #(S \ C') ∧ p.f < #(S \ C) := by
  have a := le_card_sdiff C' S
  have b := card_le_card (sdiff_subset_sdiff (subset_refl S) fine.sub)
  have c := fine.card
  have d := fine.ok.holders.2.1
  omega
end Firm
end RobustTables
