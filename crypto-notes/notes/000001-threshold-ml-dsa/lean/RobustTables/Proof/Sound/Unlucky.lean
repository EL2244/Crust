import RobustTables.Proof.Sound.UnluckyReads

/-! # Progress: an end with no lucky event is the end of a run that meets no luck -/
noncomputable section
namespace RobustTables.Sound
namespace Unluck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats}

/-! ## The tests, entry by entry -/
theorem anyOf_not {β : Type} {l : List β} {t : β → X.Whole Prop} {P : Prop} (h : P ∈ (fixed g (anyOf l t)).support) (n : ¬ P) :
    ∀ x ∈ l, ∃ P' ∈ (fixed g (t x)).support, ¬ P' := by
  obtain ⟨r, hr, rfl⟩ := mem_fixed_map.1 h
  have f := mem_fixed_mapM.1 hr
  clear h hr
  induction f with
  | nil => simp
  | cons a _ ih =>
    rintro x (_ | ⟨_, hx⟩)
    · exact ⟨_, a, fun q => n ⟨_, List.mem_cons_self, q⟩⟩
    · exact ih (fun ⟨y, hy, q⟩ => n ⟨y, List.mem_cons_of_mem _ hy, q⟩) x hx

/-! ## The record of calls -/
/-- The calls of the cheaters stay on record, with the values of the oracles. -/
def Asks (g : X.Fixed) (N N' : X.Net Z.σ) : Prop := (∀ z, N.asked z ≠ none → N'.asked z ≠ none) ∧ (g.Holds N.asked → g.Holds N'.asked)
theorem Asks.refl (N : X.Net Z.σ) : Asks g N N := ⟨fun _ h => h, id⟩
theorem Asks.trans {N N' N'' : X.Net Z.σ} (h : Asks g N N') (h' : Asks g N' N'') : Asks g N N'' := ⟨fun z e => h'.1 z (h.1 z e), fun e => h'.2 (h.2 e)⟩
variable {N : X.Net Z.σ} {s s' : X.State}
theorem asks_tell {w r} (h : Plays C C' Q key g (tell Z w N) s r s') : Asks g N r.2 := ⟨(tell_quiet h).asked, (tell_quiet h).holds⟩
theorem asks_aloud {x r} (h : Plays C C' Q key g (aloud Z x N) s r s') : Asks g N r.2 := by
  simp only [aloud, path_bind, path_pure] at h
  obtain ⟨_, _, -, a, _, h, rfl, -⟩ := h
  exact asks_tell h
theorem asks_naming {y r} (h : Plays C C' Q key g (naming Z y N) s r s') : Asks g N r.2 := by
  obtain ⟨⟨m, N'⟩, _, h₁, h₂⟩ := path_bind.1 h
  obtain ⟨_, _, -, e, -⟩ := path_bind.1 h₂
  have := asks_tell h₁
  rw [e]; exact this
theorem asks_making {y r} (h : Plays C C' Q key g (making Z y N) s r s') : Asks g N r := by
  cases y with
  | coin n => obtain ⟨a, h₁, e⟩ := path_map.1 h; exact e ▸ asks_aloud h₁
  | _ =>
    obtain ⟨⟨m, N'⟩, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨a, h₃, e⟩ := path_map.1 h₂
    exact e ▸ (asks_tell h₁).trans (asks_aloud h₃)
theorem asks_still {β γ : Type} {x : X.Player β} {f : β → γ} {r : γ × X.Net Z.σ} (h : Plays C C' Q key g ((fun b => (f b, N)) <$> x) s r s') : Asks g N r.2 := by
  obtain ⟨a, -, e⟩ := path_map.1 h
  rw [e]; exact .refl _
theorem asks_network {x r} (h : Plays C C' Q key g (network C Z x N) s r s') : Asks g N r.2 := by
  rcases x with z | x
  · exact asks_still (f := id) h
  cases x with
  | key =>
    obtain ⟨⟨k, N'⟩, _, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨a, _, h₃, e, -⟩ := path_bind.1 h₂
    rw [e]; exact (asks_aloud h₁).trans (asks_naming h₃)
  | make b =>
    simp only [network] at h
    generalize (fun _ => default : Name → X.R.Slot) = t at h
    generalize X.items b = l at h
    induction l generalizing N s t with
    | nil => obtain ⟨e, -⟩ := path_pure.1 h; rw [e]; exact .refl _
    | cons y l ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨a, _, h₀, h'⟩ := path_bind.1 h
      obtain ⟨N₁, _, h₁, h₃⟩ := path_bind.1 h₀
      obtain ⟨N₂, _, h₂, e, -⟩ := path_bind.1 h₃
      rw [e] at h'
      exact ((asks_making h₁).trans (asks_naming h₂)).trans (ih _ h')
  | settle b K =>
    obtain ⟨⟨k, N'⟩, _, h₁, h₂⟩ := path_bind.1 h
    have := asks_tell h₁
    rcases path_ite.1 h₂ with ⟨-, h₃⟩ | ⟨-, e, -⟩
    · obtain ⟨_, _, -, e, -⟩ := path_bind.1 h₃
      rw [e]; exact this
    · rw [e]; exact this
  | round S x =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    obtain ⟨⟨c, N'⟩, _, h₂, e, -⟩ := path_bind.1 h₁
    have := asks_tell h₂
    rw [e]; cases x <;> exact this
  | notice S x =>
    obtain ⟨_, _, -, h₁⟩ := path_bind.1 h
    exact asks_tell h₁
  | account S c =>
    obtain ⟨_, _, -, h₀⟩ := path_bind.1 h
    obtain ⟨⟨c, N'⟩, _, h₁, h₂⟩ := path_bind.1 h₀
    exact (asks_tell h₁).trans (asks_still (f := id) h₂)
  | pair =>
    obtain ⟨_, _, -, h₀⟩ := path_bind.1 h
    obtain ⟨_, _, h₁, e, -⟩ := path_bind.1 h₀
    rw [e]; exact asks_tell h₁
  | plus => exact asks_still (f := Prod.fst) h
  | _ => exact asks_still (f := id) h

/-! ## No luck at the end gives no luck at each order -/
section Good
variable {L : X.Log} {t : X.State} {T : X.Asked} (hs : Sane C key s) (ht : Later s t)
include hs ht
theorem good_tag {v i j k r} (m : .inl (.inr (.late (.tag v i j k))) ∈ L) (h₀ : False ∈ (fixed g (tagLuck C' key L t)).support)
    (h₁ : False ∈ (fixed g (keyLuck C C' key L t)).support) : Good C C' key g Z (.inl (.inr (.late (.tag v i j k)))) (N, s) r := by
  intro laid within rel
  have lt : i.val < v.list.positions.length := rel.2.trans_le ((Ends.Real.done_le v).trans within.1)
  obtain ⟨P, a, n⟩ := anyOf_not h₀ id _ m
  obtain ⟨P', a', n'⟩ := anyOf_not h₁ id _ m
  simp only [fixed_whole_lift, mem_fixed_bind, mem_fixed_pure, mem_secrets, mem_tag, exists_eq_left] at a a'
  subst a a'
  rw [(agree_front hs ht laid).right within.1 rel] at n
  refine ⟨fun e => not_not.1 fun ne => n ⟨⟨within.1, lt⟩, ne, e⟩, fun e out called steps o seen len => ?_⟩
  obtain ⟨o', seen', -, pre⟩ := ht.seen j _ o seen
  refine ⟨t.2.1.desk.book, shows_back (kept_of_laid hs ht laid) within.1 rel.2 pre len (not_not.1 fun x => n' ⟨⟨out, ?_⟩, ht.called j called, steps, rel, ?_⟩)⟩
  · rw [right_iff, (agree_desk ht laid).right within.1 rel]; exact e
  · rw [seen']; exact x
theorem good_account {S c r} (m : .inl (.inr (.account S c)) ∈ L) (h : False ∈ (fixed g (rowLuck C C' key L t)).support) :
    Good C C' key g Z (.inl (.inr (.account S c))) (N, s) r := by
  intro j hj d mine ψ e laid within zero
  obtain ⟨P, a, n⟩ := anyOf_not h id _ m
  obtain ⟨P', a', n'⟩ := anyOf_not a n j (mem_toList.2 hj)
  simp only [e, fixed_whole_lift, mem_fixed_bind, mem_fixed_pure, mem_secrets, mem_weights, exists_eq_left] at a'
  subst a'
  have same : errors C' key t.1 t.2.2 (g.secrets d.view.list) d = errorsAt C' key g s.2.1.desk s.2.2 d := by
    simp only [errors, errorsAt, (agree_front hs ht laid).terms (kept_of_laid hs ht laid) within.1]
  rw [same] at n'
  exact not_not.1 fun ne => n' ⟨within.1, ne, zero⟩
theorem good_check {x : Check p} {r : Salt × Vec 5 X.F} (m : .inr (x, r.1, N.fixed) ∈ L) (e : r.2 = g.late (.lanes x.v x.i r.1))
    (h : False ∈ (fixed g (laneLuck C C' key L t)).support) : Good C C' key g Z (.inr x) (N, s) r := by
  intro made laid lt j hj y test
  obtain ⟨P, a, n⟩ := anyOf_not h id _ m
  simp only [fixed_whole_lift, mem_fixed_bind, mem_fixed_pure, mem_lanes, exists_eq_left] at a
  subst a
  refine not_not.1 fun ne => n ⟨made, lt, j, hj, ?_⟩
  rw [(agree_front hs ht laid).truth (kept_of_laid hs ht laid) lt, ← e]
  exact ⟨ne, test⟩
omit hs ht in
theorem good_early {z r} (m : .inl (.inr (.early z)) ∈ L) (e : r = g.early z) (hN : g.Holds N.asked) (hT : g.Holds T) (sub : ∀ z, N.asked z ≠ none → T z ≠ none)
    (h : False ∈ (fixed g (leafLuck C L T)).support) : Good C C' key g Z (.inl (.inr (.early z))) (N, s) r := by
  intro z' y' asked clash
  obtain ⟨P, a, n⟩ := anyOf_not h id _ m
  simp only [mem_fixed_map, mem_early, exists_eq_left] at a
  subst a e
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (sub z' (by rw [asked]; simp))
  exact n ⟨z', y, hy, by rw [hT z' y hy, ← hN z' y' asked]; exact clash⟩
end Good

/-! ## The run -/
variable (C C' Q key g Z) in
/-- One order, with the record. -/
abbrev Notes (x : X.Deed) (w : (X.Net Z.σ × X.Log) × X.State) (r : x.Reply) (w' : (X.Net Z.σ × X.Log) × X.State) : Prop :=
  Plays C C' Q key g (noting C Z x w.1) w.2 (r, w'.1) w'.2
variable (g) in
/-- What stays from one point of the run to a later one. -/
def Ext (w w' : (X.Net Z.σ × X.Log) × X.State) : Prop := (∀ x ∈ w.1.2, x ∈ w'.1.2) ∧ Later w.2 w'.2 ∧ Asks g w.1.1 w'.1.1
theorem notes_order {z w r w'} (h : Notes C C' Q key g Z (.inl z) w r w') :
    Plays C C' Q key g (network C Z z w.1.1) w.2 (r, w'.1.1) w'.2 ∧ w'.1.2 = .inl z :: w.1.2 := by
  obtain ⟨⟨N, L⟩, s⟩ := w; obtain ⟨⟨N', L'⟩, s'⟩ := w'
  obtain ⟨⟨a, N''⟩, h₁, e⟩ := path_map.1 h
  cases e
  exact ⟨h₁, rfl⟩
theorem notes_check {x w} {r : Salt × Vec 5 X.F} {w'} (h : Notes C C' Q key g Z (.inr x) w r w') :
    r.2 = g.late (.lanes x.v x.i r.1) ∧ w' = ((w.1.1, .inr (x, r.1, w.1.1.fixed) :: w.1.2), w.2) := by
  obtain ⟨⟨N, L⟩, F, s⟩ := w; obtain ⟨⟨N', L'⟩, F', s'⟩ := w'
  obtain ⟨a, _, h₀, h₁⟩ := path_bind.1 h
  obtain ⟨-, rfl⟩ := path_sample.1 h₀
  obtain ⟨χ, h₂, e⟩ := path_map.1 h₁
  cases e
  obtain ⟨e, h₃⟩ := (plays_late (x := .ask (.lanes x.v x.i a)) (by simp) (by simp)).1 h₂
  obtain ⟨b, hb, e'⟩ := mem_fixed_map.1 h₃
  cases e; cases e'
  exact ⟨mem_asked.1 hb, rfl⟩
variable (k : Keeps) {ε : ℝ} (fine : X.Fine C C' ε)
include k fine
theorem notes_ext (x w r w') (h : Notes C C' Q key g Z x w r w') (i : Sane C key w.2) : Sane C key w'.2 ∧ Ext g w w' := by
  have e := Sane.plays k fine h i
  refine ⟨e.1, ?_, e.2, ?_⟩ <;> rcases x with z | x
  · rw [(notes_order h).2]; exact fun _ => List.mem_cons_of_mem _
  · rw [(notes_check h).2]; exact fun _ => List.mem_cons_of_mem _
  · exact asks_network (notes_order h).1
  · rw [(notes_check h).2]; exact .refl _
theorem runs_of_notes {α : Type} {A : X.Office' α} {w a w'} {B : Books p} (h : Path (Notes C C' Q key g Z) A w a w') (i : Sane C key w.2)
    (hN : g.Holds w.1.1.asked) (no : ∀ n, False ∈ (fixed g (lucky C C' key ((B, w'.1), w'.2) n)).support) :
    Runs' C C' Q key g Z A (w.1.1, w.2) a (w'.1.1, w'.2) := by
  induction A generalizing w with
  | ret _ => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | draw l f ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h i hN⟩
  | ask x f ih =>
    obtain ⟨r, u, h₁, h⟩ := h
    obtain ⟨i', e⟩ := notes_ext k fine x w r u h₁ i
    obtain ⟨-, e'⟩ := h.keeps (I := fun w => Sane C key w.2) (L := Ext g) (fun w => ⟨fun _ => id, later_refl _, .refl _⟩)
      (fun _ _ _ a b => ⟨fun x hx => b.1 x (a.1 x hx), later_trans a.2.1 b.2.1, a.2.2.trans b.2.2⟩) (notes_ext k fine) i'
    have late := later_trans e.2.1 e'.2.1
    have asks := e.2.2.trans e'.2.2
    refine ⟨r, (u.1.1, u.2), ?_, ih r h i' (e.2.2.2 hN)⟩
    rcases x with z | x
    · obtain ⟨play, log⟩ := notes_order h₁
      have m : .inl z ∈ w'.1.2 := e'.1 _ (by rw [log]; exact List.mem_cons_self)
      refine ⟨play, ?_⟩
      rcases z with z | z
      · trivial
      cases z with
      | late z =>
        cases z with
        | tag v i₀ j key' => exact good_tag i late m (no 0) (no 1)
        | _ => trivial
      | account S c => exact good_account i late m (no 2)
      | early z =>
        obtain ⟨y, hy, e⟩ := path_map.1 play
        obtain ⟨y', hy', e'⟩ := mem_fixed_map.1 (plays_play.1 hy)
        refine good_early m ?_ hN (asks.2 hN) asks.1 (no 4)
        exact (congrArg Prod.fst e).trans ((congrArg Prod.fst e').trans (mem_early.1 hy'))
      | _ => trivial
    · obtain ⟨val, rfl⟩ := notes_check h₁
      exact ⟨⟨val, rfl⟩, good_check i late (e'.1 _ List.mem_cons_self) val (no 3)⟩
end Unluck
open Common Firm Unluck

theorem unlucky_of (k : Keeps) : Unlucky := by
  intro p X C C' Z Q ε g key next n fine r hr no
  have e : played C C' Q key (noted C Z Q next n) = (noted C Z Q next n).serve (host C C' Q key) ({}, {}, {}) :=
    congrArg (Prog.serve · _ _) (funext fun x => funext fun s => by cases x <;> rfl)
  rw [e, mem_fixed_serve] at hr
  exact runs_of_notes k fine (w := (({ own := Z.start }, []), {}, {}, {})) (w' := (r.1.2, r.2)) (path_serve.1 hr) (k p X C C' Q ε key g fine).1
    (fun _ _ h => by cases h) no

end RobustTables.Sound
