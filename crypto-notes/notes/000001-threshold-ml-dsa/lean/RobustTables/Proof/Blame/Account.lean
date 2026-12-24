import RobustTables.Proof.Blame.AccountSafe
import RobustTables.Proof.Sound.Small

/-! # The order for accounts in both runs -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Accounts
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}

section General
variable {α β γ : Type} {R : α → γ → Prop} {μ : PMF α}
/-- A first step on the right side alone. -/
theorem right_first {ν : PMF β} {f : β → PMF γ} (h : ∀ b ∈ ν.support, Coupled R 1 0 μ (f b)) : Coupled R 1 0 μ (ν.bind f) := fun F F' h1 hF => by
  rw [mean_bind, one_mul, add_zero]
  exact le_mean ν fun b hb => by simpa using h b hb F F' h1 hF
/-- A last step on the right side alone. -/
theorem right_last {R₀ : α → β → Prop} {ν : PMF β} {f : β → PMF γ} (c : Coupled R₀ 1 0 μ ν) (h : ∀ a b, R₀ a b → ∀ y ∈ (f b).support, R a y) :
    Coupled R 1 0 μ (ν.bind f) := fun F F' h1 hF => by
  rw [mean_bind]
  exact c F _ h1 fun a b r => le_mean _ fun y hy => hF a y (h a b r y hy)
end General

/-! ## The ideal test -/
/-- A path of moves in the ideal run. -/
abbrev Goes (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) {α : Type} (c : X.Player α) (v : Ideal X) (a : α) (v' : Ideal X) : Prop :=
  Path (fun x v r v' => (r, v') ∈ (onMove C' Q key g x v).support) c v a v'
theorem goes_judged {j c v t v'} (h : Goes C' Q key g (judged j c) v t v') :
    v' = (v.1 + (0, 0, 1), v.2) ∧ (t ↔ True' C' key (low g) v.2 j c ∧ (j ∈ C ∨ Sent' v.2 j c)) := by
  have k : ∃ s, Plays C C' Q key (low g) (judged j c) v.2 t s ∧ v' = (v.1 + (0, 0, 1), s) := by
    rcases c with y | y <;> obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (path_call.1 h) <;> cases e <;> exact ⟨r.2, path_call.2 hr, rfl⟩
  obtain ⟨s, a, rfl⟩ := k
  obtain ⟨rfl, b⟩ := plays_judge a
  exact ⟨rfl, b⟩
/-- A loop over all parties that keeps the state, with one move for each party in `D` at most. -/
theorem goes_each {β : Type} {f : p.Party → X.Player β} {D : Finset p.Party} {P : p.Party → β → Prop} {v v' : Ideal X} {a}
    (h : ∀ j n b w, Goes C' Q key g (f j) (n, v.2) b w → P j b ∧ (w = (n, v.2) ∨ j ∈ D ∧ w = (n + (0, 0, 1), v.2))) (e : Goes C' Q key g (each p.N f) v a v') :
    v'.2 = v.2 ∧ v'.1.1 = v.1.1 ∧ v'.1.2.1 = v.1.2.1 ∧ v'.1.2.2 ≤ v.1.2.2 + #D ∧ ∀ j, P j (a j) := by
  suffices k : (v'.2 = v.2 ∧ v'.1.1 = v.1.1 ∧ v'.1.2.1 = v.1.2.1 ∧ v'.1.2.2 ≤ v.1.2.2 + #{j ∈ D | j.val < p.N}) ∧ ∀ j, P j (a j) from
    ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans (Nat.add_le_add_left (card_filter_le _ _) _), k.2⟩
  refine path_each (I := fun i (w : Ideal X) => w.2 = v.2 ∧ w.1.1 = v.1.1 ∧ w.1.2.1 = v.1.2.1 ∧ w.1.2.2 ≤ v.1.2.2 + #{j ∈ D | j.val < i}) (P := P)
    ?_ e ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
  rintro i ⟨n, s⟩ b w' ⟨a₁, a₂, a₃, a₄⟩ q
  obtain rfl : s = v.2 := a₁
  have sub : ({j ∈ D | j.val < i} : Finset p.Party) ⊆ {j ∈ D | j.val < i + 1} := fun j hj => by
    simp only [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
  obtain ⟨b₁, rfl | ⟨m, rfl⟩⟩ := h i n b w' q
  · exact ⟨⟨rfl, a₂, a₃, a₄.trans (Nat.add_le_add_left (card_le_card sub) _)⟩, b₁⟩
  · have := card_lt_card ((ssubset_iff_of_subset sub).2 ⟨i, by simp [m], by simp⟩)
    exact ⟨⟨rfl, a₂, a₃, by show n.2.2 + 1 ≤ _; dsimp only at a₄; omega⟩, b₁⟩
theorem true_bare (s : X.State) (j c) : True' C' key (low g) (bare s) j c = True' C' key (low g) s j c := by rcases c with (_ | _) | _ | _ <;> rfl
theorem sent_bare (s : X.State) (j c) : Sent' (bare s) j c = Sent' s j c := by cases c <;> rfl
theorem true_calm {s t : X.State} (h : Calm s t) (j c) : True' C' key (low g) t j c = True' C' key (low g) s j c := by
  obtain ⟨T, e⟩ := h
  rw [← true_bare, e, true_bare]
  rcases c with (_ | _) | _ | _ <;> rfl
/-- An honest party is cleared if it has sent the values. -/
theorem judged_told {s : X.State} (Q : ℕ) (k : Kept C C' key (low g) s) {j} (hj : j ∉ C) (c) :
    (True' C' key (low g) s j c ∧ (j ∈ C ∨ Sent' s j c)) ↔ Sworn.Told s j c := by
  have a := false_told C' Q key g [] k hj {} c
  have b : ∃ t w, Plays C C' Q key (low g) (judged j c) s t w ∧ t = Sworn.Told s j c := by
    rcases c with y | y
    · obtain ⟨r, hr⟩ := (fixed (low g) (move C C' Q key (.judge j y) s)).support_nonempty
      have m := (PMF.mem_support_map_iff (fun r => (r.1, ([] : Note Y C), r.2, ())) _ _).2 ⟨r, hr, rfl⟩
      rw [← inner_play] at m
      erw [a, PMF.mem_support_pure_iff] at m
      exact ⟨r.1, r.2, path_call.2 hr, congrArg Prod.fst m⟩
    · obtain ⟨r, hr⟩ := (fixed (low g) (move C C' Q key (.late (.judge j y)) s)).support_nonempty
      have m := (PMF.mem_support_map_iff (fun r => (r.1, ([] : Note Y C), r.2, ())) _ _).2 ⟨r, hr, rfl⟩
      rw [← inner_play] at m
      erw [a, PMF.mem_support_pure_iff] at m
      exact ⟨r.1, r.2, path_call.2 hr, congrArg Prod.fst m⟩
  obtain ⟨t, w, q, rfl⟩ := b
  exact (plays_judge q).2.symm
theorem laid_later {s t : X.State} (h : Later s t) {l} (a : Laid s.2.1.desk l) : Laid t.2.1.desk l := by
  have k {y} (e : s.2.1.desk.named y ≠ none) : t.2.1.desk.named y ≠ none := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
    rw [h.desk y m e]; exact Option.some_ne_none _
  exact ⟨k a.1, fun y hy => k (a.2 y hy)⟩

/-! ## The word of the cheaters -/
theorem within_map {α β : Type} (e F told) (f : α → β) (c : Y.Player C α) (u) :
    within C' e F told (f <$> c) u = (fun r => (f r.1, r.2)) <$> within C' e F told c u := by
  simp only [within, lowered, serve_map, Functor.map_map]
variable {Z : Y.Cheats C} {b : Keys Y}
theorem law_tell (S c h) (N : X.Net (cheats C' Z (extras g) b).σ) (v : Ideal X) :
    lawWith (onMove C' Q key g) (Firm.tell (cheats C' Z (extras g) b) (.account S c h) N) v =
      (lawWith (onPeep C' Q key g N.fixed) (within C' (extras g) N.own.1.front (h · ≠ none) (Ledger.network Z (.inr (.account S c)) N.own.1) N.own.2) (N.asked, v)).map
        fun r => ((fun j => (r.1.1.1 j).map (decide ·), { N with own := (r.1.1.2, r.1.2), asked := r.2.1 }), r.2.2) := by
  rw [Firm.tell, lawWith_map, lawWith_serve]
  simp only [clerk, toldBy, within_map, lawWith_map, PMF.map_comp]
  rfl
/-- The ideal network tests the honest provers, hears the cheaters, and tests those that ask for it. -/
theorem network_account (Z : X.Cheats) (S) (c : p.Party → X.Fore ⊕ X.Aft) (N : X.Net Z.σ) : Firm.network C Z (.inr (.account S c)) N =
    (each p.N fun j => if j ∈ S \ C then (fun t : Prop => if t then some True else none) <$> judged j (c j) else pure none) >>= fun h =>
      Firm.tell Z (.account S c h) N >>= fun r => (·, r.2) <$> each p.N fun j =>
        if j ∈ S ∩ C then (r.1 j).elim (pure none) fun b => if b then some <$> judged j (c j) else pure (some False) else pure (h j) := rfl
theorem first_loop {u : Sim Y C} {v v₁ : Ideal X} (kept : Kept C C' key (low g) u.state) (e : bare u.state = bare v.2) {S : Finset p.Party}
    {c : p.Party → X.Fore ⊕ X.Aft} {h}
    (q : Goes C' Q key g (each p.N fun j => if j ∈ S \ C then (fun t : Prop => if t then some True else none) <$> judged j (c j) else pure none) v h v₁) :
    v₁.2 = v.2 ∧ v₁.1.1 = v.1.1 ∧ v₁.1.2.1 = v.1.2.1 ∧ v₁.1.2.2 ≤ v.1.2.2 + #(S \ C) ∧
      ∀ j, h j = if j ∈ S \ C ∧ Sworn.Told u.state j (c j) then some True else none := by
  refine goes_each (P := fun j (x : Option Prop) => x = if j ∈ S \ C ∧ Sworn.Told u.state j (c j) then some True else none) (fun j n x w q => ?_) q
  rcases path_ite.1 q with ⟨m, q⟩ | ⟨m, rfl, rfl⟩
  · obtain ⟨y, q', rfl⟩ := path_map.1 q
    obtain ⟨e', f⟩ := goes_judged q'
    refine ⟨if_congr (f.trans ?_) rfl rfl, .inr ⟨m, e'⟩⟩
    rw [← true_bare, ← sent_bare, ← e, true_bare, sent_bare, judged_told Q kept (mem_sdiff.1 m).2]
    exact (and_iff_right m).symm
  · exact ⟨(if_neg fun e => m e.1).symm, .inl rfl⟩
theorem last_loop {v v₁ : Ideal X} {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {h r a : p.Party → Option Prop} (rest : ∀ j ∉ S ∩ C, h j = r j)
    (cheat : ∀ j ∈ S ∩ C, ∀ t ∈ r j, t → True' C' key (low g) v.2 j (c j))
    (q : Goes C' Q key g (each p.N fun j => if j ∈ S ∩ C then ((r j).map (decide ·)).elim (pure none) fun b => if b then some <$> judged j (c j) else pure (some False)
      else pure (h j)) v a v₁) :
    v₁.2 = v.2 ∧ v₁.1.1 = v.1.1 ∧ v₁.1.2.1 = v.1.2.1 ∧ v₁.1.2.2 ≤ v.1.2.2 + #{j ∈ S ∩ C | r j ≠ none} ∧ ∀ j, a j = r j := by
  refine goes_each (P := fun j (x : Option Prop) => x = r j) (fun j n x w q => ?_) q
  rcases path_ite.1 q with ⟨mem, q⟩ | ⟨mem, rfl, rfl⟩
  · rcases e : r j with _ | z <;> simp only [e, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some] at q
    · exact ⟨q.1, .inl q.2⟩
    rcases path_ite.1 q with ⟨d, q⟩ | ⟨d, rfl, rfl⟩
    · obtain ⟨y, q', rfl⟩ := path_map.1 q
      obtain ⟨e', f⟩ := goes_judged q'
      have hz : z := of_decide_eq_true d
      exact ⟨congrArg some (propext (iff_of_true (f.2 ⟨cheat j mem z e hz, .inl (mem_inter.1 mem).2⟩) hz)), .inr ⟨mem_filter.2 ⟨mem, by simp [e]⟩, e'⟩⟩
    · exact ⟨congrArg some (eq_false fun hz => d (decide_eq_true hz)).symm, .inl rfl⟩
  · exact ⟨rest j mem, .inl rfl⟩
end Accounts
open Accounts

theorem account_of (verdicts : Verdicts) (inside : Inside) (tells : Tells) (owns : Owns) : Account := by
  intro p X Y C C' Q ε key g fine ok Z b S c l k placed ⟨N, u⟩ ⟨N', v⟩ t
  have held : N'.own = (N, heldOf u) := t.held
  have front : N.front = u.front := t.front
  have fixed : N'.fixed = N.fixed := t.own.fixed.trans (congrArg (·.1.fixed) held)
  have core : Coupled (fun r r' => r.2.Bad ∨ r.1.1 = r'.1.1 ∧ (Own C' g Z b r'.1.2 → Tied C' key g Z b l k (r.1.2, r.2) (r'.1.2, r'.2))) 1 0
      (lawWith (onDeed C' Q key g) (Ledger.network Z (.inr (.account S c)) N) u)
      (lawWith (onMove C' Q key g) (Firm.network C (cheats C' Z (extras g) b) (.inr (.account S c)) N') v) := by
    rw [network_account, lawWith_seq]
    refine right_first fun ⟨h, v₁⟩ hh => ?_
    obtain ⟨s₁, a₁, a₂, a₃, seen⟩ := first_loop t.inv.kept t.near.state (mem_path.1 hh)
    dsimp only at s₁ a₁ a₂ a₃ seen ⊢
    rw [lawWith_seq, law_tell, held, fixed, PMF.bind_map]
    dsimp only
    rw [front]
    have near : Near (2 * u.count.2.2 - k + #(S \ C)) u v₁ := ⟨s₁ ▸ t.near.state, a₁ ▸ t.near.hash, a₂ ▸ t.near.tries, by
      have := t.near.others; dsimp only at this; omega⟩
    have safe := safe_account (Z := Z) (s := u.state) (told := (h · ≠ none)) (M := N.fixed) (F := u.front) tells t.named (S := S) (c := c)
      (fun j hj => by rw [seen j]; simp [hj]) (N := N) ⟨rfl, front⟩
    refine right_last (coupled_supp (inside p X Y C C' Q ε key g fine ok _ _ _ N.fixed u.state _ _ u N'.asked v₁ safe t.inv near (.refl _) t.named)) ?_
    rintro ⟨⟨r, N₁⟩, u'⟩ ⟨⟨⟨r', N₂⟩, w⟩, T, v₂⟩ ⟨bad | ⟨e, same, hd, up, nr, gr, calm, fr⟩, m, -⟩ y hy
    · exact .inl bad
    cases e
    rcases verdicts p X Y C C' Q ε key g fine ok Z S c l N N₁ u u' r t.inv t.ready front t.off t.named placed t.laid (mem_path.1 m) with
      bad | ⟨off, out, good, cheat, count⟩
    · exact .inl bad
    obtain ⟨⟨a, v₃⟩, ha, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨s₃, b₁, b₂, b₃, fin⟩ := last_loop (v := v₂) (r := r) (fun j mem => by
      rw [seen j]
      by_cases hS : j ∈ S
      · have hj : j ∈ S \ C := mem_sdiff.2 ⟨hS, fun hc => mem (mem_inter.2 ⟨hS, hc⟩)⟩
        rw [good j hj]; exact if_congr (and_iff_right hj) rfl rfl
      · rw [out j hS, if_neg fun e => hS (mem_sdiff.1 e.1).1]) (fun j mem z e hz => by
      rw [← true_bare, ← nr.state, true_bare, true_calm calm]
      exact cheat j mem z e hz) (mem_path.1 ha)
    dsimp only at s₃ b₁ b₂ b₃ fin same hd up nr gr fr ⊢
    refine .inr ⟨(funext fin).symm, fun own => ⟨up, ⟨?_, fr ▸ t.ready.named, fun j hj => gr.shown (t.ready.shown j hj)⟩,
      ⟨s₃ ▸ nr.state, b₁ ▸ nr.hash, b₂ ▸ nr.tries, by have := nr.others; dsimp only; omega⟩, own, by rw [hd], same.2.trans fr.symm,
      fun y hy => same.1 ▸ t.named y (fr ▸ hy), off, fun x hx => laid_later gr.later (t.laid x hx)⟩⟩
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 t.ready.key
    rw [gr.later.key z e]; exact Option.some_ne_none _
  have h : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ (Own C' g Z b r'.2.1 → Tied C' key g Z b l k r.2 r'.2)) 1 0
      (simOrder C' Q key Z g (.inr (.account S c)) (N, u)) (idealOrder C' Q key Z g b (.inr (.account S c)) (N', v)) := Coupled.map core
  rw [order, lawWith_call, lawWith_call]
  exact (coupled_supp h).mono (fun r r' ⟨e, _, m⟩ => e.imp_right fun e => ⟨e.1, e.2 (owns p X Y C C' Q ε key g fine ok Z b _ _ t.own r' m)⟩) le_rfl le_rfl

end RobustTables.Blame
