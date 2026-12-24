import RobustTables.Proof.PassesJoined.ApartTools

/-! # The order for accounts in both runs -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (coupled_supp mem_path)
open RobustTables.Blame.Accounts (right_first right_last Goes goes_each goes_judged true_bare sent_bare true_calm judged_told network_account last_loop)
open Parting
namespace Accounts
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
theorem first_loop {s : X.State} {v v₁ : Ideal X} (kept : Sworn.Kept C U.1 key (low g) s) (e : bare s = bare v.2) {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {h}
    (q : Goes U.1 Q key (down g) (each p.N fun j => if j ∈ S \ C then (fun t : Prop => if t then some True else none) <$> judged j (c j) else pure none) v h v₁) :
    v₁.2 = v.2 ∧ v₁.1.1 = v.1.1 ∧ v₁.1.2.1 = v.1.2.1 ∧ v₁.1.2.2 ≤ v.1.2.2 + #(S \ C) ∧ ∀ j, h j = if j ∈ S \ C ∧ Sworn.Told s j (c j) then some True else none := by
  refine goes_each (P := fun j (x : Option Prop) => x = if j ∈ S \ C ∧ Sworn.Told s j (c j) then some True else none) (fun j n x y q => ?_) q
  rcases path_ite.1 q with ⟨m, q⟩ | ⟨m, rfl, rfl⟩
  · obtain ⟨z, q', rfl⟩ := path_map.1 q
    obtain ⟨e', f⟩ := goes_judged q'
    refine ⟨if_congr (f.trans ?_) rfl rfl, .inr ⟨m, e'⟩⟩
    rw [← true_bare, ← sent_bare, ← e, true_bare, sent_bare, judged_told (g := down g) Q kept (mem_sdiff.1 m).2]
    exact (and_iff_right m).symm
  · exact ⟨(if_neg fun e => m e.1).symm, .inl rfl⟩
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem proper_of {l : Option (Listing p)} {c : X.Fore ⊕ X.Aft} (h : Placed l c) : Proper' (J := J) (.inl c) := by
  rcases c with _ | _ | _
  exacts [trivial, trivial, h.2.1]
end Accounts
open Accounts

theorem account_of (verdicts : Verdicts) (fits : AccountsFit) (converse : Converse) (inside : Inside) (owns : Owns) : Account := by
  intro p X J _ _ _ C U w Q ε key g fine ok Z b S c l k placed
  refine alike_order (owns p X J C U w Q ε key g fine ok Z b) (fun _ _ h => h.own) ?_
  rintro ⟨N, u⟩ ⟨N', v⟩ t
  have held : N'.own = (N, heldOf u, opened u.state) := t.held
  have front : N.front = u.front := t.front
  have fixed : N'.fixed = N.fixed := t.own.fixed.trans (congrArg (·.1.fixed) held)
  have conv := converse p X J C U w Q ε key g fine ok u
  dsimp only
  rw [network_account, lawWith_seq]
  refine right_first fun ⟨h, v₁⟩ hh => ?_
  obtain ⟨s₁, a₁, a₂, a₃, seen⟩ := first_loop t.inv.kept t.near.state (mem_path.1 hh)
  dsimp only at s₁ a₁ a₂ a₃ seen ⊢
  have near : Near (2 * u.count.2.2 - k + #(S \ C)) u v₁ := ⟨s₁ ▸ t.near.state, a₁ ▸ t.near.hash, a₂ ▸ t.near.tries, by
    have := t.near.others; dsimp only at this; omega⟩
  have safe := fits p X J C Z S (fun j => .inl (c j)) N u.state (h · ≠ none) (fun j hj y e => by cases e; rw [seen j]; simp [hj]) (front ▸ t.named)
  have tw := tell_twin (Q := Q) (b := b) inside fine ok (.account S c h) (fun _ => rfl) (post := fun r => Noted N r.2) held fixed (filed_of t) t.inv near
    (front ▸ Safely.map safe fun _ e => e)
  rw [clerk, lawWith_map, ← PMF.map_id (lawWith (onMove U Q key g) _ _)] at tw
  rw [lawWith_seq]
  refine right_last (coupled_supp tw.of_map) ?_
  rintro ⟨⟨r, N₁⟩, u'⟩ ⟨⟨r', N₂⟩, v₂⟩ ⟨bad | ⟨e, hd, up, nr, gr, fr, -, -, ⟨o, T, off', same⟩, calm⟩, m, -⟩ y hy
  · exact .inl bad
  dsimp only [id] at e hd up nr gr fr same calm
  subst e
  rcases verdicts p X J C U w Q ε key g fine ok Z S (fun j => .inl (c j)) N N₁ u u' r t.inv t.ready (filed_of t)
    (fun j _ => ⟨proper_of (placed j), (conv j (c j) t.inv).1, nofun⟩) (fun _ _ e => e) (mem_path.1 m) with bad | ⟨off, out, good, cheat, count⟩
  · exact .inl bad
  obtain ⟨⟨a, v₃⟩, ha, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨s₃, b₁, b₂, b₃, fin⟩ := last_loop (g := down g) (v := v₂) (r := r) (fun j mem => by
    rw [seen j]
    by_cases hS : j ∈ S
    · have hj : j ∈ S \ C := mem_sdiff.2 ⟨hS, fun hc => mem (mem_inter.2 ⟨hS, hc⟩)⟩
      by_cases z : Sworn.Told u.state j (c j)
      · rw [if_pos ⟨hj, z⟩, (good j hj).1 z]
      · rw [if_neg fun e => z e.2, (good j hj).2 z]
    · rw [out j hS, if_neg fun e => hS (mem_sdiff.1 e.1).1]) (fun j mem z e hz => by
    rw [← true_bare, ← nr.state, true_bare, true_calm calm]
    exact (conv j (c j) t.inv).2 l (mem_inter.1 mem).2 (placed j) t.laid (cheat j mem z e hz)) (mem_path.1 ha)
  dsimp only at s₃ b₁ b₂ b₃ fin ⊢
  refine .inr ⟨(funext fin).symm, fun own => tied_next (D := 2 * u'.count.2.2 - k) t up gr fr ⟨s₃ ▸ nr.state, b₁ ▸ nr.hash, b₂ ▸ nr.tries, ?_⟩ le_rfl own hd
    (by rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩) off⟩
  have := nr.others
  omega

end RobustTables.Passes.Onward
