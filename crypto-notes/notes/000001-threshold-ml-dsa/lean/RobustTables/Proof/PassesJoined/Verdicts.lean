import RobustTables.Proof.PassesJoined.VerdictsOne
import RobustTables.Proof.PassesJoined.VerdictsFit
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowKey
import RobustTables.Proof.Sworn.RowWide

/-! # The verdicts of the simulated run -/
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
open RobustTables.Blame.Verdict (calm_told)
open RobustTables.Blame (Quorum)
set_option linter.unusedSectionVars false
namespace Verdict
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {s : X.State} {F : X.Front} {O : Set Name} {u u' : Sim J C}
abbrev Parts (J : X.Knit) (C : Finset p.Party) := Option (List (J.accounting C).Part × J.Y.Γ.Sig)
variable (g s) in
/-- The parts of an honest prover. -/
def Sends (j : p.Party) (c : J.Matter) (m : Parts J C) (u : Sim J C) : Prop :=
  if Said s j c then ∃ t σ, m = some (t.map (·.1), σ) ∧ Given g u j c t σ else m = none
theorem Sends.more {j c m} (h : On U w key g s F O u) (h' : On U w key g s F O u') (k : More u u') (a : Sends g s j c m u) : Sends g s j c m u' := by
  unfold Sends at a ⊢
  split_ifs at a ⊢
  exacts [let ⟨t, σ, e, b⟩ := a; ⟨t, σ, e, given_more h h' k b⟩, a]
variable (U g s) in
/-- The verdict on a prover, from the state `u` on. -/
def Judged (u : Sim J C) (j : p.Party) (c : J.Matter) (r : Option Prop) : Prop :=
  (j ∉ C → r = if Said s j c then some True else none) ∧ (j ∈ C → ∀ t ∈ r, t → Cleared U g u j c)
variable (K : Kit J C U ε)
include K
theorem Kit.stands (i : On U w key g s F O u) {j c} (h : Sworn.Told s j c) : J.Y.Stands F (Ledger.sourcesOf c) := by
  obtain ⟨a, b⟩ := ((Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X J.Y C U.1 ε key (low g) (keysIn g) u.state j K.fine K.ok.ledger i.up.kept).1 c
    ((calm_told i.calm j c).2 h)).1
  rw [← i.names] at a b
  refine ⟨a, b, le_trans ?_ K.ok.ledger.room.2.2.1⟩
  rcases c with (_ | _) | _ | _ <;> simp [Ledger.sourcesOf]
/-- The honest provers send their parts. -/
theorem Kit.proofs {S : Finset p.Party} {c : p.Party → J.Matter} {a : p.Party → Parts J C}
    (h : Runs' U w Q key g (each p.N fun j => if j ∈ S \ C then (·.bind fun y => y.2.map (y.1.map (·.1), ·)) <$> Knit.does (.prove j (c j)) else pure none) u a u')
    (i : On U w key g s F O u) (named : F.names none ≠ none) (owes : ∀ j ∈ S \ C, Said u.state j (c j) → Owes u j (c j)) : On U w key g s F O u' ∧ More u u' ∧
      (∀ j, if j ∈ S \ C then Sends g s j (c j) (a j) u' else a j = none) ∧ u.count.2.2 + #(S \ C) ≤ u'.count.2.2 := by
  have := Blame.Verdict.path_each_grow (I := fun v : Sim J C => On U w key g s F O v ∧ v.up.1.1 = u.up.1.1 ∧ v.low = u.low)
    (L := fun v v' => On U w key g s F O v → On U w key g s F O v' ∧ More v v') (fun v i => ⟨i, .refl v⟩)
    (fun _ _ _ a b i => ⟨(b (a i).1).1, (a i).2.trans (b (a i).1).2⟩)
    (P := fun j (a : Parts J C) v => On U w key g s F O v ∧ if j ∈ S \ C then Sends g s j (c j) a v else a = none) (μ := fun v => v.count.2.2)
    (w := fun j => if j ∈ S \ C then 1 else 0) (fun j a v v' k m => ⟨(m k.1).1, by
      have := k.2
      split_ifs at this ⊢
      exacts [this.more k.1 (m k.1).1 (m k.1).2, this]⟩) (fun j v a v' i h => ?_) h ⟨i, rfl, rfl⟩
  · refine ⟨this.1.1, (this.2.1 i).2, fun j => (this.2.2.1 j).2, le_of_eq_of_le ?_ this.2.2.2⟩
    rw [sum_ite_mem, univ_inter, ← card_eq_sum_ones]
  obtain ⟨i, b₁, b₂⟩ := i
  rcases path_ite.1 h with ⟨m, h⟩ | ⟨m, rfl, rfl⟩
  · obtain ⟨r, h₀, rfl⟩ := path_map.1 h
    replace h := path_call.1 h₀
    obtain ⟨e₁, e₂, -, k⟩ := K.prove p X J C U w Q ε key g K.fine K.ok v v' j (c j) r i.up (mem_sdiff.1 m).2 (i.front ▸ named) h.1
    obtain ⟨b, d⟩ := K.step h i trivial (congrArg (·.1.1.1) e₂) (congrArg (·.1.front) e₁)
    refine ⟨⟨b, e₁.trans b₁, e₂.trans b₂⟩, fun _ => ⟨b, d⟩, ⟨b, ?_⟩, by rw [(K.rec' h.1).1, if_pos m]; exact le_rfl⟩
    replace k := k.resolve_left h.2
    have st : v.state = u.state := congrArg (·.1.1.1) b₂
    rw [if_pos m, Sends, ← said_calm i.calm]
    split_ifs with q
    · have o : Owes v j (c j) := by
        have := owes j m (st ▸ q)
        unfold Owes at this ⊢
        rwa [st, show v.board = u.board from congrArg (·.1) b₁]
      obtain ⟨t, σ, rfl, k'⟩ := k.1 o
      exact ⟨t, σ, rfl, k'⟩
    · rw [k.2 q]; rfl
  · exact ⟨⟨i, b₁, b₂⟩, fun i => ⟨i, .refl _⟩, ⟨i, by rw [if_neg m]⟩, by rw [if_neg m]; exact le_rfl⟩
/-- The verdicts, one prover after the other. -/
theorem Kit.all {Z : J.Cheats C} {c : p.Party → J.Matter} {m : p.Party → Parts J C} {u₀ : Sim J C} (i₀ : On U w key g s F O u₀) (L : List p.Party) (nodup : L.Nodup)
    (fit : ∀ j ∈ L, Proper' (c j) ∧ Allowed C (claimOf (low g) F j (c j)) ∧ ∀ n ∈ (sourcesOf (c j)).2, J.Y.Stands F (sourcesOf (c j)).1 ∧ n ∈ O)
    {ρ r : p.Party → Option Prop} {N N' : J.Net Z.σ}
    (h : Runs' U w Q key g (L.foldlM (fun s j => (m j).elim (pure s) fun m => (fun r => (update s.1 j r.1, r.2)) <$> Knit.verdict Z j (c j) m s.2) (ρ, N)) u (r, N') u')
    (i : On U w key g s F O u) (m₀ : More u₀ u) (front : N.front = F) (begun : N.begun = O) (off : N.off ⊆ C) (named : ∀ y, F.names (some y) ≠ none → y ∈ N.fixed)
    (shown : ∀ j ∈ C, j ∈ u.book.shown) (new : ∀ j ∈ L, ρ j = none) (sends : ∀ j ∈ L, j ∉ C → Sends g s j (c j) (m j) u) :
    N'.off ⊆ C ∧ (∀ j ∉ L, r j = ρ j) ∧ (∀ j ∈ L, Judged U g s u₀ j (c j) (r j)) ∧ u.count.2.2 + #{j ∈ L.toFinset | r j ≠ none} ≤ u'.count.2.2 := by
  induction L generalizing ρ N u with
  | nil =>
    obtain ⟨e, rfl⟩ := h
    cases e
    exact ⟨off, fun _ _ => rfl, nofun, by simp⟩
  | cons j L ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨⟨ρ₁, N₁⟩, v, h₁, h₂⟩ := path_bind.1 h
    obtain ⟨out, nodup⟩ := List.nodup_cons.1 nodup
    have first : On U w key g s F O v ∧ More u v ∧ N₁.front = F ∧ N₁.begun = O ∧ N₁.fixed = N.fixed ∧ N₁.off ⊆ C ∧ (∀ x ≠ j, ρ₁ x = ρ x) ∧
        Judged U g s u₀ j (c j) (ρ₁ j) ∧ (ρ₁ j ≠ none → u.count.2.2 + 1 ≤ v.count.2.2) := by
      have send := sends j List.mem_cons_self
      have z := new j List.mem_cons_self
      obtain ⟨f₁, f₂, f₃⟩ := fit j List.mem_cons_self
      rcases e : m j with _ | y <;> rw [e] at h₁ send
      · obtain ⟨e, rfl⟩ := h₁
        cases e
        refine ⟨i, .refl _, front, begun, rfl, off, fun _ _ => rfl, ⟨fun hj => ?_, fun _ => by rw [z]; nofun⟩, fun x => (x z).elim⟩
        have := send hj
        unfold Sends at this
        split_ifs at this ⊢
        · obtain ⟨_, _, e, -⟩ := this; cases e
        · exact z
      · obtain ⟨⟨t₀, N₂⟩, h₀, e⟩ := path_map.1 h₁
        cases e
        have told (hj : j ∉ C) : Said s j (c j) ∧ ∃ t, y.1 = t.map (·.1) ∧ Given g u j (c j) t y.2 := by
          have := send hj
          unfold Sends at this
          split_ifs at this with k
          obtain ⟨t, σ, e, b⟩ := this
          cases e
          exact ⟨k, t, rfl, b⟩
        have stands (k : Said s j (c j)) : J.Y.Stands F (sourcesOf (c j)).1 ∧ ∀ n ∈ (sourcesOf (c j)).2, n ∈ O := by
          refine ⟨?_, fun n hn => (f₃ n hn).2⟩
          revert k f₃
          cases c j with
          | inl x => exact fun _ k => K.stands i k
          | inr x => exact fun f₃ _ => (f₃ x.1 (List.mem_singleton_self _)).1
        obtain ⟨a₁, a₂, a₃, a₃', a₄, a₅, a₆, a₇, a₈⟩ := K.verdict h₀ i front begun off named shown f₁ f₂ fun hj => ⟨stands (told hj).1, (told hj).2⟩
        refine ⟨a₁, a₂, a₃, a₃', a₄, a₅, fun x hx => update_of_ne hx .., ?_⟩
        dsimp only
        rw [update_self]
        exact ⟨⟨fun hj => by rw [a₆ hj, if_pos (told hj).1], fun hj t ht y => let k := a₇ hj t ht y; cleared_back i₀ i m₀ k.1.1 k.1.2 k.2⟩, a₈⟩
    obtain ⟨a₁, a₂, a₃, a₃', a₄, a₅, a₆, a₇, a₈⟩ := first
    have ne {x} (hx : x ∈ L) : x ≠ j := fun e => out (e ▸ hx)
    obtain ⟨b₁, b₂, b₃, b₄⟩ := ih nodup (fun x hx => fit x (List.mem_cons_of_mem _ hx)) h₂ a₁ (m₀.trans a₂) a₃ a₃' a₅ (a₄ ▸ named) (fun x hx => a₂.shown (shown x hx))
      (fun x hx => (a₆ x (ne hx)).trans (new x (List.mem_cons_of_mem _ hx))) fun x hx hc => (sends x (List.mem_cons_of_mem _ hx) hc).more i a₁ a₂
    refine ⟨b₁, fun x hx => (b₂ x fun e => hx (List.mem_cons_of_mem _ e)).trans (a₆ x fun e => hx (e ▸ List.mem_cons_self)), fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [b₂ x out ▸ a₇, b₃ x hx]
    · rw [List.toFinset_cons, filter_insert, b₂ j out]
      have := a₂.count
      split_ifs with k
      · have := a₈ k
        have := card_insert_le j {x ∈ L.toFinset | r x ≠ none}
        omega
      · omega
end Verdict
open Verdict

theorem verdicts_of (along : Along) (tells : Tells) (keeps : Keeps) (recorded : Recorded) (quorum : Quorum) (moves : OnMoves)
    (small : OnSmall) (prove : OnProve) (answer : OnAnswer) : Verdicts := by
  intro p X J _ _ _ C U w Q ε key g fine ok Z S c N N' u u' r up ready filed fit owes h
  have K : Kit J C U ε := ⟨fine, ok, along, tells, keeps, recorded, quorum, moves, small, prove, answer⟩
  refine or_iff_not_imp_left.2 fun good => ?_
  have i : On U w key g u.state u.front N.begun u := ⟨up, fun b => good (Path.keeps (I := Sim.Bad) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ e i => ⟨(K.rec' e).2 i, trivial⟩) h b).1, .refl _, rfl, filed.begun⟩
  have h := K.runs h good
  simp only [Knit.accounts, Knit.gather, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, u₁, h₁, ⟨b, N₁⟩, u₂, h₂, rfl, rfl⟩, h⟩ := h
  obtain ⟨i₁, m₁, sends, count⟩ := K.proofs h₁ i ready.named owes
  obtain ⟨i₂, m₂, o, T, e⟩ := K.tell h₂ i₁ filed.front rfl filed.named
  obtain rfl : N₁ = _ := e
  obtain ⟨b₁, b₂, b₃, b₄⟩ := K.all i S.toList S.nodup_toList (fun j hj => let k := fit j (mem_toList.1 hj)
      ⟨k.1, k.2.1, fun n hn => ⟨filed.front ▸ (k.2.2 n hn).1, (k.2.2 n hn).2 n hn⟩⟩) h i₂ (m₁.trans m₂) filed.front rfl filed.off filed.named
    (fun j hj => (m₁.trans m₂).shown (ready.shown j hj)) (fun _ _ => rfl) fun j hj hc => by
      have := sends j
      rw [if_pos (mem_sdiff.2 ⟨mem_toList.1 hj, hc⟩)] at this
      dsimp only
      rw [if_neg fun k => hc (mem_inter.1 k).2]
      exact this.more i₁ i₂ m₂
  refine ⟨b₁, fun j hj => b₂ j fun k => hj (mem_toList.1 k), fun j hj => ?_, fun j hj => (b₃ j (mem_toList.2 (mem_inter.1 hj).1)).2 (mem_inter.1 hj).2, ?_⟩
  · have k := (b₃ j (mem_toList.2 (mem_sdiff.1 hj).1)).1 (mem_sdiff.1 hj).2
    refine ⟨fun o => ?_, fun n => by rw [k, if_neg n]⟩
    have : Said u.state j (c j) := by
      revert o
      cases c j with
      | inl x => exact id
      | inr x => exact fun _ => trivial
    rw [k, if_pos this]
  · have := m₂.count
    have : #{j ∈ S ∩ C | r j ≠ none} ≤ #{j ∈ S.toList.toFinset | r j ≠ none} := card_le_card (filter_subset_filter _ (by simp))
    omega

end RobustTables.Passes.Onward
