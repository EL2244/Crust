import ExactSeeds.Robust.Proof.Join.CountsFront
/-! # The offers that the simulator of batches may cause -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Counting
open Classical Finset Function Common
open SlotBatch.Joined.Proof
open RobustTools (Extra)
open RobustTools.Extra (speaks hears redraws relays takes)
open SeedEngine (Setting)
open SeedEngine.Setting

variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}

/-! ## Honest code -/

section Honest
variable {Q : Type} {R : Q → Type} {c : Q → ℕ} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} (h : ∀ z, (ask z).Spent c (chains z))
include h
theorem free_grow (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Spent c 0)
    (n : ℕ) : (grow ask g j part n).Spent c 0 := by
  induction n with
  | zero => trivial
  | succ n ih => rw [grow]; exact Spent.first ih fun _ => Spent.first (hp _ _) fun _ => Spent.first (h _) fun _ => trivial
theorem free_trees (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) : (trees ask P g m l).Spent c 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => rw [trees]; exact Spent.first (free_grow h _ _ (fun _ _ => Spent.pure' _) _) fun _ => Spent.first ih fun _ => trivial
theorem one_advance (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) : (advance ask X P j v sent e).Spent c 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Spent.ite trivial (Spent.last (h _) fun _ => ?_)
    split_ifs
    all_goals first
      | exact Spent.first (Spent.map (h _)) fun _ => Spent.first (free_trees h ..) fun _ => trivial
      | exact Spent.first (Spent.map (h _)) fun _ => trivial
      | (rw [pure_bind]; exact Spent.first (free_trees h ..) fun _ => trivial)
      | trivial
end Honest
theorem free_speaks (L : G.Live) (t : G.Table) (j : G.H) : (speaks (E := E) X L t j).Spent chains 0 := by
  refine Spent.ite (Spent.map ?_) trivial
  unfold Live.send
  dsimp only
  refine Spent.ite ?_ trivial
  split
  · exact Spent.first (Spent.map (free_grow (fun _ => Spent.call' le_rfl) _ _ (fun _ _ => Spent.pure' _) _)) fun _ => trivial
  · trivial
theorem one_hears (L : G.Live) (t : G.Table) (j : G.H) (e : G.Str) : (hears (E := E) X L t j e).Spent chains 1 := by
  refine Spent.last (one_advance (fun _ => Spent.call' le_rfl) ..) fun a => ?_
  cases a
  exacts [trivial, Spent.map (free_speaks ..)]

/-! ## The simulator of the engine -/

theorem three_spoils (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (Setting.spoils N P t rid T).Spent advCost 3 := by
  unfold Setting.spoils
  refine Spent.ite (Spent.last (Spent.call' le_rfl) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [Spent.map (Spent.sample' _), trivial]
/-- The step that ends the rounds leaves three of the budget. -/
def Spare (o : G.Sent × G.Sim) (m : ℕ) : Prop := ∀ y, o.1 = .verdict y → 3 ≤ m
theorem pays_sends (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    Pays advCost Spare (sends X N s j n L T) 6 := by
  have all := spent_sends (X := X) N s j n L T
  unfold sends at all ⊢
  dsimp only at all ⊢
  split
  · next e =>
    rw [if_pos e] at all
    split
    · next e' =>
      rw [if_pos e'] at all
      have : (sendsRound s j n L T).Spent advCost 6 := by
        generalize sendsRound s j n L T = p at all
        generalize 6 = k at all
        induction p generalizing k with
        | ret => trivial
        | draw l f ih => exact fun b => ih b _ (all b)
        | ask x f ih => exact ⟨all.1, fun r => ih r _ (all.2 r)⟩
      exact .spend (b := 0) this fun _ => .pure' (a := 0) nofun
    · exact .pure' (a := 0) nofun
  · exact .spend (a := 3) (b := 3) (Spent.call' le_rfl) fun _ => .first (Spent.call' le_rfl) fun _ _ => .pure' (a := 3) fun _ _ => le_rfl
theorem pays_takes (s : G.Sim) (i : G.H) (n : ℕ) (c : G.Copy) (e : G.Str) : Pays advCost Spare (takes X M s i n c e) 16 := by
  unfold takes
  dsimp only
  split
  · refine .ite (fun _ => .spend (b := 15) (spent_advance ..) fun a => ?_) fun _ => .pure' (a := 0) nofun
    cases a with
    | none => exact .pure' (a := 0) nofun
    | some v =>
      dsimp only
      split
      · exact .spend (a := 9) (Spent.bind (spent_follows ..) (fun _ => three_spoils ..) le_rfl) (fun _ => pays_sends ..) le_rfl
      · exact (pays_sends ..).more (by decide)
  · exact .pure' (a := 0) nofun
theorem pays_relays (i : G.H) (n : ℕ) (s : E.Sim) (o : G.Sent × G.Sim) (m : ℕ) :
    Pays advCost (fun r m' => m' = m ∧ ∀ v, r.1 = some (v, none) → ∃ y, o.1 = .verdict y) (relays i n s o) m := by
  unfold relays
  split
  · dsimp only
    split
    · exact .first (Spent.map (spent_grow _ _ (fun _ _ => Spent.pure' _) _)) fun _ => .pure' ⟨rfl, fun _ e => by cases e⟩
    · exact .pure' ⟨rfl, fun _ e => by cases e⟩
  · next e _ => exact .pure' ⟨rfl, fun _ _ => ⟨_, e⟩⟩
  · exact .pure' ⟨rfl, nofun⟩
theorem six_join (i n y) (s : G.Sim) : (simulator X M (.join i n y) s).Spent advCost 6 := by
  simp only [simulator]
  split
  · split
    · exact Spent.ite (Spent.first (Spent.call' le_rfl) fun _ => spent_sends ..) (Spent.map (Spent.mono (spent_fails ..) (by decide)))
    · trivial
  · trivial
theorem three_verdict (i n y) (s : G.Sim) : (simulator X M (.verdict i n y) s).Spent advCost 3 := by
  simp only [simulator]
  split
  · split
    exacts [Spent.first (Spent.call' le_rfl) fun _ =>
      Spent.ite (Spent.last (Spent.call' le_rfl) fun _ => trivial) (Spent.map (spent_fails ..)), trivial]
  · trivial
theorem free_started (i n x rid) (s : G.Sim) : (simulator X M (.started i n x rid) s).Spent advCost 0 := by
  simp only [simulator]
  split
  exacts [trivial, fun _ => trivial]

/-! ## The simulator of batches -/

theorem three_redraws (y : G.Request) (rid : G.Dg) (T : G.Track) (s : E.Sim) : (redraws X M y rid T s).Spent advCost 3 := by
  unfold redraws
  refine Spent.ite trivial (Spent.last (three_spoils ..) fun _ => ?_)
  split
  exacts [trivial, fun _ => trivial]
theorem three_closes (i : G.H) (u) (s : E.Sim) : (Extra.closes X M i u s).Spent advCost 3 := by
  unfold Extra.closes
  dsimp only
  refine Spent.ite trivial ?_
  cases s.track u.req.prog u.view.rid
  exacts [trivial, Spent.ite trivial (Spent.map (three_redraws ..))]

variable {Q : Type} {R : Q → Type} {c : Q → ℕ} {up : (x : G.Both) → Prog Q R (Both.Ans G x)}
theorem costs_simulator (h : ∀ x, (up x).Spent c (Sum.elim (fun _ => 0) advCost x)) : Costs c (Extra.simulator (E := E) X M up) := by
  have adv {α : Type} {p : G.Acts α} {n} (hp : p.Spent advCost n) : (p.via fun x => up (.inr x)).Spent c n :=
    Spent.via (fun x => h (.inr x)) hp
  have code {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {n} (hp : p.Spent chains n) : (p.via fun z => up (.inr (.hash z))).Spent c n :=
    Spent.via (fun z => h (.inr (.hash z))) hp
  constructor
  case fix => exact fun _ _ _ => Spent.map (adv (Spent.map (Spent.call' le_rfl)))
  case draw => exact fun i _ => Spent.map (h (.inl _))
  case start =>
    refine fun i y p s => Spent.first (h (.inl _)) fun a => ?_
    split
    exacts [Spent.map (adv (free_started ..)), trivial]
  case go =>
    intro i n s
    simp only [Extra.simulator]
    split
    · exact Spent.map (Spent.mono (code (free_speaks ..)) (by decide))
    · exact Spent.ite trivial (Spent.first (h (.inl _)) fun _ =>
        Spent.map (adv (Spent.last (six_join ..) fun _ => (pays_relays ..).spent)))
    · trivial
  case reply =>
    intro i n e s
    simp only [Extra.simulator]
    split
    · exact .spend_map (b := 3) (code (one_hears ..)) fun _ _ _ => le_rfl
    · refine .ite (fun _ => .pure' (a := 0) nofun) fun _ => .first (h (.inl _)) fun _ => .via (fun x => h (.inr x)) ?_
      refine (pays_takes ..).bind fun o m q => (pays_relays ..).weaken ?_
      rintro r _ ⟨rfl, f⟩ v hv
      exact (f v hv).elim q
    · exact .pure' (a := 0) nofun
  case entry =>
    intro m i n check u s
    simp only [Extra.simulator]
    split
    · next e => exact Spent.last (Spent.mono (adv (three_closes ..)) (by simp [e.1])) fun _ _ => trivial
    · exact fun _ => trivial
  case finish =>
    intro i n s
    simp only [Extra.simulator]
    split
    exacts [Spent.ite (Spent.map (adv (three_verdict ..))) trivial, trivial]
  case result => exact fun i n _ => h (.inl _)
  case shows =>
    refine fun m i n u s => Spent.last ?_ fun _ _ => trivial
    cases s.track u.req.prog u.view.rid
    exacts [trivial, adv (three_redraws ..)]
end ExactSeeds.Robust.Join.Proof.Counting
