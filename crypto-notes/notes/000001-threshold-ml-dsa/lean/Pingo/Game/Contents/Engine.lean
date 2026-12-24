import Pingo.Statement.Contents
import Pingo.Game.Engine.Join

/-! # Pingo: the engine can stand in for the functionality, at complete contents

The two links of `Game/Engine` couple the games move by move and keep the desks equal, so they keep the records of bindings equal. -/
noncomputable section
namespace Pingo.Game.Contents
open Classical Finset Function
open Common Common.Threshold Pingo.Contents Game.Engine
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

theorem under_noting {Q Q' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (note : (x : Q) → R x → σ → Set β) (x : Q) (u : (σ × Set β) × τ) :
    under g (noting k note) x u = (under g k x (u.1.1, u.2)).map fun r => (r.1, (r.2.1, u.1.2 ∪ note x r.1 r.2.1), r.2.2) := by
  simp only [under, noting, lawWith_map, PMF.map_comp]; rfl

section Game
variable {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (plain : S.In → In Γ) (desk : S.State → Desk Γ)
/-- The answers of the game, with the record. -/
abbrev answering := noting (model S).answer fun x a g => bindings S plain (fun i => desk (g.state i)) x a
/-- The verdict on the last state and the record. -/
def verdict (C : Finset (Party Γ)) (r : Forgery (types Γ) × Config S × Set (Party Γ × Content Γ)) : Prog O RO Prop := do
  pure ((← (model S).valid r.2.1.log 4 r.1) ∧ ¬ ∃ x : Content Γ, x.msg = r.1.msg ∧ x.Complete C r.2.2)
theorem game_eq (A) : game S plain desk C A = S.setup >>= fun z => (A (z.1, fun i => if i ∈ C then some (z.2.1 i) else none)).serve
    (answering S plain desk) (⟨⟨z.1, C.toList.map .corrupt⟩, z.2.1, z.2.2⟩, ∅) >>= verdict S C := rfl
/-- The move is a Reveal. -/
def Reveals (x : Move S) : Prop := ∃ i n y k b cm σ, x = .step i n (.inr y) ∧ plain y = .reveal k b cm σ
variable {S plain}
theorem bindings_none {x : Move S} (h : ¬ Reveals S plain x) (d a) : bindings S plain d x a = ∅ := by
  unfold bindings
  split
  · exact Set.eq_empty_of_forall_notMem fun z ⟨_, _, _, _, _, _, _, _, e, _⟩ => h ⟨_, _, _, _, _, _, _, rfl, e⟩
  · rfl
end Game

/-- The answers of the environment, with the record. -/
abbrev fronting (C : Finset (Party Γ)) (T : Tapes Γ) (S : κ.Pages) :=
  noting (Front.move C T S) fun x a s => bindings (whole κ) (·.plain) (fun i => (s.state i).desk) x a
/-- The run of `played` with the record, and the verdict at complete contents. -/
def play (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) : Play κ C := fun x T S => do
  let r ← (A (x.1, fun i => if i ∈ C then some { state := x.2 i } else none)).serve (fronting C T S)
    ({ log := ⟨x.1, C.toList.map .corrupt⟩, state := x.2 }, ∅)
  let ok ← sample (lawWith (ro (laws Γ)) ((scheme Γ).verify x.1 r.1.origin.key r.1.msg r.1.sig) r.2.1.tab)
  pure ((ok.1 ∧ (model (whole κ)).Protects r.2.1.log (strictAt 4) r.1.origin) ∧
    ¬ ∃ z : Content Γ, z.msg = r.1.msg ∧ z.Complete C r.2.2)
theorem play_hashes {A} {N : Budget} (h : N.Covers A) (x T S) : Law.Calls Call.hashes (play (κ := κ) C A x T S) (N.q + N.m) :=
  calls_then (calls_serve (h := fronting C T S) (fun x s => calls_map (hashes_move T S x s.1) _) (calls_sum (h _).1 (h _).2.1) _) fun _ =>
    only_bind (Within.sample _) fun _ => only_pure _
theorem play_draws {A} {N : Budget} (h : N.Covers A) (x T S) : Law.Calls Call.draws (play (κ := κ) C A x T S) N.n :=
  calls_then (calls_serve (h := fronting C T S) (fun x s => calls_map (draws_move T S x s.1) _) (h _).2.2.1 _) fun _ =>
    only_bind (Within.sample _) fun _ => only_pure _

/-! ## The link to the real world -/
theorem play_real (A : Adversary (whole κ) (Forgery (types Γ))) (x : Public Γ.X × (Party Γ → State Γ))
    (hx : ∀ i n, (x.2 i).desk.pool n = none) (T S hid) :
    mean (lawWith (ro (lawsAll κ)) ((A (x.1, fun i => if i ∈ C then some { state := x.2 i } else none)).serve
        (answering (whole κ) (·.plain) (·.state.desk))
        (⟨⟨x.1, C.toList.map .corrupt⟩, fun i => { state := x.2 i }, mixed T S hid⟩, ∅) >>= verdict _ C) fun _ => none)
        (fun r => ind r.1) ≤
      mean (lawWith (watched rhost) (play C A x T S) ({}, ⟨hid, some (κ.table C S (Engine.bitsAt κ T)), fun _ _ => .unused⟩, fun _ => none))
        fun r => ind (r.1 ∨ r.2.1.bad) := by
  rw [play, mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve]
  refine cmean (run_right (Inv := fun u v => Joint T S hid x.1 (u.1.1, u.2) (v.1.1, v.2) ∧ u.1.2 = v.1.2)
    (Bad := fun v => v.2.1.bad) (fun x v b r hr => ?_) (fun y u v h => ?_) _ ⟨⟨rfl, rfl, corrupt_first _, rfl, fun _ => rfl, ⟨rfl, rfl⟩,
      ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun i n _ _ _ e => ?_, fun i n _ _ e => (e (hx i n)).elim, fun _ _ _ => rfl⟩, rfl⟩)
    (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := fun u : Back κ C => u.1.bad) (watched_bad _) _ b a ha
  · rw [under_noting, under_noting]
    refine cmap (move_real y h.1) fun r r' k => k.imp_left fun k => ⟨k.1, k.2, ?_⟩
    simp only [h.2, k.1, show ∀ i, (r.2.1.state i).state = r'.2.1.state i from k.2.core.state]
  · cases (hx i n).symm.trans e
  rintro ⟨f, ⟨g, B⟩, t⟩ ⟨f', ⟨s, B'⟩, b⟩ k
  simp only [mean_lawWith_sample_seq, mean_lawWith_pure]
  rcases k with ⟨rfl, k, rfl⟩ | k
  · simp only [verdict, Model.valid, bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_pure]
    have hl : g.log = s.log := k.log
    rw [hl]
    exact cmean (verify_real k.core.tabs x.1 f.origin.key f.msg f.sig) (fun _ => ind_le_one _) fun a a' e => ind_mono fun z =>
      .inl ⟨⟨e ▸ z.1.1, z.1.2⟩, z.2⟩
  · simp only [show b.1.bad from k, or_true, ind_pos trivial, mean_const]
    exact mean_le _ fun _ _ => ind_le_one _

/-! ## The link from the ideal world -/
/-- The game of `scheme` over its oracles, with the record. -/
abbrev keeping (Γ : Family) := under (ro (laws Γ)) (answering (scheme Γ) id (·.desk))
/-- One for a Reveal. -/
def tally (x : Move (scheme Γ)) (t : Unit) : ℕ × Unit := (if Reveals (scheme Γ) id x then 1 else 0, t)
/-- A program that sends no Reveal leaves the record as it is. -/
theorem silent {α : Type} {p : Moves Γ α} (h : Pays tally () p () 0) (g B t) :
    lawWith (keeping Γ) p ((g, B), t) = (lawWith (gameHost Γ) p (g, t)).map fun r => (r.1, (r.2.1, B), r.2.2) := by
  induction p generalizing g t with
  | ret a => exact (PMF.pure_map (fun r : α × Config (scheme Γ) × Table Γ => (r.1, (r.2.1, B), r.2.2)) (a, g, t)).symm
  | draw p k ih =>
    simp only [lawWith, PMF.map_bind]
    exact bind_congr_support _ fun b hb => ih b (h b hb) g t
  | ask x k ih =>
    have no : ¬ Reveals (scheme Γ) id x := fun r => by simpa [tally, r] using h.1
    simp only [lawWith, PMF.map_bind, keeping, under_noting, PMF.bind_map, bindings_none no, Set.union_empty]
    exact congrArg _ (funext fun r => ih r.1 (by simpa only [Nat.zero_sub] using h.2 r.1) _ _)
/-- The moves that stand for one move of `whole` add its bindings. -/
theorem relayed (S : κ.Pages) (x : Move (whole κ)) (R : Relay κ C) (g B t) :
    under (keeping Γ) (Relay.move S) x (R, (g, B), t) = (under (gameHost Γ) (Relay.move S) x (R, g, t)).map fun r =>
      (r.1, r.2.1, (r.2.2.1, B ∪ bindings (whole κ) (·.plain) (fun i => (r.2.2.1.state i).desk) x r.1), r.2.2.2) := by
  by_cases k : Reveals (whole κ) (·.plain) x
  · obtain ⟨i, n, y, k, b, cm, σ, rfl, e⟩ := k
    obtain rfl : y = .old (.reveal k b cm σ) := by cases y <;> cases e; rfl
    simp only [under]
    rw [right_last (fun _ _ _ e => by cases e) fun _ _ _ _ => ⟨_, rfl⟩]
    simp only [Relay.hand, makes, lawWith_map, lawWith_call, keeping, under_noting, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨a, g', t'⟩ => ?_)
    cases a <;> rfl
  · have p := pays_move (w := tally) (fun y t a => by
      rw [tally, if_neg]; rintro ⟨_, _, _, _, _, _, _, rfl, -⟩; exact a) (fun _ _ _ => rfl) S x R ()
    have z : ((plainStep x).elim (0, ()) (tally · ())).1 = 0 := by
      rcases x with _ | ⟨i, n, c | y⟩ | _ | _ <;> try rfl
      · exact if_neg fun ⟨_, _, _, _, _, _, _, e, _⟩ => nomatch e
      · exact if_neg fun ⟨_, _, _, _, _, _, _, e, e'⟩ => by cases e; exact k ⟨_, _, _, _, _, _, _, rfl, e'⟩
    simp only [under, silent (z ▸ p), PMF.map_comp, bindings_none k, Set.union_empty]
    rfl
theorem play_ideal (A : Adversary (whole κ) (Forgery (types Γ))) (φ : Engine.Fixed κ C) (a d) :
    mean (lawWith (leftHost φ.ρ) (play C A (dealt a d) φ.T φ.S) φ.first) (fun r => ind (r.1 ∧ ¬ r.2.1.bad)) ≤
      mean (lawWith (under (keeping Γ) (Relay.move (C := C) φ.S))
        (A ((dealt a d).1, fun i => if i ∈ C then some { state := (dealt a d).2 i } else none))
        ({}, (⟨⟨(dealt a d).1, C.toList.map .corrupt⟩, (dealt a d).2,
          ⟨mixT (κ := κ) C φ.T φ.b, fairOf φ.ρ, fun _ _ _ => False, fun _ _ _ => none⟩⟩, ∅), fun _ => none)) fun r =>
        mean (lawWith (ro (laws Γ)) (verdict _ C (r.1, r.2.2.1)) r.2.2.2) fun y => ind y.1 := by
  simp only [play, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_sample, mean_lawWith_pure]
  refine cmean (run_left (Inv := fun u v => Link φ (u.1.1, u.2) (v.1, v.2.1.1, v.2.2) ∧ u.1.2 = v.2.1.2) (Bad := fun u => u.2.1.bad)
    (fun x a h r hr => ?_) (fun x u v h => ?_) _ ⟨link_first a d, rfl⟩) (fun _ => mean_ind_le_one _ _) ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := fun u : World' κ C => u.1.bad) bad_stays _ h y hy
  · obtain ⟨R, ⟨g, B⟩, t⟩ := v
    rw [under_noting, relayed]
    refine cmap (move_coupled x _ _ h.1) fun r r' k => k.imp_left fun k => ⟨k.1, k.2, ?_⟩
    simp only [h.2, k.1, show r.2.1.state = r'.2.2.1.state from k.2.1.core.state]
  · rintro ⟨f, ⟨s, B⟩, u⟩ ⟨_, R, ⟨g, B'⟩, t⟩ (⟨rfl, ⟨h, -⟩, rfl⟩ | k)
    · simp only [verdict, Model.valid, mean_lawWith_seq, mean_lawWith_pure]
      exact cmean (run_within (Inv := Tables u.2) (verify_within g.log.pub _ _ _) (fun y hy _ _ k => k.ro hy) h.core.tables)
        (fun _ => ind_le_one _) fun r r' k => ind_mono fun z => ⟨⟨k.1 ▸ z.1.1.1, (h.core.alike.verdicts f).1.1 z.1.1.2⟩, z.1.2⟩
    · exact (mean_le _ fun _ _ => (ind_neg fun z => z.2 k).le).trans zero_le

theorem withEngine : Contents.WithEngine := fun Γ κ C A _ hr hC hκ hN => by
  refine engine_of hr hC hκ (play_hashes hN) (play_draws hN) ?_ (Env.pr_nonneg _ _) ?_
  · rw [wholeForgery, game_eq]
    exact toReal_of (G := fun z => (A (z.1, fun i => if i ∈ C then some (z.2.1 i) else none)).serve
      (answering (whole κ) (·.plain) (·.state.desk)) (⟨⟨z.1, C.toList.map .corrupt⟩, z.2.1, z.2.2⟩, ∅) >>= verdict _ C)
      fun a d T S hid => play_real A (dealt a d) (fun _ _ => rfl) T S hid
  · simp only [Contents.forgery, game_eq, relay, bind_assoc, serve_seq, serve_sample, bind_map_left]
    refine fromIdeal_of (G := fun z S => (Prod.fst <$> (A (z.1, fun i => (if i ∈ C then some (z.2.1 i) else none).map
      fun x => { state := x })).serve (Relay.move (C := C) S) {}).serve (answering (scheme Γ) id (·.desk))
        (⟨⟨z.1, C.toList.map .corrupt⟩, z.2.1, z.2.2⟩, ∅) >>= verdict _ C) fun φ a d => (play_ideal A φ a d).trans (le_of_eq ?_)
    simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_map, apply_ite (Option.map _), Option.map_some, Option.map_none]
end Pingo.Game.Contents
