import Moulin.Proof.Chain.OnePlant
import Moulin.Proof.Signer.U.Plan
import Moulin.Proof.Signer.U.UpBase
open Common Common.Hop Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Firm.Above
open Classical Function Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.OneKey
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key)
open scoped ENNReal
variable {Q β γ : Type} {R : Q → Type} (C : Caps)

section Via
variable (h : Bytes → Prog Q R Out) (r : Row) (pk : PK)
theorem point_via (m : Bytes) (s : Sig) : (point (call : Bytes → Common.P Out) pk m s).via h = point h pk m s := by
  simp only [point, recompute, Hop.via_bind, Hop.via_pure, Listed.via_verify, Listed.via_digest, via_call]
theorem spots_via (f : Two') : (spots (call : Bytes → Common.P Out) pk f).via h = spots h pk f := by
  simp only [spots, Hop.via_bind, Hop.via_pure, point_via]
theorem given_via (l t : Log) : (given (call : Bytes → Common.P Out) r pk l t).via h = given h r pk l t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨u, v⟩ := e
    cases u with
    | commit no i m aw sh =>
      simp only [given, pickOffset, Hop.via_bind, Hop.via_map, Hop.via_pure, Listed.via_digest, via_each, via_call, ih]
    | _ => exact ih
theorem wins_via (l : Log) (f : Two') : (wins (call : Bytes → Common.P Out) r pk l f).via h = wins h r pk l f := by
  simp only [wins, Hop.via_bind, Hop.via_pure, spots_via, given_via]
end Via

theorem quiet_map {c : Q → Bool} (f : β → γ) {p : Prog Q R β} (h : p.Calls c 0) : (f <$> p).Calls c 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun v => by have := h.2 v; rw [Nat.zero_sub] at this ⊢; exact ih v this⟩
theorem quiet_moves {c : Q → Bool} (ω x k) : (Chain.moves (R := R) C ω x k).Calls c 0 := by
  cases x with
  | mask j rid => simp only [Chain.moves]; split_ifs; exacts [fun _ => trivial, trivial]
  | seed j =>
    simp only [Chain.moves]; split
    · refine quiet_map _ ?_; cases (if j = 0 then ω else none); exacts [fun _ => trivial, trivial]
    · trivial
  | sums j => simp only [Chain.moves]; split; exacts [fun _ => trivial, trivial]
  | publish => trivial
  | use u => trivial
def uses : Ask ⊕ Ora → Bool | .inl (.use _) => true | _ => false
theorem quiet_core (x : Call) (s : Upper) (hx : ∀ u, x ≠ .under 0 (.use u)) : (coreHost C x s).Calls uses 0 := by
  obtain ⟨A, ω, k⟩ := s
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | κ, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [coreHost, Chain.toCore]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · rcases k with _ | k
    · cases x <;> first | trivial | exact (hx _ rfl).elim
    · cases x with
      | use u => exact (hx _ rfl).elim
      | publish =>
        simp only [coreHost, Chain.toCore]; split
        · exact ⟨le_rfl, fun | some _ => fun _ => trivial | none => trivial⟩
        · trivial
      | _ => exact quiet_map _ (quiet_moves ..)
  · cases k <;> trivial
abbrev listed := listing (realHost C) fun x v (_ : Pair × State) => added x v
theorem nest_core (G : (z : Ora ⊕ Bytes) → OneKey.Cells z) (x : Call) (t : Upper × Pair × State) (l : Log) :
    fixed G (Law.nest (coreHost C) (under Ora.Ans (listed C)) x (t.1, t.2, l)) =
      (fixed G (joined C x t)).map fun r => (r.1, r.2.1, r.2.2, adds 0 x r.1 l) := by
  by_cases hx : ∀ u, x ≠ .under 0 (.use u)
  · have e (v) : adds 0 x v l = l := by
      rcases x with z | cls | ⟨j, y⟩
      · rfl
      · rfl
      cases y <;> cases v <;> first | rfl | exact if_neg fun c => hx _ (by rw [c])
    rw [joined, Law.nest, Law.nest]; dsimp only
    rw [serve_quiet (realHost C) _ uses (by rintro (_ | _ | _) e <;> first | exact fun _ _ _ => rfl | cases e) _
      (quiet_core C x _ hx)]
    simp only [fixed_map, PMF.map_comp, e]; rfl
  · obtain ⟨u, rfl⟩ : ∃ u, x = .under 0 (.use u) := by simpa using hx
    have e (t) : coreHost C (.under 0 (.use u)) t = .ask (.inl (.use u)) fun v => .ret (v, t) := rfl
    rw [joined, Law.nest, Law.nest, fixed_map, fixed_map]; dsimp only
    rw [e, fixed_below_ask, fixed_below_ask, listed, listing]
    simp only [fixed_map, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨v, _⟩ => by cases v <;> rfl)

def pleas (o : Plea) : Claim :=
  (o.pair.bind fun f => if f.1 = 0 then some f.2 else none, (o.guesses.filter (·.1 = 0)).map (·.2))
def lastOf (o : Claim) (s : (Pair × State) × Log) : Common.P Bool := (· && decide (Guard false s.1)) <$> ending o s.1.2 s.2
theorem plant_last (G : (z : Ora ⊕ Bytes) → OneKey.Cells z) (s ω A) (o : Plea) (l : List KeyState) (b : ℕ → Log)
    (t : Upper × Pair × State) (h : Fits s ω A l t) :
    fixed (laid G ω A) (verdict o (passing l) b) true ≤ fixed G (second (lastOf (pleas o) (t.2, b 0))) true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨cls, s, runs, shown, live, tries⟩, rfl, rfl, -, hl, rfl⟩
  · rw [passing, List.map_nil, verdict_nil]; exact zero_le
  dsimp only at hl
  subst hl
  simp only [passing, List.map_cons, List.map_nil]
  split_ifs with hp
  swap; · rw [verdict_dead _ _ _ rfl]; exact zero_le
  rcases shown with _ | shown
  · rw [verdict_dead _ _ _ rfl]; exact zero_le
  rw [fixed_second', lastOf, fixed_map, decide_eq_true (by simpa [Guard] using hp),
    show (· && true) = id from funext Bool.and_true, PMF.map_id, fixed_verdict]
  simp only [ending, Option.map_some, Option.elim_some]
  rw [fixed_or]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨⟨_ | j, g⟩, hg, k, hk, x, hx, hf⟩ := h1
    · obtain ⟨⟩ := hk
      obtain ⟨⟩ := hx
      exact (h2 ⟨g, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hg, rfl⟩, rfl⟩, hf⟩).elim
    · simp at hk
  · exact PMF.coe_le_one ..
  · obtain ⟨_ | ⟨_ | j, f⟩, gs⟩ := o
    · exact le_rfl
    · refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
      exact (congrArg (fixed (laid G ω A)) (wins_via hashX ..).symm).trans (fixed_hash ..)
    · exact le_rfl
variable (B : Caller)
def above (s₀ : Option Pair) (ω₀ : Option Omega) : X Bool := play (pure ((), [], fun _ => []))
  (listing (mid C s₀ ω₀) fun x v _ => logged x v) (fun o s => verdict o (passing s.1) s.2) B
def below' (A : Mat) (s : Pair) (ω : Omega) : Prog (Ora ⊕ Bytes) OneKey.Cells Bool :=
  play (pure ((), (A, ω, none), (s, State.start A (image A s)), [])) (Law.nest (coreHost C) (under Ora.Ans (listed C)))
    (fun o t => second (lastOf (pleas o) t.2)) B
theorem above_early : lazy Ora.law (above C B none none) (fun _ => none) true ≤
    avg keyLaw fun s => avg (unif Omega) fun ω => lazy Ora.law (above C B (some s) (some ω)) (fun _ => none) true := by
  refine (lazy_le_cover Ora.law (p' := .draw keyLaw fun s => .draw (unif Omega) fun ω => above C B (some s) (some ω))
    (T' := fun _ => none) fun g => le_of_eq ?_).trans (le_of_eq ?_)
  · simp only [fixed, bind_true, above, fixed_listed]
    rw [late_key]
    exact congrArg _ (funext fun s => late_omega ..)
  · simp only [lazy_draw, bind_true]
theorem above_le (T : Tools) (s : Pair) (ω : Omega) : lazy Ora.law (above C B (some s) (some ω)) (fun _ => none) true ≤
    avg (unif Mat) fun A => lazy cellLaw (below' C B A s ω) (fun _ => none) true := by
  rw [← lazy_spot T, ← fill (z := .inl (.a (rhoOf ω))) _ rfl, bind_true]
  refine avg_mono' _ fun A => lazy_le_cover cellLaw fun G => ?_
  rw [fixed_via' _ (laid G ω A)]
  · simp only [above, below', fixed_play, fixed_pure, avg_pure]
    refine val_le_rel (fun x y => Fits s ω A x.1 (y.1, y.2.1) ∧ x.2 0 = y.2.2) ?_ ?_ _ _ _ ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    · rintro o ⟨l, b⟩ ⟨u, σ, _⟩ ⟨r, rfl⟩
      exact plant_last G s ω A o l b (u, σ) r
    · rintro x ⟨l, b⟩ ⟨u, σ, _⟩ F F' ⟨r, rfl⟩ hF
      refine le_of_le_of_eq ?_ (congrArg (avg · F') (nest_core C G x (u, σ) (b 0)).symm)
      rw [listing, fixed_map, avg_map, avg_map]
      exact mid_step C G s ω A x l (u, σ) _ _ r fun v s t k => hF _ _ _ ⟨k, logged_at ..⟩
  · intro z
    refine congrArg PMF.pure (?_ : spotted z (cover _ G (spot z)) = _)
    rcases z with y | rho | ⟨rid, w⟩
    · simp [spot, spotted, laid, cover]
    · by_cases e : rho = rhoOf ω
      · subst e; simp [spot, spotted, laid, cover]
      · simp [spot, spotted, laid, cover, e]
    · simp [spot, spotted, laid, cover]
theorem _root_.Moulin.Proof.Firm.plants (T : Tools) : Plants := by
  intro C B
  have right : (core C).chance ((toCore C).run B) = (lazy cellLaw (.draw (unif Mat) fun A => .draw keyLaw fun s =>
      .draw (unif Omega) fun ω => below' C B A s ω) (fun _ => none) true).toReal := (comp_on ..).trans (chance_on ..)
  rw [right, single, chance_on, ← mid_none]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((above_early C B).trans ?_)
  simp only [lazy_draw, bind_true]
  rw [avg_swap (unif Mat)]
  refine avg_mono' _ fun s => ?_
  rw [avg_swap (unif Mat)]
  exact avg_mono' _ fun ω => above_le C B T s ω
end Moulin.Proof.Firm.Above
