import Rime.Estimates.Repair.Proof.Identity.Base
import Rime.Estimates.Repair.Proof.Identity.Shape
import Rime.Proof.Identity.Hide
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity.Hide
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (hedged lazy_embed)
open Rime.Identity.Hide (KAns KCall KCell KReply Rest asks_map may restLaw)
set_option linter.unusedSectionVars false
variable [Spares]
variable {G : Setting} {T : Signer G} {Z α : Type} {V : Z → Type} {C' : PieceSet G} {ld : Party G} {w n : ℕ}

def Used : Ora T ⊕ Cell G → Prop | .inl _ | .inr (.seed ..) => True | _ => False
def Above : Sg G ⊕ Ora T ⊕ Cell G → Prop | .inl _ => True | .inr z => Used z
theorem used_base (p : X T α) : Rime.Keygen.Asks Used (p.via base) :=
  Rime.Keygen.asks_via (fun z => show Rime.Keygen.Asks Used (base z) from ⟨trivial, fun _ => trivial⟩) p
theorem used_priv (i : Party G) (p : X T α) : Rime.Keygen.Asks Used (p.via (priv i)) :=
  Rime.Keygen.asks_via (fun z => by unfold priv; split <;> exact ⟨trivial, fun _ => trivial⟩) p
theorem above_low {p : Low T α} (h : Rime.Keygen.Asks Used p) : Rime.Keygen.Asks Above (Shell.low p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem above_job (vk i) (j : Option (Job G.W.identity α)) : Rime.Keygen.Asks Above (Job.run (T := T) vk i j) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · trivial
  · trivial
  · simp only [Job.run]; split_ifs
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
theorem above_serve (c : Call T) (s : Now T) : Rime.Keygen.Asks Above (Shell.serve c s) := by
  have re : Rime.Keygen.Asks Above (refused c) := by cases c <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
  have an (c : Call T) : Rime.Keygen.Asks Above (Shell.low (answer₁ c s.1)) := above_low (by
    unfold answer₁; split_ifs; exacts [used_base _, used_priv _ _])
  unfold Shell.serve; split_ifs
  · exact asks_map _ re
  refine Rime.Keygen.asks_bind (above_low (used_base _)) fun l => ?_
  split
  · exact asks_map _ re
  cases c <;> first | exact asks_map _ (an _) | skip
  · simp only [work']; split
    · refine Rime.Keygen.asks_bind (above_low (used_priv ..)) fun _ => Rime.Keygen.asks_bind (above_job ..) fun o => Rime.Keygen.asks_bind ?_ fun _ => trivial
      cases o.1; exacts [above_low (used_priv ..), trivial]
    · trivial
  · simp only [work']; split_ifs
    · exact Rime.Keygen.asks_bind (above_low (used_priv ..)) fun _ => Rime.Keygen.asks_bind (above_job ..) fun _ => trivial
    · trivial
theorem above_served (c : Call T) (s : Now T) : Rime.Keygen.Asks Above (served Spares.free c s) := by
  obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := Spares.free) c s <;> rw [e]
  exacts [above_serve c s, trivial]
theorem used_track (x : HonestParty G → Key) {p : Full T α} (h : Rime.Keygen.Asks Above p) (l : Asked G) :
    Rime.Keygen.Asks Used (p.serve (track x) l) := by
  induction p generalizing l with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b) l
  | ask c k ih =>
    rcases c with c | z
    · exact ih _ (h.2 _) _
    · exact ⟨h.1, fun b => ih b (h.2 b) l⟩
theorem used_step (c : Call T) (t : St T) : Rime.Keygen.Asks Used (step c t) := asks_map _ (used_track _ (above_served ..) _)
theorem used_found (f : Forgery G) (s : Now T) : Rime.Keygen.Asks Used (Shell.found f s) := by
  unfold Shell.found; cases s.2.forged
  exacts [asks_map _ (used_base _), trivial]
theorem played_congr {att att' : Reading T V} {τ τ' : ℕ → Reading T V} (a : ∀ z, Used z → att z = att' z)
    (b : ∀ m z, Used z → τ m z = τ' m z) (i : HonestParty G) (A : Attacker T) : played att τ i A = played att' τ' i A := by
  have e : read att τ = read att' τ' := funext₂ fun c t => Rime.Keygen.via_congr (fun z h => by
    split_ifs; exacts [a z h, b _ z h]) (used_step c t)
  unfold played host closing
  simp only [e, fun f s => Rime.Keygen.via_congr a (used_found (T := T) f s)]

theorem cost_track (x : HonestParty G → Key) {p : Full T α} (h : Rime.Keygen.Cost p n) (l : Asked G) : Rime.Keygen.Cost (p.serve (track x) l) n := by
  induction p generalizing l n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask c k ih =>
    rcases c with c | z
    · exact Rime.Keygen.Cost.le (ih _ (h.2 _) _) (Nat.sub_le ..)
    · exact ⟨h.1, fun b => ih b (h.2 b) l⟩
theorem cost_host (fit : Keygen.Fit T C' ld w) {att : Reading T V} {τ : ℕ → Reading T V} (a : ∀ z, Rime.Keygen.Cost (att z) 1)
    (b : ∀ m z, Rime.Keygen.Cost (τ m z) 1) (c : Call T) (t : St T) : Rime.Keygen.Cost (host att τ c t) (work G w) := by
  have r (c : Call T) : Rime.Keygen.Cost (read att τ c t) (work G w) :=
    (Rime.Keygen.cost_via (k := 1) (Rime.Keygen.cost_map _ (cost_track _ (cnt_served fit c t.1).1 _)) fun z => by
      split_ifs; exacts [a z, b _ z]).le (by omega)
  by_cases h : ∃ j x, c = .away j x
  · obtain ⟨j, x, rfl⟩ := h
    cases x with
    | ack gid y => rw [host_ack]; exact fun y _ => r _
    | round U k n e y => rw [host_round]; exact fun y _ => r _
    | certify z U pub n sc tl y => rw [host_close]; exact fun y _ => r _
    | reopen z U pub n b sg => rw [host_reopen]; exact r _
    | run z y => trivial
  · rw [host_read att τ c fun j x e => h ⟨j, x, e⟩]; exact r c
theorem cost_closing {att : Reading T V} (a : ∀ z, Rime.Keygen.Cost (att z) 1) (i : HonestParty G) (f : Forgery G) (t : St T) :
    Rime.Keygen.Cost (closing att i f t) (G.width + 3) := by
  have h : Rime.Keygen.Cost (Shell.found f t.1) (G.width + 3) := by
    have := Rime.Keygen.cost_via (k := 1) (r := signer) (cnt_found f t.1).1 fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
    rw [low_signer] at this; exact this.le (by omega)
  exact (Rime.Keygen.cost_map _ (Rime.Keygen.cost_via h a)).le (by omega)

def att : Reading T (Two (KReply G) (Below T))
  | .inl (.h (.draw s U x)) => call (Sum.inl (Keyed.Call.ask s (U, x)))
  | z => call (Sum.inr z)
def hon (m : ℕ) : Reading T (Two (KReply G) (Below T))
  | .inl (.h (.draw _ U x)) => if h : m < G.W.qRun then call (Sum.inl (Keyed.Call.eval ⟨m, h⟩ (U, x) trivial))
      else call (Sum.inr (Sum.inr (Cell.draw m U x)))
  | z => call (Sum.inr z)
def toKeyed (T : Signer G) (i : HonestParty G) :
    Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (KReply G) Bool :=
  ⟨St T, Ora T ⊕ Cell G, Below T, Shell.law T, fun _ => opening, host att hon, closing att i⟩
theorem cost_att (z) : Rime.Keygen.Cost (att (T := T) z) 1 := by unfold att; split <;> exact Rime.Keygen.cost_call _
theorem cost_hon (m z) : Rime.Keygen.Cost (hon (T := T) m z) 1 := by
  unfold hon; split
  · split_ifs <;> exact Rime.Keygen.cost_call _
  · exact Rime.Keygen.cost_call _
theorem keyed_profile (i : HonestParty G) : (toKeyed T i).Profile Call.isOra (· matches .ask ..) fun k => max k 1 := by
  intro x t o
  cases x
  case ora z =>
    refine ⟨att (.inl z), ?_, fun k => ?_⟩
    · refine (host_read att hon _ (fun _ _ h => by cases h) t).trans ?_
      have e : step (.ora z) t = (·, t) <$> base z := by
        unfold step; rw [served_eq (.ora z) nofun]; unfold Shell.serve; rw [if_pos (.inl rfl)]; rfl
      exact (congrArg (Prog.via att) e).trans ((Hop.via_map ..).trans (congrArg _ (Rime.Keygen.via_call ..)))
    · rcases z with x | _ | _ | _ <;> (try cases x) <;>
        first | exact weigh_side _ (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
  all_goals cases o
theorem keyed_steps (fit : Keygen.Fit T C' ld w) (i : HonestParty G) (m) :
    (toKeyed T i).Steps Call.isOra m (fun _ => True) (work G w) :=
  ⟨fun _ => spends_of (fun _ _ => trivial) (leaves_true _),
    fun x t _ _ => spends_of (Rime.Keygen.Cost.any (cost_host fit cost_att cost_hon x t) m) (leaves_true _),
    fun f t _ => Rime.Keygen.Cost.any ((cost_closing cost_att i f t).le (by have := le_work (G := G) w; omega)) m⟩

abbrev Big (T : Signer G) := Prog ((Ora T ⊕ Cell G) ⊕ KCell G) (Two (Below T) (KAns G))
theorem over_box {τ : Type} (i : HonestParty G) (t : τ) (H : (y : KCall G) → τ → Prog (KCell G) (KAns G) (KReply G y × τ))
    (e : (y : KCall G ⊕ Ora T ⊕ Cell G) → Big T (Two (KReply G) (Below T) y))
    (ha : ∀ k x, Hop.under (Below T) H (.inl (.ask k x)) t = (·, t) <$> e (.inl (.ask k x)))
    (he : ∀ m x, Hop.under (Below T) H (.inl (.eval m x trivial)) t = (·, t) <$> e (.inl (.eval m x trivial)))
    (hz : ∀ z, e (.inr z) = call (Sum.inl z)) (A : Attacker T) :
    (Hop.box (Keyed.Cell.law restLaw) t H fun _ => True).chance ((toKeyed T i).run A) =
      (lazy (laws (Shell.law T) (Keyed.Cell.law restLaw)) ((played att hon i A).via e) (fun _ => none) true).toReal := by
  have one (y) (h : Hop.under (Below T) H y t = (·, t) <$> e y) :
      (call y : Prog _ (Two (KReply G) (Below T)) _).serve (Hop.under (Below T) H) t = (·, t) <$> (call y).via e := by
    rw [Rime.Keygen.via_call, ← h]; exact bind_pure (Hop.under (Below T) H y t)
  have side (z : Ora T ⊕ Cell G) : Hop.under (Below T) H (.inr z) t = (·, t) <$> e (.inr z) := by rw [hz]; rfl
  have a (z) : (att z).serve (Hop.under (Below T) H) t = (·, t) <$> (att z).via e := by
    unfold att; split
    exacts [one _ (ha ..), one _ (side _)]
  have b (m) (z) : (hon m z).serve (Hop.under (Below T) H) t = (·, t) <$> (hon m z).via e := by
    unfold hon; split
    · split_ifs
      exacts [one _ (he ..), one _ (side _)]
    · exact one _ (side _)
  let V₀ : (Ora T ⊕ Cell G) ⊕ ℕ × (Ora T ⊕ Cell G) → Type := Two (Below T) fun z => Below T z.2
  let r : (z : (Ora T ⊕ Cell G) ⊕ ℕ × (Ora T ⊕ Cell G)) → Prog _ (Two (KReply G) (Below T)) (V₀ z) :=
    fun | .inl z => att z | .inr z => hon z.1 z.2
  have split : played att hon i A = (played (V := V₀) (fun z => call (Sum.inl z)) (fun m z => call (Sum.inr (m, z))) i A).via r := by
    rw [played_via]; simp only [Rime.Keygen.via_call]; rfl
  have still : (played att hon i A).serve (Hop.under (Below T) H) t = (·, t) <$> (played att hon i A).via e := by
    rw [split, Rime.Keygen.serve_via, Rime.Keygen.via_via]; exact Rime.Keygen.serve_still (fun | .inl z => a z | .inr z => b z.1 z.2) _
  let L : Layer Unit Nothing Unit Unit (KReply G) Bool :=
    ⟨Unit, Ora T ⊕ Cell G, Below T, Shell.law T, fun _ => pure ((), ()), fun e => e.elim, fun _ _ => played att hon i A⟩
  refine (comp_on L _ _ _ _ fun _ => pure ()).trans ?_
  rw [chance_on]
  congr 3
  refine (congrArg (· >>= _) still).trans ?_
  rw [bind_map_left]
  exact (congrArg _ (funext fun b => by simp only [decide_true, Bool.and_true]; rfl)).trans (bind_pure _)

def embed : Reading T (Two (Below T) (KAns G))
  | .inl (.h (.draw s U x)) => call (Sum.inr (Keyed.Cell.base s (U, x)))
  | .inr (.draw m U x) => if h : m < G.W.qRun then call (Sum.inr (Keyed.Cell.own ⟨m, h⟩ (U, x)))
      else call (Sum.inl (Sum.inr (Cell.draw m U x)))
  | .inr (.sigma m) => if h : m < G.W.qRun then call (Sum.inr (Keyed.Cell.name ⟨m, h⟩)) else call (Sum.inl (Sum.inr (Cell.sigma m)))
  | z => call (Sum.inl z)
def spot : (Ora T ⊕ Cell G) ⊕ KCell G → Ora T ⊕ Cell G
  | .inl z => z | .inr (.base s x) => .inl (.h (.draw s x.1 x.2)) | .inr (.own m x) => .inr (.draw m x.1 x.2)
  | .inr (.name m) => .inr (.sigma m)
theorem embed_law (p : Low T α) :
    lazy (laws (Shell.law T) (Keyed.Cell.law restLaw)) (p.via embed) (fun _ => none) = lazy (Shell.law T) p fun _ => none := by
  refine lazy_embed embed (fun z y => spot y = z) (fun _ _ _ a b => a.symm.trans b) (fun z => ?_) p
  have side (z : Ora T ⊕ Cell G) : (laws (Shell.law T) (Keyed.Cell.law restLaw) (.inl z : _ ⊕ KCell G)).map id = Shell.law T z := PMF.map_id _
  unfold embed; split
  · rename_i s U x; exact ⟨.inr (.base s (U, x)), id, rfl, rfl, PMF.map_id x.law⟩
  · rename_i m U x
    split_ifs with h
    exacts [⟨.inr (.own ⟨m, h⟩ (U, x)), id, rfl, rfl, PMF.map_id x.law⟩, ⟨.inl _, id, rfl, rfl, side _⟩]
  · rename_i m
    split_ifs with h
    exacts [⟨.inr (.name ⟨m, h⟩), id, rfl, rfl, PMF.map_id (unif Dig)⟩, ⟨.inl _, id, rfl, rfl, side _⟩]
  · exact ⟨.inl _, id, rfl, rfl, side _⟩
def lateRead : (y : KCall G ⊕ Ora T ⊕ Cell G) → Big T (Two (KReply G) (Below T) y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x)) | .inl (.eval m x _) => call (Sum.inr (Keyed.Cell.own m x))
  | .inl (.show _) => pure 0 | .inr z => call (Sum.inl z)
def earlyRead : (y : KCall G ⊕ Ora T ⊕ Cell G) → Big T (Two (KReply G) (Below T) y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x))
  | .inl (.eval m x _) => .ask (.inr (.name m)) fun k => call (Sum.inr (Keyed.Cell.base k x))
  | .inl (.show _) => pure 0 | .inr z => call (Sum.inl z)
theorem late_eq (i : HonestParty G) (A : Attacker T) :
    (Keyed.late (may G) restLaw).chance ((toKeyed T i).run A) = (game late i).chance A := by
  refine (over_box i _ _ lateRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [chance_game, ← embed_law, played_via, played_via]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (played_congr (fun z h => ?_) (fun m z h => ?_) i A)
  · rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | exact h.elim
  · rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | exact h.elim | skip
    simp only [hon, late, cell, Rime.Keygen.via_call, embed]; split_ifs <;> rfl
theorem early_eq (i : HonestParty G) (A : Attacker T) :
    (Keyed.early (may G) restLaw).chance ((toKeyed T i).run A) = (game early i).chance A := by
  refine (over_box i _ _ earlyRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [chance_game, ← embed_law, played_via, played_via]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (played_congr (fun z h => ?_) (fun m z h => ?_) i A)
  · rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | exact h.elim
  · rcases z with (x | _ | _ | _) | x <;> (try cases x) <;> first | rfl | exact h.elim | skip
    simp only [hon, early]
    split_ifs with k
    · simp only [cell, Hop.via_bind, Rime.Keygen.via_call, embed, dif_pos k]; rfl
    · simp only [cell, Rime.Keygen.via_call, embed, dif_neg k]; rfl
theorem _root_.Rime.Estimates.Repair.Still.Identity.hides (tl : Tools) : Hides := by
  intro G T C' ld w i A v N fit hv hN
  have : ∀ x : Dig × DrawName G, Countable (Rest x) := fun ⟨_, x⟩ => by cases x <;> infer_instance
  have : Nonempty (toKeyed T i).σ := ⟨(((begin (T := T) fun j => (G.W.identity.gen 0).1).2, 0, []) : St T)⟩
  have own := (tl.owns _ _ _ _ _ _ _ _ (toKeyed T i) _ (onBelow (· matches .ask ..)) A N hN).1 _ _ (keyed_steps fit i _)
  have h := tl.keyed Dig (Fin G.W.qRun) (Dig × DrawName G) Rest (may G) restLaw G.W.qRun ((toKeyed T i).run A)
    (v.under (fun k => max k 1) (work G w * (N + 2))) (fun _ => by simp) (by
      convert (tl.passes _ _ _ _ _ _ _ _ (toKeyed T i) _ _ _ (keyed_profile i)).1 ‹_› A v _ own hv using 1
      funext x; cases x <;> rfl)
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    simp only [Fintype.card_fun, Fintype.card_fin]; rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  simp only [early_eq, late_eq, card, Fintype.card_fin, Gains.under, max_self, one_mul, zero_add] at h
  exact h
end Rime.Estimates.Repair.Still.Identity.Hide
