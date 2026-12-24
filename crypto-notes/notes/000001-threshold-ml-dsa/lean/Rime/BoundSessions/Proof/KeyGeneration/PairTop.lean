import Rime.BoundSessions.Proof.KeyGeneration.NameEarly
import Rime.BoundSessions.Proof.KeyGeneration.PairRename
import Rime.Proof.KeyGeneration.PairTop
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Asks Box' Fit asks_bind asks_via atop begin box_atop keyed_atop named via_via width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.NP
export Rime.Keygen.NP (Fin' Move calls_move card_bytes early_eq fin₆ initial lateHost late_eq on_move on_same serve_unit)
end Rime.BoundSessions.Keygen.NP
namespace Rime.BoundSessions.Keygen.NP.Pad
export Rime.Keygen.NP.Pad (OQ OQ.V OQ.law OQ.pair OQ.tag P RZ asks_all draws serve_asks)
end Rime.BoundSessions.Keygen.NP.Pad
noncomputable section
namespace Rime.BoundSessions.Keygen.NP.Pad
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
inductive Rest (G : Setting) | pad | tag (x : List Key) | give | spare (v : Dig) (ct : G.W.kem.CT) | lock (V : Dig)
abbrev Rest.Y : Rest G → Type | pad => Fin G.width → Key | tag _ | give | spare .. => Dig | lock _ => Seed
def Rest.law : (x : Rest G) → PMF x.Y | pad | tag _ | give | spare .. | lock _ => unif _
instance (x : Rest G) : Countable x.Y := by cases x <;> infer_instance
abbrev may (G : Setting) : P G → Rest G → Prop := fun _ _ => True
abbrev KC (G : Setting) := Keyed.Cell Dig (P G) (Rest G)
abbrev Wide (T : Signer G) : (Ora T ⊕ Cell G) ⊕ KC G → Type := Two (Below T) (Keyed.Cell.Ans Rest.Y)
abbrev Upper (T : Signer G) := Two (Keyed.Call.Reply (N := Dig) Rest.Y (may G)) (Below T)
abbrev wide (T : Signer G) : (z : (Ora T ⊕ Cell G) ⊕ KC G) → PMF (Wide T z) := laws (laws Ora.law Cell.law) (Keyed.Cell.law Rest.law)
def κ : Move (Below T) (Upper T)
  | .inl (.h (.pad p)) => ⟨.inl (.ask p .pad), id⟩
  | .inl (.h (.tag p x)) => ⟨.inl (.ask p (.tag x)), id⟩
  | .inl (.h (.give p)) => ⟨.inl (.ask p .give), id⟩
  | .inr (.give a j) => ⟨.inl (.eval (a, j) .give trivial), id⟩
  | .inl (.h (.lock p V)) => ⟨.inl (.ask p (.lock V)), id⟩
  | .inr (.lock a j V) => ⟨.inl (.eval (a, j) (.lock V) trivial), id⟩
  | z => ⟨.inr z, id⟩
def finK : Fin' G (Upper T) := fun a j _ _ y => .ask (.inl (.eval (a, j) .pad trivial)) fun u =>
  .ask (.inl (.eval (a, j) (.tag (hide y u)) trivial)) fun t => .ret (hide y u, t)
def layer (C' : PieceSet G) (ld : Party G) (c : Win) := atop (laws Ora.law Cell.law) (unif _) (initial T) (hostBy C' ld κ.route 6 finK)
  fun a s => (ending T c a s).via κ.route
def μ : Move (Two (Below T) fun _ : RZ G => Dig) (Wide T)
  | .inl (.inl (.h (.pad p))) => ⟨.inr (.base p .pad), id⟩
  | .inl (.inl (.h (.tag p x))) => ⟨.inr (.base p (.tag x)), id⟩
  | .inl (.inl (.h (.give p))) => ⟨.inr (.base p .give), id⟩
  | .inl (.inl (.h (.lock p V))) => ⟨.inr (.base p (.lock V)), id⟩
  | .inl z => ⟨.inl z, id⟩
  | .inr (t, .inl _) => ⟨.inr (.name t), id⟩
  | .inr (t, .inr x) => ⟨.inr (.own t (.spare x.1 x.2)), id⟩
def point (p : Dig) : Rest G → Ora T ⊕ Cell G
  | .pad => .inl (.h (.pad p)) | .tag x => .inl (.h (.tag p x)) | .lock V => .inl (.h (.lock p V)) | _ => .inl (.h (.give p))
def unμ : (Ora T ⊕ Cell G) ⊕ KC G → (Ora T ⊕ Cell G) ⊕ RZ G
  | .inl z => .inl z | .inr (.base p x) => .inl (point p x) | .inr (.name t) => .inr (t, .inl ())
  | .inr (.own t (.spare v ct)) => .inr (t, .inr (v, ct)) | .inr (.own ..) => .inl (.inr .coin)
theorem early (tl : Tools) (c : Win) (B : Caller T) :
    (Keyed.early (N := Dig) (may G) Rest.law).chance ((layer C' ld c).run B) = (named C' ld c true).chance B := by
  unfold named
  rw [early_eq, ← on_move tl (ν' := wide T) μ unμ
    (by rintro (((x | _ | _ | _) | x) | ⟨_, _ | _⟩) <;> first | rfl | (cases x <;> rfl))
    (by rintro (((x | _ | _ | _) | x) | ⟨_, _ | _⟩) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩) (fun a s t _ => ⟨?_, leaves_true _⟩) B
  · rw [serve_unit, hostBy_via, hostBy_via]
    simp only [fin_rho]
    refine hostBy_congr (by decide) (by decide) (by decide) (by decide) ?_ (fun x k => ?_) (fun a j => ?_) (fun a j V => ?_) x
    · rintro (x | _ | _ | _) <;> first | rfl | (cases x <;> rfl)
    · cases x with
      | pair a j v i ct => rw [rho_other k]; rfl
      | _ => first | rfl | exact k.elim
    · simp only [pairKeyOf, pairOf, Nat.reduceLeDiff, if_true, if_false]
      rcases s.sent a j with _ | ⟨ct, k, v⟩; · rfl
      show _ = Prog.bind (((ρ.route (.inr (.pair a j v (number a) ct))).via _).via _) _
      rw [rho_own]; rfl
    · simp only [act, pairOf, Nat.reduceLeDiff, if_true, if_false]
      refine eqv_bind (eqv_must _) fun _ => ?_
      rcases s.sent a j with _ | ⟨ct, k, v⟩; · rfl
      unfold Eqv
      show _ = Prog.bind (((ρ.route (.inr (.pair a j v (number a) ct))).via _).via _) _
      rw [rho_own]; rfl
  · rw [serve_unit, via_via, via_via]; exact ending_via (fun _ => by rfl) ..
def finO : Fin' G (Two (OQ.V (G := G)) (Below T)) := fun a j _ _ y => .ask (.inl (.pad (a, j))) fun u =>
  .ask (.inl (.tag (a, j) (hide y u))) fun t => .ret (hide y u, t)
def aside' : Move (Below T) (Two (OQ.V (G := G)) (Below T)) := fun z => ⟨.inr z, id⟩
def single (C' : PieceSet G) (ld : Party G) (c : Win) (b : Bool) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws (laws Ora.law Cell.law) OQ.law) (begin (unif _) (initial T))
    (hostBy C' ld (fun z => (aside'.route z).via (through (draws b))) 6 fun a j v ct y => (finO a j v ct y).via (through (draws b)))
    fun a s => (ending T c a s).via fun z => call (Sum.inl z)
theorem single_eq (c : Win) (b : Bool) (B : Caller T) : (once OQ.law b).chance
    ((atop (laws Ora.law Cell.law) (unif _) (initial T) (hostBy C' ld aside'.route 6 finO)
      fun a s => (ending T c a s).via aside'.route).run B) = (single C' ld c b).chance B := by
  refine list_atop (draws b) _ _ aside' _ (fun σ l => l.Nodup ∧ ∀ y ∈ l, σ y.pair.1 y.pair.2 ≠ none) (fun _ _ => False) ⟨.nil, nofun⟩
    (fun _ _ k => k.1) (fun _ _ _ g => g.elim) (fun s x _ => asks_all (fun _ _ e => nomatch e) _) (fun _ _ => rfl) (fun _ => rfl)
    (fun σ a j v ct y l n k => ?_) c B
  have new (z : OQ G) (e : z.pair = (a, j)) : z ∉ l := fun h => k.2 z h (by rw [e]; exact n)
  have fin (x : List Key) : (OQ.tag (a, j) x :: .pad (a, j) :: l).Nodup ∧ ∀ y ∈ OQ.tag (a, j) x :: .pad (a, j) :: l,
      update σ a (update (σ a) j (some (ct, 0, v))) y.pair.1 y.pair.2 ≠ none := by
    refine ⟨by simp [k.1, new (.tag _ x) rfl, new (.pad _) rfl], List.forall_mem_cons.2 ⟨by simp [OQ.pair],
      List.forall_mem_cons.2 ⟨by simp [OQ.pair], fun y hy => ?_⟩⟩⟩
    have := k.2 y hy
    by_cases h₁ : y.pair.1 = a
    · by_cases h₂ : y.pair.2 = j
      · simp [h₁, h₂]
      · rwa [h₁, update_self, update_of_ne h₂, ← h₁]
    · rwa [update_of_ne h₁]
  cases b <;> exact fun _ _ => fin _
def ν : Move (Two (Below T) (OQ.V (G := G))) (Wide T)
  | .inl (.inl (.h (.pad p))) => ⟨.inr (.base p .pad), id⟩
  | .inl (.inl (.h (.tag p x))) => ⟨.inr (.base p (.tag x)), id⟩
  | .inl (.inl (.h (.give p))) => ⟨.inr (.base p .give), id⟩
  | .inl (.inr (.give a j)) => ⟨.inr (.own (a, j) .give), id⟩
  | .inl (.inl (.h (.lock p V))) => ⟨.inr (.base p (.lock V)), id⟩
  | .inl (.inr (.lock a j V)) => ⟨.inr (.own (a, j) (.lock V)), id⟩
  | .inl z => ⟨.inl z, id⟩
  | .inr (.pad t) => ⟨.inr (.own t .pad), id⟩
  | .inr (.tag t x) => ⟨.inr (.own t (.tag x)), id⟩
def unν : (Ora T ⊕ Cell G) ⊕ KC G → (Ora T ⊕ Cell G) ⊕ OQ G
  | .inl z => .inl z | .inr (.base p x) => .inl (point p x) | .inr (.own t .pad) => .inr (.pad t)
  | .inr (.own t (.tag x)) => .inr (.tag t x) | .inr (.own t (.lock V)) => .inl (.inr (.lock t.1 t.2 V)) | .inr (.own t _) => .inl (.inr (.give t.1 t.2)) | .inr (.name _) => .inl (.inr .coin)
theorem late (tl : Tools) (c : Win) (B : Caller T) :
    (Keyed.late (N := Dig) (may G) Rest.law).chance ((layer C' ld c).run B) = (single C' ld c false).chance B := by
  unfold single
  rw [late_eq, ← on_move tl (ν' := wide T) ν unν
    (by rintro (((x | _ | _ | _) | x) | (_ | _)) <;> first | rfl | (cases x <;> rfl))
    (by rintro (((x | _ | _ | _) | x) | (_ | _)) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  have quiet (z : Ora T ⊕ Cell G) : Asks (fun y => ∀ h, y ≠ Sum.inl (Keyed.Call.show h)) ((κ (T := T)).route z) := by
    rcases z with (x | _ | _ | _) | x <;> first | exact ⟨fun _ e => (by cases e), fun _ => trivial⟩ | (cases x <;> exact ⟨fun _ e => (by cases e), fun _ => trivial⟩)
  have still {β : Type} {p : Prog _ (Upper T) β} := serve_asks (p := p) (H := Hop.under (Below T) (lateHost Rest.Y (may G))) (t := [])
    (c := fun y => ∀ h, y ≠ .inl (.show h)) (e := fun y => Prod.fst <$> Hop.under (Below T) (lateHost Rest.Y (may G)) y [])
    (by rintro ((_ | _ | h) | z) k <;> first | rfl | exact (k h rfl).elim)
  refine box_atop (fun _ t => t = []) _ _ (fun _ => rfl) ?_ ?_ B <;> rintro x s _ rfl
  · rw [still]
    · refine ⟨(Functor.map_map ..).trans ((id_map _).trans ?_), leaves_map _ fun _ => rfl⟩
      rw [hostBy_via, hostBy_via]; congr 1
      funext z; rcases z with (x | _ | _ | _) | x <;> first | rfl | (cases x <;> rfl)
    · rcases send_or x with h | ⟨a, j, v, y, rfl⟩
      · rw [hostBy_eq x h]; exact asks_via quiet _
      · show Asks _ (sendBy C' ld κ.route finK s a j v y); unfold sendBy; split; · trivial
        refine asks_bind (asks_via quiet _) fun o => ?_
        cases o with
        | none => trivial
        | some w => exact ⟨fun _ e => (nomatch e), fun _ => ⟨fun _ e => (nomatch e), fun _ => trivial⟩⟩
  · rw [still (asks_via quiet _)]
    refine ⟨(Functor.map_map ..).trans ((id_map _).trans ?_), leaves_map _ fun _ => trivial⟩
    rw [via_via, via_via]; exact ending_via (fun _ => by rfl) ..
theorem le_six (tl : Tools) (count : ∀ x, Countable (T.A x)) (c : Win) (B : Caller T) :
    (single C' ld c false).chance B ≤ (boxed C' ld 6 T c).chance B := by
  have := count_low count
  rw [← single_eq, tl.renames.2, single_eq, boxed_eq]
  refine (le_of_eq ?_).trans (on_same _ _ _ (h := hostBy C' ld call 6 fin₆) _ (fun g x _ => send_six g x) B)
  rw [← on_move tl (ν := laws Ora.law Cell.law) (ν' := laws (laws Ora.law Cell.law) OQ.law) (fun z => ⟨.inl z, id⟩) (Sum.elim id fun _ => .inr .coin) (fun _ => rfl)
    fun _ => PMF.map_id _]
  unfold single; congr 2
  funext x s; rw [hostBy_via]; rfl
theorem host_calls (fit : Fit T C' ld w) (o) (x : Op T) (s : Box' T) : Law.Calls o (hostBy C' ld κ.route 6 finK x s) (work G w) := by
  rcases send_or x with h | ⟨a, j, v, y, rfl⟩
  · rw [hostBy_eq x h]; exact answer_move fit ..
  show Law.Calls o (sendBy C' ld κ.route finK s a j v y) _
  unfold sendBy; split; · trivial
  have z {β : Type} (x : Option β) : Law.Calls (fun _ => true) (got (T := T) x).run 0 := trivial
  have mu (p : Prop) : Law.Calls (fun _ => true) (must (T := T) p).run 0 := by unfold must; split <;> trivial
  have st (a) : Law.Calls (fun _ => true) (starOf s a).run 0 :=
    calls_optionBind (n := 0) (m := 0) (mu _) fun _ => calls_optionBind (n := 0) (m := 0) (z _) fun ms => by
      dsimp only; cases s.made (ms a) <;> trivial
  have pr : Law.Calls (fun _ => true) (pre C' ld s a j y).run 3 :=
    calls_optionBind (n := 0) (m := 3) (st a) fun _ => calls_optionBind (n := 0) (m := 3) (st j) fun _ =>
      calls_optionBind (n := 1) (m := 2) (calls_optionBind (n := 0) (m := 1) (z _) fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ =>
      calls_optionBind (n := 0) (m := 2) (mu _) fun _ => calls_optionBind (n := 1) (m := 1) ⟨le_rfl, fun _ => trivial⟩ fun _ => by
        split
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
  refine calls_le (m := 2) (calls_via (k := 1) pr fun z => calls_move o κ z) (fun r => ?_) (by unfold work; have := Nat.one_le_pow 2 _ G.width.succ_pos; simp only [Nat.succ_eq_add_one] at this; omega)
  cases r with
  | none => trivial
  | some r => exact ⟨(Bool.toNat_le _).trans one_le_two, fun _ => ⟨by have := Bool.toNat_le (o (.inl (.eval (a, j) .pad trivial))); have := Bool.toNat_le (o (.inl (.eval (a, j) (.tag (hide r.2 ‹_›)) trivial))); omega, fun _ => trivial⟩⟩
theorem _root_.Rime.BoundSessions.Keygen.pads (tl : Tools) : Pads := by
  intro G T c C' ld w B v M fit hv hM
  refine ⟨?_, gives tl fit hv hM⟩
  have : Nonempty (layer (T := T) C' ld c).σ := ⟨initial T 0⟩
  have := keyed_atop tl Rest.law (G.n ^ 2) (fun _ => (Finset.card_le_univ _).trans (by simp [sq])) (layer C' ld c)
    (atop_profile (lv := 6) (by decide) (by decide) (fun _ => κ) (fun _ _ => rfl)
      (by rintro s (x | _ | _ | _) y e <;> first | (cases e; done) | (cases x <;> cases e <;> rfl))
      fun _ _ _ => ⟨fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩)
    (atop_steps (host_calls fit _) fun a s => ending_calls c (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) a _) hv hM
  rw [early tl, late tl, card_bytes] at this
  have e : (Fintype.card (P G) : ℝ) = (G.n ^ 2 : ℕ) := by simp [sq]
  rw [e] at this
  exact (Real.sqrt_le_sqrt (five_le tl fit.count c B)).trans (this.trans
    (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (le_six tl fit.count c B) _)) _))
end Rime.BoundSessions.Keygen.NP.Pad
