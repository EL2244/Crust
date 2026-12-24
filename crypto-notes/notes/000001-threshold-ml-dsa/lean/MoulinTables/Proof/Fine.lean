import MoulinTables.Statement.Fine
import MoulinTables.Proof.Counts
import MoulinTables.Proof.Wire.Ends.Counts
import MoulinTables.Proof.Sampled.Wire
import MoulinTables.Proof.Engine.Specified.Counts
import MoulinTables.Proof.Engine.Digest.Three.Counts

/-! # The calls of the key-only forger, counted by signing moves -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open Finset (univ)
open MoulinCores (Costs costs_iff)
namespace Fine
variable {p : Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

/-- A call that does not sign asks for no hash, no Commit and no coin. -/
theorem quiet {c : Bytes ⊕ Ask p → ℕ} (z : ∀ y, (∀ a C s, y ≠ .commit a C s) → (∀ l, y ≠ .complete l) → c (.inr y) = 0) (x : Call p) (hx : x.signs = false)
    (B : Book p) : Costs c (Book.step C C' Q x B) 0 := by
  have v (y : Ask p) (a b) : Costs c (vault y) 0 := Costs.call (z y a b).le
  unfold Book.step
  split
  · cases x with
    | commit | list | step => cases hx
    | nonce | kit | coin => exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    | plus => exact (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    | ask m =>
      simp only [Book.act]
      cases B.records m with
      | none => trivial
      | some r =>
        simp only [Option.elim]
        split
        · exact Costs.ite (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map trivial
        · trivial
    | _ => trivial
  · split
    · exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    · trivial
/-- The weight `u` on calls of the hash and `w` on signing moves. -/
def charge {Z : Type} (o : Z → Bool) (u w : ℕ) : Bytes ⊕ Z → ℕ := Sum.elim (fun _ => u) fun x => w * (o x).toNat
theorem weighed {Z : Type} {Y : Z → Type} {o : Z → Bool} {A : Prog (Bytes ⊕ Z) (Two (fun _ => Out) Y) α} {h s : ℕ} (a : Law.Calls Sum.isLeft A h)
    (b : Law.Calls (Sum.elim (fun _ => false) o) A s) (w : ℕ) : Costs (charge o 1 w) A (h + w * s) :=
  ((costs_iff.2 a).add ((costs_iff.2 b).times w)).mono (by rintro (_ | _) <;> simp [charge]) le_rfl

theorem forger_costs {A : Adversary p (Bytes × Sig)} {n : ℕ} (hA : Costs (charge Call.signs 1 544) A n) : Asks (forger C C' Q A) n := fun k => by
  have one : Costs Counted.price (around C C' Q A) n := by
    refine Counted.serve_kept (I := Counted.Short) ?_ hA _ fun _ _ _ e => nomatch e
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, Counted.leaves_map fun _ => i⟩
    · have all : Costs Counted.price (Book.step C C' Q x B) 544 ∧ Leaves (Counted.Short ·.2) (Book.step C C' Q x B) := by
        unfold Book.step
        split
        · exact Counted.act_kept (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
            (fun x => by cases x <;> simp [Counted.price]) le_rfl _ x i
        · split
          · split_ifs; exacts [⟨trivial, i⟩, ⟨(Costs.call (c := Counted.price) (x := .inr .key) (Nat.zero_le _)).map, Counted.leaves_map fun _ => i⟩]
          · exact ⟨trivial, i⟩
      refine ⟨?_, all.2⟩
      show Costs _ (Book.step C C' Q x B) (544 * x.signs.toNat)
      cases e : x.signs
      · exact quiet C C' Q (fun y a b => by cases y <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim) x e B
      · exact all.1
  exact costs_iff.1 (Costs.serve (Counted.costs_simHost k) one.map _).map

/-! ## On messages -/
section Messages
open Wire Wire.Ends
variable {R : Rings p}
theorem copy_costs (F : Finset p.Party) (x r) {B : Book p} (h : Brief B) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (copy (R := R) C Q F x r B) (544 * x.signs.toNat) := by
  have a : Costs (fun | .inl _ => 1 | _ => 0) (Book.step C F Q x B) (544 * x.signs.toNat) := by
    cases e : x.signs
    · exact quiet C F Q (fun _ _ _ => rfl) x e B
    · exact (costs_step C F Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => rfl) h x).1
  refine Costs.via ?_ a
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> cases x <;> first | trivial | exact Costs.call le_rfl
theorem relay_costs (x : Move R) (s : Desk R × Notes R) (h : Brief s.1.book) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (Wire.relay C C' Q x s) (1088 * x.signs.toNat) := by
  obtain ⟨W, M⟩ := s
  replace h : Brief W.book := h
  have ps (x : Call p) : Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (pass (R := R) (.inr x)) (544 * x.signs.toNat) := Costs.call le_rfl
  have cp (F x r) := copy_costs (R := R) C Q F x r h
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases M.set z with
    | none => exact (costs_look _).le (Nat.zero_le _)
    | some v => trivial
  | commit j a =>
    simp only [Wire.relay]
    refine Costs.ite (Costs.bind (a := 544) (b := 544) (ps _) (fun e => Costs.bind (b := 0) (cp C' (.commit a _) e) (fun o => ?_) le_rfl) le_rfl) trivial
    refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
  | «show» j n i k =>
    simp only [Wire.relay]
    cases W.kitAt j n i with
    | none => trivial
    | some κ =>
      exact Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (ps _)
        (fun _ => (cp univ (.reclaim j n i) ()).map) le_rfl) trivial) le_rfl
  | call x named =>
    simp only [Wire.relay]
    refine Costs.ite (Costs.bind (b := 544 * x.signs.toNat) (ps _) (fun e => Costs.bind (b := 0) (cp C' x e) (fun o => ?_) le_rfl)
      (by simp only [Move.signs]; omega)) trivial
    split
    · next j l chals _ =>
      refine Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun o => ?_) le_rfl
      cases l with
      | step v =>
        refine Costs.bind (a := 0) (b := 0) ((costs_foldlM (a := 0) (fun M i => Costs.ite
          (Costs.bind (a := 0) (b := 0) (ps (.ask _)) (fun z => ?_) le_rfl) ?_) _ _).le (by simp)) (fun _ => ?_) le_rfl
        · cases z with
          | none => trivial
          | some z => exact costs_unlock C C' ..
        · trivial
        · trivial
      | _ => trivial
    · trivial
theorem translate_costs {A : Player R α} {n : ℕ} (hA : Costs (charge Move.signs 1 1088) A n) : Costs (charge Call.signs 1 544) (translate C C' Q A) n := by
  refine Costs.map (costs_aside (Tally.serve (I := fun s : Desk R × Notes R => Brief s.1.book) ?_ hA _ nofun))
  rintro (z | x) s h
  · exact ⟨Costs.map (Costs.call le_rfl), Tally.mapped _ fun _ => h⟩
  · refine ⟨relay_costs C C' Q x s h, ?_⟩
    by_cases hx : ∀ z, x ≠ .hash z
    · exact (costs_relay C C' Q (c := fun _ => 0) (u := 0) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) x hx s h).2
    · obtain ⟨z, rfl⟩ : ∃ z, x = .hash z := by simpa using hx
      exact Tally.mapped _ fun _ => h
theorem moving_costs (μ) {A : KeyShown → Player R α} {n : ℕ} (hA : ∀ w, Costs (charge Move.signs 1 1088) (A w) n) :
    Costs (charge Move.signs 1 1088) (Wire.moving μ (feigning A)) n := by
  rw [SampledWire.moving_eq]
  refine Costs.via (c := charge Move.signs 1 1088) (fun x => ?_) fun w _ => hA w
  rcases x with x | _ | _ | _ | ⟨x, _⟩ <;> try exact Costs.call le_rfl
  cases x with
  | hold j y =>
    cases y with
    | attempt a => exact fun _ _ => Costs.call le_rfl
    | _ => exact Costs.call le_rfl
  | _ => exact Costs.call le_rfl
end Messages
end Fine

theorem fineCalls : FineCalls := fun _ C C' Q _ _ _ a b => Fine.forger_costs C C' Q (Fine.weighed a b _)
theorem Wire.fineCalls : Wire.FineCalls := fun _ _ C C' Q _ _ _ a b => Fine.forger_costs C C' Q (Fine.translate_costs C C' Q (Fine.weighed a b _))

/-! ## Around the engine -/
namespace Run
open SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Run.Frame Opened Opened.Step Fine Finset
open MoulinCores.Run.Swap (costs_each costs_forM costs_aside)
namespace Fine
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {α : Type} {V : Build (F.setting C C')}
theorem through_costs {P : F.MailPlayer C C' α} {n} (h : Costs (charge Turn.signs 1 1088) P n) : Costs (charge Turn.signs 1 1088) (Frame.through X P) n := by
  have sim {β : Type} (x : (F.setting C C').Acts β) (k) : Costs (charge Turn.signs 1 1088)
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))) k := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x k)
    exact fun z => Costs.call (le_refl 0)
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z | _ | _ | _) s
  case inr.start =>
    refine Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun _ => (sim ..).map) le_rfl
  all_goals first | exact sim .. | exact Costs.map (Costs.call le_rfl)
abbrev inRelay : (Bytes ⊕ Wire.Move F.R) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (charge Move.signs 1 1088) fun _ => 0
theorem ideal_costs (x named) : Costs inRelay (ideal' (F := F) (C := C) (C' := C') x named) (1088 * x.signs.toNat) := Costs.map (Costs.call le_rfl)
theorem inner_costs (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (n) : Costs inRelay (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem touch_costs (s : F.Copy C C') (rid) : Costs inRelay (s.touch rid) 0 := by
  unfold Copy.touch
  refine Costs.ite trivial ((costs_each (k := 0) fun _ => (ideal_costs ..).map).bind (b := 0) (fun _ => ?_) (by simp))
  refine (costs_each (k := 0) fun _ => (ideal_costs ..).map).bind (b := 0) (fun _ => ?_) (by simp)
  exact (costs_each (k := 0) fun a => ideal_costs (.coin (F.name rid a)) _).bind (b := 0) (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind
    (fun _ => Costs.pure _ 0) le_rfl) le_rfl) (by simp)
theorem runs_costs {P : F.RunPlayer C C' α} {n} (h : Costs (charge Turn.signs 1 1088) P n) : Costs (charge Move.signs 1 1088) (translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((ideal_costs ..).bind (fun _ => Costs.pure _ 0) le_rfl)
  · trivial
  · exact Costs.ite (touch_costs ..).map trivial
  · exact Costs.ite trivial (inner_costs ..).map
  · refine Costs.ite ((inner_costs _ 0).bind (b := 0) (fun r => ?_) le_rfl) trivial
    split
    exacts [(touch_costs ..).map, trivial]
  · split
    · exact ((costs_forM (k := 0) (fun _ => ideal_costs ..) _).le (by simp)).map
    · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (inner_costs ..).map
theorem carried_costs {P : KeyedPlayer V α} {n} (h : Costs (charge (·.1.signs) 1 1088) P n) : Costs (charge Turn.signs 1 1088) (carried X P) n := by
  refine fun k _ t _ => costs_aside _ (Costs.map (Costs.serve ?_ h _))
  have out {β : Type} {x : F.RunPlayer C C' β} {m} (e : Costs (charge Turn.signs 1 1088) x m) :
      Costs (Sum.elim (charge Turn.signs 1 1088) fun _ : Opened.Own V.Y V.P => 0)
      (x.via fun z => call (R := Two _ Opened.Own.Ans) (.inl z)) m := Costs.via (fun _ => Costs.call le_rfl) e
  have mv (l) : Costs (charge Turn.signs 1 1088) (moves k l) 0 := by
    rcases l with ((_ | _ | _ | _ | _ | _) | _) | _ | _ <;> first | trivial | exact Costs.call le_rfl
  have layer (c s) := Costs.via (c := fun _ => 0) (c' := Sum.elim (charge Turn.signs 1 1088) fun _ : Opened.Own V.Y V.P => 0) (g := fun
      | .inl l => (moves k l).via fun z => call (R := Two _ Opened.Own.Ans) (.inl z) | .inr z => call (R := Two _ Opened.Own.Ans) (.inr z))
    (by rintro (l | z); exacts [out (mv l), Costs.call le_rfl]) (Costs.zero (host V.T X.profile V.I matching V.O.opens V.O.simulator t.1 t.2.1 c s) 0)
  rintro (z | ⟨z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z, hx⟩) s <;> try exact hx.elim
  case inr.draw | inr.start | inr.engine => exact layer _ s
  all_goals exact Costs.map (out (Costs.call le_rfl))
end Fine
open Fine

theorem fineCalls : FineCalls := fun _ _ C _ X N _ _ =>
  ⟨fun _ h => forger_costs C _ N (translate_costs C _ N (runs_costs X (through_costs X (weighed h.1.law h.2.law _)))),
    fun _ h => forger_costs C _ N (translate_costs C _ N (moving_costs _ fun w => runs_costs X (through_costs X (weighed (h w).1.law (h w).2.law _))))⟩
theorem keyed_calls {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L}
    {P : G.Player (Bytes × Sig)} {c : Tally} {q s r : ℕ} (a : G.Calls P c q r) (b : (G.plain P).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) :
    Costs (charge (·.1.signs) 1 1088) (L.unpadded (G.undigested P)) (c.h + 1088 * s) := by
  have a₁ := Hashing.undigested_calls 0 a.1.h a.2 (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl
  have b₁ := Hashing.undigested_calls 0 b a.2 (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl
  have a₂ := Keyed.unpadded_spent (o := Sum.isLeft) 0 a₁
    (by rintro (_ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hx⟩) d e <;> first | exact hx.elim | exact d.elim | exact e) (fun _ _ e => e) fun _ _ _ => le_rfl
  have b₂ := Keyed.unpadded_spent (o := Sum.elim (fun _ => false) (·.1.signs)) 0 b₁
    (by rintro (_ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hx⟩) d e <;> first | exact hx.elim | exact d.elim | exact e) (fun _ _ e => e) fun _ _ _ => le_rfl
  simp only [zero_mul, add_zero] at a₂ b₂
  exact weighed a₂.law b₂.law _
attribute [local irreducible] Costs Frame.translate Frame.carried Layers.unpadded Digests.undigested in
theorem fineAsSpecified : FineAsSpecified := by
  intro p F C C' X V N s
  refine ⟨fun P h a b => ?_, fun L G P c q r a b => ?_⟩
  · have k : Costs (charge (·.1.signs) 1 1088) P (h + 1088 * s) := weighed a.law b.law _
    exact forger_costs C _ N (translate_costs C _ N (runs_costs X (carried_costs X k)))
  · have j (w) : Costs (charge (·.1.signs) 1 1088) (L.unpadded (G.undigested (P w))) (c.h + 1088 * s) := keyed_calls (a w) (b w)
    have k (w) : Costs (charge Move.signs 1 1088) (translate X (carried X (L.unpadded (G.undigested (P w))))) (c.h + 1088 * s) := by
      generalize L.unpadded (G.undigested (P w)) = y, j w = e
      exact runs_costs X (carried_costs X e)
    exact forger_costs C _ N (translate_costs C _ N
      (moving_costs (A := fun w => translate X (carried X (L.unpadded (G.undigested (P w))))) (roundings 17) k))
end Run

end MoulinTables
