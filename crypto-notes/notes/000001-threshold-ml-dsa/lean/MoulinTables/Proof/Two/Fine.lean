import MoulinTables.Statement.Two.Fine
import MoulinTables.Proof.Fine
import MoulinTables.Proof.Two.Wire.Calls
import MoulinTables.Proof.Two.Sampled.Wire
import MoulinTables.Proof.Two.Engine.Specified.Counts
import MoulinTables.Proof.Two.Engine.Layer.CountsGame
import MoulinTables.Proof.Two.Engine.Digest.Counts

/-! # The calls of the key-only forger in two rounds, counted by signing moves -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Function Classical
open Finset (univ)
open MoulinCores (Costs costs_iff)
open MoulinTables.Fine (charge weighed)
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
    | attempt | coin => exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    | plus => exact (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    | ask m =>
      simp only [Book.act]
      cases B.records m with
      | none => trivial
      | some r =>
        simp only [Option.elim]
        split
        · exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
        · trivial
    | _ => trivial
  · split
    · exact Costs.ite trivial (v _ (fun _ _ _ e => by cases e) fun _ e => by cases e).map
    · trivial
theorem forger_costs {A : Adversary p (Bytes × Sig)} {n : ℕ} (hA : Costs (charge Call.signs 1 544) A n) : Asks (forger C C' Q A) n := fun k => by
  have one : Costs price (around C C' Q A) n := by
    refine Counted.serve (I := Book.Short) ?_ hA _ nofun
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, Counted.mapped _ fun _ => i⟩
    · have all : Costs price (Book.step C C' Q x B) 544 ∧ Leaves (·.2.Short) (Book.step C C' Q x B) := by
        simp only [Book.step]
        split
        · exact costs_act C C' Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl
            (fun x _ => by cases x <;> simp only [price] <;> omega) i ..
        · split
          · split
            · exact ⟨trivial, i⟩
            · exact ⟨(Costs.call (c := price) (x := .inr .key) (Nat.zero_le _)).map, Counted.mapped _ fun _ => i⟩
          · exact ⟨trivial, i⟩
      refine ⟨?_, all.2⟩
      show Costs _ (Book.step C C' Q x B) (544 * x.signs.toNat)
      cases e : x.signs
      · exact quiet C C' Q (fun y a b => by cases y <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim) x e B
      · exact all.1
  exact costs_iff.1 (Costs.serve (costs_simHost k) one.map _).map

/-! ## On messages -/
section Messages
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Calls
variable {R : Rings p}
theorem copy_costs (k : Option Public) {d : Code p α} {n} (h : Costs (Sum.elim (fun _ => 1) fun _ => 0) d n) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (copy (R := R) k d) n := by
  refine Costs.via ?_ h
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> first | trivial | exact Costs.call le_rfl
theorem book_costs (k : Option Public) (F : Finset p.Party) (x) {B : Book p} (h : Brief B) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (copy (R := R) k (Book.step C F Q x B)) (544 * x.signs.toNat) := by
  refine copy_costs k ?_
  cases e : x.signs
  · exact quiet C F Q (fun _ _ _ => rfl) x e B
  · exact (costs_step C F Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ => le_rfl) h x).1
theorem picks_costs (W : Desk R) (l : Label p) (h : ∀ v, l = .step v → v.steps.sum ≤ 16) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (copy (R := R) none (W.picks l)) 544 := by
  refine copy_costs none ?_
  cases l with
  | step v =>
    simp only [Desk.picks]
    cases W.book.key with
    | none => trivial
    | some k =>
      refine (Counted.mapM (fun _ => (costs_pick (c := Sum.elim (fun _ => 1) fun _ => 0) (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) ..).map) _).le ?_
      rw [List.length_range]; have := h v rfl; omega
  | _ => trivial
attribute [local irreducible] fake unlockAll in
theorem relay_costs (x : Move R) (s : Desk R × Notes R) (h : Brief s.1.book) :
    Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (Wire.relay C C' Q x s) (1632 * x.signs.toNat) := by
  obtain ⟨W, M⟩ := s
  replace h : Brief W.book := h
  have ps (x : Call p) : Costs (Sum.elim (charge Call.signs 1 544) fun _ => 0) (pass (R := R) (.inr x)) (544 * x.signs.toNat) := Costs.call le_rfl
  have cp (k F x) := book_costs (R := R) C Q k F x h
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases M.set z with
    | none => exact (costs_look _).le (Nat.zero_le _)
    | some v => trivial
  | commit j a =>
    simp only [Wire.relay]
    refine Costs.ite (Costs.bind (a := 544) (b := 544) (ps _) (fun e => Costs.bind (b := 0) (cp none C' (.commit a _)) (fun o => ?_) le_rfl)
      (by simp [Move.signs])) trivial
    refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
  | «show» j n i k =>
    simp only [Wire.relay]
    cases W.sentAt j n i with
    | none => trivial
    | some κ =>
      exact Costs.bind (a := 0) (b := 0) (costs_hidden _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (ps _)
        (fun _ => (cp none univ (.reclaim j n i)).map) le_rfl) trivial) le_rfl
  | call x named =>
    simp only [Wire.relay]
    have short (B : Book p) (hB : Brief B) (r : x.Reply) (j l) (e : (W.note named B x r).2 = some (j, l)) :
        x.signs = true ∧ ∀ v, l = .step v → v.steps.sum ≤ 16 := by
      cases x with
      | step i n toss more =>
        refine ⟨rfl, fun v hv => ?_⟩
        subst hv
        cases r with
        | none => cases e
        | some r =>
          simp only [Desk.note, Option.map_eq_some_iff, Prod.mk.injEq, Label.step.injEq] at e
          obtain ⟨o, ho, -, rfl⟩ := e
          have := hB.2 _ _ _ ho; have := hB.1 _ _ _ ho; omega
      | list i l => refine ⟨rfl, fun v hv => ?_⟩; subst hv; cases r <;> simp [Desk.note] at e
      | _ => simp [Desk.note] at e
    have kept (k) := (costs_book (R := R) C Q (c := fun _ => 0) (u := 0) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) k C' x h).2
    refine Costs.ite (Costs.bind (b := 544 * x.signs.toNat + 544 * x.signs.toNat) (ps _) (fun e => Counted.bind (P := fun x => Brief x.2)
      (b := 544 * x.signs.toNat) (cp _ C' x) (kept _) (fun o ho => ?_) le_rfl) (by simp only [Move.signs]; omega)) trivial
    split
    · next j l hs =>
      have sh := short _ ho _ j l hs
      refine Costs.bind (b := 0) (picks_costs _ l sh.2) (fun chals => ?_) (by simp [sh.1])
      cases l with
      | step v =>
        refine Costs.bind (a := 0) (b := 0) ((costs_foldlM (a := 0) (fun M i => Costs.ite (ps (.ask _)).map ?_) _ _).le (by simp))
          (fun _ => bind0 (costs_fake C C' ..) fun _ => bind0 (costs_unlockAll C C' _ _ (.step v)) fun _ => ?_) le_rfl <;> trivial
      | commit a =>
        refine bind0 (Costs.pure _ 0) fun _ => bind0 (costs_fake C C' ..) fun _ => bind0 (costs_unlockAll C C' _ _ (.commit a)) fun _ => ?_
        trivial
      | list l =>
        refine bind0 (Costs.pure _ 0) fun _ => bind0 (costs_fake C C' ..) fun _ => bind0 (costs_unlockAll C C' _ _ (.list l)) fun _ => ?_
        trivial
    · trivial
theorem translate_costs {A : Player R α} {n : ℕ} (hA : Costs (charge Move.signs 1 1632) A n) : Costs (charge Call.signs 1 544) (translate C C' Q A) n := by
  refine Costs.map (costs_aside (Counted.serve (I := fun s : Desk R × Notes R => Brief s.1.book) ?_ hA _ ⟨nofun, nofun⟩))
  rintro (z | x) s h
  · exact ⟨Costs.map (Costs.call le_rfl), Counted.mapped _ fun _ => h⟩
  · refine ⟨relay_costs C C' Q x s h, ?_⟩
    by_cases hx : ∀ z, x ≠ .hash z
    · exact (costs_relay C C' Q (c := fun _ => 0) (u := 0) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) x hx s h).2
    · obtain ⟨z, rfl⟩ : ∃ z, x = .hash z := by simpa using hx
      exact Counted.mapped _ fun _ => h
theorem moving_costs (μ) {A : KeyShown → Player R α} {n : ℕ} (hA : ∀ w, Costs (charge Move.signs 1 1632) (A w) n) :
    Costs (charge Move.signs 1 1632) (Wire.moving μ (feigning A)) n := by
  rw [Chained.moving_eq]
  refine Costs.via (c := charge Move.signs 1 1632) (fun x => ?_) fun w _ => hA w
  rcases x with x | _ | _ | _ | ⟨x, _⟩ <;> try exact Costs.call le_rfl
  cases x with
  | hold j y =>
    cases y with
    | attempt a => exact fun _ _ => Costs.call le_rfl
    | _ => exact Costs.call le_rfl
  | _ => exact Costs.call le_rfl
end Messages
end Fine

theorem fineCalls : FineCalls := fun _ C C' Q _ _ _ a b => Fine.forger_costs C C' Q (weighed a b _)
theorem Wire.fineCalls : Wire.FineCalls := fun _ _ C C' Q _ _ _ a b => Fine.forger_costs C C' Q (Fine.translate_costs C C' Q (weighed a b _))

/-! ## Around the engine -/
namespace Run
open SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Opened Opened.Step Two.Fine Finset
open MoulinCores.Run.Swap (costs_each costs_forM costs_aside)
namespace Fine
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {α : Type} {V : Build (F.setting C C')}
theorem through_costs {P : F.MailPlayer C C' α} {n} (h : Costs (charge Turn.signs 1 1632) P n) : Costs (charge Turn.signs 1 1632) (Frame.through X P) n := by
  have sim {β : Type} (x : (F.setting C C').Acts β) (k) : Costs (charge Turn.signs 1 1632)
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
abbrev inRelay : (Bytes ⊕ Wire.Move F.R) ⊕ (F.setting C C').Hash → ℕ := Sum.elim (charge Move.signs 1 1632) fun _ => 0
theorem ideal_costs (x named) : Costs inRelay (ideal' (F := F) (C := C) (C' := C') x named) (1632 * x.signs.toNat) := Costs.map (Costs.call le_rfl)
theorem inner_costs (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) (n) : Costs inRelay (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem touch_costs (s : F.Copy C C') (rid) : Costs inRelay (s.touch rid) 0 := by
  unfold Copy.touch
  refine Costs.ite trivial ((costs_each (k := 0) fun _ => (ideal_costs ..).map).bind (b := 0) (fun _ => ?_) (by simp))
  exact (costs_each (k := 0) fun a => ideal_costs (.coin (F.name rid a)) _).bind (b := 0) (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind
    (fun _ => Costs.pure _ 0) le_rfl) le_rfl) (by simp)
theorem runs_costs {P : F.RunPlayer C C' α} {n} (h : Costs (charge Turn.signs 1 1632) P n) : Costs (charge Move.signs 1 1632) (translate X P) n := by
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
theorem carried_costs {P : KeyedPlayer V α} {n} (h : Costs (charge (·.1.signs) 1 1632) P n) : Costs (charge Turn.signs 1 1632) (carried X P) n := by
  refine fun k _ t _ => costs_aside _ (Costs.map (Costs.serve ?_ h _))
  have out {β : Type} {x : F.RunPlayer C C' β} {m} (e : Costs (charge Turn.signs 1 1632) x m) :
      Costs (Sum.elim (charge Turn.signs 1 1632) fun _ : Opened.Own V.Y V.P => 0)
      (x.via fun z => call (R := Two _ Opened.Own.Ans) (.inl z)) m := Costs.via (fun _ => Costs.call le_rfl) e
  have mv (l) : Costs (charge Turn.signs 1 1632) (moves k l) 0 := by
    rcases l with ((_ | _ | _ | _ | _ | _) | _) | _ | _ <;> first | trivial | exact Costs.call le_rfl
  have layer (c s) := Costs.via (c := fun _ => 0) (c' := Sum.elim (charge Turn.signs 1 1632) fun _ : Opened.Own V.Y V.P => 0) (g := fun
      | .inl l => (moves k l).via fun z => call (R := Two _ Opened.Own.Ans) (.inl z) | .inr z => call (R := Two _ Opened.Own.Ans) (.inr z))
    (by rintro (l | z); exacts [out (mv l), Costs.call le_rfl]) (Costs.zero (host V.T X.profile V.I matching V.O.opens V.O.simulator t.1 t.2.1 c s) 0)
  rintro (z | ⟨z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z, hx⟩) s <;> try exact hx.elim
  case inr.draw | inr.start | inr.engine => exact layer _ s
  all_goals exact Costs.map (out (Costs.call le_rfl))
end Fine
open _root_.MoulinTables.Two.Run.Fine

theorem fineCalls : FineCalls := fun _ _ C _ X N _ _ =>
  ⟨fun _ h => forger_costs C _ N (translate_costs C _ N (runs_costs X (through_costs X (weighed h.1.law h.2.law _)))),
    fun _ h => forger_costs C _ N (translate_costs C _ N (moving_costs _ fun w => runs_costs X (through_costs X (weighed (h w).1.law (h w).2.law _))))⟩
theorem keyed_calls {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L}
    {P : G.Player (Bytes × Sig)} {c : Tally} {q s r : ℕ} (a : G.Calls P c q r) (b : (G.plain P).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) :
    Costs (charge (·.1.signs) 1 1632) (L.unpadded (G.undigested P)) (c.h + 1632 * s) := by
  have one {o : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Bool} {o' n} {P : L.Player (Bytes × Sig)} (u : P.Calls o' n)
      (a : ∀ j a x, (o (.inr ⟨.engine (.stream j a x), trivial⟩)).toNat ≤ 0) (b : ∀ j n ρ, o (.inr ⟨.collect j n ρ, trivial⟩) = o (.inr ⟨.collect j n 0, trivial⟩))
      (d : ∀ x, Keying.passed (fun x => (o x).toNat) x ≤ (o' x).toNat) : (L.unpadded P).Calls o (n + p.N * 0 * p.N) :=
    Spend.calls (Keying.unpadded_spent a (fun _ _ _ => by rw [b]) (Spend.of_le d (.of_calls u)))
  have a₁ := Hashing.undigested_calls 0 a.1.h a.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl
  have b₁ := Hashing.undigested_calls 0 b a.2 (fun _ _ _ _ e => e) (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => le_rfl
  have a₂ := one (o := Sum.isLeft) a₁ (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
    (by rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | _ | _ | _ | (z | z), hx⟩) <;> exact le_rfl)
  have b₂ := one (o := Sum.elim (fun _ => false) (·.1.signs)) b₁ (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
    (by rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | _ | _ | _ | (z | z), hx⟩) <;> exact le_rfl)
  simp only [zero_mul, mul_zero, add_zero] at a₂ b₂
  exact weighed a₂.law b₂.law _
attribute [local irreducible] Costs Frame.translate Frame.carried Layers.unpadded Digests.undigested in
theorem fineAsSpecified : FineAsSpecified := by
  intro p F C C' X V N s
  refine ⟨fun P h a b => ?_, fun L G P c q r a b => ?_⟩
  · have k : Costs (charge (·.1.signs) 1 1632) P (h + 1632 * s) := weighed a.law b.law _
    exact forger_costs C _ N (translate_costs C _ N (runs_costs X (carried_costs X k)))
  · have j (w) : Costs (charge (·.1.signs) 1 1632) (L.unpadded (G.undigested (P w))) (c.h + 1632 * s) := keyed_calls (a w) (b w)
    have k (w) : Costs (charge Move.signs 1 1632) (translate X (carried X (L.unpadded (G.undigested (P w))))) (c.h + 1632 * s) := by
      generalize L.unpadded (G.undigested (P w)) = y, j w = e
      exact runs_costs X (carried_costs X e)
    exact forger_costs C _ N (translate_costs C _ N
      (moving_costs (A := fun w => translate X (carried X (L.unpadded (G.undigested (P w))))) (roundings p.row.n) k))
end Run

end MoulinTables.Two
