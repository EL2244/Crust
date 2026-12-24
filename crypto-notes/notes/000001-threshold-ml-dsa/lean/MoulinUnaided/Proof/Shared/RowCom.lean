import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Shared.RowKeep
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.Parts.Shapes
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Rows
open Classical Finset
open _root_.Common (ofCoins Two)
open Common.Law (Calls Spends)
open Quantum (Yields yields_bind yields_map yields_all)
open _root_.Common (Nothing)
open Shared.Gauss.Top (Owed)
open MoulinUnaided.Whole.Parts.Layouts (Cnt Small serve_calls yields_serve spends_and draws_calls)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply spends_side)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable {G : Setup} {F : Face G} {α β γ ι X : Type} {D : Finset (Fin 256)} {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ}
  {o : F.Q → Bool} {a b l z : Bool}

theorem spends_oracles {Z : Type} {W : Z → Type} {p : Prog ((Point G ⊕ Option Piece) ⊕ Z) (Two (Cell2 G) W) β} {P : β → Prop} {n : ℕ}
    (h : Law.Spends (fun _ => true) p n fun b _ => P b) (u) :
    Law.Spends (Sum.elim (fun _ => false) fun _ => true) (p.serve ((oracles G ι).inner W) u) n fun r _ => P r.1 := by
  induction p generalizing n u with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb) u
  | ask x f ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r) u⟩
theorem credit_oracles {I Q : Type} {R : Q → Type} {L : Layer I R α ι (Cell2 G) Bool} {c : Q → Bool}
    {Inv} {ψ : L.σ → ℕ} {w e : ℕ} (h : Top.Credit L c (fun _ => true) Inv ψ w e) :
    Top.Credit (L.comp (oracles G ι)) c (Sum.elim (fun _ => false) fun _ => true) (Inv ·.1) (fun t => ψ t.1) w e :=
  ⟨fun i => Law.spends_map.2 (spends_oracles (h.first i) ()),
    fun x t hx ht => Law.spends_map.2 (spends_oracles (h.host x t.1 hx ht) t.2),
    fun a t ht => Law.calls_iff.2 (Law.spends_bind.2
      ((spends_oracles (P := fun _ => True) (spends_true (h.last a t.1 ht)) t.2).imp fun _ _ _ => trivial))⟩
def stirs : Tell F ι X → Bool | .move .look => false | .move _ | .start .. => true | _ => false
def costs : Tell F ι X → Bool | .move .look => false | .move _ | .start .. | .ask _ | .block _ | .ring _ => true | _ => false
variable {V : Taking F α} {w : ℕ} {φ : V.σ → ℕ} (hK : Parts.Layouts.Small V (fun y => o y.1) w φ) (ρ : Rules G) (n : ℕ)
def Thin (n a : ℕ) (v : Under D V) : Prop := Strings v.2.2.2.1 (min a n) ∧ (v.2.2.1 = none → Unset v.2.2.2.1)
theorem keeps_text (S : Option (Supply D G) → Prop) : Keeps (textT D V ρ n) fun _ b v => Thin n b v ∧ S v.2.2.1 := by
  have step (s y t b) (p : Thin n b t ∧ S t.2.2.1) : Yields (stepG D V ρ s y t) fun r => Thin n b r.2 ∧ S r.2.2.2.1 :=
    yields_map.2 (yields_all _ fun _ => p)
  refine ⟨fun p _ l => ⟨⟨strings_mono p.1.1 (by omega), p.1.2⟩, p.2⟩, fun x t a b hx p => ?_, fun m t a p => ?_⟩
  · rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _
    · exact step _ _ _ _ p
    · exact yields_bind.2 (yields_all _ fun _ => step _ _ _ _ p)
    · exact yields_bind.2 (yields_all _ fun _ => yields_bind.2 (yields_all _ fun _ => step _ _ _ _ p))
    all_goals first | exact yields_map.2 (yields_all _ fun _ => p) | exact p | exact absurd rfl hx
  · have up : m.n ≤ if m.Keys then m.n + 1 else m.n := by split <;> omega
    obtain ⟨u, v, _ | s, T⟩ := t
    · exact ⟨⟨strings_mono p.1.1 (min_le_min_right _ up), p.1.2⟩, p.2⟩
    simp only [textT]
    split
    · rename_i h
      intro W hW
      obtain ⟨x, y, e⟩ := write_cases hW
      exact ⟨⟨e ▸ strings_mono (strings_update p.1.1 x y) (by rw [if_pos h.1]; omega), nofun⟩, p.2⟩
    · exact ⟨⟨strings_mono p.1.1 (min_le_min_right _ up), p.1.2⟩, p.2⟩
theorem read_calls (s T) : Calls (fun _ => true) (readG V s T) 1 := by
  unfold readG
  cases T.1 s
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
include hK
theorem cnt_step (s : Crs G) (y : Move (SeedLayer.lower F (ComKeys G) Unit)) (v : Moulin.Engine.World G) :
    Cnt asks (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y v) 1 :=
  cnt_on (fun _ _ => rfl) (hK.box _ _ fun _ _ => le_rfl) ρ _ (gate_text (fun _ _ => le_rfl) ρ) y (fun _ _ => le_rfl) v
theorem step_calls (s y) (v : Under D V) : Calls (fun _ => true) (stepG D V ρ s y v) w :=
  Toss.calls_map _ (Law.calls_iff.2 (spends_side (spends_true (Toss.calls_mono
    (serve_calls hK.calls (cnt_step hK ρ s y v.1) v.2.1) (mul_one w).le))))
theorem step_adds (s y) (v : Under D V) : Yields (stepG D V ρ s y v) fun r => True ∧ φ r.2.2.1 ≤ φ v.2.1 + 1 :=
  have a := cnt_step hK ρ s y v.1
  Made.yields_of_spends (a := fun _ => true) (w := w * 1) (Law.spends_map.2 (spends_side
    ((spends_and (spends_true (serve_calls hK.calls a v.2.1))
      (yields_serve φ (fun _ => True) (fun x s _ => hK.adds x s) a trivial)).imp fun _ _ h => h.2)))
theorem text_calls (y) (v) : Calls (fun _ => true) (textT D V ρ n y v) ((w + 2) * (costs y).toNat) := by
  have one : 1 ≤ (w + 2) * 1 := by omega
  rcases y with y | ⟨j, t, _ | _⟩ | p | _ | _ | _ | (_ | _) | m
  · by_cases hy : y = .look
    · subst hy; trivial
    rw [show costs (Tell.move y) = true by cases y <;> first | rfl | exact absurd rfl hy]
    exact Toss.calls_mono (step_calls hK ρ ..) (by simp)
  · exact Toss.calls_mono (Toss.calls_bind (read_calls ..) fun _ => step_calls hK ρ ..) (by simp [costs]; omega)
  · exact Toss.calls_mono (Toss.calls_bind (read_calls ..) fun _ => Toss.calls_bind (read_calls ..) fun _ => step_calls hK ρ ..)
      (by simp [costs]; omega)
  · exact ⟨one, fun _ => trivial⟩
  · trivial
  · trivial
  iterate 3 exact Toss.calls_map _ (Toss.calls_mono (read_calls ..) one)
  simp only [textT]
  repeat' split
  all_goals first | trivial | exact fun _ _ => trivial
theorem text_adds (y) (v) : Yields (textT D V ρ n y v) fun r => True ∧ φ r.2.2.1 ≤ φ v.2.1 + (stirs y).toNat := by
  rcases y with y | ⟨j, t, _ | _⟩ | p | _ | _ | _ | (_ | _) | m
  · by_cases hy : y = .look
    · subst hy; exact ⟨trivial, le_rfl⟩
    rw [show stirs (Tell.move y) = true by cases y <;> first | rfl | exact absurd rfl hy]
    exact step_adds hK ρ ..
  · exact yields_bind.2 (yields_all _ fun _ => step_adds hK ρ ..)
  · exact yields_bind.2 (yields_all _ fun _ => yields_bind.2 (yields_all _ fun _ => step_adds hK ρ ..))
  · exact ⟨le_rfl, fun _ => ⟨trivial, le_rfl⟩⟩
  · exact ⟨trivial, le_rfl⟩
  · exact ⟨trivial, le_rfl⟩
  iterate 3 exact yields_map.2 (yields_all _ fun _ => ⟨trivial, le_rfl⟩)
  simp only [textT]
  repeat' split
  all_goals first | exact ⟨trivial, le_rfl⟩ | exact fun _ _ => ⟨trivial, le_rfl⟩
variable (k : ι → M (Option (Supply D G))) (S : Option (Supply D G) → Prop)
attribute [local irreducible] layer in
theorem over_host (x : Act (upper F)) (hx : ¬ marks o x) (t : (layered D name gate V ρ n k).σ)
    (ht : Thin n t.1.moments.length t.2 ∧ S t.2.2.2.1) :
    Law.Spends (fun _ => true) ((layered D name gate V ρ n k).host x t) (3 * (w + 2))
      fun y _ => (Thin n y.2.1.moments.length y.2.2 ∧ S y.2.2.2.2.1) ∧ φ y.2.2.2.1 ≤ φ t.2.2.1 + 1 := by
  have a := layer_costs (X := Unit) (D := D) (name := name) (gate := gate) (nb := ρ.nb) (μ := pledges) (c := costs) (a := true) (g := true)
    (l := false) (b := true) (z := false) (fun _ => rfl) rfl (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx t.1
  have b := layer_costs (X := Unit) (D := D) (name := name) (gate := gate) (nb := ρ.nb) (μ := pledges) (c := stirs) (a := false) (g := false)
    (l := false) (b := true) (z := false) (fun _ => rfl) rfl (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx t.1
  refine (host_eq D name gate V ρ n k x t.1 t.2).symm ▸ Law.spends_map.2 ?_
  exact (spends_and (spends_and (spends_true (Toss.calls_mono (serve_calls (text_calls hK ρ n) a t.2) (mul_comm _ _).le))
    (yields_serve (φ ·.2.1) (fun _ => True) (fun y v _ => text_adds hK ρ n y v) b trivial))
    (holds_layer (keeps_text ρ n S) x ht)).imp fun _ _ h => ⟨h.2, h.1.2.2⟩
theorem over_first (hS : ∀ i, Yields (draws (k i) : Prog V.Z V.V _) S) (i : ι) :
    Law.Spends (fun _ => true) ((layered D name gate V ρ n k).first i) (3 * (w + 2))
      fun y _ => (Thin n y.2.1.moments.length y.2.2 ∧ S y.2.2.2.2.1) ∧ φ y.2.2.2.1 ≤ 1 := by
  refine spends_side (Law.spends_bind.2 (Made.spends_up (spends_and (spends_true (draws_calls (k i))) (hS i))
    (Nat.zero_le _) fun s m hs l => Law.spends_bind.2 (Made.spends_up hK.init (by omega) fun y m hy _ =>
      ⟨⟨⟨?_, ?_⟩, hs.2⟩, hy.trans_le (Nat.zero_le _)⟩)))
  · cases s
    exacts [by simp [Strings], strings_first ..]
  · rintro rfl _; rfl
omit hK in
def answers (g : (y : F.Q × Option (ComKeys G)) → Prog V.Z V.V (F.R y.1)) (T : Values) : (x : Act (upper F)) →
    Prog (Empty ⊕ (V.Z ⊕ Point G ⊕ Option Piece)) (Two Nothing (Two V.V (Cell2 G))) (LatticeCommit.Reply x)
  | .move (.base (.inl y)) => (fun r => (some r, [])) <$> (g (y, none)).via fun z => call (Sum.inr (Sum.inl z))
  | .move (.base (.inr s)) => (fun b : Block => (some b, [])) <$>
      (T s).elim (call (R := Two Nothing (Two V.V (Cell2 G))) (Sum.inr (Sum.inr (Sum.inr s)))) pure
  | .oracle p => call (R := Two Nothing (Two V.V (Cell2 G))) (Sum.inr (Sum.inr (Sum.inl p)))
  | .move .look => pure ([], [])
  | .move (.start ..) | .move (.audit _) | .move (.coin ..) | .move (.pass ..) | .move (.reply ..) => pure (none, [])
theorem text_reads {g : (y : F.Q × Option (ComKeys G)) → Prog V.Z V.V (F.R y.1)}
    (h : ∀ y s, o y.1 = true → V.answer y s = (·, s) <$> g y ∧ Law.Plain (fun _ => true) (g y) 1) :
    (text D name gate V ρ n k).Reads (marks o) (fun _ => false) (·.1.2.2.2.2.1) (answers g) fun _ => 1 := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with ((y | y) | _ | _ | _ | _ | _ | _) | p <;> try (cases hx; done)
  · have hy : o y = true := hx
    show _ <$> Prog.serve _ (_ <$> Prog.bind (textT D V ρ n (.move (.base (y, none))) s.1.2) _) _ = _
    rw [textT, stepG, answer_base, Moulin.Engine.answer, if_pos (hK.outer (y, none) hy), answers]
    show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> V.beside (Prog.bind (V.answer (y, none) s.1.2.2.1) _)) _) _ = _
    rw [(h (y, none) _ hy).1]
    generalize g (y, none) = p
    induction p with
    | ret b => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z f ih => exact congrArg (Prog.ask _) (funext ih)
  · show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> readG V y s.1.2.2.2.2) _) _ = _
    simp only [readG, answers]
    cases s.1.2.2.2.2.1 y <;> rfl
  · rfl
  · have := (h (y, none) (lazyT V.ν V.init fun _ => none).support_nonempty.some.1.2 hx).2
    refine Toss.weigh_map _ ?_ le_rfl
    generalize g (y, none) = p, 1 = n at this ⊢
    induction p generalizing n with
    | ret b => trivial
    | draw q f ih => exact this
    | ask z f ih => exact ⟨this.2.1, fun r => ih r _ (this.2.2 r)⟩
  · simp only [answers]
    cases t y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem text_credit (hS : ∀ i, Yields (draws (k i) : Prog V.Z V.V _) S) : Top.Credit (text D name gate V ρ n k) (marks o)
    (Sum.elim (fun _ => false) fun _ => true) (fun t => Thin n t.1.1.moments.length t.1.2 ∧ S t.1.2.2.2.1) (fun t => φ t.1.2.2.1)
    (3 * (w + 2)) 1 :=
  credit_oracles (L := layered D name gate V ρ n k) (Inv := fun t => Thin n t.1.moments.length t.2 ∧ S t.2.2.2.1)
    (ψ := fun t => φ t.2.2.1) ⟨over_first hK ρ n k S hS, fun x t hx => over_host hK ρ n k S x hx t, fun a t _ => Toss.calls_map _
      (Law.calls_iff.2 (spends_side (P := fun _ => True) (spends_true (Toss.calls_mono (hK.last a t.2.2.1) (by omega)))))⟩
theorem owed_text : Owed (text D name gate V ρ n k) (marks o) (fun _ => false) (·.1.2.2.2.2.1) (Strings · n) (fun _ => 1)
    (3 * (w + 2)) 1 :=
  let ⟨_, h⟩ := hK.plain
  ⟨_, _, _, text_reads hK ρ n k h, text_credit hK ρ n k (fun _ => True) fun _ => yields_all _ fun _ => trivial,
    fun _ p => strings_mono p.1.1 (min_le_right ..)⟩
end MoulinUnaided.Whole.CrsLayer.Rows
