import MoulinUnaided.Proof.Shared.RowCom
import MoulinUnaided.Whole.CrsGame
open Common Common.Hop MoulinUnaided.Whole.CrsLayer.Any
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Rows.Flat
open Classical Finset
open Common (ofCoins Two)
open Common.Law (Calls Spends)
open Quantum (Yields yields_bind yields_map yields_all)
open Common (Nothing)
open MoulinUnaided.Whole.Parts.Layouts (Cnt Small serve_calls yields_serve spends_and draws_calls)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Reply spends_side calls_call)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map spends_true)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ ι κ X τ Q : Type} {R : Q → Type} {strict : Bool} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ}
  {whole early : ℕ → Prop} {nb : ℕ} {o : F.Q → Bool} {a b l z : Bool}

theorem host_eq (strict name gate whole early) (K : Taking F α) (ρ n) (k : κ → Moulin.Engine.M (Option (Supply ∅ G))) (x u w) :
    (Any.layered strict name gate whole early K ρ n k).host x (u, w) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Any.layer (X := Unit) strict name gate whole early ρ.nb pledges x u).serve (textT ∅ K ρ n) w := by
  refine congrArg (fun h => _ <$> Prog.serve h _ w) (funext fun y => funext fun z => ?_)
  rcases y with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | _ <;> first | rfl | (obtain ⟨_, _, _ | _, _⟩ := z <;> rfl)
theorem layer_costs {g : Bool} {c : Tell F ι X → Bool} {μ} (ha : ∀ p, c (.ask p) = a) (hl : c (.move .look) = l)
    (hb : ∀ y : Moulin.Engine.Move (SeedLayer.lower F ι X), low ι X o y = false → y ≠ .look → c (.move y) = b) (hs : ∀ j t s, c (.start j t s) = b)
    (hz : ∀ d l, c (.last d l) = z)
    (hf : ∀ e d v, c (.fix e d v) = false) (hr : ∀ s, c (.ring s) = g) (hm : ∀ m, c (.lead m) = false)
    {x : Moulin.Engine.Act (upper F)} (hx : ¬ marks o x) (u : Book G ι) :
    Calls c (Any.layer strict name gate whole early nb μ x u) (max a.toNat (2 * g.toNat) + 2 * l.toNat + b.toNat + z.toNat) := by
  have look : Calls c look l.toNat := LatticeCommit.calls_call _ hl
  have other (y : Moulin.Engine.Move (SeedLayer.lower F ι X)) (hy : low ι X o y = false) {γ : Type} (g : y.Reply → γ) {n} (l : b.toNat ≤ n)
      (h : y ≠ .look := by nofun) :
      Calls c (g <$> (call (Tell.move y) : Telling F ι X y.Reply)) n := Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (LatticeCommit.calls_call _ (hb y hy h))) l
  have opens (n : ℕ) (u : Book G ι) : Calls c (opens n u) (l.toNat + z.toNat) := by
    refine Moulin.Engine.Toss.calls_bind look fun s => ?_
    split
    · dsimp only
      split
      · trivial
      split
      swap
      · trivial
      have fin {p : Prop} {i : Decidable p} (d l) : Calls c (if p then call (Tell.last d l) else pure () : Telling F ι X Unit)
          z.toNat := by
        split
        exacts [LatticeCommit.calls_call _ (hz ..), trivial]
      split
      · split
        · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (hm _)) fun y => Moulin.Engine.Toss.calls_map _ (fin ..)) (Nat.zero_add _).le
        · exact Moulin.Engine.Toss.calls_map _ (fin ..)
      · exact Moulin.Engine.Toss.calls_map _ (fin ..)
    · trivial
  rcases x with ((y | s) | ⟨j, t⟩ | n | d | ⟨n, v⟩ | ⟨n, r, q, f⟩ | _) | p
  · exact other (.base (y, none)) (Bool.eq_false_iff.2 hx) _ (by omega)
  · exact absurd rfl hx
  · simp only [Any.layer]
    split
    · trivial
    split
    swap
    · trivial
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind look fun s => Moulin.Engine.Toss.calls_bind (m := g.toNat + (g.toNat + 0)) (LatticeCommit.calls_call _ (hs ..)) fun y => ?_)
      (by omega)
    cases y
    · trivial
    exact Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (hr _)) fun _ => Moulin.Engine.Toss.calls_bind (m := 0) (LatticeCommit.calls_call _ (hr _))
      fun _ _ _ => trivial
  · exact other (.audit n) rfl _ (by omega)
  · trivial
  · refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := b.toNat) look fun s => ?_) (by omega)
    split
    · split
      · exact Moulin.Engine.Toss.calls_bind (m := 0) (LatticeCommit.calls_call (Tell.move (.pass ..)) (hb _ rfl nofun)) fun _ => trivial
      · trivial
    · trivial
  · have go (u : Book G ι) : Calls c (call (Tell.move (.reply n r q f)) >>= fun y : Moulin.Engine.Seen G =>
        (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> CrsLayer.opens n u) (b.toNat + (l.toNat + z.toNat)) :=
      Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call (Tell.move (.reply n r q f)) (hb _ rfl nofun)) fun _ => Moulin.Engine.Toss.calls_map _ (opens n u)
    refine Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (m := a.toNat + l.toNat + b.toNat + z.toNat) look fun s => ?_) (by omega)
    repeat' split
    all_goals first
      | exact other (.audit n) rfl _ (by omega)
      | exact Moulin.Engine.Toss.calls_mono (go _) (by omega)
      | exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_bind (LatticeCommit.calls_call _ (ha _)) fun _ => Moulin.Engine.Toss.calls_bind (m := b.toNat + (l.toNat + z.toNat))
          (LatticeCommit.calls_call _ (hf ..)) fun _ => go _)
          (by simp; omega)
  · exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ look) (by omega)
  · exact absurd rfl hx
section
variable {h : (x : Tell F ι X) → τ → Prog Q R (x.Reply × τ)} {P : ℕ → ℕ → τ → Prop} {t : τ} (K : Keeps h P)
include K
theorem holds_layer {μ} (x : Moulin.Engine.Act (upper F)) {u : Book G ι} (p : P u.notes.sent.length u.moments.length t) :
    Holds h (Any.layer strict name gate whole early nb μ x u) t fun z => P z.2.notes.sent.length z.2.moments.length := by
  rcases x with ((y | s) | ⟨j, k⟩ | n | d | ⟨n, v⟩ | ⟨n, r, q, f⟩ | _) | y
  · exact (holds_still K (.move (.base (y, none))) p).bind fun _ _ p => p
  · exact (holds_still K (.block s) p).bind fun _ _ p => p
  · simp only [Any.layer]
    split
    · exact p
    split
    swap
    · exact p
    refine (holds_still K (.move .look) p).bind fun _ _ p => (holds_still K (.start ..) p).bind fun y _ p => ?_
    cases y
    · exact p
    exact (holds_still K (.ring _) p).bind fun _ _ p => (holds_still K (.ring _) p).bind fun _ _ p _ _ => p
  · exact (holds_still K (.move (.audit n)) p).bind fun _ _ p => p
  · exact p
  · refine (holds_still K (.move .look) p).bind fun _ _ p => ?_
    split
    · split
      · refine (holds_still K (.move (.pass ..)) p).bind fun y _ p => ?_
        cases y <;> exact p
      · exact p
    · exact p
  · have go (u : Book G ι) {t} (p : P u.notes.sent.length u.moments.length t) : Holds h (call (Tell.move (.reply n r q f)) >>=
        fun y : Moulin.Engine.Seen G => (fun z => (((y, z.1), z.2) : (Moulin.Engine.Seen G × List ℕ) × Book G ι)) <$> opens n u) t
        fun z => P z.2.notes.sent.length z.2.moments.length :=
      (holds_still K (.move (.reply n r q f)) p).bind fun _ _ p => (holds_opens K n p).bind fun _ _ p => p
    refine (holds_still K (.move .look) p).bind fun _ _ p => ?_
    repeat' split
    all_goals first
      | exact (holds_still K (.move (.audit n)) p).bind fun _ _ p => p
      | exact go _ p
      | exact (holds_still K (.ask _) p).bind fun _ _ p => (holds_still K (.fix ..) p).bind fun _ _ p => go _ p
  · exact (holds_still K (.move .look) p).bind fun _ _ p => p
  · exact (holds_still K (.ask y) p).bind fun _ _ p => p
end
variable {V : Taking F α} {w : ℕ} {φ : V.σ → ℕ} (hK : Parts.Layouts.Small V (fun y => o y.1) w φ) (ρ : Moulin.Engine.Rules G) (n : ℕ)
include hK
variable (k : ι → Moulin.Engine.M (Option (Supply ∅ G))) (S : Option (Supply ∅ G) → Prop)
attribute [local irreducible] Any.layer in
theorem over_host (x : Moulin.Engine.Act (upper F)) (hx : ¬ marks o x) (t : (Any.layered strict name gate whole early V ρ n k).σ)
    (ht : Thin n t.1.moments.length t.2 ∧ S t.2.2.2.1) :
    Law.Spends (fun _ => true) ((Any.layered strict name gate whole early V ρ n k).host x t) (3 * (w + 2))
      fun y _ => (Thin n y.2.1.moments.length y.2.2 ∧ S y.2.2.2.2.1) ∧ φ y.2.2.2.1 ≤ φ t.2.2.1 + 1 := by
  have a := layer_costs (X := Unit) (strict := strict) (name := name) (gate := gate) (whole := whole) (early := early) (nb := ρ.nb) (μ := pledges) (c := costs) (a := true) (g := true)
    (l := false) (b := true) (z := false) (fun _ => rfl) rfl (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx t.1
  have b := layer_costs (X := Unit) (strict := strict) (name := name) (gate := gate) (whole := whole) (early := early) (nb := ρ.nb) (μ := pledges) (c := stirs) (a := false) (g := false)
    (l := false) (b := true) (z := false) (fun _ => rfl) rfl (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx t.1
  refine (host_eq strict name gate whole early V ρ n k x t.1 t.2).symm ▸ Law.spends_map.2 ?_
  exact (spends_and (spends_and (spends_true (Moulin.Engine.Toss.calls_mono (serve_calls (text_calls hK ρ n) a t.2) (mul_comm _ _).le))
    (yields_serve (φ ·.2.1) (fun _ => True) (fun y v _ => text_adds hK ρ n y v) b trivial))
    (holds_layer (keeps_text ρ n S) x ht)).imp fun _ _ h => ⟨h.2, h.1.2.2⟩
theorem over_first (hS : ∀ i, Yields (Moulin.Engine.draws (k i) : Prog V.Z V.V _) S) (i : ι) :
    Law.Spends (fun _ => true) ((Any.layered strict name gate whole early V ρ n k).first i) (3 * (w + 2))
      fun y _ => (Thin n y.2.1.moments.length y.2.2 ∧ S y.2.2.2.2.1) ∧ φ y.2.2.2.1 ≤ 1 := by
  refine spends_side (Law.spends_bind.2 (Made.spends_up (spends_and (spends_true (draws_calls (k i))) (hS i))
    (Nat.zero_le _) fun s m hs l => Law.spends_bind.2 (Made.spends_up hK.init (by omega) fun y m hy _ =>
      ⟨⟨⟨?_, ?_⟩, hs.2⟩, hy.trans_le (Nat.zero_le _)⟩)))
  · cases s
    exacts [by simp [Strings], strings_first ..]
  · rintro rfl _; rfl
theorem text_reads {g : (y : F.Q × Option (ComKeys G)) → Prog V.Z V.V (F.R y.1)}
    (h : ∀ y s, o y.1 = true → V.answer y s = (·, s) <$> g y ∧ Law.Plain (fun _ => true) (g y) 1) :
    (Any.text strict name gate whole early V ρ n k).Reads (marks o) (fun _ => false) (·.1.2.2.2.2.1) (answers g) fun _ => 1 := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with ((y | y) | _ | _ | _ | _ | _ | _) | p <;> try (cases hx; done)
  · have hy : o y = true := hx
    show _ <$> Prog.serve _ (_ <$> Prog.bind (textT ∅ V ρ n (.move (.base (y, none))) s.1.2) _) _ = _
    rw [textT, stepG, Parts.Shapes.answer_base, Moulin.Engine.answer, if_pos (hK.outer (y, none) hy), answers]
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
    refine Moulin.Engine.Toss.weigh_map _ ?_ le_rfl
    generalize g (y, none) = p, 1 = n at this ⊢
    induction p generalizing n with
    | ret b => trivial
    | draw q f ih => exact this
    | ask z f ih => exact ⟨this.2.1, fun r => ih r _ (this.2.2 r)⟩
  · simp only [answers]
    cases t y
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem text_credit (hS : ∀ i, Yields (Moulin.Engine.draws (k i) : Prog V.Z V.V _) S) : Shared.Gauss.Top.Credit (Any.text strict name gate whole early V ρ n k) (marks o)
    (Sum.elim (fun _ => false) fun _ => true) (fun t => Thin n t.1.1.moments.length t.1.2 ∧ S t.1.2.2.2.1) (fun t => φ t.1.2.2.1)
    (3 * (w + 2)) 1 :=
  credit_oracles (L := Any.layered strict name gate whole early V ρ n k) (Inv := fun t => Thin n t.1.moments.length t.2 ∧ S t.2.2.2.1)
    (ψ := fun t => φ t.2.2.1) ⟨over_first hK ρ n k S hS, fun x t hx => over_host hK ρ n k S x hx t, fun a t _ => Moulin.Engine.Toss.calls_map _
      (Law.calls_iff.2 (spends_side (P := fun _ => True) (spends_true (Moulin.Engine.Toss.calls_mono (hK.last a t.2.2.1) (by omega)))))⟩
end MoulinUnaided.Whole.CrsLayer.Rows.Flat
