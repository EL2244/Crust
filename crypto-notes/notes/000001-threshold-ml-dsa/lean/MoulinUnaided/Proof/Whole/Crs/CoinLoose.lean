import Moulin.Proof.Majority.Roster.LoneKey
import MoulinUnaided.Proof.Whole.Crs.CoinBase
open _root_.Common Moulin.Base Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg)
open Common.Hop (val)
open Common.Hop (leaves_bind leaves_map leaves_true)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono val_pure val_draw val_bind val_bind' val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Pledge Reply Bits gap com)
open Moulin.Engine.Maj.Com (oneReal oneLoose one_two each_flat val_le_add val_call)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Source Store seat_le lead_le)
variable {G : Setup} {F : Face G} {α β τ ι X : Type} {D : Finset (Fin 256)} {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ}
  {μ ν : Drawing}

theorem within_each {n : ℕ} {c : Fin n → ℝ≥0∞} {μ ν : Fin n → PMF β} (h : ∀ i, Maj.Com.Within (c i) (μ i) (ν i)) :
    Maj.Com.Within (∑ i, c i) (each n μ) (each n ν) := by
  induction n with
  | zero => exact fun g _ => le_self_add
  | succ n ih =>
    intro g hg
    rw [Base.mean_each_succ, Base.mean_each_succ, Fin.sum_univ_succ]
    refine (Moulin.Base.mean_mono _ fun b _ => ih (fun i => h i.succ) _ fun w => hg _).trans ?_
    rw [Moulin.Base.mean_add, Moulin.Base.mean_const, ← add_assoc]
    exact add_le_add (h 0 _ fun b => Moulin.Base.mean_le_one _ fun w => hg _) le_rfl
theorem pledges_eq (a b s n) (two four : ComKey) :
    pledges a b s n two four = each 4 fun e => oneReal (if e = 3 then four else two) := by
  have e := Base.each_map (m := PMF) (fun (e : Fin 4) (y : Piece × Bits) => (y.1, com (if e = 3 then four else two) (digits y.1.val) y.2, y.2))
    fun _ => unif (Piece × Bits)
  rw [show (each 4 fun e => oneReal (if e = 3 then four else two)) = _ from e, each_flat]; rfl
theorem within_loose {a b : Prop} {s n} {two four : ComKey} {c : ℝ≥0∞} (h : a → Good G s → .ofReal (gap two) ≤ c) :
    Maj.Com.Within (3 * c) (pledges a b s n two four) (loose (G := G) a b s n two four) ∧
      Maj.Com.Within (3 * c) (loose (G := G) a b s n two four) (pledges a b s n two four) := by
  unfold loose
  split_ifs with q
  swap
  · exact ⟨fun _ _ => le_self_add, fun _ _ => le_self_add⟩
  have sum : ∑ e : Fin 4, (if e = 3 then 0 else c) = 3 * c := by simp [Fin.sum_univ_succ]; ring
  rw [pledges_eq, ← sum]
  refine ⟨within_each fun e g hg => ?_, within_each fun e g hg => ?_⟩ <;> split_ifs
  exacts [le_self_add, ((one_two two).1 g hg).trans (add_le_add le_rfl (h q.1 q.2)), le_self_add,
    ((one_two two).2 g hg).trans (add_le_add le_rfl (h q.1 q.2))]
theorem opens_made (c : ℕ) (u : Book G ι) : Leaves (·.2.notes.made = u.notes.made) (opens (F := F) (X := X) c u) := by
  refine leaves_bind (leaves_true _) fun s _ => ?_
  split
  · dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact leaves_map _ fun _ => rfl
      | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
  · rfl
theorem layer_other (x : Act (upper F)) (hx : ∀ j t, x ≠ .move (.start j t)) (u : Book G ι) :
    layer (X := X) D name gate nb μ x u = layer D name gate nb ν x u ∧
      Leaves (·.2.notes.made = u.notes.made) (layer (X := X) D name gate nb ν x u) := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  any_goals first | exact absurd rfl (hx _ _) | exact ⟨rfl, rfl⟩ | exact ⟨rfl, leaves_map _ fun _ => rfl⟩
  · refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
    split
    · split
      · exact leaves_bind (leaves_true _) fun y _ => show Notes.made (Book.notes (ite _ _ _)) = _ by split <;> rfl
      · rfl
    · rfl
  have go (u' : Book G ι) (e : u'.notes.made = u.notes.made) :
      Leaves (·.2.notes.made = u.notes.made) (call (Tell.move (F := F) (X := X) (.reply c r held off)) >>= fun y : Seen G =>
      (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × Book G ι)) <$> opens c u') :=
    leaves_bind (leaves_true _) fun _ _ => leaves_bind (opens_made c u') fun _ h => h.trans e
  refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
  repeat' split
  all_goals first
    | exact leaves_map _ fun _ => rfl
    | exact go _ rfl
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => go _ rfl
variable {key : Source → ComKeys G × ι}
theorem close {c : ℝ≥0∞} (h : (x : Tell F ι X) → τ → PMF (x.Reply × τ)) (ring : ∀ s z, h (.ring s) z = .pure (key s, z))
    (hc : ∀ (u : Book G ι) j t s n, j ∉ G.C → u.source D gate t = some s → let s' := Source.fixed (t.kind matches .hand ..)
      Maj.Com.Within c (μ ((honest t.old).head? = some j) t.to.isSome s n ((key s).1 j) ((key s').1 j))
        (ν ((honest t.old).head? = some j) t.to.isSome s n ((key s).1 j) ((key s').1 j)))
    {fin : α × Book G ι → τ → ℝ≥0∞} (hf : ∀ a t, fin a t ≤ 1) (B : Prog (Act (upper F)) Reply α) (u : Book G ι) (t : τ) :
    val h fin (B.serve (layer D name gate nb μ) u) t ≤
      val h fin (B.serve (layer D name gate nb ν) u) t + (nb - u.notes.made.length : ℕ) * c := by
  have rings (s g z) : val (α := ComKeys G × ι) h g (call (Tell.ring s)) z = g (key s) z :=
    (val_call h (.ring s) g z).trans (by rw [ring, avg_pure])
  induction B generalizing u t with
  | ret a => exact le_self_add
  | draw p f ih =>
    refine (val_draw h _ p _ t).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_draw h _ p _ t).symm))
    rw [← avg_const p (_ * c), ← avg_add]
    exact avg_mono _ fun b => ih b u t
  | ask x f ih =>
    refine (val_bind' h _ (layer D name gate nb μ x u) _ t).trans_le
      (le_of_le_of_eq ?_ (congrArg (· + _) (val_bind' h _ (layer D name gate nb ν x u) _ t).symm))
    by_cases hx : ∀ j t, x ≠ .move (.start j t)
    · rw [(layer_other x hx u).1]
      exact val_le_add h (layer_other (μ := μ) x hx u).2 (fun r t hr => (ih r.1 r.2 t).trans_eq (by rw [hr])) t
    obtain ⟨j, a, rfl⟩ : ∃ j t, x = .move (.start j t) := by simpa using hx
    simp only [layer]
    by_cases h0 : j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ ((honest a.old).head? = some j ∧ a.to.isSome) ∧ G.R ≤ u.leads
    · simp only [if_pos h0, val_pure]; exact ih _ u t
    simp only [if_neg h0]
    rcases hs : u.source D gate a with _ | s
    · simp only [val_pure]; exact ih _ u t
    simp only [val_bind]
    refine val_le_add h (leaves_true _) (fun l t _ => val_le_add h (leaves_true _) (fun y t _ => ?_) t) t
    cases y with
    | none => simp only [val_pure]; exact ih _ u t
    | some y =>
      simp only [val_bind, val_sample, val_pure, rings]
      refine (avg_mono _ fun o => ih _ _ t).trans ?_
      simp only [List.length_cons]
      have hn : u.notes.made.length < nb := not_le.1 fun e => h0 (.inr (.inl e))
      rw [avg_add, avg_const, show nb - u.notes.made.length = nb - (u.notes.made.length + 1) + 1 by omega, Nat.cast_succ, add_mul,
        one_mul, add_comm _ c, ← add_assoc]
      exact add_le_add (hc u j a s _ (fun e => h0 (.inl e)) hs _ fun _ => val_le_one _ _ hf _ _) le_rfl
theorem head_gap (hG : G.Ok) (k : Store D G) {u : Book G ι} {j t s} (hj : j ∉ G.C) (hs : u.source D gate t = some s)
    (hh : (honest t.old).head? = some j) (good : Good G s) : ENNReal.ofReal (gap ((k.ring s.slot).1 j)) ≤ k.gap := by
  rcases s with b | ⟨s, n⟩
  · obtain ⟨_ | _ | _⟩ := t <;> simp only [Book.source] at hs
    · split_ifs at hs
      cases hs
      exact lead_le k _ hh
    · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hs
      cases e
    · split_ifs at hs
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hs
      cases e
  · rw [Source.slot, dif_pos (show n < G.R from good)]
    exact seat_le hG k _ hj
theorem start_le (K : Taking F α) {f g : F.I → K.σ → Tab K.V → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i w T, f i w T ≤ g i w T + c) :
    start K f ≤ start K g + c := by
  rw [start, start, ← avg_const (lazyT K.ν K.init fun _ => none) c, ← avg_add]
  exact avg_mono _ fun y => h ..
theorem loosens : Loosens := fun G F α D name K ρ k gate A hG _ _ _ => by
  have e : (3 * ρ.nb * k.1.gap : ℝ≥0∞) = (ρ.nb - 0 : ℕ) * (3 * k.1.gap) := by rw [Nat.sub_zero]; ring
  dsimp only
  rw [e]
  exact ⟨start_le K fun _ _ _ => close (key := fun s => ((k.1.ring s.slot).1, s.slot)) _ (fun _ _ => rfl)
      (fun _ _ _ _ _ hj hs => (within_loose (head_gap hG k.1 hj hs)).1) (fun _ _ => PMF.coe_le_one _ _) _ .empty _,
    start_le K fun _ _ _ => close (key := fun s => ((k.1.ring s.slot).1, s.slot)) _ (fun _ _ => rfl)
      (fun _ _ _ _ _ hj hs => (within_loose (head_gap hG k.1 hj hs)).2) (fun _ _ => PMF.coe_le_one _ _) _ .empty _⟩
end MoulinUnaided.Whole.CrsLayer.Land
