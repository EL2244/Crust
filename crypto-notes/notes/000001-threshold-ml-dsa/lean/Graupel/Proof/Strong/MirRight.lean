import Graupel.Proof.HeadPoly
import Graupel.Proof.LastMessage.MirRight
import Graupel.Proof.LastMessage.SignCore
import Graupel.Proof.LastMessage.SignLabel
import Graupel.Proof.LastMessage.SignLock
import Graupel.Proof.LastMessage.SignSet
import Graupel.Proof.LastMessage.SignTable
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.TwoWholeWideCountShares
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.TwoWholeWideWaitAll
import Graupel.Statement.Strong.Layers
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up
/-! # Graupel: the games below the layer, with the record of picked hashes -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Stays Does Watched Tracks sideOk sideNote onLeft watch waveOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
open Graupel.OneMore (Picked marking)
variable {α : Type}

/-! ## The notes follow the memory below -/
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {R : Two.Up.Held.Rosters S}
  {N : Wide.Links S} {μ : Bytes → Bytes} {s : Watched} {p : Picked} {m m' : Wide.Memory S}
def picking : Wide.Try S → Option Up.Pick | .steered _ _ _ o | .told _ _ _ o => some o | _ => none
def Notes (s : Watched) (p : Picked) (m : Wide.Memory S) : Prop :=
  (∀ n i o, picking (m.tries n i) = some o → p.pick n i = some o.1) ∧ ∀ d ∈ p.sent, d.1 ∈ s.closed
theorem next_sent (x : Wide.Call C S) (r : x.Reply) (h : ∀ d ∈ p.sent, d.1 ∈ s.closed) :
    ∀ d ∈ (p.next s x r).sent, d.1 ∈ (s.next μ x r).closed := by
  have same (e : (p.next s x r).sent = p.sent) : ∀ d ∈ (p.next s x r).sent, d.1 ∈ (s.next μ x r).closed := fun d u => by
    obtain v | ⟨_, _, _, -, v⟩ := s.next_closed μ x r <;> rw [v]
    exacts [h d (e ▸ u), List.mem_append_right _ (h d (e ▸ u))]
  cases x
  case steer => rcases r with _ | _ | _ <;> exact same rfl
  case close n i ls =>
    cases r
    · exact same rfl
    intro d u
    refine (List.mem_append.1 u).elim (fun u => List.mem_append_left _ ?_) fun u => List.mem_append_right _ (h d u)
    obtain ⟨e, he, u⟩ := List.mem_flatMap.1 u
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 u
    exact List.mem_map.2 ⟨e, he, rfl⟩
  all_goals exact same rfl
theorem notes_next {x : Wide.Call C S} {r : x.Reply} (h : Notes s p m) (step : Step R N μ x m r m') :
    Notes (s.next μ x r) (p.next s x r) m' := by
  refine ⟨?_, next_sent x r h.2⟩
  have put {n i y} {q : ℕ → Fin 56 → Option Seed} (off : ∀ n' i', ¬ (n' = n ∧ i' = i) → q n' i' = p.pick n' i')
      (at' : ∀ o, picking y = some o → q n i = some o.1) : ∀ n' i' o, picking ((m.put n i y).tries n' i') = some o → q n' i' = some o.1 :=
    fun n' i' o e => by
      by_cases u : n' = n ∧ i' = i
      · obtain ⟨rfl, rfl⟩ := u; rw [put_same] at e; exact at' o e
      · rw [LastMessage.put_ne y u] at e; exact (off _ _ u).trans (h.1 _ _ _ e)
  cases x with
  | ora z => exact (step : m' = m) ▸ h.1
  | pass y => obtain ⟨e, rfl⟩ := step; exact h.1
  | b1 j U u => obtain ⟨rfl, rfl⟩ | ⟨-, c, rfl, rfl⟩ := step <;> exact h.1
  | b2 n L => obtain rfl | ⟨_, _, _, -, rfl⟩ := step <;> exact h.1
  | b3 n L => obtain rfl | ⟨_, _, _, _, _, -, rfl⟩ := step <;> exact h.1
  | bind n k I => obtain rfl | ⟨_, _, _, _, _, _, -, -, rfl⟩ := step <;> exact h.1
  | b4 n i => obtain rfl | ⟨_, _, _, _, -, -, -, -, rfl⟩ := step; exacts [h.1, put (fun _ _ _ => rfl) nofun]
  | ready n y => obtain ⟨rfl, rfl⟩ | ⟨rfl, _, _, -, rfl⟩ := step <;> exact h.1
  | w1 n I msg =>
    obtain ⟨rfl, rfl⟩ | ⟨j, B, y, -, -, rfl, rfl⟩ := step
    · exact h.1
    intro n' i o e
    refine h.1 n' i o ?_
    by_cases u : n' = n
    · subst u
      simp only [waved, update_self] at e
      split at e
      · split_ifs at e <;> cases e
      · exact e
    · simpa only [waved, update_of_ne u] using e
  | opens n i => obtain rfl | ⟨_, _, _, -, rfl⟩ := step; exacts [h.1, put (fun _ _ _ => rfl) nofun]
  | steer n i y =>
    obtain ⟨rfl, rfl⟩ | ⟨a, W, o, -, rfl, rfl⟩ := step
    · exact h.1
    cases o with
    | none => exact put (fun _ _ _ => rfl) nofun
    | some o =>
      refine put (fun n' i' u => ?_) fun o' e => by cases e; simp only [Picked.next, update_self]
      by_cases v : n' = n
      · subst v; simp only [Picked.next, update_self]; exact update_of_ne (fun e => u ⟨rfl, e⟩) ..
      · simp only [Picked.next, update_of_ne v]
  | tell n i =>
    obtain rfl | ⟨a, W, y, o, e, rfl⟩ := step
    exacts [h.1, put (fun _ _ _ => rfl) fun o' q => by cases q; exact h.1 _ _ _ (by rw [e]; rfl)]
  | close n i ls =>
    obtain ⟨rfl, rfl, -⟩ | ⟨_, _, _, _, _, -, -, u, rfl⟩ := step
    · exact h.1
    · cases r; exacts [(nomatch u), put (fun _ _ _ => rfl) nofun]
end
def Low.marked {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} (G : Low C S) :=
  G.blind.under (marking G.R C) fun e => e.elim
namespace Ground
variable (G : Ground F T N C)
def rightMark := G.low.marked.under (toWide F T N C) G.side
def marking' (y : Below (E := E) T N C) (r : y.Reply) (s : Watched × Picked) : Watched × Picked := (G.noting y r s.1, s.2.next s.1 y r)
def Holds (s : Watched × Picked) (u : G.low.beneath.σ) : Prop := G.Follows s.1 u ∧ Notes s.1 s.2 u.1.2
variable {G}
theorem marked_ask (pk : PK) (y : Below (E := E) T N C) (s : Watched) (p : Picked) (u : G.low.beneath.σ) (Φ) :
    avg (G.low.marked.host y (((pk, s), p), u)) Φ =
      avg (G.low.beneath.host y u) fun r => Φ (r.1, ((pk, s.next (muOf (hashOf G.low.top) pk) y r.1), p.next s y r.1), r.2) :=
  (avg_under ..).trans ((val_map ..).trans ((avg_under G.low.blind (watch G.low.R caps) (fun e => e.elim) y (pk, s) u
    fun r => Φ (r.1, (r.2.1, p.next s y r.1), r.2.2)).symm.trans (watched_ask ..)))
theorem Holds.step {s u} (h : G.Holds s u) (y) : ∀ r ∈ (G.low.beneath.host y u).support, G.Holds (G.marking' y r.1 s) r.2 := by
  intro r m
  refine ⟨h.1.step y r m, ?_⟩
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have d := (answer_step G.low.R G.low.N (hashOf G.low.top) G.pk (T := Up.Held.added u.1.1 (u.1.2.e.getD 0)) h.1.2 y u.1.2).map
    (f := fun r => (r.1, u.1.1, r.2)) (P' := fun r => Step G.low.R G.low.N G.mu y u.1.2 r.1 r.2.2) fun _ a => by exact a.2
  refine notes_next h.2 (Does.support (h := G.low.above) (fun x o r m => ?_) d u.2 v hv)
  rcases x with x | e
  swap; · exact e.elim
  cases x
  case ora z =>
    cases eq_of_avg (ops_ora z · o) r m
    rcases z with (((z | z) | z) | z) | z
    · cases z; exacts [fun _ => rfl, trivial]
    all_goals trivial
  all_goals trivial
theorem marked_ge {P : α → Watched × Picked → Prop} {p : Lower (E := E) T N C α} (X) : ∀ s u,
    Stays (fun _ _ => True) (sideNote G.marking') P p s → G.Holds s u →
    Hop.val (Up.beside G.side G.low.beneath.host) (fun a u => ⨅ s, ⨅ _ : P a s ∧ G.Holds s u, X a (((G.pk, s.1), s.2), u)) p u ≤
      Hop.val (Up.beside G.side G.low.marked.host) X p (((G.pk, s.1), s.2), u) := by
  induction p with
  | ret a => exact fun s u h f => (val_ret ..).trans_le ((iInf₂_le s ⟨h, f⟩).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun s u h f => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s u (h b) f).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    refine fun s u h f => (val_ask ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    rcases x with y | z
    · exact (avg_le_avg fun r m => ih r.1 (G.marking' y r.1 s) r.2 (h _ trivial) (f.step y r m)).trans_eq (marked_ask ..).symm
    · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
      exact ih _ s u (h _ trivial) f
/-- A last message that a move adds to the notes, with the hash of its try. -/
def Sent (H : Holding F T N) (s : Watched × Picked) (d : (Party × Last) × Seed) : Prop := ∃ i run v' t rid v live a e,
  ¬ H.log.Corrupt i ∧ (H.state i).run run = .told t rid v live ∧ (H.state i).Alive rid ∧ (live a).isSome ∧
  s.1.signing ((H.numbers i).batch rid) a = some e ∧ s.2.pick ((H.numbers i).batch rid) a = some d.2 ∧
  d.1 = (e.1, e.2, s.1.seeds ((H.numbers i).batch rid) a, v', a)
theorem stays_both {σ τ Q : Type} {R : Q → Type} {n₁ : (x : Q) → R x → σ → σ} {n₂ : (x : Q) → R x → σ × τ → σ × τ}
    (e : ∀ x r s, (n₂ x r s).1 = n₁ x r s.1) {P : α → σ → Prop} {P' : α → σ × τ → Prop} {p : Prog Q R α} :
    ∀ s, Stays (fun _ _ => True) n₁ P p s.1 → Stays (fun _ _ => True) n₂ P' p s →
      Stays (fun _ _ => True) n₂ (fun a s => P a s.1 ∧ P' a s) p s := by
  induction p with
  | ret a => exact fun _ a b => ⟨a, b⟩
  | draw q k ih => exact fun s a b x => ih x s (a x) (b x)
  | ask x k ih => exact fun s a b r u => ih r _ (e x r s ▸ a r u) (b r u)
theorem thinning_sends (x : Move (scheme F T N)) (H : Holding F T N) (s : Watched × Picked) :
    Stays (fun _ _ => True) (sideNote G.marking') (fun _ s' => ∀ d ∈ s'.2.sent, d ∈ s.2.sent ∨ Sent H s d) (thinning F T N C x H) s := by
  have shut {α : Type} {P : α → Prop} {p : Lower (E := E) T N C α} (h : Makes (onLeft fun y => Open (.inr y)) P p) :=
    h.stays (note := G.marking') (J := fun s' => s'.2.sent = s.2.sent) (fun y r s' c j => by
      refine Eq.trans ?_ j
      cases y
      case close => exact c.elim
      case steer => rcases r with _ | _ | _ <;> rfl
      all_goals rfl) s rfl
  have rel (z) : Makes (onLeft fun y => Open (.inr y)) (fun _ => True) (relay (E := E) T N C z) := by
    cases z <;> exact ⟨trivial, fun _ _ => trivial⟩
  cases x with
  | oracle z => exact .bind ((shut (rel z)).mono fun _ _ u d m => .inl (u.2 ▸ m))
  | corrupt i => exact fun _ => .inl
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [thinning]
    split_ifs with ok
    swap; · exact fun _ => .inl
    cases e : input (H.state i).secrets x with
    | none => exact fun _ => .inl
    | some x' =>
      obtain h | ⟨t, rid, v, live, v', a, rfl, b, h⟩ := thin_closes (F := F) (T := T) (N := N) (C := C) (H.state i) (H.numbers i) run x'
      · refine .bind ((shut (h.via ?_)).mono fun _ _ u d m => .inl (u.2 ▸ m))
        rintro ((z | z | ⟨j, z⟩) | y) c
        · exact rel z
        · trivial
        · show Makes _ _ (if _ then _ else _); split_ifs; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
        · exact ⟨c, fun _ _ => trivial⟩
      let n := (H.numbers i).batch rid
      refine .bind (((h.via (c' := onLeft fun y => ∃ a, (live a).isSome ∧ y = .close n a v') ?_).stays (note := G.marking')
        (J := fun s' => s'.1.signing = s.1.signing ∧ s'.1.seeds = s.1.seeds ∧ s'.2.pick = s.2.pick ∧
          ∀ d ∈ s'.2.sent, d ∈ s.2.sent ∨ Sent H s d) ?_ s ⟨rfl, rfl, rfl, fun _ => .inl⟩).mono fun _ _ u => u.2.2.2.2)
      · rintro _ ⟨a, c, rfl⟩; exact ⟨⟨a, c, rfl⟩, fun _ _ => trivial⟩
      · rintro _ r s' ⟨k, c, rfl⟩ j
        cases r
        · exact j
        refine ⟨j.1, j.2.1, j.2.2.1, fun d m => (List.mem_append.1 m).elim (fun m => .inr ?_) (j.2.2.2 d)⟩
        obtain ⟨e, he, m⟩ := List.mem_flatMap.1 m
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 m
        exact ⟨i, run, v', t, rid, v, live, k, e, ok.1, a, b, c, j.1 ▸ Option.mem_toList.1 he, j.2.2.1 ▸ Option.mem_toList.1 hz,
          by rw [j.2.1]⟩
end Ground
end Graupel.Mirror
