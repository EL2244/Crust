import MoulinUnaided.Proof.Whole.Flat.Count
import MoulinUnaided.Proof.Whole.Flat.KeyEven
import MoulinUnaided.Proof.Whole.Flat.KeyPairPlan
open Common.Hop Moulin.Engine.Toss MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines.Key MoulinUnaided.Whole.Marking
noncomputable section
namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
open MoulinUnaided.Whole.CrsLayer (watch Clear)
open Common (Nothing onBelow)
open MoulinUnaided.Whole.Marking (Marks Only)
open MoulinUnaided.Whole.Lines.Key (Plain pattern)
open Moulin.Proof.Box (X)
variable {G : Setup} (l : Places)

theorem few_route (idle : Party G × Moulin.Engine.Task (eng G)) (x z : Fin 128) {y : Ask G} (h : ora G y = false) (m : Marks G) :
    Few (route l idle x z y m) 2 := by
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | p
  case move.start => exact .ite ((few_send _ rfl).bind fun o => .ite ((few_send _ rfl).map _) (.pure ..)) (.pure ..)
  all_goals exact Lines.few_route l idle x h m
theorem watch_steps (z) (d : Ask G ⊕ Empty → Bool) (k : ℕ) (up : ∀ q, ¬ ora G q → (d (.inl q)).toNat ≤ k) :
    (watch (ProtocolLayer.face G) z).Steps (ora G) d (fun _ => True) (2 * k) := by
  refine ⟨fun _ => trivial, fun y s hy _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩
  have one (q) (h : ¬ ora G q) : Law.Calls d (call (Sum.inl q) : Prog _ (Two (Committees.OneWorld.Reply G) Nothing) _) k := calls_call _ (up q h)
  rw [two_mul]
  rcases y with (_ | _ | _ | _ | _ | _ | _) | p
  case move.pass => exact Moulin.Engine.Toss.calls_bind (one _ nofun) fun _ => Moulin.Engine.Toss.calls_map _ (one _ nofun)
  case move.reply => exact Moulin.Engine.Toss.calls_bind (one _ nofun) fun _ => Moulin.Engine.Toss.calls_map _ (one _ nofun)
  all_goals exact Moulin.Engine.Toss.calls_mono (Moulin.Engine.Toss.calls_map _ (one _ hy)) (Nat.le_add_left ..)
theorem passing : Passing := fun G l nb last idle x i => by
  have steps (d : Ask G ⊕ Empty → Bool) (k j : ℕ) (up : ∀ q, ¬ ora G q → (d (.inl q)).toNat ≤ k) (le : j * 2048 ≤ k)
      (hj : ∀ z, Law.Calls (fun y => d (.inl y)) (ask l nb last z) j) :
      (apart l nb last idle x i).Steps (ora G) d (fun _ => True) (2 * k) := by
    refine ⟨fun _ => trivial, fun y s hy _ => Law.calls_iff.1 (Moulin.Engine.Toss.calls_map _ ?_), fun _ _ _ => trivial⟩
    have h := few_route l idle x i (Bool.eq_false_iff.2 hy) s.1
    refine Lines.serve_calls (o := fun y : Bool × Ask G => ora G y.2) (fun q t hq => ?_) h.1 h.2
    obtain ⟨_ | _, q⟩ := q
    · refine Law.calls_mono (calls_via (k := j) (flat_calls l nb last false q t hq) fun y => ?_) le
      rcases y with e | z
      exacts [e.elim, Law.calls_mono (up_calls (hj z)) (Nat.mul_one j).ge]
    · exact Moulin.Engine.Toss.calls_map _ (calls_call _ (up q hq))
  refine ⟨⟨⟨fun _ y => call (Sum.inl y), fun s y hy => ?_, fun t y k hy => ⟨hy, le_rfl, fun _ => trivial⟩⟩,
    steps _ 2048 1 (fun q hq => show (ora G q).toNat ≤ 2048 by simp [hq]) le_rfl fun z => (ask_calls l nb last z).1,
    steps _ 1 0 (fun q _ => Bool.toNat_le _) (by simp) fun z => (ask_calls l nb last z).2⟩,
    ⟨fun _ y => call (Sum.inl y), fun s y hy => ?_, fun t y k hy => ⟨hy, le_rfl, fun _ => trivial⟩⟩,
    watch_steps i _ 0 fun q hq => show (ora G q).toNat ≤ 0 by simp [hq], watch_steps i _ 1 fun q _ => Bool.toNat_le _⟩
  · rcases y with ((⟨⟨y, j⟩ | _ | _⟩ | b) | _ | _ | _ | _ | _ | _) | p <;> try cases hy
    · cases y <;> try cases hy
      rfl
    all_goals rfl
  · rcases y with (_ | _ | _ | _ | _ | _ | _) | p <;> first | rfl | cases hy

section
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P P₂ : Q → Prop} {P' : Q' → Prop}
theorem only_mono {p : Prog Q R β} (h : Only P p) (f : ∀ x, P x → P₂ x) : Only P₂ p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨f x h.1, fun r => ih r (h.2 r)⟩
theorem only_true (p : Prog Q R β) : Only (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_serve {p : Prog Q R β} (h : Only P p) {S : (x : Q) → σ → Prog Q' R' (R x × σ)} (hS : ∀ x s, P x → Only P' (S x s)) (s) :
    Only P' (p.serve S s) := by
  induction p generalizing s with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (hS x s h.1).bind fun r => ih r.1 (h.2 r.1) r.2
theorem only_via {f : (x : Q) → Prog Q' R' (R x)} (hf : ∀ x, Only P' (f x)) (p : Prog Q R β) : Only P' (p.via f) := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact ih
  | ask x k ih =>
    rw [show Prog.ask x k = call x >>= k from rfl, Hop.via_bind, show (call x).via f = f x from bind_pure (f x)]
    exact (hf x).bind ih
theorem only_aside {p : Prog (Q ⊕ Empty) (Two R Nothing) β} (h : Only (Sum.elim P fun _ => True) p) (ν) : Only P (aside ν p) := by
  unfold aside
  generalize (fun _ => none : Tab Nothing) = T
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | e
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, e.elim]
end
theorem plain_send (s : Bool) {y : Ask G} (h : Key.Plain y) : Only (fun q => Key.Plain q.2) (send s y) := ⟨h, fun _ => trivial⟩
theorem plain_view (s : Bool) : Only (fun q => Key.Plain q.2) (view (G := G) s) := (plain_send s (by rintro _ _ ⟨⟩)).map _
theorem plain_after (m : Marks G) (s r relay y h) : Only (fun q => Key.Plain q.2) (after m s r relay (up y h)) :=
  (plain_send s (by rintro _ _ ⟨⟩)).bind fun _ => (plain_view s).bind fun _ => trivial
theorem plain_route (idle x) {y : Ask G} (hy : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) :
    Only (fun q => Key.Plain q.2) (Lines.route l idle x y m) := by
  rcases y with ((((⟨y, h⟩ | _ | _) | _) | ⟨j, t⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y <;> first | exact h.elim | exact (plain_send _ (by rintro _ _ ⟨⟩)).map _ | exact plain_after .. | skip
    · rw [Spot.route_net]; split_ifs; exacts [trivial, (plain_after ..).map _]
    · exact (plain_view _).bind fun _ => (plain_view _).bind fun _ => trivial
  case move.start => exact (hy _ _ rfl).elim
  case move.pass =>
    show Only _ (Option.elim _ _ _)
    cases m.runs[c]? with
    | none => trivial
    | some y => simp only [Option.elim]; split_ifs; exacts [trivial, (plain_send _ (by rintro _ _ ⟨⟩)).map _]
  case move.look => exact (plain_send _ (by rintro _ _ ⟨⟩)).bind fun _ => (plain_send _ (by rintro _ _ ⟨⟩)).bind fun _ => trivial
  all_goals exact (plain_send _ (by rintro _ _ ⟨⟩)).map _
def Free (z : Fin 128) (y : Ask G) : Prop := ∀ j n, y = .move (.start j ⟨.make n⟩) → (honest ((eng G).on n)).head? = some j →
  z.castLE (by decide) ∉ pattern (eng G) n
theorem free_route (ok : G.Ok) {idle : Party G × Moulin.Engine.Task (eng G)} {x} (hi : Idle x idle) (z) (y : Ask G) (m : Marks G) :
    Only (fun q => q.1 = true → Free z q.2) (route l idle x z y m) := by
  have other (hy : ∀ j t, y ≠ .move (.start j t)) : Only (fun q => q.1 = true → Free z q.2) (Lines.route l idle x y m) :=
    only_mono (plain_route l idle x hy m) fun q h _ j n e => (h j n e).elim
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | p
  case move.start =>
    simp only [route]
    split_ifs
    swap
    · trivial
    refine Only.bind ⟨fun s j' n e h => ?_, fun _ => trivial⟩ fun o => ?_
    · obtain ⟨ρ | _ | _⟩ := t <;> cases e
      obtain ⟨a, rfl | b⟩ : Takes G x z n := of_decide_eq_true s
      · intro c
        obtain ⟨i, hi, e⟩ := mem_image.1 c
        have := (Spot.covered_old ok ((mem_sort _).1 (List.mem_of_mem_head? (Option.mem_def.2 h))) a).1 i hi
        exact (mem_erase.1 this).1 e
      · exact b
    · split_ifs
      · refine Only.map _ ⟨fun _ j' n e h => ?_, fun _ => trivial⟩
        obtain ⟨i, ⟨k⟩⟩ := idle
        obtain ⟨-, ρ, rfl, -, -, b⟩ := hi
        cases e; exact (b h).elim
      · trivial
  all_goals exact other nofun
theorem cleared : Cleared := fun G l nb last idle x z B ok hi => by
  suffices h : ∀ y s, True → Only (Sum.elim (Free z) fun _ => True) ((apart l nb last idle x z).host y s) by
    refine only_aside (P := Free z) ?_ _
    exact Only.bind trivial fun y => Only.bind (only_serve (only_true (B y.1)) h y.2) fun _ => trivial
  refine fun y s _ => Only.map _ (only_serve (free_route l ok hi z y s.1) (fun q t h => ?_) _)
  obtain ⟨_ | _, q⟩ := q
  · refine only_via (fun | .inl e => e.elim | .inr w => ?_) _
    rcases w with w | p | b
    · exact ⟨nofun, fun | (none, _) => fun _ => trivial | (some _, _) => trivial⟩
    · exact ⟨nofun, fun _ => trivial⟩
    · exact ⟨nofun, fun | (none, _) => fun _ => trivial | (some _, _) => trivial⟩
  · exact ⟨h rfl, fun _ => trivial⟩
end MoulinUnaided.Whole.Lines.KeyPairs
