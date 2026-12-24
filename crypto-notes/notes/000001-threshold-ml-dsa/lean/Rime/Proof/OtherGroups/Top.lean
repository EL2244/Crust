import Rime.Proof.Bound.Base
import Rime.Proof.Game.Empty
import Rime.Proof.Game.MassMark
import Rime.Proof.Game.MassWork
import Rime.Proof.Game.RareOf
import Rime.Proof.Game.Relay
import Rime.Proof.OtherGroups.Same
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {α β : Type} {n m : ℕ}

theorem side_spent (t : Side ρ W) (j y) : Spent (5 * Share.work ρ) (t.request j y) := by
  unfold Side.request
  split
  exacts [Spent.map (spent_held _ (spent_session ..)), trivial]
theorem host_calls (hρ : ρ ∈ allowed) (x : Tests) (y : Ask ρ W) (s) (hy : ¬ y.isLeft) :
    Law.Calls (fun _ => true) (host x y s) (work (setting ρ W) (Share.work ρ)) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨j, y⟩
  · exact absurd rfl hy
  · exact Law.calls_map.2 ((work_holds ρ hρ W).2.1 x y s.1)
  · simp only [host]
    refine calls_ite (Law.calls_map.2 (Law.calls_mono (cost_recover ..) ?_)) trivial
    unfold work; nlinarith [Nat.zero_le (setting ρ W).width]
  · exact Law.calls_map.2 (Law.calls_mono (side_spent ..) (Nat.le_add_left ..))
theorem rare_le (hρ : ρ ∈ allowed) (e k least weak) (A : Player W) {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (c : Sends Sum.isLeft A N) :
    (game ⟨false, e⟩ k least weak).chance A ≤ (game ⟨true, e⟩ k least weak).chance A + zero W v N := by
  have : ∀ z, Countable ((typed (signer ρ W)).V z) := countable
  obtain ⟨watch, rare, mk⟩ := (marked ρ hρ W).1
  have w := work_holds ρ hρ W
  have few {γ : Type} {p : X (signer ρ W) γ} {n} (h : Law.Calls (fun _ => true) p n) : Law.Calls watch p n :=
    self p ▸ Rarely.read_few mk h
  refine (Rarely.until_le watch rare (o := Sum.isLeft) _ (fun y s h => ?_) (fun y s h => ?_) _ _ A).trans (add_le_add le_rfl
    (Rarely.seldom (by positivity) mk.mass (fun y h => ?_) (few (Law.calls_map.2 w.1)) (fun y s h => few (host_calls hρ _ y s h))
      (fun a s => few (w.2.2 ..)) b c))
  · rcases y with z | y
    exacts [rfl, nomatch h]
  · rcases y with z | y | y
    · exact (h rfl).elim
    · refine Until.bind ?_ fun _ => Until.refl _
      have := Until.via (fun z => (mk.link z).imp_right fun ⟨y, u, a, c, d⟩ => ⟨y, u, a, fun r z => (⟨c, d r z⟩ : _ ∧ _)⟩)
        (Rarely.alike ρ W e y s.1)
      rwa [self, self] at this
    · cases y <;> exact Until.refl _
  · rcases y with z | y
    exacts [⟨z, id, fun _ => rfl⟩, nomatch h]
theorem le_strict (hρ : ρ ∈ allowed) {x : Tests} (ok : x.Ok ρ) (k weak) (A : Player W) {v : Gains} {N} (b : v.Bounds Sum.isLeft A)
    (c : Sends Sum.isLeft A N) : (game x k False weak).chance A ≤ zero W v N + (game ⟨true, true⟩ k False weak).chance A := by
  obtain ⟨r, e⟩ := x
  have a : (game ⟨r, e⟩ k False weak).chance A ≤ (game ⟨true, e⟩ k False weak).chance A + zero W v N := by
    cases r
    exacts [rare_le hρ e k _ weak A b c, le_add_of_nonneg_right (le_max_left _ _)]
  have d : host (W := W) ⟨true, e⟩ = host ⟨true, true⟩ := by
    cases e
    · funext y s
      rcases y with z | y | y
      · rfl
      · simp only [host, empty ρ hρ (ok.resolve_left (by simp)) W true]
      · cases y <;> rfl
    · rfl
  rwa [game, game, d, add_comm] at a

section
variable {c : Call (signer ρ W) → Bool}
theorem own_calls {p : X (signer ρ W) β} {a : ℕ} (h : Law.Calls (fun _ => true) p n) (ha : ∀ z, (c (.ora z)).toNat ≤ a) :
    Law.Calls (onBelow c) (own p) (a * n) := calls_via h fun z => calls_call _ (by simpa using ha z)
theorem mac_calls {a : ℕ} (ha : ∀ j x, (c (.away j x)).toNat ≤ a) (j p V pub i secret) (l : List Key) :
    Law.Calls (onBelow c) (macOf (W := W) j p V pub i secret l) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    refine calls_le (calls_call _ (ha ..)) (fun o => ?_) (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])
    cases o
    exacts [ih, trivial]
theorem opened_calls {a d : ℕ} (ha : ∀ z, (c (.ora z)).toNat ≤ a) (hd : ∀ j x, (c (.away j x)).toNat ≤ d) (l j p i r) :
    Law.Calls (onBelow c) (opened (W := W) l j p i r).run (a * (132 * (setting ρ W).width + 8) + (l.length + 1) * d) := by
  refine Law.calls_mono (calls_optionBind (own_calls (cost_check p r) ha) fun _ => calls_optionBind (own_calls (cost_H _) ha) fun _ =>
    calls_optionBind (calls_call _ (hd ..)) fun _ => calls_optionBind (mac_calls hd ..) fun _ =>
      calls_ite (calls_optionBind (m := 0) (own_calls (cost_load ..) ha) fun _ => trivial) trivial) (le_of_eq ?_)
  ring
theorem passed_calls {p : Below ρ W (Ora.Ans (T := signer ρ W)) β} {c' : Ora (signer ρ W) ⊕ Send ρ W → Bool}
    (e : ∀ z, c (.ora z) = c' (.inl z)) (e' : ∀ y : Send ρ W, c y.call = c' (.inr y)) (h : Law.Calls (onBelow c') p n) :
    Law.Calls (onBelow c) (passed p) n :=
  (one_mul n) ▸ calls_via (k := 1) h fun
    | .inl (.inl z) => calls_call _ (by simp [e]) | .inl (.inr y) => calls_call _ (by simp [e']) | .inr e => e.elim
end
theorem call_ora (y : Send ρ W) : y.call.isOra = false := by cases y <;> rfl
theorem home_own (l) (y : Ask ρ W) (u) (hy : ¬ y.isLeft) :
    Law.Calls (onBelow Call.isOra) ((home W l).host y u) (work (setting ρ W) (Share.work ρ)) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨j, y⟩
  · exact absurd rfl hy
  · exact Law.calls_map.2 (Law.calls_mono (passed_calls (fun _ => rfl) call_ora (Small.down_quiet y _)) (Nat.zero_le _))
  · refine calls_ite (Law.calls_map.2 (Law.calls_mono (opened_calls (a := 1) (d := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) ..) ?_)) trivial
    unfold work; nlinarith [Nat.zero_le (setting ρ W).width]
  · exact Law.calls_map.2 (Law.calls_mono (own_calls (a := 1) (side_spent ..) fun _ => le_rfl) (by unfold work; omega))
theorem home_sends (l) (y : Ask ρ W) (u) :
    Law.Calls (onBelow (!Call.isOra ·)) ((home W l).host y u) ((l.length + 2) * (!y.isLeft).toNat) := by
  rcases y with z | y | ⟨j, p, i, r⟩ | ⟨j, y⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (Law.calls_mono (passed_calls (c' := (!·.isLeft)) (fun _ => rfl) (fun y => by rw [call_ora]; rfl)
      (Small.relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y _)) (by simp))
  · exact calls_ite (Law.calls_map.2 (Law.calls_mono (opened_calls (a := 0) (d := 1) (fun _ => le_rfl) (fun _ _ => le_rfl) ..)
      (by simp))) trivial
  · exact Law.calls_map.2 (Law.calls_mono (own_calls (a := 0) (side_spent ..) fun _ => le_rfl) (by simp))
theorem home_passes (l) {A : Player W} {v : Gains} {N} (b : v.Bounds Sum.isLeft A) (c : Sends Sum.isLeft A N) :
    (v.under id (calls (setting ρ W) (Share.work ρ) N)).Bounds Call.isOra ((home W l).run A) ∧
      Sends Call.isOra ((home W l).run A) ((l.length + 2) * N) := by
  refine ⟨(tools.passes _ _ _ _ _ _ _ _ (home W l) Sum.isLeft Call.isOra id ?_).1 ⟨⟨fun _ => none, none, .first, .empty⟩⟩ A v _
    ((tools.owns _ _ _ _ _ _ _ _ (home W l) _ _ A N c).1 (fun _ => True) _ ⟨fun _ => trivial,
      fun y u hy _ => spends_of (home_own l y u hy) (leaves_true _), fun _ _ _ => trivial⟩) b,
    Small.calls_run (home W l) _ _ _ (fun _ => trivial) (home_sends l) (fun _ _ => trivial) c⟩
  rintro (z | y) u h
  exacts [⟨.ask (.inl (.ora z)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, nomatch h]

theorem bound' : Bound := fun ρ hρ W C' ld y f oy x k weak v N l A ok un ret b c => by
  have p := home_passes l b.2 c
  exact (le_strict hρ ok k weak A b.2 c).trans (add_le_add le_rfl ((same ρ hρ W k weak l A f.sound ret un).trans
    ((Bound.claims.1.2 ρ hρ W C' ld y f oy _ _ _ (pos_under b.1 _ _) p.1 p.2).1 _)))
theorem claims : Claims := by
  refine ⟨covers, same, bound', fun ρ hρ W C' ld y f oy x k weak v N l A ok un ret b => ?_,
    fun ρ hρ W C' ld y f oy x k weak v N l A ok un ret b => ?_⟩ <;> refine bound' ρ hρ W C' ld y f oy x k weak v N l A ok un ret ?_
  · obtain ⟨q, rfl, c⟩ := b; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩
  · obtain ⟨F, q, d, h, rfl, rfl, c⟩ := b; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩
end Rime.Model.OtherGroups
