import Graupel.Proof.Resharing.TopSign
open Common.Hop
/-! # Graupel across resharing: each move of the adversary keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
namespace Tables
variable {g : Tables F C} {κ : Proof.Up.Keys engine} {k : Setting L kem} {f : Flags L} {a : Players F} {v : Vault L kem.CT}
  {H : Holding F} {d : Deep E C} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)} {P : Past L}
theorem Ties.mono {core l u B B' n n'} (h : g.Ties κ f P core l v u d site w B n) (b : ∀ s r, B s r → B' s r) (le : n ≤ n') :
    g.Ties κ f P core l v u d site w B' n' :=
  ⟨{ h.book with begun := fun s r x e => (h.book.begun s r x e).imp (b s r) id }, h.global, h.short, h.members,
    { h.handed with next := h.handed.next.trans le }, h.alive⟩
/-- Each step of an honest machine. -/
theorem step_le (hands : Hands) (fits : Fits C) (h : g.Rel κ k.2 a v H d site w P) (going : ¬ Lost a.log) {s r} {x : In L kem}
    (ok : Allowed F a.log s r x) {X Y} (dead : ∀ y l' v', ¬ Both F l' → X y (l', v') = 0) (next : g.Next κ k.2 a H s r x X Y) :
    Hop.val (g.leftAsk κ k s) X ((a.core s).step r x) (a.trace, v) ≤
      Hop.val (g.rightAsk κ k s) Y (steer F C k.2 ((a.core s).veil k.2) (v.ring s) H.ghost r x) (v, g.up κ d w) := by
  have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
  have low : w.mem.next ≤ blocks (a.log.add (.step s r x (Sum.inr Reply.refused) [])) := h.next.trans (blocks_le ..)
  by_cases sign : ∃ y, action (a.core s) x = some (.sign y)
  · obtain ⟨y, e⟩ := sign
    cases held : (a.core s).held with
    | some st => exact sign_le fits h ok e held dead next
    | none =>
      have e' : action ((a.core s).veil k.2) x = some (.sign y) := e
      have held' : ((a.core s).veil k.2).held = none := by simp only [Core.veil, held, Option.map_none]
      have right : steer F C k.2 ((a.core s).veil k.2) (v.ring s) H.ghost r x = pure (.inr .refused, (a.core s).veil k.2, H.ghost) := by
        unfold steer
        split_ifs <;> simp only [Core.step, slim, e', held', Option.elim]
        rfl
      rw [right]
      simp only [Core.step, e, held, Option.elim]
      refine ((val_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
      have calm : k.2.after C (a.core s) r x (.inr .refused, a.core s) = k.2 :=
        after_calm (y := (.inr .refused, a.core s)) nofun nofun nofun k.2
      have := next (.inr .refused, a.core s) a.trace v H.ghost d site w P (h.after ok
        ⟨fun _ _ => rfl, fun _ => .inl, nofun, h.signs s⟩ ⟨rfl, rfl, fun _ _ => rfl, .inl, nofun, rfl⟩ rfl (by rw [calm]; exact fun _ _ => rfl) nofun nofun rfl low (by
          dsimp only
          rw [update_eq_self, calm]
          exact h.ties.mono (fun _ _ => began_add _ _ _ _ _ _) ((Nat.le_add_right ..).trans (requests_add ..).ge)) fun e m =>
        (h.logged e m).later _ (List.Subset.refl _) rfl fun _ _ _ => rfl)
      rwa [calm] at this
  let w₀ := a.log.add (.step s r x (Sum.inr Reply.refused) [])
  refine (g.val_paths κ k s hs _ _ _ _ h.ties.book.hid ((paths_leaves (step_stepped _ r x (h.signs s)) _).and
    (paths_leaves (Out.step_kept _ r x) _))).trans ?_
  refine hands E L kem F C g κ k s r x P a.core a.trace v H.ghost d site w _ (Began w₀) _ (requests w₀) fits h.ties hs
    (h.lined.safe h.facts h.ties.alive going) (fun y e => sign ⟨y, e⟩) (fun _ _ => began_add _ _ _ _ _ _) ?_ (requests_add ..).ge
    ok.2.1.2.2 _ Y (fun y l' v' n => by rw [dead y l' v' n, ite_self]) ?_
  · rintro p new aux rfl
    exact ⟨fun ⟨_, _, _, z⟩ => ok.2.2 rfl _ z, _, _, _, _, _, List.mem_cons_self⟩
  rintro y l' v' ⟨o, c, u⟩ d' ⟨out, veil, right, stores, sub, same, others, P', site', ties, rest⟩
  obtain rfl : o = y.1 := out
  obtain rfl : c = _ := veil
  have sites : ∀ h t, .task h t ∈ a.trace.base → site' h = site h := by
    repeat' first | exact rest | obtain ⟨-, rest⟩ := rest
  split_ifs with step
  swap; · exact zero_le
  exact next y l' v' u d' site' w P' (h.after ok step.1 step.2 rfl others (fun _ _ _ e => by rw [e] at right; cases right) stores same low
    (ties.mono (fun _ _ ⟨p, q, z, m⟩ => ⟨p, q, z, started_add _ _ _ _ _ _ _ _ _ _ _ m⟩)
      ((requests_add ..).trans (requests_add ..).symm).le) fun e m => (h.logged e m).later _ sub same sites)

theorem right_step {k : Lasting L kem} (s r x Φ t) : avg ((g.rightGame κ).host (.step s r x) ((k, H), t)) Φ =
    if Allowed F H.log s r x then Hop.val (g.rightAsk κ (k, H.flags) s) (fun (y : Slim E L kem) u =>
      Φ (some (y.1, notes H.log.pub.1.pk y.1), (k, ⟨H.log.add (.step s r x y.1 (notes H.log.pub.1.pk y.1)), update H.core s y.2.1,
        y.2.2, u.1, H.flags.after C (H.core s) r x (y.1, y.2.1)⟩), u.2))
      (steer F C H.flags (H.core s) (H.vault.ring s) H.ghost r x) (H.vault, t) else Φ (none, (k, H), t) := by
  refine (avg_under ..).trans ?_
  split_ifs with ok
  · exact (congrArg (Hop.val _ _ · _) (if_pos ok)).trans ((val_map ..).trans (g.right_val κ (k, H.flags) ..))
  · exact (congrArg (Hop.val _ _ · _) (if_neg ok)).trans (val_pure _ _ (none, k, H) _)
/-- The game is lost: hashes collided, a nonce came twice, or the key is no longer protected. -/
def Over (C : Finset (Seat L)) (a : Players F) : Prop := ¬ Both F a.trace ∨ Lost a.log ∧ Out.Tidy C a
theorem val_none {Q σ α : Type} {R : Q → Type} {M : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {G : α → Prop} {X}
    (h : Leaves G p) (none : ∀ y t, G y → X y t = 0) (t) : Hop.val M X p t = 0 := by
  induction p generalizing t with
  | ret y => exact (val_ret ..).trans (none y t h)
  | draw q f ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b (h b) t)).trans (avg_const ..))
  | ask x f ih => exact (val_ask ..).trans ((congrArg _ (funext fun r : R x × σ => ih r.1 (h r.1) r.2)).trans (avg_const ..))
/-- A lost state stays lost. -/
theorem move_dead (u : Over C a) (x : Move (scheme F)) (Φ) (dead : ∀ r (a' : Players F) u, Over C a' → Φ (r, a', u) = 0) :
    avg ((g.leftGame moment κ).host x (a, (k.1, v), k.2)) Φ = 0 := by
  cases x with
  | oracle z => exact (left_oracle ..).trans (dead _ _ _ u)
  | corrupt i => exact (left_corrupt ..).trans (dead _ _ _ u)
  | ideal _ x => exact x.elim
  | step s r x =>
    rw [left_step]
    split_ifs with ok
    · rcases u with u | u
      · exact g.val_dead κ k s (fun _ _ _ b => dead _ _ _ (.inl b)) _ _ u
      · exact val_none (Out.step_kept _ r x) (fun _ _ kept => dead _ _ _
          (.inr ⟨u.1.add .., u.2.after ok kept _⟩)) _
    · exact dead _ _ _ u
/-- A move keeps the relation, unless the game is lost. -/
theorem move_le (hands : Hands) (fits : Fits C) (h : g.Rel κ k.2 a v H d site w P) (x : Move (scheme F)) (Φ Φ')
    (dead : ∀ r (a' : Players F) u, Over C a' → Φ (r, a', u) = 0)
    (next : ∀ r f' a' v' H' d' site' w' P', g.Rel κ f' a' v' H' d' site' w' P' →
      Φ (r, a', (k.1, v'), f') ≤ Φ' (r, (k.1, H'), g.up κ d' w')) :
    avg ((g.leftGame moment κ).host x (a, (k.1, v), k.2)) Φ ≤ avg ((g.rightGame κ).host x ((k.1, H), g.up κ d w)) Φ' := by
  by_cases going : Lost a.log
  · exact (move_dead (.inr ⟨going, h.tidy⟩) x Φ dead).trans_le zero_le
  cases x with
  | oracle z =>
    refine (left_oracle ..).trans_le (le_of_le_of_eq ?_ (avg_under ..).symm)
    refine (next _ _ _ _ _ _ _ _ _ h).trans_eq (Eq.symm ?_)
    exact (val_map _ _ (relay C z) (·, k.1, H) _).trans (g.val_relay κ κ ..)
  | corrupt i =>
    refine (left_corrupt ..).trans_le (le_of_le_of_eq ?_ (avg_under ..).symm)
    exact (next _ _ _ _ _ _ _ _ _ h).trans_eq (Eq.symm (val_pure (g.rightHost κ) _ (none, k.1, H) _))
  | ideal _ x => exact x.elim
  | step s r x =>
    rw [left_step, right_step]
    by_cases ok : Allowed F a.log s r x
    swap
    · rw [if_neg ok, if_neg (h.log ▸ ok)]; exact next _ _ _ _ _ _ _ _ _ h
    have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
    rw [if_pos ok, if_pos (h.log ▸ ok), h.core s hs, h.vault, h.flags]
    refine step_le hands fits h going ok (fun _ _ _ u => dead _ _ _ (.inl u)) fun y l' v' u d' site' w' P' rel => ?_
    have := next (some (y.1, notes a.log.pub.1.pk y.1)) _ _ _ _ _ _ _ _ rel
    dsimp only
    erw [after_veil]
    rw [h.log] at this ⊢
    exact this
end Tables
end Graupel.Reshare.Mirror
