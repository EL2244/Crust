import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Moved
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.StoresTied
/-! # The layer hides the secrets of h: an order in round 31 keeps the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View honest)
open Graupel.Keygen.Whole.Mirror (bind_same)
open Graupel.Keygen.Links (Tools Seat Order Part Peer among)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Keygen.Links.Trim (Near Calm)
open MoulinUnaided (shareBits)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {e : Spare} {P P' : Stand} {C : Finset Party} {a : Seat Λ}

/-! ## The last step of a party -/
variable (N) in
def cutTo (r : Party → Digest) (j : Party) : Digest := if j.val < N then r j else 0
variable (N) in
/-- The state after the openings r. -/
def last (a : Seat Λ) (r : Party → Digest) (s : Party → Point) : Seat Λ := { a.after (.openings (cutTo N r)) s a.view with round := 32 }
theorem step_ignored (r : a.round = 31) {o : Order Λ} (no : ∀ x s t, o ≠ .reply (.openings x) s t) : a.step T N loads o = pure (none, none, a) := by
  rcases o with _ | ⟨p, s, t⟩
  · exact if_pos (by omega)
  · refine step_none s t ?_
    rw [r]
    cases p <;> first | rfl | exact absurd rfl (no _ _ _)
variable (e C h N) in
/-- The calls of the last step: the tests, the keys with fallen peers and the tags. -/
def core (P : Stand) (a : Seat Λ) (r : Party → Digest) (s : Party → Point) (t : Party → Key) (w : Vault Λ) :
    Base Λ (Option ((Party → Key) × (Party → Key)) × Vault Λ) :=
  (a.hear N t (.openings (cutTo N r))).serve (guarded N h call C e P) w >>= fun u => if ¬ u.1 then pure (none, u.2) else
    (among (Peer N a.me) fun j => look e C u.2 a.me j a.hist.1) >>= fun f => (fun y => (some (f, y.1), y.2)) <$>
      ((last N a r s).tagsTo N (.stored (last N a r s).group)).serve (guarded N h call C e P) u.2
variable (T N C) in
/-- The result of the last step. -/
def outcome (P : Stand) (a : Seat Λ) (r : Party → Digest) (s : Party → Point)
    (u : Option ((Party → Key) × (Party → Key)) × Vault Λ) : Result Λ × Vault Λ :=
  (u.1.elim (none, none, { a with round := 0 }) fun y => (some { tags := y.2 }, some ⟨a.me, T, N, a.view.table, (last N a r s).group,
    coefficientElement fun k => a.view.opened (.ok k) + a.points.1 k,
    update (fun j => if Peer N a.me j then pick P C a.me j (y.1 j) else 0) a.me (P.keys (a.me, a.me))⟩, last N a r s), u.2)
theorem serve_last (m : a.round = 31) (r s t) (w : Vault Λ) :
    ((a.step T N loads (.reply (.openings r) s t)).serve (guarded N h call C e P) w : Base Λ _) =
      outcome T N C P a r s <$> core N h e C P a r s t w := by
  rw [step_some (next := pure a.view) s t (by rw [m]; rfl), core, serve_seq, _root_.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [serve_ite, apply_ite (_ <$> ·)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [if_neg (by omega), pure_bind, via_pure, pure_bind, Keygen.Links.Counts.finish, if_neg (by rw [m]; exact not_not.2 trivial), if_pos m,
    serve_map, Seat.store, serve_seq]
  erw [serve_stored]
  simp only [bind_map_left, _root_.map_bind, serve_seq, serve_pure, Functor.map_map, map_pure]
  refine congrArg _ (funext fun f => ?_)
  exact (pure_bind ..).trans (bind_pure_comp ..)
theorem core_veil (j x y r s t) (w : Vault Λ) : core N h e C P' (veil h j a x) r s t (regive y w) =
    (fun u => (u.1, regive y u.2)) <$> core N h e C P a r s t w := by
  have tags (x) : (last N (veil h j a x) r s).tagsTo N (.stored (last N (veil h j a x) r s).group) =
      (last N a r s).tagsTo N (.stored (last N a r s).group) := by unfold veil; split_ifs <;> rfl
  rw [core, core, veil_hear, serve_neutral (P := P) (calm_hear a (fun _ _ _ _ _ => trivial) (fun _ => trivial) ..), bind_map_left,
    _root_.map_bind, tags, veil_me, veil_hist]
  refine congrArg _ (funext fun u => ?_)
  dsimp only
  split_ifs
  · rw [_root_.map_bind]
    refine congrArg _ (funext fun f => ?_)
    rw [serve_neutral (P := P) (calm_tags _ (fun _ _ _ _ => trivial) _), Functor.map_map, Functor.map_map]
  · rfl
/-- What the last step leaves and reads. -/
theorem core_post {r s t} {w : Vault Λ} {z u} (hu : u ∈ (lawWith tables (core N h e C P a r s t w) z).support) :
    Holds z u.2 ∧ Same w u.1.2 .names ∧ Same w u.1.2 .given ∧ Same w u.1.2 .pad ∧ ∀ y ∈ u.1.1, cutTo N r a.me = a.opening ∧
      (∀ j : Party, j.val < N → u.2.2 (.inl (Λ.sid a.hist.1, j, cutTo N r j)) = some (u.1.2.opened j)) ∧
      ∑ j : Party with j.val < N, (partialInv shareBits ((a.vows j).2 - (u.1.2.opened j).2)).getD 0 = 0 ∧
      ∀ j, Peer N a.me j → Looked C w u.2.2 a.me j a.hist.1 (y.1 j) := by
  obtain ⟨x, hx, hu⟩ := mem_lawWith_seq.1 hu
  have heard (n) (l : n ≠ .opened) : Same w x.1.2 n := lawWith_leaves (serve_same n (calm_hear a
    (fun _ _ _ _ _ => by cases n <;> exact id) (fun _ => by cases n <;> first | exact id | exact absurd rfl l) ..) w) z x hx
  have grown := holds_law (reads_serve ..) z x hx
  split_ifs at hu with ok
  swap
  · rw [mem_lawWith_pure.1 hu]
    exact ⟨grown, heard _ nofun, heard _ nofun, heard _ nofun, nofun⟩
  obtain ⟨f, hf, hu⟩ := mem_lawWith_seq.1 hu
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hu
  have tagged (n) : Same x.1.2 v.1.2 n := lawWith_leaves (serve_same n (calm_tags _ (fun _ _ _ _ => by cases n <;> exact id) _) _) _ v hv
  have g₁ := holds_law (reads_looks ..) _ f hf; have g₂ := holds_law (reads_serve ..) _ v hv
  obtain ⟨own, cells, sum⟩ := hear_post a t _ w z x hx ok
  refine ⟨(grown.trans g₁).trans g₂, (tagged .names).trans (heard .names nofun), (tagged .given).trans (heard .given nofun),
    (tagged .pad).trans (heard .pad nofun), ?_⟩
  rintro _ ⟨⟩
  dsimp only
  rw [show v.1.2.opened = _ from tagged .opened]
  refine ⟨own, fun j lt => g₂.2 _ _ (g₁.2 _ _ (cells j lt)), sum, fun j hj => ?_⟩
  have := ((looks_post _ _ _ _ _ f hf j).1 hj).holds g₂.2
  have names := heard .names nofun
  have e1 := congrArg (·.1) names; have e3 := congrArg (·.2.2) names
  dsimp only [linked] at e1 e3
  unfold Looked Vault.cell at *
  rwa [e1, e3] at this
theorem keys_veiled (k : Desk Λ) (x y L) : ((veiled h k x y L).keys N h e call : Base Λ _) = k.keys N h e call := by
  simp only [keys_eq, veiled_seats, veil_hist]
  rfl

/-! ## The order -/
theorem stores : Stores := by
  rintro Λ T N h loads E F c e P fit - - i o whole ⟨k, g, l⟩ _ ⟨m, K, z, g', l'⟩ t tied (r : (k.seats i).round = 31)
  obtain ⟨x, y, L, rfl, points⟩ := tied.cover
  dsimp only at points
  rw [middle_order, serving_order]
  show Coupled (Alike (α := Option Keygen.Links.Message) T N h F P) 1 0 _ (lawWith tables (if i ∉ honest N k.fallen then _ else _) t)
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [if_pos hi, if_pos hi]; exact Coupled.pure ⟨rfl, rfl, tied⟩
  have round : ((veiled h k x y L).seats i).round = 31 := (veil_round ..).trans r
  have none' : early T N h F (veiled h k x y L) i o = pure none := by
    unfold early; split
    exacts [if_neg fun a => by omega, rfl]
  have lists (k' : Desk Λ) : noted (veiled h k x y L) k' i 0 = { k' with lists := L } := by
    unfold noted; rw [if_neg fun a => by omega]; rfl
  rw [if_neg (not_not.2 hi), if_neg (not_not.2 hi), none', serve_pure, pure_bind, if_neg nofun, serve_fetch, pure_bind]
  dsimp only
  rw [if_neg (show ¬ ((veiled h k x y L).seats i).round = 28 by omega), if_neg fun a => by omega]
  by_cases form : ∀ x s t, o ≠ .reply (.openings x) s t
  · rw [step_ignored r form, step_ignored round form, serve_pure, serve_pure, pure_bind, pure_bind, settle_none, settle_none,
      update_eq_self, update_eq_self, simTail, lists]
    exact Coupled.pure ⟨rfl, rfl, tied⟩
  simp only [ne_eq, not_forall, not_not] at form
  obtain ⟨ρ, s, tags, rfl⟩ := form
  rw [serve_last r, serve_last round]
  erw [core_veil (P := P)]
  rw [Functor.map_map, bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
  refine bind_same _ ?_
  rintro ⟨⟨u, w⟩, t'⟩ hu
  obtain ⟨grown, names, given, pad, post⟩ := core_post hu
  dsimp only at grown names given pad post ⊢
  have stop := tied_stop (i := i) (tied.holds grown.2) points (by omega) names given pad (.inl rfl) y (.inl rfl)
  have halt : ({ stopped (veiled h k x y L) i (regive y w) with lists := L } : Desk Λ) = veiled h (stopped k i w) (update x i (x i)) y L := by
    simp only [stopped, veiled_seats, veil_stop, veiled_update]; rfl
  rcases u with _ | u
  · simp only [outcome, Option.elim_none, settle_none, simTail, lists]
    exact Coupled.pure ⟨rfl, rfl, halt ▸ stop⟩
  have me := tied.order.me i
  dsimp only at me
  have same : last N ((veiled h k x y L).seats i) ρ s = veil h i (last N (k.seats i) ρ s) (x i) := by
    rw [veiled_seats]; unfold veil; split_ifs <;> rfl
  simp only [outcome, Option.elim_some, same, veil_group, me]
  have guard := sound_veiled (N := N) (h := h) (k := k) (x := x) (y := y) (L := L) (i := i) (w := w) (.reply (.openings ρ) s tags)
    (last N (k.seats i) ρ s) (veil h i (last N (k.seats i) ρ s) (x i)) y (veil_group ..)
  by_cases sound : k.Sound N h i (.reply (.openings ρ) s tags) (last N (k.seats i) ρ s) w
  swap
  · rw [settle_bad sound, settle_bad (mt guard.1 sound)]
    simp only [simTail, lists]
    exact Coupled.pure ⟨rfl, rfl, halt ▸ stop⟩
  rw [settle_sound sound, settle_sound (guard.2 sound)]
  obtain ⟨own, cells, sum, read⟩ := post u rfl
  rw [me] at own read
  have ends : Ends (k.seats i) (last N (k.seats i) ρ s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have desk (d : Option Digest) : ({ moved (veiled h k x y L) i (veil h i (last N (k.seats i) ρ s) (x i)) (regive y w) with
      lists := L, handle := d } : Desk Λ) = veiled h { moved k i (last N (k.seats i) ρ s) w with handle := d } x y L := by
    simp only [moved, veiled_update, update_eq_self, veil_round, veil_hist, veil_view]; rfl
  have echo := sound.1 (.inr (by omega)); have bound := sound.2 r
  simp only [midTail, simTail, lists]
  rcases hd : k.handle with _ | d
  · have said (j) (hj : j ∈ honest N k.fallen) : k.said j 31 = some ((k.seats i).hist, (k.seats i).view) := by
      by_cases q : j = i
      · rw [q, ← r]; exact tied.order.now i (by dsimp only; omega) (by dsimp only; omega)
      · rw [← r]; exact (echo j hj q).1
    have lead := tied.lead fit
    have opens : cutTo N ρ h = (k.seats h).opening := by
      by_cases q : h = i
      · rw [q]; exact own
      · exact (if_pos (mem_honest.1 lead).1).trans (echo h lead q).2.2
    obtain ⟨go, table⟩ := ready tied r hi fit hd (said h lead) opens grown.2 (cells h (mem_honest.1 lead).1) bound.2 sum
    rw [if_neg (by simp), if_neg (by show ¬ k.handle.isSome; simp [hd]), serve_seq, serve_keys, keys_veiled, bind_map_left, lawWith_map,
      lawWith_seq, ← PMF.bind_pure_comp]
    refine bind_same _ fun v hv => ?_
    have more := holds_law (reads_keys ..) _ v hv
    rw [serve_seq, serve_change, if_pos go]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    have G := games_first (b := last N (k.seats i) ρ s) (w := w) (d := (last N (k.seats i) ρ s).group) tied points r hi ends names hd table
      (fun j hj => ⟨_, said j hj⟩) (fun j hj => (read j hj).holds more.2) (keys_post k _ v hv)
    have := tied_store tied points r hi ends names given pad (grown.trans more).2 rfl y G
    dsimp only
    rw [desk]
    simp only [update_self, veil_view, veiled_seats, veil_points]
    exact this
  · obtain rfl : (last N (k.seats i) ρ s).group = d := bound.1 d hd
    rw [if_pos (by simp), if_pos (by show k.handle.isSome; simp [hd])]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    have := tied_store (z' := z) tied points r hi ends names given pad grown.2
      (by rw [← show z.changed = true from tied.sync.changed.trans (by dsimp only; rw [hd]; rfl)]) y
      (games_later tied r hi ends names grown.2 hd read)
    have e₁ := desk k.handle
    dsimp only at e₁ ⊢
    erw [e₁]
    have e₂ : moved k i (last N (k.seats i) ρ s) w = stored k i (last N (k.seats i) ρ s) w (last N (k.seats i) ρ s).group := by
      unfold moved stored; rw [← hd]
    rw [hd, e₂]
    exact this
end Graupel.Adaptive.Keygen.Wire.Hide
