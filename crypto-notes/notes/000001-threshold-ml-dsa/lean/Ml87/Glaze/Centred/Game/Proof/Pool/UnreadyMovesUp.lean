import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyMovesLow
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyMovesUp` at the constants of ML-DSA-87.
/-! # Shifts commute with the calls of the upper layer -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)} (a : Moves Γ) (G : Party Γ.ρ → B32 → ℕ → Coin) (m : Party Γ.ρ → B32 → Ext)

theorem movedSeat_early (g : ℕ → Coin) (x : Ext) {p : Seat Γ} (h : p.step < 3) : movedSeat g x p = p := by
  simp [movedSeat, if_neg (not_le.2 h), if_neg (by omega : ¬ 5 ≤ p.step)]
theorem movedUp_sit (u : Up Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) :
    movedUp G m (u.sit i id p) = (movedUp G m u).sit i id (movedSeat (G i id) (m i id) p) := by
  simp only [movedUp, Up.sit, Up.mk.injEq, and_true]
  funext l id'
  by_cases e : l = i
  · subst e; by_cases e : id' = id
    · subst e; simp
    · simp [e]
  · simp [e]
theorem up_ext {u u' : Up Γ} (h₁ : u.seats = u'.seats) (h₂ : u.board = u'.board := by rfl) (h₃ : u.lists = u'.lists := by rfl)
    (h₄ : u.joins = u'.joins := by rfl) (h₅ : u.clash = u'.clash := by rfl) (h₆ : u.tr = u'.tr := by rfl) : u = u' := by
  cases u; cases u'; simp_all
theorem seats_early (u : Up Γ) (i : Party Γ.ρ) (id : B32) {p : Seat Γ} (h : p.step < 3) :
    (movedUp G m (u.sit i id p)).seats = ((movedUp G m u).sit i id p).seats := by rw [movedUp_sit, movedSeat_early _ _ h]
theorem still_asks (S : Finset (Party Γ.ρ)) (z : Party Γ.ρ → Point Γ) :
    Still (low C) (movedLow a m) (forMembers S 0 fun l => sec (.ask (z l))) := .members fun _ => still_ask a m _
theorem maps_made {h : Name Γ} {t : LowSt Γ} (k : h.1 ≠ 2) (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = none) :
    Maps (low C) (sec (.make h 0)) t (sec (.make h 0)) (movedLow a m t) fun r => (r.1, movedLow a m r.2) := by
  have := maps_make (C := C) a m 0 h₁ h₂
  rwa [onShare, if_neg k, add_zero] at this
theorem movedUp_congr {G' : Party Γ.ρ → B32 → ℕ → Coin} {m' : Party Γ.ρ → B32 → Ext} {u : Up Γ}
    (h : ∀ i id, ∀ p ∈ u.seats i id, (3 ≤ p.step → G' i id = G i id) ∧ (5 ≤ p.step → m' i id = m i id)) :
    movedUp G' m' u = movedUp G m u := by
  simp only [movedUp, Up.mk.injEq, and_true]
  funext i id
  rcases e : u.seats i id with _ | p
  · rfl
  obtain ⟨h₃, h₅⟩ := h i id p e
  simp only [Option.map_some, movedSeat]
  congr 3
  · split_ifs with c; exacts [by rw [h₅ c], rfl]
  · funext n; split_ifs with c; exacts [by rw [h₃ c], rfl]
theorem movedLow_congr {m' : Party Γ.ρ → B32 → Ext} {t : LowSt Γ} (h : ∀ i id, t.sec.made (2, id, i) ≠ none → m' i id = m i id) :
    movedLow a m' t = movedLow a m t := by
  simp only [movedLow, movedBase, movedSec, Prod.mk.injEq, SecSt.mk.injEq, true_and, and_true]
  funext ⟨k, id, i⟩
  rcases e : t.sec.made (k, id, i) with _ | x
  · rfl
  simp only [Option.map_some, onShare]
  split_ifs with c
  · subst c; rw [h i id (by simp [e])]
  · rfl
theorem due_moved (u : Up Γ) : (movedUp G m u).due C = u.due C := by
  funext id S v n
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  simp only [movedUp]; cases u.seats l id <;> rfl
theorem mem_moved {u : Up Γ} {i : Party Γ.ρ} {id : B32} {Q : Seat Γ → Prop} :
    (∃ p ∈ (movedUp G m u).seats i id, Q p) ↔ ∃ p ∈ u.seats i id, Q (movedSeat (G i id) (m i id) p) := by
  simp only [movedUp]; cases u.seats i id <;> simp
theorem sound_moved (u : Up Γ) (id : B32) (p : Seat Γ) (v : ℕ → Coin) : (movedUp G m u).Sound C id p v ↔ u.Sound C id p v := by
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun l _ => mem_moved G m) (forall₂_congr fun n _ => ?_))
  rw [due_moved]
  refine Eq.congr_right (congrArg (· + _) (sum_congr rfl fun l _ => ?_))
  simp only [movedUp]; cases u.seats l id <;> rfl
theorem maps_completing (tr : Bytes) (id : B32) (p : Seat Γ) (u : Up Γ) (t : LowSt Γ) :
    Maps (low C) (completing C tr id p u) t (completing C tr id p (movedUp G m u)) (movedLow a m t)
      fun r => (movedUp G m r.1, movedLow a m r.2) := by
  refine (still_seen a m t).bind fun r _ => ?_
  dsimp only
  have e : (∀ l ∈ p.set \ C, ∃ p' ∈ (movedUp G m u).seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ↔
    ∀ l ∈ p.set \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines := forall₂_congr fun l _ => mem_moved G m
  split
  · rename_i h
    rw [dif_pos ⟨h.1, e.2 h.2.1, h.2.2⟩]
    refine (still_named a m id _).bind fun y _ => ?_
    rw [show Up.due C { movedUp G m u with lists := update (movedUp G m u).lists id (some p.lines) } = _ from
      due_moved G m { u with lists := update u.lists id (some p.lines) }]
    exact (still_toss a m _ _).bind fun _ _ => .pure rfl
  · rename_i h
    rw [dif_neg fun c => h ⟨c.1, e.1 c.2.1, c.2.2⟩]
    exact .pure rfl

variable {u s : Up Γ} {t : LowSt Γ} {i : Party Γ.ρ} {id : B32} {p : Seat Γ} {P : Coins Γ}
theorem maps_pooling (S : Sits C (u, t) i id p P) (hP : t.1.coins id = some P) (hG : G i id = fun n => gain a id P n i) (tr : Bytes)
    {x : In₂ Γ} (h₅ : ∀ id' sd, x ≠ .pool5 id' sd) (h₆ : ∀ id' c, x = .pool6 id' c → p.step = 5 → c i = p.commit → m i id = 0) :
    Maps (low C) (pooling C i tr id p s x) t (pooling C i tr id (movedSeat (G i id) (m i id) p) (movedUp G m s) x) (movedLow a m t)
      fun r => ((r.1.1, movedUp G m r.1.2), movedLow a m r.2) := by
  cases x
  case pool2 id' lines =>
    refine .ite Iff.rfl (fun h => ?_) fun _ => (maps_completing a G m tr id p s t).map fun _ _ => rfl
    refine (maps_show a m (S.names₀.2 (by omega)) (S.made₀.trans (if_pos (by omega))) (by simp [onShare])).bind fun y _ => ?_
    rw [movedSeat_early _ _ (by omega)]
    refine Maps.map (G := fun r => (movedUp G m r.1, movedLow a m r.2)) ?_ fun _ _ => rfl
    convert maps_completing a G m tr id _ _ _ using 2
    exact up_ext (seats_early G m s i id (by simp)).symm
  case pool3 id' sd =>
    refine (still_asks a m _ _ t).bind fun y hy => ?_
    refine .ite Iff.rfl (fun h => ?_) fun _ => .pure rfl
    refine (still_oracle a m _ _).bind fun y₂ hy₂ => ?_
    refine (still_oracle a m _ _).bind fun y₃ hy₃ => ?_
    have k := ((mem_asks hy).1.trans (mem_oracle hy₂)).trans (mem_oracle hy₃)
    refine (maps_link a m y₃.1 (k.coins ▸ hP) S.dealt ⟨S.honest, S.taken, ?_⟩).bind fun y₄ _ => .pure ?_
    · rw [k.lam, S.lam.trans (if_neg (by omega))]; rfl
    have z (n) : (triple y₃.1 (gain a id P n i)).1 = 0 := by funext j; simp [triple, Coin.link]
    simp [movedUp_sit, movedSeat, hG, h.1, z]
    congr 2; funext n; exact Prod.ext (by simp [z]) (add_right_comm ..)
  case pool4 id' links =>
    refine .ite Iff.rfl (fun h => ?_) fun _ => .pure rfl
    refine (maps_show a m (S.names₁.2 (by omega)) (S.made₁.trans (if_pos (by omega))) (by simp [onShare])).map fun y _ => ?_
    simp [movedUp_sit, movedSeat, h]
  case pool5 => exact absurd rfl (h₅ _ _)
  case pool6 id' c =>
    refine .ite Iff.rfl (fun h => ?_) fun _ => .pure rfl
    have z := h₆ _ _ rfl h.1 h.2
    refine (maps_show a m (S.names₂.2 (by omega)) (S.made₂.trans (if_pos (by omega))) (by simp [onShare, z])).map fun y _ => ?_
    simp [movedUp_sit, movedSeat, h, z]
  case pool7 id' o =>
    refine (still_asks a m _ _ t).bind fun y hy => ?_
    refine .ite Iff.rfl (fun h => ?_) fun _ => .pure rfl
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure (by simp [movedUp_sit, movedSeat, h])
    refine (still_named a m id _).bind fun y _ => ?_
    rw [show Up.Sound C (movedUp G m s) id (movedSeat (G i id) (m i id) p) _ = _ from propext (sound_moved G m s id p _)]
    exact (still_toss a m _ _).bind fun _ _ => .pure (by simp [movedUp_sit, movedSeat, h])
  all_goals exact .pure rfl
theorem maps_pool5 (S : Sits C (u, t) i id p P) (hp : s.seats i id = some p) (tr : Bytes) (id' : B32) (sd : Party Γ.ρ → B32)
    (m' : Tab (Ora₂.Ans (Γ := Γ)) → Party Γ.ρ → B32 → Ext) (other : ∀ T l id₁, ¬ (id₁ = id ∧ l = i ∧ p.step = 4) → m' T l id₁ = m l id₁)
    (own : p.step = 4 → ∀ T seed v (r : ℕ → Fin 4 → Ext), T (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, sd l))) = some seed →
      (∀ n < p.size, T (.weights seed n) = some (r n)) → T (.view p.seed seed ((List.range p.size).map p.links)) = some v →
      m' T i id = drift C a (G i id) r v i id p) :
    Maps (low C) (pooling C i tr id p s (.pool5 id' sd)) t
      (pooling C i tr id (movedSeat (G i id) (m i id) p) (movedUp G m s) (.pool5 id' sd)) (movedLow a m t)
      fun r => ((r.1.1, movedUp G (m' r.2.toss.table) r.1.2), movedLow a (m' r.2.toss.table) r.2) := by
  have up (T) : movedUp G (m' T) s = movedUp G m s := movedUp_congr G m fun l id₁ q hq => ⟨fun _ => rfl, fun h => other T l id₁ <| by
    rintro ⟨rfl, rfl, e⟩; cases hp.symm.trans hq; omega⟩
  have lo (T) {t'} (k : Reads t t') : movedLow a (m' T) t' = movedLow a m t' := movedLow_congr a m fun l id₁ h => other T l id₁ <| by
    rintro ⟨rfl, rfl, e⟩; exact h (k.made ▸ S.made₂.trans (if_neg (by omega)))
  refine (still_asks a m _ _ t).bind fun y hy => ?_
  have a₁ := (mem_asks hy).1
  refine .ite Iff.rfl (fun h => ?_) fun _ => .pure (by simp only [up, lo _ a₁])
  refine (still_oracle a m _ _).bind fun y₂ hy₂ => ?_
  refine (Still.each (f := fun n : Fin p.size => oracle (.weights y₂.1 n)) (fun _ => still_oracle a m _) _).bind fun y₃ hy₃ => ?_
  refine (still_oracle a m _ _).bind fun y₄ hy₄ => ?_
  refine (Maps.members (m := movedLow a m) (fun l => maps_keyed a m (.check id y₄.1 i l)) _).bind fun y₅ hy₅ => ?_
  obtain ⟨a₂, b₂⟩ := mem_toss hy₂
  obtain ⟨a₃, b₃⟩ := mem_each Reads.refl Reads.trans (Post := fun (n : Fin p.size) v t => t.toss.table (.weights y₂.1 n) = some v)
    (fun _ _ _ _ h k => k.toss _ _ h) (fun _ _ _ hr => (mem_toss hr).imp_right (· nofun)) _ _ hy₃
  obtain ⟨a₄, b₄⟩ := mem_toss hy₄
  obtain ⟨a₅, -⟩ := mem_members Reads.refl Reads.trans (Post := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (f := fun l => keyed (.check id y₄.1 i l)) (fun _ _ _ _ hr => ⟨mem_keyed hr, trivial⟩) _ _ hy₅
  have k := a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))
  have e := own h.1 y₅.2.toss.table y₂.1 y₄.1 (fun n => if h : n < p.size then y₃.1 ⟨n, h⟩ else 0)
    ((a₃.trans (a₄.trans a₅)).toss _ _ (b₂ nofun)) (fun n hn => by simp only [dif_pos hn]; exact (a₄.trans a₅).toss _ _ (b₃ ⟨n, hn⟩))
    (a₅.toss _ _ (b₄ nofun))
  have names : y₅.2.sec.names (2, id, i) = none := (congrFun k.names _).trans (S.names₂.2 (by omega))
  have made : y₅.2.sec.made (2, id, i) = none := (congrFun k.made _).trans (S.made₂.trans (if_neg (by omega)))
  dsimp only
  rw [← lo y₅.2.toss.table k, ← up y₅.2.toss.table]
  have share : ∑ n : Fin p.size, ((movedSeat (G i id) (m i id) p).trip n).check (p.links n) (y₃.1 n) + signed p.set i
      (fun l => if l ∈ p.set.erase i then movedKey C a (.check id y₄.1 i l) (y₅.1 l) else y₅.1 l) =
      ∑ n : Fin p.size, (p.trip n).check (p.links n) (y₃.1 n) + signed p.set i y₅.1 + onShare (m' y₅.2.toss.table) (2, id, i) := by
    simp only [onShare, if_true, e, drift, Fin.is_lt, dif_pos]
    rw [add_add_add_comm, ← sum_add_distrib, ← signed_add]
    refine congrArg₂ _ (sum_congr rfl fun n _ => ?_) (signed_congr fun l hl => ?_)
    · rw [← check_add]; simp [movedSeat, h.1, Triple.check]
    · by_cases c : l ∈ C <;> simp [movedKey, hl, c, S.honest, (ne_of_mem_erase hl).symm]
  have f := maps_make (C := C) a (m' y₅.2.toss.table) (∑ n : Fin p.size, (p.trip n).check (p.links n) (y₃.1 n) + signed p.set i y₅.1) names made
  rw [← share] at f
  refine f.bind fun y₆ hy₆ => .pure ?_
  have : y₆.2.toss = y₅.2.toss := by rw [mem_made names made hy₆]; rfl
  have seat {x x' y y' : Ext} {d : Dig} (e : y' = y + x') : movedSeat (G i id) x' { p with step := 5, share := y, commit := d } =
    { movedSeat (G i id) x p with step := 5, share := y', commit := d } := by simp [movedSeat, h.1, e]
  dsimp only
  rw [this, movedUp_sit]
  exact Prod.ext (Prod.ext rfl (congrArg (Up.sit _ i id) (seat (share.trans (by rw [onShare, if_pos rfl]))))) rfl
theorem maps_asking {Qa Qr : ℕ} (hs : Seated C (u, t)) (sent : Party Γ.ρ → Option Four) (x : Ask Γ) :
    Maps (low C) (asking C Qa Qr i sent x u) t (asking C Qa Qr i sent x (movedUp G m u)) (movedLow a m t)
      fun r => ((r.1.1, movedUp G m r.1.2), movedLow a m r.2) := by
  by_cases j : ∃ id S B, x = .join id S B
  · obtain ⟨id, S, B, rfl⟩ := j
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure rfl
    refine (maps_take a m i id S B (hs.coins id)).bind fun y _ => ?_
    rcases y with ⟨_ | w, t'⟩
    · exact .pure rfl
    dsimp only
    refine Maps.bind (Still.each (fun n => ?_) t') fun y _ => ?_
    · exact .members fun l => .ite (maps_keyed a m (.known id i l n)) ((still_touch a m i id l n).map _)
    · exact .pure (Prod.ext (Prod.ext rfl (up_ext (seats_early G m u i id (by simp)))) rfl)
  rcases hp : u.seats i x.pool with _ | p
  · have hp' : (movedUp G m u).seats i x.pool = none := by simp [movedUp, hp]
    cases x <;> first | exact absurd ⟨_, _, _, rfl⟩ j | (simp only [asking, hp, hp']; exact .pure rfl)
  have hp' : (movedUp G m u).seats i x.pool = some (movedSeat (G i x.pool) (m i x.pool) p) := by simp [movedUp, hp]
  obtain ⟨P, hP, S⟩ := hs.seat i _ p hp
  cases x <;> simp only [asking, hp, hp']
  case join => exact absurd ⟨_, _, _, rfl⟩ j
  case enter id e =>
    refine .ite Iff.rfl (fun h => ?_) fun _ => .pure rfl
    refine (Still.sample _ t).bind fun y hy => ?_
    have names₀ := S.names₀.2 (by omega)
    have made₀ := S.made₀.trans (if_neg (by omega))
    rw [(mem_lawWith_sample.1 hy).2]
    refine (maps_made a m (by simp) names₀ made₀).bind fun y₂ hy₂ => ?_
    refine (maps_made a m (by simp) ?_ ?_).bind fun y₃ hy₃ => .pure ?_
    · rw [mem_made names₀ made₀ hy₂]; exact S.names₁.2 (by omega)
    · rw [mem_made names₀ made₀ hy₂]; simpa [LowSt.withMade, LowSt.sec, Ask.pool] using S.made₁.trans (if_neg (by omega))
    rw [movedSeat_early _ _ (by omega)]
    exact Prod.ext (Prod.ext rfl (up_ext (seats_early G m u i id (by simp)))) rfl
  case twist => exact .ite Iff.rfl (fun _ => (still_oracle a m _ _).map fun _ _ => rfl) fun _ => .pure rfl
  case share => exact .ite Iff.rfl (fun _ => (still_share a m _ _ _ _).map fun _ _ => rfl) fun _ => .pure rfl
  case prove =>
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure rfl
    refine (still_oracle a m _ _).bind fun y _ => ?_
    refine (still_share a m _ _ _ _).bind fun y _ => .pure ?_
    exact Prod.ext (Prod.ext rfl (apply_ite (movedUp G m) ..)) rfl
  case check =>
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure rfl
    generalize sent _ = o
    cases o
    · exact .pure rfl
    · exact (still_oracle a m _ _).bind fun y _ => .pure rfl
  all_goals exact .pure rfl
/-- The call `x` opens the check share of `i` in the pool `id`. -/
def Opening (x : Mid Γ) (u : Up Γ) (i : Party Γ.ρ) (id : B32) : Prop :=
  ∃ tr id' c, x = .pool i tr id (.pool6 id' c) ∧ ∃ p ∈ u.seats i id, p.step = 5 ∧ c i = p.commit
theorem drifts_note {x : Mid Γ} {s : St Γ} (s' : St Γ) (T) (g : Ghost Γ)
    (h : ∀ tr id' sd, x = .pool i tr id (.pool5 id' sd) → ∀ p ∈ s.1.seats i id, p.step ≠ 4) :
    drifts C a s' (note C x s T g) i id = drifts C a s' g i id := by
  suffices (note C x s T g).view i id = g.view i id ∧ (note C x s T g).weights i id = g.weights i id by simp only [drifts, this]
  unfold note
  split
  · rename_i l tr id₁ id' sd
    rcases e : s.1.seats l id₁ with _ | p
    · exact ⟨rfl, rfl⟩
    simp only [Option.elim]
    split
    · by_cases c : i = l
      · subst c
        have : id ≠ id₁ := by rintro rfl; exact h _ _ _ rfl p e ‹_›
        simp [this]
      · simp [c]
    · exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem maps_upper {Qa Qr : ℕ} (hs : Seated C (u, t)) (g : Ghost Γ) (x : Mid Γ) (z : ∀ i id, Opening x u i id → drifts C a (u, t) g i id = 0) :
    Maps (low C) (upper C Qa Qr x u) t (upper C Qa Qr x (movedUp (gains a t.1) (drifts C a (u, t) g) u)) (movedLow a (drifts C a (u, t) g) t)
      fun r => ((r.1.1, movedUp (gains a t.1) (drifts C a (u, t) (note C x (u, t) r.2.toss.table g)) r.1.2),
        movedLow a (drifts C a (u, t) (note C x (u, t) r.2.toss.table g)) r.2) := by
  cases x
  case pool i tr id x =>
    have plain (h : ∀ id' sd, x = .pool5 id' sd → u.seats i id = none) (T) :
        drifts C a (u, t) (note C (.pool i tr id x) (u, t) T g) = drifts C a (u, t) g := by
      funext l id₁; refine drifts_note a _ T g fun _ _ _ e p hp => ?_
      cases e; cases (h _ _ rfl).symm.trans hp
    rcases hp : u.seats i id with _ | p
    · have hp' : (movedUp (gains a t.1) (drifts C a (u, t) g) u).seats i id = none := by simp [movedUp, hp]
      simp only [upper, hp, hp', plain fun _ _ _ => hp, Option.elim, ite_self]
      exact .pure rfl
    have hp' : (movedUp (gains a t.1) (drifts C a (u, t) g) u).seats i id =
      some (movedSeat (gains a t.1 i id) (drifts C a (u, t) g i id) p) := by simp [movedUp, hp]
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    simp only [upper, hp, hp', if_pos S.honest, Option.elim]
    by_cases f : ∃ id' sd, x = .pool5 id' sd
    · obtain ⟨id', sd, rfl⟩ := f
      refine maps_pool5 a _ _ (s := { u with tr := some (u.tr.getD tr) }) S hp _ id' sd
        (fun T => drifts C a (u, t) (note C (.pool i tr id (.pool5 id' sd)) (u, t) T g)) (fun T l id₁ c => ?_) fun h T seed v r e₁ e₂ e₃ => ?_
      · refine drifts_note a _ T g fun _ _ _ e q hq k => ?_
        cases e; cases hp.symm.trans hq; exact c ⟨rfl, rfl, k⟩
      · simp only [drifts, note, hp, Option.elim, if_pos h, update_self, drift]
        rw [e₁, Option.getD_some, e₃, Option.getD_some]
        refine congrArg₂ _ (sum_congr rfl fun n _ => ?_) rfl
        rw [e₂ n n.2, Option.getD_some]
    · simp only [plain fun _ _ e => absurd ⟨_, _, e⟩ f]
      exact maps_pooling a _ _ (s := { u with tr := some (u.tr.getD tr) }) S hP (by funext n; rw [gains, hP]; rfl) _
        (fun _ _ e => f ⟨_, _, e⟩) fun id' c e h₁ h₂ => z i id ⟨tr, id', c, e ▸ rfl, p, hp, h₁, h₂⟩
  case ora y => exact (maps_keyed a _ (.ora y) t).map fun _ _ => rfl
  case key i l => exact (maps_keyed a _ (.key i l) t).map fun _ _ => rfl
  case mask i l ct n => exact (maps_keyed a _ (.mask i l ct n) t).map fun _ _ => rfl
  case ora₂ y => exact (still_oracle a _ y t).map fun _ _ => rfl
  case ideal c y =>
    refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure rfl
    rcases c with _ | c <;> cases y <;> first
      | exact (still_make a _ _ _ _ _ _ t).map fun _ _ => rfl
      | exact (maps_take a _ _ _ _ _ (hs.coins _)).map fun _ _ => rfl
      | exact (Still.sample _ t).map fun _ _ => rfl
  case ask i sent y => exact .ite Iff.rfl (fun _ => maps_asking a _ _ hs sent y) fun _ => .pure rfl
  all_goals
    refine .pure (Prod.ext (Prod.ext ?_ rfl) rfl)
    simp only [movedUp]
    cases u.seats _ _ <;> rfl

end Glaze.Game.Hybrid.Links
