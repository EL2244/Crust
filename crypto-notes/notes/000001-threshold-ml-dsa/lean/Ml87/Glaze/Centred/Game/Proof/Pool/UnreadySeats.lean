import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySteps
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadySeats` at the constants of ML-DSA-87.
/-! # The seats fit the lower layers in every state -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

theorem seated_start (K : Party Γ.ρ → Party Γ.ρ → B32) : Seated C (start K) :=
  ⟨fun _ _ _ => nofun, fun _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩, fun _ _ => nofun, rfl, fun _ _ => rfl⟩
variable {C}
/-- The coins of a pool at a later time. -/
structure Later (P P' : Coins Γ) : Prop where
  set : P'.set = P.set
  order : P'.order = P.order
  last : P'.last = P.last
  named : P'.named = P.named
  taken : P.taken ⊆ P'.taken
  shares : P.shares ≠ none → P'.shares = P.shares
theorem Later.refl (P : Coins Γ) : Later P P := ⟨rfl, rfl, rfl, rfl, Subset.refl _, fun _ => rfl⟩
theorem Later.trans {a b c : Coins Γ} (h : Later a b) (h' : Later b c) : Later a c :=
  ⟨h'.set.trans h.set, h'.order.trans h.order, h'.last.trans h.last, h'.named.trans h.named, h.taken.trans h'.taken,
    fun e => (h'.shares (h.shares e ▸ e)).trans (h.shares e)⟩
theorem Later.total {P P' : Coins Γ} (h : Later P P') (e : P.shares ≠ none) : total P' = total P := by
  funext n; rw [Links.total, Links.total, h.set, h.shares e, h.named, h.last]
theorem later_took {P : Coins Γ} {i : Party Γ.ρ} {v} (hv : v ∈ (P.shares.elim P.deal pure).support) : Later P (took P i v) := by
  refine ⟨rfl, rfl, rfl, rfl, subset_insert .., fun e => ?_⟩
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 e
  rw [hw] at hv ⊢; exact congrArg some ((PMF.mem_support_pure_iff ..).1 hv)
theorem Dealt.took {P : Coins Γ} (h : Dealt C P) (i : Party Γ.ρ) {v} (hv : v ∈ (P.shares.elim P.deal pure).support) :
    Dealt C (took P i v) := by
  refine ⟨h.last, h.honest, h.small, fun w e n hn l hl => ?_⟩
  obtain rfl : v = w := Option.some.inj e
  rcases e : P.shares with _ | w <;> rw [e] at hv
  · obtain ⟨x, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
    exact (congrFun (dif_pos hn) l).trans (update_of_ne hl ..)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
    exact h.named _ e n hn l hl
/-- What every step keeps in the lower layers. -/
structure Grows (t t' : LowSt Γ) : Prop where
  coins : ∀ id, ∀ P ∈ t.1.coins id, ∃ P' ∈ t'.1.coins id, Later P P'
  hidden : ∀ z v, t.keys.hidden z = some v → t'.keys.hidden z = some v
  toss : ∀ z v, (∀ tr sn id L, z ≠ .toss tr sn id L) → t.toss.table z = some v → t'.toss.table z = some v
theorem Grows.refl (t : LowSt Γ) : Grows t t := ⟨fun _ P h => ⟨P, h, .refl P⟩, fun _ _ => id, fun _ _ _ => id⟩
theorem Grows.trans {a b c : LowSt Γ} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨fun id P e => let ⟨P', e', l⟩ := h.coins id P e; let ⟨P'', e'', l'⟩ := h'.coins id P' e'; ⟨P'', e'', l.trans l'⟩,
    fun z v e => h'.hidden z v (h.hidden z v e), fun z v n e => h'.toss z v n (h.toss z v n e)⟩
theorem Reads.grows {t t' : LowSt Γ} (h : Reads t t') : Grows t t' :=
  ⟨fun _ P e => ⟨P, h.coins ▸ e, .refl P⟩, h.hidden, fun z v _ => h.toss z v⟩
theorem grows_withCoins {t : LowSt Γ} {id : B32} {P' : Coins Γ} (h : ∀ P ∈ t.1.coins id, Later P P') : Grows t (t.withCoins id P') := by
  refine ⟨fun id' P e => ?_, fun _ _ e => e, fun _ _ _ e => e⟩
  by_cases k : id' = id
  · subst k; exact ⟨P', update_self .., h P e⟩
  · exact ⟨P, (update_of_ne k ..).trans e, .refl P⟩
theorem Step.grows {Qr : ℕ} {x : Mid Γ} {s s' : St Γ} (h : Step C Qr x s s') : Grows s.2 s'.2 := by
  cases h
  case idle h => exact h.grows
  case make h _ => exact grows_withCoins fun P e => by simp_all
  case take h hv => exact grows_withCoins fun P e => Option.some.inj (h.symm.trans e) ▸ later_took hv
  case join h _ _ hv _ k _ => exact (grows_withCoins fun P e => Option.some.inj (h.symm.trans e) ▸ later_took hv).trans k.grows
  case pool3 k _ _ _ _ => exact ⟨k.grows.coins, k.hidden, k.grows.toss⟩
  case pool5 k _ _ _ _ => exact ⟨k.grows.coins, k.hidden, k.grows.toss⟩
  case pool7 k _ => exact ⟨k.grows.coins, k.hidden, k.grows.toss⟩
  all_goals exact ⟨fun _ P h => ⟨P, h, .refl P⟩, fun _ _ => id, fun _ _ _ => id⟩
theorem Closes.grows {x : Mid Γ} {s s' : St Γ} (h : Closes C x s s') : Grows s.2 s'.2 := by
  cases h
  case met a _ _ => exact ⟨fun _ P h => ⟨P, h, .refl P⟩, fun _ _ => id, fun z v n e => by
    show TossSt.table _ z = _; rw [a, update_of_ne (n _ _ _ _)]; exact e⟩
  all_goals exact .refl _

theorem Sits.frame {s s' : St Γ} {i : Party Γ.ρ} {id : B32} {p : Seat Γ} {P P' : Coins Γ} (h : Sits C s i id p P) (l : Later P P')
    (g : Grows s.2 s'.2) (joins : s.1.joins ⊆ s'.1.joins) (made : ∀ k, s'.2.sec.made (k, id, i) = s.2.sec.made (k, id, i))
    (names : ∀ k, s'.2.sec.names (k, id, i) = s.2.sec.names (k, id, i)) (lam : s'.2.1.lam (id, i) = s.2.1.lam (id, i)) :
    Sits C s' i id p P' := by
  have pad (n) (hn : n < p.size) (m) (hm : m ∈ (P.set \ C).erase i) : padAt s'.2.keys id i n m = padAt s.2.keys id i n m := by
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (h.pads n hn m hm)
    rw [hw]; exact g.hidden _ _ hw
  refine ⟨h.honest, h.set.trans l.set.symm, h.order.trans l.order.symm, l.set ▸ h.mem, l.taken h.taken, l.shares h.dealt ▸ h.dealt,
    l.order ▸ joins h.joined, fun n hn m hm => ?_, made 0 ▸ h.made₀, made 1 ▸ h.made₁, made 2 ▸ h.made₂, names 0 ▸ h.names₀,
    names 1 ▸ h.names₁, names 2 ▸ h.names₂, lam ▸ h.lam, h.lines, h.commits, fun k => g.toss _ _ nofun (h.link k), fun k n hn => ?_⟩
  · rw [l.set] at hm; rw [pad n hn m hm]; exact h.pads n hn m hm
  · rw [h.trip k n hn, l.shares h.dealt, l.set, signed_congr fun m hm => congrArg (Option.getD · 0) (pad n hn m hm)]
theorem sit_self (u : Up Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) : (u.sit i id p).seats i id = some p := by simp [Up.sit]
theorem sit_ne (u : Up Γ) {i l : Party Γ.ρ} {id id' : B32} (p : Seat Γ) (h : ¬ (id' = id ∧ l = i)) :
    (u.sit i id p).seats l id' = u.seats l id' := by
  by_cases e : l = i
  · subst e; simp only [Up.sit, update_self]; exact update_of_ne (fun e => h ⟨e, rfl⟩) ..
  · simp only [Up.sit, update_of_ne e]
/-- A step that changes one seat. -/
theorem Seated.move {s s' : St Γ} (hs : Seated C s) {i : Party Γ.ρ} {id : B32} {p : Seat Γ}
    (seats : s'.1.seats = (s.1.sit i id p).seats) (g : Grows s.2 s'.2) (joins : s.1.joins ⊆ s'.1.joins)
    (made : ∀ k id' l, ¬ (id' = id ∧ l = i) → s'.2.sec.made (k, id', l) = s.2.sec.made (k, id', l))
    (names : ∀ k id' l, ¬ (id' = id ∧ l = i) → s'.2.sec.names (k, id', l) = s.2.sec.names (k, id', l))
    (lam : ∀ id' l, ¬ (id' = id ∧ l = i) → s'.2.1.lam (id', l) = s.2.1.lam (id', l))
    (coins : ∀ id, ∀ P ∈ s'.2.1.coins id, Dealt C P) (seen : s'.2.sec.seen = s'.2.sec.table)
    (tags : ∀ id, s'.1.lists id = none → s'.2.toss.tags id = none) (own : ∃ P ∈ s'.2.1.coins id, Sits C s' i id p P) : Seated C s' := by
  refine ⟨fun l id' q hq => ?_, fun l id' hq => ?_, coins, seen, tags⟩ <;> by_cases e : id' = id ∧ l = i
  · obtain ⟨rfl, rfl⟩ := e
    rw [seats, sit_self] at hq; cases hq; exact own
  · rw [seats, sit_ne _ _ e] at hq
    obtain ⟨P, hP, S⟩ := hs.seat l id' q hq
    obtain ⟨P', hP', k⟩ := g.coins id' P hP
    exact ⟨P', hP', S.frame k g joins (made · _ _ e) (names · _ _ e) (lam _ _ e)⟩
  · obtain ⟨rfl, rfl⟩ := e
    rw [seats, sit_self] at hq; cases hq
  · rw [seats, sit_ne _ _ e] at hq
    simp only [made _ _ _ e, names _ _ _ e, lam _ _ e]; exact hs.empty l id' hq
/-- A step that changes no seat. -/
theorem Seated.stay {s s' : St Γ} (hs : Seated C s) (seats : s'.1.seats = s.1.seats) (g : Grows s.2 s'.2) (joins : s.1.joins ⊆ s'.1.joins)
    (made : s'.2.sec.made = s.2.sec.made) (names : s'.2.sec.names = s.2.sec.names) (lam : s'.2.1.lam = s.2.1.lam)
    (coins : ∀ id, ∀ P ∈ s'.2.1.coins id, Dealt C P) (seen : s'.2.sec.seen = s'.2.sec.table)
    (tags : ∀ id, s'.1.lists id = none → s'.2.toss.tags id = none) : Seated C s' := by
  refine ⟨fun l id' q hq => ?_, fun l id' hq => ?_, coins, seen, tags⟩ <;> rw [seats] at hq
  · obtain ⟨P, hP, S⟩ := hs.seat l id' q hq
    obtain ⟨P', hP', k⟩ := g.coins id' P hP
    exact ⟨P', hP', S.frame k g joins (fun _ => by rw [made]) (fun _ => by rw [names]) (by rw [lam])⟩
  · rw [made, names, lam]; exact hs.empty l id' hq
theorem Seated.withCoins {s : St Γ} (hs : Seated C s) {id : B32} {P : Coins Γ} (h : Dealt C P) :
    ∀ id', ∀ P' ∈ (s.2.withCoins id P).1.coins id', Dealt C P' := fun id' P' e => by
  by_cases k : id' = id
  · subst k; cases (update_self ..).symm.trans e; exact h
  · exact hs.coins id' P' ((update_of_ne k ..).symm.trans e)
theorem Seated.step {Qr : ℕ} {x : Mid Γ} {s s' : St Γ} (hs : Seated C s) (h : Step C Qr x s s') : Seated C s' := by
  have g := h.grows
  have ne {k k' : Fin 3} {id id' : B32} {l i : Party Γ.ρ} (h : ¬ (id' = id ∧ l = i)) : (k', id', l) ≠ (k, id, i) := by simp_all
  cases h
  case idle a b => exact hs.stay a.seats g (a.joins ▸ List.Subset.refl _) b.made b.names b.lam (b.coins ▸ hs.coins) (b.seen hs.seen) (by
    rw [a.lists, b.tags]; exact hs.tags)
  case make b => exact hs.stay rfl g (List.Subset.refl _) rfl rfl rfl (hs.withCoins b) hs.seen hs.tags
  case take a b => exact hs.stay rfl g (List.Subset.refl _) rfl rfl rfl (hs.withCoins ((hs.coins _ _ a).took _ b)) hs.seen hs.tags
  case join u t id P i v known t' hi hP mem new hv _ k pads =>
    have none : u.seats i id = none := by
      rcases e : u.seats i id with _ | p
      · rfl
      · obtain ⟨P', hP', S⟩ := hs.seat i id p e
        cases hP.symm.trans hP'; exact absurd S.taken new
    obtain ⟨a, b⟩ := hs.empty i id none
    refine hs.move rfl g (List.subset_cons_self ..) (fun _ _ _ _ => by rw [k.made]; rfl) (fun _ _ _ _ => by rw [k.names]; rfl)
      (fun _ _ _ => by rw [k.lam]; rfl) (k.coins ▸ hs.withCoins ((hs.coins _ _ hP).took _ hv)) (k.seen hs.seen)
      (by rw [k.tags]; exact hs.tags) ⟨took P i v, k.coins ▸ update_self .., ?_⟩
    exact ⟨hi, rfl, rfl, mem, mem_insert_self .., nofun, List.mem_cons_self .., pads, k.made ▸ (a 0).1, k.made ▸ (a 1).1, k.made ▸ (a 2).1,
      iff_of_true (k.names ▸ (a 0).2) (by simp), iff_of_true (k.names ▸ (a 1).2) (by simp), iff_of_true (k.names ▸ (a 2).2) (by simp),
      k.lam ▸ b,
      nofun, nofun, nofun, nofun⟩
  case enter u t id i p own e u' hp st a =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine hs.move a.seats g (a.joins ▸ List.Subset.refl _) (fun _ _ _ h => (update_of_ne (ne h) ..).trans (update_of_ne (ne h) ..))
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hs.coins hs.seen (a.lists ▸ hs.tags) ⟨P, hP, ?_⟩
    have := S.made₂; have := S.names₀; have := S.names₁; have := S.names₂; have := S.lam
    exact { S with
      joined := a.joins ▸ S.joined, made₀ := by simp [LowSt.withMade, LowSt.sec], made₁ := by simp [LowSt.withMade, LowSt.sec],
      made₂ := by simp_all [LowSt.withMade, LowSt.sec], names₀ := by simp_all [LowSt.withMade, LowSt.sec],
      names₁ := by simp_all [LowSt.withMade, LowSt.sec], names₂ := by simp_all [LowSt.withMade, LowSt.sec],
      lam := by simp_all [LowSt.withMade], lines := nofun, commits := nofun, link := nofun, trip := nofun }
  case pool2 u t i tr id id' lines p a u' hp st own b =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (fun _ _ _ h => update_of_ne (ne h) ..)
      (fun _ _ _ => rfl) hs.coins (congrArg (update · _ _) hs.seen) (b.lists ▸ hs.tags) ⟨P, hP, ?_⟩
    have := S.made₀; have := S.made₁; have := S.made₂; have := S.names₁; have := S.names₂; have := S.lam
    exact { S with
      joined := b.joins ▸ S.joined, made₀ := by simp_all [LowSt.withName, LowSt.sec], made₁ := by simp_all [LowSt.withName, LowSt.sec],
      made₂ := by simp_all [LowSt.withName, LowSt.sec], names₀ := by simp [LowSt.withName, LowSt.sec],
      names₁ := by simp_all [LowSt.withName, LowSt.sec], names₂ := by simp_all [LowSt.withName, LowSt.sec],
      lam := by simp_all [LowSt.withName], lines := fun _ => own, commits := nofun, link := nofun, trip := nofun }
  case pool3 u t i tr id p seed lam trip u' t' sd hp st _ b k _ _ link tp =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ _ => by rw [k.made]; rfl) (fun _ _ _ _ => by rw [k.names]; rfl)
      (fun _ _ h => by rw [k.lam]; exact update_of_ne (by simpa using h) ..) (k.coins ▸ hs.coins) (k.seen hs.seen)
      (by rw [b.lists, k.tags]; exact hs.tags) ⟨P, k.coins ▸ hP, ?_⟩
    have := S.made₀; have := S.made₁; have := S.made₂; have := S.names₀; have := S.names₁; have := S.names₂
    exact { S with
      joined := b.joins ▸ S.joined
      pads := fun n hn l hl => by
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (S.pads n hn l hl)
        rw [padAt, k.hidden _ _ hw]; nofun
      made₀ := by rw [k.made]; simp_all [LowSt.withLam, LowSt.sec], made₁ := by rw [k.made]; simp_all [LowSt.withLam, LowSt.sec],
      made₂ := by rw [k.made]; simp_all [LowSt.withLam, LowSt.sec], names₀ := by rw [k.names]; simp_all [LowSt.withLam, LowSt.sec],
      names₁ := by rw [k.names]; simp_all [LowSt.withLam, LowSt.sec], names₂ := by rw [k.names]; simp_all [LowSt.withLam, LowSt.sec],
      lam := by rw [k.lam]; simp [LowSt.withLam], lines := fun _ => S.lines (by omega), commits := nofun, link := fun _ => link,
      trip := fun _ => tp P hP }
  case pool4 u t i id links p a u' hp st b =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (fun _ _ _ h => update_of_ne (ne h) ..)
      (fun _ _ _ => rfl) hs.coins (congrArg (update · _ _) hs.seen) (b.lists ▸ hs.tags) ⟨P, hP, ?_⟩
    have := S.made₀; have := S.made₁; have := S.made₂; have := S.names₀; have := S.names₂; have := S.lam
    exact { S with
      joined := b.joins ▸ S.joined, made₀ := by simp_all [LowSt.withName, LowSt.sec], made₁ := by simp_all [LowSt.withName, LowSt.sec],
      made₂ := by simp_all [LowSt.withName, LowSt.sec], names₀ := by simp_all [LowSt.withName, LowSt.sec],
      names₁ := by simp [LowSt.withName, LowSt.sec], names₂ := by simp_all [LowSt.withName, LowSt.sec],
      lam := by simp_all [LowSt.withName], lines := fun _ => S.lines (by omega), commits := nofun, link := fun _ => S.link (by omega),
      trip := fun _ => S.trip (by omega) }
  case pool5 u t i tr id id' sd p seed share commit u' t' hp st b k _ _ _ _ =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    have S := S.frame (s' := (u', t')) (.refl P) k.grows (b.joins ▸ List.Subset.refl _) (fun _ => by rw [k.made]) (fun _ => by rw [k.names])
      (by rw [k.lam])
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ h => (update_of_ne (ne h) ..).trans (by rw [k.made]))
      (fun _ _ _ _ => k.names ▸ rfl) (fun _ _ _ => k.lam ▸ rfl) (k.coins ▸ hs.coins) (k.seen hs.seen)
      (by rw [b.lists]; exact k.tags ▸ hs.tags) ⟨P, k.coins ▸ hP, ?_⟩
    have := S.made₀; have := S.made₁; have := S.names₀; have := S.names₁; have := S.names₂; have := S.lam
    exact { S with
      made₀ := by simp_all [LowSt.withMade, LowSt.sec], made₁ := by simp_all [LowSt.withMade, LowSt.sec],
      made₂ := by simp [LowSt.withMade, LowSt.sec], names₀ := by simp_all [LowSt.withMade, LowSt.sec],
      names₁ := by simp_all [LowSt.withMade, LowSt.sec], names₂ := by simp_all [LowSt.withMade, LowSt.sec],
      lam := by simp_all [LowSt.withMade], lines := fun _ => S.lines (by omega), commits := nofun, link := fun _ => S.link (by omega),
      trip := fun _ => S.trip (by omega) }
  case pool6 u t i tr id id' commits p a u' hp st own b =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (fun _ _ _ h => update_of_ne (ne h) ..)
      (fun _ _ _ => rfl) hs.coins (congrArg (update · _ _) hs.seen) (b.lists ▸ hs.tags) ⟨P, hP, ?_⟩
    have := S.made₀; have := S.made₁; have := S.made₂; have := S.names₀; have := S.names₁; have := S.lam
    exact { S with
      joined := b.joins ▸ S.joined, made₀ := by simp_all [LowSt.withName, LowSt.sec], made₁ := by simp_all [LowSt.withName, LowSt.sec],
      made₂ := by simp_all [LowSt.withName, LowSt.sec], names₀ := by simp_all [LowSt.withName, LowSt.sec],
      names₁ := by simp_all [LowSt.withName, LowSt.sec], names₂ := by simp [LowSt.withName, LowSt.sec],
      lam := by simp_all [LowSt.withName], lines := fun _ => S.lines (by omega), commits := fun _ => own,
      link := fun _ => S.link (by omega), trip := fun _ => S.trip (by omega) }
  case pool7 u t i id p n u' t' hp st hn b k _ =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    have S := S.frame (s' := (u', t')) (.refl P) g (b.joins ▸ List.Subset.refl _) (fun _ => congrFun k.made _) (fun _ => congrFun k.names _)
      (congrFun k.lam _)
    refine hs.move b.seats g (b.joins ▸ List.Subset.refl _) (fun _ _ _ _ => congrFun k.made _) (fun _ _ _ _ => congrFun k.names _)
      (fun _ _ _ => congrFun k.lam _) (fun id => congrFun k.coins id ▸ hs.coins id) (k.seen hs.seen)
      (fun id e => (congrFun k.tags id).trans (hs.tags id (b.lists ▸ e))) ⟨P, (congrFun k.coins id).trans hP, ?_⟩
    have h₁ : 1 ≤ n := by omega
    have h₃ : 3 ≤ n := by omega
    have h₅ : 5 ≤ n := by omega
    exact { S with
      made₀ := by simpa [st, h₁] using S.made₀, made₁ := by simpa [st, h₁] using S.made₁, made₂ := by simpa [st, h₅] using S.made₂,
      names₀ := S.names₀.trans (by dsimp only; omega), names₁ := S.names₁.trans (by dsimp only; omega),
      names₂ := S.names₂.trans (by dsimp only; omega), lam := by simpa [st, h₃] using S.lam, lines := fun _ => S.lines (by omega),
      commits := fun _ => S.commits (by omega), link := fun _ => S.link (by omega), trip := fun _ => S.trip (by omega) }
theorem Seated.closes {x : Mid Γ} {s s' : St Γ} (hs : Seated C s) (h : Closes C x s s') : Seated C s' := by
  have g := h.grows
  cases h
  case met u t i tr tr' id id' lines p tag T sd _ _ _ _ _ _ b _ =>
    refine hs.stay rfl g (List.Subset.refl _) rfl rfl rfl hs.coins hs.seen fun id₁ e => ?_
    by_cases k : id₁ = id
    · subst k; cases (update_self ..).symm.trans e
    · exact (congrFun b id₁).trans ((update_of_ne k ..).trans (hs.tags id₁ ((update_of_ne k ..).symm.trans e)))
  all_goals exact hs
theorem Seated.late {Qa Qr : ℕ} {x : Mid Γ} {s : St Γ} (hs : Seated C s) {r : x.Ans × St Γ}
    (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) : Seated C r.2 :=
  let ⟨_, a, b⟩ := step_of_mem C hs hr; (hs.step a).closes b

end Glaze.Game.Hybrid.Links
