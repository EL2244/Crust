import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Base
/-! # The layer over the code of h, above a host below: an order in round 31 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View Draw Public follows honest)
open Graupel.Keygen.Whole.Mirror (bind_same)
open Graupel.Keygen.Links (Tools Seat Order Steps Part Peer among prim)
open Graupel.Keygen.Links.Trim (Near Calm)
open MoulinUnaided (shareBits shareBits_injective)
open Back.Gather (Low low known)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Ctx Λ} {f₀ : Draw} {e : Spare}
  {U : Back.Under T N F} {Pb : Public} {P : Stand} {C : Finset Party} {a : Seat Λ} {k : Desk Λ} {z z' : Solo} {n n' : Notes Λ} {g g' : Finset Party}
  {l l' : Option Tamper.Change} {i : Party} {x y : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key}
  {w : Vault Λ} {b : Seat Λ} {d : Digest}

/-- If the tests on the openings pass, the values of G are in the table and the opened values sum to 0. -/
theorem hear_post (a : Seat Λ) (tags r) (w : Vault Λ) (t) :
    ∀ u ∈ (lawWith (tables U Pb) ((a.hear N tags (.openings r)).serve (guarded N h call C e P) w) t).support, u.1.1 → r a.me = a.opening ∧
      (∀ j : Party, j.val < N → u.2.2 (.inl (Λ.sid a.hist.1, j, r j)) = some (u.1.2.opened j)) ∧
      ∑ j : Party with j.val < N, (partialInv shareBits ((a.vows j).2 - (u.1.2.opened j).2)).getD 0 = 0 := by
  intro u hu ok
  rw [Seat.hear, serve_seq] at hu
  obtain ⟨x, -, hu⟩ := mem_lawWith_seq.1 hu
  rw [serve_seq] at hu
  obtain ⟨y, hy, hu⟩ := mem_lawWith_seq.1 hu
  rw [mem_lawWith_pure.1 hu] at ok ⊢
  have hy' : (y.1.1, y.1.2, y.2) ∈ (lawWith (under (tables U Pb) (guarded N h call C e P))
      (each 128 fun j => if j.val < N then a.opened j (r j) else pure (some 0)) (x.1.2, x.2)).support := by
    rw [lawWith_serve] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact hz
  have one (j : Party) (s : Vault Λ × Low U × Notes Λ) : ∀ z ∈ (lawWith (under (tables U Pb) (guarded N h call C e P)) (a.opened j (r j)) s).support,
      ∃ v, z = (if v.1 = (a.vows j).1 then partialInv shareBits ((a.vows j).2 - v.2) else none,
        { s.1 with opened := update s.1.opened j v }, s.2.1, update s.2.2 (.inl (Λ.sid a.hist.1, j, r j)) (some v)) := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff ..).1
      ((lawWith_call (under (tables U Pb) (guarded N h call C e P)) (.inr (.G (Λ.sid a.hist.1, j, r j))) s) ▸ hv :)
    rw [guarded_hash] at hv'
    obtain ⟨v'', hv'', rfl⟩ := mem_lawWith_map.1 hv'
    exact ⟨v''.1, by rw [(mem_read hv'').1]⟩
  have all := each_post (fun (j : Party) (o : Option Moulin.F) (s : Vault Λ × Low U × Notes Λ) => if j.val < N then
      s.2.2 (.inl (Λ.sid a.hist.1, j, r j)) = some (s.1.opened j) ∧
        ∀ v ∈ o, partialInv shareBits ((a.vows j).2 - (s.1.opened j).2) = some v else o = some 0)
    (fun j s z hz => by
      split_ifs at hz ⊢
      · obtain ⟨v, rfl⟩ := one j s z hz
        simp only [update_self, true_and]
        split_ifs; exacts [fun _ => id, nofun]
      · rw [mem_lawWith_pure.1 hz])
    (fun j j' ne o s q z hz => by
      split_ifs at q hz ⊢
      · obtain ⟨v, rfl⟩ := one j' s z hz
        dsimp only
        rwa [update_of_ne ne, update_of_ne fun m => ne (congrArg (·.2.1) (Sum.inl.inj m))]
      · rwa [mem_lawWith_pure.1 hz]
      all_goals exact q) _ _ hy'
  obtain ⟨own, -, some', sum⟩ := ok
  refine ⟨own, fun j lt => ((if_pos lt).mp (all j)).1, ?_⟩
  rw [← sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have q := all j
  split_ifs at q ⊢
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (some' j)
    rw [q.2 v hv]; exact (congrArg (·.getD 0) hv).symm
  · exact (congrArg (·.getD 0) q).symm
/-- What the last step leaves and reads. -/
theorem core_post {r s t} {w : Vault Λ} {z u} (hu : u ∈ (lawWith (tables U Pb) (core N h e C P a r s t w) z).support) :
    Holds Pb z u.2 ∧ Same w u.1.2 .names ∧ Same w u.1.2 .given ∧ Same w u.1.2 .pad ∧ ∀ y ∈ u.1.1, cutTo N r a.me = a.opening ∧
      (∀ j : Party, j.val < N → u.2.2 (.inl (Λ.sid a.hist.1, j, cutTo N r j)) = some (u.1.2.opened j)) ∧
      ∑ j : Party with j.val < N, (partialInv shareBits ((a.vows j).2 - (u.1.2.opened j).2)).getD 0 = 0 := by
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
  exact ⟨own, fun j lt => g₂.2 _ _ (g₁.2 _ _ (cells j lt)), sum⟩
variable (T N h) in
/-- What the points of the other dealers give at each place. -/
def beyond (k : Desk Λ) : Base Λ (Party → RQ) := (fun y j => coefficientElement (∑ i, y i j : Point).1) <$>
  among (fun i => i ≠ h ∧ i.val < T ∧ (k.said i 24).isSome) fun i => Keygen.Whole.through T N i (k.seats i).draw.dealt <$>
    among (· ∈ follows T N i) fun j => Prod.fst <$> k.vault.real N call k.fallen (.inr (.point i j true (k.seats i).dealt))
theorem spread_eq (k : Desk Λ) (u) : (RoundsBack.spread T N call k (· ≠ h) u : Base Λ _) =
    (fun v j => if j ∈ honest N k.fallen then u j else v j) <$> beyond T N h k := by
  rw [beyond, Functor.map_map]; rfl
theorem spread_veiled (u) : (RoundsBack.spread T N call (veiled h k x y L) (· ≠ h) u : Base Λ _) =
    (fun v j => if j ∈ honest N k.fallen then u j else v j) <$> beyond T N h k := by
  rw [spread_eq]
  refine congrArg (_ <$> _ <$> each 128 ·) (funext fun i => ?_)
  by_cases q : i ≠ h ∧ i.val < T ∧ (k.said i 24).isSome
  swap
  · exact (if_neg q).trans (if_neg q).symm
  refine (if_pos q).trans (Eq.trans ?_ (if_pos q).symm)
  beta_reduce
  rw [veiled_seats, veil, if_neg q.1]
  refine congrArg (_ <$> each 128 ·) (funext fun j => ?_)
  by_cases u : j ∈ follows T N i
  · exact (if_pos u).trans (Eq.trans ((congrArg _ (real_regive ..)).trans (Functor.map_map ..)) (if_pos u).symm)
  · exact (if_neg u).trans (if_neg u).symm
theorem reads_spread (k : Desk Λ) : Calm Reads (beyond T N h k) :=
  calm_map _ (Near.each fun _ => calm_ite (calm_map _ (Near.each fun _ => calm_ite (calm_map _ (reads_real ..)) trivial)) trivial)
section
variable (o : Tied T N h f₀ P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
  (r : (k.seats i).round = 31) (hi : i ∈ honest N k.fallen) (ends : Ends (k.seats i) b)
  (names : Same k.vault w .names) (given : Same k.vault w .given) (pad : Same k.vault w .pad)
include o points r hi ends names given pad in
/-- All parts of the relation but the states of signing. -/
theorem tied_store (grows : ∀ z y, n z = some y → n' z = some y) (hz : z' = { z with changed := true }) (y')
    (G : ∀ j ∈ honest N k.fallen, (k.said j 31).isSome) {l₁} :
    Tied T N h f₀ P (stored k i b w d, g, l₁) (veiled h (stored k i b w d) x y' L) (m, K, z', g', l₁) n' := by
  subst hz
  have order := o.order; have sync := o.sync.holds grows
  dsimp only at order sync
  have other {j} (q : j ≠ i) : (stored k i b w d).seats j = k.seats j := update_of_ne q ..
  have ne {j} (q : ((stored k i b w d).seats j).round ≠ 32) : j ≠ i := by
    rintro rfl; exact q (stored_round ends)
  have ne' {j u} (q : ((stored k i b w d).seats j).round ≤ u) (p : u < 32 := by omega) : j ≠ i := ne (by omega)
  have early (q : k.named = false) : (stored k i b w d).seats h = k.seats h := other (by rintro rfl; have := order.waits q; omega)
  have listed : (L i).isSome := points.late i 31 (by omega) (by rw [← r, order.now i (by omega) (by omega)]; rfl)
  have later (ι) (a : 24 ≤ ι) (c : ((stored k i b w d).said h ι).isSome) : k.dealt := by
    by_cases s : h = i
    · subst s; exact order.later 31 (by omega) (by rw [← r, order.now h (by omega) (by omega)]; rfl)
    · rw [show (stored k i b w d).said h = k.said h from update_of_ne s ..] at c; exact order.later ι a c
  refine ⟨o.safe, o.fallen, o.named, rfl, ⟨fun j => (stored_field ends (·.me) ends.me j).trans (order.me j),
      fun q => (congrArg Seat.round (early q)).trans (order.waits q), fun j ι v q => ?_, fun j a c => ?_, fun j q => ⟨?_, rfl⟩, fun j hj q => ?_, ?_,
      fun j => (congrFun (congrArg (·.2.2) names) j).trans_subset (order.out j), later⟩,
    ⟨_, y', L, rfl, fun j a c => ?_, fun j ι a c => ?_, fun j v q => ?_, fun j a c => ?_, fun a => ?_, points.before, fun u j hj => ?_⟩,
    ⟨sync.draw, sync.held.trans (stored_field ends (·.held) ends.held h).symm, sync.lift,
      fun q => ⟨(sync.fresh q).1, (congrArg Seat.view (early q)).trans (sync.fresh q).2⟩, rfl,
      fun q => ?_, fun q => ?_, fun a c => ?_, fun a c => ?_, fun v q => ?_, fun v q => ?_,
      fun q => ⟨(sync.poly q).1, (stored_field ends (·.draw) ends.draw h).trans (sync.poly q).2⟩⟩,
    o.games.log, fun _ _ j hj => by rw [stored_said ends j (by omega)]; exact G j hj⟩
  · by_cases s : j = i
    · subst s
      have up : ((stored k j b w d).seats j).round = 32 := stored_round ends
      dsimp only at up ⊢
      by_cases u : ι = 32
      · omega
      · have := order.range j ι v ((stored_said ends j u).symm.trans q); omega
    · rw [other s]; exact order.range j ι v ((congrFun (update_of_ne s ..) ι).symm.trans q)
  · have s := ne' c; rw [other s] at a c ⊢; exact (stored_said ends j (by omega)).trans (order.now j a c)
  · by_cases s : j = i
    · exact s ▸ (mem_honest.1 hi).1
    · rw [other s] at q; exact (order.stored j q).1
  · have s := ne' q.le
    rw [stored_said ends h (by omega), stored_field ends (·.vow) ends.vow h]; rw [other s] at q ⊢; exact order.listed j hj q
  · rw [stored_said ends h (by omega)]; exact order.dealt
  · have s := ne' c; rw [other s] at a c; exact points.early j a c
  · by_cases s : j = i
    · exact s ▸ listed
    · exact points.late j ι a (by rwa [show (stored k i b w d).said j = k.said j from update_of_ne s ..] at c)
  · obtain ⟨a1, a2, a3, a4⟩ := points.got j v q
    rw [stored_said ends h (by omega), stored_field ends (·.points) ends.points j]
    exact ⟨a1, a2, a3, fun s => by have t := ne' s.le; rw [other t] at s ⊢; exact a4 s⟩
  · rw [stored_field ends (·.points) ends.points j]; exact points.other j a c
  · have s : h ≠ i := by rintro rfl; rw [a] at listed; cases listed
    rw [other s]; exact points.own a
  · exact (congrFun given j).trans (points.after u j hj)
  · have s := ne' q.le; rw [other s] at q ⊢; exact sync.masks q
  · rw [stored_field ends (·.draw) ends.draw h]
    by_cases s : h = i
    · exact sync.errors (by rw [s]; omega)
    · rw [other s] at q; exact sync.errors q
  · have s := ne c; rw [other s] at a c ⊢; exact sync.round a c
  · have s := ne' c; rw [other s] at a c ⊢; exact sync.view a c
  · exact sync.list v ((stored_said ends h (by omega)).symm.trans q)
  · rw [stored_field ends (·.opening) ends.opening h, stored_field ends (·.vow) ends.vow h, stored_field ends (·.held) ends.held h,
      show (stored k i b w d).vault.pad = k.vault.pad from pad]
    exact sync.last v ((stored_said ends h (by omega)).symm.trans q)
include o r hi in
/-- Once a party passes its last tests and the guard, the game with one party takes the change. -/
theorem ready (fit : Plays.Fit T N h) (none : k.handle = none) {ρ : Party → Digest}
    (echo : k.said h 31 = some ((k.seats i).hist, (k.seats i).view)) (own : ρ h = (k.seats h).opening)
    (grows : ∀ z y, n z = some y → n' z = some y) (cell : n' (.inl (Λ.sid (k.seats i).hist.1, h, ρ h)) = some (w.opened h))
    (bound : ∀ j, Peer N h j → (partialInv shareBits (((k.seats i).vows j).2 - (w.opened j).2)).getD 0 = k.commits j)
    (sum : ∑ j : Party with j.val < N, (partialInv shareBits (((k.seats i).vows j).2 - (w.opened j).2)).getD 0 = 0) :
    z.Ready N h ∧ z.view = { (k.seats i).view with commits := update k.commits h k.vault.pad } := by
  obtain ⟨round, sent, set⟩ := o.sync.last _ echo
  dsimp only at round sent set
  have view : z.view = { (k.seats i).view with commits := update k.commits h k.vault.pad } := by unfold Solo.view; rw [round, sent]; rfl
  refine ⟨⟨by rw [show z.changed = _ from o.sync.changed]; dsimp only; rw [none]; nofun, round, ?_⟩, view⟩
  have mem : h ∈ ({j | j.val < N} : Finset Party) := mem_filter.2 ⟨mem_univ _, fit.2.2.trans_le fit.1⟩
  rw [own] at cell
  rw [← add_sum_erase _ _ mem, Option.some.inj (cell.symm.trans (grows _ _ set)), (o.order.listed i hi r).2, sub_sub_cancel,
    partialInv_left shareBits_injective, Option.getD_some, add_assoc] at sum
  rw [view, show z.held = _ from o.sync.held]
  refine Eq.trans (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (update_self ..) (sum_congr ?_ fun j hj => ?_))) sum
  · ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
  · exact (update_of_ne (ne_of_mem_erase hj) ..).trans (bound j ⟨(mem_filter.1 (mem_of_mem_erase hj)).2, ne_of_mem_erase hj⟩).symm
end
theorem stores : Stores := by
  rintro Λ T N h loads E F f₀ e P fit - - i o U Pb d₀ b₀ o₀ ⟨k, g, l⟩ _ ⟨m, K, z, g', l'⟩ t - - tied (r : (k.seats i).round = 31)
  obtain ⟨x, y, L, rfl, points⟩ := tied.cover
  dsimp only at points
  rw [middle_order, serving_order]
  show Coupled (Alike (α := Option Keygen.Links.Message) T N h U P f₀) 1 0 _ (lawWith (tables U Pb) (if i ∉ honest N k.fallen then _ else _) t)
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
  obtain ⟨own, cells, sum⟩ := post u rfl
  rw [me] at own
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
    rw [if_neg (by simp), if_neg (by show ¬ k.handle.isSome; simp [hd]), serve_seq, serve_keys, keys_veiled, bind_map_left,
      lawWith_seq, lawWith_seq]
    refine bind_same _ fun v hv => ?_
    have more := holds_law (reads_keys ..) _ v hv
    have dealt : k.dealt = true := tied.order.later 31 (by omega) (by dsimp only; rw [said h lead]; rfl)
    rw [serve_seq, serve_change, spread_veiled, spread_eq k, bind_map_left, bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
    refine bind_same _ fun v' hv' => ?_
    have most := holds_law (reads_spread k) _ v' hv'
    rw [if_pos go]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    have := tied_store (d := (last N (k.seats i) ρ s).group) tied points r hi ends names given pad ((grown.trans more).trans most).2 rfl y
      (fun j hj => by rw [said j hj]; rfl) (l₁ := some (Ctx.change ⟨d₀, b₀, o₀, veiled h k x y L⟩ (k.seats i).view (fun j =>
        (if j ∈ honest N k.fallen then coefficientElement fun n => (k.seats i).view.opened (.ok n) + (k.seats j).points.1 n else v'.1 j) +
          if j ∈ honest N k.fallen then 0 else coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1) v.1
        (last N (k.seats i) ρ s).group))
    dsimp only
    rw [desk]
    simp only [update_self, veil_view, veiled_seats, veil_points]
    convert this using 6
    rw [table]
    refine congrArg (Ctx.change _ _ · _ _) (funext fun j => ?_)
    by_cases hj : j ∈ honest N k.fallen
    · obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (points.late j 31 (by omega) (by rw [said j hj]; rfl))
      obtain ⟨zero, -, sum, -⟩ := points.got j Y hY
      rw [if_pos hj, if_pos hj, if_pos hj, add_zero]
      refine (map_add coefficientElement _ _).symm.trans (congrArg _ (funext fun a => ?_))
      rw [sum (mem_honest.1 hj).2, Solo.point, show z.lift = 0 from tied.sync.lift]
      simp only [Pi.add_apply, Prod.fst_add, Prod.fst_sub, Pi.sub_apply, zero, Pi.zero_apply, Prod.fst_zero, last, Seat.after]
      ring
    · have draw : (k.seats h).draw = f₀ := (tied.sync.poly dealt).2
      rw [if_neg hj, if_neg hj, if_neg hj, add_comm, Solo.point, show z.lift = 0 from tied.sync.lift, Pi.zero_apply, add_zero, draw,
        show z.given = _ from (tied.sync.poly dealt).1]
      exact congrArg (fun u : Party → Point => _ + coefficientElement (u j).1) (Keygen.Links.Deal.through_congr _ fun j' hj' =>
        (points.after dealt j' ⟨(mem_filter.1 hj').2.1, (mem_filter.1 hj').2.2.1⟩).symm)
  · obtain rfl : (last N (k.seats i) ρ s).group = d := bound.1 d hd
    rw [if_pos (by simp), if_pos (by show k.handle.isSome; simp [hd])]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    have := tied_store (z' := z) (d := (last N (k.seats i) ρ s).group) tied points r hi ends names given pad grown.2
      (by rw [← show z.changed = true from tied.sync.changed.trans (by dsimp only; rw [hd]; rfl)]) y
      (tied.games.after _ hd) (l₁ := l)
    have e₁ := desk k.handle
    dsimp only at e₁ ⊢
    erw [e₁]
    have e₂ : moved k i (last N (k.seats i) ρ s) w = stored k i (last N (k.seats i) ρ s) w (last N (k.seats i) ρ s).group := by
      unfold moved stored; rw [← hd]
    rw [hd, e₂, show l' = l from tied.record]
    exact this
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
