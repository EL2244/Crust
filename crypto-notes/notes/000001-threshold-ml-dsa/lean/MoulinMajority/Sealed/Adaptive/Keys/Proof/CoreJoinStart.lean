import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreRel
import MoulinMajority.Sealed.Adaptive.Keys.Proof.World
import MoulinMajority.Sealed.Adaptive.Keys.Proof.NodesSource
import MoulinMajority.Sealed.Adaptive.Proof.CoreTopStart
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Adaptive.Sealed.Core (leaves_at under_fallen)
variable {g : Fix G}

/-! ## The books around the adversary -/
section
variable {pick : Pick G α} {ver : Win → Stand G → X Bool}
theorem through_eq (same : Bool) (A) : through pick same (booked W A) () =
    Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve (translate same) {}) (Law.nest inFront (translate same))
      (fun f s => last pick f s same) A := by
  rw [through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]; rfl
theorem books_through' (A) : through pick false (booked W A) = (booksBy W pick).run A := funext fun _ => by
  rw [through_eq, ← aside_alone (booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl
abbrev Standing (G : Setup) := Dict G × Stand G × Shelf G × Used G
/-- The host of deeds. -/
abbrev deeds : (x : Deed G) → Standing G → Low G (x.Ans × Standing G) := Law.nest (translate true) codedStand
theorem coded_on (A) : (codedBy G ver).chance (through pick true (booked W A)) =
    (Game.on (belowLaw G) ((fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve deeds ({}, Stand.init, {}, [])) (Law.nest inFront deeds)
      fun f s => (last pick f (s.1, s.2.1) true).serve codedStand s.2.2 >>= fun r => down (ver r.1 r.2.1)).chance A := by
  rw [codedBy, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  rw [Hop.play, pure_bind, through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left,
    Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]; rfl
end
theorem fixed_down_top (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _

/-! ## From the game with falls to the game at the parties that have fallen -/
/-- Code of the books over the game with falls. -/
def lazies (g : Fix G) (p : Deeds G α) (σ : Standing G) : PMF (α × Standing G) := fixed g (p.serve deeds σ)
abbrev plainly (z : Stand G) : GameState G := (z.w, z.s)
theorem lazies_bind (p : Deeds G α) (f : α → Deeds G β) (σ) : lazies g (p >>= f) σ = (lazies g p σ).bind fun r => lazies g (f r.1) r.2 := by
  rw [lazies, Sessions.serve_bind', fixed_bind]; rfl
theorem lazies_fell (j : Party G) (d : Dict G) (z : Stand G) (u used) : lazies g (deed (.fall j)) (d, z, u, used) =
    .pure (if z.May j then (some (d.held true j (z.history j)), d, z.without j, u, used) else (none, d, z, u, used)) := by
  show fixed g ((_ <$> ((_ <$> down (pure _)) >>= _)) >>= _) = _
  split_ifs <;> rfl
theorem leaves_low {P : α → Prop} {p : Low G α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask x k ih => exact ih _ (h _)
theorem leaves_up {P : α → Prop} {p : Cells G α} (h : Leaves P p) : Leaves P (up p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
section
variable [Bad]
theorem host_fallen (x : Call G) (σ : Beside G) : ∀ r ∈ (fixed g (codedHost x σ)).support, σ.2.1.fallen.length ≤ r.2.2.1.fallen.length := fun r m => by
  rcases x with ⟨x | j, o⟩ | x | c
  · rw [codedHost, fixed_map] at m
    obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact le_rfl
  · cases (PMF.mem_support_pure_iff ..).1 m; simp
  · rw [codedHost, fixed_map] at m
    obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact leaves_low (leaves_up (under_fallen x σ.2.1)) q mq
  · cases c <;> cases (PMF.mem_support_pure_iff ..).1 m <;> exact le_rfl
theorem served_fallen (p : Calls G α) : ∀ σ, ∀ r ∈ (fixed g (p.serve codedHost σ)).support, σ.2.1.fallen.length ≤ r.2.2.1.fallen.length := by
  induction p with
  | ret a => exact fun σ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact le_rfl
  | draw q k ih => exact fun σ r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b σ r m
  | ask x k ih =>
    intro σ r m
    replace m : r ∈ ((fixed g (codedHost x σ)).bind fun q => fixed g ((k q.1).serve codedHost q.2)).support := (fixed_bind ..) ▸ m
    obtain ⟨q, mq, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (host_fallen x σ q mq).trans (ih _ _ r m)
end
theorem bridge (p : Calls G α) : ∀ (z : Stand G) u used, letI := Bad.of z.fallen; ∀ r ∈ (fixed g (p.serve codedStand (z, u, used))).support,
    r.2.1.falls = z.falls ∧ (r.1, plainly r.2.1, r.2.2) ∈ (fixed g (p.serve codedHost (plainly z, u, used))).support ∨
      ∃ r' ∈ (fixed g (p.serve codedHost (plainly z, u, used))).support, u.fallen.length + 2 ≤ r'.2.2.1.fallen.length := by
  induction p with
  | ret a => exact fun z u used r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact .inl ⟨rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih =>
    intro z u used r m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih b z u used r m).imp (And.imp_right fun v => (PMF.mem_support_bind_iff ..).2 ⟨b, mb, v⟩)
      fun ⟨r', v, l⟩ => ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨b, mb, v⟩, l⟩
  | ask x k ih =>
    intro z u used r m
    let _ := Bad.of z.fallen
    replace m : r ∈ ((fixed g (codedStand x (z, u, used))).bind fun q => fixed g ((k q.1).serve codedStand q.2)).support := (fixed_bind ..) ▸ m
    obtain ⟨q, mq, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [show fixed g ((Prog.ask x k).serve codedHost (plainly z, u, used)) =
      (fixed g (codedHost x (plainly z, u, used))).bind fun q => fixed g ((k q.1).serve codedHost q.2) from fixed_bind ..]
    have go {y} {z' : Stand G} {u' used'} (e : z'.falls = z.falls) (m : r ∈ (fixed g ((k y).serve codedStand (z', u', used'))).support)
        (v : (y, plainly z', u', used') ∈ (fixed g (codedHost x (plainly z, u, used))).support) :
        r.2.1.falls = z.falls ∧ (r.1, plainly r.2.1, r.2.2) ∈ ((fixed g (codedHost x (plainly z, u, used))).bind fun q => fixed g ((k q.1).serve codedHost q.2)).support ∨
          ∃ r' ∈ ((fixed g (codedHost x (plainly z, u, used))).bind fun q => fixed g ((k q.1).serve codedHost q.2)).support,
            u.fallen.length + 2 ≤ r'.2.2.1.fallen.length := by
      have := ih y z' u' used' r m
      rw [show z'.fallen = z.fallen from congrArg List.toFinset e] at this
      exact this.imp (fun w => ⟨w.1.trans e, (PMF.mem_support_bind_iff ..).2 ⟨_, v, w.2⟩⟩)
        fun ⟨r', w, l⟩ => ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨_, v, w⟩, (Nat.add_le_add_right (host_fallen x _ _ v) 2).trans l⟩
    rcases x with ⟨x | j, o⟩ | x | c
    · rw [codedStand, move_at, Functor.map_map, fixed_map] at mq
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 mq
      exact go (z' := { z with w := y.2.1, s := y.2.2, opened := z.opened ++ y.1.2 }) rfl m
        (by rw [codedHost, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩)
    · obtain ⟨r', v⟩ := (fixed g ((k none).serve codedHost (plainly z, { u with fallen := u.fallen ++ [j, j] }, used))).support_nonempty
      exact .inr ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, v⟩, by simpa using served_fallen _ _ r' v⟩
    · replace mq : q ∈ (fixed g ((fun r => (r.1, z, r.2, used)) <$> up (x.under false u))).support := mq
      rw [fixed_map] at mq
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 mq
      exact go rfl m (by rw [codedHost, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩)
    · cases c <;> cases (PMF.mem_support_pure_iff ..).1 mq <;> exact go rfl m ((PMF.mem_support_pure_iff ..).2 rfl)
/-- A run at the fallen parties that leaves no mark is a run of the game with falls. -/
theorem bridged {p : Deeds G α} {z : Stand G} {d u used a d' z' u' used'} {c : Bad} (ec : Bad.of z.fallen = c)
    (h : rights g p (d, plainly z, u, used) = .pure (a, d', z', u', used')) (l : u'.fallen.length < u.fallen.length + 2) :
    ∀ r ∈ (lazies g p (d, z, u, used)).support, ∃ z₁ : Stand G, r = (a, d', z₁, u', used') ∧ z₁.falls = z.falls ∧ plainly z₁ = z' := fun r m => by
  subst ec
  let _ := Bad.of z.fallen
  obtain ⟨q, mq, rfl⟩ : ∃ q ∈ (fixed g ((p.serve (translate true) d).serve codedStand (z, u, used))).support, (q.1.1, q.1.2, q.2) = r :=
    ⟨((r.1, r.2.1), r.2.2), by rw [serve_nest, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩, rfl⟩
  have one {r'} (v : r' ∈ (fixed g ((p.serve (translate true) d).serve codedHost (plainly z, u, used))).support) : r' = ((a, d'), z', u', used') := by
    have : (r'.1.1, r'.1.2, r'.2) ∈ (rights g p (d, plainly z, u, used)).support := (PMF.mem_support_map_iff ..).2 ⟨r', v, rfl⟩
    rw [h, PMF.mem_support_pure_iff] at this
    obtain ⟨⟨_, _⟩, _⟩ := r'; cases this; rfl
  rcases bridge _ z u used q mq with ⟨e, v⟩ | ⟨r', v, l'⟩
  · obtain ⟨⟨_, _⟩, z₁, _, _⟩ := q
    cases one v; exact ⟨z₁, rfl, e, rfl⟩
  · cases one v; exact (l.not_ge l').elim

/-! ## The machines over ideal seals -/
theorem mid_aside (p : X α) (s : Mid G) : fixed g ((aside' p).serve (mid W true true true) s) = (fixed (ora g) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _

/-! ## What is lost stays lost -/
/-- The logs only grow. -/
structure Longer (s s' : Mid G) : Prop where
  (seen : s.seen ⊆ s'.seen) (made : s.ring.made.Sublist s'.ring.made) (tried : s.ring.tried ⊆ s'.ring.tried) (rks : s.rks ⊆ s'.rks)
theorem Longer.refl (s : Mid G) : Longer s s := ⟨List.Subset.refl _, .refl _, List.Subset.refl _, List.Subset.refl _⟩
theorem Longer.trans {s s' s'' : Mid G} (h : Longer s s') (h' : Longer s' s'') : Longer s s'' :=
  ⟨List.Subset.trans h.1 h'.1, h.2.trans h'.2, List.Subset.trans h.3 h'.3, List.Subset.trans h.4 h'.4⟩
theorem Longer.apart {s s' : Mid G} (h : Longer s s') (a : s'.Apart) : s.Apart :=
  ⟨Seen.Apart.mono a.1 h.1, a.2.1.sublist (h.2.map _), fun c m v => a.2.2 c (h.2.subset m) (h.3 v)⟩
theorem Longer.clean {s s' : Mid G} (h : Longer s s') (a : s'.Clean) : s.Clean := fun x mx y my => a x (h.4 mx) y (h.4 my)
section
variable [Bad]
theorem longer_does (i : Party G) (x : Wish G) (s : Mid G) : Longer s (does W g true true true i x s).2 := by
  have r := Longer.refl s
  cases x with
  | old κ x => cases x with
    | hash | nonce => exact ⟨List.subset_cons_self .., r.2, r.3, r.4⟩
    | ora => exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact ⟨r.1, r.2, r.3, r.4⟩
    | seeds => rw [does_seeds]; split; exacts [r, ⟨r.1, r.2, r.3, r.4⟩]
    | runKey => rw [does_runKey]; unfold Mid.listed; split_ifs <;> first | exact r | exact ⟨r.1, r.2, r.3, List.subset_cons_self ..⟩
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | close l v S last m =>
      rw [does_close]; split
      · exact r
      · unfold Mid.closed; split; exacts [r, ⟨r.1, r.2, r.3, r.4⟩]
  | cts c => exact ⟨List.subset_cons_self .., r.2, r.3, r.4⟩
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _
    exacts [⟨r.1, List.sublist_append_left .., r.3, r.4⟩, r]
  | flow j h rid out =>
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h; obtain ⟨c, d, e'⟩ := (s.toChest.enter W i j h).judge_eq i j h rid
    rw [does_flow]; dsimp only [Mid.entered]; rw [e', e]; split_ifs <;> exact ⟨r.1, r.2, List.subset_append_left .., r.4⟩
  | wide u th => rw [does_wide]; split; exacts [r, ⟨r.1, r.2, r.3, r.4⟩]
theorem longer_runs (i : Party G) (p : Acts G α) (s : Mid G) : Longer s (lefts W g i p s).2 := by
  induction p generalizing s with
  | ret a => exact .refl s
  | draw q k ih => exact ih _ s
  | ask x k ih => rw [lefts, runs_ask]; exact (longer_does i x s).trans (ih _ _)
theorem apart_lefts (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts W g i p s).2.Apart) : s.Apart := (longer_runs i p s).apart h
theorem clean_lefts (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts W g i p s).2.Clean) : s.Clean := (longer_runs i p s).clean h
end
theorem longer_fell (s : Mid G) (j : Party G) : Longer s (s.fellAt g true j) :=
  ⟨List.Subset.refl _, .refl _, List.Subset.refl _, List.subset_append_right ..⟩
theorem longer_mid (x : Svc G) (s : Mid G) : Longer s (eval g (mid W true true true x s)).2 := by
  cases x with
  | ora | side | pk => exact .refl s
  | ask | more => rw [mid, eval_map]; exact .refl s
  | fall => rw [eval_fall]; dsimp only; split; exacts [.refl s, longer_fell ..]
  | wish i x =>
    rw [mid]; split
    exacts [.refl s, @longer_does G W g (Bad.of _) i x s]
theorem longer_served (p : Served G α) (s : Mid G) : ∀ r ∈ (fixed g (p.serve (mid W true true true) s)).support, Longer s r.2 := by
  induction p generalizing s with
  | ret a => exact fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact .refl s
  | draw q k ih => exact fun r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b s r m
  | ask x k ih =>
    intro r m
    replace m : r ∈ ((fixed g (mid W true true true x s)).bind fun q => fixed g ((k q.1).serve (mid W true true true) q.2)).support := (fixed_bind ..) ▸ m
    rw [fixed_eval g (noDraw_mid ..), PMF.pure_bind] at m
    exact (longer_mid x s).trans (ih _ _ r m)
theorem ran_add {w : Log (layered W)} {e t rid} (h : Ran w t rid) : Ran (w.add e) t rid :=
  let ⟨i, run, x, y, n, notes, m, u⟩ := h; ⟨i, run, x, y, n, notes, .tail _ m, u⟩
theorem budget_add {w : Log (layered W)} {e} (h : Budget (w.add e)) : Budget w := ⟨h.1.mono fun j m => by
    simp only [mem_filter, mem_univ, true_and] at m ⊢; exact .tail _ m, fun t rid r => by
  obtain ⟨j, mj, c, nd⟩ := h.2 t rid (ran_add r)
  exact ⟨j, mj, fun u => c (.tail _ u), nd.sublist (List.Sublist.filterMap _ (List.sublist_cons_self ..))⟩⟩
theorem capped_add {w : Log (layered W)} {e} (h : Capped (w.add e)) : Capped w :=
  ⟨(Set.ncard_le_ncard (by rintro _ ⟨ρ, r⟩; exact ⟨ρ, ran_add r⟩) (Set.toFinite _)).trans h.1,
    (Set.ncard_le_ncard (by rintro _ ⟨S, key, ρ, r⟩; exact ⟨S, key, ρ, ran_add r⟩) (Set.toFinite _)).trans h.2⟩
end MoulinMajority.Adaptive.Sealed.Keys.Core
