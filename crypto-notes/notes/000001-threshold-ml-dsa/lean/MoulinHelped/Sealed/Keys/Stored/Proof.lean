import MoulinHelped.Sealed.Keys.Stored.Statement
import MoulinHelped.Sealed.Keys.Proof.Secret
import MoulinHelped.LateNames.Stored.Proof
/-! # Stored shares: the steps that read the final state, and the claims -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinHelped.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.LateNames (fixed_torn torn_mono tornAt)
variable {G : Setup} {W : Wire G}

def Seats.kept (s : Seats W) : Kept G :=
  (List.finRange G.n).flatMap fun i => if s.log.Corrupt i then [] else (s.desk i).records.map fun y => (i, y.1, y.2.1)
def Seats.Unpaired (s : Seats W) : Prop := ∃ i, ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, i ∉ G.members y.1.committee ∨
  ∃ j ≠ i, ¬ s.log.Corrupt j ∧ ∃ y' ∈ (s.desk j).records, y'.1 = y.1 ∧ ¬ ∃ h, y.2.2 j = some h ∧ y'.2.2 i = some h
def partedAt (_ : Unit) (s : Seats W) : X Bool := (fun b : Bool => decide (b = true ∧ Budget s.log ∧ Capped s.log)) <$> s.kept.torn
def unpairedAt (_ : Unit) (s : Seats W) : X Bool := pure (decide (s.Unpaired ∧ Budget s.log ∧ Capped s.log))
def nothing (G : Setup) : Pick G Unit := fun _ _ _ _ => .key 0 0
theorem mem_kept {g : Config (layered W)} {x} : x ∈ kept g ↔ ¬ g.log.Corrupt x.1 ∧ ∃ y ∈ (g.state x.1).2.records, (y.1, y.2.1) = x.2 := by
  simp only [kept, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨fun ⟨i, m⟩ => ?_, fun ⟨c, y, m, e⟩ => ⟨x.1, by rw [if_neg c]; exact List.mem_map.2 ⟨y, m, Prod.ext rfl e⟩⟩⟩
  split_ifs at m with c
  · cases m
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
  exact ⟨c, y, my, rfl⟩
theorem Seats.mem_kept {s : Seats W} {x} (m : x ∈ s.kept) : ¬ s.log.Corrupt x.1 ∧ ∃ y ∈ (s.desk x.1).records, (y.1, y.2.1) = x.2 := by
  simp only [Seats.kept, List.mem_flatMap, List.mem_finRange, true_and] at m
  obtain ⟨i, m⟩ := m
  split_ifs at m with c
  · cases m
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
  exact ⟨c, y, my, rfl⟩
theorem parted_opens (A) : risk W parted A ≤ (keyed G).chance ((worldBy W partedAt).run A) := by
  refine opens_by _ (fun g a c s e st => le_of_eq (congrArg (fun p => fixed g p true) ?_)) A
  have k : kept c = s.kept := by simp only [kept, Seats.kept, e, st]
  simp only [parted, partedAt, lifted, k, e, bind_pure_comp, Common.via_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem unpaired_opens (A) : risk W unpaired A ≤ (keyed G).chance ((worldBy W unpairedAt).run A) := by
  refine opens_by _ (fun g a c s e st => ?_) A
  have k (u : Unpaired c) : s.Unpaired := by simpa only [Unpaired, Seats.Unpaired, e, st] using u
  exact pure_le fun u => ⟨k u.1, e ▸ u.2⟩
theorem parted_fixed (o : (z : Ora) → z.Ans) (s : Seats W) :
    fixed o (partedAt () s) = .pure (decide ((s.kept.Torn fun ρ => o (.a ρ)) ∧ Budget s.log ∧ Capped s.log)) := by
  rw [partedAt, fixed_map, fixed_torn, PMF.pure_map]
  exact congrArg _ (decide_eq_decide.2 (by rw [decide_eq_true_eq]))
theorem parted_lost (o : (z : Ora) → z.Ans) (a : Unit) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (partedAt a s) true = 0 := by
  rw [parted_fixed]; exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
theorem unpaired_lost (o : (z : Ora) → z.Ans) (a : Unit) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (unpairedAt a s) true = 0 :=
  PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
/-- Each share on a desk is a share of the game. -/
theorem kept_low {w : Core.Both W} {m} (J : w.Inv m) : w.S.kept ⊆ w.z.2.stored := fun ⟨i, x⟩ mx => by
  obtain ⟨c, y, my, rfl⟩ := Seats.mem_kept mx
  have hi : i ∉ G.corrupt := fun u => c (J.static.log ▸ (J.static.bad i).2 u)
  obtain ⟨v, mv⟩ := Core.record_low J hi my
  exact (J.stores.game i hi y my).2 v mv ▸ mv
theorem parted_ends (o : (z : Ora) → z.Ans) (a : Unit) (w : Core.Both W) (m) (J : w.Inv m) :
    fixed o (partedAt a w.S) true ≤ fixed o (tornAt Win (nothing G true a w.d (pubs w.z)) w.z.2) true := by
  rw [parted_fixed, fixed_torn]; exact pure_le fun u => torn_mono (kept_low J) u.1
/-- A record lies in its committee, and names a key toward each other member. -/
theorem record_named {w : Core.Both W} {m} (J : w.Inv m) {i} (hi : i ∉ G.corrupt) {y} (my : y ∈ (w.S.desk i).records) :
    i ∈ G.members y.1.committee ∧ ∀ j ∈ G.members y.1.committee, j ≠ i → (y.2.2 j).isSome := by
  obtain ⟨-, o, v, H, a, -, wr, ring, -⟩ := J.stores.made i hi y my
  rw [Core.Both.wrote, Core.wrote] at wr
  split_ifs at wr with b
  have nb : ¬ isBatch o.t := fun c => b (by generalize o.t = t at c; cases t <;> first | rfl | cases c)
  obtain ⟨-, -, mem, -, -, -, com, -⟩ := Core.key_wrote nb a.2.2.1 (a.1 ▸ a.2.2.2.1) wr
  refine ⟨by rw [com, ← a.1]; exact mem, fun j mj ne => ?_⟩
  obtain ⟨κ, -, t⟩ := a.2.2.2.2.1
  have mate : j ∈ mates o.x.i o.t := by
    rw [com] at mj; rw [← a.1] at ne
    generalize o.t = t at nb mem mj
    cases t with
    | keygen ρ => exact Finset.mem_erase.2 ⟨ne, mj⟩
    | batch => exact (nb rfl).elim
    | reshare S k ρ => rw [mates, if_pos (show _ ∈ (Task.reshare S k ρ).receivers from mem)]; exact Finset.mem_erase.2 ⟨ne, Finset.mem_union_right _ mj⟩
  rw [ring]; dsimp only; rw [if_pos mj]
  have r := t.root
  generalize o.x.th = th at r
  cases r with
  | batch _ _ c => exact (b c).elim
  | key _ _ _ _ _ _ _ _ _ _ _ e => rw [e, ringAfter, if_pos mate]; rfl
theorem unpaired_ends (o : (z : Ora) → z.Ans) (a : Unit) (w : Core.Both W) (m) (J : w.Inv m) :
    fixed o (unpairedAt a w.S) true ≤ fixed o ((fun _ _ => pure false : Win → State G → X Bool) (nothing G true a w.d (pubs w.z)) w.z.2) true := by
  refine (PMF.pure_apply_of_ne _ _ fun u => ?_).trans_le zero_le
  obtain ⟨⟨i, c, y, my, bad⟩, -⟩ := of_decide_eq_true u.symm
  have clean {i} (c : ¬ w.S.log.Corrupt i) : i ∉ G.corrupt := fun u => c (J.static.log ▸ (J.static.bad i).2 u)
  have r := record_named J (clean c) my
  rcases bad with bad | ⟨j, ne, c', y', my', e, bad⟩
  · exact bad r.1
  obtain ⟨h, eh⟩ := Option.isSome_iff_exists.1 (r.2 j (e ▸ (record_named J (clean c') my').1) ne)
  exact bad ⟨h, eh, (J.stores.rings i (clean c) j (clean c') y my y' my' e.symm ne.symm).symm.trans eh⟩
open Core.Numbers in
/-- The test does not read the numbers. -/
theorem torn_renumbered {K : KeyRel} (F : Core.Numbers.Fair K) {l l' : Kept G} (h : List.Forall₂ (Sr K) l l') : l.torn = l'.torn := by
  have seeds : l.map (·.2.1.rho) = l'.map (·.2.1.rho) := by
    induction h with
    | nil => rfl
    | cons v _ ih => rw [List.map_cons, List.map_cons, ih, (F.same _ _ v.2.1).2.1]
  have there {x} (m : x ∈ l) : ∃ x' ∈ l', Sr K x x' := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem (h.length_eq ▸ hn), h.get hn _⟩
  have back {x'} (m : x' ∈ l') : ∃ x ∈ l, Sr K x x' := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem (h.length_eq.symm ▸ hn), h.get _ hn⟩
  have fits {A k z} {y y' : Party G × KeyInfo × Vals} (v : Sr K y y') : l.Fits A y.2.1 k z ↔ l'.Fits A y'.2.1 k z := by
    obtain ⟨e₀, -, e₂⟩ := F.same _ _ v.2.1
    unfold Kept.Fits; rw [e₀, e₂]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      forall₂_congr fun j _ => forall_congr' fun x => imp_congr_left ⟨fun m => ?_, fun m => ?_⟩
    · obtain ⟨⟨j', k', x'⟩, m', a, b, c⟩ := there m
      cases a; cases c; cases (F.iff _ _ _ _ b v.2.1).1.1 rfl; exact m'
    · obtain ⟨⟨j', k', x'⟩, m', a, b, c⟩ := back m
      cases a; cases c; cases (F.iff _ _ _ _ b v.2.1).1.2 rfl; exact m'
  have one {A : Shared.Gauss.Key → Mat} {x x' : Party G × KeyInfo × Vals} (v : Sr K x x') : (∃ k z, ∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → y.2.1.rho = x.2.1.rho ∧ l.Fits (A x.2.1.rho) y.2.1 k z) ↔
      ∃ k z, ∀ y ∈ l', y.2.1.keyNo = x'.2.1.keyNo → y.2.1.rho = x'.2.1.rho ∧ l'.Fits (A x'.2.1.rho) y.2.1 k z := by
    have e := (F.same _ _ v.2.1).2.1
    have both {k z} {y y' : Party G × KeyInfo × Vals} (u : Sr K y y') : (y.2.1.keyNo = x.2.1.keyNo → y.2.1.rho = x.2.1.rho ∧ l.Fits (A x.2.1.rho) y.2.1 k z) ↔
        (y'.2.1.keyNo = x'.2.1.keyNo → y'.2.1.rho = x'.2.1.rho ∧ l'.Fits (A x'.2.1.rho) y'.2.1 k z) := by
      rw [(F.iff _ _ _ _ u.2.1 v.2.1).2, fits u, e, (F.same _ _ u.2.1).2.1]
    exact exists_congr fun k => exists_congr fun z => ⟨fun a y' m => let ⟨y, my, u⟩ := back m; (both u).1 (a y my), fun a y m => let ⟨y', my, u⟩ := there m; (both u).2 (a y' my)⟩
  have all (A) : l.Torn A ↔ l'.Torn A :=
    ⟨fun ⟨x, m, n⟩ => let ⟨x', m', v⟩ := there m; ⟨x', m', mt (one v).2 n⟩, fun ⟨x', m', n⟩ => let ⟨x, m, v⟩ := back m'; ⟨x, m, mt (one v).1 n⟩⟩
  simp only [Kept.torn, seeds, all]
theorem parted_chain {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (risk W parted A) partedAt (nothing G) (tornAt Win) A :=
  ⟨parted_opens A, guarded_by A, Core.books_by parted_lost parted_ends (fun _ _ _ _ h _ => torn_renumbered h.ds.fair h.sr.stored) room hM,
    Naming.names_by G _, game_by _ _ A⟩
theorem unpaired_chain {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (risk W unpaired A) unpairedAt (nothing G) (fun _ _ => pure false) A :=
  ⟨unpaired_opens A, guarded_by A, Core.books_by unpaired_lost unpaired_ends (fun _ _ _ _ _ _ => rfl) room hM, Naming.names_by G _, game_by _ _ A⟩
theorem never (B : Adversary G Win) : (gameLate fun _ _ => pure false).chance B ≤ 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameLate, chance_on]
  refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).2 (.inl (le_antisymm ((lazy_le Ora.law _ (pure false) (pure false) 0 0 fun g => ?_).trans ?_) zero_le)))
  · simp only [Hop.play, fixed_bind, fixed_pure, PMF.bind_apply, PMF.pure_apply]
    simp
  · rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]; simp
theorem near_both {v : Gains} {M A} (room : Room G M) (few : M ≤ 2 ^ 64) (mono : Mono v) (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : let x := rootTerm v G (own G M) M; let e := addedTerm v G (own G M) M
    Near (risk W parted A) (G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146) x e ∧ Near (risk W unpaired A) 0 x e :=
  ⟨near_up (near_by (ten Core.toBooks) room few mono c0 hv hM (parted_chain room hM)) le_rfl (add_le_add (LateNames.storedConsistent G _ _ room.1) le_rfl),
    near_up (near_by (ten Core.toBooks) room few mono c0 hv hM (unpaired_chain room hM)) le_rfl (add_le_add (never _) le_rfl)⟩
theorem consistent_holds : Consistent := fun G W n M A room few a m => by
  intro e
  have u := near_both (W := W) room few (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
  rw [show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero]] at u
  simp only [Near, add_zero, zero_add] at u
  have e0 := added_nonneg G n (own G M) M
  exact ⟨(Real.sqrt_le_sqrt_iff (by positivity)).1 u.1, (Real.sqrt_le_sqrt_iff e0).1 u.2⟩
theorem consistentQuantum : ConsistentQuantum := fun G W n d k M A room few caps m =>
  near_both room few (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) m
theorem borne_by (hG : G.Ok) {e e' : ℕ → ℕ} (few : Bears G e e')
    (p : Config (layered W) → Prog (Oracle G) (Oracle.Ans G) Prop) (A) :
    risk W (fun _ g => do pure ((← p g) ∧ Forked g.log e e' ∧ Capped g.log)) A ≤ risk W (fun _ g => do pure ((← p g) ∧ Budget g.log ∧ Capped g.log)) A := by
  have := countable_oracle (G := G)
  rw [risk, risk, adv_eq', adv_eq']
  refine on_le _ (fun _ c c' => c = c' ∧ Steady c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, steady_start.support g y m⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  subst u
  simp only [_root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
  by_cases v : b ∧ Forked c.log e e' ∧ Capped c.log
  · simp [v.1, v.2.1, v.2.2, budget_of hG few s v.2.1]
  · simp [v]
theorem consistentBorne : ConsistentBorne := fun G W e e' A hG few => ⟨by
  have := borne_by (W := W) hG few (fun g => (· = true) <$> (kept g).torn.via fun z => .ask (.inl (.inl z)) .ret) A
  simp only [bind_map_left] at this; exact this, borne_by hG few (fun g => pure (Unpaired g)) A⟩

/-! ## The list and the log name the same sharings -/
theorem desk_logs (i) (q : Desk G) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y => ∀ r ∈ y.2.records, r ∈ q.records ∨ y.1.stored = some r.1 := by
  have still {y : Said G} {d : Desk G} (b : d.records = q.records) : ∀ r ∈ (y, d).2.records, r ∈ q.records ∨ (y, d).1.stored = some r.1 := fun r m => .inl (b ▸ m)
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret (still rfl)
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl)
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret (still rfl))
      fun _ => .ret (still rfl)
  · exact .ret (still (by split_ifs <;> rfl))
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun y _ => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret (still rfl)
    exact .ret fun z m => (List.mem_append.1 m).imp_right fun v => by rw [Option.mem_toList.1 v]; rfl
def Logs (c : Config (layered W)) : Prop := ∀ i, ∀ r ∈ (c.state i).2.records, ∃ run x z notes, .step i run x z notes ∈ c.log.events ∧ z.stored = some r.1
theorem logs_step (x) {c : Config (layered W)} (h : Logs c) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => Logs y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((layered W).step i run x v (c.state i)) 0 fun y => ∀ r ∈ y.2.2.records, r ∈ (c.state i).2.records ∨ y.1.1.stored = some r.1 :=
      Pay.map _ ((desk_logs (W := W) i (c.state i).2 x).via fun _ => Pay.free _)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret fun j r m => ?_
    have up {j r} (m : r ∈ (c.state j).2.records) :
        ∃ run' x' z notes, .step j run' x' z notes ∈ (c.log.add (.step i run x y.1 y.2)).events ∧ z.stored = some r.1 :=
      let ⟨_, _, _, _, a, b⟩ := h j r m; ⟨_, _, _, _, List.mem_cons_of_mem _ a, b⟩
    by_cases e : j = i
    · subst e
      simp only [update_self] at m
      exact (u r m).elim up fun v => ⟨_, _, _, _, List.mem_cons_self, v⟩
    · refine up (j := j) ?_
      rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state]; exact m
theorem keptIsStored : KeptIsStored := fun G W α o A y m i k => by
  refine ⟨fun ⟨run, x, w, l, e, s⟩ => ?_, fun ⟨v, mx⟩ => ?_⟩
  · have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : Held c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => Held y.2 := by
      induction p generalizing c with
      | ret a => exact h
      | draw q k ih => exact fun b _ => ih b c h
      | ask x k ih => exact Pay.bind (n := 0) (m := 0) (held_step x h) fun r u => ih r.1 r.2 u
    have : Pay (fun _ => 0) ((model W).play G.corrupt A) 0 fun y => Held y.2 :=
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => all _ _ fun _ _ _ _ _ v => by simp at v
    obtain ⟨c, r, mr, rfl, -⟩ := this.support o y m i run x w l e k s
    exact ⟨r.2.1, mem_kept.2 ⟨c, r, mr, rfl⟩⟩
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : Logs c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => Logs y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (logs_step x h) fun r u => ih r.1 r.2 u
  have e' : (model W).play G.corrupt A = start' W >>= fun z => (A z.1).serve (model W).answer z.2 := by
    simp only [Model.play, start', bind_map_left]
  have start : Pay (fun _ => 0) (start' W) 0 fun y => Logs y.2 :=
    .map _ (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ _ v => by cases v)
  obtain ⟨-, r, mr, er⟩ := mem_kept.1 mx
  rw [← show r.1 = k from congrArg Prod.fst er]
  exact (Pay.bind (n := 0) (m := 0) start fun z h => all (A z.1) z.2 h).support o y (e' ▸ m) _ r mr
end MoulinHelped.Sealed.Keys
