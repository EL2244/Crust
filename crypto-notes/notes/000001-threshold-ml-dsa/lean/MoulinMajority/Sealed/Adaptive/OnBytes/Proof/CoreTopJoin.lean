import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTopLast
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTopSound
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTally
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFrame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFine
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac avg_swap serve_bind')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal

/-- The relation at the table g, with room for m more steps. -/
def Linked (g : Fix G) (m : ℕ) (s : Seats D × Mid G) (t : Books D × Stand G × Shelf G) : Prop := ∃ fedX opened,
  @Both.Inv (at' s.2.vault.fallen) G V D ⟨g, s.1, s.2, t.1, flat t.2.1, t.2.2, fedX, opened⟩ m ∧
  Both.Fine ⟨g, s.1, s.2, t.1, flat t.2.1, t.2.2, fedX, opened⟩ ∧ t.2.1.falls = s.2.vault.fallen ∧
  Tallied t.2.1 ∧ ∀ i, (s.1.desk i).Drew i s.2.vault
/-- A hash has collided, the budget is broken, or an input came as read. -/
def Lost (s : Seats D × Mid G) : Prop := ¬ (RawApart s.2.seen ∧ Budget s.1.log ∧ Fed s.1.log)
theorem fed_add {L : Log (layered D)} {e} (h : Fed (L.add e)) : Fed L := fun i run p x y n m => h i run p x y n (.tail _ m)
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z
  all_goals first | exact countable_oracle (.inr x) | exact countable_oracle (G := G) (.inl z) | infer_instance
theorem both_le (p : PMF Bool) (c : Bool) : (p.bind fun b => .pure (b && c)) true ≤ p true := by
  cases c
  · simp
  · simp
theorem le_avg {c : ℝ≥0∞} {q : PMF α} {F : α → ℝ≥0∞} (h : ∀ r ∈ q.support, c ≤ F r) : c ≤ avg q F := (avg_const q c).ge.trans (avg_le_avg h)
theorem left_step {g : Fix G} {S : Seats D} {s : Mid G} {i} (run x) (hi : ¬ S.log.Corrupt i → i ∉ s.vault.fallen) (dr : (S.desk i).Drew i s.vault) :
    letI := at' s.vault.fallen; fixed g (Law.nest moving' (mid true true) (.step i run x) (S, s)) =
    if ¬ S.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ S.log.Started i run t) then
      let y := lefts g i ((S.desk i).step i D (mine S.recs i) x) s
      .pure (some (y.1.1, []), ⟨S.log.add (.step i run x y.1.1 []), S.recs, update S.desk i y.1.2⟩, y.2)
    else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs with c
  · rw [serve_map', fixed_map, fixed_map, mid_desk (now := at' s.vault.fallen) (n := rfl) (hi := hi c.1) (h := dr), PMF.pure_map, PMF.pure_map]
  · rfl
theorem left_ask (g : Fix G) (S : Seats D) (s : Mid G) (y) : letI := at' s.vault.fallen
    fixed g (Law.nest moving' (mid true true) (.oracle (.inr y)) (S, s)) = .pure (s.askAt g true y, S, s) := by
  let _ := at' s.vault.fallen
  show fixed g (_ <$> ((_ <$> s.ask true y) >>= _)) = _
  rw [bind_map_left, fixed_map, fixed_bind, fixed_eval g (noDraw_ask ..), PMF.pure_bind]; exact PMF.pure_map ..
theorem left_fall (g : Fix G) {S : Seats D} (s : Mid G) {j} (c : ¬ S.log.Corrupt j) : fixed g (Law.nest moving' (mid true true) (.corrupt j) (S, s)) =
    .pure (some ((mine S.recs j, s.vault.ring j), {}), { S with log := S.log.add (.corrupt j) },
      if j ∈ s.vault.fallen then s else { s with vault := s.vault.fellAt g j }) := by
  rw [Law.nest, moving', if_neg c]
  show fixed g (_ <$> (mid true true (.fall j) s >>= _)) = _
  rw [fixed_map, fixed_bind, fixed_eval g (noDraw_mid ..), eval_fall, PMF.pure_bind]; exact PMF.pure_map ..
theorem stays_lost (g : Fix G) (x : Threshold.Move (layered D)) (s : Seats D × Mid G) (d : Lost s) :
    ∀ r ∈ (fixed g (Law.nest moving' (mid true true) x s)).support, Lost r.2 := fun r mr u => by
  obtain ⟨S, s⟩ := s
  have mr₀ := mr
  rw [Law.nest, fixed_map] at mr₀
  obtain ⟨q, mq, eq⟩ := (PMF.mem_support_map_iff ..).1 mr₀
  refine d ⟨RawApart.mono u.1 (eq ▸ seen_served _ _ q mq), ?_⟩
  cases x with
  | oracle y =>
    rcases y with y | y
    · cases (PMF.mem_support_pure_iff ..).1 mr; exact u.2
    · rw [left_ask] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact u.2
  | corrupt j =>
    by_cases c : S.log.Corrupt j
    · rw [Law.nest, moving', if_pos c] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact u.2
    · rw [left_fall g s c] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact ⟨budget_add u.2.1, fed_add u.2.2⟩
  | ideal _ y => exact y.elim
  | step i run y =>
    subst eq
    rw [moving'] at mq; split_ifs at mq
    · rw [serve_map', fixed_map] at mq
      obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mq; exact ⟨budget_add u.2.1, fed_add u.2.2⟩
    · cases (PMF.mem_support_pure_iff ..).1 mq; exact u.2
theorem falling_eq (j : Party G) (b : Books D) : (falling j).run b = fell j >>= fun y => y.elim (pure (none, b)) fun y => (afterFall j y).run b := by
  have lift {γ δ : Type} (p : Calls G γ) (f : γ → Deed D δ) (c : Books D) : ((liftM p : Deed D γ) >>= f).run c = p >>= fun a => (f a).run c :=
    (StateT.run_bind ..).trans (LawfulMonad.bind_assoc p (fun a => pure (a, c)) _)
  show ((liftM (fell j) : Deed D _) >>= _).run b = _
  rw [lift]
  refine congrArg (fell j >>= ·) (funext fun y => ?_)
  cases y with
  | none => rfl
  | some y =>
    have gets {δ : Type} (f : Books D → Deed D δ) (c : Books D) : (get >>= f).run c = (f c).run c := rfl
    rw [Option.elim, afterFall, gets, stocking, LawfulMonad.bind_assoc, gets]
    show ((liftM (@settling G V D b (at' b.vault.fallen) j y) : Deed D _) >>= _).run b = _
    simp only [telling, closing, ripening, lift, Vault.fell, LawfulMonad.bind_assoc, pure_bind]
    rfl
theorem start_inv {g : Fix G} {K : Keys G} {z : Stand G} {keep : KeyInfo → Bool} {v : V} {m} (dr : Driven z)
    (room : z.w.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads z.w + m ≤ G.maxBatches ∧ spent z.s + 32 * m ≤ G.maxAttempts) :
    @Both.Inv (at' z.falls) G V D ⟨g, ⟨⟨((z.s.stored.filter (keep ·.2.1)).map (·.2.1), v), z.falls.map .corrupt⟩, z.s.stored.filter (keep ·.2.1), fun _ => {}⟩,
      { vault := { keys := K, fallen := z.falls } }, { log := ⟨(((pubs (flat z)).filter (keep ·.2)).map (·.2), v), z.falls.map .corrupt⟩, kept := (pubs (flat z)).filter (keep ·.2), vault := { keys := K, fallen := z.falls } }, flat z, { fallen := z.falls }, fun _ => [], 0⟩ m := by
  let _ := at' z.falls
  have e₁ : (z.s.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs (flat z)).filter (keep ·.2)).map (·.2) := by simp [pubs, List.filter_map, comp_def]
  refine ⟨{ log := congrArg (fun x => (⟨(x, v), _⟩ : Log (layered D))) e₁, bad := fun i => by simp [Log.Corrupt]
            mute := fun i run y ⟨x, o, l, m, _⟩ => by simp at m
            pub := rfl, kept := by simp [pubs, List.filter_map, comp_def], keep := ⟨keep, rfl⟩, good := dr.good, room := room, shown := rfl, vault := rfl
            fallen := fun i => mem_at.symm, stock := ⟨rfl, nofun, nofun⟩, draws := nofun, armed := fun _ => ⟨rfl, nofun⟩, seen := nofun, sown := nofun
            signed := fun τ m S key K ts msg past e ne => (ne (dr.shut τ m ⟨S, key, K, by rw [e]⟩ _ (by rw [e]; rfl))).elim },
    ?_, ?_, ?_, ?_, ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
  all_goals constructor <;> intros <;> simp_all [Mid.Gave, Books.Gave, Both.Spoke]
theorem link_first {n₀ M₀ S₀ M} (hG : G.Fit) (room : Room D.driver n₀ M₀ S₀ M) (g : Fix G) (F F') (h : ∀ i s t, Linked g M s t → F (i, s) ≤ F' (i, t)) :
    avg (fixed g (((fun K => ((), { vault := { keys := K } })) <$> sample (unif (Keys G)) : Low G (Unit × Mid G)) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve (mid true true) y.2)) F ≤
    avg (fixed g (pure ((), Stand.init, ({} : Shelf G)) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve (lazyHost false) y.2)) F' := by
  have dv := driven_room hG (ora g) room
  let Φ (y : (V × (KeyInfo → Bool)) × Stand G) (K : Keys G) : ℝ≥0∞ := let l := y.2.s.stored.filter (y.1.2 ·.2.1)
    F (((l.map (·.2.1), y.1.1), fun i => ((y.2.falls.map fun i => (i, Vault.ring { keys := K } i)).lookup i).map fun k => ((l.map fun y => (y.1, y.2.1, 0), k), {})),
      ⟨⟨(l.map (·.2.1), y.1.1), y.2.falls.map .corrupt⟩, l, fun _ => {}⟩, { vault := { keys := K, fallen := y.2.falls } })
  have L (K : Keys G) : avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve (mid true true) { vault := { keys := K } })) F =
      avg (fixed (ora g) (D.driver.serve Stand.answer .init)) (Φ · K) := by
    rw [Sessions.mean_map, opening', serve_bind', Sessions.mean_bind, mid_aside, avg_map]
    refine le_antisymm (avg_le_avg fun y my => le_of_eq ?_) (avg_le_avg fun y my => ge_of_eq ?_)
    all_goals
      show avg (fixed g (Prog.serve _ (List.mapM _ y.2.falls >>= _) _)) _ = _
      rw [serve_bind', mid_falls K y.2.falls [] (dv y my).1.once]; exact avg_pure ..
  let Ψ (y : (V × (KeyInfo → Bool)) × Stand G) (K : Keys G) : ℝ≥0∞ :=
    let kept := (pubs (flat y.2)).filter (y.1.2 ·.2); let k : Vault G := { keys := K, fallen := y.2.falls }
    F' (((kept.map (·.2), y.1.1), fun i => if i ∈ y.2.falls then some ((kept.map fun y => (y.1, y.2, 0), k.ring i), {}) else none),
      { log := ⟨(kept.map (·.2), y.1.1), y.2.falls.map .corrupt⟩, kept := kept, vault := k }, y.2, { fallen := y.2.falls })
  have R : avg (fixed g (pure ((), Stand.init, ({} : Shelf G)) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve (lazyHost false) y.2)) F' =
      avg (fixed (ora g) (D.driver.serve Stand.answer .init)) fun y => avg (unif (Keys G)) (Ψ y) := by
    rw [pure_bind, Sessions.mean_map]
    show avg (lazies g (D.driver.serve noting (Stand.init (G := G)).falls >>= _) _) _ = _
    rw [lazies_bind, lazies_noting, PMF.bind_map]
    refine (avg_bind ..).trans (congrArg (avg _) (funext fun y => ?_))
    refine (avg_bind ..).trans (congrArg (avg _) (funext fun K => ?_))
    show avg (lazies g (List.mapM _ y.2.falls >>= _) (y.2, {})) _ = _
    rw [lazies_bind, lazies_falls, PMF.pure_bind]; exact avg_pure ..
  rw [R, Sessions.mean_bind, Sessions.mean_map, Sessions.mean_sample]
  simp only [L]
  rw [avg_swap (fixed _ _)]
  refine avg_le_avg fun K _ => avg_le_avg fun ⟨⟨v, keep⟩, z⟩ mz => ?_
  obtain ⟨dr, ln, ld⟩ := dv _ mz
  have e₁ : (z.s.stored.filter (keep ·.2.1)).map (·.2.1) = ((pubs (flat z)).filter (keep ·.2)).map (·.2) := by simp [pubs, List.filter_map, comp_def]
  have J := start_inv (D := D) (g := g) (K := K) (keep := keep) (v := v) (m := M) dr (by
    obtain ⟨-, -, -, -, -, r₁, r₂, r₃⟩ := room
    have : leads z.w = 0 := leads_zero ld; have : spent z.s = 0 := spent_zero dr.nobatch
    dsimp only at ln this ⊢; omega)
  let _ := Bad.of z.fallen
  refine (h _ _ (_, z, _) ⟨_, _, J, ⟨fun _ u => absurd u List.not_mem_nil, fun _ u => absurd u List.not_mem_nil, fun _ _ _ u => by cases u⟩, rfl, ⟨fun _ => by rw [dr.opened]; exact Nat.zero_le _,
    ⟨dr.good.duty.waits, dr.good.duty.runs⟩, dr.once, dr.bears⟩, fun _ _ _ m => by cases m⟩).trans_eq
    (congrArg F' (Prod.ext (Prod.ext (Prod.ext e₁ rfl) (funext fun i => ?_)) rfl))
  have (l : List (Party G)) {γ : Type} (k : Party G → γ) : (l.map fun i => (i, k i)).lookup i = if i ∈ l then some (k i) else none := by
    induction l with
    | nil => rfl
    | cons j l ih => by_cases e : i = j <;> simp [List.lookup_cons, e, ih, beq_false_of_ne]
  dsimp only; rw [this]; split_ifs
  · simp [pubs, List.filter_map, comp_def, Vault.ring]
  · rfl
/-- A step keeps the relation. -/
def Stepping (D : Form G V) : Prop := ∀ [Bad], G.Ok → ∀ (w : Both D) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m
/-- A fall keeps the relation. -/
def Falling (D : Form G V) : Prop := ∀ (w : Both D) m j, w.Falls m j → G.Bears (w.s.vault.fallen ++ [j]).toFinset ∧ letI := at' (w.s.vault.fallen ++ [j]); ∃ B z u,
      acts w.g (afterFall j (shows w.z j)) w.B (gone w.s.vault.fallen w.z j, w.u) = .pure ((some (mine w.S.recs j, w.s.vault.ring j), B), z, u) ∧
      Both.Inv ⟨w.g, { w.S with log := w.S.log.add (.corrupt j) }, { w.s with vault := w.s.vault.fellAt w.g j }, { B with log := w.B.log.add (.corrupt j) },
        z, u, w.fedX, w.opened⟩ m
/-- One move on both sides. -/
def Follows (g : Fix G) (m : ℕ) (x : Threshold.Move (layered D)) (s : Seats D × Mid G) (t : Books D × Stand G × Shelf G) : Prop := ∀ F F',
  (∀ r s', Lost s' → F (r, s') = 0) → (∀ r s' t', Linked g m s' t' → F (r, s') ≤ F' (r, t')) →
  avg (fixed g (Law.nest moving' (mid true true) x s)) F ≤ avg (fixed g (Law.nest front (lazyHost false) x t)) F'
variable {g : Fix G} {S : Seats D} {s : Mid G} {B : Books D} {z : Stand G} {u : Shelf G}
theorem right_le {x : Threshold.Move (layered D)} {a} {F' : x.Reply × Books D × Stand G × Shelf G → ℝ≥0∞} (tl : Tallied z) {z₀ : Stand G} {p} {c : Bad}
    (ec : Bad.of z₀.fallen = c) {y B' z' u'} (r : rights g p (flat z₀, u) = .pure ((y, B'), z', u')) (e : lazies g (front x B) (z, u) = lazies g p (z₀, u))
    (l : u'.fallen.length < u.fallen.length + 2) (h : ∀ z₁ : Stand G, z₁.falls = z₀.falls → flat z₁ = z' → Tallied z₁ → a ≤ F' (y, B', z₁, u')) :
    a ≤ avg (fixed g (Law.nest front (lazyHost false) x (B, z, u))) F' := by
  rw [Law.nest, Sessions.mean_map]
  refine le_avg fun ⟨b, z₁, u₁⟩ mr => ?_
  obtain ⟨rfl, e₂, e₃, rfl⟩ := bridged ec r l (b, z₁, u₁) (by rw [← e]; exact mr)
  exact h z₁ e₂ e₃ (tallied_serve false _ (z, _) tl _ mr)
theorem Linked.mono {m} {k} {s t} (J : Linked (D := D) g k s t) (e : m ≤ k) : Linked g m s t :=
  let ⟨fx, op, J, r⟩ := J; ⟨fx, op, @Both.Inv.mono (at' _) G V D _ _ _ J e, r⟩
theorem follows_same {m} {x} (J : Linked g m (S, s) (B, z, u)) {y : x.Reply} (l : fixed g (Law.nest moving' (mid true true) x (S, s)) = .pure (y, S, s))
    (r : @rights (at' s.vault.fallen) G _ g (front x B) (flat z, u) = .pure ((y, B), flat z, u)) : Follows g m x (S, s) (B, z, u) := fun F F' _ h => by
  obtain ⟨fx, op, J, A, fl, tl, dr⟩ := J
  rw [l, avg_pure]
  exact right_le tl (by rw [Stand.fallen, show z.falls = _ from fl]) r rfl (by omega) fun z₁ e₂ e₃ t => h _ _ _ ⟨fx, op, e₃ ▸ J, A, e₂.trans fl, t, dr⟩
theorem follows_fall {m} (falls : Falling D) (hG : G.Fit) (sd : Sound g) (J₀ : Linked g m (S, s) (B, z, u)) (j) : Follows g m (.corrupt j) (S, s) (B, z, u) := by
  obtain ⟨fx, op, J, A, fl, tl, dr⟩ := id J₀
  dsimp only at J A fl tl dr
  let c := at' s.vault.fallen
  have lg : S.log = B.log := J.static.log
  have uf : u.fallen = s.vault.fallen := J.static.stock.fallen
  by_cases n : S.log.Corrupt j
  · exact follows_same J₀ (by rw [Law.nest, moving', if_pos n]; rfl) (by rw [front, if_pos (lg ▸ n)]; rfl)
  have nj : j ∉ s.vault.fallen := fun v => n (lg ▸ (J.static.bad j).2 ((J.static.fallen j).1 v))
  intro F F' zero h
  rw [left_fall g s n, if_neg nj, avg_pure]
  by_cases d : Budget (S.log.add (.corrupt j))
  swap; · exact (zero _ ({ S with log := S.log.add (.corrupt j) }, { s with vault := s.vault.fellAt g j }) fun v => d v.2.1).trans_le zero_le
  obtain ⟨br, B', z', u', e, J'⟩ := falls ⟨g, S, s, B, flat z, u, fx, op⟩ m j ⟨hG, sd, J, A.1, nj, d⟩
  dsimp only at br e J'
  have may : z.May j := ⟨by rwa [Stand.fallen, fl, List.mem_toFinset], by
    rwa [Stand.fallen, fl, show insert j s.vault.fallen.toFinset = (s.vault.fallen ++ [j]).toFinset by ext; simp [or_comm]]⟩
  have e' : @rights (at' (s.vault.fallen ++ [j])) G _ g ((afterFall j (z.history j)).run B) (flat (z.without j), u) =
      .pure ((some (mine S.recs j, s.vault.ring j), B'), z', u') := by rw [← fl] at e ⊢; exact e
  have uf' : u'.fallen = s.vault.fallen ++ [j] := (@Both.Static.stock (at' _) G V D _ _ (@Both.Inv.static (at' _) G V D _ _ J')).fallen
  refine right_le tl (c := at' (s.vault.fallen ++ [j])) (by rw [← fl]; rfl)
    (@rights_map (at' _) G _ _ g _ _ _ _ (fun y => (y.1.map (·, ({} : Desk G V)), { y.2 with log := B.log.add (.corrupt j) })) e') ?_ (by rw [uf', uf]; simp)
    fun z₁ e₂ e₃ t => h _ _ _ ⟨fx, op, e₃ ▸ J', A, e₂.trans (congrArg (· ++ [j]) fl), t, dr⟩
  rw [front, if_neg (lg ▸ n), falling_eq, _root_.map_bind, lazies_bind, lazies_fell, if_pos may, PMF.pure_bind, Option.elim]
theorem follows_step {m} (steps : Stepping D) (hG : G.Fit) (sd : Sound g) (J₀ : Linked g (m + 1) (S, s) (B, z, u)) (i run y) :
    Follows g m (.step i run y) (S, s) (B, z, u) := by
  obtain ⟨fx, op, J, A, fl, tl, dr⟩ := id J₀
  dsimp only at J A fl tl dr
  let c := at' s.vault.fallen
  have ec : Bad.of z.fallen = c := by rw [Stand.fallen, fl]
  have ok : G.Ok := ec ▸ hG.ok tl.bears
  have lg : S.log = B.log := J.static.log
  have uf : u.fallen = s.vault.fallen := J.static.stock.fallen
  have st (v : ¬ S.log.Corrupt i) : i ∉ G.corrupt := fun v' => v (lg ▸ (J.static.bad i).2 v')
  have l := left_step (g := g) run y (fun v v' => st v ((J.static.fallen i).1 v')) (dr i)
  by_cases n : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
  swap; · exact follows_same (J₀.mono (Nat.le_succ m)) (l.trans (if_neg n)) (by rw [front, if_neg (lg ▸ n)]; rfl)
  intro F F' zero h
  have sp := steps ok ⟨g, S, s, B, flat z, u, fx, op⟩ m i run y sd J A (st n.1)
  have rd := runs_desk (g := g) (guard := true) (ideal := true) (D := D) (l := mine S.recs i) (dr i) y
  rw [l, if_pos n, avg_pure]
  simp only [Both.StepsFed, Both.seats, Both.left, lefts] at sp rd ⊢
  generalize runs g true true i ((S.desk i).step i D (mine S.recs i) y) s = Y at sp rd ⊢
  by_cases d : RawApart Y.2.seen ∧ Budget (S.log.add (.step i run y Y.1.1 [])) ∧ Fed (S.log.add (.step i run y Y.1.1 []))
  swap; · exact (zero _ (⟨S.log.add (.step i run y Y.1.1 []), S.recs, update S.desk i Y.1.2⟩, Y.2) d).trans_le zero_le
  obtain ⟨B', z', u', fx', op', e, J', A'⟩ := sp d.1 d.2.1 d.2.2
  obtain ⟨dr', vt⟩ := rd
  have vf : Y.2.vault.fallen = s.vault.fallen := by rw [vt]
  have uf' : u'.fallen = s.vault.fallen := J'.static.stock.fallen.trans vf
  refine right_le tl ec (rights_map (fun r => (some (r.1, []), { r.2 with log := B.log.add (.step i run y r.1 []) })) e) ?_ (by rw [uf', uf]; omega)
    fun z₁ e₂ e₃ t => h _ _ _ ⟨fx', op', ?_, A', e₂.trans (fl.trans vf.symm), t, fun k => ?_⟩
  · rw [front, if_pos (lg ▸ n), show Bad.of B.vault.fallen.toFinset = c by rw [show B.vault = s.vault from J.static.vault]]
  · dsimp only
    rw [vf, e₃]; exact J'
  · by_cases e : k = i
    · subst e; simpa only [update_self] using dr'
    · dsimp only; rw [update_of_ne e]; exact (dr k).mono (by rw [vt]; exact List.subset_append_right ..)
theorem books_wide {fin : α → Seats D → X Bool} {pick : Pick D α β} {ver} (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both D) (z : Stand G) m, @Setup.Ok (Bad.of z.fallen) G → @Both.Static (Bad.of z.fallen) G V D w m → w.z = flat z → z.Capped →
      fixed o (fin f w.S) true ≤ fixed o (ver (pick f (looked w.z) w.B) z) true)
    (steps : Stepping D) (falls : Falling D)
    {A n₀ M₀ S₀ M} (hG : G.Fit) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (shut G).chance ((worldBy D fin).run A) ≤ (lazily G ver false).chance ((booksBy D pick).run A) := by
  have := countable_below (G := G)
  rw [shut, staged, world_on', lazily, books_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M Linked Lost stays_lost (fun g f s d => ?_) (link_first hG room)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : RawApart s.2.seen
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun b => d ⟨a, b⟩)) zero_le
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, z, u⟩ := t
    refine (?_ : Follows g m x (S, s) (B, z, u)) F F' zero h
    cases x with
    | oracle y =>
      rcases y with y | y
      · exact follows_same J rfl rfl
      · obtain ⟨_, _, I, A, -⟩ := id J
        exact follows_same J (left_ask g S s y) (@rights_map (at' _) G _ _ g _ _ _ _ _ (@ask_same G V D _ _ (at' _) I A.1 y))
    | ideal _ y => exact y.elim
    | corrupt j => exact follows_fall falls hG sd (J.mono (Nat.le_succ m)) j
    | step i run y => exact follows_step steps hG sd J i run y
  · obtain ⟨fx, op, J, A, fl, tl, -⟩ := J
    obtain ⟨B, z, u⟩ := t
    have ec : Bad.of z.fallen = at' s.2.vault.fallen := by rw [Stand.fallen, show z.falls = _ from fl]
    rw [← ec] at J
    let _ := Bad.of z.fallen
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind]
    show _ ≤ ((lazies g (lastBy pick f B) (z, u)).bind _) true
    rw [show lazies g (lastBy pick f B) (z, u) = .pure (_, z, u) from rfl, PMF.pure_bind, fixed_down_top]
    have rm := J.static.room
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ z _ (hG.ok tl.bears) J.static rfl
      (capped tl.tally (le_trans (Nat.le_add_right ..) rm.2.1) (le_trans (Nat.le_add_right ..) rm.2.2)))
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
