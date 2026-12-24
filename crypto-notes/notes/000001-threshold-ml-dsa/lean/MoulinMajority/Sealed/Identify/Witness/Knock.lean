import MoulinMajority.Sealed.Identify.Witness.KnockStatement
import MoulinMajority.Sealed.Identify.Proof.Named
import MoulinMajority.Sealed.Identify.Witness.Run
import MoulinMajority.Sealed.Identify.Witness.ReadsAll
/-! # The control on timely parties -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Knock
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Seen
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More hiding Goes
open MoulinMajority.Witness.Beside hiding first
open MoulinMajority.Linking.Mch hiding At
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {a : Answer G} {bad : Dig} {h h' : Held G} {c c' : Config (layered D)}

variable (o a bad) in
def Gets (p : Coordinator D α) (h : Held G) (c : Config (layered D)) (v : α) (h' : Held G) (c' : Config (layered D)) : Prop :=
  ran o ((p h).via fun
    | .inl x => call x
    | .inr x => do let y ← knocking D a bad x; x.2.salt.elim (pure y) fun _ => (fun v => { y with salt := v }) <$> sample (unif Dig)) c = ((v, h'), c')
theorem Gets.pure (v : α) : Gets o a bad (pure v) h c v h c := rfl
theorem Gets.bind {p : Coordinator D α} {f : α → Coordinator D β} {v v' h'' c''} (u : Gets o a bad p h c v h' c') (u' : Gets o a bad (f v) h' c' v' h'' c'') :
    Gets o a bad (p >>= f) h c v' h'' c'' := by
  show ran o (Prog.via _ (p h >>= fun x => f x.1 x.2)) c = _
  rw [Common.via_bind]; exact (ran_then o u).trans u'
theorem Gets.modify (f : Held G → Held G) : Gets o a bad (modify f) h c () (f h) c := rfl
theorem Gets.point (x : Point G) : Gets o a bad (point x) h c (o (.inr x)) h c := rfl
theorem Gets.tell (j x) : Gets o a bad (Identify.tell j x) h c (ran o (Sealed.tell D j 0 (.inr x)) c).1 h (ran o (Sealed.tell D j 0 (.inr x)) c).2 := by
  have e : ran o (Sealed.tell D j 0 (.inr x)) c = ((eval o ((model D).answer (.step j 0 (.inr x)) c)).1.elim .nothing (·.1.1),
      (eval o ((model D).answer (.step j 0 (.inr x)) c)).2) := eval_bind ..
  rw [e]; exact eval_bind ..
theorem Gets.tells {n : ℕ} (e : Fin n → Party G) (x : Fin n → Order G V) {w} (u : ran o (each n fun j => Sealed.tell D (e j) 0 (.inr (x j))) c = (w, c')) :
    Gets o a bad (each n fun j => Identify.tell (e j) (x j)) h c w h c' := by
  induction n generalizing c with
  | zero => cases u; exact .pure _
  | succ n ih =>
    rw [each_succ, ran_bind, ran_bind] at u
    cases u
    rw [each_succ]
    exact (Gets.tell _ _).bind ((ih _ _ rfl).bind (.pure _))
theorem Gets.calm {v : Seen G V} (n : ∀ j, v.given j = none) (s : v.salt = none) : Gets o a bad (askCorrupt v) h c a h c := by
  show ran o ((knocking D a bad (h, v) >>= _) >>= _) c = _
  rw [knocking, if_neg fun ⟨j, u⟩ => u (n j)]; simp only [s]; rfl
theorem Gets.intrude {v : Seen G V} (n : ∃ j, v.given j ≠ none) (s : v.salt = none) {w} (u : ran o (each G.n fun i => Sealed.tell D i 1 (.inr (.give 0 (.first 0 fun _ => bad)))) c = (w, c')) :
    Gets o a bad (askCorrupt v) h c a h c' := by
  show ran o ((knocking D a bad (h, v) >>= _) >>= _) c = _
  rw [knocking, if_pos n, ran_bind, ran_bind, ran_map, u]; simp only [s]; rfl
theorem Gets.gather (hC : G.corrupt = ∅) (hm : a.mute = ∅) {v : Seen G V} (opens : Bool) {x : Party G → Order G V} {w c₁ c₂} (u₁ : ∀ h, Gets o a bad (askCorrupt v) h c a h c₁)
    (e : ran o (each G.n fun j => Sealed.tell D j 0 (.inr (x j))) c₁ = (w, c₂)) (u₂ : ∀ h, Gets o a bad (askCorrupt { v with said := w }) h c₂ a h c')
    (n : ∀ j, ¬ (opens ∧ w j matches .nothing)) : Gets o a bad (gather univ v opens x) h c w h c' := by
  suffices Gets o a bad (Identify.gather univ v opens x) h c w { h with missed := h.missed ∪ {j ∈ (univ : Finset (Party G)) | opens ∧ w j matches .nothing} } c' by
    rwa [filter_eq_empty_iff.2 fun j _ => n j, union_empty] at this
  unfold Identify.gather
  refine (u₁ h).bind ?_
  simp only [hm, hC, sdiff_empty, mem_univ, if_true]
  refine (Gets.tells (fun j => j) x e).bind ((u₂ h).bind ((Gets.modify _).bind ?_))
  simp only [hm, union_empty, notMem_empty, if_false]
  exact .pure _
/-- No step has run under an identifier, and process 0 of each machine is at round 1 or has dropped its batch. -/
def Unmarked (pub : (Sessions.types G V).Pub) (live : Bool) (c : Config (layered D)) : Prop := c.log.pub = pub ∧ (∀ i, ¬ c.log.Corrupt i) ∧
  (∀ i run x y z l, .step i run x (y, some z) l ∉ c.log.events) ∧ ∀ i, ∃ p ∈ (c.state i).2.procs 0, p.live = live ∧ p.depth = 0
theorem Unmarked.first {pub live} (u : Unmarked pub live c) (run : ℕ) (nonces list) (no : live = true → ∀ i, list i ≠ o (.inr (.hash (.part 0 0 none)))) :
    ∃ c', ran o (each G.n fun j => Sealed.tell D j run (.inr (.give 0 (.first nonces list)))) c = (fun _ => .nothing, c') ∧ Unmarked pub false c' ∧
      (∀ i, (c'.state i).1 = (c.state i).1) ∧ ∃ L, c'.log.events = L ++ c.log.events ∧ ∀ y ∈ L, ∃ j r n l w, y = .step j r (.inr (.give 0 (.first n l))) w [] := by
  obtain ⟨c', e, p, ev, st, -⟩ := ran_tells o id injective_id run (fun _ => .inr (.give 0 (.first nonces list))) id c u.2.1 nofun
  have s (i) : (stepAt o c i (.inr (.give 0 (.first nonces list)))).1 = (.nothing, none) ∧
      ∃ q ∈ (stepAt o c i (.inr (.give 0 (.first nonces list)))).2.procs 0, q.live = false ∧ q.depth = 0 := by
    obtain ⟨q, m, lv, dp⟩ := u.2.2.2 i
    cases live
    · have : eval (wants o i (c.state i).1) (q.take i D (c.state i).1.1 (c.state i).2.armed (.first nonces list)) = none := by
        unfold Proc.take; rw [if_pos (by simp [lv])]; rfl
      simp only [stepAt, Desk.step, show _ = some q from m, eval_bind, this, eval_pure]
      exact ⟨trivial, q, rfl, lv, dp⟩
    · have : eval (wants o i (c.state i).1) (q.take i D (c.state i).1.1 (c.state i).2.armed (.first nonces list)) = some (.nothing, { q with live := false }) := by
        rw [take_first lv dp, Proc.begin, eval_bind, if_pos (.inl (no rfl i))]; rfl
      have d : ({ q with live := false } : Proc G).depth = 0 := dp
      simp only [stepAt, Desk.step, show _ = some q from m, eval_bind, this, eval_pure, d, if_true, update_self]
      exact ⟨trivial, _, rfl, rfl, dp⟩
  simp only [id, (s _).1] at e ev st
  have mem {y} (m : y ∈ c'.log.events) : (∃ j, y = .step j run (.inr (.give 0 (.first nonces list))) (.nothing, none) []) ∨ y ∈ c.log.events := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.imp_left fun ⟨j, u⟩ => ⟨j, u.symm⟩
  exact ⟨c', e, ⟨p.trans u.1, fun i m => (mem m).elim nofun (u.2.1 i), fun _ _ _ _ _ _ m => (mem m).elim nofun (u.2.2.1 _ _ _ _ _ _),
    fun i => by rw [st]; exact (s i).2⟩, fun i => by rw [st], _, ev, fun y m => by
      rw [List.mem_reverse, List.mem_ofFn] at m; obtain ⟨j, rfl⟩ := m; exact ⟨_, _, _, _, _, rfl⟩⟩

attribute [local irreducible] Gets
def Control : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Moulin.Proof.Box.Ora) → z.Ans),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧ a.proc = (fun _ => 0) ∧ a.mute = ∅ ∧
  ∀ o : (z : Oracle G) → Oracle.Ans G z, (∀ z, o (.inl z) = g z) → ∀ bad, bad ≠ o (.inr (.hash (.part 0 0 none))) →
    ∃ y ∈ (fixed o ((model D).play G.corrupt (loosely D dec (knocking D a bad) 1))).support,
    (∃ j ∉ G.corrupt, Late y.1 j ∧ ¬ Excused j (y.2.state j).1.1 y.2.log) ∧ Overrun ∅ y.1 y.2 ∧
      maxFailures (G.f y.1.1.committee) (#(G.members y.1.1.committee) - G.threshold y.1.1.committee) 0 < y.1.2.2.1.countP (·.2.Nonempty)
theorem control : Control := by
  obtain ⟨key, xs, l, w, s, cy, home, hp, hfit, no, m, c0, rep, sh⟩ := keyed' fineTable fun _ _ _ _ => rfl
  obtain ⟨W, dec, rd⟩ := reads_all (trio_ok 1) (by decide)
  let F : Form (trio 1) Unit := ⟨watching key l, fun _ _ => 3, W⟩
  let a : Answer (trio 1) := ⟨fun _ => .nothing, ∅, fun _ => 0, fun _ => (0, 0), key, 4, none, false, textSearch, 0⟩
  refine ⟨trio 1, F, dec, a, fineTable, trio_ok 1, rfl, rfl, Law.calls_map.2 (by
    have := telling_calls (key := key) Sessions.startsBatch 0 le_rfl l [] false
    simpa [no] using this), rd _ _ rfl, told_sound rfl, rfl, rfl, fun o ho bad hb => ?_⟩
  have hora : ora o = fineTable := funext ho
  let e₀ : Dig := o (.inr (.hash (.part 0 0 none)))
  let c₀ : Config (layered F) := ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩
  obtain ⟨c₁, e₁, p₁, v₁, s₁, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.start 0 (tb key) (0, 0))) id c₀ nofun nofun
  have st (i) : stepAt o c₀ i (.inr (.start 0 (tb key) (0, 0))) = ((.nonce (Seen.fresh o (stores s key) (tb key) i).nonce, none),
      { procs := update (fun _ => none) 0 (some (Seen.fresh o (stores s key) (tb key) i)) }) := by
    simp only [stepAt, Desk.step, c₀, admits home (sh i), and_self, if_true, eval_map, ev_nonce]; rfl
  simp only [id, st] at e₁ v₁ s₁
  have u₁ : Unmarked (pubOf s key) true c₁ := ⟨p₁, fun i m => by simp [Log.Corrupt, v₁, c₀, List.mem_ofFn] at m,
    fun _ _ _ _ _ _ m => by simp [v₁, c₀, List.mem_ofFn] at m, fun i => by rw [s₁]; exact ⟨Seen.fresh o (stores s key) (tb key) i, by simp, rfl, rfl⟩⟩
  obtain ⟨c₂, e₂, u₂, k₂, L₂, l₂, m₂⟩ := u₁.first (o := o) 1 0 (fun _ => bad) fun _ _ => hb
  obtain ⟨c₃, e₃, u₃, k₃, L₃, l₃, m₃⟩ := u₂.first (o := o) 0 (only univ fun j => (Seen.fresh o (stores s key) (tb key) j).nonce) (only univ fun _ => e₀) nofun
  obtain ⟨c₄, e₄, u₄, k₄, L₄, l₄, m₄⟩ := u₃.first (o := o) 1 0 (fun _ => bad) nofun
  have su : (first :: seats.tail).toFinset = univ := by decide
  obtain ⟨y, H, g, quiet, free, nb, nd⟩ : ∃ y H, Gets o a bad (batch dec (pubOf s key).1 (first :: seats.tail) first key 4 0) {} c₀ (some y, false) H c₄ ∧ first ∈ y.silent ∧ H.missed = ∅ ∧
      y.blamed = [] ∧ y.disputes = [] := by
    obtain ⟨s₂, k, ek⟩ : ∃ s₂ k, (Task.batch univ key 4 : Task (trio 1)).plan.party (.batch univ key 4) first = .send {} fun _ _ => .send s₂ k := ⟨_, _, rfl⟩
    let H₀ : Held (trio 1) := { procs := (first :: seats.tail).map (·, 0) }
    have g₁ := Gets.gather (o := o) (a := a) (bad := bad) (h := H₀) (v := { task := some (tb key) }) rfl rfl true (fun _ => .calm (fun _ => rfl) rfl) e₁
      (fun _ => .calm (fun _ => rfl) rfl) (by simp)
    have g₂ (h) := Gets.gather (o := o) (a := a) (bad := bad) (h := h) (v := { given := fun j => if j ∈ univ then some (.first
      (only univ fun j => (Seen.fresh o (stores s key) (tb key) j).nonce) (only univ fun _ => e₀)) else none }) rfl rfl false
      (fun _ => .intrude ⟨first, by simp⟩ rfl e₂) e₃ (fun _ => .intrude ⟨first, by simp⟩ rfl e₄) (by simp)
    refine ⟨sorted univ univ (fun _ => .nothing) fun j x => ∃ b u v, x = .deal b u v ∧ u.length = (places (tb key) j).length ∧ v.length = (partners (tb key) j).length,
      H₀, ?_, List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ _), rfl⟩, rfl, by simp [sorted], by simp [sorted]⟩
    unfold batch
    rw [su]
    refine (Gets.calm (fun _ => rfl) rfl).bind ((Gets.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_neg (sorted_empty fun j => by exact ⟨rfl, nofun, nofun⟩)]
    refine (Gets.point _).bind ((Gets.point _).bind ((Gets.point _).bind (Gets.bind (v := .inl _) ?_ (.pure _))))
    rw [ek]
    dsimp only
    rw [early]
    refine Gets.bind (g₂ _) ?_
    simp only [List.length_singleton, if_true, Record.dealt]
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), rfl⟩)))))]
    exact (Gets.pure _).bind (.pure _)
  obtain ⟨P, S, all⟩ : ∃ P S, Gets o a bad (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec (pubOf s key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {}))
      {} c₀ (key, P, [(S, y)]) H c₄ := by
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y, if y.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (Gets.calm (fun _ => rfl) rfl).bind (Gets.bind ?_ (.pure _))⟩
    show Gets o a bad (lifetime dec _ key 4 (0 + 1) {}) _ _ _ _ _
    simp only [lifetime]
    refine (Gets.calm (fun _ => rfl) rfl).bind ?_
    rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    exact Gets.bind g ((Gets.pure _).bind (.pure _))
  have none_cause : ∀ j x w n u, (Event.step j 0 (.inr x) w n :: u) <:+ c₄.log.events → ¬ Cause (D := F) j (c₄.state j).1.1 u x := by
    intro j x w n u suf cause
    have ev : c₄.log.events = (L₄ ++ L₃ ++ L₂) ++ c₁.log.events := by rw [l₄, l₃, l₂]; simp
    have gives : ∀ y ∈ L₄ ++ L₃ ++ L₂, ∃ j r n l w, y = Event.step (S := layered F) j r (.inr (.give 0 (.first n l))) w [] := fun y m => by
      simp only [List.mem_append] at m
      rcases m with (m | m) | m
      exacts [m₄ y m, m₃ y m, m₂ y m]
    have kind : x = .start 0 (tb key) (0, 0) := by
      have m := suf.subset List.mem_cons_self
      rw [ev, List.mem_append] at m
      rcases m with m | m
      · obtain ⟨_, _, _, _, _, e⟩ := gives _ m
        cases e; exact cause.elim
      · rw [v₁] at m
        simp only [c₀, List.append_nil, List.mem_reverse, List.mem_ofFn] at m
        obtain ⟨_, e⟩ := m
        cases e; rfl
    subst kind
    let f : Event (layered F) → Bool := fun e => match e with | .step i _ (.inr (.start ..)) _ _ => i == j | _ => false
    have one : c₄.log.events.countP f ≤ 1 := by
      rw [ev, List.countP_append, List.countP_eq_zero.2 fun y m => by obtain ⟨_, _, _, _, _, rfl⟩ := gives y m; exact Bool.false_ne_true, v₁]
      simp only [c₀, List.append_nil, List.countP_reverse, zero_add, List.ofFn_eq_map, List.countP_map]
      exact List.nodup_iff_count_le_one.1 (List.nodup_finRange _) j
    rcases cause with e | ⟨r, w', n', ⟨t, s', m⟩ | ⟨q, m⟩⟩
    · rw [k₄, k₃, k₂, s₁] at e
      have := (admits home (sh j)).2.2.2
      simp only [c₀] at e
      rw [e] at this; cases this
    · have := suf.sublist.countP_le (p := f)
      rw [List.countP_cons_of_pos (by exact beq_self_eq_true j)] at this
      have : 0 < u.countP f := List.countP_pos_iff.2 ⟨_, m, by exact beq_self_eq_true j⟩
      omega
    · have m := suf.subset (List.mem_cons_of_mem _ m)
      rw [ev, List.mem_append] at m
      rcases m with m | m
      · obtain ⟨_, _, _, _, _, e⟩ := gives _ m
        cases e
      · simp [v₁, c₀, List.mem_ofFn] at m
  refine ⟨((key, P, [(S, y)], H.missed), c₄), ?_, ⟨first, notMem_empty _, .inr ⟨(S, y), List.mem_singleton_self _, quiet⟩,
    fun ⟨x, u, suf, cause, _⟩ => none_cause _ x _ _ u suf cause⟩, ⟨fun j _ x w n u => none_cause j x w n u, ?_, .inl ?_, ?_,
    fun _ _ _ _ _ _ _ _ m => (u₄.2.2.1 _ _ _ _ _ _ m).elim⟩, ?_⟩
  · rw [Model.play, fixed_then]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf s key, fun i => (stores s key i, {}), ()), ?_, ?_⟩
    · show _ ∈ (fixed o (_ >>= _)).support
      rw [fixed_then, fixed_via _ (ora o) o fun _ => rfl, hora]
      refine (PMF.mem_support_bind_iff ..).2 ⟨_, told_path m ⟨_, rep⟩, ?_⟩
      refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
      exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
    · have := Seen.eval_mem o ((loosely F dec (knocking F a bad) 1 (pubOf s key, fun _ => none)).serve (model F).answer c₀)
      unfold Gets at all
      rw [show Hop.eval o _ = ran o (loosely F dec (knocking F a bad) 1 (pubOf s key, fun _ => none)) c₀ from rfl, loosely, ran_map] at this
      erw [all] at this
      simpa only [show (trio 1).corrupt = ∅ from rfl, notMem_empty, if_false, toList_empty, List.map_nil, loosely] using this
  · simp [show (trio 1).corrupt = ∅ from rfl]
  · have : y.Nonempty := .inr (.inr (.inl (List.ne_nil_of_mem quiet)))
    simp [show (trio 1).corrupt = ∅ from rfl, maxFailures, this]
  · obtain ⟨v, hv⟩ := hfit.2.2.1 first (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    rw [u₄.1]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  · have : y.Nonempty := .inr (.inr (.inl (List.ne_nil_of_mem quiet)))
    simp [maxFailures, this]
/-- The intruder names no party outside a.mute and gives no order in run 0. -/
theorem intruder_spares (j : Party G) (hj : j ∉ a.mute) (x) : Leaves (fun y => j ∉ y.mute) (knocking D a bad x) ∧
    Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (knocking D a bad x) 0 := by
  have all {α β : Type} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (f : α → β) (P : β → Prop) (h : ∀ y, P (f y)) : Leaves P (f <$> p) := by
    induction p with
    | ret y => exact h y
    | draw p k ih => exact ih
    | ask y k ih => exact ih
  unfold knocking
  split_ifs
  swap; · exact ⟨hj, trivial⟩
  refine ⟨all _ _ _ fun _ => hj, Law.calls_map.2 ?_⟩
  have (n : ℕ) (e : Fin n → Party G) : Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y)))
      (each n fun i => Sealed.tell D (e i) 1 (.inr (.give 0 (.first 0 fun _ => bad)))) 0 := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨by simp, fun _ => Law.calls_map.2 (by rw [Nat.zero_sub]; exact ih fun i => e i.succ)⟩
  exact this _ id
theorem knocks : Knocks :=
  let ⟨G, D, dec, a, g, ok, n, c, s, rd, rp, pr, mu, h⟩ := control
  ⟨G, D, dec, a, g, ok, n, c, s, rd, rp, pr, fun _ j x => intruder_spares j (mu ▸ notMem_empty j) x, h⟩
def host (act : Held G × Seen G V → Net D (Answer G)) : (x : Threshold.Move (layered D) ⊕ Sight G V) → Net D (Two Threshold.Move.Reply (fun _ => Answer G) x)
  | .inl x => call x
  | .inr x => do let y ← act x; x.2.salt.elim (pure y) fun _ => (fun v => { y with salt := v }) <$> sample (unif Dig)
theorem loosely_host (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) (n z) : looselyNaming dec act n z = (namingCode dec n z).via (host act) := by
  unfold looselyNaming; congr 1
theorem loosely_drops (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) (n z) : loosely D dec act n z = (·.1.1) <$> looselyNaming dec act n z := by
  rw [loosely_host, namingCode, Common.via_map, Functor.map_map]
  have e := Sure.noting_drops (coordCode dec n z) ∅
  have : (fun y : (RunSummary G × Held G) × Finset (Party G) => y.1.1) <$> ((coordCode dec n z).serve noting ∅).via (host act) =
      (fun y => y.1) <$> (coordCode dec n z).via (host act) := by
    conv_rhs => rw [← e, Common.via_map, Functor.map_map]
  refine Eq.trans ?_ this.symm
  rw [coordCode, Common.via_map, Functor.map_map, loosely]
  congr 2
theorem unlogged (act : Held G × Seen G V → Net D (Answer G)) (j) (h : ∀ x, Leaves (fun y => j ∉ y.mute) (act x)) (p : CoordCode D α) :
    ∀ l, j ∉ l → Leaves (fun r => j ∉ r.2) ((p.serve noting l).via (host act)) := by
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun l u b => ih b l u
  | ask x k ih =>
    rcases x with x | x
    · exact fun l u r => ih r l u
    · intro l u
      show Leaves _ ((host act (.inr x)).bind fun a => ((k a).serve noting (l ∪ a.mute)).via (host act))
      refine Sure.leaves_then (P := fun y : Answer G => j ∉ y.mute) _ _ (Sure.leaves_then _ _ (h x) fun a m => ?_) fun a m => ih a _ (by simp [u, m])
      cases x.2.salt
      · exact m
      · exact fun _ => m
theorem knocksInRun : KnocksInRun := by
  obtain ⟨G, D, dec, a, g, ok, -, -, -, rd, rp, pr, sp, h⟩ := knocks
  refine ⟨G, D, dec, a, g, ok, rd, rp, pr, fun o ho bad hb => ?_⟩
  obtain ⟨y, hy, ⟨j, hj, late, no⟩, ovr, -⟩ := h o ho bad hb
  rw [Model.play, Hop.fixed_bind] at hy ⊢
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  dsimp only at hy
  rw [loosely_drops, Common.serve_map, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, Hop.fixed_bind] at hy
  obtain ⟨u, hu, e⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 e
  have none (i) : i ∉ u.1.1.2 := by
    have L : Leaves (fun r : Naming G => i ∉ r.1.2) (looselyNaming dec (knocking D a bad) 1 (pub, fun i => if i ∈ G.corrupt then some (st i) else none)) := by
      rw [loosely_host, namingCode, Common.via_map]
      exact One.leaves_map _ _ (unlogged _ i (fun x => (sp bad i x).1) _ _ (notMem_empty i))
    exact Sure.leaves_end L _ _ u hu
  refine ⟨u, (PMF.mem_support_bind_iff ..).2 ⟨_, hs, hu⟩, ⟨j, hj, none j, late, no⟩, ?_⟩
  rw [eq_empty_of_forall_notMem none]; exact ovr
theorem via_serve_unit {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (h : (x : Q) → Unit → Prog Q' R' (R x × Unit))
    (e : ∀ x, h x () = (·, ()) <$> f x) (p : Prog Q R α) : Prod.fst <$> p.serve h () = p.via f := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show Prod.fst <$> (h x () >>= fun r => (k r.1).serve h r.2) = f x >>= fun r => (k r).via f
    rw [e, _root_.map_bind, _root_.bind_map_left]; exact congrArg _ (funext ih)
theorem sameNaming : SameNaming := by
  intro G V D dec act apart n z
  unfold looselyNaming Cheaters.naming
  refine (via_serve_unit _ _ (fun x => ?_) _).symm
  rcases x with x | x
  · rfl
  · dsimp only
    rw [_root_.bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun y => ?_)
    cases x.2.salt
    · rfl
    · simp only [Option.elim, Functor.map_map]
end MoulinMajority.Sealed.Identify.Knock
