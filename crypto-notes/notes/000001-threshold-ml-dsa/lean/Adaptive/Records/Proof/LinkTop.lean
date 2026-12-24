import Adaptive.Records.Proof.LinkStep
import Adaptive.Records.Proof.Signing
import Adaptive.Records.Proof.Top
import Adaptive.Tables.Main
/-! # The whole link -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link
open Quantum hiding mean mean_map mean_bind serve_map
open scoped ENNReal
variable {G I α K S T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T} {E : Env G RG}
  {r : ℕ} {pub : L.box.Public}

/-! ## Counts -/
theorem plain_none {Q : Type} {R : Q → Type} {o c : Q → Bool} (h : ∀ x, o x → c x = false) {f : Prog Q R β} {k}
    (u : Law.Plain o f k) : Law.Calls c f 0 := by
  induction f generalizing k with
  | ret a => trivial
  | draw l k ih => exact u.elim
  | ask x f ih => exact ⟨by simp [h x u.1], fun y => by simpa using ih y (u.2.2 y)⟩
theorem calls_code {o : L.box.Call L.Side → Bool} {w : ℕ} (h1 : ∀ y, o (.other y) = false) (h2 : ∀ e, o (.sender e) = false)
    (h3 : ∀ e, o (.receiver e) = false) (h4 : ∀ p x, (o (.hash p x)).toNat ≤ w) :
    (∀ {β} (p : Prog G RG β), (machine (L := L) p).Calls o 0) ∧ (∀ {β} (p : Setting L β), (keys p).Calls o 0) ∧
    ∀ x s, (code pub x s).Calls o (2 * w * (keyed x).toNat) := by
  have m {β} (p : Prog G RG β) : (machine (L := L) p).Calls o 0 := by
    refine Prog.Calls.via (k := 0) (m := 0) (fun y => ?_) (Prog.Calls.none p 0)
    exact .call_zero (h1 _) _
  have k {β} (p : Setting L β) : (keys p).Calls o 0 := by
    refine Prog.Calls.via (k := 0) (m := 0) (fun y => ?_) (Prog.Calls.none p 0)
    rcases y with _ | _ | _; exacts [.call_zero (h1 _) _, .call_zero (h2 _) _, .call_zero (h3 _) _]
  have d (p ct z) : (Link.read (L := L) p ct z).Calls o w := .map ((Prog.Calls.call _).mono (h4 _ _))
  refine ⟨m, k, fun x s => ?_⟩
  rcases x with x | ⟨_, ct, z⟩ | x | ⟨x, u, i, j⟩ | ⟨x, u, p, j, t, c⟩
  · exact .map (m _)
  · exact .map ((d ..).mono (by simp [keyed]; omega))
  · exact .map (k _)
  · have sl (y : L.CT × L.box.Place) (b) : (sealBy (Link.read y.2 y.1) j b).Calls o (2 * w) :=
      .bind_le (d ..) (fun _ => .bind (d ..) fun _ => .pure _ 0) (by omega)
    refine .ite (.bind_le (k _) (b := 2 * w) (fun y => ?_) (by simp [keyed])) (.pure _ _)
    split
    exacts [.map (sl ..), .pure _ _]
  · refine .ite (.bind_le (k _) (b := 2 * w) (fun y => ?_) (by simp [keyed])) (.pure _ _)
    rcases y with _ | y
    · exact .pure _ _
    · refine .bind_le (a := 2 * w) (b := 0) (.bind_le (d ..) (fun _ => .bind (d ..) fun _ => .pure _ 0) (by omega)) (fun b => ?_) le_rfl
      rcases b with _ | b
      exacts [.pure _ _, .map (m _)]
theorem code_pointwise {a : G → Bool} (ho : ∀ y s, Law.Plain a (N.oracle y s) 1) :
    Law.Pointwise queried (Box.queried (Sum.elim a fun _ => false)) 1 (code (L := L) pub) := by
  have m {β} {p : Prog G RG β} {k} (u : Law.Plain a p k) :
      Law.Plain (Box.queried (M := L.box) (Sum.elim a fun _ => false)) (machine p) k := by
    induction p generalizing k with
    | ret b => trivial
    | draw l k ih => exact u.elim
    | ask x f ih => exact ⟨u.1, u.2.1, fun y => ih y (u.2.2 y)⟩
  rintro ((y | _ | _ | _) | ⟨k, ct, z⟩ | _ | _ | _) s hx <;> try cases hx
  · exact ⟨machine (N.oracle y s.1), m (ho ..), by simp only [code, Net.pub, machine, via_map, Functor.map_map]⟩
  · exact ⟨Link.read (.str k) ct z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem caps_counted {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {fin : β → σ → Prog Q' R' γ} {c : Q → Bool} {o : Q' → Bool} {w : ℕ} (hh : ∀ x s, (h x s).Calls o (w * (c x).toNat))
    (hf : ∀ a s, (fin a s).Calls o 0) {t : Tree S Q R β} {ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s : σ) : (t.serve h fin s).Caps o ok' q d (w * n) := by
  induction t generalizing s q d n with
  | ret a => exact caps_after.2 (Law.spends_of_calls (hf a s).law (Nat.zero_le _) fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih => exact caps_after.2 (Law.spends_of_calls (hh x s).law (Nat.mul_le_mul_left w ht.1) fun y m l =>
      (ih y.1 (ht.2 _) y.2).mono (fun _ => id) le_rfl le_rfl ((Nat.mul_sub ..).le.trans l))
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem calls_held {o : N.Real S T → Bool} (c : L.Call → Bool) (look : o (.pub .look) = false) (pk : ∀ z, o (.peek z) = false)
    (hp : ∀ x, o (.pub x) → c (.pub x)) (hs : ∀ i k, o (.seal i k) → ∀ e u, c (.seal e u i k))
    (ho : ∀ e u p k t x, (o (.open p k t x) → c (.open e u p k t x)) ∧ ∀ m, o (.pub (.inject p k.src m)) → c (.open e u p k t x))
    (x : L.Call) (s : L.Held) : (Held.host x s).Calls (Sum.elim o fun _ => false) (c x).toNat := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  have rd (s : L.Held) (p ct z n) : (s.read p ct z).Calls (Sum.elim o fun _ => false) n := by
    unfold Held.read; split
    exacts [.map (.call_zero (x := Sum.inl (Real.peek z)) (pk z) _), .map (.call_zero rfl _)]
  have st (s : L.Held) (y : N.Real S T) : (s.step y).Calls (Sum.elim o fun _ => false) (o y).toNat :=
    Prog.Calls.bind_le (.call (Sum.inl y)) (fun _ => .bind (.call_zero (x := Sum.inl (Real.pub .look)) look 0) fun _ => .pure _ 0) le_rfl
  have rn {β} (p : Setting L β) : (s.run p).Calls (Sum.elim o fun _ => false) 0 := by
    refine .map (Prog.Calls.serve (k := 0) (m := 0) (fun y t => ?_) (Prog.Calls.none p 0) _)
    rcases y with (_ | _ | _ | _) | _ | _ <;> first | exact .pure _ _ | exact .map (.pure _ _) | exact .map (.map (.sample _ _))
  rcases x with x | ⟨_, ct, z⟩ | x | ⟨x, u, i, j⟩ | ⟨x, u, p, j, t, y⟩
  · rcases x with y | a | ⟨p, q, m⟩ | _
    · exact ((Prog.Calls.call (Sum.inl (Real.pub (.ask y)))).mono (le (hp _))).map
    all_goals exact (st _ _).mono (le (hp _))
  · exact .map (rd ..)
  · exact (rn _).mono (Nat.zero_le _)
  · refine .ite (.bind_le (rn _) (fun w => ?_) (Nat.zero_add _).le) (.pure _ _)
    rcases w with ⟨_ | w, s'⟩
    · exact .pure _ _
    · refine .ite ?_ (.map ((Prog.Calls.call (Sum.inl (Real.seal i j))).mono (le fun a => hs _ _ a _ _)))
      generalize Net.pick _ = b
      rcases b with _ | b
      exacts [.pure _ _, .map (.bind_le (rd _ _ _ _ 0) (fun _ => .bind (rd _ _ _ _ 0) fun _ => .pure _ 0) (by simp))]
  · refine .ite (.bind_le (rn _) (fun w => ?_) (Nat.zero_add _).le) (.pure _ _)
    rcases w with ⟨_ | w, s'⟩
    · exact .pure _ _
    · refine .ite (.bind_le (a := 0) (.bind (rd _ _ _ _ 0) fun _ => .bind (rd _ _ _ _ 0) fun _ => .pure _ 0) (fun b => ?_)
        (Nat.zero_add _).le) ((st _ _).mono (le (ho ..).1))
      rcases b with _ | b
      exacts [.pure _ _, (st _ _).mono (le ((ho ..).2 _))]
theorem relay_run (B : L.Input → Prog L.Call Call.Reply α) (i) : L.relay.run B i = aside (fun _ => unif L.Y)
    (sample (L.Γ.start L.n) >>= fun b => sample (unif L.box.Coins) >>= fun z => up (.pub .look) >>= fun v =>
      (B (i, (L.box.deal (fun e => (L.gen (z.1 e)).1) z).pub, fun j => (b.key j).1)).serve Held.host
        ⟨v, L.box.deal (fun e => (L.gen (z.1 e)).1) z, b⟩ >>= fun y => pure y.1) := rfl
theorem law_relay {o : N.Real S T → Bool} {c : L.Call → Bool} (look : o (.pub .look) = false)
    (hh : ∀ x s, (Held.host x s).Calls (Sum.elim o fun _ => false) (c x).toNat) {B : L.Input → Prog L.Call Call.Reply α} {n}
    (hB : ∀ j, Law.Calls c (B j) n) (i) : Law.Calls o (L.relay.run B i) n := by
  rw [relay_run]
  refine law_aside _ fun b _ z _ => ⟨by simp [look], fun v => ?_⟩
  exact Law.calls_mono (Law.calls_map.2 (law_serve hh (hB _) _)) (by simp [look])

/-! ## The environment with signatures is a mixture -/
theorem tabled_beside {Γ : Scheme} {n : ℕ} {a : G → Bool} {logs : Prop} (h : Tabled E a) : Tabled (Γ.beside n logs E) (Sum.elim a fun _ => false) := by
  obtain ⟨M⟩ := h
  let host : (x : G ⊕ Γ.Call n) → Γ.Book n → Prog G RG (Two RG (Scheme.Call.Reply Γ n) x × Γ.Book n) := fun
    | .inl y, b => (·, b) <$> call y
    | .inr x, b => Scheme.serve logs x b
  have law (E : Env G RG) {β} (p : Prog (G ⊕ Γ.Call n) (Two RG (Scheme.Call.Reply Γ n)) β) :
      (Γ.beside n logs E).law p = E.law (sample (Γ.start n) >>= fun b => Prod.fst <$> p.serve host b) := ext_mean fun φ => by
    have : (Γ.beside n logs E).answer = under E.answer host := by
      funext x u
      rcases x with y | x
      · exact ext_mean fun φ => (mean_map ..).trans ((mean_map ..).trans ((mean_lawWith_map ..).trans (by rw [lawWith_call]))).symm
      · rfl
    rw [Env.law_sample_seq, mean_bind, Env.mean_law, this]
    simp only [Env.mean_law, mean_lawWith_map, mean_lawWith_serve, Scheme.beside, mean_bind, mean_map]
  exact ⟨{ Ω := M.Ω, μ := M.μ, part := fun ω => Γ.beside n logs (M.part ω)
           still := fun ω x t hx => by
             rcases x with y | x
             · obtain ⟨v, e⟩ := M.still ω y t.2 hx
               exact ⟨v, by simp only [Scheme.beside, e, PMF.pure_map]; rfl⟩
             · cases hx
           mean := fun _ p φ => by simp only [law]; exact M.mean _ _ φ }⟩

/-! ## The game on tables is the game on records around the relay -/
theorem link_run (hg : N.Grows) (p : Prog L.Call Call.Reply β) (fin : β → N.St → N.Tally S → E.σ → ℝ≥0∞) {σ us s Y P C} (e : E.σ)
    (h : Linked pub σ s Y P C) :
    evG E (p.serve (code pub) (σ, us)) s.box Y (s.book, e) (fun y _ _ u => fin y.1 y.2.1 y.2.2 u.2) =
      evL E (p.serve Held.host s) P ((σ, us), C, e) fun y _ t => fin y.1 t.1.1 t.1.2 t.2.2 := by
  induction p using Prog.induction_do generalizing σ us s Y P C e with
  | hp a => exact (evG_pure ..).trans (by simp only [serve_pure, evL, ev_pure])
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, evG_bind, evG_map, evG_sample, evL, ev_bind, ev_map, ev_sample]
    exact mean_congr _ fun b _ => ih b e h
  | hc x k ih =>
    simp only [serve_seq, serve_call, evG_bind, evL, ev_bind]
    exact link_step hg x h fun y _ _ _ _ _ _ e' h' => ih y e' h'
theorem evG_alike {q q' : L.Code β} (a : Alike q q') (m Y u F) : evG E q m Y u F = evG E q' m Y u F := by
  simp only [evG, ev, mean_lawWith_serve, a.lawWith_eq]
theorem pr_id (p : PMF Prop) : Textbook.pr p id = (p True).toReal := by
  rw [Textbook.pr, ← mean_ind_true, ← mean_ind]; rfl
variable [Fintype K] [Nonempty K]
omit [Fintype K] [Nonempty K] in
theorem tables_eq {A : L.Foe} {a q d h n} (f : Fits E A a q d h n) :
    Box.chance Box.State.entry (L.Γ.beside L.n True E) (player r A) id = E.Pr ((Net.real r).run (L.relay.run A.shadow) ()) := by
  rw [Box.chance, pr_id, Env.Pr, real_run, pr_aside]
  refine congrArg _ ?_
  let deal (z : L.box.Coins) := L.box.deal (fun e => (L.gen (z.1 e)).1) z
  let W (a : α) (σ : N.St) (u : N.Tally S) (e : E.σ) := mean (lawWith E.answer (N.win a σ) e) fun y => ind (y.1 ∧ u.2 ≤ r)
  have left : (L.Γ.beside L.n True E).law ((Box.game Box.State.entry Prop).run (player r A).shadow ()) True =
      mean (L.Γ.start L.n) fun b => mean E.start fun e => mean (unif L.box.Coins) fun z =>
        evG E ((player r A).shadow (deal z).pub) (deal z) (fun _ => none) (b, e) fun w _ _ _ => ind w := by
    refine (pr_aside (L.Γ.beside L.n True E) _).trans ((mean_bind ..).trans (mean_congr _ fun b _ => (mean_map ..).trans
      (mean_congr _ fun e _ => (ev_draw ..).trans (mean_congr _ fun z _ => ?_))))
    exact (ev_bind (g := side L E) (ν := fun _ => unif L.Y) (((player r A).shadow (deal z).pub).serve (boxed L) (deal z))
      (fun w => pure w.1) _).trans (congrArg _ (funext fun _ => funext fun _ => funext fun _ => ev_pure ..))
  rw [left, mean_comm]
  refine mean_congr _ fun e _ => ?_
  simp only [ev_bind, ev_map, ev_left]
  have inner (b z) : evG E ((player r A).shadow (deal z).pub) (deal z) (fun _ => none) (b, e) (fun w _ _ _ => ind w) =
      mean (lawWith E.answer N.start e) fun y => evG E ((A.shadow (y.1.1, (deal z).pub, fun j => (b.key j).1)).serve (code (deal z).pub)
        (y.1.2, fun _ => [], 0)) (deal z) (fun _ => none) (b, y.2) fun w _ _ u => W w.1 w.2.1 w.2.2 u.2 := by
    simp only [player, Attacker.shadow, shadow_after, ← Prog.bind_eq, evG_bind, evG_machine, evG_keys, aux, lawWith_call, ownLaw, mean_pure]
    refine mean_congr _ fun y _ => ?_
    rw [← evG_alike (shadow_serve _ (f.counts.2 _) (fun _ u => stays_plain (code_pointwise f.oracle) u) _ _), ← Prog.bind_eq, evG_bind]
    congr 1; funext w m Y u
    exact (evG_map ..).trans (evG_machine ..)
  simp only [inner]
  rw [mean_congr _ fun b _ => mean_comm .., mean_comm]
  refine mean_congr _ fun y _ => ?_
  simp only [ev, mean_lawWith_serve, relay_run, aside, mean_lawWith_map]
  symm
  refine (ev_bind (g := under (under E.answer (keeps Cell.law)) records) (ν := fun _ => unif L.Y) (T := fun _ => none)
    (e := ((y.1.2, fun _ => [], 0), fun _ => none, y.2)) _ _ fun a _ t => W a t.1.1 t.1.2 t.2.2).trans ((ev_sample ..).trans (mean_congr _ fun b hb => ?_))
  simp only [ev_bind, ev_sample, ev_pure]
  refine mean_congr _ fun z _ => (evL_up _ _).trans ?_
  simp only [evR, records, ev_map, ev_left, Net.pub, mean_lawWith_pure]
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact (link_run (s := ⟨N.shown y.1.2, deal z, ⟨k, [], ∅⟩⟩) f.grows _ W y.2
    ⟨rfl, ⟨rfl, fun _ x => False.elim x, fun _ x => False.elim x, by simp, by simp⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).symm
omit [Fintype K] [Nonempty K] in
theorem player_meets {A : L.Foe} {a q d h n} (f : Fits E A a q d h n) :
    (player r A).Meets Box.strings (Law.Plain (Box.queried (Sum.elim a fun _ => false)) · 1) q d (2 * h) := by
  refine ⟨f.counts.1, fun pub => ?_⟩
  obtain ⟨c1, c2, c3⟩ := calls_code (L := L) (pub := pub) (o := Box.strings) (w := 1) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ _ => Bool.toNat_le _
  refine caps_after.2 (Law.spends_of_calls (c1 _).law (Nat.zero_le _) fun y m l => caps_after.2
    (Law.spends_of_calls (c2 _).law (Nat.zero_le _) fun vk m' l' => ?_))
  exact (caps_counted c3 (fun _ _ => .map (c1 _)) (f.counts.2 _) (fun _ s u => plain_served (code_pointwise f.oracle) u s) _).mono
    (fun _ => id) le_rfl le_rfl (by omega)
theorem steps : Steps := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f
  refine ⟨?_, ⟨player_meets f, tabled_beside f.tabled⟩, tables_eq f⟩
  rw [Link.real, Box.chance, Box.chance, pr_id, pr_id]
  exact (logged G RG L.Γ L.n E).1 _
theorem lasts : Lasts := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f P pairs η p find small
  obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := steps G I α K S T RG N L E r A a q d h n f
  have e : 8 * ((q : ℝ) + (2 * h : ℕ)) * (L.box.ν : ℕ) / Fintype.card K = η := by simp [η]
  have g := (Tables.main.2.1 K _ Prop _ L.box _ P _ q d (2 * h) s2 s3 1 (fun pub _ x j =>
    (Set.ncard_le_one (Set.toFinite _)).2 fun e a e' b => L.apart _ _ (a.2.symm.trans b.2)) (by rw [e]; exact small) id).2.1
  rw [e, s4, Nat.cast_one, one_mul] at g
  have t := realizes G I α S T RG N r (L.relay.run A.shadow) E n f.grows
    (law_relay rfl (calls_held _ rfl (fun _ => rfl) (fun _ => id) (fun _ _ => False.elim ∘ by simp) fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩) f.opens)
  refine s1.trans ?_
  rw [add_comm]
  refine add_le_add_right ?_ _
  rw [← Real.sq_sqrt (show 0 ≤ Box.chance Box.State.point _ P id from ENNReal.toReal_nonneg)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (g.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left t _)) _)) 2
theorem thrifty : Thrifty := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f
  refine ⟨fun e i => ?_, fun B i k => ⟨fun o hB => ?_, fun hB => ?_⟩, fun x s hx => ?_⟩
  · refine calls_shadow_skel ((Tables.main.2.2 K _ Prop _ L.box _ (player r A) _ q d (2 * h) (player_meets f) (tabled_beside (logs := True) f.tabled) e).1.2 i)
      (fun _ u => plain_none (by rintro ((_ | _) | _) <;> simp) u) (fun z _ => ?_) _
    dsimp only; split_ifs
    · trivial
    swap; · trivial
    refine Puncture.calls_watch _ _ _ _ _ _ (Law.calls_map.2 (law_serve (c := (· matches .open ..)) (fun c s => ?_) ?_ _))
    · rcases c with _ | _ | _ | _ | _ <;> simp only [Box.host]
      · split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · generalize Box.pickOne _ = o
        rcases o with _ | _
        · refine .map ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
        · trivial
      · trivial
      · trivial
      · exact .map (.call_zero rfl _)
    · obtain ⟨c1, c2, c3⟩ := calls_code (L := L) (pub := (Box.plant e i z).pub) (o := (· matches .open ..)) (w := 0)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => le_rfl
      refine (congrArg (Law.Calls _ · 0) ((skel_after ..).trans (congrArg _ (funext fun _ => (skel_after ..).trans
        (congrArg _ (funext fun _ => skel_served ..)))))).mpr ?_
      have c4 {β} (p : Prog L.Call Call.Reply β) (s) : (p.serve (code (Box.plant e i z).pub) s).Calls (· matches .open ..) 0 :=
        Prog.Calls.serve (k := 0) (m := 0) (fun x s => (c3 x s).mono (by simp)) (Prog.Calls.none p 0) s
      exact (Prog.Calls.bind (c1 _) fun _ => .bind (c2 _) fun _ => .bind (c4 _ _) fun _ => .map (c1 _)).law
  · exact law_relay rfl (calls_held _ rfl (fun _ => rfl) (by rintro (_ | _ | _ | _) <;> exact id) (fun _ _ => False.elim ∘ by simp)
      fun _ _ _ _ _ _ => ⟨id, fun _ => id⟩) hB i
  · exact law_relay rfl (calls_held _ rfl (fun _ => rfl) (by rintro (_ | _ | _ | _) <;> exact id) (fun _ _ => False.elim ∘ by simp)
      fun _ _ _ _ _ _ => ⟨id, fun _ => id⟩) hB i
  · rcases x with (y | _ | _ | _) | ⟨k, ct, z⟩ | _ | _ | _ <;> try cases hx
    · exact ⟨up (.pub (.ask y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · refine ⟨s.read (.str k) ct z, ?_, rfl⟩
      unfold Held.read; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
end Adaptive.Records
