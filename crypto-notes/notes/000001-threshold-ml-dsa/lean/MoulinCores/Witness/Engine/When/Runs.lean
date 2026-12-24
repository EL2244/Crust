import MoulinCores.Witness.Engine.When.Notes

/-! # On the functionality, the three batches pass on true runs on each path -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {a₀ : F.Index} {m : ℕ} {all : Bool}

theorem coordinator_cut (g : Fin 3 → F.Dg) (msg : Bytes) : coordinator X c a₀ g msg = opening X c g >>= ending X c a₀ (g 2) msg := by
  rw [coordinator, opening, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun k => ?_)
  cases k with
  | none => rfl
  | some k => simp only [prepare, batch, ending, closing, LawfulMonad.bind_assoc, pure_bind]

/-- Taking a result leaves the list of requests and the noise. -/
theorem collect_orders (j n) (u : F.Home ∅ C' × (F.setting ∅ C').Func) :
    Meet true (step X N H T hash key (.inr (.collect j n)) u) fun x => x.2.1.orders = u.1.orders ∧ x.2.1.noise = u.1.noise := by
  obtain ⟨s, f⟩ := u
  rw [step_turn, turn]
  refine .map ?_
  split
  · split_ifs
    · rw [plain_bind]
      refine Meet.seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun r _ => ?_
      cases r.1 <;> exact .ret ⟨rfl, rfl⟩
    · exact .ret ⟨rfl, rfl⟩
  · exact .ret ⟨rfl, rfl⟩

/-- The rest of a batch of attempts leaves the requests, and its terms give the reply and the notes. On some path they are zero, if they may be. -/
theorem closing_termed (J : Joined X m) (fl : Flat X) (good : X.profile.Ok X.matching) (ha : a₀.val = 0) {g g₁ salt rid n s f B w}
    (b : Begun ((order c .attempts g₁ salt).program' (X.layout (order c .attempts g₁ salt))) rid (n + 1) f B w g) :
    let o := order c .attempts g₁ salt; let P := o.program' (X.layout o); let h := B.hand (f.streams B.req.prog rid)
    (all = false → ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a₀) + P.summed h e' (.terms a₀) = 0) →
    Meet all (lawWith (step X N H T hash key) (closing X c o rid n g) (s, f)) fun x => (x.2.1.orders = s.orders ∧ x.2.1.noise = s.noise) ∧
      Termed c o P h a₀ w x.1 ∧ (all = false → x.1 (.terms a₀) = (fun _ => (flat p : Fq)) ∧ ∀ j ∈ p.signers c, x.1 (.void a₀ j) = 0) := by
  intro o P h zero
  have has : o.Has .attempts a₀ := ⟨rfl, by simp [o, order, ha]⟩
  have gd := (good.good (.inl o) _ (if_pos (show 0 < F.most from ha ▸ a₀.2))).1
  have one (x) (hx : P.IsSum (.prog x)) : x = .terms a₀ := by
    obtain ⟨_, S, term, ws, cut, b, ⟨⟩, hx⟩ := hx
    have u := uses_of_role (x := x) (by rw [hx]; nofun)
    have cl := class_role (L := X.layout o) u
    rw [hx] at cl
    cases x <;> cases b <;> simp [roleClass, cls] at cl
    exact congrArg _ (Fin.ext ((Nat.lt_one_iff.1 u.2).trans ha.symm))
  let ν (j : p.Party) : F.Spot := .void a₀ j
  have nt := Notes.noted (M := X.matching) (hash := hash) (rule := rule F C') (y := fun _ => ()) (p₀ := .terms a₀) (S := p.signers c) (cut := Order.cells (p := p))
    (ν := ν) (φ := fun _ d => if Order.Void d then 1 else 0) (all := all) rfl gd.shape rfl (fl _) b
    ⟨⟨_, _, _, role_terms has⟩, fun j hj => ⟨role_void ⟨has, hj⟩, (round_uses (x := .void a₀ j) ⟨has, hj⟩).trans (round_uses (x := .terms a₀) has).symm⟩,
      fun e e' => show _ = ∑ j ∈ p.signers c, o.ownTerm a₀ j (P.own j h (w j)) + P.summed h 0 (.terms a₀) from
      congrArg₂ (· + ·) (sum_congr rfl fun j _ => privately_terms has ..) ((summed_terms _ _ has).trans (summed_terms _ _ has).symm)⟩
    (fun z x S term ws cut b hx e e' => by
      obtain rfl := one x ⟨_, _, _, _, _, _, rfl, hx⟩
      cases (role_terms has).symm.trans hx
      exact zero z e e') fun _ => one
  refine Meet.seq (Φ := fun x => x.2.1 = s ∧ Termed c o P h a₀ w x.1 ∧
      (all = false → x.1 (.terms a₀) = (fun _ => (flat p : Fq)) ∧ ∀ j ∈ p.signers c, x.1 (.void a₀ j) = 0))
    (by
      rw [law_engine]
      refine .map (nt.mono fun _ _ ⟨d, d₀, z⟩ => ⟨rfl, ⟨d, z⟩, fun a => ?_⟩)
      have c0 : Order.cells (p := p) 0 = 0 := by unfold Order.cells; split_ifs <;> simp; rfl
      obtain rfl := d₀ a
      exact ⟨z.1.trans ((congrArg _ (funext fun _ => by simp [c0])).trans (rule_zero a₀)), fun j hj => (z.2.2 j hj).trans
        (if_neg fun ⟨_, v⟩ => absurd v (by decide +kernel : ¬ (0 : Fq) = -1))⟩) fun ⟨out, s', f'⟩ ⟨e, t⟩ => ?_
  refine (Meet.forM (Inv := fun _ x => x.1.orders = s.orders ∧ x.1.noise = s.noise) _ [] (fun _ j _ u _ i => ?_) (by rw [show s' = s from e]; exact ⟨rfl, rfl⟩)).seq
    fun _ i => .ret ⟨i, t⟩
  exact Meet.seq (.call (.of_all (collect_orders j _ u))) fun _ z => .ret ⟨z.1.trans i.1, z.2.trans i.2⟩

variable (X c) in
/-- `Closed`, where the requests, the streams and the replies also meet `R`. -/
def ClosedBy (R : (Program → F.Order) → (Program → F.Sources × F.Values) → F.Values → Prop) (key : Key) (a₀ : F.Index)
    (W : p.Party → F.Index → Vec 6 Fq) (out : F.Values) (s : F.Home ∅ C') : Prop :=
  Booked c key s ∧ ∃ (g : Program → F.Dg) (salt : Program → p.Party → F.Dg) (a : Program → F.Sources × F.Values) (w : Program → p.Party → F.Index → Vec 6 Fq)
    (e : Program → F.Values) (z : Program → (F.setting ∅ C').Outs),
    let o (k : Program) := order c k (g k) (salt k); let P (k : Program) := (o k).program' (X.layout (o k)); let h (k : Program) := handOf (C' := C') key (a k)
    R o a (e .attempts) ∧ (∀ k, (P k).TrueRun (h k) (w k) (e k)) ∧ out (.terms a₀) = e .attempts (.terms a₀) ∧
    Termed c (o .attempts) (P .attempts) (h .attempts) a₀ W (e .attempts) ∧
    ∀ j ∈ p.signers c, ∀ k, ∃ r, s.results j (turnOf k) = some r ∧ (k = .attempts → r.shown (.terms a₀) = e k (.terms a₀) ∧
      ∀ l ∈ p.signers c, r.shown (.void a₀ l) = e k (.void a₀ l)) ∧ ∀ κ n sl, (∀ v, (P k).out κ n = some v → v.wire.slot = sl) →
      ((r.held κ n).map (·.point)).getD 0 =
        (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1 ((((P k).out κ n).map fun v => (P k).wire v.wire none (h k) (e k)).getD 0) (z k κ n) j
theorem ClosedBy.closed {R W out s} (h : ClosedBy X c R key a₀ W out s) : Closed X c key a₀ W out s :=
  let ⟨b, g, salt, a, w, e, z, _, x⟩ := h; ⟨b, g, salt, a, w, e, z, x⟩

/-- The three batches on all paths, or on a path with the noises `y₀` and zero terms. -/
theorem runs_meet (good : ProgramsGood) {k ε} (fit : Fit X k ε N key a₀) (ap : Apart c hash) (g : Fin 3 ↪ F.Dg) (t) (y₀ : p.Party → Pair)
    (zero : all = false → ∀ salt (w : p.Party → F.Index → Vec 6 Fq), (∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y₀ j)) →
      let o := order c .attempts (g 1) salt; let P := o.program' (X.layout o); let h := handOf (C' := C') key (t (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a₀) + P.summed h e' (.terms a₀) = 0) :
    Meet all (lawWith (step X N H T hash key) (opening X c g) ({}, start t)) fun m => ∃ o rid, m.1 = some (key.pub, o, rid) ∧
      let W (j : p.Party) := ((m.2.2.records rid).bind (·.priv j)).getD 0
      Meet all (lawWith (step X N H T hash key) (closing X c o rid 2 (g 2)) m.2) fun x =>
        ClosedBy X c (fun o a e => (∀ k, a k = t (hash (.name (.inl (o k))))) ∧ (all = false → e (.terms a₀) = (fun _ => (flat p : Fq)) ∧
          ∀ j ∈ p.signers c, e (.void a₀ j) = 0)) key a₀ W x.1 x.2.1 ∧
        (all = false → ∀ j ∈ p.signers c, W j a₀ = image key.1.2 (y₀ j) ∧ x.2.1.noise (2, 0) j = modq (y₀ j).1) := by
  obtain ⟨J, bare, -, ha, hN, -, -, -, ht⟩ := fit
  have gd := (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1
  have most : 0 < F.most := ha ▸ a₀.2
  have ne {i j : Fin 3} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  have roles := J.frame.roles c
  have ne' : (F.preparers c).toList ≠ [] := by
    simpa using ((card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega) : (p.signers c).Nonempty).mono roles.1).ne_empty
  obtain ⟨st, hst, e⟩ := step_key (X := X) (N := N) (H := H) (T := T) (hash := hash) (f := start t) ht rfl
  rw [opening, lawWith_seq, ask, lawWith_call, e, PMF.pure_bind]
  dsimp only
  rw [lawWith_seq, ask, lawWith_call, step_fix, PMF.pure_bind]
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀
  generalize hf : ({ ({ start t with store := st } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have first : Between c key 0 s₀ f₀ ∧ s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ f₀.records = (fun _ => none) ∧ f₀.made = (fun _ => none) ∧
      s₀.desk.book.requests = [] ∧ s₀.batch = (fun _ => none) ∧ f₀.hid = t := by
    subst hs hf
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, hst.1, by simp [Tagged, bare]⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs hf
  obtain ⟨bt, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := first
  refine (meet_batch (k := .kits) (g := g 0) (g₁ := g 1) drives J (flat_of bare) gd most y₀ bt (by simp [q₁]) (by simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => by rw [q₃]) ⟨by rw [q₄], by rw [q₆]⟩ fun _ _ _ _ e => nomatch e).seq fun ⟨o₀, s₁, f₁⟩ a₀' => ?_
  dsimp only at a₀' ⊢
  obtain ⟨salt₀, w₀, e₀, -, tr₀, -, os₀, r₀, re₀, -⟩ := a₀'.run
  refine (meet_batch (k := .nonces) (g := g 1) (g₁ := g 1) drives J (flat_of bare) gd most y₀ a₀'.between (by rw [os₀]; simp [order, q₁])
    (by rw [a₀'.book.2.1]; simp [q₂]) (fun _ _ y h => nomatch ((carries_of most).1 h).1)
    (fun salt => (re₀ _ (ap .nonces .kits _ _ salt _ (by simp))).trans (by rw [q₃]))
    ⟨(a₀'.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄]), by rw [a₀'.kept.2.1, update_of_ne (ne (by decide)), q₆]⟩ fun _ _ _ _ e => nomatch e).seq fun ⟨o₁, s₂, f₂⟩ a₁ => ?_
  dsimp only at a₁ ⊢
  obtain ⟨salt₁, w₁, e₁, -, tr₁, -, os₁, r₁, re₁, -⟩ := a₁.run
  have b₁ : s₂.batch (g 1) = some 1 := by rw [a₁.kept.2.1, update_self]
  have h := a₁.between
  have dg : f₂.made (g 2) = none ∧ s₂.batch (g 2) = none :=
    ⟨(a₁.kept.2.2.2 _ (ne (by decide))).trans ((a₀'.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄])),
      by rw [a₁.kept.2.1, update_of_ne (ne (by decide)), a₀'.kept.2.1, update_of_ne (ne (by decide)), q₆]⟩
  refine (meet_draws h).seq fun ⟨salt, x⟩ ⟨a, b, d, e, hx, hd⟩ => ?_
  dsimp only at hx hd ⊢
  subst hx
  refine (meet_starts (k := .attempts) (g₁ := g 1) (s := { s₂ with salts := a }) (f := { f₂ with count := b, salt := d, stood := e }) J.profile most y₀
    h.keyed.1 h.sizes (by show ∀ o ∈ s₂.orders, _; rw [os₁, os₀]; simp [order, q₁]) (fun j => h.idle j 2 le_rfl)
    (by show s₂.desk.book.tries + _ ≤ _; rw [a₁.book.2.1, a₀'.book.2.1]; simpa [q₂] using hN) (fun j hj y z => ?_)
    (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1, (hd j hj).2.2.1, (hd j hj).2.2.2 ▸ h.known.2⟩)
    ((re₁ _ (ap .attempts .nonces _ _ salt _ (by simp))).trans ((re₀ _ (ap .attempts .kits _ _ salt _ (by simp))).trans (by rw [q₃])))).seq
    fun ⟨rid', s₃, f₃⟩ ⟨hr, w, jn⟩ => .ret ?_
  · obtain rfl := ((carries_of most).1 z).2
    show s₂.desk.book.Free j c (.nonce ((s₂.batch (g 1)).getD 2, 0)) ∧ Item.batch (.nonce ((s₂.batch (g 1)).getD 2, 0)) < 2
    rw [b₁, Option.getD_some]
    refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1, a₀'.book.1, q₅]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
    simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
  dsimp only at hr jn ⊢
  obtain rfl := hr ne'
  refine ⟨_, _, rfl, ?_⟩
  have rest := meet_rest (all := true) (N := N) (H := H) (T := T) (g := g 2) drives J (flat_of bare) gd most 0 h dg nofun (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩)
    ⟨jn.func, let ⟨B, os, ru, no, x₁, x₂, x₃, x₄, x₅⟩ := jn.home; ⟨B, os, ru, no, x₁, x₂, x₃, x₄, fun j a b => ⟨(x₅ j a b).1, nofun⟩⟩⟩
  obtain ⟨⟨d₂, re, st', hf, -, -, hB, some', hst', -⟩, B, os, ru, no, hs, -, lst, -, run⟩ := jn
  set o := order (F := F) c .attempts (g 1) salt with ho
  set rid := hash (.name (.inl o))
  let B₀ : (F.setting ∅ C').Record := { fresh X f₂ o with priv := fun j => if j ∈ (F.preparers c).toList then some (w j) else none }
  have rec' : f₃.records rid = some B₀ := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (some' ne')
    rw [hf]; show re rid = _
    rw [hz] at hB ⊢; exact congrArg some hB
  have hand : B₀.hand (f₃.streams B₀.req.prog rid) = handOf key (f₂.hid rid) := by
    subst hf
    simp only [Record.hand, handOf, Func.streams, h.known.1, Option.getD_some, B₀, fresh, Order.request]
    congr 1
    · funext k' x; rw [reads_none]; rfl
    · funext k' x; rw [reads_none]; rfl
    · exact h.known.2.1.2
  obtain ⟨j₀, hj₀⟩ : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  have tm := closing_termed (N := N) (H := H) (T := T) (hash := hash) (key := key) (rid := rid) (s := s₃) (f := f₃) (B := B₀) (w := w) (g := g 2) (n := 2) (all := all) J (flat_of bare) gd ha
    ⟨⟨rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩, fun j hj => ⟨if_pos (mem_toList.2 hj), by rw [hf]; exact hst' j (mem_toList.2 hj)⟩,
      by rw [hf]; exact dg.1⟩
  have t₂ : f₂.hid = t := a₁.kept.2.2.1.trans (a₀'.kept.2.2.1.trans q₇)
  have hy (z : all = false) (j) (hj : j ∈ p.signers c) := (run j (mem_toList.2 (roles.1 hj)) hj).2 y₀ (by simp [z]) rfl a₀ ha
  have hW (j) (hj : j ∈ p.signers c) : ((f₃.records rid).bind (·.priv j)).getD 0 = w j := by simp only [rec', Option.bind_some, B₀, if_pos (mem_toList.2 (roles.1 hj)), Option.getD_some]
  refine ((tm fun z => by rw [hand, t₂]; exact zero z salt w fun j hj => (hy z j hj).1).and rest).mono
    fun x _ ⟨⟨⟨or, ns⟩, ⟨d', d₁', d₂', d₃'⟩, fl⟩, a₂⟩ => ⟨?_, fun z j hj => ⟨by rw [hW j hj]; exact (hy z j hj).1, by rw [ns, hs]; exact (hy z j hj).2⟩⟩
  obtain ⟨salt₂, w₂, e₂, pb, tr₂, -, os₂, r₂, -⟩ := a₂.run
  obtain rfl : salt₂ = salt := by
    have := List.append_cancel_left (os₂.symm.trans (or.trans (by rw [hs]; exact lst.1)))
    exact congrArg Order.salt (List.head_eq_of_cons_eq this)
  have has : o.Has .attempts a₀ := ⟨rfl, by simp [o, order, ha]⟩
  have pu {y} (u : Uses o y) (hc : cls y ≠ .input ∧ cls y ≠ .kept ∧ cls y ≠ .loose) : x.1 y = e₂ y :=
    (pub_uses u hc _).symm.trans ((congrFun pb y).trans (pub_uses u hc _))
  have bk := a₂.book
  rw [b₁] at bk
  refine ⟨booked_of most q₅ a₀'.book a₁.book bk a₂.between.keyed a₂.between.still, fun _ => g 1,
    fun | .kits => salt₀ | .nonces => salt₁ | .attempts => salt₂,
    fun | .kits => f₀.hid (hash (.name (.inl (order c .kits (g 1) salt₀)))) | .nonces => f₁.hid (hash (.name (.inl (order c .nonces (g 1) salt₁)))) | .attempts => f₂.hid rid,
    fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂, fun | .kits => e₀ | .nonces => e₁ | .attempts => e₂, fun _ => 0,
    ⟨fun | .kits => congrFun q₇ _ | .nonces => congrFun (a₀'.kept.2.2.1.trans q₇) _ | .attempts => congrFun t₂ _, fun z =>
      ⟨(pu (y := .terms a₀) has (by simp [cls])).symm.trans (fl z).1, fun j hj => (pu (y := .void a₀ j) ⟨has, hj⟩ (by simp [cls])).symm.trans ((fl z).2 j hj)⟩⟩,
    fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂, pu (y := .terms a₀) has (by simp [cls]),
    ⟨d', (pu (y := .terms a₀) has (by simp [cls])).symm.trans d₁', ?_, fun j hj => (pu (y := .void a₀ j) ⟨has, hj⟩ (by simp [cls])).symm.trans (d₃' j hj)⟩, fun j hj k' => ?_⟩
  · rw [d₂', hand]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp only [hW j hj])
  have pts {P : (F.setting ∅ C').Program} {rid h e g} (κ n sl) (hz : ∀ v, P.out κ n = some v → v.wire.slot = sl) :
      (((resultOf P rid h e g j).held κ n).map (·.point)).getD 0 =
        (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1 (((P.out κ n).map fun v => P.wire v.wire none h e).getD 0) 0 j := by
    simp only [resultOf]
    cases e' : P.out κ n
    · simp [Points.fill]
    · rw [← hz _ e']; rfl
  cases k' with
  | kits => exact ⟨_, (a₂.kept.1 j 0 (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans (r₀ j hj)), nofun, pts⟩
  | nonces => exact ⟨_, (a₂.kept.1 j 1 (by decide)).trans (r₁ j hj), nofun, pts⟩
  | attempts =>
    refine ⟨_, r₂ j hj, fun _ => ⟨?_, fun l hl => ?_⟩, pts⟩
    · simp only [resultOf, Program.showing, role_terms (o := order c .attempts (g 1) salt₂) has]
      exact pub_uses (x := .terms a₀) has (by simp [cls]) _
    · simp only [resultOf, Program.showing, role_void (o := order c .attempts (g 1) salt₂) (j := l) ⟨has, hl⟩]
      exact pub_uses (x := .void a₀ l) ⟨has, hl⟩ (by simp [cls]) _

theorem runs_closed (good : ProgramsGood) {k ε} (fit : Fit X k ε N key a₀) (ap : Apart c hash) (g : Fin 3 ↪ F.Dg) (t) :
    ∀ m ∈ (lawWith (step X N H T hash key) (opening X c g) ({}, start t)).support, ∃ o rid, m.1 = some (key.pub, o, rid) ∧
      ∀ x ∈ (lawWith (step X N H T hash key) (closing X c o rid 2 (g 2)) m.2).support,
        Closed X c key a₀ (fun j => ((m.2.2.records rid).bind (·.priv j)).getD 0) x.1 x.2.1 := fun m hm =>
  let ⟨o, rid, e, h⟩ := runs_meet (all := true) good fit ap g t 0 nofun m hm; ⟨o, rid, e, fun x hx => (h x hx).1.closed⟩

end MoulinCores.Run.Honest
