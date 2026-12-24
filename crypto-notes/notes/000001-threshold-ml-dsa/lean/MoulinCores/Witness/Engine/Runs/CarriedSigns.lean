import MoulinCores.Witness.Engine.Nine
import MoulinCores.Witness.Engine.Runs.Carried

/-! # The run that carries blocks can sign -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired MoulinCores.Witness Circuits
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {m : ℕ}

/-! ## Books -/
section Books
variable {n n' : ℕ} {b : Option ℕ} {y : Item p} (most : 0 < F.most)
include most
theorem names_on {i} : (reqOn F c n' b).Names n i y ↔ i = 0 ∧ (y = .nonce (n', 0) ∨ ∃ l, y = .block ((b.getD n, 0), l)) := by
  simp only [Request.Names, reqOn, Nat.lt_one_iff]
  exact and_congr_right fun e => by subst e; cases b <;> simp [most, Request.blockAt]
theorem carries_on : (reqOn F c n' b).Carries y ↔ y = .nonce (n', 0) ∨ ∃ k l, b = some k ∧ y = .block ((k, 0), l) := by
  cases b <;> simp [Request.Carries, reqOn, most]
theorem new_on : (reqOn F c n' b).New n y ↔ b = none ∧ ∃ l, y = .block ((n, 0), l) := by cases b <;> simp [Request.New, reqOn, most, most.ne']
/-- After a join and a pass the named items are bound, the attempt is ready, and the kit stays. -/
theorem after_pass (B : Book p) (j : p.Party) : let r := reqOn F c n' b
    let B' := ((B.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j
    B'.held j (.nonce (n', 0)) = some (.bound (n, 0)) ∧ (∀ l, B'.held j (.block ((b.getD n, 0), l)) = some (.bound (n, 0))) ∧
    B'.phase j (n, 0) = some (.ready, { msg := [] }) ∧ (B.held j (.kit (0, 0)) = some .free → B'.held j (.kit (0, 0)) = some .free) := by
  intro r B'
  let B₁ := (B.mark j r.Carries (.locked n)).setStatus j n .joined
  have whole : ∀ y, r.Names n 0 y → r.New n y ∨ B₁.held j y = some (.locked n) := fun y h => by
    have lock (z : r.Carries y) : B₁.held j y = some (.locked n) := by simp only [B₁, Book.setStatus, Book.mark, update_self, if_pos z]
    rcases ((names_on most).1 h).2 with rfl | ⟨l, rfl⟩
    · exact .inr (lock ((carries_on most).2 (.inl rfl)))
    · cases b with
      | none => exact .inl ((new_on most).2 ⟨rfl, l, rfl⟩)
      | some k => exact .inr (lock ((carries_on most).2 (.inr ⟨k, l, rfl, rfl⟩)))
  have bound (y) (h : r.Names n 0 y) : B'.held j y = some (.bound (n, 0)) := by
    simp only [B', Book.pass, update_self]
    have ex : ∃ i, (r.program = .attempts ∧ i < r.size ∧ ∀ y, r.Names n i y → r.New n y ∨ B₁.held j y = some (.locked n)) ∧ r.Names n i y :=
      ⟨0, ⟨rfl, Nat.one_pos, whole⟩, h⟩
    rw [dif_pos ex, ((names_on most).1 ex.choose_spec.2).1]
  refine ⟨bound _ ((names_on most).2 ⟨rfl, .inl rfl⟩), fun l => bound _ ((names_on most).2 ⟨rfl, .inr ⟨l, rfl⟩⟩), ?_, fun k => ?_⟩
  · simp only [B', Book.pass, update_self]; exact if_pos ⟨trivial, rfl, Nat.one_pos, whole⟩
  · simp [B', r, Book.pass, Book.setStatus, Book.mark, new_on most, carries_on most, names_on most, k]
end Books

/-! ## Values -/
section Values
variable {g₁ g₂ rid : F.Dg} {salt salt' : p.Party → F.Dg} {e e' : F.Values} {a : F.Sources × F.Values} {f : (F.setting ∅ C').Func} {i : F.Index}
  {w w' : p.Party → F.Index → Vec 6 Fq}
  (md : f.made g₂ = some (outputsOf ((orderOn c g₁ none salt).program' (X.layout (orderOn c g₁ none salt))) rid (handOf key a) e))
  (z : (orderOn c g₁ none salt).Has .attempts i)
include md z
theorem core_carried (l) : let h := handOn' X key f (orderOn c g₁ (some (g₂, rid)) salt') a
    coreValue (orderOn c g₁ (some (g₂, rid)) salt') h.t h.car i l = coreValue (orderOn c g₁ none salt) (handOf (C' := C') key a).t (handOf (C' := C') key a).car i l :=
  (if_neg (not_new _ _)).trans (car_residue md z l)
theorem bits_carried (ok : F.Ok) (T₂ : ((orderOn c g₁ none salt).program' (X.layout (orderOn c g₁ none salt))).TrueRun (handOf key a) w e)
    (T₃ : ((orderOn c g₁ (some (g₂, rid)) salt').program' (X.layout (orderOn c g₁ (some (g₂, rid)) salt'))).TrueRun
      (handOn' X key f (orderOn c g₁ (some (g₂, rid)) salt') a) w' e') (same : e' (.terms i) = e (.terms i)) (l) :
    let h := handOn' X key f (orderOn c g₁ (some (g₂, rid)) salt') a
    carryBits (orderOn c g₁ (some (g₂, rid)) salt') h.t e' h.car i l =
      carryBits (orderOn c g₁ none salt) (handOf (C' := C') key a).t e (handOf (C' := C') key a).car i l := by
  intro h
  rw [Point.carry_eq T₃ ok.circuits.1.layered.1 ok.circuits.1.layered.2 ok.engine.2.2 z,
    Point.carry_eq T₂ ok.circuits.1.layered.1 ok.circuits.1.layered.2 ok.engine.2.2 z, Order.reply, Order.reply, same]
  refine congrArg _ (funext fun
    | .inr _ => rfl
    | .inl n => (if_neg (not_new _ _)).trans ?_)
  exact (congrArg F.prE ((car_bit md (fun x => (T₂.1.1 .bit x).1) i l n).trans (if_pos z))).trans (prE_up _)
end Values
theorem top_value {o : F.Order} {L : F.Layout ∅ C'} {h e a} (hx : o.Has .attempts a) (hV : (o.program' L).Values h) (i b) :
    (((o.program' L).out .bit (.inr (.inl (a, i, b)))).map fun u => (o.program' L).wire u.wire none h e).getD 0 =
      upE F ((F.core.top b).value (Order.reply a e i) (carryBits o h.t e h.car a i)) :=
  (congrArg (fun t => (Option.map _ t).getD 0) (if_pos hx)).trans (wire_top _ _ _ (fun c => (hV.1 .bit c).1) a i b)
theorem point_value {o : F.Order} {L : F.Layout ∅ C'} {h e a} (hx : o.Has .attempts a) (i) :
    (((o.program' L).out .residue (true, a, i)).map fun u => (o.program' L).wire u.wire none h e).getD 0 =
      coreValue o h.t h.car a i + 16 * p.moved (Order.sumOfCells a e) i :=
  (congrArg (fun t => (Option.map _ t).getD 0) (if_pos hx)).trans (wire_point _ _ _ a i)

/-- On some path the run ends with a valid signature. -/
theorem can_carry (S : SignsAt) (J : Joined X m) (bare : F.tagged = false) (good : X.profile.Ok X.matching) {ε} (hR : F.rings.Ok ε) {a₀ : F.Index} (ha : a₀.val = 0)
    (hN : 2 ≤ N.tries) (hN' : 1 ≤ N.tests) (gk : GoodKey key) (g : Fin 4 ↪ F.Dg) (msg₀ msg : Bytes) (hw : ∀ i, ∃ x, p.Inside i x)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ hash t, ∃ r ∈ (lawWith (step X N H T hash key)
      (carrier X c a₀ g msg₀ msg) ({}, start t)).support, ∃ σ, r.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ [msg₀, msg] ⊆ r.2.1.desk.book.signed := by
  have most : 0 < F.most := ha ▸ a₀.2
  have sg : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne {i j : Fin 4} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  obtain ⟨a, y, V, pass, nonce, noise, -, pt⟩ := goodPoint p F C' X c m H key msg a₀ J ha gk.2.1 gk.2.2.1 gk.2.2.2 hw hc
  let num (o : F.Order) : Fin 4 := match o.program with
    | .kits => 0 | .nonces => 1 | .attempts => if o.carried a₀ (p.slot 0) = none then 2 else 3
  let hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z := fun
    | .name (.inl o) => g (num o) | z => (Setting.Hash.law _ z).support_nonempty.some
  let t (d : F.Dg) := if d = g 0 then a .kits else if d = g 1 then a .nonces else a .attempts
  have n₀ (salt) : hash (.name (.inl (order c .kits (g 1) salt))) = g 0 := rfl
  have n₁ (salt) : hash (.name (.inl (order c .nonces (g 1) salt))) = g 1 := rfl
  have n₂ (salt) : hash (.name (.inl (orderOn c (g 1) none salt))) = g 2 := congrArg g (if_pos rfl)
  have n₃ (salt) : hash (.name (.inl (orderOn c (g 1) (some (g 2, g 2)) salt))) = g 3 := congrArg g (if_neg nofun)
  have t₀ : t (g 0) = a .kits := if_pos rfl
  have t₁ : t (g 1) = a .nonces := (if_neg (ne (by decide))).trans (if_pos rfl)
  have t₂ : t (g 2) = a .attempts := (if_neg (ne (by decide))).trans (if_neg (ne (by decide)))
  have t₃ : t (g 3) = a .attempts := (if_neg (ne (by decide))).trans (if_neg (ne (by decide)))
  obtain ⟨st, hst, ek⟩ := step_key (X := X) (N := N) (H := H) (T := T) (hash := hash) (f := start t) gk.2.2.2 rfl
  refine ⟨hash, t, show Meet false _ _ from ?_⟩
  rw [carrier, lawWith_seq, ask, lawWith_call, ek, PMF.pure_bind]
  dsimp only
  rw [lawWith_seq, ask, lawWith_call, step_fix, PMF.pure_bind]
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀
  generalize hf : ({ ({ start t with store := st } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have first : Between c key 0 s₀ f₀ ∧ s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ f₀.records = (fun _ => none) ∧ f₀.made = (fun _ => none) ∧
      f₀.hid = t ∧ s₀.desk.book.requests = [] ∧ s₀.batch = (fun _ => none) := by
    subst hs hf
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, hst.1, by simp [Tagged, bare]⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs hf ek
  obtain ⟨bt, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := first
  refine (meet_batch (k := .kits) (g := g 0) (g₁ := g 1) drives J (flat_of bare) good most y bt (by simp [q₁]) (by simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => by rw [q₃]) ⟨by rw [q₄], by rw [q₇]⟩ fun _ _ _ _ e => nomatch e).seq
    fun ⟨o₀, s₁, f₁⟩ a₀' => ?_
  dsimp only at a₀' ⊢
  obtain ⟨salt₀, w₀, e₀, -, tr₀, -, os₀, r₀, re₀, -, -⟩ := a₀'.run
  refine (meet_batch (k := .nonces) (g := g 1) (g₁ := g 1) drives J (flat_of bare) good most y a₀'.between (by rw [os₀]; simp [order, q₁])
    (by rw [a₀'.book.2.1]; simp [q₂]) (fun _ _ y h => nomatch ((carries_of most).1 h).1)
    (fun salt => (re₀ _ (ne (i := 1) (j := 0) (by decide))).trans (by rw [q₃]))
    ⟨(a₀'.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄]), by rw [a₀'.kept.2.1, update_of_ne (ne (by decide)), q₇]⟩
    fun _ _ _ _ e => nomatch e).seq fun ⟨o₁, s₂, f₂⟩ a₁ => ?_
  dsimp only at a₁ ⊢
  obtain ⟨salt₁, w₁, e₁, -, tr₁, -, os₁, r₁, re₁, -, -⟩ := a₁.run
  simp only [n₀, n₁, a₀'.kept.2.2.1, q₅, t₀, t₁] at tr₀ r₀ re₀ tr₁ r₁ re₁
  have hid₂ : f₂.hid = t := a₁.kept.2.2.1.trans (a₀'.kept.2.2.1.trans q₅)
  have b₂ : s₂.batch = update (update (fun _ => none) (g 0) (some 0)) (g 1) (some 1) := by rw [a₁.kept.2.1, a₀'.kept.2.1, q₇]
  have rq₂ : s₂.desk.book.requests = [reqOf F c .kits ((s₀.batch (g 1)).getD 0), reqOf F c .nonces ((s₁.batch (g 1)).getD 1)] := by
    rw [a₁.book.1, a₀'.book.1, q₆]; rfl
  have tries₂ : s₂.desk.book.tries = 0 := by rw [a₁.book.2.1, a₀'.book.2.1]; simp [q₂]
  have rec₂ (d) (h₀ : d ≠ g 0) (h₁ : d ≠ g 1) : f₂.records d = none ∧ f₂.made d = none :=
    ⟨(re₁ _ h₁).trans ((re₀ _ h₀).trans (by rw [q₃])), (a₁.kept.2.2.2 _ h₁).trans ((a₀'.kept.2.2.2 _ h₀).trans (by rw [q₄]))⟩
  have held₂ (j) (hj : j ∈ p.signers c) : s₂.desk.book.held j (.kit (0, 0)) = some .free ∧ s₂.desk.book.held j (.nonce (1, 0)) = some .free := by
    have l₀ := a₀'.book.2.2.2 j hj; have l₁ := a₁.book.2.2.2 j hj
    simp only [loc, Loc.mk.injEq] at l₀ l₁
    have k₀ : s₁.desk.book.held j (.kit (0, 0)) = some .free := by
      simp [l₀.2.1, Book.pass, new_kit, show (reqOf F c .kits _).program = .kits from rfl]
    constructor <;>
      simp [l₁.2.1, Book.pass, Book.setStatus, Book.mark, new_nonce, carries_of most, k₀, show (reqOf F c .nonces _).program = .nonces from rfl]
  have rf₂ : reqFor c (g 1) none s₂.batch 2 = reqOn F c 1 none := by simp [reqFor, b₂]
  have zero₂ (salt w) (hw' : ∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y j)) := (pt (fun _ => g 1) (fun _ => salt) w hw').1
  refine (meet_batchOn (g := g 2) (g₁ := g 1) (cd := none) J bare good most y a₁.between.before
    (fun salt => by rw [os₁, os₀]; simp [q₁, order, orderOn]) (by omega) (fun j hj x h => ?_) (fun _ j _ => holding_new j)
    (fun salt => by rw [n₂]; exact (rec₂ _ (ne (by decide)) (ne (by decide))).1)
    ⟨(rec₂ _ (ne (by decide)) (ne (by decide))).2, by rw [b₂, update_of_ne (ne (by decide)), update_of_ne (ne (by decide))]⟩
    (fun salt x => by
      rw [show (fresh X f₂ (orderOn c (g 1) none salt)).car .bit x = _ from
        congrArg (·.car .bit x) (hand_new (X := X) (key := key) (f := f₂) (c := c) (g₁ := g 1) (salt := salt) (a := (default, 0)))]
      exact zero_mem _)
    fun salt w a' ha' hw' => ?_).seq fun ⟨⟨o₂, rid₂⟩, s₃, f₃⟩ a₂ => ?_
  · rw [rf₂] at h
    obtain rfl := ((carries_on most).1 h).resolve_right (by simp)
    exact ⟨⟨(held₂ j hj).2, _, by rw [rq₂]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
  · obtain rfl : a' = a₀ := Fin.ext (ha'.trans ha.symm)
    dsimp only
    rw [hand_new, n₂, hid₂, t₂]; exact zero₂ salt w hw'
  dsimp only at a₂ ⊢
  obtain ⟨salt₂, w₂, e₂, hrid, -, tr₂, su₂, os₂, -, re₂, ⟨md, hd⟩, hy₂⟩ := a₂.run
  obtain ⟨rq₃, tries₃, -, lo₃, same₃, mk₃, te₃⟩ := a₂.book
  simp only [hand_new, n₂, hid₂, t₂, rf₂] at hrid tr₂ su₂ re₂ md rq₃ lo₃
  subst hrid
  have st₂ := a₁.between.still
  have ap₃ (j) (hj : j ∈ p.signers c) := And.intro (lo₃ j hj) (after_pass (c := c) (n := 2) (n' := 1) (b := none) most s₂.desk.book j)
  simp only [loc, Loc.mk.injEq] at ap₃
  refine (meet_giveUp (f := f₃) msg₀ a₂.before.keyed.1 ⟨⟨reqOn F c 1 none, by rw [rq₃, rq₂]; rfl, rfl, if_pos most, fun _ => if_pos most⟩,
    reqOf F c .kits ((s₀.batch (g 1)).getD 0), by rw [rq₃, rq₂]; rfl, rfl⟩ sg
    (fun j hj => by rw [(ap₃ j hj).1.2.2]; exact (ap₃ j hj).2.2.2.1) (by rw [same₃.2.1, st₂.1])).seq
    fun ⟨_, x⟩ ⟨tp, sn, hl, ph, hx, tops₄, in₄, held₄⟩ => ?_
  dsimp only at hx ⊢
  subst hx
  set s₄ : F.Home ∅ C' := { s₃ with desk := { s₃.desk with book := { s₃.desk.book with tops := tp, signed := sn, held := hl, phase := ph } } }
  have b₄ : s₄.batch = update s₂.batch (g 2) (some 2) := a₂.kept.2.1
  have rf₃ : reqFor c (g 1) (some (g 2, g 2)) s₄.batch 3 = reqOn F c 1 (some 2) := by
    simp [reqFor, b₄, b₂, update_of_ne (ne (i := 1) (j := 2) (by decide))]
  have free₄ (j) (hj : j ∈ p.signers c) : hl j (.kit (0, 0)) = some .free ∧ hl j (.nonce (1, 0)) = some .free ∧ ∀ l, hl j (.block ((2, 0), l)) = some .free := by
    obtain ⟨⟨-, u, -⟩, u₁, u₂, -, u₃⟩ := ap₃ j hj
    refine ⟨?_, ?_, fun l => ?_⟩ <;> rw [held₄ j hj, u]
    exacts [by rw [u₃ (held₂ j hj).1]; simp, if_pos u₁, if_pos (u₂ l)]
  have has (cd salt) : (orderOn (F := F) c (g 1) cd salt).Has .attempts a₀ := ⟨rfl, by simp [orderOn, ha]⟩
  refine (meet_batchOn (g := g 3) (g₁ := g 1) (cd := some (g 2, g 2)) (s := s₄) J bare good most y
    ⟨a₂.before.keyed, a₂.before.sizes, a₂.before.counts, a₂.before.idle, a₂.before.known⟩
    (fun salt => ?_) (by show s₃.desk.book.tries + 1 ≤ _; omega) (fun j hj x h => ?_) (fun _ j hj => holding_carried md (hd j hj))
    (fun salt => by rw [n₃, re₂ _ (ne (by decide))]; exact (rec₂ _ (ne (by decide)) (ne (by decide))).1)
    ⟨(a₂.kept.2.2.2 _ (ne (by decide))).trans (rec₂ _ (ne (by decide)) (ne (by decide))).2,
      by rw [b₄, b₂, update_of_ne (ne (by decide)), update_of_ne (ne (by decide)), update_of_ne (ne (by decide))]⟩
    (fun salt ⟨i, l, n⟩ => by rw [car_bit md fun x => (tr₂.1.1 .bit x).1]; split_ifs; exacts [F.bits.up_mem _, zero_mem _])
    fun salt w a' ha' hw' => ?_).seq fun ⟨⟨out, _⟩, s₅, f₅⟩ a₃ => ?_
  · show _ ∉ s₃.orders
    rw [os₂, os₁, os₀, q₁]
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun z => (nomatch congrArg Order.program z), fun z => (nomatch congrArg Order.program z),
      fun z => (nomatch congrArg (Order.carried · a₀ (p.slot 0)) z)⟩
  · rw [rf₃] at h
    rcases (carries_on most).1 h with rfl | ⟨_, l, ⟨⟩, rfl⟩
    · exact ⟨⟨(free₄ j hj).2.1, reqOf F c .nonces ((s₁.batch (g 1)).getD 1), by show s₃.desk.book.requests[1]? = _; rw [rq₃, rq₂]; rfl, rfl, nofun⟩, (by decide : 1 < 3)⟩
    · exact ⟨⟨(free₄ j hj).2.2 l, reqOn F c 1 none, by show s₃.desk.book.requests[2]? = _; rw [rq₃, rq₂]; rfl, rfl, fun _ _ => rfl⟩, Nat.lt_succ_self 2⟩
  · obtain rfl : a' = a₀ := Fin.ext (ha'.trans ha.symm)
    intro o P h e e'
    have := zero₂ salt₂ w hw' e e'
    have has₂ : (order c .attempts (g 1) salt₂).Has .attempts a' := has none salt₂
    simp only [privately_terms has₂, ownTerm_own, summed_terms _ _ has₂] at this
    simp only [P, o, h, privately_terms (has _ _), ownTerm_own, summed_terms _ _ (has _ _), n₃, a₂.kept.2.2.1, hid₂, t₃, core_carried md (has _ _)]
    exact this
  dsimp only at a₃ ⊢
  obtain ⟨salt₃, w₃, e₃, -, pb, tr₃, su₃, -, r₃, -, -, hy₃⟩ := a₃.run
  obtain ⟨rq₅, -, ro₅, lo₅, same₅, mk₅, te₅⟩ := a₃.book
  simp only [n₃, a₂.kept.2.2.1, hid₂, t₃, rf₃] at pb tr₃ su₃ r₃ rq₅ lo₅
  have sz := J.frame.engine.1.sizes
  have lt : flat p < Common.q := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le ((Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by omega)).trans (by norm_num))
  have c0 : Order.cells (p := p) 0 = 0 := by unfold Order.cells; split_ifs <;> simp; rfl
  have tm₂ : e₂ (.terms a₀) = fun _ => (flat p : Fq) := by
    obtain ⟨d, hd, z, -⟩ := su₂ _ _ _ _ _ _ (role_terms (has _ _))
    rw [hd, z trivial]; simp [rule, flat, c0]
  have tm₃ : e₃ (.terms a₀) = fun _ => (flat p : Fq) := by
    obtain ⟨d, hd, z, -⟩ := su₃ _ _ _ _ _ _ (role_terms (has _ _))
    rw [hd, z trivial]; simp [rule, flat, c0]
  have lead (e : F.Values) (he : e (.terms a₀) = e₃ (.terms a₀)) : (fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ) : High) =
      fun _ => ((flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) : ZMod 16) := by
    simp only [Order.sumOfCells, Order.reply, he, tm₃, ZMod.val_cast_of_lt lt]
  have pu (e) := pub_uses (L := X.layout (orderOn c (g 1) (some (g 2, g 2)) salt₃)) (x := .terms a₀) (has (some (g 2, g 2)) salt₃) (by simp [cls]) e
  rw [lead out ((pu out).symm.trans ((congrFun pb _).trans (pu e₃)))]
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := (pt (fun _ => g 1) (fun | .kits => salt₀ | .nonces => salt₁ | .attempts => salt₂) w₂ fun j hj => (hy₂ j hj a₀ ha).1).2
    (fun | .kits => e₀ | .nonces => e₁ | .attempts => e₂) (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂)
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂) tm₂
  have use (k salt) : (order (F := F) c k (g 1) salt).Has k a₀ := ⟨rfl, by simp [order, ha]⟩
  let V' : Vault p := { V with tries := fun _ => V.tries (2, 0) }
  have ap₅ (j) (hj : j ∈ p.signers c) := And.intro (lo₅ j hj) (after_pass (c := c) (n := 3) (n' := 1) (b := some 2) most s₄.desk.book j)
  simp only [loc, Loc.mk.injEq] at ap₅
  have ready : ReadyAt c key 3 (some (2, 0)) (places F) s₅ V' fun _ => (flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) := by
    have rq : s₅.desk.book.requests = s₂.desk.book.requests ++ [reqOn F c 1 none] ++ [reqOn F c 1 (some 2)] := by rw [rq₅, ← rq₃]
    refine ⟨a₃.before.keyed.1, ⟨a₃.before.keyed.2, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩,
      ⟨⟨reqOn F c 1 (some 2), by rw [rq, rq₂]; rfl, rfl, if_pos most, fun _ => if_pos most⟩,
        reqOf F c .kits ((s₀.batch (g 1)).getD 0), by rw [rq, rq₂]; rfl, rfl⟩,
      ⟨by rw [same₅.2.1]; exact (tops₄ _ (by decide)).trans (by rw [same₃.2.1, st₂.1]),
        by rw [same₅.2.2.1]; exact (congrFun same₃.2.2.1 _).trans (by rw [st₂.2.1]),
        by rw [same₅.2.2.2.1]; exact (congrFun same₃.2.2.2.1 _).trans (by rw [st₂.2.2.1]),
        mk₅.trans (mk₃.trans st₂.2.2.2.1), te₅.trans (te₃.trans st₂.2.2.2.2), ro₅⟩,
      fun j hj => ?_, fun j hj => ⟨?_, ?_⟩, nonce, noise.trans (sum_congr rfl fun j hj => (hy₃ j hj a₀ ha).2.symm)⟩
    · obtain ⟨⟨-, u, u'⟩, u₁, u₂, u₃, u₄⟩ := ap₅ j hj
      rw [u, u']
      exact ⟨u₄ (free₄ j hj).1, u₁, u₂, u₃⟩
    · funext i
      obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h', r₃ j hj]
      refine congrFun (lead _ ?_) i
      simp only [resultOf, Program.showing, role_terms (has _ _)]
      exact pu e₃
    · have back (n) (h₂ : n ≠ 2) (h₃ : n ≠ 3) : s₅.results j n = s₂.results j n := (a₃.kept.1 j n h₃).trans (a₂.kept.1 j n h₂)
      have r₀' := (back 0 (by decide) (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans (r₀ j hj))
      have r₁' := (back 1 (by decide) (by decide)).trans (r₁ j hj)
      rw [Home.points, Rings.Outputs.zip, a₃.before.keyed.2, Rings.Outputs.mk.injEq]
      refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, funext fun i => ?_, rfl, ?_, funext fun i => ?_⟩
      · obtain ⟨i, b⟩ := x
        rw [point_eq ha (r₃ j hj) _ _ (F.groupSlot 0 (F.e.seat i).1) fun u hu => by
            cases (if_pos (has _ _)).symm.trans hu; exact congrArg (F.groupSlot · _) ha, top_value (has _ _) tr₃.1,
          bits_carried md (has _ _) J.frame tr₂ tr₃ (tm₃.trans tm₂.symm), Order.reply, tm₃.trans tm₂.symm]
        refine (map_fill F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans (congrArg (F.K.pts.fill _ C'.1 · 0 j) (Eq.symm ?_))
        have := (v₁ (i, b)).trans (congrArg F.embE (top_value (e := e₂) (has none salt₂) tr₂.1 i b))
        refine Eq.trans ?_ this
        simp only [values, Rings.digitsOf, update_self]; rfl
      · rw [point_eq ha (r₃ j hj) _ _ default fun u hu => by cases (if_pos (has _ _)).symm.trans hu; exact slot_core .., point_value (has _ _), core_carried md (has _ _)]
        refine (map_fill F.embQ J.frame.points.1 (F.isSlotQ _) (J.frame.slots.1 _) ..).trans (congrArg (F.F.pts.fill _ C'.1 · 0 j) (Eq.symm ?_))
        have := (v₂ i).trans (congrArg F.embQ (point_value (e := e₂) (h := handOf key (a .attempts)) (has none salt₂) i))
        rw [show Order.sumOfCells a₀ e₃ = Order.sumOfCells a₀ e₂ by unfold Order.sumOfCells Order.reply; rw [tm₃, tm₂]]
        exact this
      · rw [point_eq ha r₁' _ _ default fun u hu => by cases (if_pos (use _ _)).symm.trans hu; rfl]
        exact (map_fill F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..).trans (congrArg (F.ptsL.fill _ C'.1 · 0 j) (v₃ i).symm)
      · rw [point_eq ha r₀' _ _ default fun u hu => by cases (if_pos (use _ _)).symm.trans hu; rfl]
        exact (map_fill F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..).trans (congrArg (F.ptsL.fill _ C'.1 · 0 j) v₄.symm)
      · rw [point_eq ha r₀' _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (use _ _)).symm.trans hu; exact congrArg F.kitSlot ha]
        exact (map_fill F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans (congrArg (F.K.pts.fill _ C'.1 · 0 j) (v₅ i).symm)
  refine .of_all fun r hr => ?_
  rw [step_eq] at hr
  obtain ⟨u₁, u₂, u₃⟩ := S p F C' c N H T _ _ _ _ _ _ _ _ key msg ε 3 _ _ s₅ f₅ V' _ J.profile hR (.inr ⟨rfl, rfl, hN⟩) hN' gk.2.2.2 ready r hr
  exact ⟨_, u₃ pass, pass.2.2.2, List.cons_subset.2 ⟨u₂ (same₅.2.2.2.2 ▸ in₄), List.cons_subset.2 ⟨u₁, List.nil_subset _⟩⟩⟩

/-- A possible result under a fixed function in place of the engine's hash has a positive chance. -/
theorem pos_of_host {P : Prog (F.setting ∅ C').Both (Both.Ans _) Prop} {t f}
    (hf : (True, f) ∈ (lawWith (host X.profile X.matching hash) P (start t)).support) : 0 < (func X.profile X.matching).Pr P := by
  let k : (c : (F.setting ∅ C').Both) → _ → Prog _ (Hash.Ans _) (Both.Ans _ c × _) :=
    fun | .inl c => user X.profile c | .inr c => adversary X.matching c
  have two : (True, f) ∈ (lazy (Setting.Hash.law _) (P.serve k (start t)) fun _ => none).support := by
    refine lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [Wire.Witness.Run.fixed_serve]
    convert hf using 3
    funext x s
    cases x <;> rfl
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨u, hu, eu⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨(start t, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨u, ?_, congrArg Prod.fst eu⟩⟩
  have : (func X.profile X.matching).answer = under (F.setting ∅ C').oracle.answer k := by
    funext x s; cases x <;> rfl
  rw [this]; exact hu

theorem carriesOnRuns (good : ProgramsGood) (S : SignsAt) : CarriesOnRuns := by
  intro p F C' X c k ε N a₀ g msg₀ msg J bare hR ha hN hN' hw
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  obtain ⟨hash, t, r, hr, σ, e, hv, hs⟩ := can_carry (c := c) (H := fun _ => o) (T := fun _ => Classical.arbitrary _) S J bare
    (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1 hR ha hN hN' gk g msg₀ msg hw ho
  rw [step_eq] at hr
  exact pos_of_host (mem_signingOn N _ _ hkey hr e hv hs)

/-- **On the row 17 of 25 beside 8, on nine slots, a run that carries blocks can sign.** -/
theorem row_carries (good : ProgramsGood) (S : SignsAt) : ∃ F : Frame Run.Witness.seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧ ∀ C', ∃ (X : F.Rules ∅ C')
    (a₀ : F.Index) (g : Fin 4 ↪ F.Dg), Joined X (Common.q ^ 11) ∧ ∀ c msg₀ msg,
      0 < (func X.profile X.matching).Pr (signingOn ⟨2, 1⟩ (F.runPorts ∅ C') (carrier X c a₀ g msg₀ msg) msg [msg₀, msg]) := by
  obtain ⟨F, most, ⟨-, -, bare⟩, nine, hR, -, -, h⟩ := Run.Witness.joined_nine
  refine ⟨F, most, nine, fun C' => ?_⟩
  obtain ⟨sz, -, lay⟩ := h ∅ C' (empty_subset _)
  obtain ⟨layout, J, -⟩ := lay fun _ _ _ => none
  obtain ⟨g⟩ : Nonempty (Fin 4 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card F.Dg = _ from sz.digest]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  exact ⟨_, ⟨0, by omega⟩, g, J, fun c msg₀ msg =>
    carriesOnRuns good S _ F C' _ c _ _ _ _ g msg₀ msg J bare hR rfl le_rfl le_rfl fun i =>
      ((engine_rows (eight, inRuns) (by simp)).2.2.2 i).imp fun _ => ontoLate_inside.2⟩

end MoulinCores.Run.Honest
