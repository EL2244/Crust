import MoulinCores.Witness.Engine.Honest.Passes
import MoulinCores.Witness.Engine.Honest.After
import MoulinCores.Witness.Engine.Honest.Drive
import MoulinCores.Witness.Engine.Row
import MoulinCores.Witness.Engine.Honest.Point
import MoulinCores.Witness.Signs
import MoulinCores.Witness.Engine.Honest.Claims

/-! # Honest batches pass on the functionality, and the run can sign -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired MoulinCores.Witness
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {all : Bool} {m : ℕ}

section Requests
variable {k : Program} {n n' : ℕ} {y : Item p}
theorem carries_of (most : 0 < F.most) : (reqOf F c k n').Carries y ↔ k = .attempts ∧ y = .nonce (n', 0) := by simp [Request.Carries, reqOf, most]
theorem new_kit : (reqOf F c .kits n').New n y ↔ y = .kit (n, 0) := by simp [Request.New, reqOf]
theorem new_nonce : (reqOf F c .nonces n').New n y ↔ y = .nonce (n, 0) := by simp [Request.New, reqOf]
theorem new_block : (reqOf F c .attempts n').New n y ↔ ∃ b, y = .block ((n, 0), b) := by simp [Request.New, reqOf]
theorem names_of (most : 0 < F.most) {i} : (reqOf F c .attempts n').Names n i y ↔ i = 0 ∧ (y = .nonce (n', 0) ∨ ∃ b, y = .block ((n, 0), b)) := by
  simp only [Request.Names, reqOf, Nat.lt_one_iff, true_and]
  exact and_congr_right fun e => by subst e; simp [most, Request.blockAt]
end Requests

variable (X c hash key) in
/-- The three batches, one after another. -/
def Three (g : Fin 3 → F.Dg) (y₀ : Option (p.Party → Pair)) (t : F.Dg → F.Sources × F.Values) (out : F.Values) (s₃ : F.Home ∅ C')
    (f₃ : (F.setting ∅ C').Func) : Prop :=
  ∃ s₀ f₀ o₀ s₁ f₁ o₁ s₂ f₂, (f₀.hid = t ∧ s₀.desk.book.requests = [] ∧ s₀.batch = (fun _ => none) ∧ s₀.desk.book.held = fun _ _ => none) ∧
    After X c hash key .kits 0 (g 0) (g 1) y₀ s₀ f₀ o₀ s₁ f₁ ∧ After X c hash key .nonces 1 (g 1) (g 1) y₀ s₁ f₁ o₁ s₂ f₂ ∧
    After X c hash key .attempts 2 (g 2) (g 1) y₀ s₂ f₂ out s₃ f₃

theorem meet_prepare (D : Drives) (J : Joined X m) (fl : Flat X) (good : X.profile.Ok X.matching) (most : 0 < F.most) (hN : 1 ≤ N.tries) (ap : Apart c hash)
    (g : Fin 3 ↪ F.Dg) (t) (y₀ : p.Party → Pair) {st} (hst : Filled key st)
    (zero : all = false → ∀ salt (w : p.Party → F.Index → Vec 6 Fq) (a : F.Index), a.val = 0 →
      (∀ j ∈ p.signers c, w j a = image key.1.2 (y₀ j)) → let o := order c .attempts (g 1) salt; let P := o.program' (X.layout o)
      let h := handOf (C' := C') key (t (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a) + P.summed h e' (.terms a) = 0) :
    Meet all (lawWith (step X N H T hash key) (prepare X c g)
      ({ desk := { book := { key := some key.pub, keyed := True } } }, { start t with store := st })) fun x =>
      Three X c hash key g (if all then none else some y₀) t x.1 x.2.1 x.2.2 := by
  have ne {i j : Fin 3} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  rw [prepare, lawWith_seq, ask, lawWith_call, step_fix, PMF.pure_bind]
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀
  generalize hf : ({ ({ start t with store := st } : (F.setting ∅ C').Func) with known := some _ } : (F.setting ∅ C').Func) = f₀
  have first : Between c key 0 s₀ f₀ ∧ s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ f₀.records = (fun _ => none) ∧ f₀.made = (fun _ => none) ∧
      f₀.hid = t ∧ s₀.desk.book.requests = [] ∧ s₀.batch = (fun _ => none) ∧ s₀.desk.book.held = fun _ _ => none := by
    subst hs hf
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, hst⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs hf
  obtain ⟨bt, q₁, q₂, q₃, q₄, q₅⟩ := first
  refine (meet_batch (k := .kits) (g := g 0) (g₁ := g 1) D J fl good most y₀ bt (by simp [q₁]) (by simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => by rw [q₃]) ⟨by rw [q₄], by rw [q₅.2.2.1]⟩ fun _ _ _ _ e => nomatch e).seq
    fun ⟨o₀, s₁, f₁⟩ a₀ => ?_
  dsimp only at a₀ ⊢
  obtain ⟨salt₀, -, -, -, -, -, os₀, -, re₀, -⟩ := a₀.run
  refine (meet_batch (k := .nonces) (g := g 1) (g₁ := g 1) D J fl good most y₀ a₀.between (by rw [os₀]; simp [order, q₁]) (by rw [a₀.book.2.1]; simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun salt => (re₀ _ (ap .nonces .kits _ _ salt _ (by simp))).trans (by rw [q₃]))
    ⟨(a₀.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄]), by rw [a₀.kept.2.1, update_of_ne (ne (by decide)), q₅.2.2.1]⟩
    fun _ _ _ _ e => nomatch e).seq fun ⟨o₁, s₂, f₂⟩ a₁ => ?_
  dsimp only at a₁ ⊢
  obtain ⟨salt₁, -, -, -, -, -, os₁, -, re₁, -⟩ := a₁.run
  have b₁ : s₂.batch (g 1) = some 1 := by rw [a₁.kept.2.1, update_self]
  refine (meet_batch (k := .attempts) (g := g 2) (g₁ := g 1) D J fl good most y₀ a₁.between (by rw [os₁, os₀]; simp [order, q₁])
    (by rw [a₁.book.2.1, a₀.book.2.1]; simpa [q₂] using hN) (fun j hj y h => ?_)
    (fun salt => (re₁ _ (ap .attempts .nonces _ _ salt _ (by simp))).trans ((re₀ _ (ap .attempts .kits _ _ salt _ (by simp))).trans (by rw [q₃])))
    ⟨(a₁.kept.2.2.2 _ (ne (by decide))).trans ((a₀.kept.2.2.2 _ (ne (by decide))).trans (by rw [q₄])),
      by rw [a₁.kept.2.1, update_of_ne (ne (by decide)), a₀.kept.2.1, update_of_ne (ne (by decide)), q₅.2.2.1]⟩ fun z salt w a _ ha hw => ?_).mono
    fun x _ a₂ => ⟨s₀, f₀, o₀, s₁, f₁, o₁, s₂, f₂, q₅, a₀, a₁, a₂⟩
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1, a₀.book.1, q₅.2.1]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
    simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
  · rw [a₁.kept.2.2.1, a₀.kept.2.2.1, q₅.1]; exact zero z salt w a ha hw

theorem batchesPass (good : ProgramsGood) : BatchesPass := by
  intro p F C' X c k N H T hash key g t J bare most hN ht ap r hr j hj n hn
  obtain ⟨st, hst, e⟩ := step_key (X := X) (N := N) (H := H) (T := T) (hash := hash) (f := start t) ht rfl
  rw [lawWith_seq, ask, lawWith_call, e, PMF.pure_bind] at hr
  obtain ⟨s₀, f₀, o₀, s₁, f₁, o₁, s₂, f₂, -, a₀, a₁, a₂⟩ := meet_prepare (all := true) drives J (flat_of bare)
    (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1 most hN ap g t 0 ⟨hst.1, by simp [Tagged, bare]⟩ nofun r hr
  obtain ⟨_, _, _, -, -, -, -, r₀, -⟩ := a₀.run
  obtain ⟨_, _, _, -, -, -, -, r₁, -⟩ := a₁.run
  obtain ⟨_, _, _, -, -, -, -, r₂, -⟩ := a₂.run
  have l₀ := congrArg (·.status) (a₀.book.2.2.2 j hj)
  have l₁ := congrArg (·.status) (a₁.book.2.2.2 j hj)
  have l₂ := congrArg (·.status) (a₂.book.2.2.2 j hj)
  simp only [loc, Book.pass, Book.setStatus, Book.mark, update_self] at l₀ l₁ l₂
  interval_cases n
  · exact ⟨by simp [l₂, l₁, l₀], by rw [a₂.kept.1 j 0 (by decide), a₁.kept.1 j 0 (by decide), r₀ j hj]; rfl⟩
  · exact ⟨by simp [l₂, l₁], by rw [a₂.kept.1 j 1 (by decide), r₁ j hj]; rfl⟩
  · exact ⟨by simp [l₂], by rw [r₂ j hj]; rfl⟩

theorem map_fill {ι R R' : Type} [CommRing R] [CommRing R'] {π : SeedEngine.Points ι R} {π' : SeedEngine.Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (v j) : φ (π.fill s B v 0 j) = π'.fill s' B (φ v) 0 j := by
  subst hs
  simp only [Points.fill, Points.phi, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, map_mul, map_prod, map_sub, h]
  refine congrArg _ (prod_congr rfl fun u _ => congrArg _ ?_)
  obtain ⟨a, ha⟩ := z u
  rw [← h, ← map_sub, ← ha, Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom a)).symm
theorem point_eq {s : F.Home ∅ C'} {j n P rid h e g} {a₀ : F.Index} (ha : a₀.val = 0) (hr : s.results j n = some (resultOf P rid h e g j))
    (k : Sort') (o : F.Index → F.Made k) (z : F.Position) (hz : ∀ u, P.out k (o a₀) = some u → u.wire.slot = z) :
    s.point j (n, 0) k o = (F.kind k).pts.fill ((F.kind k).slot z) C'.1 (((P.out k (o a₀)).map fun u => P.wire u.wire none h e).getD 0) 0 j := by
  obtain ⟨a, most⟩ := a₀
  obtain rfl : a = 0 := ha
  rw [Home.point, dif_pos most, hr]
  simp only [Option.bind_some, resultOf]
  cases e' : P.out k (o ⟨0, most⟩)
  · simp [Points.fill]
  · rw [← hz _ e']; rfl

theorem slot_total {G : Setting} {k : Kind G.H G.σ} {z : G.σ} {ws : List (G.Wire k)} (h : ∀ w ∈ ws, w.slot = z) : (total z ws).slot = z := by
  cases ws with
  | nil => rfl
  | cons w ws => exact h w (by simp)
theorem slot_core (o : F.Order) (a i) : (o.coreWire (C := ∅) (C' := C') a i).slot = default := by
  unfold Order.coreWire
  split_ifs
  exacts [slot_total fun w hw => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hw; rfl, rfl]

theorem exists_names (c : p.Crew) (g : Fin 3 ↪ F.Dg) (a : Program → F.Sources × F.Values) :
    ∃ (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z) (t : F.Dg → F.Sources × F.Values), Apart c hash ∧
      ∀ k g' salt, t (hash (.name (.inl (order c k g' salt)))) = a k := by
  let num : Program → Fin 3 | .kits => 0 | .nonces => 1 | .attempts => 2
  have inj : Injective (g ∘ num) := g.injective.comp fun k k' h => by cases k <;> cases k' <;> first | rfl | cases h
  exact ⟨fun | .name (.inl o) => g (num o.program) | z => (Setting.Hash.law _ z).support_nonempty.some, extend (g ∘ num) a fun _ => a .kits,
    fun k k' _ _ _ _ h => inj.ne h, fun k _ _ => inj.extend_apply a _ k⟩

/-- The memory after three batches at a good point, with what helpers and tags need. -/
theorem ready_of (J : Joined X m) {a₀ : F.Index} (ha : a₀.val = 0) {g : Fin 3 → F.Dg} {msg : Bytes} {a y V} (pt : IsPoint X c H key msg a₀ a y V) {t}
    (ht : ∀ k g' salt, t (hash (.name (.inl (order c k g' salt)))) = a k) {u₀ u₁ s₀ f₀ o₀ s₁ f₁ o₁ s₂ f₂ out s₃ f₃} (t₀ : f₀.hid = t)
    (q₀ : s₀.desk.book.requests = []) (a₀' : After X c hash key .kits 0 (g 0) u₀ (some y) s₀ f₀ o₀ s₁ f₁)
    (a₁ : After X c hash key .nonces 1 (g 1) u₁ (some y) s₁ f₁ o₁ s₂ f₂) (a₂ : After X c hash key .attempts 2 (g 2) (g 1) (some y) s₂ f₂ out s₃ f₃) :
    let lead : High := fun i => (Order.sumOfCells a₀ out i / 2 ^ (p.r - 4) : ℕ)
    Ready c key s₃ V lead ∧ (∃ n n', s₃.desk.book.requests = [reqOf F c .kits n, reqOf F c .nonces n', reqOf F c .attempts 1]) ∧
    (∀ j ∈ p.signers c, ∃ o, s₃.results j 2 = some o ∧ (∀ v, s₃.point j (2, 0) .low (·, v) = 0 ∧ s₃.point j (2, 0) .high (·, v) = 0) ∧
      ∀ v, o.shown (.tagLow a₀ v) = 0 ∧ o.shown (.tagTop a₀ v) = 0) ∧
    ∀ j ∈ F.preparers c, ∃ o o', f₃.stand j 1 = .passed o ∧ f₃.stand j 2 = .passed o' ∧ ∀ s' : F.Home ∅ C', s'.results j 0 = some o → s'.results j 1 = some o' →
      let x := s'.points key j 0 (1, 0) (0, 0)
      let y := (places F).zip (values key ({ lead := update 0 (2, 0) lead } : Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
      x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells := by
  have most : 0 < F.most := ha ▸ a₀.2
  obtain ⟨-, nonce, noise, masks, pt⟩ := pt
  dsimp only
  obtain ⟨salt₀, w₀, e₀, -, tr₀, -, -, r₀, -, p₀, -⟩ := a₀'.run
  obtain ⟨salt₁, w₁, e₁, -, tr₁, -, -, r₁, -, p₁, -⟩ := a₁.run
  obtain ⟨salt₂, w₂, e₂, pb, tr₂, su, -, r₂, -, -, hy⟩ := a₂.run
  simp only [a₁.kept.2.2.1, a₀'.kept.2.2.1, t₀, ht] at tr₀ r₀ p₀ tr₁ r₁ p₁ tr₂ r₂ su
  replace hy := hy y rfl rfl
  have has : (order (F := F) c .attempts (g 1) salt₂).Has .attempts a₀ := ⟨rfl, by simp [order, ha]⟩
  have use (k u salt) : (order (F := F) c k u salt).Has k a₀ := ⟨rfl, by simp [order, ha]⟩
  have sz := J.frame.engine.1.sizes
  have lt : flat p < Common.q := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le ((Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by omega)).trans (by norm_num))
  have tm : e₂ (.terms a₀) = fun _ => (flat p : Fq) := by
    obtain ⟨d, hd, z, -⟩ := su _ _ _ _ _ _ (role_terms has)
    have c0 : Order.cells (p := p) 0 = 0 := by unfold Order.cells; split_ifs <;> simp; rfl
    rw [hd, z rfl]
    simp [rule, flat, c0]
  have lead (e : F.Values) (he : e (.terms a₀) = e₂ (.terms a₀)) : (fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ) : High) =
      fun _ => ((flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) : ZMod 16) := by
    simp only [Order.sumOfCells, Order.reply, he, tm, ZMod.val_cast_of_lt lt]
  have pu (e) := pub_uses (L := X.layout (order c .attempts (g 1) salt₂)) (x := .terms a₀) has (by simp [cls]) e
  rw [lead out ((pu out).symm.trans ((congrFun pb _).trans (pu e₂)))]
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := (pt (fun | .kits => u₀ | .nonces => u₁ | .attempts => g 1) (fun | .kits => salt₀ | .nonces => salt₁ | .attempts => salt₂) w₂ fun j hj => (hy j hj a₀ ha).1).2
    (fun | .kits => e₀ | .nonces => e₁ | .attempts => e₂) (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂)
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂) tm
  have b₁ : s₂.batch (g 1) = some 1 := by rw [a₁.kept.2.1, update_self]
  have rq : s₃.desk.book.requests = [reqOf F c .kits ((s₀.batch u₀).getD 0), reqOf F c .nonces ((s₁.batch u₁).getD 1), reqOf F c .attempts 1] := by
    rw [a₂.book.1, a₁.book.1, a₀'.book.1, q₀, b₁]; rfl
  have held (s' : F.Home ∅ C') (j) {rid rid'}
      (r₀' : s'.results j 0 = some (resultOf ((order c .kits u₀ salt₀).program' (X.layout (order c .kits u₀ salt₀))) rid (handOf key (a .kits)) e₀ (g 0) j))
      (r₁' : s'.results j 1 = some (resultOf ((order c .nonces u₁ salt₁).program' (X.layout (order c .nonces u₁ salt₁))) rid' (handOf key (a .nonces)) e₁ (g 1) j))
      (z) :
      let x := s'.points key j z (1, 0) (0, 0)
      let y := (places F).zip (values key ({ lead := update 0 (2, 0) fun _ => (flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) } : Desk F.rings) V (2, 0) (0, 0))
        (F.rings.pointOf C'.1 j)
      x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells := by
    simp only [Home.points, Rings.Outputs.zip]
    refine ⟨funext fun i => ?_, ?_, funext fun i => ?_⟩
    · rw [point_eq ha r₁' _ _ default fun u hu => by cases (if_pos (use _ _ _)).symm.trans hu; rfl, v₃]
      exact map_fill F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
    · rw [point_eq ha r₀' _ _ default fun u hu => by cases (if_pos (use _ _ _)).symm.trans hu; rfl, v₄]
      exact map_fill F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
    · rw [point_eq ha r₀' _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (use _ _ _)).symm.trans hu; exact congrArg F.kitSlot ha, v₅]
      exact map_fill F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
  have ready : Ready c key s₃ V fun _ => (flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) := by
    refine ⟨a₂.between.keyed.1, a₂.between.keyed.2, ⟨⟨_, by rw [rq]; rfl, rfl, rfl, rfl, if_pos most, fun _ => rfl⟩, _, by rw [rq]; rfl, rfl⟩,
      ⟨a₂.between.still.1, a₂.between.still.2.1, a₂.between.still.2.2.1, a₂.between.still.2.2.2.1, a₂.between.still.2.2.2.2, a₂.book.2.2.1 rfl⟩,
      fun j hj => ?_, fun j hj => ⟨?_, ?_⟩, nonce, noise.trans (sum_congr rfl fun j hj => (hy j hj a₀ ha).2.symm)⟩
    · have l₀ := a₀'.book.2.2.2 j hj; have l₁ := a₁.book.2.2.2 j hj; have l₂ := a₂.book.2.2.2 j hj
      simp only [loc, Loc.mk.injEq, b₁, Option.getD_some] at l₀ l₁ l₂
      have k₀ : s₁.desk.book.held j (.kit (0, 0)) = some .free := by
        simp [l₀.2.1, Book.pass, new_kit, show (reqOf F c .kits _).program = .kits from rfl]
      have k₁ : s₂.desk.book.held j (.kit (0, 0)) = some .free := by
        simp [l₁.2.1, Book.pass, Book.setStatus, Book.mark, new_nonce, carries_of most, k₀, show (reqOf F c .nonces _).program = .nonces from rfl]
      let B := (s₂.desk.book.mark j (reqOf F c .attempts 1).Carries (.locked 2)).setStatus j 2 .joined
      have whole : ∀ y, (reqOf F c .attempts 1).Names 2 0 y → (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2) := fun y h => by
        rcases ((names_of most).1 h).2 with rfl | b
        exacts [.inr (by simp [B, Book.setStatus, Book.mark, carries_of most]), .inl (new_block.2 b)]
      have bound (y) (h : (reqOf F c .attempts 1).Names 2 0 y) : s₃.desk.book.held j y = some (.bound (2, 0)) := by
        rw [l₂.2.1]
        simp only [Book.pass, update_self]
        have ex : ∃ i, ((reqOf F c .attempts 1).program = .attempts ∧ i < (reqOf F c .attempts 1).size ∧ ∀ y, (reqOf F c .attempts 1).Names 2 i y →
            (reqOf F c .attempts 1).New 2 y ∨ B.held j y = some (.locked 2)) ∧ (reqOf F c .attempts 1).Names 2 i y := ⟨0, ⟨rfl, Nat.one_pos, whole⟩, h⟩
        rw [dif_pos ex, ((names_of most).1 ex.choose_spec.2).1]
      refine ⟨?_, bound _ ((names_of most).2 ⟨rfl, .inl rfl⟩), fun b => bound _ ((names_of most).2 ⟨rfl, .inr ⟨b, rfl⟩⟩), ?_⟩
      · simp [l₂.2.1, Book.pass, Book.setStatus, Book.mark, new_block, carries_of most, names_of most, k₁]
      · rw [l₂.2.2]; simp only [Book.pass, update_self]; exact if_pos ⟨trivial, rfl, Nat.one_pos, whole⟩
    · funext i
      obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h', r₂ j hj]
      refine congrFun (lead _ ?_) i
      simp only [resultOf, Program.showing, role_terms has]
      exact pu e₂
    · have r₀' := (a₂.kept.1 j 0 (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans (r₀ j hj))
      have r₁' := (a₂.kept.1 j 1 (by decide)).trans (r₁ j hj)
      obtain ⟨z₁, z₂, z₃⟩ := held s₃ j r₀' r₁' (2, 0)
      rw [Home.points, Rings.Outputs.zip, a₂.between.keyed.2, Rings.Outputs.mk.injEq]
      refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, z₁, rfl, z₂, z₃⟩
      · rw [point_eq ha (r₂ j hj) _ _ (F.groupSlot 0 (F.e.seat x.1).1) fun u hu => by
          cases (if_pos has).symm.trans hu; exact congrArg (F.groupSlot · _) ha, v₁]
        exact map_fill F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
      · rw [point_eq ha (r₂ j hj) _ _ default fun u hu => by
          cases (if_pos has).symm.trans hu; exact slot_core .., v₂]
        exact map_fill F.embQ J.frame.points.1 (F.isSlotQ _) (J.frame.slots.1 _) ..
  refine ⟨ready, ⟨_, _, rq⟩, fun j hj => ⟨_, r₂ j hj, fun v => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩, fun j hj => ⟨_, _,
    (a₂.stands j 1 (by decide)).trans ((a₁.stands j 1 (by decide)).trans (p₀ j hj)), (a₂.stands j 2 (by decide)).trans (p₁ j hj),
    fun s' r r' => held s' j r r' 0⟩⟩
  iterate 2
    rw [point_eq ha (r₂ j hj) _ _ default fun u hu => by change ite _ _ _ = _ at hu; split_ifs at hu; cases hu; rfl]
    change Points.fill _ _ _ ((Option.map _ (ite _ _ _)).getD 0) 0 j = 0
    split_ifs
    · rw [Option.map_some, Option.getD_some, SeedEngine.Proof.Plain.wire_mask_none, sum_eq_zero fun U _ => by
        simp only [handOf, pick, apply_ite Prod.snd, masks, ite_self]; rfl]
      simp [Points.fill]
    · simp [Points.fill]
  · by_cases z : (order (F := F) c .attempts (g 1) salt₂).Tags a₀ v
    · simp only [resultOf, Program.showing, role_tagLow z, Program.pub, ite_self, Option.getD_none]
    · simp only [resultOf, Program.showing, role_idle (x := .tagLow a₀ v) z, Program.pub]
  · by_cases z : (order (F := F) c .attempts (g 1) salt₂).Tags a₀ v
    · simp only [resultOf, Program.showing, role_tagTop z, Program.pub, ite_self, Option.getD_none]
    · simp only [resultOf, Program.showing, role_idle (x := .tagTop a₀ v) z, Program.pub]

/-- On some path the run ends with a valid signature. -/
theorem can_sign (D : Drives) (J : Joined X m) (bare : F.tagged = false) (good : X.profile.Ok X.matching) {ε} (hR : F.rings.Ok ε) {a₀ : F.Index} (ha : a₀.val = 0)
    (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (gk : GoodKey key) (g : Fin 3 ↪ F.Dg) (msg : Bytes) (hw : ∀ i, ∃ x, p.Inside i x)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) : ∃ hash t, ∃ r ∈ (lawWith (step X N H T hash key)
      (coordinator X c a₀ g msg) ({}, start t)).support, ∃ σ, r.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ msg ∈ r.2.1.desk.book.signed := by
  have most : 0 < F.most := ha ▸ a₀.2
  obtain ⟨a, y, V, pt⟩ := goodPoint p F C' X c m H key msg a₀ J ha gk.2.1 gk.2.2.1 gk.2.2.2 hw hc
  obtain ⟨hash, t, ap, ht⟩ := exists_names (C' := C') c g a
  obtain ⟨st, hst, e⟩ := step_key (X := X) (N := N) (H := H) (T := T) (hash := hash) (f := start t) gk.2.2.2 rfl
  refine ⟨hash, t, show Meet false _ _ from ?_⟩
  rw [coordinator, lawWith_seq, ask, lawWith_call, e, PMF.pure_bind]
  dsimp only
  refine (meet_prepare D J (flat_of bare) good most hN ap g t y ⟨hst.1, by simp [Tagged, bare]⟩ fun _ salt w a' ha' hw' => ?_).seq
    fun ⟨out, s₃, f₃⟩ ⟨s₀, f₀, o₀, s₁, f₁, o₁, s₂, f₂, ⟨t₀, q₀, _, _⟩, a₀', a₁, a₂⟩ => ?_
  · obtain rfl : a' = a₀ := Fin.ext (ha'.trans ha.symm)
    dsimp only
    rw [ht]; exact (pt.2.2.2.2 (fun _ => g 1) (fun _ => salt) w hw').1
  have ready := (ready_of J ha pt ht t₀ q₀ a₀' a₁ a₂).1
  exact .of_all fun r hr => let ⟨u, v⟩ := signsAfter p F C' X c N H T hash key msg ε s₃ f₃ V _ J.profile hR hN hN' gk.2.1 gk.2.2.1 gk.2.2.2 ready r hr
    ⟨_, v pt.1, pt.1.2.2.2, u⟩

theorem signsOnRuns (good : ProgramsGood) : SignsOnRuns := by
  intro p F C' X c k ε N a₀ g msg J bare hR ha hN hN' hw
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  obtain ⟨hash, t, r, hr, σ, e, hv, hs⟩ := can_sign (c := c) (H := fun _ => o) (T := fun _ => Classical.arbitrary _) drives J bare
    (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1 hR ha hN hN' gk g msg hw ho
  exact pos_of_fixed hkey hr e hv hs

/-- **On the row 17 of 25 beside 8 an honest run on the functionality can sign,** with batches of up to 128 items. -/
theorem row_signs (good : ProgramsGood) : ∃ F : Frame Run.Witness.seventeen, F.most = 128 ∧ ∀ C', ∃ (X : F.Rules ∅ C') (a₀ : F.Index) (g : Fin 3 ↪ F.Dg),
    Joined X (Common.q ^ 11) ∧ (∀ c, ∃ hash, Apart (F := F) (C' := C') c hash) ∧
    ∀ c msg, 0 < (func X.profile X.matching).Pr (signing X c ⟨1, 1⟩ a₀ g msg) := by
  obtain ⟨F, most, -, ⟨-, bare⟩, hR, -, h⟩ := Run.Witness.joined_row
  refine ⟨F, most, fun C' => ?_⟩
  obtain ⟨sz, -, lay⟩ := h ∅ C' (empty_subset _)
  obtain ⟨layout, J⟩ := lay fun _ _ _ => none
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card F.Dg = _ from sz.digest]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  exact ⟨_, ⟨0, by omega⟩, g, J, fun c => (exists_names c g fun _ => (default, 0)).imp fun _ ⟨_, x, _⟩ => x, fun c msg =>
    signsOnRuns good _ F C' _ c _ _ _ _ g msg J bare hR rfl le_rfl le_rfl fun i =>
      ((engine_rows (eight, inRuns) (by simp)).2.2.2 i).imp fun _ => ontoLate_inside.2⟩

end MoulinCores.Run.Honest
