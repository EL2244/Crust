import MoulinCores.Witness.Engine.Runs.MailBatch
import MoulinCores.Witness.Engine.Runs.After
import MoulinCores.Witness.Engine.Nine

/-! # An honest run on the messages of the engine can sign -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired MoulinCores.Witness
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Proof.Honest (Hits mean_meets)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {write : ℕ → (F.setting ∅ C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {m : ℕ}

theorem map_fill' {ι R R' : Type} [CommRing R] [CommRing R'] {π : SeedEngine.Points ι R} {π' : SeedEngine.Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (v y j) :
    φ (π.fill s B v y j) = π'.fill s' B (φ v) (fun l => φ (y l)) j := by
  subst hs
  have inv (a b : R) (u : IsUnit (a - b)) : φ (Ring.inverse (a - b)) = Ring.inverse (φ a - φ b) := by
    obtain ⟨u, e⟩ := u
    rw [← map_sub, ← e, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm
  simp only [Points.fill, Points.phi, map_add, map_mul, map_sum, map_prod, map_sub, ← h]
  refine congrArg₂ (· + ·) (congrArg _ (prod_congr rfl fun u _ => by rw [inv _ _ (z u)])) (sum_congr rfl fun l _ => ?_)
  rw [inv _ _ (by simpa using (z l).neg)]
  exact congrArg _ <| congrArg _ (prod_congr rfl fun u hu => by rw [inv _ _ (π.apart _ _ (ne_of_mem_erase hu).symm)])

/-- Names by programs, a chain that keeps its digest, and coins off the nodes. -/
theorem exists_mail (J : Joined X m) (hm : 16 ≤ m) (most : 0 < F.most) (g : Fin 3 ↪ F.Dg) (a : Program → F.Sources × F.Values) :
    ∃ (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z) (hid : (F.setting ∅ C').Table) (num : Program → Fin 3),
      num .kits = 0 ∧ num .nonces = 1 ∧ num .attempts = 2 ∧ (∀ k g' salt, hash (.name (.inl (order c k g' salt))) = g (num k)) ∧
      (∀ k, hid.src (g (num k)) C' = a k) ∧ hid.pad = 0 ∧ (∀ r d e, (hash (.chain r d e)).1 = d) ∧
      ∀ k, Misses X c hash k (g 1) (g (num k)) := by
  have fair (k) : ((order c k (g 1) fun _ => g 1).program' (X.layout (order c k (g 1) fun _ => g 1))).Fair :=
    (J.rules (order c k (g 1) fun _ => g 1) most).2.2.2.2.2.2.2.2.2.2
  have off (r : (F.setting ∅ C').Rg) : ∃ x : ((F.setting ∅ C').ring r).Λ, ¬ Meets ((F.setting ∅ C').ring r).node x := by
    by_contra! all
    have := mean_meets (fair .kits) 0 r
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have k : (16 : ENNReal) ≤ residues ((F.setting ∅ C').ring r).Λ := by exact_mod_cast hm.trans (J.fields.2 r)
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (k r) : ∃ u, (X.layout (order c k (g 1) fun _ => g 1)).coins r u = fun r => (0, x r) := by
    have all : (fun r => (0, x r)) ∈ (unif (F.setting ∅ C').Coins).support := PMF.mem_support_uniformOfFintype _
    rw [← (fair k).1 r] at all
    exact ((PMF.mem_support_map_iff ..).1 all).imp fun _ h => h.2
  choose u hu using onto
  let num : Program → Fin 3 | .kits => 0 | .nonces => 1 | .attempts => 2
  have inj : Injective (g ∘ num) := g.injective.comp fun k k' h => by cases k <;> cases k' <;> first | rfl | cases h
  exact ⟨fun | .name (.inl o) => g (num o.program) | .chain r d _ => (d, u (extend (g ∘ num) id (fun _ => .kits) d) r) | z => (Setting.Hash.law _ z).support_nonempty.some,
    { blankTable F C' with src d _ := extend (g ∘ num) a (fun _ => a .kits) d }, num, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun k => inj.extend_apply a (fun _ => a .kits) k, rfl, fun _ _ _ => rfl, fun k r _ ⟨i, _, _, _, z⟩ => hx i (by
      dsimp only at z
      rwa [show extend (g ∘ num) id (fun _ => Program.kits) (g (num k)) = k from inj.extend_apply id _ k, hu] at z)⟩

theorem point_at {s : F.Home ∅ C'} {j n r} {a₀ : F.Index} (ha : a₀.val = 0) (hr : s.results j n = some r) (k : Sort') (o : F.Index → F.Made k) :
    s.point j (n, 0) k o = ((r.held k (o a₀)).map (·.point)).getD 0 := by
  obtain ⟨a, most⟩ := a₀
  obtain rfl : a = 0 := ha
  rw [Home.point, dif_pos most, hr]; rfl

/-- On some path the run ends with a valid signature. -/
theorem can_sign_mail (J : Joined X m) (plain : F.tagged = false) (hm : 16 ≤ m) (good : X.profile.Ok X.matching) {ε} (hR : F.rings.Ok ε) {a₀ : F.Index} (ha : a₀.val = 0)
    (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (gk : GoodKey key) (g : Fin 3 ↪ F.Dg) (msg : Bytes) (hw : ∀ i, ∃ x, p.Inside i x)
    (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))))
    (lay : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) :
    ∃ hash hid, ∃ r ∈ (lawWith (onMail X hash N H T key) (mailCoordinator X c write lead back a₀ (g 1) msg) ({}, Real.first hid)).support,
      ∃ σ, r.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ [msg] ⊆ r.2.1.desk.book.signed := by
  have most : 0 < F.most := ha ▸ a₀.2
  have ne {i j : Fin 3} (h : i ≠ j) : g i ≠ g j := g.injective.ne h
  obtain ⟨a, y, V, pass, nonce, noise, -, pt⟩ := goodPoint p F C' X c m H key msg a₀ J ha gk.2.1 gk.2.2.1 gk.2.2.2 hw hc
  obtain ⟨hash, hid, num, n₀, n₁, n₂, nm, sr, pad, ch, off⟩ := exists_mail (c := c) J hm most g a
  let y₀ (j : p.Party) : Pair := ((y j).1, centred (-(bare X c write lead back key (g 1) hid (g 2) a₀ j + key.1.2.app (modq (y j).1))))
  refine ⟨hash, hid, show Meet false _ _ from ?_⟩
  rw [mailCoordinator, lawWith_seq, mail, askOn, lawWith_call, mail_key gk.2.2.2 rfl, PMF.pure_bind]
  dsimp only
  erw [lawWith_seq, beside_mail, PMF.pure_map, PMF.pure_bind]
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀
  generalize hu : ({ ({ Real.first hid with store := keyStore F C' key } : (F.setting ∅ C').Real) with known := some _ } : (F.setting ∅ C').Real) = u₀
  have first : Waiting c key 0 hid s₀ u₀ ∧ s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ s₀.desk.book.requests = [] ∧ s₀.batch = fun _ => none := by
    subst hs hu
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  clear hs hu
  obtain ⟨bt, q₁, q₂, q₀, b₀⟩ := first
  refine (mail_batch (k := .kits) (rid := g 0) (a := a .kits) J plain good ha y₀ (lay _ _) rd bk bt (by simp [q₁]) (by simp [q₂])
    (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => n₀ ▸ nm ..) (n₀ ▸ sr _) (by rw [b₀]) pad ch (by simpa only [n₀] using off .kits) nofun).seq fun ⟨o₀, s₁, u₁⟩ a₀' => ?_
  dsimp only at a₀' ⊢
  obtain ⟨salt₀, w₀, z₀, tr₀, os₀, -, -, r₀⟩ := a₀'.run
  refine (mail_batch (k := .nonces) (rid := g 1) (a := a .nonces) J plain good ha y₀ (lay _ _) rd bk a₀'.before (by rw [os₀]; simp [order, q₁])
    (by rw [a₀'.book.2.1]; simp [q₂]) (fun _ _ y h => nomatch ((carries_of most).1 h).1) (fun _ => n₁ ▸ nm ..) (n₁ ▸ sr _)
    (by rw [a₀'.kept.2, update_of_ne (ne (by decide)), b₀]) pad ch (by simpa only [n₁] using off .nonces) nofun).seq fun ⟨o₁, s₂, u₂⟩ a₁ => ?_
  dsimp only at a₁ ⊢
  obtain ⟨salt₁, w₁, z₁, tr₁, os₁, d₁, -, r₁⟩ := a₁.run
  have b₁ : s₂.batch (g 1) = some 1 := by rw [a₁.kept.2, update_self]
  rw [d₁]
  refine (mail_batch (k := .attempts) (rid := g 2) (a := a .attempts) J plain good ha y₀ (lay _ _) rd bk a₁.before (by rw [os₁, os₀]; simp [order, q₁])
    (by rw [a₁.book.2.1, a₀'.book.2.1]; simpa [q₂] using hN) (fun j hj y h => ?_) (fun _ => n₂ ▸ nm ..) (n₂ ▸ sr _)
    (by rw [a₁.kept.2, update_of_ne (ne (by decide)), a₀'.kept.2, update_of_ne (ne (by decide)), b₀]) pad ch (by simpa only [n₂] using off .attempts) fun _ j _ => ?_).seq
    fun ⟨out, s₃, u₃⟩ a₂ => ?_
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (a₁.book.2.2.2 j hj)).trans ?_, _, by rw [a₁.book.1, a₀'.book.1, q₀]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
    simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
  · rw [Common.image, modq_centred, ← add_assoc, add_neg_cancel]
  dsimp only at a₂ ⊢
  obtain ⟨salt₂, w₂, z₂, tr₂, -, -, hy, r₂⟩ := a₂.run
  obtain ⟨tm, hy⟩ := hy rfl
  have has : (order (F := F) c .attempts (g 1) fun _ => g 1).Has .attempts a₀ := ⟨rfl, by simp [order, ha]⟩
  have use (k) : (order (F := F) c k (g 1) fun _ => g 1).Has k a₀ := ⟨rfl, by simp [order, ha]⟩
  have sz := J.frame.engine.1.sizes
  have lt : flat p < Common.q := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le ((Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by omega)).trans (by norm_num))
  have ld (e : F.Values) (he : e (.terms a₀) = out.2 (.terms a₀)) : (fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ) : High) =
      fun _ => ((flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) : ZMod 16) := by
    simp only [Order.sumOfCells, Order.reply, he, tm, ZMod.val_cast_of_lt lt]
  rw [ld out.2 rfl]
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := (pt (fun _ => g 1) (fun _ _ => g 1) (fun j _ => image key.1.2 (y j)) fun _ _ => rfl).2
    (fun | .kits => o₀.2 | .nonces => o₁.2 | .attempts => out.2) (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂)
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂) tm
  have rq : s₃.desk.book.requests = [reqOf F c .kits ((s₀.batch (g 1)).getD 0), reqOf F c .nonces ((s₁.batch (g 1)).getD 1), reqOf F c .attempts 1] := by
    rw [a₂.book.1, a₁.book.1, a₀'.book.1, q₀, b₁]; rfl
  let hd : F.rings.Holds := { (default : F.rings.Holds) with
    top e := (F.groupSlot 0 (F.e.seat e.1).1, fun j => F.embE (z₂ .bit (.inr (.inl (a₀, e))) j)), point i := ((default : F.Position), fun j => F.embQ (z₂ .residue (true, a₀, i) j))
    product i := ((default : F.Position), fun j => F.embP (z₁ .wide (a₀, some i) j)), mask := ((default : F.Position), fun j => F.embP (z₀ .wide (a₀, none) j))
    cells i := (F.kitSlot 0, fun j => F.embE (z₀ .bit (.inr (.inr (a₀, i))) j)) }
  have ready : ReadyAt c key 2 none hd s₃ V fun _ => (flat p * 2 ^ (p.r - p.r₂) / 2 ^ (p.r - 4) : ℕ) := by
    have st := a₂.before.still
    refine ⟨a₂.before.keyed.1, ⟨a₂.before.keyed.2, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩, ⟨⟨_, by rw [rq]; rfl, rfl, if_pos most, fun _ => rfl⟩, _, by rw [rq]; rfl, rfl⟩,
      ⟨by rw [st.1], by rw [st.2.1], by rw [st.2.2.1], st.2.2.2.1, st.2.2.2.2, a₂.book.2.2.1 rfl⟩,
      fun j hj => ?_, fun j hj => ?_, nonce, noise.trans (sum_congr rfl fun j hj => (hy j hj).symm)⟩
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
    obtain ⟨x₀, e₀, -, p₀⟩ := r₀ j hj
    obtain ⟨x₁, e₁, -, p₁⟩ := r₁ j hj
    obtain ⟨x₂, e₂, sh, p₂⟩ := r₂ j hj
    replace e₀ := (a₂.kept.1 j 0 (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans e₀)
    replace e₁ := (a₂.kept.1 j 1 (by decide)).trans e₁
    refine ⟨funext fun i => ?_, ?_⟩
    · obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h', e₂]
      refine congrFun (ld _ ?_) i
      have ro : (truePlan X c write lead back key .attempts (g 1) w₂).prog.role _ = _ := role_terms has
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .terms ⟨0, h'⟩) has (by simp [cls]) _
    · rw [Home.points, Rings.Outputs.zip, a₂.before.keyed.2, Rings.Outputs.mk.injEq]
      refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, funext fun i => ?_, rfl, ?_, funext fun i => ?_⟩
      · rw [point_at ha e₂, p₂ _ _ (F.groupSlot 0 (F.e.seat x.1).1) fun u hu => by
          cases (if_pos has).symm.trans hu; exact congrArg (F.groupSlot · _) ha, v₁]
        exact map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
      · rw [point_at ha e₂, p₂ _ _ default fun u hu => by cases (if_pos has).symm.trans hu; exact slot_core .., v₂]
        exact map_fill' F.embQ J.frame.points.1 (F.isSlotQ _) (J.frame.slots.1 _) ..
      · rw [point_at ha e₁, p₁ _ _ default fun u hu => by cases (if_pos (use _)).symm.trans hu; rfl, v₃]
        exact map_fill' F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
      · rw [point_at ha e₀, p₀ _ _ default fun u hu => by cases (if_pos (use _)).symm.trans hu; rfl, v₄]
        exact map_fill' F.embP J.frame.points.2 (F.isSlotP _) (J.frame.slots.2 _) ..
      · rw [point_at ha e₀, p₀ _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (use _)).symm.trans hu; exact congrArg F.kitSlot ha, v₅]
        exact map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..
  exact .of_all fun r hr =>
    let ⟨u, _, v⟩ := signsAt p F C' c N H T _ _ _ _ _ _ _ _ key msg ε 2 none hd s₃ u₃ V _ J.profile hR (.inl ⟨rfl, rfl, hN⟩) hN' gk.2.2.2 ready r hr
    ⟨_, v pass, pass.2.2.2, List.cons_subset.2 ⟨u, List.nil_subset _⟩⟩

/-- A result under a fixed function is a possible result of the real engine beside its random oracle. -/
theorem real_of_fixed {C : Finset p.Party} {X : F.Rules C C'} {hash hid u} {A : Prog (F.setting C C').Call (Call.Ans _) Prop}
    (h : (True, u) ∈ (lawWith (fun z u => fixed hash (engine X.profile z u)) A (Real.first hid)).support) : 0 < (real X.profile).Pr A := by
  have two : (True, u) ∈ (lazy (Setting.Hash.law _) (A.serve (engine X.profile) (Real.first hid)) fun _ => none).support := by
    refine lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [Wire.Witness.Run.fixed_serve]
    exact h
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨x, hx, e⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨(Real.first hid, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨hid, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨x, hx, congrArg Prod.fst e⟩⟩

theorem signsOnEngine (good : ProgramsGood) : SignsOnEngine := by
  intro p F C' X c k ε N write lead back a₀ g msg J plain hk hR ha hN hN' hw lay rd bk
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  obtain ⟨hash, hid, r, hr, σ, e, hv, hs⟩ := can_sign_mail (c := c) (lead := lead) (back := back) (H := fun _ => o) (T := fun _ => Classical.arbitrary _) J plain hk
    (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1 hR ha hN hN' gk g msg hw ho lay rd bk
  exact real_of_fixed (mem_signingOn _ _ _ hkey hr e hv hs)

/-- **On the row 17 of 25 beside 8, on nine slots with packed places, an honest run on the messages of the engine can sign,** under a reader that
reads each message. -/
theorem row_signsOnEngine (good : ProgramsGood) : ∃ F : Frame Run.Witness.seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧
    ∀ C', ∃ (X : F.Rules ∅ C') (write : _) (a₀ : F.Index) (g : F.Dg), Joined X (Common.q ^ 11) ∧ (∀ P r y, X.read P r (write r y) = some y) ∧
      (∀ (o : F.Order) x, (o.program' (X.layout o)).Checked x → ((o.program' (X.layout o)).bundle x).isSome) ∧ ∀ c, ∃ back, ∀ lead msg,
      0 < (real X.profile).Pr (signingOn ⟨1, 1⟩ (F.mailPorts ∅ C') (mailCoordinator X c write lead back a₀ g msg) msg [msg]) := by
  obtain ⟨F, most, ⟨-, -, bare⟩, nine, hR, ⟨e⟩, -, h⟩ := Run.Witness.joined_nine
  refine ⟨F, most, nine, fun C' => ?_⟩
  obtain ⟨sz, -, lay⟩ := h ∅ C' (empty_subset _)
  obtain ⟨read, write, rd⟩ := Run.Witness.readable F e ∅ C'
  obtain ⟨layout, J, pk⟩ := lay read
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card F.Dg = _ from sz.digest]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  let plain (o : F.Order) : F.Order := { o with salt := fun _ => g 0, nonce := fun a => (g 0, a), pool := some (g 0) }
  let X : F.Rules ∅ C' := ⟨fun o => layout (plain o), read⟩
  have J' : Joined X (Common.q ^ 11) := ⟨J.profile, J.frame, J.setting, fun o ho => J.rules (plain o) ho, J.fields⟩
  refine ⟨X, fun _ => write, ⟨0, by omega⟩, g 1, J', rd, fun o => (pk (plain o)).1, fun c => ?_⟩
  choose back bk using fun k => (pk (order c k (g 0) fun _ => g 0)).2.2
  exact ⟨back, fun lead msg => signsOnEngine good _ F C' X c _ _ _ _ lead back _ g msg J' bare (by norm_num) hR rfl le_rfl le_rfl
    (fun i => ((engine_rows (eight, inRuns) (by simp)).2.2.2 i).imp fun _ => ontoLate_inside.2) (fun _ _ _ => rfl) rd fun k _ => bk k⟩

end MoulinCores.Run.Honest
