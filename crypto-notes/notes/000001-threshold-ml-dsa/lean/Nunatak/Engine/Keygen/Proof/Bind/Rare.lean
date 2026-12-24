import Nunatak.Engine.Keygen.Proof.Bind.Inv
import Nunatak.Engine.Keygen.Proof.Control
/-! # Counts of calls, equal fresh strings and collisions of the digest -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)

/-! ## Counts -/

/-- The starts, the deliveries and the calls of the oracles. -/
abbrev isStart : Call G κ ⊕ Ask G κ Yb → Bool := (· matches .inr (.start _))
abbrev isDeliver : Call G κ ⊕ Ask G κ Yb → Bool := (· matches .inr (.deliver ..))
def isHeads : Wire.LCall G → Bool | .heads _ => true | _ => false
theorem arrive_heads (ρ sid r j i o) : (Wire.arrive (κ := κ) C nm ρ sid r j i o).Calls isHeads 1 := by
  rcases o with _ | x
  · trivial
  refine Prog.Calls.map ?_
  unfold Wire.unwrap
  refine .ite ⟨Nat.zero_le _, fun p => ?_⟩ trivial
  show Prog.Calls _ (pure p >>= _) _
  rw [pure_bind]
  dsimp only
  split
  · trivial
  refine ⟨le_rfl, fun o => ?_⟩
  rcases o with _ | hd
  · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem travel_heads (sid) (o : Option (Msg G κ)) : (Wire.travel C nm sid o).Calls isHeads 0 := by
  unfold Wire.travel
  split
  · exact Prog.Calls.map ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
theorem ans_calls (cs : Party → κ.Coins) (y : PCall G κ) : (ans F cs y).Calls (fun _ => true) (1 * (isOracle y).toNat) := by
  cases y
  case oracle y => exact Prog.Calls.call_one _
  all_goals trivial
theorem heads_calls (st : PState G κ) (r j) : (Wire.headsFrom st r j).run.Calls isOracle 8 := by
  suffices Cnt (Wire.headsFrom st r j) 8 from this.calls
  unfold Wire.headsFrom
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem lans_calls (cs : Party → κ.Coins) (st i ρ j w) (y : Wire.LCall G) :
    (lans Mac F cs st i ρ j w y).Calls (fun _ => true) (8 * (isHeads y).toNat) := by
  cases y
  case heads b => exact (heads_calls ..).via (k := 1) (ans_calls F cs)
  all_goals trivial
theorem act_calls (cs : Party → κ.Coins) (st i ib) : (act c C nm Mac F expandA cs st i ib).Calls (fun _ => true) 200 := by
  refine Prog.Calls.bind_le (a := 200) (b := 0) ?_ (fun o => ?_) le_rfl
  · rcases ib with _ | ib
    exacts [trivial, (step_calls ..).via (k := 1) (ans_calls F cs)]
  rcases o with _ | x
  · trivial
  exact Prog.Calls.map (Prog.Calls.bind_le (a := 8 * 0) (b := 0) ((travel_heads ..).via (lans_calls Mac F cs _ i _ _ _))
    (fun _ => Prog.Calls.bind_le (a := 8 * 0) (b := 0) ((travel_heads ..).via (lans_calls Mac F cs _ i _ _ _))
      (fun _ => trivial) le_rfl) le_rfl)
theorem digest_calls (h : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (i bad peer o round n) :
    (digestOf c dg i bad peer o round n).Calls (fun _ => true) 1 := .ite (h ..).map trivial
variable [Fintype Yb] [Nonempty Yb]
theorem host_calls (h : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (x s) :
    (hostOn c C nm Mac F expandA dg (fun _ => draws) x s).Calls (fun _ => true) (x.isLeft.toNat + 301 * (isDeliver x).toNat) := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact Prog.Calls.map (Prog.Calls.call_one x)
  · exact fun _ _ _ => trivial
  · simp only [hostOn]
    split
    · trivial
    refine .ite trivial (Prog.Calls.bind_le (a := 16 + 200) (b := 1) (Prog.Calls.bind (.ite trivial (.ite trivial ?_))
      fun _ => act_calls ..) (fun y => ?_) (by simp))
    · exact Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((arrive_heads ..).via (lans_calls Mac F _ _ i _ _ _))
        (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((arrive_heads ..).via (lans_calls Mac F _ _ i _ _ _))
          (fun _ => trivial) le_rfl) le_rfl
    · rw [mark_eq]; exact (digest_calls c dg h ..).map.map
  iterate 3 trivial
  simp only [hostOn]
  split
  exacts [trivial, .ite trivial trivial]
theorem host_length (new x s) :
    Leaves (fun y => y.2.length = s.length + (isStart x).toNat) (hostOn c C nm Mac F expandA dg new x s) := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => rfl
  · exact leaves_map _ (leaves_all (fun _ => List.length_append) _)
  · simp only [hostOn]
    split
    · rfl
    split
    · rfl
    exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
      leaves_map _ (leaves_all (fun _ => List.length_set) _)
  iterate 3 rfl
  simp only [hostOn]
  split
  · rfl
  split
  exacts [rfl, List.length_set]

/-! ## Equal fresh strings -/

theorem card_bits (n : ℕ) : (Fintype.card (Fin n → ZMod 2) : ℝ≥0∞) = 2 ^ n := by simp
theorem law_leaves {Q : Type} {R : Q → Type} (E : Env Q R) {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) :
    ∀ a ∈ (E.law p).support, P a := fun a ha => by
  obtain ⟨T, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact lawWith_leaves h _ z hz
/-- The table of the oracles. -/
abbrev Table (G : FieldQ) (κ : Kem) := (x : Call G κ) → Option x.Reply

omit [Fintype Yb] [Nonempty Yb] in
theorem clash_set {s : List (Run G κ Y)} {k : ℕ} {r r' : Run G κ Y} (e : s[k]? = some r)
    (f : ∀ j, (r'.run.party j).fresh = (r.run.party j).fresh) (h : Clash c (s.set k r')) : Clash c s := by
  have back {a : ℕ} {u : Run G κ Y} (hu : (s.set k r')[a]? = some u) :
      ∃ v, s[a]? = some v ∧ ∀ j, (u.run.party j).fresh = (v.run.party j).fresh := by
    by_cases x : k = a
    · subst x
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at hu
      exact ⟨r, e, Option.some.inj hu ▸ f⟩
    · exact ⟨u, (List.getElem?_set_ne x).symm.trans hu, fun _ => rfl⟩
  obtain ⟨a, a', u, u', j, ne, hj, e₁, e₂, x⟩ := h
  obtain ⟨v, e₁, f₁⟩ := back e₁
  obtain ⟨v', e₂, f₂⟩ := back e₂
  exact ⟨a, a', v, v', j, ne, hj, e₁, e₂, by rw [← f₁, ← f₂, x]⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem Next.clash {W} {s s' : List (Run G κ Y)} (h : Next c W s s') (l : s'.length = s.length) : Clash c s' → Clash c s := by
  cases h with
  | still => exact id
  | start ρ w _ => simp at l
  | @deliver k r i bad peer d src y g e hi live hy =>
    refine clash_set c e fun j => ?_
    by_cases x : j = i
    · subst x
      rcases hy.1 with rfl | ⟨z, out, st', rfl, f, -⟩ <;> simp only [nextRun, Run.after, update_self]
      exacts [rfl, f.1.2.2.1]
    · exact congrArg PState.fresh ((hy.1.moved _).2 j x)
  | opens i e => exact clash_set c e fun _ => rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem clash_start (s : List (Run G κ Y)) (ρ : Roles) (cs : Party → Party → κ.Coins) (key : Str32) :
    mean (unif (Party → Str32)) (fun f => ind (Clash c (s ++ [⟨started ρ (f, cs, key), blank ρ⟩]))) ≤
      ind (Clash c s) + 2 * s.length / 2 ^ 256 := by
  let S (j : Party) : Set Str32 := {x | x ∈ s.map fun r => (r.run.party j).fresh}
  have one (j : Party) : mean (unif (Party → Str32)) (fun f => ind (f j ∈ S j)) ≤ s.length / 2 ^ 256 := by
    rw [← Control.mean_update j]
    simp only [update_self, mean_const]
    refine (mean_unif_set (S j) s.length ?_).trans_eq (by rw [card_bits])
    rw [show S j = ↑(s.map fun r => (r.run.party j).fresh).toFinset by simp [S], Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans_eq (List.length_map _)
  refine (mean_mono _ (g' := fun f => ind (Clash c s) + (ind (f (c + 1) ∈ S (c + 1)) + ind (f (c + 2) ∈ S (c + 2)))) fun f _ =>
    (ind_mono ?_).trans ((ind_or_le _ _).trans (add_le_add_right (ind_or_le _ _) _))).trans ?_
  · rintro ⟨a, a', u, u', j, ne, hj, e₁, e₂, x⟩
    have side {a : ℕ} {u} (e : (s ++ [(⟨started ρ (f, cs, key), blank ρ⟩ : Run G κ Y)])[a]? = some u) :
        s[a]? = some u ∨ a = s.length ∧ (u.run.party j).fresh = f j := by
      by_cases l : a < s.length
      · exact .inl ((List.getElem?_append_left l).symm.trans e)
      · have l' := (List.getElem?_eq_some_iff.1 e).1
        obtain rfl : a = s.length := by simp at l'; omega
        rw [List.getElem?_concat_length] at e
        exact .inr ⟨rfl, Option.some.inj e ▸ rfl⟩
    have hit {a : ℕ} {u} (e : s[a]? = some u) (x : (u.run.party j).fresh = f j) : f (c + 1) ∈ S (c + 1) ∨ f (c + 2) ∈ S (c + 2) := by
      have : f j ∈ S j := List.mem_map.2 ⟨u, List.mem_of_getElem? e, x⟩
      rcases (Control.parties c).2.2.2.2.2 j with rfl | rfl | rfl
      exacts [absurd rfl hj, .inl this, .inr this]
    rcases side e₁ with b₁ | b₁ <;> rcases side e₂ with b₂ | b₂
    exacts [.inl ⟨a, a', u, u', j, ne, hj, b₁, b₂, x⟩, .inr (hit b₁ (x.trans b₂.2)), .inr (hit b₂ (x.symm.trans b₁.2)),
      absurd (b₁.1.trans b₂.1.symm) ne]
  · rw [mean_add, mean_const, mean_add, two_mul, ENNReal.add_div]
    exact add_le_add_right (add_le_add (one _) (one _)) _
theorem pr_serve {σ : Type} (h : (x : Call G κ ⊕ Ask G κ Yb) → σ → OProg G κ (Two Call.Reply Ask.Reply x × σ))
    (B : Adversary G κ Yb α) (s : σ) (E : α × σ → Prop) : (Env.random Call.law).law (E <$> B.serve h s) True =
      mean (lawWith (under (ro Call.law) h) B (s, fun _ => none)) fun r => ind (E (r.1, r.2.1)) := by
  rw [Env.law_true]
  exact (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
theorem clash_rare (B : Adversary G κ Yb α) {n : ℕ} (hn : B.Calls isStart n) :
    (Env.random Call.law).Pr ((fun y => Clash c y.2) <$> B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) []) ≤
      n ^ 2 / 2 ^ 255 := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [pr_serve]
  refine (mean_lawWith_le_calls (Ψ := fun u : Runs G κ Yb L × Table G κ => ind (Clash c u.1)) (δ := 2 * n / 2 ^ 256)
    (Inv := fun m u => u.1.length + m ≤ n)
    (fun x u m l i r hr => ?_) (fun x u m l i => ?_) hn.law hn.law (by simp)).trans ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := lawWith_leaves (host_length c C nm Mac F expandA dg _ x u.1) _ y hy
    dsimp only at this ⊢
    omega
  · rw [under, mean_map]
    by_cases e : isStart x
    · obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
        rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
      simp only [hostOn, draws, map_bind, map_pure, mean_lawWith_sample_seq, mean_lawWith_pure]
      rw [mean_comm]
      refine mean_le _ fun cs _ => ?_
      rw [mean_comm]
      refine mean_le _ fun key _ => (clash_start c u.1 ρ cs key).trans ?_
      have : (u.1.length : ℝ≥0∞) ≤ n := by exact_mod_cast le_self_add.trans i
      simp only [Bool.toNat_true, Nat.cast_one, one_mul]
      gcongr
    · refine (mean_le _ fun y hy => ind_mono ?_).trans le_self_add
      refine (lawWith_leaves (host_next c C nm Mac F expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x) _ y hy).clash c ?_
      simpa [e] using lawWith_leaves (host_length c C nm Mac F expandA dg _ x u.1) _ y hy
  · rw [ind_neg (by rintro ⟨_, _, _, _, _, _, _, e, _⟩; cases e), zero_add, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      pow_succ' (2 : ℝ≥0∞) 255, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), sq, mul_div_assoc]
theorem binds : Binds := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α B n hn
  replace hn : B.Calls isStart n := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  have a := Env.pr_le_add_of_imp (Env.random Call.law) (B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) [])
    (A := fun y => Unbound c (y.2.map Run.note)) (B := fun y => Collides (y.2.map Run.note)) (C := fun y => Clash c y.2)
    fun y hy => unbound_cases (law_leaves _ (play_inv c C nm Mac F expandA dg _ B) y hy)
  have b := clash_rare c C nm Mac F expandA dg B hn
  rw [chance_eq, chance_eq]
  exact a.trans (add_le_add le_rfl b)

/-! ## Collisions under a random oracle -/

omit [Fintype Yb] [Nonempty Yb] in
theorem ro_keeps (p : OProg G κ α) {T : Table G κ} {z v} (h : T z = some v) :
    ∀ r ∈ (lawWith (ro Call.law) p T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T : Table G κ => T z = some v) (fun x T h r hr => by
    obtain ⟨e, e'⟩ := mem_ro _ hr
    rw [e]
    by_cases a : z = x
    · subst a; rw [update_self, e' v h]
    · rwa [update_of_ne a]) p h
omit [Fintype Yb] [Nonempty Yb] in
theorem noteAfter_late (bad peer src) (o : Option (Sent G κ)) (i : Party) {round : ℕ} (h : round ≠ 1) (ok : Prop) (n : Note κ) (g) :
    let n' := noteAfter c i bad peer src o round ok n g
    n'.roles = n.roles ∧ n'.heard = n.heard ∧ n'.digest = n.digest := by
  unfold noteAfter
  rw [if_neg h]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
/-- The table holds each digest at its input. -/
def Tabled (s : Runs G κ Yb L) (T : Table G κ) : Prop :=
  ∀ r ∈ s, ∀ j g, r.note.digest j = some g → T (.sha r.note.roles (r.note.heard j) fun _ => []) = some g
theorem host_tabled (x) (s : Runs G κ Yb L) (T) (h : Tabled s T) :
    ∀ y ∈ (lawWith (ro Call.law) (hostOn c C nm Mac F expandA byOracle (fun _ => draws) x s) T).support, Tabled y.1.2 y.2 := by
  have keep {β : Type} (p : OProg G κ β) {T} (h : Tabled s T) : ∀ y ∈ (lawWith (ro Call.law) p T).support, Tabled s y.2 :=
    fun y hy r hr j g e => ro_keeps p (h r hr j g e) y hy
  intro y hy
  by_cases hx : isDeliver x
  swap
  · have k := keep _ h y hy
    rcases x with x | ρ | _ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact k
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy
      refine fun r hr => (List.mem_append.1 hr).elim (k r) fun a j g e => ?_
      rw [List.mem_singleton.1 a] at e
      cases e
    · exact absurd rfl hx
    iterate 3 obtain rfl := mem_lawWith_pure.1 hy; exact h
    simp only [hostOn] at hy
    split at hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    next r e =>
    split at hy <;> obtain rfl := mem_lawWith_pure.1 hy
    · exact h
    · refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun a => ?_
      rw [a]
      exact h r (List.mem_of_getElem? e)
  obtain ⟨k, i, bad, peer, d, src, xs, rfl⟩ : ∃ k i bad peer d src xs, x = .inr (.deliver k i bad peer d src xs) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, _, _, _, _, rfl⟩ | cases hx
  simp only [hostOn] at hy
  split at hy
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  next r e =>
  split at hy
  · obtain rfl := mem_lawWith_pure.1 hy; exact h
  obtain ⟨a, ha, hy⟩ := mem_lawWith_seq.1 hy
  rw [mark_eq, Functor.map_map] at hy
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hy
  have k := keep _ (keep _ h a ha) b hb
  refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (k u) fun x j g hg => ?_
  subst x
  have old := k r (List.mem_of_getElem? e) j g
  dsimp only at hg ⊢
  by_cases one : (r.run.party i).stage = 1
  swap
  · obtain ⟨e₁, e₂, e₃⟩ := noteAfter_late c bad peer src a.1.1 i one (Checks c s r i d src) r.note b.1
    rw [e₃] at hg
    rw [e₁, e₂]
    exact old hg
  rw [noteAfter, if_pos one] at hg ⊢
  by_cases x : j = i
  all_goals dsimp only at hg ⊢
  swap
  · rw [update_of_ne x] at hg
    have e : update r.note.heard i (hears c i bad peer r.note) j = r.note.heard j := update_of_ne x _ _
    rw [e]
    exact old hg
  subst x
  rw [update_self] at hg
  have e : update r.note.heard j (hears c j bad peer r.note) j = hears c j bad peer r.note := update_self ..
  rw [e]
  unfold digestOf at hb
  split at hb
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hb
    rw [byOracle, lawWith_call] at hv
    refine (congrFun (mem_ro _ hv).1 _).trans ?_
    rw [update_self]
    exact hg
  · obtain rfl := mem_lawWith_pure.1 hb; cases hg
theorem birthday : Birthday := by
  intro G κ Yb _ _ L C nm Mac F expandA c α B d q hd hq
  replace hd : B.Calls isDeliver d := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hd
  rw [chance_eq]
  refine Env.pr_le_ofReal _ (by positivity) ?_
  let p := B.serve (hostOn c C nm Mac F expandA byOracle fun _ => draws) []
  have hp : p.Calls (fun _ => true) (q + 301 * d) := by
    have := Prog.Calls.serve_sum (o' := fun _ => true) (Finset.univ : Finset Bool) (fun b => if b then Sum.isLeft else isDeliver)
      (fun b => if b then 1 else 301) (h := hostOn c C nm Mac F expandA byOracle fun _ => draws) (fun x s => by
        simpa using host_calls c C nm Mac F expandA byOracle (fun _ _ => Prog.Calls.call_one _) x s)
      (m := fun b => if b then q else d) (fun b _ => by cases b; exacts [hd, hq]) []
    simpa using this
  let f : (z : Call G κ) → z.Reply → Str64 ⊕ Call G κ := fun | .sha .., v => .inl v | z, _ => .inr z
  have b := ro_birthday Call.law f (γ := (2 ^ 512)⁻¹) (fun x z w ne => ?_) p (s₀ := 0) hp.law (fun _ => none)
    (by simp [Tab.size, Tab.dom])
  · have e : (Env.random Call.law).law ((fun y => Collides (y.2.map Run.note)) <$> p) True =
        mean (lawWith (ro Call.law) p fun _ => none) fun r => ind (Collides (r.1.2.map Run.note)) := by
      rw [Env.law_true]
      exact (mean_pure _ _).trans (mean_lawWith_map ..)
    refine e.trans_le ((mean_mono _ fun y hy => ind_mono ?_).trans (b.trans_eq ?_))
    · rintro ⟨_, hn, _, hn', i, i', g, e, e', ne⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hn'
      have t := lawWith_serve_inv (Inv := Tabled) (host_tabled c C nm Mac F expandA) B (s := []) (t := fun _ => none) nofun y hy
      refine ⟨.sha r.note.roles (r.note.heard i) fun _ => [], .sha r'.note.roles (r'.note.heard i') fun _ => [], g, g,
        fun x => ne ?_, t r hr i g e, t r' hr' i' g e', rfl⟩
      obtain ⟨x₁, x₂, -⟩ := Call.sha.inj x
      rw [x₁, x₂]
    · rw [ind_neg (by rintro ⟨_, _, _, _, _, e, _⟩; cases e), zero_add, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, Nat.cast_zero, zero_add,
        ← mul_assoc, ← sq, div_eq_mul_inv]
      congr 2
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  · cases x
    case sha =>
      refine (mean_ind_mem_le (unif Str64) (ε := (2 ^ 512)⁻¹) (fun a => by rw [unif_apply, card_bits]) {v | Sum.inl v = f z w} 1 ?_).trans (by simp)
      exact Set.encard_le_one_iff.2 fun a b x y => Sum.inl.inj (x.trans y.symm)
    all_goals
      refine (mean_le _ fun v _ => (ind_neg fun e => ?_).le).trans zero_le
      cases z <;> first | exact ne (Sum.inr.inj e) | cases e
end Nunatak.Engine.Keygen.Bind
