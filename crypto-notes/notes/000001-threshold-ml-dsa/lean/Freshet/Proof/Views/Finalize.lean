import Freshet.Proof.Views.Split
/-! # Two locks: the steps of finalize votes

A finalize vote runs a prefix (the digest, the notarization's checks, the salt, the challenge through `H`, the tags and
the key check) and then reads its pad. The game and the reduction run the same prefix through their oracles; after it,
in a view of the target that has not opened, the game draws the pad and the reduction draws the ciphertext. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The prefix of a finalize vote: its answers, or none if the notarization does not pass. -/
def prefF (a : Rho × Mat) (s : State St) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N))
    (chks : Fin St.N → Fin 32 → Fin 256) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (tab : Dig)
    (w1 : Vec 6 (ZMod 16)) : O St (Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256))) := do
  let dig ← hashG (.digest (List.ofFn tab ++ M))
  let ok ← passes s v M dig φ listed chks
  if ok then do
    let salt ← hashG (.salt dig φ)
    let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
    let cc ← challengeOf hashH mu w1
    let tags ← each St.N fun j => hashG (.tag dig true i j (P 3 (St.x j) (St.x i)))
    let check ← hashG (.key dig i (P 3 0 (St.x i)))
    pure (some (dig, cc.2, tags, check))
  else pure none

/-- The game's end of a finalize vote: the pad, and the vote. -/
def sufJ (s : State St) (v : ℕ) (M : Bytes) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (nn : Nonce St) :
    Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) → O St (Option (Vote3 St) × State St)
  | none => pure (none, s)
  | some (dig, c, tags, check) => do
    let pad ← hashG (.pad dig i (P 3 0 (St.x i)))
    let share := rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
    pure (some ⟨fun b => P 3 (St.x i) b, tags, check, share + pad⟩, { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })

theorem step_finalize_eq (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : State St) {P : Fin 4 → St.F → St.F → St.F}
    {k : Key St} {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)}
    {nn : Nonce St} (hl : s.locks v = some P) (hk : s.keys (v / St.L) = some k) (ht : s.tabs i (v / St.L) = some (tab, ent))
    (he : entAt ent v = some (n, w1)) (hn : s.nonces (v / St.L) n = some nn)
    (hc : i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none) :
    step St a (.finalize i v M φ listed chks) s = prefF a s v M φ listed chks i P k tab w1 >>= sufJ s v M i P k nn := by
  obtain ⟨ny, ng, ncoins⟩ := nn
  simp only [step, hl, hk, ht, he, hn, hc, not_false_eq_true, and_self, if_true, prefF, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun dig => congrArg _ (funext fun ok => ?_))
  split
  · simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun mu => congrArg _ (funext fun cc => ?_)))
    obtain ⟨ct, c⟩ := cc
    simp only [sufJ]
  · simp [sufJ]

section Calls
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_bind0 {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o 0 := by simpa using Prog.Calls.bind hp hf
end Calls

theorem hashH_calls0 {κ : ℕ} {s : State St} {T : PTab St} (x : Bytes) :
    (hashH x : O St Out).Calls (protCall {z | TargetPending St κ s T z}) 0 :=
  Prog.Calls.call_zero (by simp [protCall]) 0

theorem hashG_calls {κ : ℕ} {s : State St} {T : PTab St} {w : GIn St} (hw : ∀ dig i e, w ≠ .pad dig i e) :
    (hashG w : O St w.Ans).Calls (protCall {z | TargetPending St κ s T z}) 0 :=
  Prog.Calls.call_zero (protCall_g_nonpad hw) 0

theorem passes_calls0 {κ : ℕ} {s0 : State St} {T : PTab St} (s : State St) (v : ℕ) (M : Bytes) (dig : Dig)
    (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passes s v M dig φ listed chks).Calls (protCall {z | TargetPending St κ s0 T z}) 0 := by
  simp only [passes]
  refine calls_bind0 ?_ fun _ => Prog.Calls.pure _ _
  simpa using Prog.Calls.each (a := 0) fun j => calls_bind0 (hashG_calls (by simp)) fun _ => Prog.Calls.pure _ _

/-- The prefix calls no pad point. -/
theorem prefF_calls {κ : ℕ} {s0 : State St} {T : PTab St} (a : Rho × Mat) (s : State St) (v : ℕ) (M : Bytes)
    (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (i : Fin St.N)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (tab : Dig) (w1 : Vec 6 (ZMod 16)) :
    (prefF a s v M φ listed chks i P k tab w1).Calls (protCall {z | TargetPending St κ s0 T z}) 0 := by
  simp only [prefF]
  refine calls_bind0 (hashG_calls (by simp)) fun dig => calls_bind0 (passes_calls0 ..) fun ok => ?_
  refine Prog.Calls.ite ?_ (Prog.Calls.pure _ _)
  refine calls_bind0 (hashG_calls (by simp)) fun salt => calls_bind0 ?_ fun mu => calls_bind0 ?_ fun cc =>
    calls_bind0 ?_ fun tags => calls_bind0 (hashG_calls (by simp)) fun _ => Prog.Calls.pure _ _
  · simpa using Prog.Calls.digest (fun x => hashH_calls0 x) _ _
  · simpa using Prog.Calls.challengeOf (fun x => hashH_calls0 x) _ _
  · have := Prog.Calls.each (o := protCall {z | TargetPending St κ s0 T z}) (a := 0)
      (f := fun j => (hashG (.tag dig true i j (P 3 (St.x j) (St.x i))) : O St St.Tag)) fun j => hashG_calls (by simp)
    simpa using this

/-! ## What the flagged oracles do on a finalize vote -/

theorem hostR_extends (prot : Set (GIn St)) {β : Type} (p : O St β) (T : PTab St) (fl : Prop) :
    ∀ r ∈ (lawWith (hostR prot) p (T, fl)).support, Extends T r.2.1 := by
  refine lawWith_inv (Inv := fun u : PTab St × Prop => Extends T u.1) (fun z u hu r hr => ?_) p (fun z v h => h)
  simp only [hostR, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨e, hv⟩ := mem_ro Point.law hy
  intro w x hw
  have := hu w x hw
  show y.2 w = some x
  rw [e]
  by_cases hwz : w = z
  · subst hwz; rw [hv x this]; simp
  · rw [update_of_ne hwz]; exact this

theorem mem_hostR_call (prot : Set (GIn St)) (z : Point St) (u : PTab St × Prop) {β : Type} (f : z.Ans → O St β)
    {r : β × (PTab St × Prop)} (hr : r ∈ (lawWith (hostR prot) (call z >>= f) u).support) :
    ∃ y ∈ (ro Point.law z u.1).support, r ∈ (lawWith (hostR prot) (f y.1) (y.2, u.2 ∨ ∃ w, z = .g w ∧ w ∈ prot)).support := by
  rw [lawWith_call_seq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  simp only [hostR, PMF.mem_support_map_iff] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨y', hy', hr⟩

/-- The prefix's answer carries the digest that the table holds. -/
theorem prefF_dig (prot : Set (GIn St)) (a : Rho × Mat) (s : State St) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F)
    (k : Key St) (tab : Dig) (w1 : Vec 6 (ZMod 16)) (u : PTab St × Prop) :
    ∀ y ∈ (lawWith (hostR prot) (prefF a s v M φ listed chks i P k tab w1) u).support, ∀ d c t ch,
      y.1 = some (d, c, t, ch) → y.2.1 (.g (.digest (List.ofFn tab ++ M))) = some d := by
  intro y hy d c t ch hd
  simp only [prefF] at hy
  obtain ⟨y0, hy0, hy⟩ := mem_hostR_call prot _ u _ hy
  obtain ⟨e0, -⟩ := mem_ro Point.law hy0
  have hE := hostR_extends prot _ y0.2 _ y hy
  have hL : Leaves (fun o : Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) =>
      ∀ d c t ch, o = some (d, c, t, ch) → d = y0.1) (do
        let ok ← passes s v M y0.1 φ listed chks
        if ok then do
          let salt ← hashG (.salt y0.1 φ)
          let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
          let cc ← challengeOf hashH mu w1
          let tags ← each St.N fun j => hashG (.tag y0.1 true i j (P 3 (St.x j) (St.x i)))
          let check ← hashG (.key y0.1 i (P 3 0 (St.x i)))
          pure (some (y0.1, cc.2, tags, check))
        else pure none) := by
    refine leaves_bind_all _ fun ok => ?_
    split
    · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
        leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_pure ?_
      intro d c t ch h; cases h; rfl
    · exact leaves_pure fun d c t ch h => by cases h
  have := lawWith_leaves hL _ y hy d c t ch hd
  subst this
  exact hE _ _ (by rw [e0]; simp)

/-- A finalize vote is made. -/
def FinReady (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) : Prop :=
  ∃ P k tab ent n w1 nn, s.locks v = some P ∧ s.keys (v / St.L) = some k ∧ s.tabs i (v / St.L) = some (tab, ent) ∧
    entAt ent v = some (n, w1) ∧ s.nonces (v / St.L) n = some nn ∧ (i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none)

theorem step_finalize_none (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : State St) (h : ¬ FinReady s i v M) :
    step St a (.finalize i v M φ listed chks) s = pure (none, s) := by
  simp only [step]
  split
  · rename_i P k tab ent hl hk ht
    split
    · rename_i n w1 he
      split
      · rename_i nn hn
        rw [if_neg]
        exact fun hc => h ⟨P, k, tab, ent, n, w1, _, hl, hk, ht, he, hn, hc⟩
      · rfl
    · rfl
  · rfl

theorem sufJ_some (prot : Set (GIn St)) (s : State St) (v : ℕ) (M : Bytes) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F)
    (k : Key St) (nn : Nonce St) (dig : Dig) (c : Fin 256 → ℤ) (tags : Fin St.N → St.Tag) (ch : Fin 24 → Fin 256)
    (u : PTab St × Prop) :
    ∀ r ∈ (lawWith (hostR prot) (sufJ s v M i P k nn (some (dig, c, tags, ch))) u).support,
      r.1.2 = { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) } ∧ Extends u.1 r.2.1 ∧
      (r.2.2 ↔ u.2 ∨ ∃ w, (Point.g (.pad dig i (P 3 0 (St.x i))) : Point St) = .g w ∧ w ∈ prot) := by
  intro r hr
  simp only [sufJ] at hr
  obtain ⟨y, hy, hr⟩ := mem_hostR_call prot _ u _ hr
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr
  subst hr
  obtain ⟨e, hv⟩ := mem_ro Point.law hy
  refine ⟨rfl, fun w x hw => ?_, Iff.rfl⟩
  show y.2 w = some x
  rw [e]
  by_cases hwz : w = .g (.pad dig i (P 3 0 (St.x i)))
  · subst hwz; rw [hv x hw]; simp
  · rw [update_of_ne hwz]; exact hw

theorem agree_v3_other (κ : ℕ) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (hv : v / St.L ≠ κ) :
    AgreeK κ s { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) } := by
  refine ⟨rfl, rfl, fun _ _ _ => rfl, fun j w hw => ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hwv : w ≠ v := fun e => hv (e ▸ hw)
  by_cases hj : j = i
  · subst hj; simp [update_of_ne hwv]
  · simp [update_of_ne hj]

theorem agree_finalize_other (κ : ℕ) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : State St) (hv : v / St.L ≠ κ) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.finalize i v M φ listed chks) s) := by
  by_cases h : FinReady s i v M
  · obtain ⟨P, k, tab, ent, n, w1, nn, hl, hk, ht, he, hn, hc⟩ := h
    rw [step_finalize_eq a i v M φ listed chks s hl hk ht he hn hc]
    refine leaves_bind_all _ fun o => ?_
    rcases o with _ | ⟨dig, c, tags, ch⟩
    · exact leaves_pure (AgreeK.refl κ s)
    · exact leaves_bind_all _ fun _ => leaves_pure (agree_v3_other κ s i v M hv)
  · rw [step_finalize_none a i v M φ listed chks s h]
    exact leaves_pure (AgreeK.refl κ s)

variable (a : Rho × Mat) (κ : ℕ) (b : Pair)

/-- **The step of a finalize vote in a view of another key.** -/
theorem obl_finalize_other (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N))
    (chks : Fin St.N → Fin 32 → Fin 256) (hv : v / St.L ≠ κ) (j : J1 St) (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1)
    (F : (Move.finalize (St := St) i v M φ listed chks).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.finalize i v M φ listed chks) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.finalize i v M φ listed chks) (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hS
  refine obl_gen a κ b _ (s, T, bad) hb _ (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp)) ?_ ?_ ?_ F
  · rw [hostC_lift St a κ _ _ (by simp only [absR, redStep, ne_eq, hv, not_false_eq_true, if_true])]
    simp only [absR]
    rw [step_erase a κ (.finalize i v M φ listed chks) hv s, lawWith_map, PMF.map_comp]; rfl
  · intro r hr hbs
    have hA := lawWith_leaves_step (agree_finalize_other κ a i v M φ listed chks s hv) T r hr
    have hE := ro_extends Point.law _ T r hr
    obtain ⟨he, hc, hp⟩ := absParts_stable a κ b hS hE
    obtain ⟨he', hc', -⟩ := absParts_congr a b hA r.2
    exact ⟨he'.symm.trans he, hc'.symm.trans hc, fun z => (targetPending_congr hA r.2 z).symm.trans (hp z)⟩
  · intro r hr hfl
    by_cases h : FinReady s i v M
    · obtain ⟨P, k, tab, ent, n, w1, nn, hl, hk, ht, he, hn, hc⟩ := h
      rw [step_finalize_eq a i v M φ listed chks s hl hk ht he hn hc, mem_lawWith_seq] at hr
      obtain ⟨y, hy, hr⟩ := hr
      have hy0 := hostR_noflag _ _ (prefF_calls (κ := κ) (s0 := s) (T := T) a s v M φ listed chks i P k tab w1) T False y hy
      rcases hyo : y.1 with _ | ⟨dig, c, tags, ch⟩
      · rw [hyo] at hr
        simp only [sufJ, lawWith_pure, PMF.mem_support_pure_iff] at hr
        subst hr; exact absurd (hy0.1 hfl) id
      · rw [hyo] at hr
        obtain ⟨hs', hE, hf⟩ := sufJ_some _ s v M i P k nn dig c tags ch y.2 r hr
        rcases hf.1 hfl with h0 | ⟨w, hw, hwp⟩
        · exact absurd (hy0.1 h0) id
        · cases hw
          have hd := prefF_dig _ a s v M φ listed chks i P k tab w1 (T, False) y hy dig c tags ch hyo
          refine ⟨hc.2.2, by rw [hs']; simp, Or.inr (Or.inl ⟨.pad dig i (P 3 0 (St.x i)), ?_, ?_⟩)⟩
          · rw [hs']
            simp only [padPoint, digOf, update_self, hl, ht, hE _ _ hd, Option.map_some]
          · obtain ⟨i', v', M', -, hi', h3, ho, hp⟩ := hwp
            exact ⟨i', v', M', hi', h3, ho, hp⟩
    · rw [step_finalize_none a i v M φ listed chks s h] at hr
      simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact hfl.elim

/-! ## The reduction's side of a finalize vote in a view of the target -/

/-- The reduction's end of a finalize vote in a view of the target: the pad once the view opened, or else a uniform
ciphertext, and at the `D`-th vote the core's answer and the pads written. -/
def sufC (v : ℕ) (M : Bytes) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (nn : Nonce St) (n : Fin St.L)
    (s : State St) (e : Extra St) :
    Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) →
      Prog (Call St) Call.Reply (Option (Vote3 St) × (State St × Extra St))
  | none => pure (none, (s, e))
  | some (dig, c, tags, check) =>
    let s' := { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) }
    match e.opened v with
    | some (z, c') => do
      let pad ← tabG (.pad dig i (P 3 0 (St.x i)))
      let share := shareOf (modq z) (coinsZ k nn c') i
      pure (some ⟨fun b => P 3 (St.x i) b, tags, check, share + pad⟩, (s', e))
    | none => do
      let ct ← sample (unif (Share St))
      let e' := { e with cts := update e.cts i (update (e.cts i) v (some ct)) }
      let vote : Vote3 St := ⟨fun b => P 3 (St.x i) b, tags, check, ct⟩
      if (finalizers s' v M).card = St.D then do
        let rep ← call (Call.core (Core.Move.answer n))
        match rep with
        | some z => do
          let _ ← each St.N fun j =>
            match e'.cts j v with
            | some cj => if j ∈ finalizers s' v M then
                call (Call.write (.pad dig j (P 3 0 (St.x j))) (cj - shareOf (modq z) (coinsZ k nn c) j))
              else pure ()
            | none => pure ()
          pure (some vote, (s', ⟨update e'.opened v (some (z, c)), fun j w => if w = v then none else e'.cts j w⟩))
        | none => pure (some vote, (s', e'))
      else pure (some vote, (s', e'))

theorem via_digest_point (k : PK) (m : Bytes) :
    (digest (hashH (St := St)) k m).via ofPoint = digest coreH k m := by
  simp only [digest, via_bind, via_pure, hashH, via_call, ofPoint, coreH]

theorem via_challengeOf_point (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (hashH (St := St)) mu w1).via ofPoint = challengeOf coreH mu w1 := by
  simp only [challengeOf, via_bind, via_pure, hashH, via_call, ofPoint, coreH]

theorem redStep_finalize_eq (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (hv : v / St.L = κ) (s : State St) (e : Extra St)
    {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} {nn : Nonce St} (hl : s.locks v = some P) (hk : s.keys κ = some k)
    (ht : s.tabs i κ = some (tab, ent)) (he : entAt ent v = some (n, w1)) (hn : s.nonces κ n = some nn)
    (hc : i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none) :
    redStep St a κ (.finalize i v M φ listed chks) (s, e) =
      (prefF a s v M φ listed chks i P k tab w1).via ofPoint >>= sufC v M i P k nn n s e := by
  simp only [redStep, ne_eq, hv, not_true_eq_false, if_false, hl, hk, ht, he, hn, hc, not_false_eq_true, and_self,
    if_true, prefF, via_bind, LawfulMonad.bind_assoc]
  simp only [hashG, via_call, ofPoint]
  refine congrArg _ (funext fun dig => congrArg _ (funext fun ok => ?_))
  split
  · simp only [via_bind, via_digest_point, via_challengeOf_point, via_each, via_call, via_pure, LawfulMonad.bind_assoc,
      LawfulMonad.pure_bind, ofPoint]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun mu => congrArg _ (funext fun cc => ?_)))
    obtain ⟨ct, c⟩ := cc
    simp only [sufC]
    rfl
  · simp [sufC]

/-! ## The reduction's end, case by case -/

theorem runC_pureF (a : Rho × Mat) {γ : Type} (x : γ) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    runC a (pure x : Prog (Call St) Call.Reply γ) TG cs TH = .pure ((x, TG), cs, TH) := by
  simp [runC, serve_pure, lawWith_pure, PMF.pure_map]

theorem runC_tabGF (a : Rho × Mat) {γ : Type} (z : GIn St) (f : z.Ans → γ) (TG : GTab St) (cs : Core.State St.S)
    (TH : HTab) :
    runC a (tabG z >>= fun pad => pure (f pad)) TG cs TH = (gRead z TG).map fun r => ((f r.1, r.2), cs, TH) := by
  simp only [runC, tabG, serve_seq, serve_call, serve_pure, lawWith_seq]
  rw [lawWith_tabHost_g a z TG cs TH]
  simp only [PMF.map_bind, PMF.bind_map, lawWith_pure, Function.comp_def, PMF.pure_map]
  rfl

theorem runC_sample (a : Rho × Mat) {γ : Type} (f : Share St → γ) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    runC a (sample (unif (Share St)) >>= fun ct => pure (f ct)) TG cs TH =
      (unif (Share St)).map fun ct => ((f ct, TG), cs, TH) := by
  simp only [runC, serve_seq, serve_sample, serve_pure, bind_map_left, lawWith_sample_seq, lawWith_pure,
    PMF.map_bind, PMF.pure_map]
  rfl

/-- One write of the reduction's table, if any. -/
def upd1 (w : Option ((z : GIn St) × z.Ans)) (TG : GTab St) : GTab St := match w with
  | some ⟨z, val⟩ => update TG z (some val)
  | none => TG
/-- The writes of a loop over the parties, in turn. -/
def writeAll : (m : ℕ) → (Fin m → Option ((z : GIn St) × z.Ans)) → GTab St → GTab St
  | 0, _, TG => TG
  | m + 1, w, TG => writeAll m (fun j => w j.succ) (upd1 (w 0) TG)
/-- The body of the loop: a write, or nothing. -/
def writeBody (w : Option ((z : GIn St) × z.Ans)) : Prog (Call St) Call.Reply Unit := match w with
  | some ⟨z, val⟩ => call (Call.write z val)
  | none => pure ()

theorem lawWith_writes (a : Rho × Mat) : ∀ (m : ℕ) (w : Fin m → Option ((z : GIn St) × z.Ans)) (TG : GTab St)
    (cs : Core.State St.S) (TH : HTab),
    lawWith (ro fun _ : Bytes => unif Out)
      (((each m fun j => writeBody (w j)).serve (tabHost St) TG).serve (Core.step St.S a) cs) TH =
      .pure (((fun _ => (), writeAll m w TG), cs), TH)
  | 0, w, TG, cs, TH => by
    simp only [each, serve_pure, lawWith_pure, writeAll]
  | m + 1, w, TG, cs, TH => by
    have hw : ∀ (u : Option ((z : GIn St) × z.Ans)) (T' : GTab St),
        (writeBody u).serve (tabHost St) T' = pure ((), upd1 u T') := fun u T' => by
      rcases u with _ | ⟨z, val⟩
      · rfl
      · simp [writeBody, serve_call, tabHost, upd1]
    have ih := lawWith_writes a m (fun j => w j.succ) (upd1 (w 0) TG) cs TH
    rw [each_succ, serve_seq, hw, LawfulMonad.pure_bind, serve_seq, serve_seq, lawWith_seq, ih]
    simp only [serve_pure, lawWith_pure, PMF.pure_bind, writeAll]

/-! ## What the prefix reads -/

theorem lookH_of {T : PTab St} {x : Bytes} {o : Out} (h : T (.h x) = some o) : lookH T x = o := by
  simp [lookH, h]

theorem ro_call_mem {z : Point St} {T : PTab St} {r : z.Ans × PTab St}
    (hr : r ∈ (lawWith (ro Point.law) (call z) T).support) : r.2 z = some r.1 ∧ Extends T r.2 := by
  rw [lawWith_call] at hr
  obtain ⟨e, hv⟩ := mem_ro Point.law hr
  refine ⟨by rw [e, update_self], fun w x hw => ?_⟩
  rw [e]
  by_cases hwz : w = z
  · subst hwz; rw [hv x hw]; simp
  · rw [update_of_ne hwz]; exact hw

theorem digest_vals (pk : PK) (m : Bytes) (T : PTab St) :
    ∀ r ∈ (lawWith (ro Point.law) (digest (hashH (St := St)) pk m) T).support,
      ∃ o1 o2, r.2 (.h pk.encode) = some o1 ∧ r.2 (.h (take 64 o1 ++ m)) = some o2 ∧ r.1 = take 64 o2 ∧ Extends T r.2 := by
  intro r hr
  simp only [digest, mem_lawWith_seq] at hr
  obtain ⟨y1, hy1, hr⟩ := hr
  obtain ⟨y2, hy2, hr⟩ := hr
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr
  subst hr
  obtain ⟨h1, e1⟩ := ro_call_mem hy1
  obtain ⟨h2, e2⟩ := ro_call_mem hy2
  exact ⟨y1.1, y2.1, e2 _ _ h1, h2, rfl, e1.trans e2⟩

theorem challengeOf_vals (mu : Bytes) (w1 : Vec 6 (ZMod 16)) (T : PTab St) :
    ∀ r ∈ (lawWith (ro Point.law) (challengeOf (hashH (St := St)) mu w1) T).support,
      ∃ o3 o4, r.2 (.h (mu ++ w1Encode w1)) = some o3 ∧ r.2 (.h (take 48 o3)) = some o4 ∧ r.1.2 = sampleInBall o4 ∧
        Extends T r.2 := by
  intro r hr
  simp only [challengeOf, mem_lawWith_seq] at hr
  obtain ⟨y1, hy1, hr⟩ := hr
  obtain ⟨y2, hy2, hr⟩ := hr
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr
  subst hr
  obtain ⟨h1, e1⟩ := ro_call_mem hy1
  obtain ⟨h2, e2⟩ := ro_call_mem hy2
  refine ⟨y1.1, y2.1, e2 _ _ h1, h2, ?_, e1.trans e2⟩
  dsimp only

theorem passes_leaves (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    Leaves (fun ok : Prop => ok → listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j))
      (passes s v M dig φ listed chks) :=
  leaves_bind_all _ fun _ => leaves_pure fun h => ⟨h.1, h.2.2⟩

/-- **What the prefix reads**: the digest, the notarization's honest voters, and the salt and the challenge at the points
that the table holds when it ends. -/
theorem prefF_vals (a : Rho × Mat) (s : State St) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F)
    (k : Key St) (tab : Dig) (w1 : Vec 6 (ZMod 16)) (T : PTab St) :
    ∀ y ∈ (lawWith (ro Point.law) (prefF a s v M φ listed chks i P k tab w1) T).support, ∀ dig c tags ch,
      y.1 = some (dig, c, tags, ch) → Extends T y.2 ∧ y.2 (.g (.digest (List.ofFn tab ++ M))) = some dig ∧
        (listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j)) ∧
        ∃ salt o1 o2 o3 o4, y.2 (.g (.salt dig φ)) = some salt ∧ y.2 (.h (PK.of a k.t).encode) = some o1 ∧
          y.2 (.h (take 64 o1 ++ Core.formatted salt (St.body M))) = some o2 ∧ y.2 (.h (take 64 o2 ++ w1Encode w1)) = some o3 ∧
          y.2 (.h (take 48 o3)) = some o4 ∧ c = sampleInBall o4 := by
  intro y hy dig c tags ch hd
  simp only [prefF] at hy
  rw [mem_lawWith_seq] at hy; obtain ⟨y0, hy0, hy⟩ := hy
  obtain ⟨h0, e0⟩ := ro_call_mem hy0
  rw [mem_lawWith_seq] at hy; obtain ⟨y1, hy1, hy⟩ := hy
  have hp := lawWith_leaves (passes_leaves s v M y0.1 φ listed chks) y0.2 y1 hy1
  have e1 := ro_extends Point.law _ y0.2 y1 hy1
  split at hy
  · rename_i hok
    rw [mem_lawWith_seq] at hy; obtain ⟨y2, hy2, hy⟩ := hy
    obtain ⟨h2, e2⟩ := ro_call_mem hy2
    rw [mem_lawWith_seq] at hy; obtain ⟨y3, hy3, hy⟩ := hy
    obtain ⟨o1, o2, h31, h32, h3, e3⟩ := digest_vals _ _ _ y3 hy3
    rw [mem_lawWith_seq] at hy; obtain ⟨y4, hy4, hy⟩ := hy
    obtain ⟨o3, o4, h41, h42, h4, e4⟩ := challengeOf_vals _ _ _ y4 hy4
    rw [mem_lawWith_seq] at hy; obtain ⟨y5, hy5, hy⟩ := hy
    have e5 := ro_extends Point.law _ _ y5 hy5
    rw [mem_lawWith_seq] at hy; obtain ⟨y6, hy6, hy⟩ := hy
    obtain ⟨-, e6⟩ := ro_call_mem hy6
    rw [lawWith_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
    have eT := e3.trans (e4.trans (e5.trans e6))
    refine ⟨e0.trans (e1.trans (e2.trans eT)), (e1.trans (e2.trans eT)) _ _ h0, hp hok, y2.1, o1, o2, o3, o4,
      eT _ _ h2, (e4.trans (e5.trans e6)) _ _ h31, (e4.trans (e5.trans e6)) _ _ h32, ?_, (e5.trans e6) _ _ h42, h4⟩
    rw [← h3]; exact (e5.trans e6) _ _ h41
  · rw [lawWith_pure, PMF.mem_support_pure_iff] at hy
    subst hy; cases hd

/-! ## The binding that a finalize vote meets -/

/-- A notarization that passes has `D` honest notarize votes on its digest. -/
theorem passes_full (hV : St.Valid) {s : State St} {v : ℕ} {M : Bytes} {dig : Dig} {listed : Finset (Fin St.N)}
    {chks : Fin St.N → Fin 32 → Fin 256}
    (h : listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j)) :
    St.D ≤ (notarizers s v dig).card := by
  have hsub : listed.filter (fun j => j ∉ St.C) ⊆ notarizers s v dig := fun j hj => by
    simp only [mem_filter] at hj
    exact mem_notarizers.2 ⟨hj.2, M, chks j, h.2 j hj.1 hj.2⟩
  have hC : (listed.filter (fun j => j ∈ St.C)).card ≤ St.f := by
    rw [← hV.2.1]; exact card_le_card fun j hj => (mem_filter.1 hj).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := listed) (fun j => j ∈ St.C)
  have := card_le_card hsub
  simp only [Setting.D, Setting.T] at *
  omega

/-- **The binding of a finalized view.** If the notarization passes and no honest notarize vote in the view gave its
digest to another block or table, and the polynomial is the key, the view's binding is the block, the finalizer's table
entry, and the salt and challenge that the prefix read. -/
theorem fin_binding (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) {s : State St} {T : PTab St} (hS : Settled a κ s T)
    (hMult : ∀ j v' M' dig' c', j ∉ St.C → s.v1 j v' = some (M', dig', c') → T (.g (.mult dig')) ≠ none)
    {i : Fin St.N} {v : ℕ} {M : Bytes} {φ : Fin (St.f + 1) → St.F} {listed : Finset (Fin St.N)}
    {chks : Fin St.N → Fin 32 → Fin 256} (hv : v / St.L = κ) {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {n : Fin St.L} {w1 : Vec 6 (ZMod 16)}
    (hl : s.locks v = some P) (hk : s.keys (v / St.L) = some k) (ht : s.tabs i (v / St.L) = some (tab, ent))
    (he : entAt ent v = some (n, w1))
    {y : Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) × PTab St}
    (hy : y ∈ (lawWith (ro Point.law) (prefF a s v M φ listed chks i P k tab w1) T).support)
    {dig : Dig} {c : Fin 256 → ℤ} {tags : Fin St.N → St.Tag} {ch : Fin 24 → Fin 256} (hd : y.1 = some (dig, c, tags, ch))
    (h3a : ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L))
    (h3c : ∀ φ', keyOf s y.2 v dig = some φ' → φ' = φ) :
    ∃ salt mu, bindingOf a s T v = some (n, ⟨St.body M, w1, salt, mu, c⟩) := by
  obtain ⟨hE, hdig, hpass, salt, o1, o2, o3, o4, hs, h1, h2, h3, h4, hc⟩ := prefF_vals a s v M φ listed chks i P k tab w1 T y hy
    dig c tags ch hd
  have hfull := passes_full hV hpass
  -- an honest listed voter witnesses a full digest
  have hex : ∃ j, j ∉ St.C ∧ ∃ c', s.v1 j v = some (M, dig, c') := by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (D_pos hV) hfull)
    obtain ⟨hjC, M', c', hj1⟩ := mem_notarizers.1 hj
    exact ⟨j, hjC, c', by rw [hj1, (h3a j M' c' hjC hj1).1]⟩
  obtain ⟨j0, hj0C, c0, hj0⟩ := hex
  obtain ⟨t, ht'⟩ := Option.isSome_iff_exists.1 (fullOf_of (s := s) (v := v) (M, dig, j0) hj0C ⟨c0, hj0⟩ hfull)
  obtain ⟨htC, ⟨ct, htv⟩, htfull⟩ := fullOf_spec ht'
  have hdt : t.2.1 = dig := full_unique hV s v htfull hfull
  obtain ⟨hMt, htab⟩ := h3a t.2.2 t.1 ct htC (by rw [htv, hdt])
  -- the binding, read at the end of the prefix
  rw [← (hS y.2 hE).1 v hv, bindingOf_eq, ht']
  obtain ⟨M1, d1, i1⟩ := t
  simp only at hdt hMt htab htv htC
  subst hdt hMt
  have hent : entOf s i1 v = some (n, w1) := by simp only [entOf, htab, ht, Option.bind_some, he]
  have hmult : ∃ α, y.2 (.g (.mult d1)) = some α := by
    have := hMult i1 v M1 d1 ct htC htv
    obtain ⟨α, hα⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨α, hE _ _ hα⟩
  obtain ⟨α, hα⟩ := hmult
  have hkey : keyOf s y.2 v d1 = some (keyPoly (firstLock P α)) := by simp only [keyOf, hl, hα]
  have hφ := h3c _ hkey
  refine ⟨salt, take 64 o2, ?_⟩
  simp only [bindingVia, hent, hk, hkey, hφ, hs, Option.map_some, lookH_of h1, lookH_of h2, lookH_of h3, lookH_of h4, hc]

/-! ## A finalize vote recorded -/

/-- The state with honest party `i`'s finalize vote on `M` in view `v` recorded. -/
def addV3f (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : State St :=
  { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) }

theorem bindingOf_addV3 (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (T : PTab St) (w : ℕ) :
    bindingOf a (addV3f i v M s) T w = bindingOf a s T w := rfl

theorem slotView_addV3 (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (T : PTab St) (m : ℕ) :
    slotView a κ (addV3f i v M s) T m = slotView a κ s T m := rfl

theorem eraseK_addV3 (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) :
    eraseK κ (addV3f i v M s) = addV3f i v M (eraseK κ s) := rfl

theorem v3_addV3f (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (j : Fin St.N) (w : ℕ) :
    (addV3f i v M s).v3 j w = if j = i ∧ w = v then some M else s.v3 j w := by
  simp only [addV3f]
  by_cases hj : j = i
  · subst hj; by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  · simp [hj]

theorem mem_finalizers {s : State St} {w : ℕ} {M' : Bytes} {j : Fin St.N} :
    j ∈ finalizers s w M' ↔ j ∉ St.C ∧ s.v3 j w = some M' := by simp [finalizers]

theorem finalizers_addV3 (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    (w : ℕ) (M' : Bytes) :
    finalizers (addV3f i v M s) w M' = if w = v ∧ M' = M then insert i (finalizers s w M') else finalizers s w M' := by
  ext j
  rw [mem_finalizers, v3_addV3f]
  by_cases hw : w = v ∧ M' = M
  · rw [if_pos hw, mem_insert, mem_finalizers]
    obtain ⟨rfl, rfl⟩ := hw
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  · rw [if_neg hw, mem_finalizers]
    by_cases hj : j = i ∧ w = v
    · rw [if_pos hj]
      obtain ⟨rfl, rfl⟩ := hj
      constructor
      · rintro ⟨-, h⟩; exact absurd ⟨rfl, (Option.some.inj h).symm⟩ hw
      · rintro ⟨-, h⟩; rw [h0] at h; cases h
    · rw [if_neg hj]

theorem opened_addV3 {i : Fin St.N} {v : ℕ} {M : Bytes} {s : State St} (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    {w : ℕ} {M' : Bytes} (h : Opened s w M') : Opened (addV3f i v M s) w M' := by
  simp only [Opened, finalizers_addV3 i v M s hi h0]
  split_ifs
  · exact h.trans (card_le_card (subset_insert _ _))
  · exact h

theorem opened_addV3_ne {i : Fin St.N} {v : ℕ} {M : Bytes} {s : State St} (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    {w : ℕ} {M' : Bytes} (hne : ¬ (w = v ∧ M' = M)) : Opened (addV3f i v M s) w M' ↔ Opened s w M' := by
  simp only [Opened, finalizers_addV3 i v M s hi h0, if_neg hne]

/-! ## Points that the prefix leaves alone -/

theorem ro_untouched {β : Type} (w : Point St) (p : O St β) (hp : p.Calls (fun z => decide (z = w)) 0) (T : PTab St) :
    ∀ r ∈ (lawWith (ro Point.law) p T).support, r.2 w = T w := by
  intro r hr
  obtain ⟨m, -, hm⟩ := lawWith_inv_calls (h := ro Point.law) (o := fun z => decide (z = w)) (α := β)
    (Inv := fun m (T' : PTab St) => m = 0 ∧ T' w = T w) (fun z T' m hz hT y hy => by
      obtain ⟨rfl, hT⟩ := hT
      have hzw : z ≠ w := by simpa using hz
      refine ⟨by simp [hzw], ?_⟩
      obtain ⟨e, -⟩ := mem_ro Point.law hy
      rw [e, update_of_ne (Ne.symm hzw)]; exact hT) (Prog.Calls.law hp) ⟨rfl, rfl⟩ r hr
  exact hm

theorem prefF_pad_calls (a : Rho × Mat) (s : State St) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F)
    (k : Key St) (tab : Dig) (w1 : Vec 6 (ZMod 16)) (dig : Dig) (i' : Fin St.N) (e : St.F) :
    (prefF a s v M φ listed chks i P k tab w1).Calls (fun z => decide (z = .g (.pad dig i' e))) 0 := by
  have hG : ∀ {w : GIn St}, (∀ d j x, w ≠ .pad d j x) →
      (hashG w : O St w.Ans).Calls (fun z => decide (z = .g (.pad dig i' e))) 0 := fun hw =>
    Prog.Calls.call_zero (by simp; intro h; cases h; exact hw _ _ _ rfl) 0
  have hH : ∀ x, (hashH x : O St Out).Calls (fun z => decide (z = .g (.pad dig i' e))) 0 := fun x =>
    Prog.Calls.call_zero (by simp) 0
  simp only [prefF]
  refine calls_bind0 (hG (by simp)) fun d => calls_bind0 ?_ fun ok => ?_
  · simp only [passes]
    refine calls_bind0 ?_ fun _ => Prog.Calls.pure _ _
    simpa using Prog.Calls.each (a := 0) fun j => calls_bind0 (hG (by simp)) fun _ => Prog.Calls.pure _ _
  refine Prog.Calls.ite ?_ (Prog.Calls.pure _ _)
  refine calls_bind0 (hG (by simp)) fun salt => calls_bind0 ?_ fun mu => calls_bind0 ?_ fun cc =>
    calls_bind0 ?_ fun tags => calls_bind0 (hG (by simp)) fun _ => Prog.Calls.pure _ _
  · simpa using Prog.Calls.digest hH _ _
  · simpa using Prog.Calls.challengeOf hH _ _
  · have := Prog.Calls.each (o := fun z => decide (z = (Point.g (.pad dig i' e) : Point St))) (a := 0)
      (f := fun j => (hashG (.tag d true i j (P 3 (St.x j) (St.x i))) : O St St.Tag)) fun j => hG (by simp)
    simpa using this

/-! ## The notes after a finalize vote in a view that had opened -/

@[simp] theorem addV3_keys (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : (addV3f i v M s).keys = s.keys := rfl
@[simp] theorem addV3_nonces (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : (addV3f i v M s).nonces = s.nonces := rfl
@[simp] theorem addV3_tabs (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : (addV3f i v M s).tabs = s.tabs := rfl
@[simp] theorem addV3_locks (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : (addV3f i v M s).locks = s.locks := rfl
@[simp] theorem addV3_v1 (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) : (addV3f i v M s).v1 = s.v1 := rfl

theorem padOf_addV3_ne {i : Fin St.N} {v : ℕ} {M : Bytes} {s : State St} {T : PTab St} {j : Fin St.N} {w : ℕ}
    (h : ¬ (j = i ∧ w = v)) : padOf (addV3f i v M s) T j w = padOf s T j w := by
  simp only [padOf, v3_addV3f, if_neg h]; rfl

theorem padPoint_addV3_ne {i : Fin St.N} {v : ℕ} {M : Bytes} {s : State St} {T : PTab St} {j : Fin St.N} {w : ℕ}
    (h : ¬ (j = i ∧ w = v)) : padPoint (addV3f i v M s) T j w = padPoint s T j w := by
  simp only [padPoint, v3_addV3f, if_neg h]; rfl

/-- **A vote in a view that had opened leaves the notes as they were.** -/
theorem parts_addV3_opened (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T : PTab St} {i : Fin St.N} {v : ℕ}
    {M : Bytes} (hi : i ∉ St.C) (h0 : s.v3 i v = none) (hop : Opened s v M) {n : Fin St.L} {bd : Core.Binding}
    (hbind : bindingOf a s T v = some (n, bd)) (hmsg : St.block (v / St.L) bd.msg = M) :
    extraOf St a κ b (addV3f i v M s) T = extraOf St a κ b s T ∧ coreOf St a κ b (addV3f i v M s) T = coreOf St a κ b s T ∧
      ∀ z, TargetPending St κ (addV3f i v M s) T z ↔ TargetPending St κ s T z := by
  -- Opened moves only at view v on M, where it already held
  have hO : ∀ w M', Opened (addV3f i v M s) w M' ↔ Opened s w M' := fun w M' => by
    by_cases hw : w = v ∧ M' = M
    · obtain ⟨rfl, rfl⟩ := hw; exact ⟨fun _ => hop, opened_addV3 hi h0⟩
    · exact opened_addV3_ne hi h0 hw
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp only [extraOf, bindingOf_addV3]
    congr 1
    · funext w; split_ifs <;> simp only [hO, addV3_keys, addV3_nonces]
    · funext j w
      split_ifs with hjw
      · by_cases hiv : j = i ∧ w = v
        · obtain ⟨rfl, rfl⟩ := hiv
          have hop' := opened_addV3 (M := M) hi h0 hop
          simp only [v3_addV3f, and_self, if_true, h0, addV3_keys, addV3_nonces]
          split <;> try rfl
          split <;> try rfl
          rename_i M1 _ _ _ _ _ _ e1 _ _ _ _ _ _
          simp only [Option.some.injEq] at e1
          subst e1
          rw [if_pos hop']
        · simp only [v3_addV3f, if_neg hiv, padOf_addV3_ne hiv, hO, addV3_keys, addV3_nonces]
      · rfl
  · simp only [coreOf, slotView_addV3, hO, addV3_keys, addV3_nonces]
  · simp only [TargetPending]
    constructor
    · rintro ⟨j, w, M', hw, hj, h3, ho, hp⟩
      by_cases hiv : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := hiv
        simp only [v3_addV3f, and_self, if_true, Option.some.injEq] at h3
        subst h3; exact absurd (opened_addV3 hi h0 hop) ho
      · rw [v3_addV3f, if_neg hiv] at h3
        exact ⟨j, w, M', hw, hj, h3, fun h => ho ((hO w M').2 h), (padPoint_addV3_ne hiv) ▸ hp⟩
    · rintro ⟨j, w, M', hw, hj, h3, ho, hp⟩
      have hiv : ¬ (j = i ∧ w = v) := by rintro ⟨rfl, rfl⟩; rw [h0] at h3; cases h3
      refine ⟨j, w, M', hw, hj, by rw [v3_addV3f, if_neg hiv]; exact h3, fun h => ho ((hO w M').1 h), ?_⟩
      rw [padPoint_addV3_ne hiv]; exact hp

/-- **A vote in a view that stays closed adds its ciphertext to the notes and its pad to the pending points.** -/
theorem parts_addV3_closed (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T : PTab St} {i : Fin St.N} {v : ℕ}
    {M : Bytes} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none) (hop : ¬ Opened s v M)
    (hop' : ¬ Opened (addV3f i v M s) v M) {n : Fin St.L} {bd : Core.Binding} (hbind : bindingOf a s T v = some (n, bd))
    {k : Key St} {nn : Nonce St} (hk : s.keys κ = some k) (hn : s.nonces κ n = some nn) {p : Share St}
    (hp : padOf (addV3f i v M s) T i v = some p) :
    extraOf St a κ b (addV3f i v M s) T = ⟨(extraOf St a κ b s T).opened,
      update (extraOf St a κ b s T).cts i (update ((extraOf St a κ b s T).cts i) v (some (shareAt St b k nn bd.c i + p)))⟩ ∧
    coreOf St a κ b (addV3f i v M s) T = coreOf St a κ b s T ∧
    ∀ z, TargetPending St κ (addV3f i v M s) T z ↔ TargetPending St κ s T z ∨ padPoint (addV3f i v M s) T i v = some z := by
  have hO : ∀ w M', Opened (addV3f i v M s) w M' ↔ Opened s w M' := fun w M' => by
    by_cases hw : w = v ∧ M' = M
    · obtain ⟨rfl, rfl⟩ := hw; exact ⟨fun h => absurd h hop', fun h => absurd h hop⟩
    · exact opened_addV3_ne hi h0 hw
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp only [extraOf, bindingOf_addV3]
    congr 1
    · funext w; split_ifs <;> simp only [hO, addV3_keys, addV3_nonces]
    · funext j w
      by_cases hiv : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := hiv
        simp only [update_self, hv, hi, not_false_eq_true, and_self, if_true, v3_addV3f, hbind, hp, addV3_keys, hk,
          addV3_nonces, hn, hop', if_false]
      · have hupd : update (fun j' w' => if w' / St.L = κ ∧ j' ∉ St.C then
            (match s.v3 j' w', bindingOf a s T w', padOf s T j' w', s.keys κ with
            | some M, some (n, bd), some pad, some k => match s.nonces κ n with
              | some nn => if Opened s w' M then none else some (shareAt St b k nn bd.c j' + pad)
              | none => none
            | _, _, _, _ => none) else none) i (update (fun w' => if w' / St.L = κ ∧ i ∉ St.C then
            (match s.v3 i w', bindingOf a s T w', padOf s T i w', s.keys κ with
            | some M, some (n, bd), some pad, some k => match s.nonces κ n with
              | some nn => if Opened s w' M then none else some (shareAt St b k nn bd.c i + pad)
              | none => none
            | _, _, _, _ => none) else none) v (some (shareAt St b k nn bd.c i + p))) j w = _ := rfl
        by_cases hj : j = i
        · subst hj
          have hw : w ≠ v := fun e => hiv ⟨rfl, e⟩
          simp only [update_self, update_of_ne hw]
          split_ifs <;> simp only [v3_addV3f, true_and, hw, if_false, padOf_addV3_ne hiv, hO, addV3_keys, addV3_nonces]
        · simp only [update_of_ne hj]
          split_ifs <;> simp only [v3_addV3f, if_neg hiv, padOf_addV3_ne hiv, hO, addV3_keys, addV3_nonces]
  · simp only [coreOf, slotView_addV3, hO, addV3_keys, addV3_nonces]
  · simp only [TargetPending]
    constructor
    · rintro ⟨j, w, M', hw, hj, h3, ho, hpp⟩
      by_cases hiv : j = i ∧ w = v
      · obtain ⟨rfl, rfl⟩ := hiv; exact Or.inr hpp
      · rw [v3_addV3f, if_neg hiv] at h3
        exact Or.inl ⟨j, w, M', hw, hj, h3, fun h => ho ((hO w M').2 h), (padPoint_addV3_ne hiv) ▸ hpp⟩
    · rintro (⟨j, w, M', hw, hj, h3, ho, hpp⟩ | hpp)
      · have hiv : ¬ (j = i ∧ w = v) := by rintro ⟨rfl, rfl⟩; rw [h0] at h3; cases h3
        refine ⟨j, w, M', hw, hj, by rw [v3_addV3f, if_neg hiv]; exact h3, fun h => ho ((hO w M').1 h), ?_⟩
        rw [padPoint_addV3_ne hiv]; exact hpp
      · exact ⟨i, v, M, hv, hi, by simp [v3_addV3f], hop', hpp⟩

/-- The game's end of a finalize vote, under random oracles. -/
theorem sufJ_ro (s : State St) (v : ℕ) (M : Bytes) (i : Fin St.N) (P : Fin 4 → St.F → St.F → St.F) (k : Key St)
    (nn : Nonce St) (dig : Dig) (c : Fin 256 → ℤ) (tags : Fin St.N → St.Tag) (ch : Fin 24 → Fin 256) (T1 : PTab St) :
    lawWith (ro Point.law) (sufJ s v M i P k nn (some (dig, c, tags, ch))) T1 =
      (ro Point.law (.g (.pad dig i (P 3 0 (St.x i)))) T1).map fun r =>
        ((some ⟨fun b => P 3 (St.x i) b, tags, ch,
          rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i)) + r.1⟩,
          addV3f i v M s), r.2) := by
  simp only [sufJ, hashG, lawWith_call_seq, lawWith_pure]
  rw [PMF.map]
  rfl

/-- The digest of the finalizer's block under its table, in any state with the vote recorded. -/
theorem digOf_addV3 {s : State St} {T : PTab St} {i : Fin St.N} {v : ℕ} {M : Bytes} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (ht : s.tabs i (v / St.L) = some (tab, ent)) :
    digOf (addV3f i v M s) T i v M = T (.g (.digest (List.ofFn tab ++ M))) := by
  simp [digOf, ht]

theorem absR_after_opened (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T2 : PTab St} (hS : Settled a κ s T)
    (hE : Extends T T2) {i : Fin St.N} {v : ℕ} {M : Bytes} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    (hop : Opened s v M) {n : Fin St.L} {bd : Core.Binding} (hbind : bindingOf a s T v = some (n, bd)) (hmsg : St.block (v / St.L) bd.msg = M)
    (fl : Prop) :
    absR St a κ b (addV3f i v M s, T2, fl) = ((((addV3f i v M (eraseK κ s), extraOf St a κ b s T),
      fun z => if TargetPending St κ s T z then none else T2 (.g z)), coreOf St a κ b s T), fun x => T2 (.h x)) := by
  have hb2 : bindingOf a s T2 v = some (n, bd) := ((hS T2 hE).1 v hv).trans hbind
  obtain ⟨he, hc, hp⟩ := parts_addV3_opened a κ b hi h0 hop hb2 hmsg
  obtain ⟨he', hc', hp'⟩ := absParts_stable a κ b hS hE
  simp only [absR, eraseK_addV3, he, hc, he', hc']
  congr 3
  funext z
  simp only [gtabOf]
  rw [propext ((hp z).trans (hp' z))]

theorem absR_after_closed (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T2 : PTab St} (hS : Settled a κ s T)
    (hE : Extends T T2) {i : Fin St.N} {v : ℕ} {M : Bytes} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    (hop : ¬ Opened s v M) (hop' : ¬ Opened (addV3f i v M s) v M) {n : Fin St.L} {bd : Core.Binding}
    (hbind : bindingOf a s T v = some (n, bd)) {k : Key St} {nn : Nonce St} (hk : s.keys κ = some k)
    (hn : s.nonces κ n = some nn) {p : Share St} (hp : padOf (addV3f i v M s) T2 i v = some p) {w : GIn St}
    (hw : padPoint (addV3f i v M s) T2 i v = some w) (fl : Prop) :
    absR St a κ b (addV3f i v M s, T2, fl) = ((((addV3f i v M (eraseK κ s),
      ⟨(extraOf St a κ b s T).opened, update (extraOf St a κ b s T).cts i
        (update ((extraOf St a κ b s T).cts i) v (some (shareAt St b k nn bd.c i + p)))⟩),
      fun z => if TargetPending St κ s T z ∨ z = w then none else T2 (.g z)), coreOf St a κ b s T), fun x => T2 (.h x)) := by
  have hb2 : bindingOf a s T2 v = some (n, bd) := ((hS T2 hE).1 v hv).trans hbind
  obtain ⟨he, hc, hpp⟩ := parts_addV3_closed a κ b hv hi h0 hop hop' hb2 hk hn hp
  obtain ⟨he', hc', hp'⟩ := absParts_stable a κ b hS hE
  simp only [absR, eraseK_addV3, he, hc, he', hc']
  congr 3
  funext z
  simp only [gtabOf]
  rw [propext ((hpp z).trans (or_congr (hp' z) Iff.rfl)), hw]
  by_cases hz : z = w
  · subst hz; simp
  · have hne : ¬ (some w = some z) := fun e => hz (Option.some.inj e).symm
    simp only [hne, hz, or_false]

theorem runC_answer (a : Rho × Mat) {γ : Type} (n : ℕ) (body : Option (Vec 5 ℤ) → Prog (Call St) Call.Reply γ)
    (TG : GTab St) (cs : Core.State St.S) (TH : HTab) {e0 : Core.Slot} {bd0 : Core.Binding} (hs : cs.slots n = some e0)
    (hb : e0.bound = some bd0) (hsh : cs.shownTo n) :
    runC a (call (Call.core (Core.Move.answer n)) >>= body) TG cs TH =
      runC a (body (some (rot e0.g e0.y.1 + scale bd0.c (rot cs.r cs.s.1)))) TG
        { cs with slots := update cs.slots n (some { e0 with answered := true }) } TH := by
  simp only [runC, serve_seq, serve_call, tabHost, bind_map_left]
  simp only [Core.step, hs, hb, if_pos hsh, LawfulMonad.pure_bind]

theorem runC_writes (a : Rho × Mat) {γ : Type} (w : Fin St.N → Option ((z : GIn St) × z.Ans)) (x : γ) (TG : GTab St)
    (cs : Core.State St.S) (TH : HTab) :
    runC a ((each St.N fun j => writeBody (w j)) >>= fun _ => pure x) TG cs TH = .pure ((x, writeAll St.N w TG), cs, TH) := by
  simp only [runC, serve_seq, lawWith_seq, lawWith_writes, PMF.pure_bind, serve_pure, lawWith_pure, PMF.pure_map]

/-- **The vote that opens a view: the response in the notes, the view's ciphertexts gone, the slot answered.** -/
theorem parts_addV3_open (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T : PTab St} {i : Fin St.N} {v : ℕ}
    {M : Bytes} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none) (hop' : Opened (addV3f i v M s) v M)
    {n : Fin St.L} {bd : Core.Binding} (hbind : bindingOf a s T v = some (n, bd)) (hmsg : St.block (v / St.L) bd.msg = M)
    {k : Key St} {nn : Nonce St} (hk : s.keys κ = some k) (hn : s.nonces κ n = some nn)
    (hall : ∀ j M', j ∉ St.C → s.v3 j v = some M' → M' = M)
    (hslot : slotView a κ s T n = some (v, bd)) (hslotne : ∀ (m : ℕ) p, slotView a κ s T m = some p → p.1 = v → m = n) :
    extraOf St a κ b (addV3f i v M s) T = ⟨update (extraOf St a κ b s T).opened v
        (some (rot nn.g nn.y.1 + scale bd.c (rot k.r b.1), bd.c)),
      fun j w => if w = v then none else (extraOf St a κ b s T).cts j w⟩ ∧
    coreOf St a κ b (addV3f i v M s) T = ⟨(coreOf St a κ b s T).s, (coreOf St a κ b s T).t, (coreOf St a κ b s T).r,
      update (coreOf St a κ b s T).slots n (((coreOf St a κ b s T).slots n).map fun sl =>
        ⟨sl.y, sl.g, sl.bound, true⟩)⟩ ∧
    ∀ z, TargetPending St κ (addV3f i v M s) T z ↔ ∃ j w M', w / St.L = κ ∧ w ≠ v ∧ j ∉ St.C ∧ s.v3 j w = some M' ∧
      ¬ Opened s w M' ∧ padPoint s T j w = some z := by
  have hO : ∀ w M', w ≠ v → (Opened (addV3f i v M s) w M' ↔ Opened s w M') := fun w M' hw =>
    opened_addV3_ne hi h0 (fun h => hw h.1)
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp only [extraOf, bindingOf_addV3, addV3_keys, addV3_nonces]
    congr 1
    · funext w
      by_cases hw : w = v
      · subst hw; simp only [update_self, hv, if_true, hbind, hk, hn, show St.block κ bd.msg = M from hv ▸ hmsg, hop']
      · rw [update_of_ne hw]; split_ifs <;> simp only [hO w _ hw]
    · funext j w
      by_cases hw : w = v
      · subst hw
        simp only [if_true]
        split_ifs with hjw
        · have h3 : ∀ M', (addV3f i w M s).v3 j w = some M' → Opened (addV3f i w M s) w M' := fun M' h => by
            rw [v3_addV3f] at h
            split_ifs at h with hji
            · cases h; exact hop'
            · rw [hall j M' hjw.2 h]; exact hop'
          rcases h3' : (addV3f i w M s).v3 j w with _ | M'
          · rfl
          · split <;> try rfl
            split <;> try rfl
            rename_i M2 _ _ _ _ _ _ e1 _ _ _ _ _ _
            simp only [Option.some.injEq] at e1
            subst e1
            rw [if_pos (h3 _ h3')]
        · rfl
      · simp only [if_neg hw]
        split_ifs with hjw
        · have hiv : ¬ (j = i ∧ w = v) := fun h => hw h.2
          simp only [v3_addV3f, if_neg hiv, padOf_addV3_ne hiv, hO w _ hw]
        · rfl
  · simp only [coreOf, slotView_addV3, addV3_keys, addV3_nonces]
    congr 1
    funext m
    by_cases hm : m = (n : ℕ)
    · subst hm
      simp only [update_self, hslot]
      split_ifs
      · simp only [Option.map_map, Function.comp_def]
        have hd : decide (∃ p, (some (v, bd) : Option (ℕ × Core.Binding)) = some p ∧
            Opened (addV3f i v M s) p.1 (St.block (p.1 / St.L) p.2.msg)) = true := decide_eq_true ⟨(v, bd), rfl, by rw [hmsg]; exact hop'⟩
        simp only [hd]
      · rfl
    · rw [update_of_ne hm]
      split_ifs
      · have hd : (∃ p, slotView a κ s T m = some p ∧ Opened (addV3f i v M s) p.1 (St.block (p.1 / St.L) p.2.msg)) ↔
            (∃ p, slotView a κ s T m = some p ∧ Opened s p.1 (St.block (p.1 / St.L) p.2.msg)) := by
          constructor
          · rintro ⟨p, hp, ho⟩
            exact ⟨p, hp, (hO p.1 _ (fun e => hm (hslotne m p hp e))).1 ho⟩
          · rintro ⟨p, hp, ho⟩
            exact ⟨p, hp, (hO p.1 _ (fun e => hm (hslotne m p hp e))).2 ho⟩
        simp only [hd]
      · rfl
  · simp only [TargetPending]
    constructor
    · rintro ⟨j, w, M', hw, hj, h3, ho, hp⟩
      by_cases hwv : w = v
      · subst hwv
        exfalso; apply ho
        rw [v3_addV3f] at h3
        split_ifs at h3 with hji
        · cases h3; exact hop'
        · rw [hall j M' hj h3]; exact hop'
      · have hiv : ¬ (j = i ∧ w = v) := fun h => hwv h.2
        rw [v3_addV3f, if_neg hiv] at h3
        exact ⟨j, w, M', hw, hwv, hj, h3, fun h => ho ((hO w M' hwv).2 h), (padPoint_addV3_ne hiv) ▸ hp⟩
    · rintro ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩
      have hiv : ¬ (j = i ∧ w = v) := fun h => hwv h.2
      refine ⟨j, w, M', hw, hj, by rw [v3_addV3f, if_neg hiv]; exact h3, fun h => ho ((hO w M' hwv).1 h), ?_⟩
      rw [padPoint_addV3_ne hiv]; exact hp

/-- **What the writes leave**: a table that agrees with the old one off the written points and holds the written values. -/
theorem writeAll_spec : ∀ (m : ℕ) (w : Fin m → Option ((z : GIn St) × z.Ans)) (TG G : GTab St),
    (∀ z, (∀ j p, w j = some p → p.1 ≠ z) → G z = TG z) → (∀ j p, w j = some p → G p.1 = some p.2) →
    writeAll m w TG = G
  | 0, w, TG, G, hoff, _ => by
    funext z; exact (hoff z fun j => j.elim0).symm
  | m + 1, w, TG, G, hoff, hon => by
    simp only [writeAll]
    refine writeAll_spec m (fun j => w j.succ) (upd1 (w 0) TG) G (fun z hz => ?_) (fun j p h => hon j.succ p h)
    rcases h0 : w 0 with _ | ⟨z0, val⟩
    · simp only [upd1]
      refine hoff z fun j p hp => ?_
      refine Fin.cases (fun hp => by rw [h0] at hp; cases hp) (fun j' hp => hz j' p hp) j hp
    · simp only [upd1]
      by_cases hzz : z = z0
      · subst hzz; rw [update_self]; exact hon 0 _ h0
      · rw [update_of_ne hzz]
        refine hoff z fun j p hp => ?_
        refine Fin.cases (fun hp => ?_) (fun j' hp => hz j' p hp) j hp
        rw [h0] at hp; cases hp; exact fun e => hzz e.symm

theorem runC_sample_bind (a : Rho × Mat) {γ : Type} (f : Share St → Prog (Call St) Call.Reply γ) (TG : GTab St)
    (cs : Core.State St.S) (TH : HTab) :
    runC a (sample (unif (Share St)) >>= f) TG cs TH = (unif (Share St)).bind fun ct => runC a (f ct) TG cs TH := by
  simp only [runC, serve_seq, serve_sample, serve_map, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
    lawWith_sample_seq, PMF.map_bind]

/-- The view that takes a slot, when the bindings of two views take two slots. -/
theorem slotView_of {a : Rho × Mat} {κ : ℕ} {s : State St} {T : PTab St}
    (hone : ∀ v₁ v₂ (n' : Fin St.L) bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T v₁ = some (n', bd₁) →
      bindingOf a s T v₂ = some (n', bd₂) → v₁ = v₂)
    {v : ℕ} (hv : v / St.L = κ) {n : Fin St.L} {bd : Core.Binding} (hbind : bindingOf a s T v = some (n, bd)) :
    slotView a κ s T n = some (v, bd) ∧ ∀ (m : ℕ) p, slotView a κ s T m = some p → p.1 = v → m = n := by
  refine ⟨?_, fun m p hp hpv => ?_⟩
  · have hx : ∃ p : ℕ × Core.Binding, p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s T p.1 = some (m, p.2) :=
      ⟨(v, bd), hv, n, rfl, hbind⟩
    simp only [slotView, dif_pos hx]
    obtain ⟨h1, m, hm, h2⟩ := Classical.choose_spec hx
    have hmn : m = n := Fin.ext hm
    subst hmn
    have e1 := hone _ v m _ bd h1 hv h2 hbind
    have e2 : (Classical.choose hx).2 = bd := by rw [e1, hbind] at h2; cases h2; rfl
    exact congrArg some (Prod.ext e1 e2)
  · simp only [slotView] at hp
    split_ifs at hp with hx
    have e := Option.some.inj hp
    obtain ⟨h1, m', hm', h2⟩ := Classical.choose_spec hx
    rw [e] at h1 h2
    rw [hpv, hbind] at h2
    cases h2
    exact hm'.symm

theorem serve_each_upd : ∀ (m : ℕ) (body : Fin m → Prog (Call St) Call.Reply Unit)
    (w : Fin m → Option ((z : GIn St) × z.Ans)),
    (∀ j TG, (body j).serve (tabHost St) TG = pure ((), upd1 (w j) TG)) →
    ∀ TG, (each m body).serve (tabHost St) TG = pure ((fun _ => ()), writeAll m w TG)
  | 0, body, w, _, TG => by simp only [each, serve_pure, writeAll]
  | m + 1, body, w, hb, TG => by
    rw [each_succ, serve_seq, hb, LawfulMonad.pure_bind, serve_seq,
      serve_each_upd m (fun j => body j.succ) (fun j => w j.succ) (fun j TG' => hb j.succ TG') (upd1 (w 0) TG),
      LawfulMonad.pure_bind, serve_pure]
    simp only [writeAll]

theorem runC_each_upd (a : Rho × Mat) {γ : Type} (m : ℕ) (body : Fin m → Prog (Call St) Call.Reply Unit)
    (w : Fin m → Option ((z : GIn St) × z.Ans)) (hb : ∀ j TG, (body j).serve (tabHost St) TG = pure ((), upd1 (w j) TG))
    (x : γ) (TG : GTab St) (cs : Core.State St.S) (TH : HTab) :
    runC a ((each m body) >>= fun _ => pure x) TG cs TH = .pure ((x, writeAll m w TG), cs, TH) := by
  simp only [runC, serve_seq, serve_each_upd m body w hb TG, LawfulMonad.pure_bind, serve_pure, lawWith_pure,
    PMF.pure_map]

/-! ## The step of a finalize vote in a view of the target -/

theorem absR_stable (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T1 : PTab St} (hS : Settled a κ s T)
    (hE : Extends T T1) (fl : Prop) :
    absR St a κ b (s, T1, fl) = ((((eraseK κ s, extraOf St a κ b s T), (splitOut {z | TargetPending St κ s T z} T1).1),
      coreOf St a κ b s T), (splitOut {z | TargetPending St κ s T z} T1).2) := by
  obtain ⟨he, hc, hp⟩ := absParts_stable a κ b hS hE
  have hg : gtabOf St κ s T1 = (splitOut {z | TargetPending St κ s T z} T1).1 := by
    funext z
    simp only [gtabOf, splitOut]
    by_cases hz : TargetPending St κ s T z <;> simp [hz, hp z]
  simp only [absR, he, hc, hg]
  rfl

/-- The erased copy of a key and of a nonce. -/
def eraseKey (k : Key St) : Key St := { k with s := 0 }
def eraseNonce (nn : Nonce St) : Nonce St := { nn with y := 0 }

/-- The reduction's writes when a view opens: the pad of each honest finalize vote on the block, as its ciphertext less its
share of the response. -/
def wOpen (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (nn : Nonce St) (c : Fin 256 → ℤ) (ct : Share St) :
    Fin St.N → Option ((z : GIn St) × z.Ans) := fun j =>
  ((update (extraOf St a κ b s T).cts i (update ((extraOf St a κ b s T).cts i) v (some ct))) j v).bind fun cj =>
    if j ∈ finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs, (eraseK κ s).locks, (eraseK κ s).v1,
      update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ : State St) v M then
      some ⟨.pad dig j (P 3 0 (St.x j)), cj - shareOf (modq (rot nn.g nn.y.1 +
        scale c (rot (coreOf St a κ b s T).r (coreOf St a κ b s T).s.1))) (coinsZ (eraseKey k) (eraseNonce nn) c) j⟩
    else none

theorem padOf_eq_of_padPoint {s : State St} {T : PTab St} {j : Fin St.N} {w : ℕ} {d : Dig} {j' : Fin St.N}
    {e : St.F} (h : padPoint s T j w = some (.pad d j' e)) : padOf s T j w = T (.g (.pad d j' e)) := by
  simp only [padPoint] at h
  simp only [padOf]
  split at h
  · rename_i M' P' h3 hl
    rw [h3, hl]
    obtain ⟨d', hd, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [hd]
  · cases h

theorem padPoint_of_digOf {s : State St} {T : PTab St} {j : Fin St.N} {w : ℕ} {M' : Bytes} {P : Fin 4 → St.F → St.F → St.F}
    {d : Dig} (h3 : s.v3 j w = some M') (hl : s.locks w = some P) (hd : digOf s T j w M' = some d) :
    padPoint s T j w = some (.pad d j (P 3 0 (St.x j))) := by
  simp only [padPoint, h3, hl, hd, Option.map_some]

theorem tp_addV3_open {s : State St} {T : PTab St} {κ : ℕ} {i : Fin St.N} {v : ℕ} {M : Bytes} (hi : i ∉ St.C)
    (h0 : s.v3 i v = none) (hop' : Opened (addV3f i v M s) v M) (hall : ∀ j M', j ∉ St.C → s.v3 j v = some M' → M' = M)
    (z : GIn St) :
    TargetPending St κ (addV3f i v M s) T z ↔ ∃ j w M', w / St.L = κ ∧ w ≠ v ∧ j ∉ St.C ∧ s.v3 j w = some M' ∧
      ¬ Opened s w M' ∧ padPoint s T j w = some z := by
  have hO : ∀ w M', w ≠ v → (Opened (addV3f i v M s) w M' ↔ Opened s w M') := fun w M' hw =>
    opened_addV3_ne hi h0 (fun h => hw h.1)
  simp only [TargetPending]
  constructor
  · rintro ⟨j, w, M', hw, hj, h3, ho, hp⟩
    by_cases hwv : w = v
    · subst hwv
      exfalso; apply ho
      rw [v3_addV3f] at h3
      split_ifs at h3 with hji
      · cases h3; exact hop'
      · rw [hall j M' hj h3]; exact hop'
    · have hiv : ¬ (j = i ∧ w = v) := fun h => hwv h.2
      rw [v3_addV3f, if_neg hiv] at h3
      exact ⟨j, w, M', hw, hwv, hj, h3, fun h => ho ((hO w M' hwv).2 h), (padPoint_addV3_ne hiv) ▸ hp⟩
  · rintro ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩
    have hiv : ¬ (j = i ∧ w = v) := fun h => hwv h.2
    refine ⟨j, w, M', hw, hj, by rw [v3_addV3f, if_neg hiv]; exact h3, fun h => ho ((hO w M' hwv).1 h), ?_⟩
    rw [padPoint_addV3_ne hiv]; exact hp

theorem share_open (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T : PTab St} {k : Key St} (hk : s.keys κ = some k)
    (nn : Nonce St) (c : Fin 256 → ℤ) (j : Fin St.N) :
    shareOf (modq (rot nn.g nn.y.1 + scale c (rot (coreOf St a κ b s T).r (coreOf St a κ b s T).s.1)))
      (coinsZ (eraseKey k) (eraseNonce nn) c) j = shareAt St b k nn c j := by
  have hcr : (coreOf St a κ b s T).r = k.r := by simp [coreOf, hk]
  rw [hcr]
  exact shareOf_response nn.y.1 b.1 nn.coins k.coins nn.g k.r c j

/-- **The reduction's table after the writes is the game's table with the pads of the view released.** -/
theorem gtab_open (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T1 : PTab St} (hS : Settled a κ s T)
    (hE1 : Extends T T1) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig} {P : Fin 4 → St.F → St.F → St.F} {k : Key St}
    {nn : Nonce St} {n : Fin St.L} {bd : Core.Binding} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    (hop : ¬ Opened s v M) (hop' : Opened (addV3f i v M s) v M) (hl : s.locks v = some P)
    (hbind : bindingOf a s T v = some (n, bd)) (hk : s.keys κ = some k) (hn : s.nonces κ n = some nn)
    (hall : ∀ j M', j ∉ St.C → s.v3 j v = some M' → M' = M)
    (hdigj : ∀ j, j ∉ St.C → s.v3 j v = some M → digOf s T j v M = some dig)
    (hPad : ∀ j v' M', v' / St.L = κ → j ∉ St.C → s.v3 j v' = some M' → padOf s T j v' ≠ none)
    (hUniq : ∀ j w M' j' w' M'' z, w / St.L = κ → w' / St.L = κ → j ∉ St.C → j' ∉ St.C → s.v3 j w = some M' →
      ¬ Opened s w M' → s.v3 j' w' = some M'' → padPoint s T j w = some z → padPoint s T j' w' = some z → j = j' ∧ w = w')
    (hpadpt : T (.g (.pad dig i (P 3 0 (St.x i)))) = none) (hy0 : T1 (.g (.pad dig i (P 3 0 (St.x i)))) = none)
    (q ct : Share St) (hq : ct - shareAt St b k nn bd.c i = q) :
    gtabOf St κ (addV3f i v M s) (update T1 (.g (.pad dig i (P 3 0 (St.x i)))) (some q)) =
      writeAll St.N (wOpen a κ b s T i v M dig P k nn bd.c ct) (splitOut {z | TargetPending St κ s T z} T1).1 := by
  set T1' := update T1 (.g (.pad dig i (P 3 0 (St.x i)))) (some q) with hT1'
  have hE1' : Extends T1 T1' := fun z w hz => by
    have hne : z ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => by subst e; rw [hy0] at hz; cases hz
    rw [hT1', update_of_ne hne]; exact hz
  have hE' : Extends T T1' := hE1.trans hE1'
  have hpp : ∀ j, j ∉ St.C → s.v3 j v = some M → padPoint s T j v = some (.pad dig j (P 3 0 (St.x j))) :=
    fun j hj h3 => padPoint_of_digOf h3 hl (hdigj j hj h3)
  have hpad : ∀ j, j ∉ St.C → s.v3 j v = some M →
      ∃ pj, T (.g (.pad dig j (P 3 0 (St.x j)))) = some pj ∧ padOf s T j v = some pj := fun j hj h3 => by
    have h1 := padOf_eq_of_padPoint (hpp j hj h3)
    obtain ⟨pj, hpj⟩ := Option.ne_none_iff_exists'.1 (hPad j v M hv hj h3)
    exact ⟨pj, h1 ▸ hpj, hpj⟩
  have hst := (hS T1' hE').2
  have hTP : ∀ z, TargetPending St κ (addV3f i v M s) T1' z ↔ ∃ j w M', w / St.L = κ ∧ w ≠ v ∧ j ∉ St.C ∧
      s.v3 j w = some M' ∧ ¬ Opened s w M' ∧ padPoint s T j w = some z := fun z => by
    rw [tp_addV3_open (T := T1') hi h0 hop' hall z]
    constructor
    · rintro ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩; exact ⟨j, w, M', hw, hwv, hj, h3, ho, (hst j w hw).2 ▸ hp⟩
    · rintro ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩; exact ⟨j, w, M', hw, hwv, hj, h3, ho, (hst j w hw).2.symm ▸ hp⟩
  -- the ciphertexts of the view's other votes
  have hcts : ∀ j, j ≠ i → j ∉ St.C → s.v3 j v = some M → ∀ pj, padOf s T j v = some pj →
      (extraOf St a κ b s T).cts j v = some (shareAt St b k nn bd.c j + pj) := fun j hji hj h3 pj hpj => by
    simp only [extraOf, hv, hj, not_false_eq_true, and_self, if_true, h3, hbind, hpj, hk, hn, if_neg hop]
  -- the writes
  have hfinj : ∀ j, j ∈ finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs, (eraseK κ s).locks,
      (eraseK κ s).v1, update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ : State St) v M ↔
      j ∉ St.C ∧ (j = i ∨ s.v3 j v = some M) := fun j => by
    rw [mem_finalizers]
    show j ∉ St.C ∧ (addV3f i v M s).v3 j v = some M ↔ _
    rw [v3_addV3f]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hwi : wOpen a κ b s T i v M dig P k nn bd.c ct i = some ⟨.pad dig i (P 3 0 (St.x i)), q⟩ := by
    simp only [wOpen, update_self, Option.bind_some]
    rw [if_pos ((hfinj i).2 ⟨hi, Or.inl rfl⟩), share_open a κ b hk nn bd.c i, hq]
  have hwj : ∀ j, j ≠ i → j ∉ St.C → s.v3 j v = some M → ∀ pj, padOf s T j v = some pj →
      wOpen a κ b s T i v M dig P k nn bd.c ct j = some ⟨.pad dig j (P 3 0 (St.x j)), pj⟩ := fun j hji hj h3 pj hpj => by
    simp only [wOpen, update_of_ne hji, hcts j hji hj h3 pj hpj, Option.bind_some]
    rw [if_pos ((hfinj j).2 ⟨hj, Or.inr h3⟩), share_open a κ b hk nn bd.c j, add_sub_cancel_left]
  have hwnone : ∀ j, j ≠ i → ¬ (j ∉ St.C ∧ s.v3 j v = some M) → wOpen a κ b s T i v M dig P k nn bd.c ct j = none :=
    fun j hji hn' => by
      simp only [wOpen, update_of_ne hji]
      rcases hc : (extraOf St a κ b s T).cts j v with _ | cj
      · rfl
      · simp only [Option.bind_some]
        rw [if_neg]; rw [hfinj j]; rintro ⟨hj, h | h⟩
        · exact hji h
        · exact hn' ⟨hj, h⟩
  symm
  refine writeAll_spec St.N _ _ _ (fun z hz => ?_) (fun j p hp => ?_)
  · -- a point that is not written
    simp only [gtabOf, splitOut, Set.mem_ofPred_eq]
    by_cases hz1 : TargetPending St κ (addV3f i v M s) T1' z
    · obtain ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩ := (hTP z).1 hz1
      rw [if_pos hz1, if_pos ⟨j, w, M', hw, hj, h3, ho, hp⟩]
    · rw [if_neg hz1]
      by_cases hz0 : TargetPending St κ s T z
      · exfalso
        obtain ⟨j, w, M', hw, hj, h3, ho, hp⟩ := hz0
        by_cases hwv : w = v
        · subst hwv
          have hM := hall j M' hj h3
          subst hM
          have hji : j ≠ i := fun e => by subst e; rw [h0] at h3; cases h3
          obtain ⟨pj, -, hpj⟩ := hpad j hj h3
          rw [hpp j hj h3] at hp
          cases hp
          exact hz j _ (hwj j hji hj h3 pj hpj) rfl
        · exact hz1 ((hTP z).2 ⟨j, w, M', hw, hwv, hj, h3, ho, hp⟩)
      · rw [if_neg hz0]
        have hzi : z ≠ .pad dig i (P 3 0 (St.x i)) := fun e => hz i _ hwi e.symm
        rw [hT1', update_of_ne (fun e => hzi (by injection e))]
  · -- a written point holds its value
    simp only [gtabOf]
    by_cases hji : j = i
    · subst hji
      rw [hwi] at hp; cases hp
      rw [if_neg (fun h => ?_), hT1', update_self]
      -- a pending pad there would be in the table before the vote
      obtain ⟨j', w, M', hw, -, hj', h3, -, hp'⟩ := (hTP _).1 h
      exact hPad j' w M' hw hj' h3 ((padOf_eq_of_padPoint hp').trans hpadpt)
    · by_cases hjv : j ∉ St.C ∧ s.v3 j v = some M
      · obtain ⟨pj, hTj, hpj⟩ := hpad j hjv.1 hjv.2
        rw [hwj j hji hjv.1 hjv.2 pj hpj] at hp; cases hp
        rw [if_neg (fun h => ?_)]
        · have hne : (GIn.pad dig j (P 3 0 (St.x j)) : GIn St) ≠ .pad dig i (P 3 0 (St.x i)) :=
            fun e => hji (by injection e)
          rw [hT1', update_of_ne (fun e => hne (by injection e))]
          exact hE1 _ _ hTj
        · obtain ⟨j', w, M', hw, hwv, hj', h3, -, hp'⟩ := (hTP _).1 h
          exact hwv (hUniq j v M j' w M' _ hv hw hjv.1 hj' hjv.2 hop h3 (hpp j hjv.1 hjv.2) hp').2.symm
      · rw [hwnone j hji hjv] at hp; cases hp


theorem digOf_of_padOf {s : State St} {T : PTab St} {j : Fin St.N} {v : ℕ} {M : Bytes} (h3 : s.v3 j v = some M)
    (hp : padOf s T j v ≠ none) : digOf s T j v M ≠ none := by
  intro hd; apply hp
  simp only [padOf, h3]
  rcases s.locks v with _ | P <;> simp [hd]

theorem absR_after_open (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T2 : PTab St} (hS : Settled a κ s T)
    (hE : Extends T T2) {i : Fin St.N} {v : ℕ} {M : Bytes} (hv : v / St.L = κ) (hi : i ∉ St.C) (h0 : s.v3 i v = none)
    (hop' : Opened (addV3f i v M s) v M) {n : Fin St.L} {bd : Core.Binding} (hbind : bindingOf a s T v = some (n, bd))
    (hmsg : St.block (v / St.L) bd.msg = M) {k : Key St} {nn : Nonce St} (hk : s.keys κ = some k) (hn : s.nonces κ n = some nn)
    (hall : ∀ j M', j ∉ St.C → s.v3 j v = some M' → M' = M)
    (hone : ∀ v₁ v₂ (n' : Fin St.L) bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T v₁ = some (n', bd₁) →
      bindingOf a s T v₂ = some (n', bd₂) → v₁ = v₂) (fl : Prop) :
    absR St a κ b (addV3f i v M s, T2, fl) = ((((addV3f i v M (eraseK κ s),
      ⟨update (extraOf St a κ b s T).opened v (some (rot nn.g nn.y.1 + scale bd.c (rot k.r b.1), bd.c)),
        fun j w => if w = v then none else (extraOf St a κ b s T).cts j w⟩), gtabOf St κ (addV3f i v M s) T2),
      ⟨(coreOf St a κ b s T).s, (coreOf St a κ b s T).t, (coreOf St a κ b s T).r,
        update (coreOf St a κ b s T).slots n (((coreOf St a κ b s T).slots n).map fun sl => ⟨sl.y, sl.g, sl.bound, true⟩)⟩),
      fun x => T2 (.h x)) := by
  have hb2 : bindingOf a s T2 v = some (n, bd) := ((hS T2 hE).1 v hv).trans hbind
  have hone2 : ∀ v₁ v₂ (n' : Fin St.L) bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T2 v₁ = some (n', bd₁) →
      bindingOf a s T2 v₂ = some (n', bd₂) → v₁ = v₂ := fun v₁ v₂ n' bd₁ bd₂ h1 h2 e1 e2 =>
    hone v₁ v₂ n' bd₁ bd₂ h1 h2 (((hS T2 hE).1 v₁ h1).symm.trans e1) (((hS T2 hE).1 v₂ h2).symm.trans e2)
  obtain ⟨hslot, hslotne⟩ := slotView_of hone2 hv hb2
  obtain ⟨he, hc, -⟩ := parts_addV3_open a κ b hv hi h0 hop' hb2 hmsg hk hn hall hslot hslotne
  obtain ⟨he', hc', -⟩ := absParts_stable a κ b hS hE
  simp only [absR, eraseK_addV3, he, hc, he', hc']

set_option maxHeartbeats 1000000 in
/-- **The tail of a finalize vote in a view of the target.** -/
theorem tail_target (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (hv : v / St.L = κ)
    {s : State St} {T : PTab St} (hS : Settled a κ s T) (hkey : ∀ k, s.keys κ = some k → k.s = b)
    (hMult : ∀ j v' M' dig' c', j ∉ St.C → s.v1 j v' = some (M', dig', c') → T (.g (.mult dig')) ≠ none)
    (hPad : ∀ j v' M', v' / St.L = κ → j ∉ St.C → s.v3 j v' = some M' → padOf s T j v' ≠ none)
    (hV3 : ∀ j v' M', v' / St.L = κ → j ∉ St.C → s.v3 j v' = some M' → ∃ n' bd, bindingOf a s T v' = some (n', bd) ∧ St.block (v' / St.L) bd.msg = M')
    (hone : ∀ v₁ v₂ (n' : Fin St.L) bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a s T v₁ = some (n', bd₁) →
      bindingOf a s T v₂ = some (n', bd₂) → v₁ = v₂)
    (hshown : ∀ m, (s.nonces κ m).isSome → ∀ m' < St.L, (s.nonces κ m').isSome)
    (hUniq : ∀ j w M' j' w' M'' z, w / St.L = κ → w' / St.L = κ → j ∉ St.C → j' ∉ St.C → s.v3 j w = some M' →
      ¬ Opened s w M' → s.v3 j' w' = some M'' → padPoint s T j w = some z → padPoint s T j' w' = some z → j = j' ∧ w = w')
    (hv3tab : ∀ j w M M' d q, w / St.L = κ → j ∉ St.C → s.v3 j w = some M → fullOf s w = some (M', d, q) →
      s.tabs j (w / St.L) = s.tabs q (w / St.L))
    {P : Fin 4 → St.F → St.F → St.F} {k : Key St} {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))}
    {n : Fin St.L} {w1 : Vec 6 (ZMod 16)} {nn : Nonce St} (hl : s.locks v = some P) (hk : s.keys κ = some k)
    (ht : s.tabs i κ = some (tab, ent)) (he : entAt ent v = some (n, w1)) (hn : s.nonces κ n = some nn)
    (hc : i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none)
    (y : Option (Dig × (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (prefF a s v M φ listed chks i P k tab w1) T).support)
    (F : (Move.finalize (St := St) i v M φ listed chks).Reply × RAll St → ℝ≥0∞) :
    mean (lawWith (ro Point.law) (sufJ s v M i P k nn y.1) y.2) (fun r =>
        ind (¬ badStep (.finalize i v M φ listed chks) s T r.1.2 r.2) * F (r.1.1, absR St a κ b (r.1.2, r.2, False))) ≤
      mean (runC a (sufC v M i P (eraseKey k) (eraseNonce nn) n (eraseK κ s) (extraOf St a κ b s T) y.1)
          (splitOut {z | TargetPending St κ s T z} y.2).1 (coreOf St a κ b s T)
          (splitOut {z | TargetPending St κ s T z} y.2).2)
        (fun r => F (r.1.1.1, ((((r.1.1.2.1, r.1.1.2.2), r.1.2), r.2.1), r.2.2))) := by
  have hE : Extends T y.2 := ro_extends Point.law _ T y hy
  rcases hyo : y.1 with _ | ⟨dig, c, tags, ch⟩
  · simp only [sufJ, lawWith_pure, mean_pure, sufC, runC_pureF]
    have hnb : ¬ badStep (.finalize i v M φ listed chks) s T s y.2 := fun h => by
      obtain ⟨h0, h1, -⟩ := h; rw [h0] at h1; cases h1
    rw [ind_pos hnb, one_mul, absR_stable a κ b hS hE]
  · have hvals := prefF_vals a s v M φ listed chks i P k tab w1 T y hy dig c tags ch hyo
    obtain ⟨-, hdig, hpass, salt0, o1, o2, o3, o4, hs0, h1, h2, h3, h4, hc0⟩ := hvals
    have hk' : s.keys (v / St.L) = some k := by rw [hv]; exact hk
    have ht' : s.tabs i (v / St.L) = some (tab, ent) := by rw [hv]; exact ht
    simp only [sufJ_ro, mean_map]
    have hext : ∀ r ∈ (ro Point.law (.g (.pad dig i (P 3 0 (St.x i)))) y.2).support, Extends y.2 r.2 := fun r hr =>
      (ro_call_mem (z := Point.g (.pad dig i (P 3 0 (St.x i)))) (by rwa [lawWith_call])).2
    by_cases hpre : (∃ j M' c', j ∉ St.C ∧ s.v1 j v = some (M', dig, c') ∧
        (M' ≠ M ∨ s.tabs j (v / St.L) ≠ s.tabs i (v / St.L))) ∨ (∃ φ', keyOf s y.2 v dig = some φ' ∧ φ' ≠ φ)
    · -- every end is flagged
      refine (mean_le _ fun r hr => le_of_eq ?_).trans zero_le
      have hE2 := hext r hr
      have hd2 : digOf (addV3f i v M s) r.2 i v M = some dig := by rw [digOf_addV3 ht']; exact hE2 _ _ hdig
      refine mul_eq_zero_of_left (ind_neg fun hn => hn ⟨hc.2.2, by simp [v3_addV3f], Or.inr (Or.inr ?_)⟩) _
      rcases hpre with ⟨j, M', c', hj, hj1, hne⟩ | ⟨φ', hφ', hne⟩
      · exact Or.inl ⟨j, M', dig, c', hj, hj1, hd2, hne⟩
      · refine Or.inr ⟨dig, .salt dig φ', hd2, ?_, fun e => hne (by cases e; rfl)⟩
        simp only [keyOf] at hφ'
        split at hφ'
        · rename_i P' α hl' hα
          cases hφ'
          simp only [saltPoint, addV3_locks, hl', hE2 _ _ hα]
        · cases hφ'
    · push Not at hpre
      obtain ⟨hpa, hpc⟩ := hpre
      have h3a : ∀ j M' c', j ∉ St.C → s.v1 j v = some (M', dig, c') → M' = M ∧ s.tabs j (v / St.L) = s.tabs i (v / St.L) :=
        fun j M' c' hj hj1 => hpa j M' c' hj hj1
      have h3c : ∀ φ', keyOf s y.2 v dig = some φ' → φ' = φ := fun φ' h => hpc φ' h
      obtain ⟨salt, mu, hbind⟩ := fin_binding hV a κ hS hMult hv hl hk' ht' he hy hyo h3a h3c
      have hkb : k.s = b := hkey k hk
      have hbb : St.block (v / St.L) (St.body M) = M := block_view hc.2.1
      have heo : (extraOf St a κ b s T).opened v =
          if Opened s v M then some (rot nn.g nn.y.1 + scale c (rot k.r b.1), c) else none := by
        simp only [extraOf, hv, if_true, hbind, hk, hn, show St.block κ (St.body M) = M from hv ▸ hbb]
      have hshare : rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i)) =
          shareOf (modq (rot nn.g nn.y.1 + scale c (rot k.r b.1))) (coinsZ (eraseKey k) (eraseNonce nn) c) i := by
        rw [hkb]; exact (shareOf_response nn.y.1 b.1 nn.coins k.coins nn.g k.r c i).symm
      by_cases hop : Opened s v M
      · have hzo : (extraOf St a κ b s T).opened v = some (rot nn.g nn.y.1 + scale c (rot k.r b.1), c) := by
          rw [heo, if_pos hop]
        simp only [sufC, hzo]
        rw [runC_tabGF, mean_map]
        by_cases hpp : TargetPending St κ s T (.pad dig i (P 3 0 (St.x i)))
        · refine (mean_le _ fun r hr => le_of_eq ?_).trans zero_le
          have hE2 := hext r hr
          refine mul_eq_zero_of_left (ind_neg fun hnb => hnb ⟨hc.2.2, by simp [v3_addV3f],
            Or.inr (Or.inl ⟨.pad dig i (P 3 0 (St.x i)), ?_, ?_⟩)⟩) _
          · simp only [padPoint, v3_addV3f, and_self, if_true, addV3_locks, hl, digOf_addV3 ht', hE2 _ _ hdig,
              Option.map_some]
          · obtain ⟨j, w, M', -, hj, h3, ho, hp⟩ := hpp; exact ⟨j, w, M', hj, h3, ho, hp⟩
        · have htg : (splitOut {z | TargetPending St κ s T z} y.2).1 (.pad dig i (P 3 0 (St.x i))) =
              y.2 (.g (.pad dig i (P 3 0 (St.x i)))) := by simp [splitOut, hpp]
          have key : ∀ (q : Share St) (T2 : PTab St) (TG2 : GTab St), Extends y.2 T2 →
              (∀ z, TG2 z = if TargetPending St κ s T z then none else T2 (.g z)) → (∀ x, T2 (.h x) = y.2 (.h x)) →
              ind (¬ badStep (.finalize i v M φ listed chks) s T (addV3f i v M s) T2) *
                F (some ⟨fun b => P 3 (St.x i) b, tags, ch,
                  rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i)) + q⟩,
                  absR St a κ b (addV3f i v M s, T2, False)) ≤
              F (some ⟨fun b => P 3 (St.x i) b, tags, ch,
                  shareOf (modq (rot nn.g nn.y.1 + scale c (rot k.r b.1))) (coinsZ (eraseKey k) (eraseNonce nn) c) i + q⟩,
                ((((addV3f i v M (eraseK κ s), extraOf St a κ b s T), TG2), coreOf St a κ b s T),
                  (splitOut {z | TargetPending St κ s T z} y.2).2)) := by
            intro q T2 TG2 hE2 hTG hTH
            refine (mul_le_of_le_one_left' (ind_le_one _)).trans (le_of_eq ?_)
            rw [absR_after_opened a κ b hS (hE.trans hE2) hv hc.1 hc.2.2 hop hbind hbb, hshare]
            congr 4
            · exact Prod.ext rfl (funext fun z => (hTG z).symm)
            · funext x; exact hTH x
          rcases hq : y.2 (.g (.pad dig i (P 3 0 (St.x i)))) with _ | pv
          · rw [ro_none _ hq]
            simp only [gRead, htg, hq, mean_map]
            refine mean_mono _ fun q _ => key q _ _ (fun z w h => ?_) (fun z => ?_) (fun x => ?_)
            · by_cases hz : z = .g (.pad dig i (P 3 0 (St.x i)))
              · subst hz; rw [hq] at h; cases h
              · rw [update_of_ne hz]; exact h
            · by_cases hz : z = .pad dig i (P 3 0 (St.x i))
              · subst hz; simp [hpp]
              · have hz' : (Point.g z : Point St) ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => hz (by cases e; rfl)
                simp [update_of_ne hz, update_of_ne hz', splitOut]
            · have hx : (Point.h x : Point St) ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => by cases e
              rw [update_of_ne hx]
          · rw [ro_some _ hq]
            simp only [gRead, htg, hq, mean_pure]
            exact key pv y.2 _ (fun _ _ h => h) (fun z => by simp [splitOut]) (fun _ => rfl)
      · have hzo : (extraOf St a κ b s T).opened v = none := by rw [heo, if_neg hop]
        simp only [sufC, hzo]
        have hpad2 : ∀ T2 : PTab St, Extends y.2 T2 → padPoint (addV3f i v M s) T2 i v = some (.pad dig i (P 3 0 (St.x i))) :=
          fun T2 hE2 => by
            simp only [padPoint, v3_addV3f, and_self, if_true, addV3_locks, hl, digOf_addV3 ht', hE2 _ _ hdig,
              Option.map_some]
        by_cases hT : T (.g (.pad dig i (P 3 0 (St.x i)))) = none
        · have hy0 : y.2 (.g (.pad dig i (P 3 0 (St.x i)))) = none :=
            (ro_untouched _ _ (prefF_pad_calls a s v M φ listed chks i P k tab w1 dig i _) T y hy).trans hT
          have htg : (splitOut {z | TargetPending St κ s T z} y.2).1 (.pad dig i (P 3 0 (St.x i))) = none := by
            simp [splitOut, hy0]
          rw [ro_none _ hy0, mean_map]
          by_cases hD : (finalizers (addV3f i v M s) v M).card = St.D
          · have hop' : Opened (addV3f i v M s) v M := by simp only [Opened]; omega
            have hall : ∀ j M', j ∉ St.C → s.v3 j v = some M' → M' = M := fun j M' hj h3 => by
              obtain ⟨n', bd', hb', hm'⟩ := hV3 j v M' hv hj h3
              rw [hbind] at hb'; cases hb'; exact hm'.symm.trans hbb
            obtain ⟨hslot, hslotne⟩ := slotView_of hone hv hbind
            have hcs : (coreOf St a κ b s T).slots n = some ⟨nn.y, nn.g, some ⟨St.body M, w1, salt, mu, c⟩, false⟩ := by
              simp only [coreOf, n.isLt, if_true, hn, hslot, Option.map_some]
              congr
              simp only [decide_eq_false_iff_not]
              rintro ⟨p, hp, ho⟩; cases hp; exact hop ((congrArg (Opened s v) hbb).mp ho)
            have hsh : (coreOf St a κ b s T).shownTo n := fun m hm => by
              have hml : m < St.L := lt_of_le_of_lt hm n.isLt
              simp only [coreOf, hml, if_true, Option.isSome_map]
              exact hshown n (by simp [hn]) m hml
            have hD'' : (finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs, (eraseK κ s).locks,
                (eraseK κ s).v1, update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ : State St) v M).card =
                  St.D := hD
            simp only [hD'', if_true]
            rw [runC_sample_bind]
            simp only [runC_answer a n _ _ _ _ hcs rfl hsh]
            have hcr : (coreOf St a κ b s T).r = k.r := by simp [coreOf, hk]
            have hcsb : (coreOf St a κ b s T).s = b := rfl
            set sJ := rot nn.g (shareOf (modq nn.y.1) nn.coins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
              with hsJ
            rw [show ((Point.g (.pad dig i (P 3 0 (St.x i)))).law : PMF (Share St)) = unif (Share St) from rfl,
              ← mean_unif_equiv (Equiv.subRight sJ), mean_bind]
            refine mean_mono _ fun ct _ => ?_
            set wOf : Fin St.N → Option ((z : GIn St) × z.Ans) := fun j =>
              ((update (extraOf St a κ b s T).cts i (update ((extraOf St a κ b s T).cts i) v (some ct))) j v).bind
                fun cj => if j ∈ finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs,
                  (eraseK κ s).locks, (eraseK κ s).v1, update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ :
                  State St) v M then some ⟨.pad dig j (P 3 0 (St.x j)), cj - shareOf (modq (rot nn.g nn.y.1 +
                    scale c (rot (coreOf St a κ b s T).r (coreOf St a κ b s T).s.1))) (coinsZ (eraseKey k) (eraseNonce nn) c) j⟩
                else none with hwOf
            rw [runC_each_upd a St.N _ wOf ?hb, mean_pure]
            case hb =>
              intro j TG'
              simp only [hwOf]
              split
              · rename_i cj hcj
                simp only [hcj, Option.bind_some]
                by_cases hj : j ∈ finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs,
                  (eraseK κ s).locks, (eraseK κ s).v1, update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ :
                  State St) v M
                · simp only [hj, if_true, serve_call, tabHost, upd1]
                · simp only [hj, if_false, serve_pure, upd1]
              · rename_i hcj
                simp only [hcj, Option.bind_none]; rfl
            refine (mul_le_of_le_one_left' (ind_le_one _)).trans (le_of_eq ?_)
            have hsJ' : sJ = shareAt St b k nn c i := by simp only [hsJ, shareAt, hkb]
            have hq : ct - shareAt St b k nn c i = (Equiv.subRight sJ) ct := by rw [Equiv.subRight_apply, hsJ']
            have hct : sJ + (Equiv.subRight sJ) ct = ct := by rw [Equiv.subRight_apply, add_sub_cancel]
            have hE2 : Extends y.2 (update y.2 (.g (.pad dig i (P 3 0 (St.x i)))) (some ((Equiv.subRight sJ) ct))) :=
              fun z w h => by
                by_cases hz : z = .g (.pad dig i (P 3 0 (St.x i)))
                · subst hz; rw [hy0] at h; cases h
                · rw [update_of_ne hz]; exact h
            have hdigj : ∀ j, j ∉ St.C → s.v3 j v = some M → digOf s T j v M = some dig := fun j hj h3 => by
              have hb' := hbind
              rw [bindingOf_eq] at hb'
              rcases hf : fullOf s v with _ | ⟨M1, d1, q⟩
              · rw [hf] at hb'; cases hb'
              obtain ⟨hqC, ⟨cq, hqv⟩, hqD⟩ := fullOf_spec hf
              have hd1 : d1 = dig := full_unique hV s v hqD (passes_full hV hpass)
              rw [hd1] at hqv
              have htq : s.tabs q (v / St.L) = s.tabs i (v / St.L) := (h3a q M1 cq hqC hqv).2
              have htj : s.tabs j (v / St.L) = some (tab, ent) := (hv3tab j v M M1 d1 q hv hj h3 hf).trans (htq.trans ht')
              have hdj : digOf s T j v M = T (.g (.digest (List.ofFn tab ++ M))) := by simp only [digOf, htj]
              obtain ⟨dj, hdj'⟩ := Option.ne_none_iff_exists'.1 (digOf_of_padOf h3 (hPad j v M hv hj h3))
              rw [hdj'] at hdj ⊢
              have h5 := hE _ _ hdj.symm
              rw [hdig] at h5
              exact congrArg some (Option.some.inj h5).symm
            have hg := gtab_open a κ b hS hE hv hc.1 hc.2.2 hop hop' hl hbind hk hn hall hdigj hPad hUniq hT hy0 _ ct hq
            rw [absR_after_open a κ b hS (hE.trans hE2) hv hc.1 hc.2.2 hop' hbind hbb hk hn hall hone, hct, hg, hcs]
            simp only [hcr, hcsb, Option.map_some]
            congr 1
            refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl) ?_)
            · dsimp only
              congr 1
              funext j w
              split_ifs with hw
              · rfl
              · by_cases hji : j = i
                · subst hji; simp [update_self, update_of_ne hw]
                · simp [update_of_ne hji]
            · dsimp only
              funext x
              have hx : (Point.h x : Point St) ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => by cases e
              simp [splitOut, update_of_ne hx]
          · have hD' : ¬ (finalizers (addV3f i v M (eraseK κ s)) v M).card = St.D := hD
            have hop' : ¬ Opened (addV3f i v M s) v M := fun h => by
              have h1 : (finalizers (addV3f i v M s) v M).card = (finalizers s v M).card + 1 := by
                rw [finalizers_addV3 i v M s hc.1 hc.2.2, if_pos ⟨rfl, rfl⟩, card_insert_of_notMem]
                rw [mem_finalizers]; rintro ⟨-, h3⟩; rw [hc.2.2] at h3; cases h3
              simp only [Opened] at h hop
              omega
            have hD'' : ¬ (finalizers (⟨(eraseK κ s).keys, (eraseK κ s).nonces, (eraseK κ s).tabs, (eraseK κ s).locks,
              (eraseK κ s).v1, update (eraseK κ s).v3 i (update ((eraseK κ s).v3 i) v (some M))⟩ : State St) v M).card =
                St.D := hD
            simp only [hD'', if_false]
            rw [runC_sample, mean_map]
            rw [← mean_unif_equiv (Equiv.addLeft (rot nn.g (shareOf (modq nn.y.1) nn.coins i) +
              scale c (rot k.r (shareOf (modq k.s.1) k.coins i))))]
            refine mean_mono _ fun q _ => ?_
            refine (mul_le_of_le_one_left' (ind_le_one _)).trans (le_of_eq ?_)
            have hE2 : Extends y.2 (update y.2 (.g (.pad dig i (P 3 0 (St.x i)))) (some q)) := fun z w h => by
              by_cases hz : z = .g (.pad dig i (P 3 0 (St.x i)))
              · subst hz; rw [hy0] at h; cases h
              · rw [update_of_ne hz]; exact h
            have hp2 : padOf (addV3f i v M s) (update y.2 (.g (.pad dig i (P 3 0 (St.x i)))) (some q)) i v = some q := by
              simp only [padOf, v3_addV3f, and_self, if_true, addV3_locks, hl, digOf_addV3 ht', hE2 _ _ hdig, update_self]
            rw [absR_after_closed a κ b hS (hE.trans hE2) hv hc.1 hc.2.2 hop hop' hbind hk hn hp2 (hpad2 _ hE2)]
            simp only [shareAt, hkb, Equiv.coe_addLeft]
            congr 4
            · refine Prod.ext rfl (funext fun z => ?_)
              by_cases hz : z = .pad dig i (P 3 0 (St.x i))
              · subst hz; simp [htg]
              · have hz' : (Point.g z : Point St) ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => hz (by cases e; rfl)
                simp [hz, update_of_ne hz', splitOut]
            · funext x
              have hx : (Point.h x : Point St) ≠ .g (.pad dig i (P 3 0 (St.x i))) := fun e => by cases e
              simp [splitOut]
        · refine (mean_le _ fun r hr => le_of_eq ?_).trans zero_le
          refine mul_eq_zero_of_left (ind_neg fun hnb => hnb ⟨hc.2.2, by simp [v3_addV3f],
            Or.inl ⟨hop, .pad dig i (P 3 0 (St.x i)), hpad2 r.2 (hext r hr), hT⟩⟩) _

theorem redStep_finalize_none (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (hv : v / St.L = κ) (s : State St) (e : Extra St)
    (h : ¬ FinReady s i v M) :
    redStep St a κ (.finalize i v M φ listed chks) (eraseK κ s, e) = pure (none, (eraseK κ s, e)) := by
  simp only [redStep, ne_eq, hv, not_true_eq_false, if_false]
  split
  · rename_i P k' tab ent hl hk ht
    split
    · rename_i n w1 he
      split
      · rename_i nn' hn
        rw [if_neg]
        intro hc
        obtain ⟨k, hk0, -⟩ : ∃ k, s.keys κ = some k ∧ eraseKey k = k' := by
          simp only [eraseK, update_self] at hk
          obtain ⟨k, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
          exact ⟨k, hk0, rfl⟩
        obtain ⟨nn, hn0, -⟩ : ∃ nn, s.nonces κ n = some nn ∧ eraseNonce nn = nn' := by
          simp only [eraseK, update_self] at hn
          obtain ⟨nn, hn0, rfl⟩ := Option.map_eq_some_iff.1 hn
          exact ⟨nn, hn0, rfl⟩
        exact h ⟨P, k, tab, ent, n, w1, nn, hl, hv ▸ hk0, hv ▸ ht, he, hv ▸ hn0, hc⟩
      · rfl
    · rfl
  · rfl

/-- **The step of a finalize vote in a view of the target.** -/
theorem obl_finalize_target (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes)
    (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (hv : v / St.L = κ)
    (j : J1 St) (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1) (hkey : ∀ k, j.1.keys κ = some k → k.s = b)
    (hMult : ∀ j' v' M' dig' c', j' ∉ St.C → j.1.v1 j' v' = some (M', dig', c') → j.2.1 (.g (.mult dig')) ≠ none)
    (hPad : ∀ j' v' M', v' / St.L = κ → j' ∉ St.C → j.1.v3 j' v' = some M' → padOf j.1 j.2.1 j' v' ≠ none)
    (hV3 : ∀ j' v' M', v' / St.L = κ → j' ∉ St.C → j.1.v3 j' v' = some M' →
      ∃ n' bd, bindingOf a j.1 j.2.1 v' = some (n', bd) ∧ St.block (v' / St.L) bd.msg = M')
    (hone : ∀ v₁ v₂ (n' : Fin St.L) bd₁ bd₂, v₁ / St.L = κ → v₂ / St.L = κ → bindingOf a j.1 j.2.1 v₁ = some (n', bd₁) →
      bindingOf a j.1 j.2.1 v₂ = some (n', bd₂) → v₁ = v₂)
    (hshown : ∀ m, (j.1.nonces κ m).isSome → ∀ m' < St.L, (j.1.nonces κ m').isSome)
    (hUniq : ∀ j' w M' j'' w' M'' z, w / St.L = κ → w' / St.L = κ → j' ∉ St.C → j'' ∉ St.C → j.1.v3 j' w = some M' →
      ¬ Opened j.1 w M' → j.1.v3 j'' w' = some M'' → padPoint j.1 j.2.1 j' w = some z → padPoint j.1 j.2.1 j'' w' = some z →
      j' = j'' ∧ w = w')
    (hv3tab : ∀ j' w M M' d q, w / St.L = κ → j' ∉ St.C → j.1.v3 j' w = some M → fullOf j.1 w = some (M', d, q) →
      j.1.tabs j' (w / St.L) = j.1.tabs q (w / St.L))
    (F : (Move.finalize (St := St) i v M φ listed chks).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.finalize i v M φ listed chks) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.finalize i v M φ listed chks) (absR St a κ b j)) F := by
  obtain ⟨s, T, bad⟩ := j
  simp only at hb hS hkey hMult hPad hV3 hone hshown hUniq hv3tab
  by_cases hR : FinReady s i v M
  · obtain ⟨P, k, tab, ent, n, w1, nn, hl, hk, ht, he, hn, hc⟩ := hR
    rw [hv] at hk ht hn
    refine obl_split a κ b (.finalize i v M φ listed chks) (s, T, bad) hb (prefF a s v M φ listed chks i P k tab w1)
      (sufJ s v M i P k nn)
      (sufC v M i P (eraseKey k) (eraseNonce nn) n (eraseK κ s) (extraOf St a κ b s T)) ?_ ?_
      (prefF_calls (κ := κ) (s0 := s) (T := T) a s v M φ listed chks i P k tab w1) ?_ F
    · rw [step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp)]
      exact step_finalize_eq a i v M φ listed chks s hl (hv ▸ hk) (hv ▸ ht) he (hv ▸ hn) hc
    · have hR := redStep_finalize_eq a κ i v M φ listed chks hv (eraseK κ s) (extraOf St a κ b s T) (P := P)
        (k := eraseKey k) (tab := tab) (ent := ent) (n := n) (w1 := w1) (nn := eraseNonce nn) hl
        (by simp [eraseK, hk, eraseKey]) ht he (by simp [eraseK, hn, eraseNonce]) hc
      rw [hR]
      rfl
    · intro y hy F'
      exact tail_target hV a κ b i v M φ listed chks hv hS hkey hMult hPad hV3 hone hshown hUniq hv3tab hl hk ht he hn hc y hy F'
  · have hJ : hostPre St a κ b (.finalize i v M φ listed chks) (s, T, bad) =
        .pure (none, s, T, bad ∨ badStep (.finalize i v M φ listed chks) s T s T) := by
      simp only [hostPre]
      rw [step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp), step_finalize_none a i v M φ listed chks s hR]
      simp only [lawWith_pure, PMF.pure_map]
    have hC : hostC St a κ (.finalize i v M φ listed chks) (absR St a κ b (s, T, bad)) =
        .pure (none, absR St a κ b (s, T, bad)) := by
      simp only [hostC, under, redCore, redTab]
      rw [show (absR St a κ b (s, T, bad)).1.1.1 = (eraseK κ s, extraOf St a κ b s T) from rfl,
        redStep_finalize_none a κ i v M φ listed chks hv s _ hR]
      simp only [serve_pure, serve_map, lawWith_map, lawWith_pure, PMF.pure_map]
      rfl
    rw [hJ, hC, mean_pure, mean_pure]
    exact mul_le_of_le_one_left' (ind_le_one _)
end Freshet.Views
