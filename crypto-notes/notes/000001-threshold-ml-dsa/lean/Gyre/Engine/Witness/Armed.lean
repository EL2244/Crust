import Gyre.Engine.Witness.Key
/-! # Witness: an honest run stores a key and signs -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- One set of coins in which two batches have given dealings. -/
theorem two_batches (hp : Roomy p) (c c' : Party p → Rows p (Poly p)) (X) : ∃ ω : Coins p, ∀ i ∈ honest p,
    ω.of ((listing 0 ∅ i).getD 0) = c i ∧ ω.of ((listing #(honest p) X i).getD 0) = c' i := by
  refine ⟨fun n => if n.val < #(honest p) then (honest p).toList[n.val]?.elim 0 c
    else (honest p).toList[n.val - #(honest p)]?.elim 0 c', fun i hi => ?_⟩
  have h : i ∈ (honest p).toList := mem_toList.2 hi
  have hl : (honest p).toList.idxOf i < #(honest p) := by simpa using List.idxOf_lt_length_of_mem h
  have := hp.procs
  simp only [listing, if_pos hi, Option.getD_some, Coins.of, zero_add]
  rw [nth_lt _ (by omega), nth_lt _ (by omega)]
  simp [hl]
/-- All honest members of a signing batch have locked with one attempt, which the message `m` makes an accepted one. -/
structure Armed (ω : Coins p) (X : Finset (Party p)) (m : Bytes) (s : State p) (name : Name p) (U : View p) (r : Ready Fq)
    (s1 : Vec 5 Fq) (os : List (List Fq)) (σ : Sig) : Prop where
  disclosed : s.disclosed = []
  keyed : Keyed gyre H E ω (.sign name 0 1) (honest p) s
  here : At (listing #(honest p) X) s (honest p) ((whole ω (.sign name 0 1) (listing #(honest p) X)).proc U)
  node : (sharing gyre H E ω (.sign name 0 1, listing #(honest p) X)
    (.dealt (honest p) (whole ω (.sign name 0 1) (listing #(honest p) X)).h :: U)).1.map (eval 0) =
      spend gyre H (.of (name.rho, E name.rho) name.t) name.t s1 0 2 none [r]
  locked : (sharing gyre H E ω (.sign name 0 1, listing #(honest p) X)
    (.dealt (honest p) (whole ω (.sign name 0 1) (listing #(honest p) X)).h :: U)).2 = true
  opens : (finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).run = (os, some σ)
  three : os.length = 3
  valid : Valid H (name.rho, E name.rho) name.t m σ
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
theorem armedAt (hp : Roomy p) (k : KeyDraw) (X) (m : Bytes) : ∃ ω : Coins p, ∀ Nx : State p → State p → Prop,
    (∀ s s', Next gyre H E ω s s' → Nx s s') →
    (#{i | (listing (p := p) #(honest p) X i).isSome} ≤ p.T + p.f ∨ ∀ s s', Deals ω s s' → Nx s s') →
    ∃ s name U r s1 os σ, Relation.ReflTransGen Nx ⟨[], [], [], [], []⟩ s ∧ Armed H E ω X m s name U r s1 os σ ∧
      name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key ∧ s1 = modq k.key.1 := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => low) k
  rw [hk₀] at hκ
  obtain ⟨Φ, hΦ⟩ := Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Online.accepted H (E k.2.2) k.key r₀.d mu (size_key k).1 (size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => low) δ
  rw [hr₀] at hτ
  obtain ⟨c, hc⟩ := realize hp.ok.1 fun y => nth (Ψ (fun _ => low, k)).1 (y - 2944)
  obtain ⟨c', hc'⟩ := realize hp.ok.1 fun y => nth (Φ (fun _ => low, δ)).1 (y - 2944)
  obtain ⟨ω, hω⟩ := two_batches hp c c' X
  refine ⟨ω, fun Nx hN hX => ?_⟩
  obtain ⟨s₀, name, l₀, n₀, d₀, e₀, e₁, kd⟩ := makes_key (H := H) (E := E) (ω := ω) hp ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    rw [hc ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.key _)), Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₀
  obtain ⟨s₁, l₁, m₁, -, a₁⟩ := begin (s := s₀) hN (.sign name 0 1) X hp.quorum (by have := hp.procs; omega)
    (fun _ _ _ e i hi => by rw [((kd 0 1) _ _ _ e).2 i hi]; rfl) (n₀ ▸ hX)
  rw [n₀] at a₁
  set b := whole ω (.sign name 0 1) (listing #(honest p) X)
  have hs : 140021 ≤ size b.sid b.D := hp.attempt _
  have hB : min 1 ((size b.sid b.D - 2944) / gyre.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 137077 ≤ _ by omega))
  have hall : (prepareAll gyre (E name.rho) 1 (tapeClear ω b.M b.D b.h)).run = (o', [.ret (some (δ.ready (E k.2.2) r₀.d))]) := by
    have : (fun i : Fin 137077 => tapeClear ω b.M b.D b.h (2944 + 137077 * 0 + i)) = (Φ (fun _ => low, δ)).1 := funext fun i => by
      rw [show tapeClear ω b.M b.D b.h _ = _ from hc' ω _ _ (fun i hi => (hω i hi).2) _ (lt_of_lt_of_le (by have := i.2; omega) hs),
        show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (together true 10 [prepare (E name.rho) fun i : Fin 137077 => tapeClear ω b.M b.D b.h (2944 + 137077 * 0 + i)]).run = _
    rw [this, e₂, together_one _ (by rw [hτ]; exact h10.le), hτ]; rfl
  obtain ⟨U, ⟨s, l, m₂, -, a, -⟩, h1, h2⟩ := to_lock (H := H) (E := E) hp b ((kd 0 1).mono m₁) a₁
    (c := prepareAll gyre (E name.rho) 1 (tapeClear ω b.M b.D b.h)) (rest := fun left => spend gyre H
      (.of (name.rho, E name.rho) name.t) name.t k.material.s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ size b.sid b.D by omega)).trans ?_
      rw [hB, sign_eq, ← e₁]; rfl) (by rw [hall]; exact ho')
  rw [hall] at h1
  have hf := finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  have h3 : (openings r₀.d x).length = 3 := by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2
  refine ⟨s, name, U, _, _, _, σ, (Relation.ReflTransGen.mono hN _ _ l₀).trans (l₁.trans (.mono hN _ _ l)),
    ⟨(m₁.trans m₂).disclosed.trans d₀, (kd 0 1).mono (m₁.trans m₂), a, h1, h2, by rw [e₂, e₃]; exact hf, h3, ?_⟩, e₂, e₃, rfl⟩
  have := Main.signs H E _ (Φ (fun _ => low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
  rw [hF] at this
  rw [e₂, e₃]
  exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
theorem armed (hp : Roomy p) (X) (m : Bytes) : ∃ ω : Coins p, ∀ Nx : State p → State p → Prop,
    (∀ s s', Next gyre H E ω s s' → Nx s s') →
    (#{i | (listing (p := p) #(honest p) X i).isSome} ≤ p.T + p.f ∨ ∀ s s', Deals ω s s' → Nx s s') →
    ∃ s name U r s1 os σ, Relation.ReflTransGen Nx ⟨[], [], [], [], []⟩ s ∧ Armed H E ω X m s name U r s1 os σ :=
  let ⟨ω, h⟩ := armedAt H E hp (0, 0, 0) X m
  ⟨ω, fun Nx a b => let ⟨s, name, U, r, s1, os, σ, l, A, _⟩ := h Nx a b; ⟨s, name, U, r, s1, os, σ, l, A⟩⟩
theorem fit_show {key} {c : Plan Fq} {l o n} (h : c.front = (3, o, n)) (h' : (c.after (.shown o : Event p)).1.front.1 ≠ 7) :
    Fit key c l (.shown o : Event p) := by
  cases c <;> simp only [Plan.front, Prod.mk.injEq, Nat.reduceEqDiff, false_and, reduceCtorEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  refine ⟨_, _, rfl, .inr fun rho t s1 e => h' ?_⟩
  rw [Plan.after_eq]; simp only [Plan.pre, e]; rfl
theorem set_path {Γ : Suite} (G : Γ.Good) (hj : Γ.joint = 2) (pk t s1 m) (r : Γ.Ready Fq) {o₁ o₂ o₃} (key l)
    (h : (Γ.finish H pk.A t s1 r (muOf H pk m)).run.1 = [o₁, o₂, o₃]) :
    Path key (spend Γ H pk t s1 0 2 none [r]) l ([.message m, .echoed, .shown o₁, .shown o₂] : View p) ∧
    ∃ y, ((spend Γ H pk t s1 0 2 none [r]).run ([.message m, .echoed, .shown o₁, .shown o₂] : View p)).1 = .tell o₃ y := by
  obtain ⟨t1, t2⟩ := set_true (p := p) G H pk t s1 0 0 m (rs := [r]) (by simp)
  rw [show setRuns Γ H pk t s1 0 m [r] = [[o₁, o₂, o₃]] by simp [setRuns, h], hj] at t1 t2
  have g : ((Plan.ask fun m => Plan.echo (spend Γ H pk t s1 0 1 (some m) [r])).after (.message m : Event p)).1.after
      (.echoed : Event p) = (spend Γ H pk t s1 0 (0 + 1) (some m) [r], false) := spend_settle ..
  generalize spend Γ H pk t s1 0 (0 + 1) (some m) [r] = c at t1 t2 g
  have f0 : c.front = (3, o₁, [(Γ.pub r, m)]) := by simpa [joined, Plan.run_nil] using (t1 0 (by decide)).2
  have f1 : (c.after (.shown o₁ : Event p)).1.front = (3, o₂, []) := by
    simpa [joined, Plan.run_cons, Plan.run_nil] using (t1 1 (by decide)).2
  obtain ⟨y, f2⟩ : ∃ y, ((c.after (.shown o₁ : Event p)).1.after (.shown o₂ : Event p)).1 = .tell o₃ y :=
    ⟨_, by simpa [joined, List.range_succ, Plan.run_cons, Plan.run_nil] using congrArg Prod.fst t2⟩
  rw [spend_none _ _ _ _ _ _ 1 (by simp)]
  refine ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩, y, ?_⟩
  · rw [g]
    exact ⟨fit_show f0 (by rw [f1]; simp), fit_show f1 (by rw [f2]; simp [Plan.front]), trivial⟩
  · simp only [Plan.run_cons, Plan.run_nil, g, f2]
variable {H E}
/-- After the message and its echo, the members of `J` stand at the first opening of the attempt. -/
theorem Armed.echo {ω : Coins p} {X m s name U r s1 os σ} (h : Armed H E ω X m s name U r s1 os σ) {J} (hJ : J ⊆ honest p)
    {s'} (mono : Mono gyre H E ω s s') (a : At (listing #(honest p) X) s' J ((whole ω (.sign name 0 1) (listing #(honest p) X)).proc U))
    (hT : p.T ≤ #((whole ω (.sign name 0 1) (listing #(honest p) X)).side J)) (m' : Bytes) :
    Moved gyre H E ω (whole ω (.sign name 0 1) (listing #(honest p) X)) J s' (U ++ [.message m'] ++ [.echoed]) fun _ => True := by
  set b := whole ω (.sign name 0 1) (listing #(honest p) X)
  have k : Keyed gyre H E ω b.task J s' := fun _ _ _ e => ⟨(h.keyed _ _ _ e).1, fun j hj => mono.stored ((h.keyed _ _ _ e).2 j (hJ hj))⟩
  have h1 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ := h.node.trans (spend_none _ _ _ _ _ _ 1 (by simp))
  have h2 := (clear_append (H := H) (E := E) (ω := ω) b U [.message m']).1
  rw [h1] at h2
  generalize hc : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1 = c at h1
  generalize hd : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m']))).1 = d at h2
  obtain ⟨c, rfl⟩ : ∃ c', c = .ask c' := by cases c <;> first | exact ⟨_, rfl⟩ | cases h1
  obtain ⟨d, rfl⟩ : ∃ d', d = .echo d' := by cases d <;> first | exact ⟨_, rfl⟩ | cases h2
  exact (all_next b k a (.message m') fun s' _ k' j hj n A => next_message A rfl _ (node_is b gyreGood k' hj hc)).then
    fun s₁ m₁ a₁ => all_echo b gyreGood (k.mono m₁) a₁ hd hT
/-- All honest members go on to the end of the attempt. -/
theorem Armed.full (hp : Roomy p) {ω : Coins p} {X m s name U r s1 o₁ o₂ o₃ σ}
    (A : Armed H E ω X m s name U r s1 [o₁, o₂, o₃] σ) : ∃ P : List Fq[X], P.map (eval 0) = o₃ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧
      let b := whole ω (.sign name 0 1) (listing #(honest p) X)
      let W : View p := U ++ [.message m, .echoed, .shown o₁, .shown o₂]
      (sharing gyre H E ω b.sid (.dealt b.D b.h :: (W ++ [.told]))).2 = true ∧
      Moved gyre H E ω b (honest p) s (W ++ [.told]) fun s' => ∀ j ∈ honest p,
        (j, b.sid, Statement.shares (.dealt b.D b.h :: W) (P.map (eval (point j)))) ∈ s'.said ∧
          ∃ n, (b.sid, Event.dealt b.D b.h :: W, n) ∈ s'.first := by
  set b := whole ω (.sign name 0 1) (listing #(honest p) X)
  have hq := hp.ok.2.1.trans hp.quorum
  obtain ⟨pth, y, f⟩ := set_path (p := p) H gyreGood rfl (.of (name.rho, E name.rho) name.t) name.t s1 m r (b.task = .keygen)
    (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 (congrArg Prod.fst A.opens)
  have h0 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ := A.node
  have l0 : (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).2 = true := A.locked
  rw [← h0] at pth f
  obtain ⟨h1, h2⟩ := clear_append (H := H) (E := E) (ω := ω) b U [.message m, .echoed, .shown o₁, .shown o₂]
  rw [l0, Bool.true_or] at h2
  replace h1 := h1.trans f
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have low := (node_at b gyreGood A.keyed hj₀ (U ++ [.message m, .echoed, .shown o₁, .shown o₂])).2
  generalize hd : (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂]))).1 = d at h1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases h1
  refine ⟨P, (Plan.tell.inj h1).1, low.1, by rw [sharing_snoc, h2, Bool.true_or], ?_⟩
  exact (drive b gyreGood (hp.quorum.trans (side_le A.here)) hq _ A.keyed A.here pth).then
    fun s' m' a' => all_tell b gyreGood (A.keyed.mono m') a' (Prod.ext hd h2)
variable (H E)
/-- The honest parties reach the last release of an accepted attempt. `signs` ties it to the key and to the batch. -/
theorem released (hp : Roomy p) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (V : View p)
    (r : Ready Fq) (s1 : Vec 5 Fq) (o₁ o₂ : List Fq) (P : List Fq[X]) (σ : Sig), Reached gyre H E ω s ∧
    (finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).run = ([o₁, o₂, P.map (eval 0)], some σ) ∧
    Valid H (name.rho, E name.rho) name.t m σ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧ ∀ j ∉ p.C, (s.stored j name).isSome ∧
      (j, (Task.sign name 0 1, M), Statement.shares (V ++ [.message m, .echoed, .shown o₁, .shown o₂]) (P.map (eval (point j)))) ∈ s.said := by
  obtain ⟨ω, h⟩ := armed H E hp ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A⟩ := h _ (fun _ _ x => x) (.inl (listing_le hp _))
  obtain ⟨o₁, o₂, o₃, rfl⟩ := List.length_eq_three.1 A.three
  obtain ⟨P, rfl, hP, -, s', l', m', -, -, q⟩ := A.full hp
  refine ⟨ω, s', name, _, _ :: U, r, s1, o₁, o₂, P, σ, l.trans l', A.opens, A.valid, hP, fun j hj => ⟨?_, (q j (mem_compl.2 hj)).1⟩⟩
  rw [((A.keyed.mono m') _ _ _ rfl).2 j (mem_compl.2 hj)]; rfl
end Gyre.Engine.Witness
