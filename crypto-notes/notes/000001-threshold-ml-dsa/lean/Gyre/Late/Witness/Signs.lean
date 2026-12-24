import Gyre.Late.Witness.Begin
import Gyre.Keyed.Quantum.Proof.Format
import Gyre.Engine.Proof.ProgressSets
/-! # Witness: an honest run of the late game stores a key and signs -/
noncomputable section
namespace Gyre.Late.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open Gyre.Engine.Witness (honest listing Roomy Path complete batch_ne_lock two_batches key_fits tape_fits realize low together_one set_path)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ} {α : Type}
  {R : Share κ → Prop}

/-- All challenges of the table are 1, and lists of the two kinds of task have unequal digests. -/
structure Plain (F : Format κ) (T : (x : In κ) → x.Out) : Prop where
  draws : ∀ a, NoDraw (F.code a)
  one : ∀ d, T (.challenge d) = Ext.of 1
  apart : ∀ c M o k c' name w B M' o' k', digest F T (.list (.keygen c) M o k) ≠ digest F T (.list (.sign c' name w B) M' o' k')
theorem clear_run (c : Plan Fq[X]) (U V : View p) : (c.run (U ++ V)).1.map (eval 0) = (((c.run U).1.map (eval 0)).run V).1 ∧
    (c.run (U ++ V)).2 = ((c.run U).2 || (((c.run U).1.map (eval 0)).run V).2) := by
  rw [Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Plan.run_append _ U V), congrArg Prod.snd (Plan.run_append _ U V)⟩
/-- A path from the test to the lock. -/
theorem lock_path (pl : Plan Fq[X]) (τ) {c : Circ Fq α} {rest} (e : pl.map (eval 0) = batch τ c rest) (hc : (c.run.1.map List.length).sum ≤ 16 ^ 6) :
    ∃ U : View p, Path False ((pl.run ([] : View p)).1.map (eval 0)) (pl.run ([] : View p)).2 U ∧ (∀ r, .coin r ∈ U → r = Ext.of 1) ∧
      (pl.run U).1.map (eval 0) = rest c.run.2 ∧ (pl.run U).2 = true := by
  obtain ⟨U, h1, h2, h3, h4⟩ := path_one (p := p) (complete τ c rest hc) (batch_ne_lock _ _ _)
  rw [← e, Plan.run_map] at h2 h3
  exact ⟨U, by rw [← e] at h1; exact h1, h4, h3, h2⟩
theorem clear_polys (base task s1) : (onPolys gyre H E ω.1 base task s1).map (eval 0) = programIn gyre H E (size (task, listing base ∅) (honest p))
    (fun i => (s1 i).eval 0) (tapeClear ω.1 (listing base ∅) (honest p) (Engine.Witness.whole ω.1 task (listing base ∅)).h) task :=
  (programIn_eval gyreGood H E _ _ _ _ 0).symm
/-- Key generation on a tape that gives `k`: every honest party stores its true share. -/
theorem makes_key (hp : Roomy p) (hT : Plain F T) (c : κ.Context) (ek : κ.Spare) (d : Digests κ) {o k} (ho : (o.map List.length).sum ≤ 16 ^ 6)
    (hκ : (keyPrepare fun i => tapeClear ω.1 (listing 0 ∅) (honest p) (Engine.Witness.whole ω.1 .keygen (listing 0 ∅)).h (2944 + i)).run = (o, some k)) :
    ∃ s name rho t, ∃ s1 : Vec 5 Fq[X], Later F gyre H E T ω .empty s ∧ s.procs.length = #(honest p) ∧ (rho, t) = (keyFinish E k).run.2 ∧
      (fun i => (s1 i).eval 0) = k.s1 ∧ (∀ i, (s1 i).natDegree ≤ p.f) ∧ (∀ y ∈ s.procs, ∃ M, y.batch.map (·.1) = some (digest F T (.list (.keygen c) M ∅ none))) ∧
      ∀ j ∈ honest p, ∃ x ∈ s.stored j name, (x.rho, x.t, x.s1) = (rho, t, fun i => (s1 i).eval (point j)) := by
  let pl := onPolys gyre H E ω.1 0 .keygen 0
  obtain ⟨U, pU, cU, h1, h2⟩ := lock_path (p := p) pl _ (rest := keyRest E) ((clear_polys 0 .keygen 0).trans (if_pos (hp.key _))) (by rw [hκ]; exact ho)
  rw [hκ, keyRest_eq] at h1
  have pth : Path False ((pl.run U).1.map (eval 0)) (pl.run U).2 ([.echoed, .shown (rhoVec k)] : View p) := by
    rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inr nofun⟩, trivial⟩
  have h3 : (pl.run (U ++ [.echoed, .shown (rhoVec k)])).1.map (eval 0) =
      .show (tVec E k (rhoVec k)) [] fun o' => .store (rhoOf (rhoVec k)) (tOf o') k.s1 := by rw [(clear_run pl U _).1, h1]; rfl
  have low := (fine (F := F) (T := T) (H := H) (E := E) (ω := ω) gyreGood hp (.keygen c) ek d 0 none .keygen 0 (by simp)).low.run
    (U ++ [.echoed, .shown (rhoVec k)])
  generalize hc : (pl.run (U ++ [.echoed, .shown (rhoVec k)])).1 = z at h3
  obtain ⟨v, n, z, rfl⟩ : ∃ v n c', z = .show v n c' := by cases z <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize hd : z (v.map (eval 0)) = y at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, y = .store rho t s1 := by cases y <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  let R (x : Share κ) : Prop := (x.rho, x.t, x.s1) = (rho, t, fun i => (s1 i).eval (point x.party))
  obtain ⟨s₀, l₀, m₀, n₀, o₀, a₀⟩ := begin (Γ := gyre) (H := H) (E := E) (T := T) (ω := ω) (R := R) (s := .empty) hT.draws hp (.keygen c) ek d none pl
    (by have := hp.procs; simp [State.empty]; omega) nofun (fun _ _ x _ e => by simp only [State.named, e]) nofun
  have B := fine (F := F) (T := T) (H := H) (E := E) (ω := ω) gyreGood hp (.keygen c) ek d 0 none .keygen 0 (by simp)
  have K : (whole F T ω (.keygen c) ek d 0 none pl).Runs gyre H E R s₀ := runs gyreGood (.keygen c) ek d 0 none 0 0 0 fun _ _ x _ e => by
    simp only [State.key, e]; ext <;> simp
  obtain ⟨s, l, m, f, a, q⟩ := ((follow hT.draws B hT.one U cU K o₀ a₀ pU).then fun s m f a =>
    follow hT.draws B hT.one _ (by simp) (K.mono m) (o₀.frame f) a pth).then fun s m f a =>
      all_show hT.draws B (K.mono m) (o₀.frame f) hc (fun _ _ _ e _ _ => by rw [hd] at e; cases e; rfl) a
  obtain ⟨name, q⟩ : ∃ name, ∀ j ∈ honest p, (s.stored j name).isSome := ⟨_, q rho t s1 hd⟩
  refine ⟨s, name, rho, t, s1, l₀.trans l, by rw [f.1, n₀]; simp [State.empty], ?_, h4.2.2, ?_, fun y hy => ?_, fun j hj => ?_⟩
  · rw [keyFinish_eq]
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append, h4.1, h4.2.1, h3.1]
  · have : (Plan.show v n z).Low p.f := hc ▸ low
    exact (hd ▸ this.2 _ : (Plan.store rho t s1).Low p.f)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hl : i < (honest p).toList.length := by rw [f.1, n₀] at hi; simpa [State.empty] using hi
    obtain ⟨x, ex, hx⟩ := a (honest p).toList[i] (mem_toList.1 (List.getElem_mem hl))
    simp only [whole, number, zero_add, (nodup_toList _).idxOf_getElem, List.getElem?_eq_getElem hi, Option.some.injEq] at ex
    exact ⟨_, by rw [ex, hx.batch]; rfl⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (q j hj)
    have e : x.party = j := (by simpa using List.find?_some hx : _ ∧ _).1
    exact ⟨x, hx, e ▸ ((m₀.trans m).2 x (List.mem_of_find?_eq_some hx)).resolve_left nofun⟩
variable (H E)
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- Witness. For every hash `H`, ExpandA, key, message and nonces, on such a table the honest parties alone, if they are handed the true sums with no parts
asked for, can store that key, prepare and
check an attempt, open its view on the message, and send shares of the mask. Each process shows the attempt's `D`, and the three vectors that its
own program releases are points of polynomials whose values are the three openings. The stock verifier accepts the signature. -/
theorem signs (hp : Roomy p) (hT : Plain F T) (c : κ.Context) (ek : κ.Spare) (d : Digests κ) (ν : Fin p.procs → κ.Digest) (k : KeyDraw) (m : Bytes) :
    ∃ (ω : Coins p) (s : State κ) (name V : κ.Digest) (U : View p) (r : Ready Fq) (o₁ o₂ : List Fq) (P₁ P₂ P : List Fq[X]) (σ : Sig),
      let rho := k.2.2; let t := image (E rho) k.key; let W := U ++ [.message m, .echoed, .shown o₁, .shown o₂]
      Later F gyre H E T (ω, ν) .empty s ∧
      (finish H (E rho) t (modq k.key.1) r (muOf H (.of (rho, E rho) t) m)).run = ([o₁, o₂, P.map (eval 0)], some σ) ∧ Valid H (rho, E rho) t m σ ∧
      P₁.map (eval 0) = o₁ ∧ P₂.map (eval 0) = o₂ ∧ (∀ Q ∈ [P₁, P₂, P], ∀ x ∈ Q, x.natDegree ≤ p.f) ∧
      ∀ j ∉ p.C, (∃ y ∈ s.stored j name, y.rho = rho ∧ y.t = t) ∧ ∃ x ∈ s.procs, x.party = j ∧ x.job = .sign c name 0 1 ∧
        (Claim.shares V (digest F T (.body (P.map (eval (point j))))), W) ∈ x.said ∧ ∃ z ∈ x.seen, z.rest = W ++ [.told] ∧
        (∃ n, (node gyre H E s x z.D (U ++ [.message m, .echoed])).1 = .show (P₁.map (eval (point j))) [(List.ofFn r.d, m)] n) ∧
        (∃ e n, (node gyre H E s x z.D (U ++ [.message m, .echoed, .shown o₁])).1 = .show (P₂.map (eval (point j))) e n) ∧
        ∃ n, (node gyre H E s x z.D W).1 = .tell (P.map (eval (point j))) n := by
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
  obtain ⟨a, ha⟩ := realize hp.ok.1 fun y => nth (Ψ (fun _ => low, k)).1 (y - 2944)
  obtain ⟨a', ha'⟩ := realize hp.ok.1 fun y => nth (Φ (fun _ => low, δ)).1 (y - 2944)
  obtain ⟨ω, hω⟩ := two_batches hp a a' ∅
  obtain ⟨s₀, name, rho, t, s1, l₀, n₀, e₀, e₁, lo, old, kd⟩ := makes_key (H := H) (E := E) (ω := (ω, ν)) hp hT c ek d ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    rw [ha ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.key _)), Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₀
  let task : Task p := (Job.sign c name 0 1).task k.2.2 (image (E k.2.2) k.key)
  let pl := onPolys gyre H E ω #(honest p) task s1
  have key s' (mo : Mono (fun _ => False) s₀ s') (x : Proc κ) (hj : x.party ∈ honest p) (e : x.job = .sign c name 0 1) :
      s'.key x = (k.2.2, image (E k.2.2) k.key, fun i => (s1 i).eval (point x.party)) := by
    obtain ⟨y, hy, ey⟩ := kd _ hj
    simp only [State.key, e, mo.stored hy, Option.elim_some, ey]
  obtain ⟨s₁, l₁, m₁, -, o₁, a₁⟩ := begin (Γ := gyre) (H := H) (E := E) (T := T) (ω := (ω, ν)) (R := fun _ => False) (s := s₀) hT.draws hp
    (.sign c name 0 1) ek d (some (k.2.2, image (E k.2.2) k.key)) pl (by have := hp.procs; omega)
    (fun _ _ _ _ e i hi => by cases e; obtain ⟨y, hy, -⟩ := kd i hi; rw [hy]; rfl)
    (fun s' mo x hj e => by simp only [State.named, e, key s' mo x hj e])
    fun y hy e => by obtain ⟨M, eM⟩ := old y hy; exact hT.apart _ _ _ _ _ _ _ _ _ _ _ (Option.some.inj (eM.symm.trans e))
  rw [n₀] at o₁ a₁
  have B := fine (F := F) (T := T) (H := H) (E := E) (ω := (ω, ν)) gyreGood hp (.sign c name 0 1) ek d #(honest p) (some (k.2.2, image (E k.2.2) k.key)) task s1 lo
  have K : (whole F T (ω, ν) (.sign c name 0 1) ek d #(honest p) (some (k.2.2, image (E k.2.2) k.key)) pl).Runs gyre H E (fun _ => False) s₁ :=
    runs gyreGood _ ek d _ _ _ _ s1 fun s' mo => key s' (m₁.trans mo)
  let τ := tapeClear ω (listing #(honest p) ∅) (honest p) (Engine.Witness.whole ω task (listing #(honest p) ∅)).h
  have hs : 140021 ≤ size (task, listing #(honest p) ∅) (honest p) := hp.attempt _
  have hB : min 1 ((size (task, listing #(honest p) ∅) (honest p) - 2944) / gyre.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 137077 ≤ _ by omega))
  have hall : (prepareAll gyre (E k.2.2) 1 τ).run = (o', [.ret (some (δ.ready (E k.2.2) r₀.d))]) := by
    have : (fun i : Fin 137077 => τ (2944 + 137077 * 0 + i)) = (Φ (fun _ => low, δ)).1 := funext fun i => by
      rw [show τ _ = _ from ha' ω _ _ (fun i hi => (hω i hi).2) _ (lt_of_lt_of_le (by have := i.2; omega) hs),
        show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (together true 10 [prepare (E k.2.2) fun i : Fin 137077 => τ (2944 + 137077 * 0 + i)]).run = _
    rw [this, together_one _ (by rw [hτ]; exact h10.le), hτ]; rfl
  obtain ⟨U, pU, cU, h1, h2⟩ := lock_path (p := p) pl τ (c := prepareAll gyre (E k.2.2) 1 τ) (rest := fun left => spend gyre H
      (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) (image (E k.2.2) k.key) k.material.s1 0 2 none (readyIn left))
    ((clear_polys (ω := (ω, ν)) _ task s1).trans ((if_pos (show 2944 ≤ _ by omega)).trans (by rw [hB, sign_eq, e₁]))) (by rw [hall]; exact ho')
  rw [hall] at h1
  have hf := finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  obtain ⟨o₁', o₂, o₃, h3⟩ : ∃ a b c, openings r₀.d x = [a, b, c] := List.length_eq_three.1 (by
    unfold outcome at hδ
    dsimp only at hδ
    split at hδ
    · rw [← (Prod.mk.inj hδ).1]; rfl
    · cases (Prod.mk.inj hδ).2)
  rw [h3] at hf
  obtain ⟨pth, y, f⟩ := set_path (p := p) H gyreGood rfl (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) (image (E k.2.2) k.key) k.material.s1 m
    (δ.ready (E k.2.2) r₀.d) False (pl.run U).2 (congrArg Prod.fst hf)
  have h0 : (pl.run U).1.map (eval 0) = spend gyre H _ _ k.material.s1 0 2 none [δ.ready (E k.2.2) r₀.d] := h1
  have g1 := (clear_run pl U [.message m, .echoed]).1
  rw [h0, spend_none _ _ _ _ _ _ 1 (by simp)] at g1
  replace g1 := g1.trans (congrArg Prod.fst (spend_settle (Γ := gyre) H _ _ _ 0 1 (some m) [δ.ready (E k.2.2) r₀.d]))
  obtain ⟨f1, f2⟩ := spend_front gyreGood H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) (image (E k.2.2) k.key) k.material.s1 0 0 m
    (rs := [δ.ready (E k.2.2) r₀.d]) (by simp)
  replace f1 := (congrArg (·.front.1) g1).trans f1
  replace f2 := (congrArg (·.front.2.2) g1).trans f2
  rw [Plan.front_map] at f1 f2
  generalize hw : (pl.run (U ++ [.message m, .echoed])).1 = w at f1 f2
  obtain ⟨v, note, w, rfl⟩ : ∃ v n c', w = .show v n c' := by cases w <;> first | exact ⟨_, _, _, rfl⟩ | cases f1
  obtain rfl : note = [(List.ofFn (δ.ready (E k.2.2) r₀.d).d, m)] :=
    f2.trans ((List.map_singleton (f := fun r => (gyre.pub r, m))).trans (congrArg (fun x => [(x, m)]) (gyre_pub _)))
  rw [← h0] at pth f
  obtain ⟨_, _, sh₁, -⟩ := pth.2.2.1
  obtain ⟨_, _, sh₂, -⟩ := pth.2.2.2.1
  have g2 := (clear_run pl U [.message m, .echoed]).1
  have g3 := (clear_run pl U [.message m, .echoed, .shown o₁']).1
  simp only [Plan.run_cons, Plan.run_nil] at g2 g3
  rw [hw, sh₁] at g2
  rw [sh₂] at g3
  have lw₁ := B.low.run (U ++ [.message m, .echoed])
  have lw₂ := B.low.run (U ++ [.message m, .echoed, .shown o₁'])
  change (pl.run _).1.Low p.f at lw₁ lw₂
  rw [hw] at lw₁
  generalize hv : (pl.run (U ++ [.message m, .echoed, .shown o₁'])).1 = u at g3 lw₂
  obtain ⟨v₂, e₂, u, rfl⟩ : ∃ v n c', u = .show v n c' := by cases u <;> first | exact ⟨_, _, _, rfl⟩ | cases g3
  have h5 := (clear_run pl U [.message m, .echoed, .shown o₁', .shown o₂]).1.trans f
  have lw := B.low.run (U ++ [.message m, .echoed, .shown o₁', .shown o₂])
  change (pl.run _).1.Low p.f at lw
  generalize hd : (pl.run (U ++ [.message m, .echoed, .shown o₁', .shown o₂])).1 = z at h5 lw
  obtain ⟨P, z, rfl⟩ : ∃ v d', z = .tell v d' := by cases z <;> first | exact ⟨_, _, rfl⟩ | cases h5
  obtain rfl := (Plan.tell.inj h5).1
  obtain ⟨s, l, mo, -, a, -⟩ := ((follow hT.draws B hT.one U cU K o₁ a₁ pU).then fun s mo f a =>
    follow hT.draws B hT.one _ (by simp) (K.mono mo) (o₁.frame f) a pth).then fun s mo f a => all_tell hT.draws B (K.mono mo) hd a
  refine ⟨ω, s, name, chain F T (whole F T (ω, ν) (.sign c name 0 1) ek d #(honest p) (some (k.2.2, image (E k.2.2) k.key)) pl).head
    (U ++ [.message m, .echoed, .shown o₁', .shown o₂]), U, _, o₁', o₂, v, v₂, P, σ, l₀.trans (l₁.trans l), hf, ?_,
    (Plan.show.inj g2).1, (Plan.show.inj g3).1, by simpa using ⟨lw₁.1, lw₂.1, lw.1⟩, fun j hj => ⟨?_, ?_⟩⟩
  · have := Main.signs H E _ (Φ (fun _ => low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
    rw [hF] at this
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  · obtain ⟨y, hy, ey⟩ := kd j (mem_compl.2 hj)
    exact ⟨y, (m₁.trans mo).stored hy, congrArg (·.1) ey, congrArg (·.2.1) ey⟩
  · obtain ⟨y, hy, is, said⟩ := a j (mem_compl.2 hj)
    have nd := K s mo j (mem_compl.2 hj) y is.party is.job is.batch is.points
    exact ⟨y, List.mem_of_getElem? hy, is.party, is.job, said, _, is.seen, rfl,
      ⟨_, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval (point j))) hw)⟩,
      ⟨_, _, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval (point j))) hv)⟩,
      _, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval (point j))) hd)⟩
open Keyed Keyed.Typed Keyed.Typed.Lifted in
/-- Witness. The format of the typed party has such a table. Most digests of this table are 0, so its run has collisions. -/
theorem plain_typed (p : Setup) (π : Primitives) (mat) : ∃ T, Plain (format (p := p) (π := π) mat) T := by
  refine ⟨fun
    | .hash (.task (.sign ..) ..) => 1 | .hash (.list a ..) => a | .hash _ => 0 | .kappa .. => 0 | .challenge _ => Ext.of 1
    | .stream .. => 0 | .pad .. => 0, fun a => ?_, fun _ => rfl, fun c M o k c' name w B M' o' k' e => ?_⟩
  · rcases a with ⟨_ | _, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _ <;>
      simp [format, call, NoDraw, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.pure_eq]
  · have : (0 : Digest) = 1 := by cases k <;> cases k' <;> exact e
    exact absurd (congrFun this 0) (by decide)
open Keyed.Typed.Lifted in
/-- Witness. The format of the typed party meets the laws, with 3 calls for a datum and `(N + 1)^2 + 2` names in an input. -/
theorem format_ok (p : Setup) (π : Keyed.Primitives) (mat) : ∃ names, (format (p := p) (π := π) mat).Ok names 3 ((p.N + 1) ^ 2 + 2) := formats p π mat
end Gyre.Late.Witness
