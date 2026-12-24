import Gyre.Band.Engine.Witness.Key
import Gyre.Engine.Witness.Armed
import Gyre.Band.Circuit.Witness
import Gyre.Band.Circuit.Main
/-! # Witness: an honest run stores a key and signs -/
noncomputable section
namespace Gyre.Band.Engine.Witness
open Common Gyre.Engine Gyre.Engine.Witness Classical Finset Polynomial
open Gyre.Circuit (Circ KeyDraw keyPrepare keyFinish Material nth nth_val)
open Gyre.Band (Masks shown signature Shown)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- Room for a key and for one attempt with wide masks. -/
structure RoomyB (p : Setup) : Prop where
  room : Roomy p
  attempt : ∀ n, 158703 ≤ min p.rows (p.used (some 1) n) * (#(honest p) - p.f)
theorem tape_fits (A : Mat) : ∃ o r, (Band.Circuit.prepare A fun _ => Gyre.Circuit.Witness.low).run = (o, some r) ∧
    o.length = 10 ∧ (o.map List.length).sum ≤ 16 ^ 6 := by
  obtain ⟨h, hf⟩ := Band.Circuit.Witness.fits_low
  exact ⟨_, _, Band.Circuit.prepare_run A hf, rfl, by simp [Band.Circuit.openL, Gyre.Circuit.lateOpenings, Gyre.Circuit.block]⟩
/-- All honest members of a signing batch have locked with one attempt, which the message `m` makes an accepted one. -/
structure Armed (ω : Coins p) (X : Finset (Party p)) (m : Bytes) (s : State p) (name : Name p) (U : View p) (r : Band.Circuit.Ready Fq)
    (s1 : Vec 5 Fq) (os : List (List Fq)) (σ : Sig) : Prop where
  disclosed : s.disclosed = []
  keyed : Keyed band H E ω (.sign name 0 1) (honest p) s
  here : At (listing #(honest p) X) s (honest p) ((whole ω (.sign name 0 1) (listing #(honest p) X)).proc U)
  node : (sharing band H E ω (.sign name 0 1, listing #(honest p) X)
    (.dealt (honest p) (whole ω (.sign name 0 1) (listing #(honest p) X)).h :: U)).1.map (eval 0) =
      spend band H (.of (name.rho, E name.rho) name.t) name.t s1 0 2 none [r]
  locked : (sharing band H E ω (.sign name 0 1, listing #(honest p) X)
    (.dealt (honest p) (whole ω (.sign name 0 1) (listing #(honest p) X)).h :: U)).2 = true
  opens : (band.finish H (E name.rho) name.t s1 r (muOf H (.of (name.rho, E name.rho) name.t) m)).run = (os, some σ)
  four : os.length = 4
  valid : Valid H (name.rho, E name.rho) name.t m σ
theorem opened_of {t : Vec 6 Fq} {c : Fin 256 → ℤ} {d : Vec 6 Fq} {v : Online.View} {m : Masks}
    (h : (shown t c d v m).2.2 ≠ none) : (shown t c d v m).2.1 ≠ none := by
  unfold shown at h ⊢
  dsimp only at h ⊢
  split_ifs at h with h'
  · obtain ⟨o, ho, -⟩ := h'
    rw [ho]; exact Option.some_ne_none o
  · exact absurd rfl h
theorem openings_four {d : Vec 6 Fq} {x : Shown} (h2 : x.2.2 ≠ none) (h1 : x.2.1 ≠ none) :
    (Band.Circuit.openings d x).length = 4 := by
  obtain ⟨v, o, m⟩ := x
  obtain ⟨o, rfl⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 h2
  rfl
attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
theorem armedAt (hp : RoomyB p) (k : KeyDraw) (X) (m : Bytes) : ∃ ω : Coins p, ∀ Nx : State p → State p → Prop,
    (∀ s s', Next band H E ω s s' → Nx s s') →
    (#{i | (listing (p := p) #(honest p) X i).isSome} ≤ p.T + p.f ∨ ∀ s s', Deals ω s s' → Nx s s') →
    ∃ s name U r s1 os σ, Relation.ReflTransGen Nx ⟨[], [], [], [], []⟩ s ∧ Armed H E ω X m s name U r s1 os σ ∧
      name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key ∧ s1 = modq k.key.1 := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Gyre.Circuit.Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  have hκ := hΨ (fun _ => Gyre.Engine.Witness.low) k
  rw [hk₀] at hκ
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Band.accepted H (E k.2.2) k.key r₀.d mu (Gyre.Circuit.size_key k).1 (Gyre.Circuit.size_key k).2
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Gyre.Circuit.Witness.low) δ
  rw [hr₀] at hτ
  obtain ⟨c, hc⟩ := realize hp.room.ok.1 fun y => nth (Ψ (fun _ => Gyre.Engine.Witness.low, k)).1 (y - 2944)
  obtain ⟨c', hc'⟩ := realize hp.room.ok.1 fun y => nth (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 (y - 2944)
  obtain ⟨ω, hω⟩ := two_batches hp.room c c' X
  refine ⟨ω, fun Nx hN hX => ?_⟩
  obtain ⟨s₀, name, l₀, n₀, d₀, e₀, e₁, kd⟩ := makes_key' (H := H) (E := E) (ω := ω) hp.room ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    rw [hc ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.room.key _)), Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₀
  obtain ⟨s₁, l₁, m₁, -, a₁⟩ := begin (s := s₀) hN (.sign name 0 1) X hp.room.quorum (by have := hp.room.procs; omega)
    (fun _ _ _ e i hi => by rw [((kd 0 1) _ _ _ e).2 i hi]; rfl) (n₀ ▸ hX)
  rw [n₀] at a₁
  set b := Witness.whole ω (.sign name 0 1) (listing #(honest p) X)
  have hs : 158703 ≤ size b.sid b.D := hp.attempt _
  have hB : min 1 ((size b.sid b.D - 2944) / band.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 155759 ≤ _ by omega))
  have hall : (prepareAll band (E name.rho) 1 (tapeClear ω b.M b.D b.h)).run = (o', [.ret (some (δ.ready (E k.2.2) r₀.d))]) := by
    have : (fun i : Fin 155759 => tapeClear ω b.M b.D b.h (2944 + 155759 * 0 + i)) = (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 :=
      funext fun i => by
        rw [show tapeClear ω b.M b.D b.h _ = _ from hc' ω _ _ (fun i hi => (hω i hi).2) _ (lt_of_lt_of_le (by have := i.2; omega) hs),
          show 2944 + 155759 * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (together true 10 [Band.Circuit.prepare (E name.rho) fun i : Fin 155759 => tapeClear ω b.M b.D b.h (2944 + 155759 * 0 + i)]).run = _
    rw [this, e₂, together_one _ (by rw [hτ]; exact h10.le), hτ]; rfl
  obtain ⟨U, ⟨s, l, m₂, -, a, -⟩, h1, h2⟩ := to_lock' (H := H) (E := E) hp.room b ((kd 0 1).mono m₁) a₁
    (c := prepareAll band (E name.rho) 1 (tapeClear ω b.M b.D b.h)) (rest := fun left => spend band H
      (.of (name.rho, E name.rho) name.t) name.t k.material.s1 0 2 none (readyIn left)) (by
      refine (if_pos (show 2944 ≤ size b.sid b.D by omega)).trans ?_
      rw [hB, sign_eq, ← e₁]; rfl) (by rw [hall]; exact ho')
  rw [hall] at h1
  have hf := Band.Circuit.finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  have hxy := hδ
  unfold Band.Circuit.outcome at hxy
  dsimp only at hxy
  obtain ⟨hy1, hy2⟩ := Prod.mk.inj hxy
  have hacc : x.2.2 ≠ none := fun hn => by
    rw [hy1, signature, hn] at hy2
    exact absurd hy2 (by simp)
  have h4 : (Band.Circuit.openings r₀.d x).length = 4 := openings_four hacc (by
    rw [← hy1] at hacc ⊢
    exact opened_of hacc)
  have hf' : (band.finish H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1) (δ.ready (E k.2.2) r₀.d) mu).run =
      (Band.Circuit.openings r₀.d x, some σ) := by
    show (atLeast 3 _).run = _
    rw [atLeast_run, hf, h4]; simp
  refine ⟨s, name, U, _, _, _, σ, (Relation.ReflTransGen.mono hN _ _ l₀).trans (l₁.trans (.mono hN _ _ l)),
    ⟨(m₁.trans m₂).disclosed.trans d₀, (kd 0 1).mono (m₁.trans m₂), a, h1, h2, by rw [e₂, e₃]; exact hf', h4, ?_⟩, e₂, e₃, rfl⟩
  have := Band.Circuit.Main.signs H E _ (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
  rw [hF] at this
  rw [e₂, e₃]
  exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
theorem armed (hp : RoomyB p) (X) (m : Bytes) : ∃ ω : Coins p, ∀ Nx : State p → State p → Prop,
    (∀ s s', Next band H E ω s s' → Nx s s') →
    (#{i | (listing (p := p) #(honest p) X i).isSome} ≤ p.T + p.f ∨ ∀ s s', Deals ω s s' → Nx s s') →
    ∃ s name U r s1 os σ, Relation.ReflTransGen Nx ⟨[], [], [], [], []⟩ s ∧ Armed H E ω X m s name U r s1 os σ :=
  let ⟨ω, h⟩ := armedAt H E hp (0, 0, 0) X m
  ⟨ω, fun Nx a b => let ⟨s, name, U, r, s1, os, σ, l, A, _⟩ := h Nx a b; ⟨s, name, U, r, s1, os, σ, l, A⟩⟩
theorem set_path3 {Γ : Suite} (G : Γ.Good) (hj : Γ.joint = 3) (pk t s1 m) (r : Γ.Ready Fq) {o₁ o₂ o₃ o₄} (key l)
    (h : (Γ.finish H pk.A t s1 r (muOf H pk m)).run.1 = [o₁, o₂, o₃, o₄]) :
    Path key (spend Γ H pk t s1 0 2 none [r]) l ([.message m, .echoed, .shown o₁, .shown o₂, .shown o₃] : View p) ∧
    ∃ y, ((spend Γ H pk t s1 0 2 none [r]).run ([.message m, .echoed, .shown o₁, .shown o₂, .shown o₃] : View p)).1 = .tell o₄ y := by
  obtain ⟨t1, t2⟩ := set_true (p := p) G H pk t s1 0 0 m (rs := [r]) (by simp)
  rw [show setRuns Γ H pk t s1 0 m [r] = [[o₁, o₂, o₃, o₄]] by simp [setRuns, h], hj] at t1 t2
  have g : ((Plan.ask fun m => Plan.echo (spend Γ H pk t s1 0 1 (some m) [r])).after (.message m : Event p)).1.after
      (.echoed : Event p) = (spend Γ H pk t s1 0 (0 + 1) (some m) [r], false) := spend_settle ..
  generalize spend Γ H pk t s1 0 (0 + 1) (some m) [r] = c at t1 t2 g
  have f0 : c.front = (3, o₁, [(Γ.pub r, m)]) := by simpa [joined, Plan.run_nil] using (t1 0 (by decide)).2
  have f1 : (c.after (.shown o₁ : Event p)).1.front = (3, o₂, []) := by
    simpa [joined, Plan.run_cons, Plan.run_nil] using (t1 1 (by decide)).2
  have f2 : ((c.after (.shown o₁ : Event p)).1.after (.shown o₂ : Event p)).1.front = (3, o₃, []) := by
    simpa [joined, List.range_succ, Plan.run_cons, Plan.run_nil] using (t1 2 (by decide)).2
  obtain ⟨y, f3⟩ : ∃ y, (((c.after (.shown o₁ : Event p)).1.after (.shown o₂ : Event p)).1.after (.shown o₃ : Event p)).1 =
      .tell o₄ y := ⟨_, by simpa [joined, List.range_succ, Plan.run_cons, Plan.run_nil] using congrArg Prod.fst t2⟩
  rw [spend_none _ _ _ _ _ _ 1 (by simp)]
  refine ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩, y, ?_⟩
  · rw [g]
    exact ⟨fit_show f0 (by rw [f1]; simp), fit_show f1 (by rw [f2]; simp), fit_show f2 (by rw [f3]; simp [Plan.front]), trivial⟩
  · simp only [Plan.run_cons, Plan.run_nil, g, f3]
variable {H E}
/-- All honest members go on to the end of the attempt. -/
theorem Armed.full (hp : RoomyB p) {ω : Coins p} {X m s name U r s1 o₁ o₂ o₃ o₄ σ}
    (A : Armed H E ω X m s name U r s1 [o₁, o₂, o₃, o₄] σ) : ∃ P : List Fq[X], P.map (eval 0) = o₄ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧
      let b := Witness.whole ω (.sign name 0 1) (listing #(honest p) X)
      let W : View p := U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]
      (sharing band H E ω b.sid (.dealt b.D b.h :: (W ++ [.told]))).2 = true ∧
      Moved band H E ω b (honest p) s (W ++ [.told]) fun s' => ∀ j ∈ honest p,
        (j, b.sid, Statement.shares (.dealt b.D b.h :: W) (P.map (eval (point j)))) ∈ s'.said ∧
          ∃ n, (b.sid, Event.dealt b.D b.h :: W, n) ∈ s'.first := by
  set b := Witness.whole ω (.sign name 0 1) (listing #(honest p) X)
  have hq := hp.room.ok.2.1.trans hp.room.quorum
  obtain ⟨pth, y, f⟩ := set_path3 (p := p) H good rfl (.of (name.rho, E name.rho) name.t) name.t s1 m r (b.task = .keygen)
    (sharing band H E ω b.sid (.dealt b.D b.h :: U)).2 (congrArg Prod.fst A.opens)
  have h0 : (sharing band H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ := A.node
  have l0 : (sharing band H E ω b.sid (.dealt b.D b.h :: U)).2 = true := A.locked
  rw [← h0] at pth f
  obtain ⟨h1, h2⟩ := clear_append' (H := H) (E := E) (ω := ω) b U [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]
  rw [l0, Bool.true_or] at h2
  replace h1 := h1.trans f
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have low := (node_at b good A.keyed hj₀ (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])).2
  generalize hd : (sharing band H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃]))).1 = d
    at h1 low
  obtain ⟨P, d, rfl⟩ : ∃ v d', d = .tell v d' := by cases d <;> first | exact ⟨_, _, rfl⟩ | cases h1
  refine ⟨P, (Plan.tell.inj h1).1, low.1, by rw [sharing_snoc, h2, Bool.true_or], ?_⟩
  exact Moved.then' (drive b good (hp.room.quorum.trans (side_le A.here)) hq _ A.keyed A.here pth)
    fun s' m' a' => all_tell b good (A.keyed.mono m') a' (Prod.ext hd h2)
variable (H E)
/-- Witness. For every hash, ExpandA, key and message, the honest parties alone can store that key, prepare and check an attempt
with wide masks, open its view and its band on the message, and send shares of the mask. The attempt is the one that the batch
holds, and its four opened vectors give a signature that the stock verifier accepts. The engine's own oracles answer freely at
each move. -/
theorem signs (hp : RoomyB p) (k : KeyDraw) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (V : View p)
    (r : Band.Circuit.Ready Fq) (o₁ o₂ o₃ : List Fq) (P : List Fq[X]) (σ : Sig), Reached band H E ω s ∧
    name.rho = k.2.2 ∧ name.t = image (E k.2.2) k.key ∧
    (sharing band H E ω (.sign name 0 1, M) V).1.map (eval 0) =
      spend band H (.of (name.rho, E name.rho) name.t) name.t (modq k.key.1) 0 2 none [r] ∧
    (band.finish H (E name.rho) name.t (modq k.key.1) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run =
      ([o₁, o₂, o₃, P.map (eval 0)], some σ) ∧
    Valid H (name.rho, E name.rho) name.t m σ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧ ∀ j ∉ p.C, (s.stored j name).isSome ∧
      (j, (Task.sign name 0 1, M), Statement.shares (V ++ [.message m, .echoed, .shown o₁, .shown o₂, .shown o₃])
        (P.map (eval (point j)))) ∈ s.said := by
  obtain ⟨ω, h⟩ := armedAt H E hp k ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A, e₁, e₂, rfl⟩ := h _ (fun _ _ x => x) (.inl (listing_le hp.room _))
  obtain ⟨o₁, o₂, o₃, o₄, rfl⟩ : ∃ a b c d, os = [a, b, c, d] := by
    match os, A.four with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨P, rfl, hP, -, s', l', m', -, -, q⟩ := A.full hp
  refine ⟨ω, s', name, _, _ :: U, r, o₁, o₂, o₃, P, σ, l.trans l', e₁, e₂, A.node, A.opens, A.valid, hP,
    fun j hj => ⟨?_, (q j (mem_compl.2 hj)).1⟩⟩
  rw [((A.keyed.mono m') _ _ _ rfl).2 j (mem_compl.2 hj)]; rfl

/-- Room at three of four, three of five and 17 of 25, as in the witness for short masks, with longer dealings. -/
abbrev four : Setup := ⟨4, 3, 1, 79352, 6, {3}, fun _ _ => 79352⟩
abbrev five : Setup := ⟨5, 3, 1, 52901, 8, {4}, fun _ _ => 52901⟩
abbrev large : Setup := ⟨25, 17, 8, 17634, 34, {17, 18, 19, 20, 21, 22, 23, 24}, fun _ _ => 17634⟩
theorem roomy_four : RoomyB four := by
  have : #(honest four) = 3 := by decide
  exact ⟨⟨by unfold Setup.Ok; decide, this.ge, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩, fun _ => by rw [this]; simp⟩
theorem roomy_five : RoomyB five := by
  have : #(honest five) = 4 := by decide
  exact ⟨⟨by unfold Setup.Ok; decide, by rw [this]; decide, by rw [this]; decide, by rw [this],
    fun _ => by rw [this]; simp, fun _ => by rw [this]; simp⟩, fun _ => by rw [this]; simp⟩
theorem roomy_large : RoomyB large := by
  have : #(honest large) = 17 := by decide
  exact ⟨⟨by unfold Setup.Ok; decide, this.ge, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩, fun _ => by rw [this]; simp⟩
end Gyre.Band.Engine.Witness
