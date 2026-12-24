import Gyre.Records.Late.Witness.Key
import Gyre.Engine.Witness.Armed
import Gyre.Engine.Proof.ProgressSets
/-! # Witness: an honest run of the late game makes a key, moves it and signs -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Engine (prepareAll spend readyIn together sign_eq spend_none spend_settle spend_front gyre_pub)
open Gyre.Engine.Witness (Path key_fits tape_fits low together_one set_path)
open Gyre.Reshare (Task tapeClear)
open Gyre.Reshare.Witness (honest mem_honest listing Roomy realize two_batches)
variable {p : Setup} {κ : Kinds p} {F : Format κ} (H : Bytes → Out) (E : Rho → Mat) {T : (x : In κ) → x.Out}

/-- Three contexts: one makes a key, one moves it, and one signs in the committee that took it. Both committees are within their bounds and have
honest quorums, dealings are long enough, and `d` and `d'` are digests for the headers of the two committees. -/
structure Scene (F : Format κ) (c₁ c₂ c₃ : κ.Context) (d d' : Digests κ) : Prop where
  old : κ.com c₂ = κ.com c₁
  new : κ.com c₃ = κ.next c₂
  good : F.good (.keygen c₁) ∧ ∀ a, F.good (.reshare c₂ a) ∧ F.good (.sign c₃ a 0 1)
  key : Roomy (κ.com c₁) (κ.setting c₁ 0) 14488
  move : Roomy (κ.com c₂) (κ.setting c₂ (2 * (κ.next c₂).f + 2)) (1280 * (κ.next c₂).f)
  sign : Roomy (κ.com c₃) (κ.setting c₃ 3) 140021
  degree : 1 ≤ (κ.com c₁).f ∧ 1 ≤ (κ.com c₃).f
  fit : (κ.com c₁).Fit ∧ (κ.com c₃).Fit
  procs : 2 * #(honest (κ.com c₁)) + #(honest (κ.com c₃)) ≤ p.procs
  sized : κ.sized #(honest (κ.com c₁)) d ∧ κ.sized #(honest (κ.com c₃)) d'
attribute [local irreducible] prepare keyPrepare keyFinish finish outcome in
/-- Witness. For every hash `H`, ExpandA, key, message and nonces, on such a table the honest parties alone, if they are handed the true sums with no parts
asked for, can make that key in one committee and
move it to another. There each honest member stores a share under the moved path, and the key is still protected. They prepare and check an
attempt, open its view on the message, and send shares of the mask. Each process shows the attempt's `D`, and the three vectors that its
own program releases are points of polynomials whose values are the three openings. The stock verifier accepts the signature. -/
theorem signs (hT : Plain F T) {c₁ c₂ c₃ : κ.Context} {d d' : Digests κ} (S : Scene F c₁ c₂ c₃ d d') (ek : κ.Spare)
    (ν : Fin p.procs → κ.Digest) (k : KeyDraw) (m : Bytes) :
    ∃ (ω : Coins p) (s : State κ) (a : Line κ) (V : κ.Digest) (U : View p) (r : Ready Fq) (o₁ o₂ : List Fq) (P₁ P₂ P : List Fq[X]) (σ : Sig),
      let rho := k.2.2; let t := image (E rho) k.key; let W := U ++ [.message m, .echoed, .shown o₁, .shown o₂]; let c := κ.com c₃
      Later F gyre H E T (ω, ν) .empty s ∧ (∃ name name' sid sid' V V', a = .moved name' (.born name c₁ sid V rho t) c₂ sid' V') ∧
      a.Fit ∧ s.Protects a.root ∧
      (finish H (E rho) t (modq k.key.1) r (muOf H (.of (rho, E rho) t) m)).run = ([o₁, o₂, P.map (eval 0)], some σ) ∧ Valid H (rho, E rho) t m σ ∧
      P₁.map (eval 0) = o₁ ∧ P₂.map (eval 0) = o₂ ∧ (∀ Q ∈ [P₁, P₂, P], ∀ x ∈ Q, x.natDegree ≤ c.f) ∧
      ∀ j ∈ honest c, (∃ y ∈ s.stored j a.name, y.line = a) ∧ ∃ x ∈ s.procs, x.party = j ∧ x.job = .sign c₃ a.name 0 1 ∧ x.line = some a ∧
        (Claim.shares V (digest F T (.body (P.map (eval (c.point j))))), W) ∈ x.said ∧ ∃ z ∈ x.seen, z.rest = W ++ [.told] ∧
        (∃ n, (node gyre H E s x z.D (U ++ [.message m, .echoed])).1 = .show (P₁.map (eval (c.point j))) [(List.ofFn r.d, m)] n) ∧
        (∃ e n, (node gyre H E s x z.D (U ++ [.message m, .echoed, .shown o₁])).1 = .show (P₂.map (eval (c.point j))) e n) ∧
        ∃ n, (node gyre H E s x z.D W).1 = .tell (P.map (eval (c.point j))) n := by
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
  have procs := S.procs
  obtain ⟨u, ha⟩ := realize (κ.com c₁) S.key.ok fun y => nth (Ψ (fun _ => low, k)).1 (y - 2944)
  obtain ⟨u', ha'⟩ := realize (κ.com c₃) S.sign.ok fun y => nth (Φ (fun _ => low, δ)).1 (y - 2944)
  obtain ⟨ω, hω, hω'⟩ := two_batches (κ.com c₁) (κ.com c₃) (#(honest (κ.com c₁)) + #(honest (κ.com c₁))) (by omega) (by omega) u u'
  obtain ⟨s₀, sid, V₀, rho, t, s0, h₀, n₀, e₀, e₁, old, disk, gifts⟩ := makes_key (Γ := gyre) (H := H) (E := E) (ω := (ω, ν)) gyreGood hT
    ⟨S.good.1, S.key.ok, S.degree.1, nofun, nofun⟩ S.key (by omega) ek S.sized.1 ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    refine (ha ω _ _ rfl hω _ (lt_of_lt_of_le (show 2944 + i.val < 14488 by have := i.2; omega) (size_ge (job := .keygen c₁) S.key none 0))).trans ?_
    rw [Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₀
  rw [← S.old] at h₀
  obtain ⟨s₀', name, sid', V', s1, h, n₁, z⟩ := Holds.moves (c := c₂) gyreGood hT h₀
    ⟨(S.good.2 _).1, S.move.ok, (S.old ▸ S.degree.1 : 1 ≤ (κ.com c₂).f), fun _ _ e => (Job.reshare.inj e).1 ▸ S.new ▸ S.sign.ok,
      fun _ => ⟨_, rfl, S.old.symm⟩⟩ S.move (S.old ▸ S.fit.1) (S.new ▸ S.fit.2) (by rw [n₀, S.old]; omega) ek (S.old ▸ S.sized.1) old rfl disk gifts
  rw [n₀, S.old] at n₁
  rw [← S.new] at h
  set a : Line κ := .moved name _ c₂ sid' V' with ea
  replace e₁ : (fun i => (s1 i).eval 0) = k.material.s1 := (funext z).trans e₁
  let job : Job κ := .sign c₃ a.name 0 1
  let base := #(honest (κ.com c₁)) + #(honest (κ.com c₁))
  let pl := onPolys gyre H E ω job (some a) base s1
  let R : Rule κ := ⟨fun _ => False, fun _ => False⟩
  obtain ⟨k₁, k₂⟩ := h.lined (R := R) (job := job) rfl
  obtain ⟨s₁, l₁, m₁, -, -, o₁, a₁⟩ := begin (Γ := gyre) (H := H) (E := E) (T := T) (ω := (ω, ν)) (R := R) (s := s₀') (job := job) (L := some a) hT.draws
    ⟨(S.good.2 _).2, S.sign.ok, S.degree.2, nofun, fun _ => ⟨_, rfl, h.com⟩⟩ S.sign.quorum S.sign.cap ek d' pl S.sized.2
    (by rw [n₁]; show _ + #(honest (κ.com c₃)) ≤ _; omega) k₁ (h.new hT (job := job) (by simp [job, tag]) _ _ _)
  rw [n₁] at o₁ a₁
  have B := fine (F := F) (T := T) (H := H) (E := E) (ω := (ω, ν)) gyreGood (job := job) S.sign nofun (some a) ek d' base h.low
    (card_pos.1 (by have := S.sign.ok.2.1.trans S.sign.quorum; show 0 < #(honest (κ.com c₃)); omega))
  have K : (whole F T (ω, ν) job (some a) ek d' base pl).Runs gyre H E R s₁ := (runs gyreGood job (some a) ek d' base s1 k₂).mono m₁
  let τ := tapeClear ω (task job (some a), listing job.com base) (honest job.com) (twin ω job (some a) base).h
  have hs := size_ge (job := job) S.sign (some a) base
  have hB : min 1 ((Reshare.size (task job (some a), listing job.com base) (honest job.com) - 2944) / gyre.len) = 1 :=
    min_eq_left ((Nat.le_div_iff_mul_le (by decide)).2 (show 1 * 137077 ≤ _ by omega))
  have hall : (prepareAll gyre (E k.2.2) 1 τ).run = (o', [.ret (some (δ.ready (E k.2.2) r₀.d))]) := by
    have : (fun i : Fin 137077 => τ (2944 + 137077 * 0 + i)) = (Φ (fun _ => low, δ)).1 := funext fun i => by
      rw [show τ _ = _ from ha' ω _ _ rfl hω' _ (lt_of_lt_of_le (by have := i.2; omega) hs),
        show 2944 + 137077 * 0 + i.val - 2944 = i.val by omega, nth_val]
    show (together true 10 [prepare (E k.2.2) fun i : Fin 137077 => τ (2944 + 137077 * 0 + i)]).run = _
    rw [this, together_one _ (by rw [hτ]; exact h10.le), hτ]; rfl
  obtain ⟨U, pU, cU, h1, h2⟩ := lock_path (p := p) pl τ (c := prepareAll gyre (E k.2.2) 1 τ) (rest := fun left => spend gyre H
      (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) (image (E k.2.2) k.key) k.material.s1 0 2 none (readyIn left))
    ((clear_polys (ω := (ω, ν)) gyreGood job (some a) base s1).trans ((if_pos (show 2944 ≤ _ by omega)).trans (by rw [hB, sign_eq, e₁]; rfl))) (by rw [hall]; exact ho')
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
  change (pl.run _).1.Low (κ.com c₃).f at lw₁ lw₂
  rw [hw] at lw₁
  generalize hv : (pl.run (U ++ [.message m, .echoed, .shown o₁'])).1 = u at g3 lw₂
  obtain ⟨v₂, e₂, u, rfl⟩ : ∃ v n c', u = .show v n c' := by cases u <;> first | exact ⟨_, _, _, rfl⟩ | cases g3
  have h5 := (clear_run pl U [.message m, .echoed, .shown o₁', .shown o₂]).1.trans f
  have lw := B.low.run (U ++ [.message m, .echoed, .shown o₁', .shown o₂])
  change (pl.run _).1.Low (κ.com c₃).f at lw
  generalize hd : (pl.run (U ++ [.message m, .echoed, .shown o₁', .shown o₂])).1 = z at h5 lw
  obtain ⟨P, z, rfl⟩ : ∃ v d', z = .tell v d' := by cases z <;> first | exact ⟨_, _, rfl⟩ | cases h5
  obtain rfl := (Plan.tell.inj h5).1
  obtain ⟨s, l, mo, -, a', -⟩ := ((follow (ω := (ω, ν)) hT.draws B hT.one U cU (.inl nofun) K o₁ a₁ pU).then fun s mo f a =>
    follow hT.draws B hT.one _ (by simp) (.inl nofun) (K.mono mo) (o₁.frame f) a pth).then fun s mo f a => all_tell hT.draws B (K.mono mo) nofun hd a
  have mm := m₁.trans mo
  refine ⟨ω, s, a, chain F T (whole F T (ω, ν) job (some a) ek d' base pl).head
    (U ++ [.message m, .echoed, .shown o₁', .shown o₂]), U, _, o₁', o₂, v, v₂, P, σ, h.later.trans (l₁.trans l), ⟨_, _, _, _, _, _, rfl⟩,
    ⟨S.fit.1, S.new ▸ S.fit.2⟩, fun y hy c n e _ _ _ _ => (mm.first y hy).elim (h.safe y) id c n e, hf, ?_,
    (Plan.show.inj g2).1, (Plan.show.inj g3).1, by simpa using ⟨lw₁.1, lw₂.1, lw.1⟩, fun j hj => ⟨⟨_, mm.stored (h.stored j hj), rfl⟩, ?_⟩⟩
  · have := Main.signs H E _ (Φ (fun _ => low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
    rw [hF] at this
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  · obtain ⟨y, hy, is, said⟩ := a' j hj
    have nd := K s mo j hj y is.party is.job is.line is.batch is.points
    exact ⟨y, List.mem_of_getElem? hy, is.party, is.job, is.line, said, _, is.seen, rfl,
      ⟨_, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval ((κ.com c₃).point j))) hw)⟩,
      ⟨_, _, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval ((κ.com c₃).point j))) hv)⟩,
      _, (congrArg Prod.fst (nd _)).trans (congrArg (Plan.map (eval ((κ.com c₃).point j))) hd)⟩
end Gyre.Records.Late.Witness
