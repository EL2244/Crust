import Refine.Glaze.Statement.AsCode
import Refine.Glaze.Proof.Crate.Agree
import Refine.Glaze.Proof.Crate.Own
import Refine.Glaze.Proof.Joined
import Refine.Glaze.Proof.Once
/-! # The code replies as the signer of the game -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Function glaze
open Common (Bytes)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem hosts : Hosts := by
  intro Y K g dealt i S s
  have one {K : Funs Y} (s : Hosted Y) (x : Request) (seed B σ) (n : ∀ m, x ≠ .commit m) : (runsTold K g dealt i S x seed B σ s).map
      (fun z => (z.1, z.2.signers i S)) = .pure (seen (s.signers i S) (wholeStep (K.X g B) (dealt i) i S σ (x.call (str seed)))) := by
    unfold runsTold wholeStep
    dsimp only
    rw [if_neg (by cases x <;> first | exact (n _ rfl).elim | exact nofun), if_neg (by cases x <;> first | exact (n _ rfl).elim | exact nofun),
      PMF.pure_map, PMF.pure_map]
    generalize Signer.step _ _ _ σ _ = r
    rcases r with _ | ⟨y, σ'⟩ <;> simp [seen]
  refine ⟨fun x seed B σ n => one s x seed B σ (by rintro _ rfl; exact n rfl), fun h x a n => ?_⟩
  cases x with
  | start | answer => exact (n rfl).elim
  | commit m =>
    unfold hostWhole wholeStep
    dsimp only [Request.call]
    rw [if_neg (not_not.2 a), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun seed => ?_)
    dsimp only [comp]
    simp only [↓reduceIte]
    generalize Signer.step _ _ _ (s.signers i S) _ = r
    rcases r with _ | ⟨y, σ'⟩ <;> simp [seen]
  | _ =>
    unfold hostWhole hostBytes hostTold
    dsimp only
    rw [if_neg (not_not.2 a), PMF.map_bind]
    exact congrArg _ (funext fun seed => one _ _ seed 0 _ nofun)

theorem asCode : AsCode := by
  intro _ g A K Z a hw m ok inside pr ea hr per fit
  have S := Glaze.joined g A _ K Z hw m ok inside pr
  obtain ⟨ρ₁, h₁, A₁, e₁, st, h⟩ := sameAsOwn g A K Z a m ea hr per fit
  refine ⟨?_, fun ρ hρ t₀ n₀ A' e Δ rules heavy shape L C n Qr => ?_⟩
  · have same := sameRows a ea _ hr
    rw [m.derived, spec_ok] at same
    obtain ⟨ρ, hρ, sizes, -⟩ := same
    exact ⟨ρ, hρ, congrArg (·.1) sizes, congrArg (·.2.1) sizes⟩
  intro Y F T B s i U X H
  have hH : X.H = cshake := by simp only [X, Funs.over, Outer.over, curry_uncurry]
  obtain rfl := eq_of_heq (e₁.symm.trans e)
  obtain rfl : ρ = ρ₁ := Eq.symm <| by
    have pos : ∀ ρ ∈ rows, 0 < ρ.N := by simp [rows]
    have apart : (rows.map fun ρ => (ρ.T, ρ.N)).Nodup := by simp [rows]
    have num := (h ⟨fun _ _ _ => 0, fun _ => 0, fun _ => True, fun _ => True⟩ rules
      (fun _ _ _ _ => PMF.pure (fun _ => ⟨fun _ _ => 0, 0, 0, 0⟩, 0)) shape L ∅ n Qr X (s.1, {}, { key := ⟨0, 0⟩, pair := 0 })
      ⟨0, pos _ h₁⟩ ∅ (fun _ => 0) hH H.shake H.pk).1
    exact List.inj_on_of_nodup_map apart h₁ hρ (Prod.ext ((congrArg Setting.signers num).symm.trans t₀.symm)
      ((congrArg Setting.n num).symm.trans n₀.symm))
  obtain ⟨num, e1, e2, e3, e4, e5, e6, e7, e8, -, e9⟩ := h Δ rules heavy shape L C n Qr X s i U (fun _ => 0) hH H.shake H.pk
  have scale : (Nonce.restOf K.tested).scale = ρ.D := by
    have := congrArg Key.restScale H.key
    exact this
  set O := own g A Argument.level192 K Z with eO
  set P := programsFor (Y := Y) X s i U fun _ => 0 with eP
  have T' : (setting g).signers = ρ.T := by rw [num]; rfl
  have form : { P with H := X.H } = { O with expand := P.expand, nonce := P.nonce, steer := P.steer } := by
    have d : P.leafDigest = O.leafDigest := by simp only [P, O, programsFor, own, X, Funs.over, Outer.over, curry_uncurry]
    have v : P.verify = O.verify := by
      simp only [P, O, programsFor, own, X, Funs.over, Outer.over, curry_uncurry, Funs.crate, Funs.steered, Funs.recode, Outer.recode]
    have b : P.blockCommit = O.blockCommit ∧ P.leaf = O.leaf ∧ P.prove = O.prove := H.prover
    rw [hH, e2, e3, e5, e6, e7, e8, d, v, b.1, b.2.1, b.2.2]
    rfl
  have steer (mu x) : P.steer mu x (setting g).signers = O.steer mu x (setting g).signers := by
    rw [T', st, H.low, ← steers_own Y s.1 A₁ mu x H.matrix, ← H.shake]
    simp only [P, programsFor, X, Funs.over, Outer.over, Funs.crate, Funs.steered, Funs.recode, Outer.recode]
  have same (σ) (r : Reached g K σ) (c : Call) :
      wholeStep (Y := Y) X s i U (signerOf σ) c = (signerOf σ).step O (setting g) (keyOf K) c := by
    have whole : (signerOf σ).step { P with H := X.H } (setting g) (keyOf K) c = (signerOf σ).step O (setting g) (keyOf K) c := by
      rw [form]
      refine step_agree S.shaped e4 (fun x hx => ?_) steer (r.stands S).good (fun p hp t ht => ?_) c
      · have := e9 H.rest.1 scale H.rest.2 H.matrix fun j => x[j.val]
        rwa [show (List.ofFn fun j : Fin 257 => x[j.val]) = x from List.ext_getElem (by rw [List.length_ofFn, hx]) fun _ _ _ => List.getElem_ofFn _] at this
      · obtain ⟨p, -, rfl⟩ := Option.mem_map.1 hp
        obtain ⟨t, -, rfl⟩ := Option.mem_map.1 ht
        simp [tossOf, bytes]
    unfold wholeStep
    dsimp only
    rw [← num, ← H.key, ← eP]
    have other (n : ∀ m x, c ≠ .commit m x) := (step_hash (O := P) (Γ := setting g) (κ := keyOf K) X.H
      (fun l n => funext fun y => by rw [e1 l y (.inl n), hH]; rfl) (signerOf σ) c n).symm.trans whole
    cases c with
    | commit => exact whole
    | _ => exact other nofun
  refine ⟨fun σ r c ok => same σ r _ ▸ (refines g K O _ S).2 σ r c ok, fun h σ a => ?_⟩
  induction a with
  | new e =>
    have := (refines g K O _ S).1
    rw [e, spec_ok] at this
    exact this ▸ .new
  | step a ok e ih => exact ih.step ((same _ a.reached _).trans (a.reached.took S ok e))

end Refine.Glaze.Play
