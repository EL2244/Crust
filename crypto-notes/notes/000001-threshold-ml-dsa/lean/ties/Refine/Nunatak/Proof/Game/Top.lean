import Refine.Nunatak.Proof.Game.Batch
import Refine.Nunatak.Proof.ValuesHash
import Refine.Mldsa.Proof.Claim
import Nunatak.Main
import Fips204.Main
/-! # The game on the code against the model's game -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function Finset
open scoped BigOperators

/-- What the crate mldsa's verifier does not refuse, the model's verifier accepts. -/
theorem accepted {a : Rho × Mat} {t : Vec 6 Fq}
    (hA : a.2 = Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn a.1))) {pk msg sig : Slice U8}
    (e : bytes pk.val = (PK.of a t).encode) (v : mldsa.verify.verify_internal .MlDsa65 pk msg sig ≠ ok false) :
    Accepts a t (bytes msg.val) (sigOf (bytes sig.val)) := by
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk msg sig default).2.2
  cases b with
  | false => exact absurd eb v
  | true =>
    have h := hb.1 rfl
    rw [e] at h
    change Fips204.verifyInternal Fips204.ml65 _ _ _ _ _ = _ at h
    have r : (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 = .ofFn a.1 := by
      simp [Fips204.pkDecode, Fips204.part, PK.encode_form, PK.of]
    have whole : (∃ A, Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 =
        some A) ∧ (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used (Fips204.sigDecode Fips204.ml65 (bytes sig.val)).1).isSome := by
      have h' := h
      unfold Fips204.verifyInternal Fips204.verifyMu at h'
      split at h'
      · cases h'
      dsimp only at h'
      split at h'
      swap; cases h'
      cases o : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (Fips204.pkDecode Fips204.ml65 (PK.of a t).encode).1 with
      | none => simp [o] at h'
      | some A =>
        refine ⟨⟨A, rfl⟩, ?_⟩
        cases o' : Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used (Fips204.sigDecode Fips204.ml65 (bytes sig.val)).1 with
        | none => simp [o, o'] at h'
        | some => rfl
    obtain ⟨⟨A, eA⟩, ec⟩ := whole
    obtain ⟨-, ct, z, hh, d, acc⟩ := (Fips204.agrees _ _ _ _ _ A (by decide) (PK.length_encode _) eA ec).1 h
    have k : Fips204.toPK (PK.of a t).encode A = PK.of a t := by
      have x := PK.encode_inj (Fips204.encode_toPK (PK.length_encode (PK.of a t)) A)
      have y : Fips204.toMat A = a.2 := by rw [hA, ← r, ← Mldsa.expandA_total eA]
      have ext : ∀ k k' : PK, k.rho = k'.rho → k.A = k'.A → k.t1 = k'.t1 → k = k' := by
        rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; rfl
      exact ext _ _ x.1 y x.2
    rw [k, Fips204.fixed_accepts, Fips204.pure_eq_true] at acc
    rw [accepts_iff, show sigOf (bytes sig.val) = Fips204.toSig ct z hh by simp [sigOf, d]]
    exact acc

variable (H : Parties) (W : Words64) (C : Outside) (mac : Mac) (c : Corruption)
include H W
theorem sim_serve {β : Type} {K : Keys} (F : Fair K) (A : Prog Move Move.Reply β) {s N st} (i : Joint mac c K s N st) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ Joint mac c K r.2 r'.1.2 r'.2) (·.1.2.forged = true) (A.serve (host C mac c K) s)
      ((A.serve (relay mac c K.a.1) N).serve (model c K) st) := by
  induction A generalizing s N st with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun x => ih x i
  | ask m k ih =>
    have e : ((Prog.ask m k).serve (relay mac c K.a.1) N).serve (model c K) st = below mac c K m N st >>= fun r =>
        ((k r.1.1).serve (relay mac c K.a.1) r.1.2).serve (model c K) r.2 := Prog.serve_bind _ _ _ _
    rw [e]
    refine ((matched_all H W C mac c F m).1 s N st i).bind (fun a b r => r.1 ▸ ih _ r.2) fun b x => ?_
    exact leaves_serve (leaves_serve_inv (I := fun N : Notes => N.forged = true) (fun m N => forged_stays mac c _ m) _ x) _ _
omit H W in
theorem fair {pair} (hp : PairKeys pair) (rho s named) :
    Fair (keysOf c pair (rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))) s named) := ⟨hp, rfl⟩
/-- The run against the model's parties, with the key and the last state. -/
def fullRun {β : Type} (pair : Party → Bytes) (A : Adversary β) : world.Prog (Keys × (β × Notes) × MState) := do
  let a ← world.matrix; let s ← sample Stock.key
  let (named, x) ← A.first (a, image a.2 s)
  pure (keysOf c pair a s named, ← ((A.rest x).serve (relay mac c a.1) noNotes).serve (model c (keysOf c pair a s named)) ⟨[], [], [], []⟩)
theorem sim_run {β : Type} {pair} (hp : PairKeys pair) (A : Adversary β) :
    Sim (fun r r' => r.1 = r'.1 ∧ Fair r.1 ∧ r.2.1 = r'.2.1.1 ∧ Joint mac c r.1 r.2.2 r'.2.1.2 r'.2.2) (·.2.1.2.forged = true)
      (run C mac c pair A) (fullRun mac c pair A) := by
  refine .draw _ fun rho => .draw _ fun s => ?_
  show Sim _ _ (A.first _ >>= _) (A.first _ >>= _)
  refine (Sim.refl (Bad := fun _ => False) (leaves_true _)).bind (fun a b r => ?_) fun _ x => x.elim
  obtain ⟨rfl, -⟩ := r
  have F := fair c hp rho s a.1
  exact (sim_serve H W C mac c F (A.rest a.2) (inv_start H W C mac c F)).bind (fun _ _ r => .ret ⟨rfl, F, r⟩) fun _ x => by exact x
omit H W in
theorem modelRun_eq {β : Type} (pair) (A : Adversary β) : modelRun mac c A = (·.2.1) <$> fullRun mac c pair A := by
  simp only [modelRun, fullRun, _root_.map_bind, map_pure, bind_pure_comp, Functor.map_map]; rfl
omit H W in
theorem game_eq (pair strong) (A : Adversary Output) : @Protocol.game EarlyRule.specified world etaMac strong c (toModel mac c A) =
    (fun r => let m := bytes r.2.1.1.msg.val; let σ := sigOf (bytes r.2.1.1.sig.val)
      Accepts r.1.a r.1.t m σ ∧ if strong then (m, some σ) ∉ r.2.2.log else m ∉ r.2.2.log.map Prod.fst) <$>
      fullRun mac c pair A := by
  simp only [Protocol.game, toModel, fullRun, _root_.map_bind, map_pure, bind_pure_comp, Functor.map_map, bind_map_left, serve_map,
    accepts_eq, pure_bind]
  rfl

omit W in
theorem simulates : Simulates := by
  intro W C mac c pair β A hp
  refine ⟨pr_zero ?_, fun E => ?_⟩
  · intro rho s
    show Leaves _ (A.first _ >>= _)
    refine leaves_bind (leaves_true _) fun a _ => ?_
    have F := fair c hp rho s a.1
    have i := inv_start H W C mac c F
    refine leaves_bind (leaves_serve_inv (I := Steady mac c _) (fun m => (matched_all H W C mac c F m).2) _
      ⟨i.whole, fun p h => ⟨_, _, i.holds p h⟩⟩) fun r x => ?_
    show ¬ r.2.broke = true
    simp [x.1]
  · rw [forgery, modelRun_eq mac c pair, Functor.map_map, Functor.map_map]
    exact (sim_run H W C mac c hp A).pr_le fun a b r e => r.2.2.1 ▸ e
omit H W in
theorem given_of_log {O K G s N st} (i : Inv O c K G s N st) {strong m σ o} (h : (m, o) ∈ st.log)
    (e : strong = true → o = some σ) : Given c K strong s m σ := by
  obtain ⟨j, r, k, f, a, b⟩ := i.links.log _ h
  obtain ⟨p, hp⟩ := exists_honest c
  obtain ⟨r₀, k₀, f', x, y, y'⟩ := (i.holds p hp).near.back f
  refine ⟨j, _, f', fun i' hi => ?_, fun z => ?_⟩
  · have := i.took j _ f i' m (y ▸ hi) (a i' (y ▸ hi))
    rwa [y] at this
  · obtain ⟨b₁, b₂⟩ := b σ (e z)
    have same : entry c K k r m = entry c K k₀ r₀ m := by unfold entry logEntry; rw [x, y, y']
    refine ⟨?_, by rw [logEntry_eq, ← same, b₁]; rfl⟩
    rw [y] at b₂
    refine b₂.imp (fun w => ⟨w.1, ?_⟩) fun w => ⟨w.1, ?_⟩ <;>
    · obtain ⟨_, g, w⟩ := w.2
      obtain rfl := Option.some.inj (f'.symm.trans g)
      exact w
omit W in
theorem carried : Carried := by
  intro W C mac c pair strong A hp
  rw [forgery, modelRun_eq mac c pair, Functor.map_map, game_eq mac c pair, game, bind_pure_comp]
  refine (sim_run H W C mac c hp A).pr_le fun a b r e => ?_
  obtain ⟨e₁, F, e₂, i⟩ := r
  rcases e with e | e
  · rw [i.whole] at e; cases e
  obtain ⟨pk, epk, hpk⟩ := WP.spec_imp_exists (vec_spec (PK.of a.1.a a.1.t).encode (by rw [PK.length_encode]; scalar_tac))
  have hpk : bytes pk.deref.val = (PK.of a.1.a a.1.t).encode := by simpa [alloc.vec.Vec.deref] using hpk
  obtain ⟨v, g⟩ := e pk.deref hpk
  rw [← e₁, ← e₂]
  refine ⟨accepted F.2 hpk v, ?_⟩
  cases strong
  · exact fun x => by obtain ⟨⟨m, o⟩, h, rfl⟩ := List.mem_map.1 x; exact g (given_of_log c i h fun x => by cases x)
  · exact fun h => g (given_of_log c i h fun _ => rfl)
omit W in
theorem secure : Secure := by
  intro W C mac c pair N L A hp hN hL
  have m : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have a := @protocolUnforgeable' EarlyRule.specified _ _ etaMac c N L (toModel mac c A) hN hL
  have b := @protocolStrongUnforgeable' EarlyRule.specified _ _ etaMac c N L (toModel mac c A) hN hL
  have a' := carried H W C mac c pair false A hp
  have b' := carried H W C mac c pair true A hp
  rw [m] at a b
  exact ⟨by dsimp only at a ⊢; linarith, by dsimp only at b ⊢; linarith⟩

end Refine.Nunatak.Code
