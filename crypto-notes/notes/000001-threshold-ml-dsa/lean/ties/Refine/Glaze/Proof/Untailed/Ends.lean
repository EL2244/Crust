import Refine.Glaze.Statement.Untailed
import Refine.Glaze.Proof.Untailed.Limit
import Refine.Glaze.Proof.Carried.Early.Tail
import Refine.Glaze.Proof.Game.Fair
import Refine.Glaze.Proof.Game.Laws.Finish
import Refine.Glaze.Proof.Bytes.Mean
/-! # A Commit ends on almost every stream -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Filter
variable {Y : Setup}

/-- What an attempt reads beside the stream. -/
abbrev Given := Fixed × (ℕ × ℕ) × Rot
/-- The attempts of a block, from place i. -/
def attempts (t : Nonce.Rest) (A : Vector (Vector Fips204.Rq 5) 6) (v : List Given) : Sampler (List (Latent × Nonce)) := fun f i =>
  v.foldlM (fun (d : List (Latent × Nonce) × ℕ) x => (committing t A x.1 x.2.1 x.2.2 f d.2).map fun y => (d.1 ++ [y.1], y.2)) ([], i)
deriving instance Countable for Latent
deriving instance Countable for Glaze.Nonce
deriving instance Countable for Fixed
deriving instance Countable for Rot
theorem law_committing {ρ t x A} {k : Public} (hρ : Listed ρ) (h : Holding ρ t x) (hA : SameMatrix A k) (y : Given) :
    ∃ p, Law (committing t A y.1 y.2.1 y.2.2) p := by
  choose p hp using build_ends hρ h hA
  let l (b : Bytes) := (Sample.latent y.1 y.2.1 y.2.2 (opening b) 0).1
  refine ⟨_, ((Law.bytes 16).bind (T := fun b f i => (Nonce.build t A 8184 ((l b).g.take 256) f i).map fun z => ((l b, z.1), z.2))
    (fun b => ((hp _).map _).near) fun b _ => (hp _).map _).congr (fun f i => ?_) rfl⟩
  have : l (read f i 16) = (Sample.latent y.1 y.2.1 y.2.2 f i).1 := by
    simp only [l, Sample.latent, Normal.radius, read_opening _ (show (read f i 16).length = 16 by simp [Mldsa.read])]
  simp only [committing, Option.bind_some, this]
  rfl
theorem law_attempts {ρ t x A} {k : Public} (hρ : Listed ρ) (h : Holding ρ t x) (hA : SameMatrix A k) (v : List Given) :
    ∃ p, Law (attempts t A v) p := by
  choose p hp using law_committing hρ h hA
  exact ⟨_, (Law.fold hp v.length v.get []).congr (fun f i => by rw [List.ofFn_get]; rfl) rfl⟩
def restAt (Y : Setup) (x : Pair) : Nonce.Rest :=
  ⟨polys x, Y.ρ.D, (Y.shape x (Y.Δ.shape x)).1, (Y.shape x (Y.Δ.shape x)).2, Spec.variance Y.ρ false, Spec.variance Y.ρ true, Spec.variance Y.ρ true⟩
def matrixAt (a : Common.Mat) : Vector (Vector Fips204.Rq 5) 6 := .ofFn fun r => .ofFn fun c => Fips204.ntt (.ofFn (a r c))
/-- Each list of attempts ends on each stream of the table. -/
def AllEnd (Y : Setup) (h : Spot → Flow) : Prop := ∀ y x a v, (attempts (restAt Y x) (matrixAt a) v (h ("glaze/commit", y)) 32).isSome
theorem allEnd (row : Y.ρ ∈ rows) : ∀ᵐ h ∂streams, AllEnd Y h := by
  refine ae_all_iff.2 fun y => ae_all_iff.2 fun x => ae_all_iff.2 fun a => ae_all_iff.2 fun v => ?_
  obtain ⟨p, hp⟩ := law_attempts (ρ := Y.ρ) ⟨_, row, rfl⟩ (Play.holding Y.ρ x (Y.shape x (Y.Δ.shape x)).1 (Y.shape x (Y.Δ.shape x)).2) (same_ntt a) v
  have := hp.stops 32
  rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) ("glaze/commit", y)] at this
  refine (ae_of_ae_map (measurable_pi_apply _).aemeasurable this).mono fun h e => ?_
  obtain ⟨_, _, e⟩ := Set.mem_iUnion.1 e
  exact Option.isSome_iff_exists.2 ⟨_, e⟩

/-- The fold of Commit has no value if an expansion has none, and else it is attempts. -/
theorem fold_cases {O : Outside} {κ : Key} {p : Pool} {seed t A} (hl : O.latent = fun x s r f i => some (Sample.latent x s r f i))
    (hn : O.nonce = Nonce.build t A 8184) (ks : List ℕ) : (∀ f d, ks.foldlM (fun (d : List (Latent × Nonce) × ℕ) k =>
      (p.attempt O κ seed f k d.2).map fun y => (d.1 ++ [y.1], y.2)) d = none) ∨ ∃ v : List Given, ∀ f d, ks.foldlM (fun (d : List (Latent × Nonce) × ℕ) k =>
      (p.attempt O κ seed f k d.2).map fun y => (d.1 ++ [y.1], y.2)) d =
      v.foldlM (fun (d : List (Latent × Nonce) × ℕ) x => (committing t A x.1 x.2.1 x.2.2 f d.2).map fun y => (d.1 ++ [y.1], y.2)) d := by
  induction ks with
  | nil => exact .inr ⟨[], fun _ _ => rfl⟩
  | cons k ks ih =>
    rcases e : O.expand seed κ.id k with _ | r
    · exact .inl fun f d => by rw [List.foldlM_cons, Pool.attempt, e]; rfl
    have one (f i) : p.attempt O κ seed f k i = committing t A p.fixed[k]! (shifts O.H seed κ.id k) r f i := by
      simp only [Pool.attempt, e, hl, hn, committing, Option.bind_eq_bind, Option.bind_some]
      cases Nonce.build t A 8184 _ f _ <;> rfl
    rcases ih with ih | ⟨v, ih⟩
    · refine .inl fun f d => ?_
      rw [List.foldlM_cons]
      cases (p.attempt O κ seed f k d.2).map _
      exacts [rfl, ih ..]
    · exact .inr ⟨(p.fixed[k]!, shifts O.H seed κ.id k, r) :: v, fun f d => by simp only [List.foldlM_cons, one, ih]⟩

/-- The functions O with other streams at the label of Commit. -/
def withCommit (O : Outside) (c : Bytes → Flow) : Outside := { O with H := fun l y => if l = "glaze/commit" then c y else O.H l y }
theorem step_other (O : Outside) (c : Bytes → Flow) (Γ κ) (σ : Signer) (x : Request) (n : ¬ (x matches .commit _)) (seed) :
    σ.step (withCommit O c) Γ κ (x.call seed) = σ.step O Γ κ (x.call seed) := by
  cases x
  case commit => exact (n rfl).elim
  all_goals rfl
/-- If the attempts end on the streams c, then Commit reads these streams up to some place. -/
theorem commit_near (row : Y.ρ ∈ rows) {O : Outside} {Γ : Setting} {κ : Key} {x a} (hl : O.latent = fun x s r f i => some (Sample.latent x s r f i))
    (hn : O.nonce = Nonce.build (restAt Y x) (matrixAt a) 8184) {c : Bytes → Flow}
    (e : ∀ y v, (attempts (restAt Y x) (matrixAt a) v (c y) 32).isSome) (σ : Signer) (m seed : Bytes) :
    ∃ j, ∀ c' : Bytes → Flow, (∀ y, ∀ n < j, c' y n = c y n) →
      σ.step (withCommit O c') Γ κ (.commit m seed) = σ.step (withCommit O c) Γ κ (.commit m seed) := by
  simp only [Signer.step, Signer.onPool]
  rcases σ.pool with _ | p
  · exact ⟨0, fun _ _ => rfl⟩
  by_cases ok : ∃ b, Parse.all (do pure (← Parse.take 32, ← Parse.num 2)) m = .ok (p.id, b) ∧ b < p.blocks ∧ p.state[b]! = .fresh ∧ p.toss.isSome
  swap
  · obtain ⟨er, he⟩ := commit_stays (Γ := Γ) (κ := κ) (seed := seed) ok
    exact ⟨0, fun _ _ => by simp only [Run.keep, he]⟩
  obtain ⟨b, h1, hb, hs, ht⟩ := ok
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  let y := Glaze.strings [seed, p.id, two κ.id, two b]
  have other (c : Bytes → Flow) {l : String} (n : l ≠ "glaze/commit") : (withCommit O c).H l = O.H l := funext fun _ => if_neg n
  have att (c : Bytes → Flow) (f k i) : p.attempt (withCommit O c) κ t.seed f k i = p.attempt O κ t.seed f k i := by
    simp only [Pool.attempt, shifts, stream, other c (show "glaze/toss-out" ≠ _ by decide)]; rfl
  have form (c : Bytes → Flow) : (p.commit (withCommit O c) Γ κ m seed).run =
      (((List.range Γ.perBlock).map (b * Γ.perBlock + ·)).foldlM (fun (d : List (Latent × Nonce) × ℕ) k =>
        (p.attempt O κ t.seed (c y) k d.2).map fun y => (d.1 ++ [y.1], y.2)) ([], 32)).map fun d => .ok
        (padCommit O.H p.id κ.id b (read (c y) 0 32) ++ (List.range Γ.perBlock).flatMap fun k => pack Γ.bits <| List.zipWith
          (fun u r => (u + r) % 2 ^ Γ.bits) d.1[k]!.2.cells (cellPad O.H p.id κ.id b (read (c y) 0 32) k Γ.cells Γ.bits),
        p.put b (.committed d.1 (read (c y) 0 32) (padCommit O.H p.id κ.id b (read (c y) 0 32)))) := by
    have s : stream (withCommit O c).H "glaze/commit" [seed, p.id, two κ.id, two b] = c y := by simp only [stream, withCommit, if_true, y]
    simp only [Pool.commit, h1, Honest.lift_bind, Pool.names, Honest.need_true (⟨trivial, hb⟩ : _ ∧ _), hs, ht, orElse, Option.elim, s, att,
      padCommit, cellPad, digest, List.foldlM_map]
    simp only [stream, other c (show "glaze/pad-commit" ≠ _ by decide), other c (show "glaze/cell-pad" ≠ _ by decide)]
    generalize List.foldlM (m := Option) _ _ _ = w
    cases w <;> rfl
  simp only [Run.keep, form]
  rcases fold_cases (p := p) (κ := κ) (seed := t.seed) hl hn ((List.range Γ.perBlock).map (b * Γ.perBlock + ·)) with no | ⟨v, hv⟩
  · exact ⟨0, fun _ _ => by simp only [no, Option.map_none]⟩
  obtain ⟨⟨d, j⟩, ed⟩ := Option.isSome_iff_exists.1 (e y v)
  obtain ⟨_, law⟩ := law_attempts (ρ := Y.ρ) ⟨_, row, rfl⟩ (Play.holding Y.ρ x (Y.shape x (Y.Δ.shape x)).1 (Y.shape x (Y.Δ.shape x)).2) (same_ntt a) v
  refine ⟨max j 32, fun c' hc => ?_⟩
  have e1 : attempts (restAt Y x) (matrixAt a) v (c' y) 32 = some (d, j) := (law.near _ _ _ _ ed).2 _ fun n _ l => hc y n (by omega)
  have e2 : read (c' y) 0 32 = read (c y) 0 32 := congrArg List.ofFn (funext fun n => hc y _ (by omega))
  rw [hv, hv, e2]
  exact congrArg (fun w => Option.map _ (Option.map _ (Option.map _ w))) (e1.trans ed.symm)

end Refine.Glaze.Play
