import Aggregate.Flat.Proof.Hashed.Live3Half
import Aggregate.Flat.Proof.Hashed.Live3Join
import Aggregate.Flat.Proof.Hashed.Named
import Aggregate.Flat.Proof.Hashed.PlayTwo
import Aggregate.Flat3.Statement.Accepted

/-! # Completeness on the hash: the whole form and the half form -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Hashed Aggregate.Flat
open Aggregate.Reader (Nw cut NoSend)

theorem noSend_of : ∀ {ss : List Step}, ((ss.map shape).headD (false, 0)).1 = false → NoSend ss
  | [], _ => trivial
  | .draw _ :: _, _ => trivial
  | .msg _ :: _, h => nomatch h
/-- The tests on steps and grinding values that the kernel runs, with bounds on the calls and on the chance of failure. -/
def Tally (p : Plan) (ss ss' : List Step) (gs gs' : List ℕ) (n : ℕ) (ε : ℚ) : Prop :=
  (single (ss.map shape) = true ∧ single (ss'.map shape) = true ∧ ((ss.map shape).headD (false, 0)).1 = false ∧
    ((ss'.map shape).headD (false, 0)).1 = false) ∧
  (gs.length = rounds ss ∧ gs'.length = rounds ss' ∧ rounds ss + rounds ss' < 2 ^ 16) ∧
  (∀ g ∈ gs ++ gs', g < 512 ∧ g % 64 ≤ 57) ∧ treesFrom p 0 + ((gs ++ gs').map triesOf).sum + 3 ≤ n ∧ ((gs ++ gs').map miss).sum ≤ ε
theorem Tally.single {p ss ss' gs gs' n ε} (h : Tally p ss ss' gs gs' n ε) :
    Single ss ∧ Single ss' ∧ NoSend ss ∧ NoSend ss' :=
  ⟨single_of _ h.1.1, single_of _ h.1.2.1, noSend_of h.1.2.2.1, noSend_of h.1.2.2.2⟩
theorem _root_.Aggregate.Hashed.Completes.mono {St : Type} {S : ProofSystem St} {x n n'} {ε ε' : ℝ} (h : Completes S x n ε)
    (hn : n ≤ n') (he : ε ≤ ε') : Completes S x n' ε' :=
  let ⟨P, a, b⟩ := h; ⟨P, calls_mono a hn, le_trans (by linarith) b⟩

theorem tallies : ∀ x ∈ systems, let S := digestOf x.2 0 0 (fun _ => []) 0 []
    Tally (x.2.trees 0) x.2.before x.2.after (firstGrinds nine five S) (secondGrinds S.toPub ++ openGrinds x.2) (2 ^ 30)
      (1 / 2 ^ 43) := by
  unfold Tally treesFrom
  decide +kernel

/-- The parts of the whole form. -/
def parts (y : Sys) (S : Digested) : Parts Carried :=
  ⟨y.trees S.s, .after (first nine five S) fun c => .done (some c), rest y S, y.before, y.after, firstGrinds nine five S,
    secondGrinds S.toPub ++ openGrinds y, absorbed S.n, 0, fun w _ j => w.getD (4 + j) 0⟩
theorem run_eq {y : Sys} {S : Digested} (fq : FollowsQ (parts y S).q y.before) : run y S = (parts y S).check := by
  let X := parts y S
  refine congrArg (recv 10 >>= ·) (funext fun w => (on_bind _ X.q _ _ _).trans (Eq.trans ?_
    (on_after (next := fun a roots => absorb (X.ab a) >>= fun _ =>
      playOn X.p (fun _ _ t => need (t.rest = []) t) (X.k a) X.ss' X.gs' roots) _ fq)))
  exact congrArg (fun n => playOn X.p n X.q X.ss X.gs (X.roots w)) (funext₂ fun a _ =>
    congrArg (absorb (X.ab a) >>= ·) (funext fun _ => on_bind (p := X.p) (next := fun a _ => pure a)
      (fun _ t => need (t.rest = []) t) (X.k a) X.ss' X.gs' (X.roots w)))

theorem Proof.onHash : OnHash := by
  refine ⟨flat3Runs.1, fun T x sig z hx hs hz => ?_⟩
  obtain ⟨a, b⟩ := flat3Runs.2 T x sig z hx hs hz
  refine ⟨a, fun ct e inj => ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (lookup_three ⟨x, ct⟩)
  obtain ⟨-, rw, -, -, len, -, live⟩ := b ct e y hy
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts (x := ⟨x, ct⟩) hx hy
  have ok := digest_ok (T := T) (x := ⟨x, ct⟩) hx hy (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) ct
  have c := tallies _ hm
  obtain ⟨-, q1, -, -, -, q3, -, -, -, q4, -⟩ := shapes _ hm
  have fq : FollowsQ (Row := ℕ → Fields.E4) (.after _ fun c => .done (some c)) y.before :=
    List.append_nil y.before ▸ fq_after (rest := []) (k := fun c => .done (some c)) (fun _ => rfl) (frontShaped _ y.lo ok).1
  have hct : ct.length = y.digestWords := by
    rw [show ct.length = _ from e.1, b2, Sys.digestWords, digestWords]
    by_cases h : y.spare = 0 <;> simp [h]
  refine (completes_named core (·.2.hashes) _ <| completes_keyed core rfl (T, ⟨x, ct⟩) (X := parts y (digestOf y T #x.signers _ _ ct))
    ⟨plan_small hm b1, ⟨q3, rfl⟩, ⟨fq, follows_rest frontShaped hm ok⟩, ?_, fit_of _ q1, c.single, c.2.1, c.2.2.1, fun a => ?_,
      fun _ => rfl⟩ rfl rw (byte ⟨x, ct⟩) (known ⟨x, ct⟩) (fun u => ?_) len (fun _ _ => rfl) (fun π u => ?_) ?_).mono
    c.2.2.2.1 ((Rat.cast_le.2 c.2.2.2.2).trans_eq (by norm_num))
  · simp only [parts, andThen_after]
    exact keeps_then (frontShaped _ y.lo ok).1 fun c => (Nat.zero_add _).symm ▸ keeps_rest frontShaped ok c
  · have : y.n ≤ 10 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at q4; omega
    simp [parts, absorbed, List.length_flatMap, List.map_map, Function.comp_def, digestOf, pub]
    omega
  · have h1 := hx.1
    have h2 := count_le hx
    have h3 : ct.length ≤ 5248 := by rw [hct, Sys.digestWords]; split <;> omega
    rw [known_length]
    show 10 + (x.keys.length + 63) / 64 + 8 * #x.signers + ct.length ≤ _
    omega
  · show verify T ⟨x, ct⟩ π u = _
    rw [verify, hy, Option.elim_some, if_pos ⟨hx, inj, hct⟩, run_eq fq]
    rfl
  · simp only [parts, andThen_after, List.map_append]
    exact live

end Aggregate.Flat3

namespace Aggregate.Half
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Hashed
open Aggregate.Flat3 (Parts Tally treesFrom completes_keyed nine five Act recv play playOn)

theorem tallies : ∀ x ∈ systems, Tally (trees x.2 0) [] (before x.2 ++ openSteps x.2) [] (grindsOf x.2) (2 ^ 30) (1 / 2 ^ 43) := by
  unfold Tally treesFrom
  decide +kernel

/-- The half form has one part. -/
def parts (y : Flat3.Sys) (H : Data) : Parts Unit :=
  ⟨trees y H.s, .done (some ()), fun _ => whole y H, [], before y ++ openSteps y, [], H.grinds nine five ++ openGrinds y,
    fun _ => [], 0, fun w _ j => w.getD (4 + j) 0⟩
theorem run_eq' (y : Flat3.Sys) (H : Data) : run y H = (parts y H).check := by
  refine congrArg (recv 10 >>= ·) (funext fun w => (Flat3.on_bind _ ((parts y H).k ()) _ _ _).trans (funext fun t => ?_))
  show _ = playOn _ _ _ _ _ _ { t with link.msg := t.link.msg ++ [] }
  rw [List.append_nil]
  rfl

theorem Proof.onHash : OnHash := by
  intro T x w₁ v z ct hx inj rel hz e
  let x' : Shown := ⟨⟨x, ct⟩, w₁⟩
  obtain ⟨y, hy⟩ : ∃ y, systems.lookup x'.byte.val = some y := Option.isSome_iff_exists.1 (by
    unfold Shown.byte Flat3.byte
    split_ifs <;> decide +kernel)
  obtain ⟨-, f, rw, -, -, -, len, -, live⟩ := halfRuns T x w₁ v z ct hx hz e y hy
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts (x := x') hx hy
  have ok := data_ok (T := T) (x := x') hx hy (fun j => x.key (x.index j)) (fun j => x'.tilde (x.index j))
    (fun j => w₁ (x.index j)) ct
  have c := tallies _ hm
  obtain ⟨-, q1, -, -, q3, -⟩ := shapes _ hm
  have hct : ct.length = y.digestWords := by
    rw [show ct.length = _ from e.1, show Flat.Shown.rounded _ = _ from b2, Flat3.Sys.digestWords, Flat.digestWords]
    by_cases h : y.spare = 0 <;> simp [h]
  have hw : ∀ i ∈ x.signers, (w₁ i).length = 768 ∧ (challenge (x'.tilde i)).isSome := fun i hi =>
    let ⟨_, a, _, _, b, _⟩ := rel i hi; ⟨a, Option.isSome_iff_exists.2 ⟨_, b⟩⟩
  refine (completes_named core (·.2.hashes) _ <| completes_keyed core rfl (T, x') (X := parts y (dataOf y T #x.signers _ _ _ ct))
    ⟨plan_small hm b1, ⟨q3, rfl⟩, ⟨rfl, fun _ => follows_whole hm ok⟩, keeps_whole ok, Flat3.fit_of _ q1, c.single, c.2.1, c.2.2.1,
      fun _ => Nat.zero_le _, fun _ => rfl⟩ rfl rw x'.byte x'.known (fun u => ?_) len (fun _ _ => rfl) (fun π u => ?_) live).mono
    c.2.2.2.1 ((Rat.cast_le.2 c.2.2.2.2).trans_eq (by norm_num))
  · have h1 := hx.1
    have h2 := Flat.count_le hx
    have h3 : ct.length ≤ 5248 := by rw [hct, Flat3.Sys.digestWords]; split <;> omega
    rw [known_length (x := x') fun i hi => (hw i hi).1]
    show 10 + (x.keys.length + 63) / 64 + 110 * #x.signers + ct.length ≤ _
    omega
  · show verify T x' π u = _
    rw [verify, hy, Option.elim_some, if_pos ⟨hx, inj, hct, hw⟩, run_eq']
    rfl

end Aggregate.Half
