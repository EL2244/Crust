import Refine.Glaze.Proof.Game.Across
import Refine.Glaze.Proof.Game.Block
/-! # Moves of the game's rounds -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G] [Source] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

theorem may_ora (z : Ora₂ G) : May (Ans O Γ T i) (ora₂ z) (T (.inr (.inr z))) := May.call rfl
theorem may_ask {x : Ask₂ G} {v} (h : Board O Γ i x v) : May (Ans O Γ T i) (ask₂ x) v := May.call h
omit [Kit G] [Source] in
theorem read_take (f : Flow) (m n : ℕ) (h : m ≤ n) : (read f 0 n).take m = read f 0 m :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun j _ _ => by simp [Mldsa.read]
/-- The digest of the public key, as the steps of a pool read it. -/
def trOf (T : Table G) (s : St G) : Bytes := Common.take 64 (T (.inl s.1.1.pk.encode))
omit [Source] in
theorem trOf_eq (hT : ∀ z, Reads O z (T z)) {s} (k : Keyed O Γ κ i s) : trOf T s = Γ.tr := by
  have := hT (.inl s.1.1.pk.encode)
  simp only [Reads] at this
  rw [trOf, Common.take, k.pk.2, k.pk.1]
  show (str _).take 64 = _
  rw [this]
  exact read_take _ 64 256 (by omega)
/-- The state after a step of the round id. -/
def moved (s : St G) (id : B32) (r : Round G) : St G := ⟨s.1, Function.update s.2 id (some r), s.3⟩

theorem may_pool {run id x r y r'} {s : St G} (hr : s.2 id = some r)
    (h : May (Ans O Γ T i) (r.next (trOf T s) s.1.2.2.pair i x) (some (y, r'))) :
    May (Under O Γ T i run s.3) (Prog.via (fun y => call (R := Steps.Ans G) (.inl y)) <| (s.2 id).elim (pure (.inner .refused, s.1, s.2)) fun p => do
      let tr ← Common.take 64 <$> call (R := Two (Hashes₂ G) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s.1, s.2) fun r => (r.1, s.1, Function.update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x)
      (y, s.1, Function.update s.2 id (some r')) := by
  refine May.via (May.mono (a := Ans O Γ T i) (fun x r h => May.call (a := Under O Γ T i run s.3) (x := .inl x) h) ?_)
  rw [hr]
  exact .bind (trOf T s) (.map _ (May.call (a := Ans O Γ T i) (x := .inl (.inl s.1.1.pk.encode)) rfl) rfl) (.map _ h rfl)

omit [Source]
/-- A step of the round alone keeps all that the pool's link does not name. -/
theorem Holds.next {p p' : Pool} {s id h r r'} (H : Holds O Γ κ i p s id h r)
    (e : p' = { p with roots := p'.roots, tossCommits := p'.tossCommits, checkCommits := p'.checkCommits, link := p'.link })
    (e' : r'.set = r.set ∧ r'.size = r.size ∧ r'.coins = r.coins ∧ r'.own = r.own ∧ r'.secret = r.secret ∧ r'.checkSecret = r.checkSecret)
    (fresh : ∀ b < p.blocks, p.state[b]! = .fresh)
    (lines : p'.roots = across r.set (fun j => str (r'.lines j).1) ∧ p'.tossCommits = across r.set (fun j => str (r'.lines j).2.1) ∧
      p'.checkCommits = across r.set fun j => str (r'.lines j).2.2) (link : Linked p' r' p'.link) :
    Holds O Γ κ i p' (moved s id r') id h r' := by
  obtain ⟨a, b, c, d, f, g⟩ := e'
  rw [e] at link ⊢
  refine ⟨⟨H.named.1, H.named.2.1, Function.update_self ..⟩, by rw [a, b]; exact H.set, by rw [d, f, g]; exact H.own,
    by rw [c, d]; exact H.binds, fun _ => a ▸ lines, link, H.tag, fun k hk => ?_⟩
  have := H.stages k hk
  show Staged O Γ _ id r' s.1.2.2 s.3 κ k p.state[k]! _
  rw [fresh k hk] at this ⊢
  revert this
  cases h.stage k <;> simp only [Staged, imp_self]
  unfold Kept
  rw [c]
  exact fun x => x

/-- A reply of the pool's steps 2 to 6 is followed. -/
theorem next_of {σ : Signer} {p p' s c out id h r r' x y} (hm : Keyed O Γ κ i s) (hp : σ.pool = some p) (H : Holds O Γ κ i p s id h r)
    (hc : c matches .echo _ | .toss _ | .link _ | .check .. | .settle _) (car : Carries i id r.set x c)
    (mv : Moves O Γ T i (streamOf O κ (str id) c) 0 (.inr x) s y (moved s id r')) (sh : Shows y (.ok out)) (H' : Holds O Γ κ i p' (moved s id r') id h r') :
    Next O Γ κ T i σ c (.ok out) { σ with pool := some p' } s := by
  refine ⟨moved s id r', ?_, hm.keep rfl rfl rfl, fun q hq => ⟨id, h, r', Option.mem_some_iff.1 hq ▸ H'⟩⟩
  unfold Follows
  rw [if_neg (by cases c <;> simp_all)]
  refine ⟨id, r.set, x, 0, y, s, car, by cases c <;> simp_all, fun q hq => .inr ?_, by cases c <;> simp_all, mv, sh, rfl, fun _ => .inl, fun m hm => ?_⟩
  · obtain rfl : p = q := by simpa [hp] using hq
    exact ⟨H.named.1, H.set.2.1 ▸ H.set.1⟩
  · cases c <;> simp_all
theorem Holds.card {p s id h r} (H : Holds O Γ κ i p s id h r) : r.set.card = p.set.length := by
  rw [← H.set.1, across_length, H.set.2.1]
theorem Holds.vals {p s id h r} (H : Holds O Γ κ i p s id h r) : p.set = across r.set (·.val) := H.set.2.1 ▸ H.set.1.symm
theorem Holds.own_at {p s id h r} (H : Holds O Γ κ i p s id h r) (k : Keyed O Γ κ i s) (g : PoolGood O Γ κ ρ p) : At r.set p.place i :=
  at_of_val (H.card ▸ g.place.1) (by rw [← H.vals, g.place.2, k.key.1])

end Refine.Glaze.Play
