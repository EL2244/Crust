import Gyre.Reshare.Witness.Armed
import Gyre.Reshare.Proof.DeliversAmong
/-! # Witness: a newcomer takes its share from more than `2 f + 1` givers, of which one is false -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Event View Members Coins Suite)
variable {Γ : Suite}

theorem sent_on {p : Setup} {H E} {ω : Coins p} (G : Γ.Good) (b : Bat p) {s J U K new l} (kk : Keyed Γ H E ω b.task J s)
    (h : sharing Γ H E ω b.sid (.dealt b.D b.h :: U) = (.tell ((List.finRange p.N).flatMap (gift new K (tapePoly ω b.sid b.D b.h))) .stop, l))
    (j) {i} (hi : i ∈ J) (k : Fin (5 * 256)) : (slice (node Γ H E ω s b.sid i (.dealt b.D b.h :: U)).1.sent j).getD k 0 =
      (giftPoly ω b.sid b.D b.h K new j k).eval (b.task.com.point i) := by
  rw [(node_at b G kk hi U).1, h]
  exact slice_gift new _ _ _ j k

/-- Witness, for any good circuit. The first committee of the nine parties has the bound 1, three honest members and the corrupt member 3.
After its honest members have sent a resharing, each newcomer stores its share of the key's short secret from all four members, whatever member 3
sends. Some vector of member 3 lies on no polynomials of degree 1 with those of the others. -/
theorem among_false (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) : ∃ (ω : Coins (nine 7244)) (s : State (nine 7244))
    (root : Name (nine 7244)) (key : Pair) (r : ℕ) (M : Members (nine 7244)) (V : View (nine 7244)) (K : Vec 5 Fq[X]),
    let sid : Sid (nine 7244) := (⟨.reshare root second, r⟩, M)
    Reached Γ H E ω s ∧ root.com = first ∧ root.Fit ∧ Short key ∧ root.key.2 = image (E root.key.1) key ∧
    (∀ k, (K k).natDegree ≤ 2 ∧ (K k).eval 0 = modq key.1 k) ∧ ∀ j ∈ (second (n := 7244)).members,
      (∀ v, hostPlain Γ H E ω (.receive j sid V {0, 1, 2, 3} v) (s, ()) = pure ([1],
        { s with disk := s.disk ++ [(j, .moved root second r M V, fun k => (K k).eval (second.point j))] }, ())) ∧
      ∃ v : List Fq, ¬ ∃ P, first.Through (fun i => if i = 3 then v else slice (node Γ H E ω s sid i V).1.sent j) {0, 1, 2, 3} P := by
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  have h3 := honest_first (n := 7244)
  obtain ⟨d, -, -, hd⟩ := key_coins (H := H) (E := E) G first 7244 (roomy_first (n := 7244) le_rfl le_rfl) (by rw [h3]; decide) k
  obtain ⟨ω, hω⟩ := first_batch first (by rw [h3]; decide) d
  obtain ⟨s₀, root, h₀, n₀, e, hc, -, fit, z, -⟩ := hd ω hω
  obtain ⟨s₁, h₁, -, a₁, hsh⟩ := h₀.to_gift G second 1280 (hc ▸ roomy_first (by omega) le_rfl) second_ok (by rw [n₀, hc, h3]; decide)
  set b := whole ω ⟨.reshare root second, 1280⟩ (listing root.com s₀.procs.length)
  have kk : Keyed Γ H E ω b.task (honest root.com) s₁ := h₁.keyed rfl
  obtain ⟨s, l, m, -, -, q⟩ := all_gift b G kk a₁ rfl hsh
  have hon : ({0, 1, 2, 3} : Finset (Party (nine 7244))) \ (nine 7244).C = honest root.com := by rw [hc]; rfl
  let Q (j) := giftPoly ω b.sid b.D b.h (keyPoly Γ H E ω root) second j
  have deg (j k) : (Q j k).natDegree ≤ root.com.f := giftPoly_deg h₀.low (fun x => (tape_at b j x).1) j k
  have on (j) : ∀ i ∈ honest root.com, ∀ k : Fin (5 * 256),
      (slice (node Γ H E ω s b.sid i (.dealt b.D b.h :: [.echoed, .echoed])).1.sent j).getD k 0 = (Q j k).eval (root.com.point i) :=
    fun i hi k => sent_on G b (kk.mono m) hsh j hi k
  refine ⟨ω, s, root, k.key, 1280, b.M, .dealt b.D b.h :: [.echoed, .echoed],
    keyPoly Γ H E ω (.moved root second 1280 b.M (.dealt b.D b.h :: [.echoed, .echoed])), h₁.reached.trans l, hc, fit first_fit, size_key k, by rw [e],
    fun i => ⟨degree_moved .., (zero_moved ..).trans (congrFun z i)⟩, fun j hj => ⟨fun v => ?_, [(Q j 0).eval ((first (n := 7244)).point 3) + 1], ?_⟩⟩
  · simp only [eval_moved]
    exact receive_among ⟨(hc ▸ first_ok : root.com.Ok), second_ok⟩ (hc ▸ first_fit) (mem_sdiff.2 ⟨hj, by revert j; decide⟩) (by rw [hc]; rfl)
      (by rw [hon, hc, h3]; decide) (fun i hi => (q i (hon ▸ hi)).1) (deg j) (hon ▸ on j) v
  · rintro ⟨P, hP⟩
    obtain ⟨h1, h2⟩ := hP 0
    have eq : (P 0).poly = Q j 0 := Committee.poly_eq first_ok (J := {0, 1}) (by decide) (by decide) (first.natDegree_of_cut h1)
      (hc ▸ deg j 0) fun i hi => by
        rw [first.eval_poly, h2 i (by revert i; decide)]
        beta_reduce
        rw [if_neg (by revert i; decide), ← hc]
        exact on j i (hon ▸ by revert i; decide) 0
    have := h2 3 (by decide)
    rw [← first.eval_poly, eq] at this
    simp at this
end Gyre.Reshare.Witness
