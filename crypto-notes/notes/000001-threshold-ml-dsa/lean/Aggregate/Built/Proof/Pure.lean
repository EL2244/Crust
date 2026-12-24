import Aggregate.Built.Statement.Pure
import Aggregate.Built.Proof.OnCalls
import Aggregate.Flat.Proof.Pure
/-! The step to the outer interface. -/
noncomputable section
namespace Aggregate
open Classical Common Form
open Aggregate.Flat (outer65 Request request_eq)
open Fips204 (real)

theorem inward {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (G : Form Γ D) (Γ' key sig ok) [Fintype Place] :
    Inward G Γ' key sig ok := fun hv Z => by
  let Z' : G.Player (Option (G.outer Γ' key sig ok).Candidate) := ⟨Z.State, Z.names, Z.plays⟩
  refine le_trans ?_ (wins_map Z' (fun _ _ y => (⟨y.sub, y.wit, key y.pair.1, 0 :: y.pair.2⟩ : G.Candidate)) _).ge
  refine le_trans (le_of_eq rfl) (wins_mono Z' (w := fun h y => y.Passes ⟨h.place, h.trapdoor, h.table, h.salt, h.lists⟩ ∧
    (G.outer Γ' key sig ok).place y.sub y.pair = h.place ∧ ¬ Valid _ y.pair.1 y.pair.2 (decoded h.trapdoor h.table y.sub y.wit y.pair))
    fun h ⟨o, w, e⟩ _ ⟨⟨a, r, m⟩, p, v⟩ => ?_)
  obtain ⟨⟨k, t⟩, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨q, h1, rfl : t = _⟩ := a.2 _ hx
  exact ⟨⟨a.1, r, by simpa only [Equiv.apply_symm_apply, List.tail_cons] using hx⟩, p, fun c => v (hv _ _ _ h1 c)⟩

theorem outer_valid (ν b) (pk r s : Bytes) (h : Request r) : Valid (mldsa65 real b) pk (0 :: r) s → Valid (outer65 ν b) pk r s :=
  fun ⟨b', c⟩ => ⟨h, b', by rw [Fips204.verify, if_neg (not_lt.2 (request_eq h).1), (request_eq h).2, c]; rfl⟩

open Finset Built Iop.KeyLists in
theorem Built.outer_local (F ν b S) : Lazy.Local (F := pureForm F ν b S) named := fun T T' (o : Sub) h => by
  have k := form_local F b S T T' o h
  refine ⟨k.1, fun l => and_congr_left' (k.2.1 l), fun K w e _ => ?_⟩
  refine congrArg (fun G => signatureOf _ e.1 (0 :: e.2) (Digest.decode K G _)) (sum_congr rfl fun β hβ => ?_)
  obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
  simp only [matrices]
  by_cases hj : j < (keys o.list).length
  · rw [h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (by rw [key, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)))]
  · rw [key, List.getD_eq_default _ _ (not_lt.1 hj), h _ List.mem_cons_self]

theorem Built.paid (F ν b S U n) (B : Lazy.Reader (pureForm F ν b S) U) (he : (Outer.system F).Extracts Outer.error)
    (hn : Hashes B.whole n) : let aim (u : Fin U) (pk : Fin U → Bytes) := Iop.KeyLists.addr (pk u)
    advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, Lazy.lwe Digest.Family.module (Lazy.mix Digest.Family.module r
      (Lazy.overStreams (Lazy.tester (Lazy.streams _) named B (aim u) (· = u) (Outer.Relation F)))) +
      (outer65 ν b).euf .closed (Lazy.forger (Lazy.streams _) named B (aim u) (· = u) u) +
      Form.inner (Lazy.player named B (aim u) (· = u))) := by
  have e : (pureForm F ν b S).proof = Outer.system F := rfl
  have r : (pureForm F ν b S).proof.rel = Outer.Relation F := rfl
  have h1 := (Lazy.paidOnce (outer65 ν b) _ U (Lazy.streams _) named B).2 _ (e ▸ he)
  have h2 := (Lazy.modulePaidOnce (outer65 ν b) _ U _ named B n Outer.error (outer_local F ν b S) hn h1).1
    (Iop.KeyLists.addr : Bytes → _) fun _ _ => rfl
  rw [← r]
  exact h2.1

theorem Built.pureBound : Built.PureBound := fun F₀ file P sol ν b S U n B hp hs hn =>
  (paid _ ν b S U n B (Outer.extractsClosed.2 _ sol hs) hn).trans (add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
    add_le_add le_rfl ((inward _ _ _ _ _ (outer_valid ν b) _).trans ((onCalls F₀ file P sol b S hp).1 _))))
end Aggregate
