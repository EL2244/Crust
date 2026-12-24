import Refine.Glaze.Proof.Releases
import Refine.Glaze.Proof.Behind
import Refine.Glaze.Statement.Proved
import Refine.GlazeProof.Proof.Sound
/-! # The signer, the verifier and the model's total -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open _root_.Glaze (Scene)
open Argument Finset

theorem statement_fields {O Γ} {p : Pool} {t party b k c content sent links block values st}
    (h : p.statement O Γ t party b k c content sent links block values = some st) :
    st.sent = sent ∧ st.links = List.ofFn links ∧ st.lambda = List.ofFn t.lambda := by
  unfold Pool.statement at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem totals : Totals := by
  intro _ g K O ρ S L hv s hs msg out s' hm e Γ
  obtain ⟨A, hA, b1, b2, b3, f1, f2, -, -, seat⟩ := answered S hs hm e
  refine ⟨A, hA, seat, fun n _ P C K T sc i st bound h hi hh ho hl hf hc => ?_⟩
  let sc' : Scene n F P C K T := { sc with accepts := fun a j => a = i ∧ A.Accepts O Γ j.val }
  have h' : A.Sees O Γ sc' i := ⟨h.size, h.place, h.list, h.sent, h.toss, h.link, h.window, fun j a => ⟨rfl, a⟩⟩
  have sound : sc'.Sound := by
    rintro _ - j hj ⟨rfl, r, hr, -, -, -, x, hx, acc⟩
    obtain ⟨c1, c2, c3, c4⟩ := hc j hj
    obtain ⟨d1, d2⟩ := c1 r hr
    obtain rfl : x = st j := Option.mem_unique hx d1
    obtain ⟨w, m1, m2⟩ := d2 (hv ▸ acc)
    obtain ⟨θ, ⟨w', n1, n2⟩, n3, n4⟩ := paired _ w m1
    have t2 (u : ℕ) (hu : u < 16) : w (tail u) = rowsOf (st j) (bound j) (tail u) := m2 _ (by simp [tail, entry]; omega)
    obtain ⟨s1, s2, s3⟩ := statement_fields d1
    have ne : j.val ≠ A.p.place := fun z => by
      obtain rfl : j = _ := ZMod.val_injective n (z.trans h.place.symm)
      exact hi hj
    refine ⟨θ, (c4 θ).2 ⟨w', fun p hp => (n1 p hp).trans (m2 p hp), t2 2 (by omega) ▸ n2⟩, ?_⟩
    show (sc.view _).list j = (sc.entriesAt _).pair (sc.tossAt _) j θ
    rw [h.list, Glaze.Entries.pair, c2, h.toss, ← s1, n3, t2 2 (by omega), Asked.share, if_neg ne, hr]
    refine Prod.ext rfl (funext fun t => ?_)
    have := n4 t t.isLt
    rw [s2, s3, t2 2 (by omega), t2 (3 + t) (by omega)] at this
    have get (f : Four) : (List.ofFn f).getD t 0 = f t := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [get, get] at this
    simpa [c3 t] using this
  have tot : sc.TotalAt i := Glaze.Proof.oneView n F P C K T sc' hh sound i hi
    (fun j hj a => ho j hj (h.accepts j a.2)) (passes A b1 b2 b3 f1 f2 h') hl hf
  refine ⟨tot, fun S B top z hr => ?_⟩
  have : sc.total i = A.sent.sum := by
    simp only [Glaze.Scene.total, h.list]
    rw [sum_zmod n fun l => A.sent[l]!, h.size, ← b1, sum_list]
  rw [← this]
  exact total n P C K T sc i st (fun j => rowsOf (st j) (bound j)) S B top z tot fun j hj =>
    ⟨hr j hj, fun θ => ((hc j hj).2.2.2 θ).1⟩

theorem ownPair : OwnPair := by
  intro _ g K O ρ S h s a msg out s' hm e Γ κ
  obtain ⟨A, hA, -, o, ho, s₁, o₁, m₂, M, ps, m₃, s₃, s₄, o₄, lat, nonce, c1, c2, c3, -, -, c6, -, c8⟩ :=
    behind g K O ρ S h s a msg out s' hm e
  have ⟨place, _, _, c7⟩ := c6
  obtain ⟨units, -, d2⟩ := c7 _ hA.2.2.2.2.1
  refine ⟨A, hA, o, ho, s₁, o₁, ps, lat, nonce, m₃, s₃, units, List.Sublist.trans ?_ c1, c3, c2, c6, d2, fun n _ P C K T sc m v => ?_⟩
  · exact .cons₂ _ (.cons _ (.cons₂ _ (.cons _ .slnil)))
  intro e1 e2 e3
  rw [v.sent, Glaze.Entries.pair, e1, e2, e3, v.toss, d2, c8]
  rfl

end Refine.Glaze
