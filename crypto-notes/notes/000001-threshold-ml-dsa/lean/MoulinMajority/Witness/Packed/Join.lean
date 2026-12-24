import MoulinMajority.Witness.Packed.Plan
import MoulinMajority.Witness.Runs.ReadyInv
import MoulinMajority.Witness.Runs.SignsReports
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority

theorem stored_path {G} {g : Oracles} {xs : List (Move G)} {z z' : Play G} {key : KeyInfo} (h : Witness.Path Task.plan g z xs z')
    (hs : Stored z 0 key) : Stored z' 0 key := fun j hj =>
  let ⟨v, hv⟩ := hs j hj; ⟨v, recs_path' h _ hv⟩

theorem all_of (hp : Premises) (G : Setup) (g : Oracles)
    (hk0 : ∃ (z : Play G) (key : KeyInfo), KeyFive g G z key ∧ z.2.1.attemptsSpent = 0) (hb : BatchLifts G g) (hs : ShowsLifts G g) :
    All := by
  obtain ⟨z, key, hk, hmet⟩ := hk0
  obtain ⟨xs, ys, ws, x, y₀, y, z', z'', c, a, h1, h2, h3, h5', hok, hsound, hpass, hready, hlock, hsigned⟩ := hb z key hk hmet
  obtain ⟨ys', zs, c', a', h4, hc', ht', hk', hC', hshow⟩ := hs z key hk
  obtain ⟨h5, hhome, ⟨xs₀, hp₀⟩, hst, hrep, -, -, -, -, -⟩ := hk
  have hzz' : Witness.Path Task.plan g z (xs ++ ([x] ++ ys)) z' := Path.append g h1 (Path.append g h2 h3)
  have hone : ∃ j : Party G, j ∉ G.corrupt := by
    by_contra hno; simp only [not_exists, not_not] at hno
    have : (univ : Finset (Party G)) ⊆ G.corrupt := fun j _ => hno j
    have hc := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin, h5.2.1, h5.2.2.2.2] at hc; omega
  obtain ⟨j₀, hj₀⟩ := hone
  refine ⟨⟨G, g, z', key, 4, h5, hhome, ⟨xs₀ ++ (xs ++ ([x] ++ ys)), Path.append g hp₀ hzz'⟩, stored_path hzz' hst, hok,
    hpass, hready⟩, ⟨G, g, z'', key, 4, h5, hhome, ⟨xs₀ ++ ((xs ++ ([x] ++ ys)) ++ ws),
    Path.append g hp₀ (Path.append g hzz' h5')⟩, stored_path (Path.append g hzz' h5') hst, hok,
    ⟨j₀, reports_path (Path.append g hzz' h5') _ (hrep j₀ hj₀)⟩, hsigned⟩,
    ⟨G, g, z', key, 4, c, a, h5, hhome, ⟨xs₀ ++ (xs ++ ([x] ++ ys)), Path.append g hp₀ hzz'⟩, hok, hpass, hlock⟩,
    ⟨G, g, zs, key, 4, c', a', h5, hhome, ⟨xs₀ ++ ys', Path.append g hp₀ h4⟩, hok, hc', ht', hk', hC', hshow⟩,
    ⟨G, g, y₀, y, x, key, 4, h5, hhome, ⟨xs₀ ++ xs, Path.append g hp₀ h1⟩, h2, hok, hsound⟩, hp⟩
end MoulinMajority.Packed.Wit
