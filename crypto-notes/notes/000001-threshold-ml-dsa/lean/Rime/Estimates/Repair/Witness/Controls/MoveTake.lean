import Rime.Estimates.Repair.Witness.Controls.MoveCall
noncomputable section
namespace Rime.Estimates.Repair.Live.Mv
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Toy ev)
open Rime.Estimates.Repair.Control (Reach Gets Only Unfound Capped onlyOf' getsOf' noDraw_take noDraw_reload)
variable {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out} {q j : Party y.G} {J : List (Party y.G)}
theorem helpers (nd : (j :: J).Nodup) (hJ : J.length + 1 = y.t) (hqJ : q ∉ j :: J) : Helpers y.t q (helps q (j :: J)) := by
  refine ⟨by simpa [helps] using hJ, by simpa [helps, List.map_map, comp_def] using nd, fun x hx e => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact hqJ (e ▸ ha)
theorem short_miss (nd : J.Nodup) (hJ : J.length + 1 = y.t) : ∀ z ∈ offer q (helps q J), z.1 = partOf J nd hJ → z.2 ≠ 0 :=
  fun z hz e => by
    obtain ⟨p, hp, -, m⟩ := mem_offer.1 hz
    exact absurd e (tail_miss hp m)
theorem changed_miss (hy : y.Fit) {nd : J.Nodup} {hJ : J.length + 1 = y.t} {b : ℕ} (hb : (common j q)[b]? = some (partOf J nd hJ)) :
    ∀ z ∈ offer q (changed j q b :: helps q J), z.1 = partOf J nd hJ → z.2 ≠ 0 := fun z hz e => by
  obtain ⟨p, hp, -, m⟩ := mem_offer.1 hz
  rcases List.mem_cons.1 hp with rfl | hp
  · rw [(changed_at hb e).1 m]; exact padv_ne hy j
  · exact absurd e (tail_miss hp m)
theorem relabelled_miss (hy : y.Fit) (nd : J.Nodup) (hJ : J.length + 1 = y.t) {j' : Party y.G} (ne : j ≠ j') :
    ∀ z ∈ offer q ((j', parcelOf j q) :: helps q J), z.1 = partOf J nd hJ → z.2 ≠ 0 := fun z hz e => by
  obtain ⟨p, hp, -, m⟩ := mem_offer.1 hz
  rcases List.mem_cons.1 hp with rfl | hp
  · obtain ⟨u, hu, e'⟩ := List.mem_map.1 (List.of_mem_zip (a := z.1) (b := z.2) m).2
    rw [← e', List.eq_of_mem_replicate hu]
    exact xor_ne fun h => ne (padv_inj hy h)
  · exact absurd e (tail_miss hp m)
theorem padv_at {b : ℕ} {D : PieceSet y.G} (hb : (common j q)[b]? = some D) : (parcelOf j q).2[b]? = some (padv j) := by
  simp [parcelOf, (List.getElem?_eq_some_iff.1 hb).1]
variable [M : Caps]
theorem same_pair : addPair [((0 : ℕ), (0 : Dig), q)] (0, 0, q) = some [(0, 0, q)] := by simp [addPair, within]
variable (hy : y.Fit) (hn : y.t + 1 ≤ y.n) (hr : ∀ i, Honest i → Ready T sess i) (hq : Honest q) (nd : (j :: J).Nodup)
  (hJ : J.length + 1 = y.t) (hqJ : q ∉ j :: J) (hk : 0 < M.devices) (he : 0 < M.keys) (hg : y.t ≤ M.messages) (hb : y.t ≤ M.perKey) (ht : 0 < M.restores)
include hy hn hr hq nd hJ hk ht in
theorem take_helps (more) (hm : more.length ≤ 1) :
    ev (toyTable T sess fips) (answer (.take 0 (rec0 y) q (helps q (j :: J) ++ more)) (helpedState T q (j :: J) 0)) =
      ((some (cert0 y q).1, (offer q (helps q (j :: J) ++ more)).map fun z => okv z.2, []), helpedState T q (j :: J) 1) :=
  take_box hy hq hk (hr q hq) _ (by simp [helps]; omega) ht same_pair (helps_cover hy q _ nd (by simpa using hJ) more)
include hy hn hq nd hJ hqJ hk ht in
theorem take_unfound (ps) (hl : ps.length ≤ y.t) (h : ∀ z ∈ offer q ps, z.1 = partOf J nd.of_cons hJ → z.2 ≠ 0) :
    Only (toyTable T sess fips) (helpedState T q (j :: J) 0) (.take 0 (rec0 y) q ps) Unfound :=
  onlyOf' _ _ _ (noDraw_take ..) _ <| by
    have e := take_none (T := T) (sess := sess) (fips := fips) hy hq hk ps (by omega) (b := signers0 y) (h := homes0 y)
      (sh := [(0, q, ())]) (gf := gifts0 q ((j :: J).filter fun j => decide (Honest j))) ht same_pair
      (partOf_held fun m => hqJ (List.mem_cons_of_mem _ m)) h
    rw [helpedState, e]; exact ⟨rfl, rfl⟩
include hy hn hr hq nd hJ hqJ hk he hg hb ht
theorem takes_toy : Reach (toyTable T sess fips) (helped T q (j :: J)) (helpedState T q (j :: J) 0) ∧
    Helpers y.t q (helps q (j :: J)) ∧
    Gets (toyTable T sess fips) (helpedState T q (j :: J) 0) (.take 0 (rec0 y) q (helps q (j :: J))) (·.1 = some (cert0 y q).1) := by
  refine ⟨reach_helped hy hr hq hk he hn nd hqJ (by simp; omega) (by simp; omega), helpers nd hJ hqJ, getsOf' _ _ _ _ ?_⟩
  have e := take_helps (fips := fips) hy hn hr hq nd hJ hk ht [] (by simp)
  rw [List.append_nil] at e; rw [e]
theorem takes_some : Reach (toyTable T sess fips) (helped T q (j :: J)) (helpedState T q (j :: J) 0) ∧
    Helpers y.t q (helps q (j :: J)) ∧
    Gets (toyTable T sess fips) (helpedState T q (j :: J) 0) (.take 0 (rec0 y) q (helps q (j :: J))) (·.1.isSome) :=
  let ⟨a, b, o, c, d⟩ := takes_toy (fips := fips) hy hn hr hq nd hJ hqJ hk he hg hb ht
  ⟨a, b, o, c, Option.isSome_iff_exists.2 ⟨_, d⟩⟩
theorem short_toy : ∃ l s k r q ps a, (Reach (toyTable T sess fips) l s ∧ Helpers y.t q ps ∧
    Gets (toyTable T sess fips) s (.take k r q ps) (·.1.isSome)) ∧ a < ps.length ∧
    Only (toyTable T sess fips) s (.take k r q (ps.eraseIdx a)) Unfound :=
  ⟨_, _, _, _, _, _, 0, takes_some hy hn hr hq nd hJ hqJ hk he hg hb ht, by simp [helps],
    take_unfound hy hn hq nd hJ hqJ hk ht (helps q J) (by simp [helps]; omega) (short_miss _ hJ)⟩
theorem changed_toy : ∃ l s k r q ps a b v x w, (Reach (toyTable T sess fips) l s ∧ Helpers y.t q ps ∧
    Gets (toyTable T sess fips) s (.take k r q ps) (·.1.isSome)) ∧ ps[a]? = some x ∧ x.2.2[b]? = some w ∧ w ≠ v ∧
    Only (toyTable T sess fips) s (.take k r q (ps.set a (x.1, x.2.1, x.2.2.set b v))) Unfound := by
  obtain ⟨b, e⟩ := List.mem_iff_getElem?.1 (partOf_common (nd := nd.of_cons) (hJ := hJ) (List.nodup_cons.1 nd).1
    fun m => hqJ (List.mem_cons_of_mem _ m))
  exact ⟨_, _, _, _, _, _, 0, b, 0, (j, parcelOf j q), padv j, takes_some hy hn hr hq nd hJ hqJ hk he hg hb ht, rfl, padv_at e,
    padv_ne hy j, take_unfound hy hn hq nd hJ hqJ hk ht (changed j q b :: helps q J) (by simp [helps]; omega) (changed_miss hy e)⟩
theorem later_toy : ∃ l s k r q ps, ∃ a b : ℕ, ∃ v, ∃ x : Party y.G × Parcel y.G, ∃ w bx,
    Reach (toyTable T sess fips) l s ∧ Helpers y.t q ps ∧ Gets (toyTable T sess fips) s (.take k r q ps) (·.1 = some bx) ∧
    ps[a]? = some x ∧ x.2.2[b]? = some w ∧ w ≠ v ∧
    Gets (toyTable T sess fips) s (.take k r q (ps ++ [(x.1, x.2.1, x.2.2.set b v)])) (fun o => o.1 = some bx ∧ false ∈ o.2.1) := by
  obtain ⟨b, e⟩ := List.mem_iff_getElem?.1 (partOf_common (nd := nd.of_cons) (hJ := hJ) (List.nodup_cons.1 nd).1
    fun m => hqJ (List.mem_cons_of_mem _ m))
  have t := takes_toy (fips := fips) hy hn hr hq nd hJ hqJ hk he hg hb ht
  refine ⟨_, _, _, _, _, _, 0, b, 0, (j, parcelOf j q), padv j, _, t.1, t.2.1, t.2.2, rfl, padv_at e, padv_ne hy j,
    getsOf' _ _ (.take 0 (rec0 y) q (helps q (j :: J) ++ [changed j q b])) _ ?_⟩
  rw [take_helps hy hn hr hq nd hJ hk ht [changed j q b] le_rfl]
  exact ⟨rfl, List.mem_map.2 ⟨(_, padv j), mem_offer.2 ⟨changed j q b, by simp, changed_length b, (changed_at e rfl).2 rfl⟩,
    okv_ne (padv_ne hy j)⟩⟩
theorem relabelled_toy {j' : Party y.G} (h₁ : j' ≠ q) (h₂ : j' ∉ j :: J) : ∃ l s k r q ps a j x,
    (Reach (toyTable T sess fips) l s ∧ Helpers y.t q ps ∧ Gets (toyTable T sess fips) s (.take k r q ps) (·.1.isSome)) ∧
    ps[a]? = some x ∧ j ≠ q ∧ j ∉ ps.map (·.1) ∧ Only (toyTable T sess fips) s (.take k r q (ps.set a (j, x.2))) Unfound :=
  ⟨_, _, _, _, _, _, 0, j', (j, parcelOf j q), takes_some hy hn hr hq nd hJ hqJ hk he hg hb ht, rfl, h₁,
    by simpa [helps, List.map_map, comp_def] using h₂,
    take_unfound hy hn hq nd hJ hqJ hk ht ((j', parcelOf j q) :: helps q J) (by simp [helps]; omega)
      (relabelled_miss hy _ hJ fun e => h₂ (e ▸ List.mem_cons_self))⟩
theorem rebroken_toy : ∃ l s k r q b p v w, Reach (toyTable T sess fips) l s ∧
    Gets (toyTable T sess fips) s (.reload k r q b) (·.1 = true) ∧ b.1[p]? = some w ∧ w ≠ v ∧
    Only (toyTable T sess fips) s (.reload k r q (b.1.set p v, b.2)) (· = (false, [])) := by
  have t := takes_toy (fips := fips) hy hn hr hq nd hJ hqJ hk he hg hb ht
  have e := take_helps (fips := fips) hy hn hr hq nd hJ hk ht [] (by simp)
  have pos : 0 < 32 * secretLength q := by have := secret_pos' hy q; omega
  refine ⟨_, _, 0, rec0 y, q, (cert0 y q).1, 0, 0, 1, reach_one t.1 e, getsOf' _ _ _ _ ?_, by simp [cert0, pos], by decide,
    onlyOf' _ _ _ (noDraw_reload ..) _ (reload_bad hy hq hk)⟩
  rw [helpedState, ev_reload hy 0 q hk hq (hr q hq)]
theorem nt_toy (h₁ : M.restores = 1) : ∃ l s k r q ps c, Helpers y.t q ps ∧
    Capped (toyTable T sess fips) l s ⟨.take k r q [], c⟩ (.take k r q ps) (·.1.isSome) (·.1 = none) := by
  have t := takes_some (fips := fips) hy hn hr hq nd hJ hqJ hk he hg hb ht
  have e := take_none (T := T) (sess := sess) (fips := fips) hy hq hk [] (by simp) (b := signers0 y) (h := homes0 y)
    (sh := [(0, q, ())]) (gf := gifts0 q ((j :: J).filter fun j => decide (Honest j))) ht same_pair
    (partOf_held (nd := nd.of_cons) (hJ := hJ) fun m => hqJ (List.mem_cons_of_mem _ m)) (by simp [offer])
  exact ⟨_, _, _, _, _, _, _, t.2.1, t.1, t.2.2, _, reach_one t.1 e,
    onlyOf' _ _ _ (noDraw_take ..) _ (take_capped hq hk _ (by omega))⟩
end Rime.Estimates.Repair.Live.Mv
