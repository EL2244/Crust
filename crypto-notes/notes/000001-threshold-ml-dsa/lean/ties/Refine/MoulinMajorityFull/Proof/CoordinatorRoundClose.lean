import Refine.MoulinMajorityFull.Proof.CoordinatorPlain
import Refine.MoulinMajorityFull.Proof.CoordinatorRoundStep
open Refine.MoulinMajorityFull.Coordinator.Lifted MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator.Lifted
open MoulinMajority.ByteBlame.Road (Batch)
open MoulinMajority.Linking MoulinMajority.Linking.Keep

theorem closes : Closes := by
  intro G k X key β b r U l l' p i v c log hU eU hr e
  have hs : Indexed k l.task i := eU ▸ hU.after
  have ht := Lifted.apart hs.sited
  have hT := Lifted.apart hU
  have sub : l.task.parties ⊆ U.parties := eU ▸ after_sub U
  have hb : Batch l'.task := e ▸ hs.batch
  unfold closing Road.lastReply
  rw [← eU]
  refine trk_words e fun w at' log' _ => ?_
  dsimp only
  have wl := words_filter (t := l.task) (w := w) fun _ => true
  rw [List.filter_true] at wl
  rw [wl]
  generalize hL₀ : (l.task.partyList.filter _) = L₀
  have nd₀ : L₀.Nodup := hL₀ ▸ olds_nodup.filter _
  have m₀ (j) : j ∈ L₀ ↔ j ∈ l.task.parties ∧ (w j).isSome := by rw [← hL₀]; simp [mem_olds]
  let f (j : Party G) : Option Told := (blames U j ((w j).getD [])).map fun _ => blame U j ((w j).getD []) {}
  have run : ∀ (L : List (Party G)) (s : Session G) N {α γ : Type} {κ : List (Option Told) × Session G → Host G α} {q : ByteBlame.Coordinator G γ} {Q},
      L.Nodup → (∀ j ∈ L, j ∈ l.task.parties ∧ j ∉ N) → Mid l.task U { fields := [], n := 0, word := [], last := false, logged := false } s (fun _ => True) N {} →
      (N = [] → s.failed = false) → (∀ s', ((∀ j ∈ L, f j = none) → s' = s) → Trk X log' (κ (L.map f, s')) q Q) →
      Trk X log' (feed ofModel (model k.K key).complaint (L.map fun j => (G.point j, (w j).getD [])) s >>= κ) q Q := by
    intro L
    induction L with
    | nil => exact fun s N _ _ _ _ _ _ _ _ _ u => u s fun _ => rfl
    | cons j L ih =>
      intro s N α γ κ q Q nd hL h up u
      rw [List.map_cons]
      erw [feed_cons]
      have on : ¬ (s.noted = [] ∧ s.failed = true) := fun z => by simp [up (h.noted ▸ z.1)] at z
      rcases bl : blames U j ((w j).getD []) with _ | a
      · have fj : f j = none := by simp only [f, bl, Option.map_none]
        have : (model k.K key).complaint s (G.point j) ((w j).getD []) = pure (f j, s) := by
          have z : (blame s.whole j ((w j).getD []) {}).disputes = [] := by rw [h.whole, blame, show List.find? _ _ = none from bl]
          simp only [model, party_point ht h.t' (hL j List.mem_cons_self).1, Option.bind_some, Session.takeLast, if_neg on, if_pos z, Option.elim_none, fj]
        erw [this]
        exact call_pure (ih _ N nd.of_cons (fun i m => hL i (List.mem_cons_of_mem _ m)) h up fun s'' z => u s'' fun a => z fun i m => a i (List.mem_cons_of_mem _ m))
      obtain ⟨y, s', e', -, h'⟩ := h.note (hL j List.mem_cons_self).2 ((w j).getD [])
      have fj : f j = some (blame U j ((w j).getD []) {}) := by simp only [f, bl, Option.map_some]
      have : (model k.K key).complaint s (G.point j) ((w j).getD []) = pure (f j, { s' with found := {} }) := by
        have z : ¬ (blame s.whole j ((w j).getD []) {}).disputes = [] := by rw [h.whole, blame, show List.find? _ _ = some a from bl]; simp
        simp only [model, party_point ht h.t' (hL j List.mem_cons_self).1, Option.bind_some, Session.takeLast, if_neg on, if_neg z, e', Option.elim_some,
          h'.found, fj]
      erw [this]
      refine call_pure (ih _ (N ++ [j]) nd.of_cons (fun i m => ⟨(hL i (List.mem_cons_of_mem _ m)).1, ?_⟩)
        ⟨h'.t', h'.inquiry, h'.opened, h'.noted, rfl, h'.dead, by simpa using h'.round, h'.whole⟩ (by simp) fun s'' _ => u s'' fun z => ?_)
      · rw [List.mem_append, List.mem_singleton, not_or]
        exact ⟨(hL i (List.mem_cons_of_mem _ m)).2, fun c => (List.nodup_cons.1 nd).1 (c ▸ m)⟩
      · exact nomatch fj.symm.trans (z j List.mem_cons_self)
  refine run L₀ r [] nd₀ (fun j u => ⟨((m₀ j).1 u).1, List.not_mem_nil⟩)
    ⟨hr.t, hr.inquiry, hr.opened, hr.noted, hr.found, fun n => (n rfl).elim, by rw [hr.round]; exact fun _ _ => trivial, hr.whole⟩ (fun _ => hr.failed)
    fun s' same₀ => ?_
  dsimp only
  obtain ⟨L, hL⟩ : ∃ L, L = l.task.partyList.filter fun j => ((w j).bind (blames U j)).isSome := ⟨_, rfl⟩
  have kept : (L₀.map f).filterMap id = L.map fun j => blame U j ((w j).getD []) {} := by
    rw [hL, ← hL₀]
    induction l.task.partyList with
    | nil => rfl
    | cons j M ih =>
      rw [List.filter_cons, List.filter_cons]
      rcases e₁ : w j with _ | d
      · simpa using ih
      · rcases e₂ : blames U j d with _ | a <;> simpa [f, e₁, e₂] using ih
  have same (z : L = []) : s' = r := same₀ fun j u => by
    rw [z, List.map_nil, List.filterMap_eq_nil_iff] at kept
    exact kept _ (List.mem_map_of_mem u)
  rw [if_neg, kept]
  swap
  · rw [List.zip_map']
    rintro ⟨_, m, n, x, u, u', u''⟩
    obtain ⟨j, a, rfl⟩ := List.mem_map.1 m
    refine List.find?_eq_none.1 (Option.map_eq_none_iff.1 n) x ((olds_nodup (t := U)).mem_erase_iff.2 ⟨fun z => u' (z ▸ rfl), mem_olds.2 u⟩) ?_
    exact decide_eq_true u''
  have one (j) (u : j ∈ L) : ∃ a, blames U j ((w j).getD []) = some a ∧ (w j).bind (blames U j) = some a ∧
      blame U j ((w j).getD []) {} = { disputes := [Lifted.paired j a] } := by
    rw [hL] at u
    obtain ⟨a, z⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 u).2
    obtain ⟨d, e₁, e₂⟩ := Option.bind_eq_some_iff.1 z
    refine ⟨a, by rw [e₁]; exact e₂, z, ?_⟩
    rw [blame, e₁, Option.getD_some, show List.find? _ _ = some a from e₂]; rfl
  have pairs : (ByteBlame.sortMessages l' w (fun _ _ => True) U.partyList).disputes = L.filterMap fun j => ((w j).bind (blames U j)).map ({j, ·}) := by
    rw [hL, List.filterMap_filter, ByteBlame.sortMessages, e]
    refine List.filterMap_congr fun j _ => ?_
    rw [show (complainedOf l' j · U.partyList) = blames U j from funext fun d => blamed_eq hb U j d]
    cases (w j).bind (blames U j) <;> rfl
  rw [pairs]
  refine trk_pure ?_
  rcases L with _ | ⟨j, L⟩
  · exact ⟨.none, fun _ => ⟨same rfl, rfl⟩⟩
  generalize hM : j :: L = M at *
  have ne : M ≠ [] := hM ▸ List.cons_ne_nil _ _
  have ne' : (M.filterMap fun j => ((w j).bind (blames U j)).map ({j, ·} : Party G → Finset (Party G))) ≠ [] := fun z => by
    obtain ⟨a, -, u, -⟩ := one j (hM ▸ List.mem_cons_self)
    simpa [u] using List.filterMap_eq_nil_iff.1 z j (hM ▸ List.mem_cons_self)
  rw [if_neg (by simpa using ne), if_pos ne']
  have none₁ : (M.map fun j => blame U j ((w j).getD []) {}).flatMap (·.blamed) = [] := List.flatMap_eq_nil_iff.2 fun y u => by
    obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
    obtain ⟨a, -, -, e⟩ := one j u'
    rw [e]
  have none₂ : (M.map fun j => blame U j ((w j).getD []) {}).findSome? (·.misfit) = none := List.findSome?_eq_none_iff.2 fun y u => by
    obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
    obtain ⟨a, -, -, e⟩ := one j u'
    rw [e]
  have few : M.length ≤ 128 := hL ▸ (List.length_filter_le ..).trans hs.few
  refine ⟨.some ⟨⟨fun x => ?_, ?_, ?_, ⟨List.nil_subset _, fun z u => ?_, List.nil_subset _⟩, ?_⟩, by simp only [none₁]; decide,
    (List.length_filterMap_le ..).trans (by omega), .nil, by simp only [none₂]; nofun⟩, nofun⟩
  · simp only [List.map_nil, List.not_mem_nil, iff_false, List.mem_flatMap, List.mem_map]
    rintro ⟨_, ⟨j, u, rfl⟩, z⟩
    obtain ⟨a, -, -, e⟩ := one j u
    rw [e] at z; cases z
  · have : (M.map fun j => blame U j ((w j).getD []) {}).flatMap (·.disputes) = M.filterMap fun j => ((w j).bind (blames U j)).map (Lifted.paired j) := by
      rw [List.flatMap_map, List.filterMap_eq_flatMap_toList]
      exact List.flatMap_congr fun j u => by obtain ⟨a, -, e₁, e₂⟩ := one j u; rw [e₂, e₁]; rfl
    dsimp only
    rw [this]
    refine rel_filterMap _ fun j u => ?_
    obtain ⟨a, e₀, e₁, -⟩ := one j u
    rw [e₁]
    exact .some (paired_is hT (sub (mem_olds.1 (List.mem_filter.1 (hL ▸ u)).1)) e₀)
  · exact List.flatMap_eq_nil_iff.2 fun y u => by
      obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
      obtain ⟨a, -, -, e⟩ := one j u'
      rw [e]
  · obtain ⟨j, u', z'⟩ := List.mem_filterMap.1 u
    obtain ⟨a, e₀, e₁, -⟩ := one j u'
    rw [e₁] at z'
    cases z'
    exact insert_subset (List.mem_toFinset.2 (mem_olds.2 (sub (mem_olds.1 (List.mem_filter.1 (hL ▸ u')).1))))
      (singleton_subset_iff.2 (List.mem_toFinset.2 (mem_olds.2 (blames_one e₀).2.1)))
  · dsimp only
    rw [List.findSome?_eq_none_iff.2 fun y u => by
      obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
      obtain ⟨a, -, -, e⟩ := one j u'
      rw [e]]
    trivial
end Refine.MoulinMajorityFull.Coordinator
