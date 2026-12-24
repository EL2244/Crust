import MoulinMajority.Live.Proof.EntriesKept
/-! # Each key share comes from a key generation of the middle game -/
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Live
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w w' : World G} {s s' : State G} {no : ℕ} {D : Due G} {ds ds' : List (Due G)}
  {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

def IsMake (t : Task G) : Prop := ∃ ρ, t = .keygen ρ
theorem isMake_iff {t : Task G} : (t matches .keygen _) = true ↔ IsMake t := by cases t <;> simp [IsMake]
def seedOf (tot : OutputShares) : Key × Pair := (rhoOf fun l => (tot .seedCoin l).1, centredP fun i => (tot .key i).1)
def keyAt (z : World G × State G × Bool) (no : ℕ) : Option (Key × Pair) :=
  if h : ∃ D, Pins z.1 z.2.1 no D ∧ IsMake D.base.task then some (seedOf (Up.crowdOf z.1 no h.choose).tot) else none
def keysOf (z : World G × State G × Bool) : List (Key × Pair) := (List.range z.1.committed.length).reverse.filterMap (keyAt z)

theorem keyAt_eq (hG : G.Ok) {l : Bool} (hw : w.Sane Task.plan) (P : Pins w s no D) (hb : IsMake D.base.task) :
    keyAt (w, s, l) no = some (seedOf (Up.crowdOf w no D).tot) := by
  have h : ∃ D, Pins w s no D ∧ IsMake D.base.task := ⟨D, P, hb⟩
  rw [keyAt, dif_pos h, (h.choose_spec.1.unique hG hw P).2.2]
theorem keyAt_none {z : World G × State G × Bool} (h : ∀ y ∈ z.1.committed[no]?, ¬ IsMake y.1.1) : keyAt z no = none :=
  dif_neg fun ⟨_, P, hb⟩ => let ⟨y, hy, r⟩ := P.rid; h y hy (rid_fst r ▸ hb)
theorem keyAt_stays (hG : G.Ok) (W : Well w g s ds) (W' : Well w' g s' (ds ++ ds')) (same : w'.committed[no]? = w.committed[no]?)
    (hno : no < w.committed.length) (l l' : Bool) : keyAt (w', s', l') no = keyAt (w, s, l) no := by
  have lt : no < ds.length := W.owes.length ▸ hno
  obtain ⟨D, hD⟩ : ∃ D, ds[no]? = some D := ⟨_, List.getElem?_eq_getElem lt⟩
  have hD' : (ds ++ ds')[no]? = some D := by rw [List.getElem?_append_left lt, hD]
  have P := pins_of W hD
  by_cases hb : IsMake D.base.task
  · rw [keyAt_eq hG W.sane P hb, keyAt_eq hG W'.sane (pins_of W' hD') hb, tot_congr same]
  · obtain ⟨y, hy, r⟩ := P.rid
    have n (y') (h : y' ∈ w.committed[no]?) : ¬ IsMake y'.1.1 := by cases hy.symm.trans h; rwa [rid_fst r]
    rw [keyAt_none (z := (w, s, l)) n, keyAt_none (z := (w', s', l')) fun y' h => n y' (same ▸ h)]
theorem keysOf_eq {z z' : World G × State G × Bool} (e : z'.1.committed = z.1.committed)
    (old : ∀ no < z.1.committed.length, keyAt z' no = keyAt z no) : keysOf z' = keysOf z := by
  rw [keysOf, e]
  exact List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))
theorem keysOf_snoc {z z' : World G × State G × Bool} {y} (e : z'.1.committed = z.1.committed ++ [y])
    (old : ∀ no < z.1.committed.length, keyAt z' no = keyAt z no) : keysOf z' = (keyAt z' z.1.committed.length).toList ++ keysOf z := by
  rw [keysOf, e, List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.filterMap_append, List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))]
  cases h : keyAt z' z.1.committed.length <;> simp [h, keysOf]
theorem keyAt_step (hG : G.Ok) {z : St (Mid G g)} (h : Reached z) (un : z.2.2 = false) {x : Move G} {r}
    (hr : r ∈ (step Task.plan (midMode g) x z).support) (ur : r.2.2.2 = false) (hno : no < z.1.committed.length) :
    keyAt r.2 no = keyAt z no := by
  obtain ⟨w, s, l⟩ := z
  obtain rfl : l = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  rcases step_dues hG W hr ur with ⟨e, W'⟩ | ⟨w', a, κ, I, aim, -, π, u, pw, -, e, W'⟩
  · exact keyAt_stays (ds' := []) hG W (by rwa [List.append_nil]) (by rw [e]) hno _ _
  · exact keyAt_stays hG W W' (by rw [e, World.with, pw, List.getElem?_append_left hno]) hno _ _

variable {aim : OutputShares} {π : Table G} {u : Fin 1301 → ℤ}
theorem keyAt_new (hG : G.Ok) (W : Well w g s ds) (pw : w'.committed = w.committed) (hb : IsMake a.transcript.task)
    (W' : Well (w'.with I (w'.added a κ aim π + wideOf a u)) g s' (ds ++ [w'.due a κ s])) (l' : Bool) :
    keyAt (w'.with I (w'.added a κ aim π + wideOf a u), s', l') w.committed.length = some (seedOf aim) := by
  have hD : (ds ++ [w'.due a κ s])[w.committed.length]? = some (w'.due a κ s) := W.owes.length ▸ List.getElem?_concat_length ..
  have P := pins_of W' hD
  rw [keyAt_eq hG W'.sane P hb, ← pw]
  obtain ⟨ρ, ht⟩ := hb
  have e : (Up.crowdOf (w'.with I (w'.added a κ aim π + wideOf a u)) w'.committed.length (w'.due a κ s)).tot =
      ((w'.due a κ s).plain 0 0 (Up.keyAdds w' a κ aim π (wideVals u))).tot := by
    have k0 : (w'.due a κ s).base.task.slots = 0 := by rw [due_t, ht]; rfl
    have wd : wideOf a u = fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then wideVals u else 0) := by
      funext j; simp only [wideOf, ht, true_and]
    simp only [Crowd.tot, Crowd.t, Up.crowdOf, Due.plain, World.with, List.getElem?_concat_length, Option.elim, Transcript.after_plain k0,
      Up.keyAdds, wd]
  rw [seedOf, e, Up.tot_make hG P.pays.ok ht 0 0 (x := .seedCoin) nofun nofun, Up.tot_make hG P.pays.ok ht 0 0 (x := .key) nofun nofun]
  rfl
theorem keysOf_init : keysOf (G := G) (World.empty, GameState.init.2, false) = [] := rfl

theorem mem_keysOf (hG : G.Ok) (W : Well w g s ds) {C : Crowd G} (hC : C ∈ w.crowds ds) (m : ∃ ρ, C.t = .keygen ρ) (l : Bool) :
    seedOf C.tot ∈ keysOf (w, s, l) := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
  rw [Up.crowds_get, Option.map_eq_some_iff] at hn
  obtain ⟨D, hD, rfl⟩ := hn
  have hb : IsMake D.base.task := by
    have : (D.base.afterCommit.task matches .keygen _) = true := by obtain ⟨ρ, m⟩ := m; rw [show D.base.afterCommit.task = .keygen ρ from m]
    rw [Transcript.after_t] at this
    rcases e : D.base.task with ρ | ⟨_, _, _, _ | _, _⟩ | _ <;> rw [e] at this <;> first | exact ⟨_, rfl⟩ | cases this
  exact List.mem_filterMap.2 ⟨n, List.mem_reverse.2 (List.mem_range.2 (W.owes.length ▸ (List.getElem?_eq_some_iff.1 hD).1)),
    keyAt_eq hG W.sane (pins_of W hD) hb⟩
theorem key_of_whole (hG : G.Ok) (W : Well w g s ds) (hs : ¬ s.Split) {M : Mat} {key : KeyInfo} {k : Pair} (hne : (G.members key.committee).Nonempty)
    (h : s.Consistent M key k) (l : Bool) : (key.rho, k) ∈ keysOf (w, s, l) := by
  obtain ⟨rng, -, -, c, c0, hc⟩ := h
  have card : G.f key.committee + 1 ≤ #(G.members key.committee \ G.corrupt) := by
    obtain ⟨-, hc, hr⟩ := hG.2 key.committee
    rcases hr with hr | ⟨ht, htn, -⟩
    · exact absurd hr hne.ne_empty
    have e := Finset.card_sdiff_add_card_inter (G.members key.committee) G.corrupt
    unfold Setup.f at hc ⊢
    omega
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt card)
  obtain ⟨v, hv⟩ : ∃ v, ∀ x ∈ s.stored, x.2.1.keyNo = key.keyNo → s.Agrees x.2.1 v := not_not.1 fun h => hs ⟨_, h⟩
  have cv : c 0 = v := by
    obtain ⟨c', rfl, hc'⟩ := hv _ (hc i hi) rfl
    exact curve_unique ((point_injOn hG key.committee).mono fun a ha => (mem_sdiff.1 ha).1) (fun a _ => (point_le hG a).2) card
      (fun a ha => hc' a ha _ (hc a ha)) 0 (Nat.zero_le _)
  obtain ⟨C₀, h₀, made, r, K, hK, cardK, held₀⟩ : ∃ C₀ ∈ w.crowds ds, C₀.Made g key ∧ ∃ r, ∃ K ⊆ C₀.t.parties \ G.corrupt,
      C₀.t.f + 1 ≤ #K ∧ ∀ j ∈ K, (j, C₀.made g, keyStored r (C₀.E j)) ∈ s.stored := by
    obtain ⟨C, hC, d, h⟩ := Hand.wrote W.tidy (hc i hi)
    rcases h.how with ⟨m, t27, e, -⟩ | ⟨S, k₀, ρ, m, -, e, -⟩
    · change key = _ at e
      have home : key.committee = C.t.committee := by rw [e]; rfl
      refine ⟨C, hC, e ▸ Hand.made_self m t27, (C.rep d 1).sum, G.members key.committee \ G.corrupt, by rw [(Hand.make_old m).1, home],
        by rw [Task.f, ← home]; exact card, fun j hj => ?_⟩
      obtain ⟨d', h', e'⟩ := Hand.wrote_same hG W.tidy hC h (hc j hj) rfl
      rcases h'.how with ⟨-, -, -, sh⟩ | ⟨_, _, _, m', -⟩
      · rw [← e, ← e', ← sh]; exact hc j hj
      · obtain ⟨_, m⟩ := m; cases m.symm.trans m'
    · obtain ⟨C₀, h₀, made, rest⟩ := Hand.anchor hG W _ C hC rfl S k₀ (.inr ⟨ρ, m⟩)
      change key = _ at e
      exact ⟨C₀, h₀, e ▸ Hand.made_moved m (Hand.crowd_facts W.tidy hC).1 made, rest⟩
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt cardK)
  obtain ⟨c₁, e₁, hc₁⟩ := hv _ (held₀ j hj) made.of
  obtain ⟨c', e, hc'⟩ := Hand.key_curve hG W h₀ made.make r
  have hon : K ⊆ G.members C₀.t.committee \ G.corrupt := (Hand.make_old made.make).1 ▸ hK
  have ev : v = keyStored r C₀.tot := by
    rw [← e₁, curve_unique ((point_injOn hG C₀.t.committee).mono fun a ha => (mem_sdiff.1 (hon ha)).1) (fun a _ => (point_le hG a).2) cardK
      (fun a ha => (hc₁ a (hon ha) _ (held₀ a ha)).symm.trans (hc' a (hK ha))) 0 (Nat.zero_le _), e]
  have ek : (centredP fun i => (C₀.tot .key i).1) = k := centredP_eq (fun n hn => by
    rw [← plain_P (G.params key.committee).row k hn, ← c0, cv, ev]
    exact (if_pos (show n < 2944 by omega)).symm) fun n => (flat_small rng n).trans (by norm_num)
  have := mem_keysOf hG W h₀ made.make l
  rw [seedOf, ek] at this
  rw [made.rho]; exact this
end MoulinMajority.Live
