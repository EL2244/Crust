import MoulinHelped.Adaptive.Proof.MoreNeat
import MoulinHelped.Adaptive.Proof.MoreBoxed
/-! # The draws that a round spends -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {a : OnlineRun G} {κ : Lot G → Lot G} {L : Links G} {k k' : ℕ} {p p' : Fin 32 × Fin 4}

/-- A program that can run on quiet calls alone has one run. -/
theorem Goes.quiet_eq {α : Type} {q : OverIdeal α} {τ' : Calls} {b b' : α} (h' : Goes (box G g) q l τ' b' l₁') (e : seen τ' = [])
    (h : Goes (box G g) q l τ b l₁) : τ = τ' ∧ b = b' ∧ l₁ = l₁' := by
  induction h' generalizing τ with
  | ret => cases h; exact ⟨rfl, rfl, rfl⟩
  | @ask c k l a l₂ τ' b' l₃ m _ ih =>
    have q : Quiet c := by
      by_contra q
      simp [seen, Talk.seen, q] at e
    have e' : seen τ' = [] := by simpa [seen, Talk.seen, List.filter_cons, q] using e
    obtain ⟨r, er, -⟩ := (hush (G := G) (g := g)).quiet c l q
    cases h with
    | ask m' h =>
      rw [er, PMF.mem_support_pure_iff] at m m'
      cases m.trans m'.symm
      obtain ⟨rfl, rfl, rfl⟩ := ih e' h
      exact ⟨rfl, rfl, rfl⟩
theorem now_get (lt : k < n.coins.length) : n.coins[k]? = some (now ω n k) := by
  simp [now, List.getElem?_eq_getElem lt]
theorem now_congr (e : n₁.coins = n.coins) : now ω n₁ = now ω n := by funext k; simp only [now, e]
theorem spend_same (a : OnlineRun G) (κ : Lot G → Lot G) (n : Notes G) : let m := (spend a κ n).2
    m.moved = n.moved ∧ m.masks = n.masks ∧ m.sent = n.sent ∧ m.sums = n.sums ∧ m.extra = n.extra ∧ m.coins.length = n.coins.length := by
  unfold spend
  cases (n.moved[a.own.1]?.bind fun y => n.coins[y.k]?.map (y.k, ·)) with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some y => exact ⟨rfl, rfl, rfl, rfl, rfl, List.length_set⟩
theorem spend_at (hy : n.moved[a.own.1]? = some y) (lt : y.k < n.coins.length) : (spend a κ n).1 = lot (now ω n) y.k a.party a.place ∧
    (∀ k, shorn (now ω (spend a κ n).2 k) = shorn (now ω n k)) ∧ ∀ k i p, lot (now ω (spend a κ n).2) k i p =
      if k = y.k ∧ i = a.party ∧ p = a.place then κ (lot (now ω n) k i p) else lot (now ω n) k i p := by
  have e (k : ℕ) : now ω (spend a κ n).2 k = if k = y.k then let c := now ω n k
      { c with round := update c.round a.party (update (c.round a.party) a.place.1
        (update (c.round a.party a.place.1) a.place.2 (κ (c.round a.party a.place.1 a.place.2)))) } else now ω n k := by
    simp only [spend, hy, Option.bind_some, now_get (ω := ω) lt, Option.map_some, Option.elim]
    split_ifs with h
    · subst h; simp only [now, List.getElem?_set_self lt, Option.getD_some]
    · simp only [now, List.getElem?_set_ne (Ne.symm h)]
  refine ⟨by simp only [spend, hy, Option.bind_some, now_get (ω := ω) lt, Option.map_some, Option.elim], fun k => ?_, fun k i p => ?_⟩
  · rw [e]; split_ifs <;> rfl
  · simp only [lot, e]
    by_cases h : k = y.k
    · simp only [h, if_true, true_and]
      by_cases hi : i = a.party
      · subst hi
        rw [update_self]
        by_cases h1 : p.1 = a.place.1
        · rw [h1, update_self]
          by_cases h2 : p.2 = a.place.2
          · rw [h2, update_self, if_pos ⟨rfl, Prod.ext h1 h2⟩]
          · rw [update_of_ne h2, if_neg fun q => h2 (congrArg Prod.snd q.2)]
        · rw [update_of_ne h1, if_neg fun q => h1 (congrArg Prod.fst q.2)]
      · rw [update_of_ne hi, if_neg fun q => hi q.1]
    · simp only [h, if_false, false_and]
theorem lookup_none {d : Transcript G} : L.lookup d = none ↔ d ∉ L.map (·.1) := by
  rw [List.lookup_eq_none_iff, List.mem_map]
  exact ⟨fun h ⟨y, hy, e⟩ => by simpa [e] using h y hy, fun h y hy => by simpa using fun e => h ⟨y, hy, e.symm⟩⟩
theorem linked_old (h : a.transcript ∈ L.map (·.1)) : (linked a L n).2 = (L, n) := by
  unfold linked
  cases e : L.lookup a.transcript with
  | none => exact absurd h (lookup_none.1 e)
  | some π => rfl
theorem linked_new (h : a.transcript ∉ L.map (·.1)) : let v := spend a (fun v => (0, v.2.1, 0)) n
    linked a L n = (v.1.1, L ++ [(a.transcript, v.1.1)], { v.2 with masks := update v.2.masks a.transcript (nth v.1.2.2) }) := by
  unfold linked
  rw [lookup_none.2 h]; rfl
theorem linked_same (a : OnlineRun G) (L : Links G) (n : Notes G) : let m := (linked a L n).2.2
    m.moved = n.moved ∧ m.sent = n.sent ∧ m.sums = n.sums ∧ m.extra = n.extra ∧ m.coins.length = n.coins.length ∧
      ∀ d ∈ L.map (·.1), m.masks d = n.masks d := by
  by_cases h : a.transcript ∈ L.map (·.1)
  · rw [linked_old h]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spend_same a (fun v => (0, v.2.1, 0)) n
    rw [linked_new h]
    exact ⟨h1, h3, h4, h5, h6, fun d hd => (update_of_ne (fun e : d = a.transcript => h (e ▸ hd)) _ _).trans (congrFun h2 d)⟩
theorem drew_same (a : OnlineRun G) (L : Links G) (n : Notes G) : let m := (drew a L n).2
    m.moved = n.moved ∧ m.sent = n.sent ∧ m.sums = n.sums ∧ m.extra = n.extra ∧ m.coins.length = n.coins.length ∧
      m.masks = (linked a L n).2.2.masks := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spend_same a (fun v => (v.1, 0, v.2.2)) (linked a L n).2.2
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := linked_same a L n
  exact ⟨h1.trans e1, h3.trans e2, h4.trans e3, h5.trans e4, h6.trans e5, h2⟩
/-- The draws after the streams of the transcript are there. -/
theorem linked_at (hy : n.moved[a.own.1]? = some y) (lt : y.k < n.coins.length) : let v := lot (now ω n) y.k a.party a.place
    (∀ k, shorn (now ω (linked a L n).2.2 k) = shorn (now ω n k)) ∧
    (∀ k i p, lot (now ω (linked a L n).2.2) k i p = if k = y.k ∧ i = a.party ∧ p = a.place ∧ a.transcript ∉ L.map (·.1) then (0, v.2.1, 0)
      else lot (now ω n) k i p) ∧
    (linked a L n).2.1 = if a.transcript ∈ L.map (·.1) then L else L ++ [(a.transcript, v.1)] := by
  by_cases h : a.transcript ∈ L.map (·.1)
  · rw [linked_old h]; exact ⟨fun _ => rfl, fun _ _ _ => (if_neg fun q => q.2.2.2 h).symm, (if_pos h).symm⟩
  · obtain ⟨e1, e2, e3⟩ := spend_at (ω := ω) (κ := fun v => (0, v.2.1, 0)) hy lt
    intro v
    rw [linked_new h, if_neg h]
    refine ⟨e2, fun k i p => (e3 k i p).trans ?_, by rw [e1]⟩
    exact if_ctx_congr (by simp only [h, not_false_eq_true, and_true]) (fun q => by rw [q.1, q.2.1, q.2.2.1]) fun _ => rfl
/-- The draws after the uniform message is read too. -/
theorem drew_at (hy : n.moved[a.own.1]? = some y) (lt : y.k < n.coins.length) : let v := lot (now ω n) y.k a.party a.place
    (drew a L n).1.2.1 = v.2.1 ∧ (∀ k, shorn (now ω (drew a L n).2 k) = shorn (now ω n k)) ∧
    ∀ k i p, lot (now ω (drew a L n).2) k i p = if k = y.k ∧ i = a.party ∧ p = a.place then
      (if a.transcript ∈ L.map (·.1) then v.1 else 0, 0, if a.transcript ∈ L.map (·.1) then v.2.2 else 0) else lot (now ω n) k i p := by
  obtain ⟨s1, -, -, -, s5, -⟩ := linked_same a L n
  obtain ⟨e1, e2, -⟩ := linked_at (ω := ω) (L := L) hy lt
  obtain ⟨f1, f2, f3⟩ := spend_at (ω := ω) (κ := fun v => (v.1, 0, v.2.2)) (n := (linked a L n).2.2) (s1 ▸ hy) (s5 ▸ lt)
  refine ⟨?_, fun k => (f2 k).trans (e1 k), fun k i p => (f3 k i p).trans ?_⟩
  · rw [drew, f1, e2]; split_ifs <;> rfl
  · by_cases q : k = y.k ∧ i = a.party ∧ p = a.place
    · obtain ⟨rfl, rfl, rfl⟩ := q
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, e2]
      by_cases h : a.transcript ∈ L.map (·.1) <;> simp only [h, and_self, not_true, not_false_eq_true, and_false, if_true, if_false]
    · rw [if_neg q, if_neg q, e2, if_neg fun r => q ⟨r.1, r.2.1, r.2.2.1⟩]

/-! ## Places -/
theorem crowd_mem {no : ℕ} (h : (crowds w)[no]? = some C) : C ∈ crowds w := List.mem_of_getElem? h
theorem Roster.index (ro : Roster w) (hC : C ∈ crowds w) : (crowds w)[C.no]? = some C := by
  obtain ⟨no, h⟩ := List.getElem?_of_mem hC
  rw [(ro.one no C h).1, h]
theorem Lane.record (h : Lane g Sx Sp ω D z n who l) (hC : C ∈ crowds z.w) : ∃ y, n.moved[C.no]? = some y := by
  have := (List.getElem?_eq_some_iff.1 (h.neat.roster.index hC)).1
  exact ⟨_, List.getElem?_eq_getElem (by rw [h.recs.1]; simpa [crowds] using this)⟩
theorem At.eq (h : At z n k p d) (neat : Neat g z) (hC : C ∈ crowds z.w) (under : C.Under d) (hy : n.moved[C.no]? = some y) :
    k = y.k ∧ p = place C d := by
  obtain ⟨C', hC', r, e, y', hy', ek⟩ := h
  obtain rfl := neat.roster.apart C hC C' hC' d under r.under
  cases hy.symm.trans hy'
  exact ⟨ek.symm, e.symm⟩
theorem Neat.stepped (neat : Neat g z) (hC : C ∈ crowds z.w) (under : C.Under d) (m : z.s.Marked i d) : Stepped z.s C i d := by
  obtain ⟨C', hC', st⟩ := neat.marks i d m
  obtain rfl := neat.roster.apart C hC C' hC' d under (st.round neat hC').1.under
  exact st
theorem Neat.linked (neat : Neat g z) (m : z.s.Marked i d) : d ∈ z.links.map (·.1) :=
  let ⟨_, hC, st⟩ := neat.marks i d m; (st.round neat hC).2.2.1
theorem Starts.unmarked (st : Starts g z t u C) (neat : Neat g z) : ¬ z.s.Marked u.a.party u.a.transcript :=
  fun m => st.new.1 (neat.stepped (crowd_mem st.crowd) st.under.1 m)
theorem Starts.no (st : Starts g z t u C) (neat : Neat g z) : C.no = u.a.own.1 := (neat.roster.one _ _ st.crowd).1
/-- No earlier step of the party has used the place of this round. -/
theorem Starts.unused (st : Starts g z t u C) (h : Lane g Sx Sp ω D z n who l) (most : C.at u.a.transcript ≤ 6) (hy : n.moved[u.a.own.1]? = some y)
    (at' : At z n y.k u.a.place d) : who d ≠ some u.a.party ∧ ¬ z.s.Marked u.a.party d := by
  obtain ⟨C', hC', r, e, y', hy', ek⟩ := at'
  have no := (h.recs.2 _ y hy).2 _ y' hy' ek
  have : C' = C := Option.some.inj ((h.neat.roster.index hC').symm.trans (no ▸ st.crowd))
  subst this
  have bad (s : Stepped z.s C' u.a.party d) : False := st.new.2 d s most (e.trans st.log.2)
  refine ⟨fun w => ?_, fun m => bad (h.neat.stepped hC' r.under m)⟩
  obtain ⟨C'', hC'', s⟩ := h.drawn.first d _ w
  obtain rfl := h.neat.roster.apart C' hC' C'' hC'' d r.under (s.round h.neat hC'').1.under
  exact bad s
/-- So the draws at this place stand as they were drawn. -/
theorem Starts.lot (st : Starts g z t u C) (h : Lane g Sx Sp ω D z n who l) (most : C.at u.a.transcript ≤ 6) (hy : n.moved[u.a.own.1]? = some y) :
    lot (now ω n) y.k u.a.party u.a.place = lot ω y.k u.a.party u.a.place := by
  have := h.drawn.round y.k u.a.party u.a.place
  dsimp only at this
  rw [this, if_neg fun ⟨d, a, w⟩ => (st.unused h most hy a).1 w, if_neg fun ⟨d, a, m⟩ => (st.unused h most hy a).2 m,
    if_neg fun ⟨d, a, w⟩ => (st.unused h most hy a).1 w]
end MoulinHelped.Adaptive.More
