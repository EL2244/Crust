import MoulinHelped.Proof.Findings.CleanBase
import MoulinHelped.Proof.Packed.FindRunAll
import MoulinHelped.Proof.Packed.FlowAll
noncomputable section
namespace MoulinHelped.Find
open Classical Finset MoulinHelped.Packed
variable {G : Setup} {t : Task G} {h : RoundLog G} {w : Party G → Response G}

def replyAt (h : RoundLog G) (n : ℕ) : Broadcast G := (h.rounds.map (·.2.broadcast)).getD (n - 1) {}
theorem replyAt_eq {n : ℕ} {y} (e : h.rounds[n]? = some y) : replyAt h (n + 1) = y.2.broadcast := by
  simp [replyAt, List.getD_eq_getElem?_getD, e]
theorem replayed_after {β : Type} {p : PreCommit G β} {l : List (Broadcast G)} {n s} (h : (replayed p l)[n]? = some s) :
    ∃ f, p.after ((l.take n).map fun r => (r, r.list)) = .send s f := by
  induction l generalizing p n with
  | nil => cases p <;> cases h
  | cons r l ih =>
    cases p with
    | send s' k =>
      cases n with
      | zero => cases h; exact ⟨k, PartySteps.after_nil _⟩
      | succ n => exact ih (p := k r r.list) h
    | _ => cases h
theorem stage_of (ok : Ok t) (i : Party G) (l : List (Broadcast G)) : let γ (n : ℕ) := l.getD (n - 1) {}
    let p := (t.plan.party t i).after (l.map fun r => (r, r.list))
    (∀ s k, p = .send s k → s = Packed.sentAt t γ i (l.length + 1)) ∧ (i ∈ t.holders → p = .fail → ¬ Goes t γ (min l.length 17)) := by
  intro γ p
  have h := stages G t ok t.plan i ⟨t, l.reverse⟩ rfl
  have e₁ : (⟨t, l.reverse⟩ : Transcript G).gots = l.map fun r => (r, r.list) := by simp [Transcript.gots]
  have e₂ : (⟨t, l.reverse⟩ : Transcript G).reply = γ := by funext n; simp [Transcript.reply, γ]
  simp only [e₁, e₂, List.length_reverse] at h
  by_cases go : Goes t γ (min l.length 17)
  · rcases lt_or_ge l.length 18 with lt | ge
    · rw [min_eq_left (by omega)] at go
      obtain ⟨k, e⟩ := (h.1 lt go).1
      exact ⟨fun s k' e' => (PartySteps.send.inj (e'.symm.trans e)).1, fun _ e' => nomatch e'.symm.trans e⟩
    · rw [min_eq_right (by omega)] at go
      have e := (h.2.1 ge go).1
      refine ⟨fun s k' e' => ?_, fun hi e' => ?_⟩
      · have := e'.symm.trans e
        split_ifs at this
      · rw [if_pos hi] at e
        exact nomatch e'.symm.trans e
  · exact ⟨fun s k e' => (nomatch e'.symm.trans (h.2.2 go)), fun _ _ => go⟩
theorem clean_said (ok : Ok t) (hc : h.Clean t w) {n : ℕ} (hn : 1 ≤ n) {y} (e : h.rounds[n]? = some y) {i : Party G}
    (hi : i ∈ t.parties) : y.1 i = said t (replyAt h) (h.shownOwn t w) (n + 1) i := by
  have lt : n < h.rounds.length := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨s, hs, y', hy', he⟩ := hc.replay i hi n hn lt
  obtain rfl : y = y' := Option.some.inj (e.symm.trans hy')
  obtain ⟨k, hk⟩ := replayed_after hs
  have := (stage_of ok i _).1 s k hk
  rw [List.length_take, List.length_map, min_eq_left lt.le] at this
  rw [← he, this, said, sentAt_congr i fun x hx => ?_]
  simp only [replyAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega)]
theorem fold_at (hk : t.slots ≠ 0) {α : Type} (f : α → Bool → Party G → MoulinMajority.Vals) (b : Bool) (j : Party G) {n x : ℕ}
    (hx : x < gives t b (n + 1)) (l : List α) {a : α} (e : l[n]? = some a) :
    l.zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0 b j (place t b (n + 1) + x) = f a b j x := by
  induction l using List.reverseRecOn with
  | nil => cases e
  | append_singleton l a' ih =>
    rw [fold_hands]
    rcases lt_or_ge n l.length with lt | ge
    · have := place_mono t b (show n + 1 + 1 ≤ l.length + 1 by omega)
      rw [place_succ t b (n + 1)] at this
      rw [hands_keep hk (.inl (by omega)), ih (by rwa [List.getElem?_append_left lt] at e)]
    · obtain rfl : n = l.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
      rw [List.getElem?_concat_length] at e
      cases e
      exact hands_at hk hx _ _ j
theorem clean_reads (ok : Ok t) (hc : h.Clean t w) {n : ℕ} (hn : 1 ≤ n) {y} (e : h.rounds[n]? = some y) :
    let p : RoundLog G := { h with rounds := h.rounds.take n }; let γ := replyAt h; let o := h.shownOwn t w
    (2 ≤ n → p.read t (n + 1) y.1 = (past t γ o).read t (n + 1) (said t γ o (n + 1))) ∧
      p.gives t (n + 1) y.1 = (past t γ o).gives t (n + 1) (said t γ o (n + 1)) := by
  intro p γ o
  have lt : n < h.rounds.length := (List.getElem?_eq_some_iff.1 e).1
  have A := readsAlike G t p (past t γ o) (n + 1) y.1 (said t γ o (n + 1)) (by omega) (fun h3 i hi => ?_) (fun h4 => ?_)
    fun i hi => by rw [clean_said ok hc hn e hi]; exact ⟨rfl, rfl⟩
  · exact ⟨fun h2 => A.1 (by omega), A.2⟩
  · obtain ⟨y1, e1⟩ : ∃ y1, h.rounds[1]? = some y1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [p, List.getElem?_take_of_lt (show 1 < n by omega), e1, Option.elim, clean_said ok hc le_rfl e1 hi]
    rfl
  · obtain ⟨y2, e2⟩ : ∃ y2, h.rounds[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [p, List.getElem?_take_of_lt (show 2 < n by omega), e2, Option.elim]
    exact (replyAt_eq e2).symm
theorem clean_true (ok : Ok t) (hc : h.Clean t w) (hf : Made t h) {N : ℕ} (h2 : 2 ≤ N) (hN : N ≤ h.rounds.length)
    (haud : 3 ≤ N → Drawn' t h) : TrueUpTo t (replyAt h) (h.shownOwn t w) N := by
  have get (n) (hn : n < N) : ∃ y, h.rounds[n]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hand {n} (h1 : 1 ≤ n) (hn : n < N) (b) {j} (hj : j ∈ dealtTo t b) {x} (hx : x < gives t b (n + 1)) :
      (h.shownOwn t w j).received b j (place t b (n + 1) + x) = due t (replyAt h) (h.shownOwn t w) (n + 1) b j x := by
    obtain ⟨y, e⟩ := get n hn
    obtain ⟨k, d, hw⟩ := hc.shown j (Tru.seats_old hj)
    obtain ⟨a, -, hp, -⟩ := hf n y e
    have len : (h.rounds.take n).length = n := by rw [List.length_take]; omega
    have : (h.shownOwn t w j).received = h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 := by
      simp only [RoundLog.shownOwn, hw]
    rw [this, fold_at ok.packed (fun y : (Party G → Message G) × View G => (y.2.priv j).received) b j hx _ e, hp, due,
      ← (clean_reads ok hc h1 e).2]
    simp only [if_neg ok.packed, len]
  refine ⟨fun i hi j hj e => hc.pairs i hi j ⟨mem_erase.2 ⟨e.symm, hj⟩, .inr (.inr ok.packed)⟩, fun n a b d j hj x hx => ?_,
    fun j hj x hx => ?_, fun n a b => ?_, fun a => ?_, fun a x _ => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hand (by omega) (by omega) d hj hx]
  · have := hand (n := 1) le_rfl (by omega) true hj (x := x) (hx.trans_le (sizes G t ok).counts.2.2.1)
    rw [place_2, zero_add] at this
    rw [this]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y, e⟩ := get n (by omega)
    obtain ⟨x, hr, -⟩ := hf n y e
    rw [replyAt_eq e]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hr]
      show ∑ j ∈ (if t.slots = 0 then t.dealers.toFinset else t.parties), (y.1 j).sum = _
      rw [if_neg ok.packed]
      exact sum_congr rfl fun j hj => by rw [clean_said ok hc (by omega) e hj]
    · rw [hr]
      show (if j ∈ t.parties ∧ ¬ false = true then (y.1 j).entry j else 0) = _
      rw [if_pos ⟨hj, by simp⟩, clean_said ok hc (by omega) e hj]
  · obtain ⟨y, e⟩ := get 2 (by omega)
    rw [test_three, replyAt_eq e]
    exact haud a y e
  · obtain ⟨y, e⟩ := get 10 (by omega)
    obtain ⟨-, -, -, hw⟩ := hf 10 y e
    rw [replyAt_eq e, hw ok.packed (by rw [List.length_take]; omega), RoundLog.clear, RoundLog.clear, (clean_reads ok hc (by omega) e).1 (by omega)]
theorem clean_unlucky (ok : Ok t) (hc : h.Clean t w) (hf : Made t h) (haud : Drawn' t h) (hl : 2 ≤ h.rounds.length)
    {i : Party G} (hi : i ∈ t.holders) (hfail : (t.plan.party t i).after h.gots = .fail ∨
      ∃ l y, h.rounds = l ++ [y] ∧ l.length = 2 ∧ ¬ RoundLog.SquaresOk t { h with rounds := l } y.1) :
    Unlucky t (values t (pointsOf t (h.shownOwn t w))) := by
  by_contra hb
  have R := trueRun G t ok _ _ _ hl (clean_true ok hc hf hl le_rfl fun _ => haud) hb
  rcases hfail with e | ⟨l, y, e, len, bad⟩
  · refine (stage_of ok i (h.rounds.map (·.2.broadcast))).2 hi (by rw [List.map_map]; exact e) ?_
    rw [List.length_map]
    exact R.2.1
  · have e2 : h.rounds[2]? = some y := by rw [e, ← len, List.getElem?_concat_length]
    have rd := (clean_reads ok hc (by omega) e2).1 le_rfl
    rw [show h.rounds.take 2 = l by rw [e, List.take_left' len]] at rd
    refine bad fun g hg s hs => ?_
    rw [rd]
    exact R.1 g hg s hs
end MoulinHelped.Find
