-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCoreAfter`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreFol
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} {t : Task G} {i : Party G} {past : List (Broadcast G)} {live : ℕ}
variable {ok : List (Broadcast G) → ℕ → Outgoing G OutputShares → Prop} {call : Ask → Prop} {fin : List (Broadcast G) → ℕ → β → Prop}
attribute [local instance] noBad

theorem fol_ask {x : Ask} {f : x.Ans → PostCommit G β} (u : call x) (h : ∀ y, Picks x y → Fol ok call Picks fin (f y) past live) :
    Fol ok call Picks fin (ask x >>= f) past live := .ask u h
theorem fol_opened {x step} {f : Vals → PostCommit G β} (u : ok past (liveAt (listed i t.parties t.parties x step) live) (listed i t.parties t.parties x step))
    (h : ∀ r v, Fol ok call Picks fin (f v) (r :: past) (liveAt (listed i t.parties t.parties x step) live)) :
    Fol ok call Picks fin (openChecked t i x step >>= f) past live :=
  fol_bind (fol_listing u fun r _ => fol_fitted fun _ => .done (h r _))
theorem fol_spread {n x more step} {f : Vals × Vals → PostCommit G β} {F F' : List (Field G)} {name name' y form to'}
    (hs : ∀ m : Outgoing G OutputShares, m.step = step → liveAt m live = live)
    (o1 : ∀ m, Shaped t i Tidy F m → ok past live m) (o2 : ∀ r m, Shaped t i Tidy F' m → ok (r :: past) live m)
    (e1 : F.find? Field.Tags = some (.batched name y)) (e2 : F'.find? Field.Tags = some (.echo name' t.partyList to' form []))
    (v1 : Form.span [(y.1, t.groups y.2)] = (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)))
    (v2 : ∀ own o, Van (Form.span form) (cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) own (more o)))
    (h : ∀ r r' v, Fol ok call Picks fin (f v) (r' :: r :: past) live) (hk : t.slots = 0 := by first | rfl | assumption) :
    Fol ok call Picks fin (openBatched t i n x more step >>= f) past live := by
  refine fol_bind (fol_flight ?_ fun r l => ?_)
  · rw [hs _ rfl]
    refine o1 _ (shaped_spread e1 (olds_set t) rfl fun o j => ?_)
    show Van _ (if j ∈ t.parties then _ else 0)
    rw [v1]; split_ifs
    exacts [van_symbols _ _ _ _, van_zero _]
  · rw [hs _ rfl]
    exact fol_fitted fun own => fol_listing (o2 r _ (shaped_list e2 (olds_set t) fun o _ _ => by simpa using v2 _ o))
      fun r' _ => fol_fitted fun _ => .done (h r r' _)
theorem per_zero (f : ℕ) : ceilDiv 0 (f + 1) = 0 := by simp [ceilDiv]
theorem fol_storing {s key share} {F : List (Field G)} {name by' to'} {fin : List (Broadcast G) → ℕ → Unit → Prop} (u : call (.store key share))
    (u' : call (.report key)) (o : ∀ m, Shaped t i Tidy F m → ok past live m) (e : F.find? Field.Tags = some (.echo name by' to' [] []))
    (es : s = by'.toFinset) (h : ∀ r, fin (r :: past) live ()) (hk : t.slots = 0 := by first | rfl | assumption) :
    Fol ok call Picks fin (storing s key share) past live :=
  fol_ask u fun _ _ => fol_flight (o _ (shaped_empty e es rfl fun _ => rfl)) fun r _ => .ask u' fun _ _ => .done (h r)
theorem fields_at {n : ℕ} {now : List (Broadcast G)} (h : now.length = n) (lv : ℕ) (m : Outgoing G OutputShares)
    (u : Shaped t i Tidy (t.rounds.getD n []) m) : Fields t i now lv m := by subst h; exact u
theorem fol_tagTest {n c of e x y more} {s : List (Party G)} {f : Unit → PostCommit G β} {call} {fin : List (Broadcast G) → ℕ → β → Prop}
    (h : past.length = n) (es : t.testers = s.toFinset) (c2 : c = 2 ∨ c = 3 := by simp)
    (fl : (List.range 4).map (fun j => t.rounds.getD (n + j) []) = tagTestRounds s c) (v : ∀ r o, Van (8 * (c - 2), 16 * (c - 2)) (more r o))
    (k : ∀ now, now.length = n + 4 → Fol (Fields t i) call Picks fin (f ()) now 0) (hk : t.slots = 0 := by first | rfl | assumption) :
    Fol (Fields t i) call Picks fin (tagTest t i of e x y more >>= f) past 0 := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, tagTestRounds, List.cons.injEq, and_true] at fl
  obtain ⟨f0, f1, f2, f3⟩ := fl
  have one {now : List (Broadcast G)} {j name k} {z : OutputShares → _} (a : now.length = n + j) (b : t.rounds.getD (n + j) [] =
      [.echo name s s (List.replicate 1 [(false, 8), (true, 16)]).flatten]) :
      Fields t i now 0 (listed i t.testers t.testers (fun o => narrow (z o)) (.tag k of x y)) :=
    fields_at a _ _ (shaped_list (by rw [b]; rfl) es fun o _ _ => (van_narrow _).mono (by simp [Form.span, span]) (by simp [Form.span, span]))
  refine fol_bind ?_
  unfold tagTest
  refine fol_bind (fol_listing (one (j := 0) h f0) fun r₁ _ => fol_fitted fun _ => .done ?_)
  refine fol_bind (fol_listing (fields_at (n := n + 1) (by simp [h]) _ _ (shaped_list (by rw [f1]; rfl) es fun o _ _ => ?_))
    fun r₂ _ => fol_fitted fun _ => .done ?_)
  · refine (van_cat (van_cat (v _ o))).mono ?_ ?_ <;> rcases c2 with rfl | rfl <;> simp [Form.span, span]
  refine fol_bind (fol_listing (one (j := 2) (by simp [h]) f2) fun r₃ _ => fol_fitted fun _ => .done ?_)
  refine fol_bind (fol_listing (one (j := 3) (by simp [h]) f3) fun r₄ _ => fol_fitted fun _ => .done ?_)
  unfold require; split_ifs
  exacts [.done (k _ (by simp [h])), .fail]
theorem keying_shape {ρ} (h : past.length = 23) (rid no of) : Follows (Fields (.keygen ρ) i) (Stores fun y => y.runNo = no ∧ y.keyNo = of ∧ y.committee = ρ)
    Picks (fun _ _ => True) (keygenFinish (.keygen ρ) i rid no of) past 0 := by
  refine Fol.follows ?_
  unfold keygenFinish
  refine fol_flight (fields_at h _ _ (shaped_none rfl rfl)) fun r l => ?_
  refine fol_opened (fields_at (now := r :: past) (n := 24) (by simp [h]) _ _ (shaped_list rfl (olds_set _) fun o u _ => ?_)) fun r₂ v => ?_
  · exact (van_of_cut u).mono (by simp [Form.span, span]) (Nat.zero_le _)
  refine fol_ask trivial fun A _ => fol_ask trivial fun w _ => ?_
  refine fol_spread (fun m e => by unfold liveAt; rw [e]) (fields_at (n := 25) (by simp [h]) _) (fun r => fields_at (n := 26) (by simp [h]) _)
    rfl rfl (by simp [Form.span, span, Task.groups, per_zero]) (fun own o => ?_) fun r₃ r₄ v => ?_
  · exact (van_cat (van_cat (van_cut _ _))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, per_zero])
  exact fol_require fun _ => fol_require fun _ => fol_tagTest (n := 27) (c := 2) (by simp [h]) ((if_pos rfl).trans (olds_set _)) (by simp) rfl
    (fun _ _ => van_zero _) fun now e => fol_storing ⟨rfl, rfl, rfl⟩ trivial (fields_at (n := 31) e _) rfl (olds_set _) fun _ => trivial
theorem loading_shape {S key K w T} (h : past.length = 17) (word told) : Follows (Fields (.batch S key ⟨K, 0, w, T⟩) i) (Stores fun _ => False)
    Picks (fun now _ => now.length = 19) (openMaskedKey (.batch S key ⟨K, 0, w, T⟩) i key word told) past 0 := by
  refine Fol.follows ?_
  unfold openMaskedKey
  refine fol_spread (fun m e => by unfold liveAt; rw [e]) (fields_at h _) (fun r => fields_at (n := 18) (by simp [h]) _)
    rfl rfl (by simp [Form.span, span, Task.groups, per_zero]) (fun own o => ?_) fun r₃ r₄ v => fol_ask trivial fun _ _ => .done (by simp [h])
  exact (van_cat (van_zero (0, 0))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, per_zero])
theorem handing_shape {S key ρ} (h : past.length = 3) (no) : Follows (Fields (.reshare S key ρ) i)
    (Stores fun y => y = { key with runNo := no, committee := ρ }) Picks (fun _ _ => True) (resharing (.reshare S key ρ) i key ρ no) past 0 := by
  refine Fol.follows ?_
  unfold resharing
  refine fol_flight (fields_at h _ _ (shaped_none rfl rfl)) fun r l => ?_
  refine fol_require fun hi => fol_tagTest (n := 4) (c := 3) (by simp [h]) ?_ (by simp) rfl (fun _ _ => van_narrow _)
    fun now e => fol_storing rfl trivial (fields_at (n := 8) e _) rfl (news_set _) fun _ => trivial
  rw [Task.testers, if_neg (ne_empty_of_mem hi)]; exact news_set _
theorem live_count {γ : Type} {ts : List ℕ} {c : ℕ → Option γ} (hp : ts.Pairwise (· < ·)) (h : ∀ τ, c τ ≠ none → τ < 32 ∧ τ ∈ ts) :
    (ts.filter (c · ≠ none)).length = (List.range 32).countP (c · ≠ none) := by
  rw [List.countP_eq_length_filter]
  refine ((List.perm_ext_iff_of_nodup ((hp.imp ne_of_lt).filter _) (List.nodup_range.filter _)).2 fun τ => ?_).length_eq
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun u => ⟨(h τ u.2).1, u.2⟩, fun u => ⟨(h τ u.2).2, u.2⟩⟩
theorem signing_shape (pool ts msg) (hp : ts.Pairwise (· < ·)) (hk : t.slots = 0) :
    Follows (fun now live m => ∀ taken, Shaped t i Tidy ((onlineRounds t ts.length live taken).getD (now.length - past.length) []) m)
      (Stores fun _ => False) Picks (fun _ _ => True) (signing t i pool ts msg) past 0 := by
  have at' {n : ℕ} {now : List (Broadcast G)} (h : now.length - past.length = n) (lv : ℕ) (m : Outgoing G OutputShares)
      (u : ∀ taken, Shaped t i Tidy ((onlineRounds t ts.length lv taken).getD n []) m) :
      ∀ taken, Shaped t i Tidy ((onlineRounds t ts.length lv taken).getD (now.length - past.length) []) m := h ▸ u
  refine Fol.follows ?_
  unfold signing
  refine fol_ask trivial fun mu _ => fol_flight (at' (n := 0) (by simp) _ _ fun _ => shaped_empty rfl (olds_set _) rfl fun _ => rfl) fun r l => ?_
  refine fol_spread (F := (onlineRounds t ts.length 0 0).getD 1 []) (F' := (onlineRounds t ts.length 0 0).getD 2 []) (fun m e => by unfold liveAt; rw [e])
    (fun m u => at' (n := 1) (by simp) _ _ fun _ => u) (fun r m u => at' (n := 2) (by simp; omega) _ _ fun _ => u)
    rfl rfl (by simp [Form.span, span, Task.groups, per_zero]) (fun own o => ?_) fun r₂ r₃ w => fol_ask trivial fun pick hk => ?_
  · exact (van_cat (van_zero (0, 0))).mono (by simp [Form.span, span, per_zero]) (by simp [Form.span, span, Task.groups])
  have e := live_count (c := fun τ => (pick τ).map (·.c)) hp fun τ u => by
    have := hk τ (by simpa using u)
    exact ⟨this.1, by by_contra n; exact this.2 (by simp [List.idxOf?_eq_none_iff.2 n])⟩
  refine fol_require fun _ => fol_opened (at' (n := 3) (by simp; omega) _ _ fun _ => shaped_list rfl (olds_set _) fun o _ _ => ?_) fun r₄ v => ?_
  · exact (van_tries _ _).mono (by simpa [Form.span, span, liveAt] using e.le) (Nat.zero_le _)
  refine fol_opened (at' (n := 4) (by simp; omega) _ _ fun _ => shaped_list rfl (olds_set _) fun o _ _ => ?_) fun r₅ v => ?_
  · exact (van_tries _ _).mono (by simpa [Form.span, span, liveAt] using e.le) (Nat.zero_le _)
  exact fol_require fun _ => .fly (at' (n := 5) (by simp; omega) _ _ fun _ => shaped_none rfl rfl) fun _ _ => .fail
end MoulinHelped.Adaptive.OnBytes.Linking.Core
