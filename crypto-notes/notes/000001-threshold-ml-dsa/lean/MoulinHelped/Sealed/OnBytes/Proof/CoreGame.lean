import MoulinHelped.Sealed.OnBytes.Proof.CoreEarly
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Lineage (names_map names_loading)
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H : Hist G} {i : Party G} {z : GameState G} {u : Shelf G}

theorem lookup_new {A C : Type} [BEq A] [LawfulBEq A] {l : List (A × C)} {a b : A} {c d : C} (h : l.lookup a = none) (e : l.lookup b = some d) :
    ((a, c) :: l).lookup b = some d := by rw [List.lookup_cons, beq_false_of_ne fun v => by rw [v, h] at e; cases e]; exact e
theorem next_sent {a : Phase G} {q : PostCommit G (Option ReadyBatch)} {b} (e : a.result = none) (h : Sessions.word a.own q = .sent b) :
    (Sessions.next a a.own q).result.join = none := by cases q <;> cases h; exact congrArg Option.join e
/-! ## Moves of the game -/
/-- A move leaves the mirrors of other runs alone. -/
theorem Mirror.shifted {c c' z' r₁ κ spent p} {m : Memory G} (h : Mirror z r₁ t κ spent p m) (mv : Shifted c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Mirror z' r₁ t κ spent p m := by
  unfold Mirror at h ⊢
  split at h
  · rename_i u _
    obtain ⟨ld, a', ha, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h₆
    obtain ⟨I, hI, tI⟩ := Option.bind_eq_some_iff.1 hT
    refine ⟨ld, a', (mv.early _ (e u)).trans ha, h₁, h₂, h₃, h₄, ?_, by simp [hI, mv.tables I T tI]⟩
    rw [← h₅, own_eq hI tI, own_eq hI (mv.tables I T tI)]
  · obtain ⟨n, ld, a', ha, lt⟩ := h
    exact ⟨n, ld, a', (mv.late _ (List.getElem?_eq_some_iff.1 ha).1 (e' n ld)).trans ha, lt⟩
  · exact h
theorem Mirror.moved {c c' z' r₁ κ spent p} {m : Memory G} (h : Mirror z r₁ t κ spent p m) (mv : Moved c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Mirror z' r₁ t κ spent p m := h.shifted mv.toShifted e e'
theorem tagAt.shifted {c c' z' r₁ j y} {m : Memory G} (h : tagAt z r₁ m j y) (mv : Shifted c c' z z') : tagAt z' r₁ m j y := by
  unfold tagAt at h ⊢
  split at h
  exacts [mv.tags' h, mv.tags h, h]
theorem tagAt.moved {c c' z' r₁ j y} {m : Memory G} (h : tagAt z r₁ m j y) (mv : Moved c c' z z') : tagAt z' r₁ m j y := h.shifted mv.toShifted
/-- A move outside four rounds leaves a waiting run alone. -/
theorem Waits.moved {c c' z' r₁ b n d y} (h : Waits z r₁ b n d y) (mv : Moved c c' z z') (e : some n ≠ c') : Waits z' r₁ b n d y := by
  obtain ⟨a', ha, h⟩ := h
  exact ⟨a', (mv.late _ (List.getElem?_eq_some_iff.1 ha).1 e).trans ha, mv.fast ▸ h⟩
variable (hG : G.Ok) (sd : Sound g) (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
include hG gd
omit hG gd in
theorem starts_low (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (l : List (Party G)) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ t.parties) (gd : Sessions.Good z)
    (room : z.1.runs.length + l.length ≤ G.maxRuns ∧ ((∃ j ∈ l, t.IsLeader j) → leads z.1 < G.maxBatches)) : ∃ res new,
    rights g (l.mapM fun j => (do
      let c ← move .look; let _ ← move (.start j t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G _)) (z, u) = .pure (res, ({ z.1 with runs := z.1.runs ++ new }, z.2), u) ∧
    Sessions.Good ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧
    (new.length ≤ l.length ∧ leads { z.1 with runs := z.1.runs ++ new } ≤ leads z.1 + if ∃ j ∈ l, t.IsLeader j then 1 else 0) ∧
    (∀ j c, res.lookup j = some (.inl c) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    (∀ j ∈ l, j ∉ G.corrupt → (z.2.share t j).isSome → ∃ c, res.lookup j = some (.inl c)) := by
  induction l generalizing z with
  | nil => exact ⟨[], [], by rw [List.append_nil]; rfl, by rwa [List.append_nil], ⟨le_rfl, by simp⟩, nofun, nofun⟩
  | cons j l ih =>
    rw [List.length_cons] at room
    have m : fixed (ora g) (Sessions.core (.start j t) z) = .pure (if z.1.Starts j t (z.2.share t j).isSome then (.sent {}, z.1.begun Task.plan j t, z.2)
        else (.quiet, z)) := by
      rw [core_eq', answer_start]
      refine (PMF.pure_map ..).trans ?_
      split_ifs <;> rfl
    have st (hj : j ∉ G.corrupt) (sh : (z.2.share t j).isSome) : z.1.Starts j t (z.2.share t j).isSome :=
      ⟨ok, mem_sdiff.2 ⟨mem_union_left _ (sub j (.head _)), hj⟩, by omega, sh, fun u => by
        have := room.2 ⟨j, .head _, u⟩; subst ht; exact this⟩
    have ld : leads (z.1.begun Task.plan j t) = leads z.1 + if t.IsLeader j then 1 else 0 := by
      simp [leads, World.begun, List.countP_append, List.countP_cons, ht, Task.cap]
    have nj := (List.nodup_cons.1 nd).1
    have one {y z₁} (e : fixed (ora g) (Sessions.core (.start j t) z) = .pure (y, z₁)) : rights g (do
        let c ← move .look; let _ ← move (.start j t); let c' ← move .look
        pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G (Party G × (ℕ ⊕ ℕ))) (z, u) =
        .pure ((j, if z.1.runs.length < z₁.1.runs.length then Sum.inl z.1.runs.length else .inr 0), z₁, u) :=
      (rights_then _ rights_look).trans ((rights_then _ (rights_same (fun _ _ _ e => by cases e) none e)).trans (rights_then _ rights_look))
    split_ifs at m with s
    · obtain ⟨res, new, e₁, e₂, e₃, e₄, e₅⟩ := ih (z := (z.1.begun Task.plan j t, z.2)) (List.nodup_cons.1 nd).2 (fun k u => sub k (.tail _ u))
        (good_step hG (.start j t) (.inl trivial) gd (does_of m)).1 ⟨by simp only [World.begun, List.length_append, List.length_singleton]; omega, fun ⟨k, mk', u⟩ => by
          rw [ld, if_neg fun v : t.IsLeader j => nj (by cases u.symm.trans v; exact mk')]; exact room.2 ⟨k, .tail _ mk', u⟩⟩
      simp only [World.begun, List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at e₁ e₂ e₄
      have e₆ := e₃.2
      rw [ld] at e₆
      simp only [World.begun, List.append_assoc, List.singleton_append] at e₆
      refine ⟨(j, .inl z.1.runs.length) :: res, freshRun j t :: new, ?_, e₂, ⟨by simpa using e₃.1, e₆.trans (by
        by_cases v : t.IsLeader j
        · rw [if_pos v, if_neg fun ⟨k, mk', u⟩ => nj (by cases u.symm.trans v; exact mk'), if_pos ⟨j, .head _, v⟩]
        · simp [v])⟩, fun k c u => ?_, fun k u hk sh => ?_⟩
      · rw [List.mapM_cons, rights_then _ (one m), if_pos (by simp [World.begun])]
        exact rights_then _ e₁
      · rw [List.lookup_cons] at u; split at u
        · rename_i v; cases u; cases eq_of_beq v; simp
        · exact ⟨(Nat.le_succ _).trans (e₄ k c u).1, (e₄ k c u).2⟩
      · by_cases v : k = j
        · exact ⟨z.1.runs.length, by simp [v]⟩
        · rw [List.lookup_cons, beq_false_of_ne v]; exact e₅ k ((List.mem_cons.1 u).resolve_left v) hk sh
    · obtain ⟨res, new, e₁, e₂, e₃, e₄, e₅⟩ := ih (z := z) (List.nodup_cons.1 nd).2 (fun k u => sub k (.tail _ u)) gd
        ⟨by omega, fun ⟨k, mk', u⟩ => room.2 ⟨k, .tail _ mk', u⟩⟩
      refine ⟨(j, .inr 0) :: res, new, ?_, e₂, ⟨by rw [List.length_cons]; omega, e₃.2.trans (by
        split_ifs with v w <;> first | omega | exact (w (v.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim)⟩, fun k c u => ?_, fun k u hk sh => ?_⟩
      · rw [List.mapM_cons, rights_then _ (one m), if_neg (lt_irrefl _)]
        exact rights_then _ e₁
      · rw [List.lookup_cons] at u; split at u
        · cases u
        · exact e₄ k c u
      · have v : k ≠ j := fun v => s (st (v ▸ hk) (v ▸ sh))
        rw [List.lookup_cons, beq_false_of_ne v]; exact e₅ k ((List.mem_cons.1 u).resolve_left v) hk sh
/-- The runs of all honest parties of a task start. -/
theorem game_start (ok : t.Ok) (bt : Batched t) (room : z.1.runs.length + min G.n 128 ≤ G.maxRuns ∧ leads z.1 < G.maxBatches) : ∃ res new,
    rights g ((honest t.parties).mapM fun j => (do
      let c ← move .look; let _ ← move (.start j t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G _)) (z, u) = .pure (res, ({ z.1 with runs := z.1.runs ++ new }, z.2), u) ∧
    Sessions.Good ({ z.1 with runs := z.1.runs ++ new }, z.2) ∧ new.length ≤ min G.n 128 ∧ leads { z.1 with runs := z.1.runs ++ new } ≤ leads z.1 + 1 ∧
    (∀ j c, res.lookup j = some (.inl c) → z.1.runs.length ≤ c ∧ (z.1.runs ++ new)[c]? = some (freshRun j t)) ∧
    ∀ j ∈ t.parties \ G.corrupt, (z.2.share t j).isSome → ∃ c, res.lookup j = some (.inl c) := by
  obtain ⟨S, key, n, ht⟩ := bt
  have len : (honest t.parties).length ≤ min G.n 128 := by
    rw [honest, length_sort]
    exact le_min ((card_le_univ _).trans_eq (Fintype.card_fin _)) ((card_le_card (sdiff_subset.trans ok.1)).trans (Packed.card_on_le hG _))
  obtain ⟨res, new, e₁, e₂, ⟨e₃, e₄⟩, e₅, e₆⟩ := starts_low (g := g) (u := u) hG ht ok (honest t.parties) (sort_nodup ..)
    (fun j m => (mem_sdiff.1 ((mem_sort _).1 m)).1) gd ⟨by omega, fun _ => room.2⟩
  exact ⟨res, new, e₁, e₂, e₃.trans len, e₄.trans (by split_ifs <;> omega), e₅, fun j m sh => e₆ j ((mem_sort _).2 m) (mem_sdiff.1 m).2 sh⟩
include sd keep
/-- The streams of honest pairs in the table of a session. -/
def Tabled (g : Fix G) (z : GameState G) (t : Task G) (root : Root G) (rid : Dig) : Prop :=
  ∀ T ∈ z.1.tables.lookup (sidOf t root rid), ∀ a b, Shut (pairOf a b) →
    let y := base g (.streams (g (.inl (.key rid (pairOf a b)))) a b)
    T a b = if a < b then update y .online (g (.inl (.lane rid (a, b)))) else y
variable {root : Root G} (ad : Admits x.i (mine recs x.i) t) (hi : x.i ∉ G.corrupt)
include ad hi
omit hG sd gd keep hi in
theorem attempts_pos : t.attempts ≠ 0 := by
  obtain ⟨S, key, n, -, -, rfl, -⟩ := after_batched ad.2.1
  have := ad.1.2.2.2.1
  simp only [Task.attempts]; omega
/-- The reply to round 1. -/
theorem game_first {no rounds} (rt : root x.i = .inl no) (below : ∀ j c, root j = .inl c → c < z.1.runs.length) (fresh : z.1.runs[no]? = some (freshRun x.i t))
    (tb : Tabled g z t root x.rid) : ∃ z', rights g (move (.reply no (firstReply root x.rid)
      ⟨fun j => if j ∈ G.corrupt then some (lined g K x.i x.rid j) else none, 0, ∅⟩) (some (x, 0))) (z, u) =
      .pure ((batchAt D g K recs t x []).1.1, z', u) ∧ Moved (some no) none z z' ∧ z'.2 = z.2 ∧ Tabled g z' t root x.rid ∧
    (∀ I, I ≠ sidOf t root x.rid → z'.1.tables.lookup I = z.1.tables.lookup I) ∧
    Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) ⟨no, rounds, none, false, none, 0⟩ (batchAt D g K recs t x []).2 := by
  obtain ⟨S, key, n, -, -, bt, -⟩ := after_batched ad.2.1
  obtain ⟨tags, e⟩ := begin_eval (D := D) (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (c := 0) ad
  obtain ⟨bd, sn⟩ := sent_nil (D := D) (g := g) (K := K) ad
  rw [show batchAt D g K recs t x [] = _ from e] at sn ⊢
  have lt := (List.getElem?_eq_some_iff.1 fresh).1
  have df := deaf_deal (i := x.i) (⟨S, key, n, bt⟩ : Batched t)
  let pr : Private G := ⟨fun j => if j ∈ G.corrupt then some (lined g K x.i x.rid j) else none, 0, ∅⟩
  have hr : z.1.hears no (firstReply root x.rid) pr = some (.inr (dealSteps t x.i)) := by
    simp only [World.hears, fresh, Option.bind_eq_bind, Option.bind_some]
    obtain ⟨k₀, e₀, e₁⟩ : ∃ k₀, (t.plan.party t x.i).cont = some k₀ ∧ ∀ r l, k₀ r l = dealSteps t x.i := ⟨_, rfl, fun _ _ => rfl⟩
    rw [take_pass (a := freshRun x.i t) (s := {}) (b := {}) e₀ rfl nofun (fun _ m => by simp at m), e₁]
    exact congrArg some (if_neg fun u => u.2 ⟨rt, below⟩)
  have sid : (⟨t, [firstReply root x.rid]⟩ : Transcript G).sid = some (sidOf t root x.rid) := rfl
  obtain ⟨T, w₁, tT, w₁e, tl, others, d₁, d₂⟩ : ∃ T w₁, (∀ a b, Shut (pairOf a b) → let y := base g (.streams (g (.inl (.key x.rid (pairOf a b)))) a b)
        T a b = if a < b then update y .online (g (.inl (.lane x.rid (a, b)))) else y) ∧
      w₁ = { z.1 with tables := w₁.tables } ∧ w₁.tables.lookup (sidOf t root x.rid) = some T ∧
      ((∀ I, I ≠ sidOf t root x.rid → w₁.tables.lookup I = z.1.tables.lookup I) ∧ ∀ I T, z.1.tables.lookup I = some T → w₁.tables.lookup I = some T) ∧
      fixed g (z.1.drawn (fed false u (some (x, 0))) ⟨t, [firstReply root x.rid]⟩ z.2) = .pure (w₁, z.2) ∧
      (w₁, z.2) ∈ (fixed (ora g) (z.1.drawn μ₀ ⟨t, [firstReply root x.rid]⟩ z.2)).support := by
    simp only [World.drawn, sid]
    rcases v : z.1.tables.lookup (sidOf t root x.rid) with _ | T
    · let T : Table G := fun a b =>
        let y := if Shut (pairOf a b) then base g (.streams (g (.inl (.key x.rid (pairOf a b)))) a b) else g (.inl (.streams x.rid a b))
        if a < b then update y .online (g (.inl (.lane x.rid (a, b)))) else y
      refine ⟨T, { z.1 with tables := (sidOf t root x.rid, T) :: z.1.tables }, fun a b c => by simp only [T, if_pos c], rfl, by simp,
        ⟨fun I n => by rw [List.lookup_cons, beq_false_of_ne n], fun I T' c => lookup_new v c⟩, ?_, ?_⟩
      · rw [if_neg (by simp)]
        show fixed g ((_ <$> up _) >>= _) = _
        rw [bind_map_left, fixed_bind, fixed_up_each (v := T) fun a => fixed_up_each fun b => by
          simp only [T, Bool.false_eq_true, false_or]; split_ifs <;> first | rfl | contradiction, PMF.pure_bind]; rfl
      · rw [if_neg (by simp)]
        exact (PMF.mem_support_bind_iff ..).2 ⟨T, PMF.mem_support_uniformOfFintype T, (PMF.mem_support_pure_iff ..).2 rfl⟩
    · exact ⟨T, z.1, tb T v, rfl, v, ⟨fun _ _ => rfl, fun _ _ => id⟩, rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  let a' := heard (freshRun x.i t) (firstReply root x.rid) pr 0
  have ow (w : World G) (c : w.tables = w₁.tables) (b : PrepRun G) (e₁ : b.transcript = a'.transcript) (e₂ : b.own = a'.own) (e₃ : b.party = x.i) :
      w.own b = ⟨lined g K x.i x.rid, 0, 0⟩ := by
    rw [own_eq (I := sidOf t root x.rid) (by rw [e₁]; rfl) (c ▸ tl)]
    simp only [ownWith, e₂, e₃, a', heard, freshRun, List.length_nil, if_true, PartyState.mk.injEq, and_true]
    refine ⟨funext fun j => ?_, ?_⟩
    · by_cases c : j ∈ G.corrupt
      · simp [pr, c]
      · have sh : Shut (pairOf x.i j) := by rcases le_total x.i j with v | v <;> simp [Shut, pairOf, v, hi, c]
        have nc : ¬ (x.i ∈ G.corrupt ∨ j ∈ G.corrupt) := fun v => v.elim hi c
        simp only [pr, c, if_false, ite_self, Option.getD_none, tT _ _ sh, tT _ _ (pair_swap x.i j ▸ sh)]
        unfold lined streams runKey; rw [if_neg c, if_neg nc, Sessions.pair_swap j x.i]
    · unfold Task.receives; split_ifs <;> first | rfl | (funext b j x; simp [pr])
  generalize dealSteps t x.i = q at *
  rcases q with _ | _ | ⟨s, k⟩ | ⟨y, _⟩
  iterate 2 cases sn
  swap; · exact y.elim
  have db : s.body ⟨lined g K x.i x.rid, 0, 0⟩ = s.body ⟨streams g K x.i x.rid, 0, 0⟩ := df.1 ⟨streams g K x.i x.rid, 0, 0⟩ _ (off_lined _ _ _ _)
  have st : fixed (ora g) (w₁.settle μ₀ no a' (.send s k) z.2) = .pure ((.sent (s.body ⟨streams g K x.i x.rid, 0, 0⟩), w₁.flown no a' s k), z.2) := by
    rw [settle_fly, ow w₁ rfl a' rfl rfl rfl, db]; rfl
  obtain ⟨m, d⟩ := reply_move (u := u) (o := (x, 0)) sd fresh hr d₁ d₂ (fun c => by cases c.1) (fun _ => rfl) st
  obtain ⟨gd', -⟩ := plain_of hG gd (by exact rfl) d nofun
  have rs : w₁.runs = z.1.runs := by rw [w₁e]
  refine ⟨_, m, ⟨⟨gd', rfl, by simp [World.flown, rs], leads_step hG _ gd d nofun, fun e n => by
      simp only [World.flown, rs]; exact List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl, ?_, List.Subset.refl _, others.2⟩, rfl⟩, rfl,
    fun T' c => by cases tl.symm.trans c; exact tT, others.1, rfl,
    { a' with wait := some k, log := (s, s.body (w₁.own a')) :: a'.log }, by simp [World.flown, rs, lt], rfl, rfl, ?_, rfl, ow _ rfl _ rfl rfl rfl, ?_⟩
  · simp only [World.flown]; rw [w₁e]; split_ifs
    exacts [List.subset_cons_self _ _, List.Subset.refl _]
  · simp only [ow w₁ rfl a' rfl rfl rfl, db]; rfl
  · show ((some (sidOf t root x.rid)).bind (w₁.tables.lookup ·)).isSome; simp [tl]
/-- The game logs what the tests on a reply ask for: each honest sender of the echo has a tag on this transcript with the listed entry. -/
def Heard' (z : GameState G) (r₁ : Broadcast G) (m : Memory G) (i : Party G) (r : Broadcast G) (h : Bool → Party G → Vals) : Prop :=
  ∀ y ∈ lastOf m 0, let l := if y.2.2.1 then h false else r.list
    (y.2.1 → l i = y.2.2.2.entry i) ∧ ∀ j ∈ y.1.erase i, j ∉ G.corrupt → ∃ b : Message G, tagAt z r₁ m j b ∧ b.entry i = l j
omit sd keep hi in
theorem feed_late {p : Base G} {c r h} (ld : p.load = some c) (mi : Mirror z (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p (batchAt D g K recs t x H).2)
    (s : Sent D g K recs t x H) (q : r.request.1 = []) (hd : Heard' z (firstReply root x.rid) (batchAt D g K recs t x H).2 x.i r h) :
    let y := batchAt D g K recs t x ((r, h) :: H)
    ∃ y' z', rights g (move (.online (.next c r ⟨fun _ => none, h, ∅⟩))) (z, u) = .pure (y', z', u) ∧ Moved none (some c) z z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ ((∃ b, y.1.1 = .sent b) → y' = y.1.1 ∧ Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p y.2) ∧
      (ready y.2 → Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) { p with ready := true, term := (bodyOf y').sum } y.2) ∧
      ∀ b, y.1.1 = .sent b → x.i ∈ echoOf y.2 → tagAt z' (firstReply root x.rid) y.2 x.i b := by
  obtain ⟨a, hb, seat, task, -, late⟩ := s.fine ad
  have w₁ := (s.waits ad).1
  have both {b} (e : (batchAt D g K recs t x H).2.phases 0 = some b) : b.result.join = none ∧ b.transcript.task = t.afterCommit := by
    rcases s.cases ad with v | ⟨l, -, -, c, _, _, v, tr, rs, -⟩
    · cases v.2.1.symm.trans e
    · cases v.symm.trans e
      exact ⟨by rw [rs]; rfl, by rw [tr]; exact (script_late (by simpa using l)).1⟩
  rw [batch_cons (e := (r, h)) q]
  generalize (batchAt D g K recs t x H).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  · simp only [Mirror, h0, hb, ld] at mi; cases mi.1
  simp only [Mirror, h0, ld, spend_none] at mi
  obtain ⟨_, ⟨⟩, a', at', lt, pd, pt⟩ := mi
  obtain ⟨k, ⟨s, bd⟩, w, hh⟩ := w₁ b h0
  obtain ⟨bs, rt, fl⟩ := late b h0
  obtain ⟨own, auth⟩ := hd (s.echo, s.lists, s.spread, bd) (by simp [lastOf, h0, hh])
  obtain ⟨y', z', e, mo, mv, e₁, pl, ln, at₁, le, tg, pu⟩ := late_next (g := g) (u := u) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true)
    (t := a.transcript.task) hG gd at' lt rt fl w hh q (by rw [bs]; exact own) (by
      rw [bs]; intro j mj c; obtain ⟨f, hf, v⟩ := auth j mj c; simp only [tagAt, h0] at hf; exact ⟨_, hf, v⟩)
  rw [later_step hb h0 q, calm, after_eval (ok := fun _ _ _ => true) (tags := 0) (took_pass w hh (by rw [bs]; exact own))]
  obtain ⟨kp, kt⟩ := proceed_keeps (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := a.transcript.task) (heardBy b r) (k r (entries s r h))
  generalize Hop.eval (answers (ora g) (streams g K x.i x.rid) (fun _ _ => 0) fun _ _ _ => true) (proceed a.transcript.task (heardBy b r) (k r (entries s r h))) = y at *
  have nr := (both h0).1
  refine ⟨_, z', mo, mv, e₁, pl, ln, fun hm => ?_, fun rd => ?_, fun mm em mem => ?_⟩
  · obtain ⟨mm, hm⟩ := hm
    obtain ⟨p₁, p₂, p₃⟩ := pu.resolve_right fun ⟨_, _, e, _⟩ => by cases hm.symm.trans e
    refine ⟨p₁, ?_⟩
    simp only [Mirror, update_self, spend_none]
    exact ⟨_, ld, e, at₁, le, by rw [p₂, kp]; exact pd, fun pool mp => by have := p₃ pool mp; rw [nr] at this; cases this⟩
  · simp only [ready, update_self, Option.any_some] at rd
    obtain ⟨pool, hp, -, p₂, p₃⟩ := pu.resolve_left fun ⟨_, _, p₃⟩ => by
      obtain ⟨pool, mp⟩ := Option.isSome_iff_exists.1 rd
      have := p₃ pool mp; rw [nr] at this; cases this
    simp only [Mirror, update_self, spend_none]
    refine ⟨_, ld, e, at₁, le, by rw [p₂, kp]; exact (update_of_ne (by nofun) ..).trans pd, fun pool' mp => ?_⟩
    rw [hp] at mp; cases mp
    rw [kp, kt]
    refine ⟨?_, ?_⟩
    · rw [p₂]; dsimp only; rw [update_self]
      exact (deposit_same _ _ _ (o := a'.own.2) (fun _ _ h => update_of_ne h ..) (update_of_ne (by nofun) ..)).symm
    rw [p₃, (both h0).2, after_signers]; dsimp only; split_ifs <;> rfl
  simp only [echoOf, tagAt, update_self] at mem ⊢
  rcases v : y.2.log.head? with _ | s'
  · rw [v] at mem; cases mem
  · rw [v] at mem; rw [← bs]; exact tg mm em s' v (bs ▸ mem)
/-- A later reply that leads to a message: before the commit point, at it, or in the load. -/
theorem game_feed {p : Base G} {r h} (mi : Mirror z (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p (batchAt D g K recs t x H).2)
    (s : Sent D g K recs t x ((r, h) :: H)) (q : r.request.1 = []) (hd : Heard' z (firstReply root x.rid) (batchAt D g K recs t x H).2 x.i r h)
    (tb : Tabled g z t root x.rid) (known : x.i ∈ t.rounders → u.sown.lookup x = some (seeds g x)) :
    let y := batchAt D g K recs t x ((r, h) :: H); let salt := ((((r, h) :: H).map Prod.fst).getLastD {}).sid
    ∃ z', (match p.load with
      | some c => rights g (move (.online (.next c r ⟨fun _ => none, h, ∅⟩))) (z, u) = .pure (y.1.1, z', u) ∧ Moved none (some c) z z' ∧
          z'.2.runs.length = z.2.runs.length ∧ Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p y.2
      | none => rights g (move (.reply p.no r ⟨fun _ => none, h, ∅⟩) (some (x, salt))) (z, u) = .pure (y.1.1, z', u) ∧ Moved (some p.no) none z z' ∧
          z'.2.runs.length ≤ z.2.runs.length + 1 ∧ ∀ d, Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False)
            { p with load := if z.2.runs.length < z'.2.runs.length then some z.2.runs.length else none, drawn := d } y.2) ∧
      Plain z z' ∧ z'.1.tables = z.1.tables ∧ (x.i ∈ echoOf y.2 → tagAt z' (firstReply root x.rid) y.2 x.i (bodyOf y.1.1)) := by
  intro y salt
  obtain ⟨bd, sn⟩ := id s
  rcases ld : p.load with _ | c
  swap
  · obtain ⟨y', z', m, mv, e₁, pl, ln, mi', -, tg⟩ := feed_late (u := u) hG gd ad ld mi (s.tail ad) q hd
    obtain ⟨e₂, mi₂⟩ := mi' ⟨bd, sn⟩
    rw [e₂] at m
    exact ⟨z', ⟨m, mv, ln, mi₂⟩, pl, by rw [e₁], fun mem => by rw [show y.1.1 = _ from sn]; exact tg bd sn mem⟩
  obtain ⟨a, hb, seat, task, ea, -⟩ := (s.tail ad).fine ad
  have w₂ := ((s.tail ad).waits ad).2
  have ey : y = _ := batch_cons (e := (r, h)) q
  replace sn : y.1.1 = .sent bd := sn
  clear_value y
  generalize (batchAt D g K recs t x H).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  swap; · simp only [Mirror, h0, ld] at mi; obtain ⟨_, ⟨⟩, -⟩ := mi
  simp only [Mirror, h0, hb] at mi
  obtain ⟨-, a', ha, ps, dg, head, wait, own, tab⟩ := mi
  replace ha := Option.mem_def.1 ha
  obtain ⟨k, ⟨s, bm⟩, w, hh⟩ := w₂ h0 a hb
  obtain ⟨rt, len, st, df⟩ := ea h0
  replace df := df k w r (entries s r h)
  obtain ⟨ownT, auth⟩ := hd (s.echo, s.lists, s.spread, bm) (by simp [lastOf, h0, hb, hh])
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have xt : a'.transcript.task = t := by rw [dg]; exact task
  have bat : Batched t := let ⟨S, key, n, _, _, e, _⟩ := after_batched ad.2.1; ⟨S, key, n, e⟩
  have sid : a'.transcript.sid = some (sidOf t root x.rid) := by rw [dg, rooted_sid, task]
  obtain ⟨T, hT⟩ : ∃ T, z.1.tables.lookup (sidOf t root x.rid) = some T := by rw [sid] at tab; exact Option.isSome_iff_exists.1 tab
  let pr : Private G := ⟨fun _ => none, h, ∅⟩
  have len' : a'.transcript.past.length = H.length + 1 := by rw [dg, rooted_length rt, len]
  have tk := take_pass (a := a') (tags := z.1.tags) (apart := fun j => a'.transcript.past.length = 2 ∧ z.1.KeysDiffer a' j) (named := fun _ => none) (r := r) (h := h)
    (wait.trans w) (head.trans hh) (by rw [ps, seat]; exact ownT) (by
      rw [ps, seat, dg]; intro j mj c
      refine ⟨fun ap => ap.2.elim (· (gd.base.unnamed a' (List.mem_of_getElem? ha) (xt ▸ bat) j c)) fun ⟨o, mo, no⟩ => no (gd.base.unnamed o
        (List.mem_of_find?_eq_some mo) (by
          have := (of_decide_eq_true (List.find?_some (p := fun b : PrepRun G => decide (b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = a'.transcript.sid)) mo)).2.2
          rw [sid] at this; rw [Sessions.rid_task this]; exact bat) _ (by rw [ps, seat]; exact hi)), ?_⟩
      obtain ⟨f, hf, v⟩ := auth j mj c; simp only [tagAt, h0, hb] at hf; exact ⟨_, hf, v⟩)
  have hr : z.1.hears p.no r pr = some (.inr (k r (entries s r h))) := by
    simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, pr, tk]
    simp only [len', Nat.succ_ne_zero, false_and, if_false]; rfl
  let X := tookBy x.i (coinsAt g t x H r) a r h
  let X' := heard a' r pr X.own.dither
  have dg' : X'.transcript = rooted (firstReply root x.rid) X.transcript := by
    show (⟨a'.transcript.task, r :: a'.transcript.past⟩ : Transcript G) = rooted _ ⟨a.transcript.task, r :: a.transcript.past⟩
    rw [rooted_cons rt, ← dg]
  have sid' : X'.transcript.sid = some (sidOf t root x.rid) := by rw [dg', rooted_sid]; exact congrArg (fun t => some (sidOf t root x.rid)) task
  have ow (w : World G) (c : w.tables = z.1.tables) (b : PrepRun G) (e₁ : b.transcript = X'.transcript) (e₂ : b.own = X'.own) (e₃ : b.party = a'.party) :
      w.own b = { X.own with streams := lined g K x.i x.rid } := by
    rw [own_eq (e₁ ▸ sid') (c ▸ hT)]
    rw [own_eq sid hT] at own
    have o₁ := congrArg PartyState.streams own; have o₂ := congrArg PartyState.received own
    simp only [ownWith] at o₁ o₂
    simp only [ownWith, e₂, e₃, X', X, heard, tookBy, len', len, Nat.succ_ne_zero, if_false, xt, task, ← o₁, ← o₂]; rfl
  have drawn {M : Type → Type 1} [Monad M] (μ : Mode G (StateT (State G) M)) : z.1.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩ = pure z.1 := by
    rw [World.drawn, show (⟨a'.transcript.task, r :: a'.transcript.past⟩ : Transcript G).sid = _ from sid']; simp only [hT, Option.isSome_some, if_true]
  have go {yy w' s'} (e : fixed (ora g) (z.1.settle μ₀ p.no X' (k r (entries s r h)) z.2) = .pure ((yy, w'), s')) :=
    reply_move (u := u) (o := (x, salt)) sd ha hr (by rw [drawn]; rfl) (by rw [drawn]; exact (PMF.mem_support_pure_iff ..).2 rfl) (v := X.own.dither) (fun c => by
      obtain ⟨c₁, c₂, c₃⟩ := c
      rw [len'] at c₁; rw [ps, seat, xt] at c₂; rw [xt] at c₃
      obtain rfl : H = [] := List.length_eq_zero_iff.1 (by omega)
      refine ⟨known c₂, ?_, ?_⟩
      · simp only [X, tookBy, len, task, c₂, coinsAt, salt]; simp [attempts_pos ad]
      · rw [xt, Task.roundingRow, (mem_filter.1 (ad.1.1 ad.2.2.1)).2]) (fun c => by
      have : ¬ (a.transcript.past.length = 1 ∧ x.i ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0) := by
        rw [Draws, len', ← len, xt, ps, seat, ← task] at c; exact c
      simp only [X, tookBy, if_neg this]; exact (congrArg PartyState.dither own).symm) e
  have off : Off X.own.streams (lined g K x.i x.rid) := by rw [show X.own.streams = _ from st]; exact off_lined _ _ _ _
  obtain ⟨dn, nd⟩ := before_eval (D := D) (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (i := x.i) (l := mine recs x.i)
    (c := coinsAt g t x H r) (tags := 0) hb h0 q (took_pass w hh (by rw [seat]; exact ownT))
  by_cases d : ∃ k', k r (entries s r h) = .done k'
  · obtain ⟨k', d⟩ := d
    obtain ⟨S, key, n, S', n', bt, at'⟩ := after_batched ad.2.1
    have xa : X.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t]; exact (congrArg _ task).trans at'
    rw [ey, calm, dn k' d, commit_eval xa]
    obtain ⟨ps₀, zero, first⟩ : ∃ ps, (ps.lookup (sidOf t root x.rid)).getD 0 = 0 ∧ ∀ w : World G, w.committed = z.1.committed → ∀ a κ s,
        w.firstAt μ₀ (sidOf t root x.rid) a κ s = pure ({ w with committed := ps }, s) := by
      rcases v : z.1.committed.lookup (sidOf t root x.rid) with _ | v'
      · exact ⟨z.1.committed ++ [(sidOf t root x.rid, 0)], by simp [List.lookup_append, v], fun w u _ _ _ => by
          rw [World.firstAt, u, v, if_neg (by simp)]; rfl⟩
      · refine ⟨z.1.committed, ?_, fun w u _ _ _ => by rw [World.firstAt, u, v, if_pos Option.isSome_some, ← u]; rfl⟩
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 v
        rw [v]; exact gd.base.passed (sidOf t root x.rid, v') (by rw [e']; simp)
    let w' : World G := { z.1 with runs := z.1.runs.set p.no { X' with result := some k' }, committed := ps₀ }
    obtain ⟨ua, ra, r4⟩ := rooted_after (r₁ := firstReply root x.rid) (d := X.transcript) rt.cons
    let E := w'.entryAt (sidOf t root x.rid) { X' with result := some k' } k'
    let y₀ := enteredBy x.i (mine recs x.i) X k'
    have Ed : E.transcript = rooted (firstReply root x.rid) X.transcript.afterCommit := by rw [ua, ← dg']; rfl
    obtain ⟨do₁, do₂⟩ := (d ▸ df : Deaf (.done k')) x.i X.own _ off
    let π := padOver x.i t.holders (lined g K x.i x.rid) .online
    have Eo : E.out = k'.out x.i X.own + Pi.single .pad π := by
      have : w'.own { X' with result := some k' } = _ := ow _ rfl _ rfl rfl rfl
      simp only [E, World.entryAt, this, show w'.committed = ps₀ from rfl, zero, Pi.zero_apply, add_zero]
      rw [show X'.party = x.i from ps.trans seat, dg', do₁]
      rw [show (rooted (firstReply root x.rid) X.transcript).task = t from task, show t.padSet x.i = t.holders by rw [bt]; rfl]
    have sh : share (mine recs x.i) (.batch S' key n') x.i = z.2.share (.batch S' key n') x.i := by
      have so := ad.2.2.2
      rw [bt, share_mine] at so; rw [share_mine]
      obtain ⟨kp, rfl⟩ := keep
      have mem : x.i ∈ (Task.batch S key n : Task G).parties := bt ▸ ad.2.2.1
      simp only [share, State.share, if_pos mem, Option.isSome_map, List.find?_isSome] at so
      obtain ⟨e, me, ce⟩ := so
      have kk : kp key = true := (of_decide_eq_true ce).2 ▸ (List.mem_filter.1 (List.mem_filter.1 me).1).2
      simp only [share, State.share, List.find?_filter]
      congr 3; funext e
      by_cases c : e.2.1 = key <;> simp [c, kk]
    let y₀' : OnlineRun G := ⟨x.i, E.transcript, (E.runNo, update E.out .key (y₀.own .key)), [], none, none⟩
    have sm : Same y₀.own y₀'.own.2 := fun o n₁ _ => by
      by_cases c : o = .key
      · subst c; simp only [y₀', update_self]
      · simp only [y₀', y₀, enteredBy, update_of_ne c, Eo, Pi.add_apply, Pi.single_eq_of_ne n₁, add_zero]
    obtain ⟨s', mo, runs, le, -, sto, -, fa, tg, yw, yn, pu⟩ := late_go (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true)
      (t := X.transcript.task) (r₁ := firstReply root x.rid) (c := z.2.runs.length) (a := y₀) (a' := y₀') (s := { z.2 with runs := z.2.runs ++ [y₀'] })
      (p := some <$> openMaskedKey X.transcript.afterCommit.task x.i key (X.transcript.afterCommit.reply 4).word k'.revealed) (by simp)
      ⟨rfl, Ed, sm, rfl, rfl, rfl⟩ rfl ⟨names_map names_loading, numb_loading _ _ _ _ _⟩
    rw [ey, calm, dn k' d, commit_eval xa] at sn
    obtain ⟨p₁, p₂⟩ := pu fun b e => by have := yw.symm.trans sn; rw [e] at this; cases this
    rw [p₁] at mo
    have nr := next_sent (a := y₀) rfl (yw.symm.trans sn)
    rw [← yn] at nr
    obtain ⟨kp, -⟩ := proceed_keeps (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := X.transcript.task) y₀
      (some <$> openMaskedKey X.transcript.afterCommit.task x.i key (X.transcript.afterCommit.reply 4).word k'.revealed)
    generalize (settled y₀' _).2 = e at runs le p₂
    generalize Hop.eval (answers (ora g) (streams g K x.i x.rid) (fun _ _ => 0) fun _ _ _ => true) (proceed X.transcript.task y₀ _) = yy at *
    have mm : fixed (ora g) (z.1.settle μ₀ p.no X' (.done k') z.2) = .pure ((yy.1.1, w'), s') := by
      rw [settle_done, pass_eq (a := { X' with result := some k' }) (h := sid')]
      show fixed _ (World.firstAt μ₀ _ _ _ _ z.2 >>= _) = _
      rw [first _ (by rfl), pure_bind]
      show fixed _ (State.enter realHooks E z.2 >>= _) = _
      have : State.enter realHooks E z.2 = State.settle realHooks z.2.runs.length (some <$> openMaskedKey X.transcript.afterCommit.task x.i key
          (X.transcript.afterCommit.reply 4).word k'.revealed) { z.2 with runs := z.2.runs ++ [y₀'] } := by
        have Et : E.transcript.task = .batch S' key n' := by rw [Ed]; exact xa
        simp only [State.enter, Et, y₀', y₀, enteredBy, xa, sh, update_self, show E.party = x.i from ps.trans seat, pure_bind]
        rw [Ed, r4]; rfl
      rw [this, fixed_bind, mo, PMF.pure_bind]; rfl
    obtain ⟨mv, ds⟩ := go (d ▸ mm)
    obtain ⟨gd', pl⟩ := plain_of hG gd (by exact q) ds nofun
    have runs' : s'.runs = z.2.runs ++ [e] := by rw [runs]; simp
    refine ⟨(w', s'), ⟨mv, ⟨⟨gd', sto, List.length_set, leads_step hG _ gd ds nofun, fun e n => List.getElem?_set_ne fun v => n (by rw [v]),
      fun e l _ => by rw [runs', List.getElem?_append_left l], by simp [runs'], List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩, fa⟩, by simp [runs'], fun dr => ?_⟩,
      pl, rfl, fun mem => ?_⟩
    · simp only [Mirror, update_self, spend_none, runs', List.length_append, List.length_singleton, Nat.lt_succ_self, if_true]
      refine ⟨_, rfl, e, by simp, le, ?_, fun pool mp => by rw [nr] at mp; cases mp⟩
      rw [p₂, kp]
      simp only [y₀']
      rw [update_of_ne (by nofun), Eo, Pi.add_apply, do₂, zero_add, Pi.single_eq_same]; rfl
    · simp only [echoOf, tagAt, update_self] at mem ⊢
      rw [tg, yw, yn]; rw [yn] at mem
      generalize Hop.eval (ora g) (Sessions.asked _) = qq at *
      cases qq
      any_goals (simp [Sessions.next, y₀, enteredBy] at mem; done)
      simp only [Sessions.logged]; rw [if_pos (by exact mem)]; exact .head _
  · obtain ⟨tg, v⟩ := nd fun k' e => d ⟨k', e⟩
    rw [ey, calm, v] at sn ⊢
    generalize k r (entries s r h) = qq at *
    rcases qq with _ | _ | ⟨s₁, k₁⟩ | ⟨yy, _⟩
    iterate 2 cases sn
    swap; · exact yy.elim
    have db := df.1 X.own _ off
    have mm : fixed (ora g) (z.1.settle μ₀ p.no X' (.send s₁ k₁) z.2) = .pure ((.sent (s₁.body X.own), z.1.flown p.no X' s₁ k₁), z.2) := by
      rw [settle_fly, ow z.1 rfl X' rfl rfl rfl, db]; rfl
    obtain ⟨mv, ds⟩ := go mm
    obtain ⟨gd', pl⟩ := plain_of hG gd (by exact q) ds nofun
    refine ⟨(z.1.flown p.no X' s₁ k₁, z.2), ⟨mv, ⟨⟨gd', rfl, List.length_set, leads_step hG _ gd ds nofun, fun e n => List.getElem?_set_ne fun v => n (by rw [v]),
      fun _ _ _ => rfl, le_rfl, ?_, List.Subset.refl _, fun _ _ => id⟩, rfl⟩, Nat.le_succ _, fun dr => ?_⟩, pl, rfl, fun mem => ?_⟩
    · simp only [World.flown]; split_ifs
      exacts [List.subset_cons_self _ _, List.Subset.refl _]
    · simp only [Mirror, h0, lt_irrefl, if_false]
      refine ⟨trivial, { X' with wait := some k₁, log := (s₁, s₁.body (z.1.own X')) :: X'.log }, by simp [World.flown, lt], ps, dg', ?_, rfl, ow _ rfl _ rfl rfl rfl, ?_⟩
      · rw [ow z.1 rfl X' rfl rfl rfl, db]; rfl
      · show (X'.transcript.sid.bind (z.1.tables.lookup ·)).isSome; simp [sid', hT]
    · simp only [echoOf, tagAt, h0] at mem ⊢
      simp only [World.flown, ow z.1 rfl X' rfl rfl rfl, db, show X'.party = x.i from ps.trans seat, dg']
      rw [if_pos (by exact mem)]; exact .head _
/-- The last reply of the load. -/
theorem game_ready {p : Base G} {c r} (ld : p.load = some c) (mi : Mirror z (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p (batchAt D g K recs t x H).2)
    (s : Sent D g K recs t x H) (rd : ready (batchAt D g K recs t x ((r, 0) :: H)).2) (q : r.request.1 = [])
    (hd : Heard' z (firstReply root x.rid) (batchAt D g K recs t x H).2 x.i r 0) : ∃ y z',
    rights g (move (.online (.next c r ⟨fun _ => none, 0, ∅⟩))) (z, u) = .pure (y, z', u) ∧ Moved none (some c) z z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
    z'.2.runs.length = z.2.runs.length ∧ Mirror z' (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False)
      { p with ready := true, term := (bodyOf y).sum } (batchAt D g K recs t x ((r, 0) :: H)).2 := by
  obtain ⟨y, z', m, mv, e₁, pl, ln, -, mi', -⟩ := feed_late (u := u) hG gd ad ld mi s q hd
  exact ⟨_, z', m, mv, e₁, pl, ln, mi' rd⟩
/-- End before the commit point. -/
theorem game_abort {p : Base G} (mi : Mirror z (firstReply root x.rid) t (lined g K x.i x.rid) (fun _ => False) p (batchAt D g K recs t x H).2) (s : Sent D g K recs t x H)
    (early : H.length + 1 < lockAt t) : ∃ d z', rights g (move (.abort p.no)) (z, u) = .pure (.disclosed (lined g K x.i x.rid) d, z', u) ∧
    Moved (some p.no) none z z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  obtain ⟨st₁, st₂, -⟩ := s.stage ad
  have h0 : (batchAt D g K recs t x H).2.phases 0 = none := by simpa using mt st₁.1 (by omega)
  obtain ⟨a, hb, seat, task, ea, -⟩ := s.fine ad
  obtain ⟨k, y, w, hd⟩ := (s.waits ad).2 h0 a hb
  obtain ⟨rt, len, -⟩ := ea h0
  have nc : ¬ y.1.step matches .commit := fun c => (by omega : H.length + 1 ≠ lockAt t) (st₂.1 (by
    simp only [commits, h0, hb, Option.any_some, hd]; cases e : y.1.step <;> simp_all))
  simp only [Mirror, h0, hb] at mi
  obtain ⟨-, a', ha, -, dg, head, wait, own, -⟩ := mi
  have m : fixed (ora g) (Sessions.core (.abort p.no) z) = .pure (.disclosed (lined g K x.i x.rid) a'.own.2,
      { z.1 with runs := z.1.runs.set p.no { a' with wait := none } }, z.2) := by
    rw [core_eq', answer_stop, Option.mem_def.1 ha]
    refine (PMF.pure_map ..).trans (congrArg (fun y => PMF.pure (y, _)) ?_)
    dsimp only
    rw [if_pos ⟨by rw [wait, w]; rfl, by rw [dg]; exact task ▸ attempts_pos ad, by simp [dg, rooted],
      fun v mv => by rw [head, hd] at mv; cases mv; cases e : y.1.step <;> simp_all⟩, own]
  obtain ⟨gd', -⟩ := plain_of hG gd (x := .abort _) trivial (does_of m) nofun
  exact ⟨_, _, rights_same (fun _ _ _ e => by cases e) none m, ⟨⟨gd', rfl, List.length_set, leads_step hG _ gd (does_of m) nofun,
    fun e n => List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl⟩, rfl, rfl⟩
end MoulinHelped.Sealed.OnBytes.Core
