import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreDeal
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {t : Task G} {x : Sown G}

namespace Both
theorem Inv.root_task (h : w.Inv m) (A : Apart w.s.seen) {j v H t' root} (a : w.At j t x v H) (e : w.B.roots.lookup x.rid = some (t', root)) : t' = t := by
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ e
  obtain ⟨n', -, u', -⟩ := a.2.2.2.named
  exact (Hashed.rid.inj (A.eq u u')).1
/-- The runs under x.rid have started, and party x.i may not have given its run the first reply. -/
structure Rooted (w : Both D) (m : ℕ) (t : Task G) (x : Sown G) (root : Root G) (roots : List (Dig × Task G × Root G)) (z : GameState G) (u : Shelf G) : Prop where
  (rt : roots.lookup x.rid = some (t, root)) (grows : Grows w.B.roots roots) (z₂ : z.2 = w.z.2) (tags : w.z.1.tags ⊆ z.1.tags) (good : Sessions.Good z)
  room : z.1.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads z.1 + m ≤ G.maxBatches ∧ spent z.2 + 32 * m ≤ G.maxAttempts
  (sown : u.sown = w.u.sown) (stock : Stocked w.g w.s.vault.fallen u)
  twin : ∀ p r₁ sp k, Twin w.z r₁ sp p k → Twin z r₁ sp p k
  all : ∀ rid t root, roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
    (∀ j c, root j = .inl c → c < z.1.runs.length) ∧
    (∀ j ∈ t.parties \ G.corrupt, (z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → z.1.runs[c]? = some (freshRun j t))) ∧
    Tabled w.g u z t root rid ∧ Lists u t rid ∧
    (rid ≠ x.rid ∨ (w.B.dealt.lookup (x.rid, x.i)).isSome → (z.1.tables.lookup (sidOf t root rid)).isSome)
  once : ∀ rid t root j rid' t' root' j' c, roots.lookup rid = some (t, root) → roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  (unlisted : ∀ rid, roots.lookup rid = none → u.listed.lookup rid = none) (single : (roots.map (·.1)).Nodup)
  marked : ∀ rid t root, roots.lookup rid = some (t, root) → ∃ i run x y n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.S.log.events
/-- The first process under an identifier lists the run keys and starts the runs of the game. -/
theorem Inv.rooted (hG : G.Ok) (h : w.Inv (m + 1)) (A : Apart w.s.seen) (a : w.At i t x x.th [])
    (mk : ∃ i run y y' n notes, .step i run y (y', some (t, x.rid, n)) notes ∈ w.S.log.events) : ∃ roots z root u, w.Rooted m t x root roots z u ∧
    ∀ (b : Books D) (c : Proc G), b.roots = w.B.roots → c.rid = x.rid → c.t = t →
      acts w.g (dealing i c) b (w.z, w.u) = acts w.g (replying i c) { b with roots := roots } (z, u) := by
  rcases e : w.B.roots.lookup x.rid with _ | ⟨t', root⟩
  swap
  · cases h.root_task A a e
    refine ⟨_, w.z, root, w.u, ⟨e, .refl _, rfl, List.Subset.refl _, h.static.good, (h.mono (Nat.le_succ m)).static.room, rfl, h.static.stock, fun _ _ _ _ => id,
      fun rid t root u => let ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.runs.roots rid t root u; ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun _ => a₈⟩,
      h.runs.once, h.runs.unlisted, h.runs.single, h.runs.marked⟩, fun b c e₁ e₂ _ => ?_⟩
    rw [dealing_eq, acts_then _ (acts_get ..), if_neg (by rw [e₁, e₂, e]; simp), ← e₁]
  obtain ⟨rfl, hi, ad, td⟩ := id a
  have rm := h.static.room
  let u₁ : Shelf G := { w.u with listed := (x.rid, t.parties \ w.u.fallen.toFinset) :: w.u.listed }
  have nl := h.runs.unlisted _ e
  have lst : rights w.g (aid (.list x.rid t.parties)) (w.z, w.u) = .pure ((), w.z, u₁) := by
    show PMF.pure ((), w.z, if (w.u.listed.lookup x.rid).isSome then _ else _) = _
    rw [nl]; rfl
  have ls {rid p} (n : rid ≠ x.rid) : u₁.Listed rid p ↔ w.u.Listed rid p := by
    simp only [Shelf.Listed, u₁, Option.mem_def, lookup_ne n]
  have fl (j) : j ∈ w.u.fallen ↔ j ∈ G.corrupt := h.static.stock.fallen ▸ h.static.fallen j
  obtain ⟨res, new, same, gd, len, ld, at', all⟩ := game_start (g := w.g) (u := u₁) hG h.static.good ad.1 (Admits.batched ad)
    ⟨by rw [Nat.mul_succ] at rm; omega, by omega⟩
  dsimp only at ld
  let root : Root G := fun j => (res.lookup j).getD (.inr 0)
  have rt {j c} (u : root j = .inl c) : res.lookup j = some (.inl c) := by
    rcases v : res.lookup j with _ | y <;> simp only [root, v, Option.getD] at u
    · cases u
    · rw [u]
  have gr : Grows w.B.roots ((x.rid, t, root) :: w.B.roots) := .cons fun _ v => by rw [e] at v; cases v
  have split {rid y} (v : ((x.rid, t, root) :: w.B.roots).lookup rid = some y) : rid = x.rid ∧ y = (t, root) ∨ rid ≠ x.rid ∧ w.B.roots.lookup rid = some y := by
    by_cases c : rid = x.rid
    · subst c; rw [lookup_at] at v; cases v; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨c, (lookup_ne c).symm.trans v⟩
  refine ⟨_, ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2), root, u₁, ⟨lookup_at, gr, rfl, List.Subset.refl _, gd,
    by simp only [List.length_append]; rw [Nat.mul_succ] at rm; omega, rfl, ⟨h.static.stock.1, h.static.stock.2, fun rid q l le o => ?_⟩, fun p r₁ sp k mi => ?_,
    fun rid t' root' v => ?_, fun rid t₁ r₁ j rid' t₂ r₂ j' c v v' u u' => ?_, fun rid v => ?_, ?_, fun rid t' root' v => ?_⟩, fun b c e₁ e₂ e₃ => ?_⟩
  · by_cases c : rid = x.rid
    swap; · exact h.static.stock.out rid q ((ls c).1 l) le o
    subst c
    obtain ⟨S, eS, l₁, l₂⟩ := l
    cases (lookup_at (L := w.u.listed)).symm.trans eS
    rw [← h.static.stock.fallen] at o
    exact (o.elim (fun v => (mem_sdiff.1 l₁).2 (List.mem_toFinset.2 v)) fun v => (mem_sdiff.1 l₂).2 (List.mem_toFinset.2 v)).elim
  · refine ⟨?_, fun s a ha => let ⟨a', ha', rest⟩ := mi.2 s a ha; ⟨a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha').1).trans ha', rest⟩⟩
    replace mi := mi.1
    unfold Mirror at mi ⊢; split at mi
    · obtain ⟨l, a', ha, rest⟩ := mi
      exact ⟨l, a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, rest⟩
    all_goals exact mi
  · rcases split v with ⟨rfl, u⟩ | ⟨n, u⟩
    · cases u
      obtain ⟨n, -, nr, -⟩ := td.named
      obtain ⟨c, hc⟩ := all x.i (mem_sdiff.2 ⟨ad.2.2.1, hi⟩) (share_kept h.static.keep ad)
      refine ⟨⟨n, nr⟩, ad.1, Admits.batched ad, fun j c u => (List.getElem?_eq_some_iff.1 (at' j c (rt u)).2).1, fun j mj sh => ?_, fun T u => ?_,
        ⟨_, lookup_at, sdiff_subset, fun j mj => mem_sdiff.2 ⟨(mem_sdiff.1 mj).1, fun v => (mem_sdiff.1 mj).2 ((fl j).1 (List.mem_toFinset.1 v))⟩⟩, fun v => ?_⟩
      · obtain ⟨c, u⟩ := all j mj sh; exact ⟨c, by simp [root, u], fun _ => (at' j c u).2⟩
      · exact ((h.static.good.base.tables _ (lookup_mem u) x.i c (by simp [sidOf, ad.2.2.1, root, hc])).not_ge (at' _ _ hc).1).elim
      · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (v.resolve_left fun n => n rfl))
        obtain ⟨_, _, r, -⟩ := h.runs.based _ _ _ eq
        cases e.symm.trans r
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, ⟨S, a₇⟩, a₈⟩ := h.runs.roots _ _ _ u
    refine ⟨a₁, a₂, a₃, fun j c u => (a₄ j c u).trans_le (by simp), fun j mj sh => ?_, fun T v a b l => a₆ T v a b ((ls n).1 l),
      ⟨S, (lookup_ne n).trans a₇.1, a₇.2⟩, fun _ => a₈⟩
    obtain ⟨c, u₁, u₂⟩ := a₅ j mj sh
    exact ⟨c, u₁, fun n => (List.getElem?_append_left (a₄ j c u₁)).trans (u₂ n)⟩
  · rcases split v with ⟨rfl, y⟩ | ⟨-, y⟩ <;> rcases split v' with ⟨rfl, y'⟩ | ⟨-, y'⟩
    · cases y; cases y'
      have := (at' _ _ (rt u)).2.symm.trans (at' _ _ (rt u')).2
      exact ⟨rfl, congrArg (·.party) (Option.some.inj this)⟩
    · cases y; exact (((h.runs.roots _ _ _ y').2.2.2.1 _ _ u').not_ge (at' _ _ (rt u)).1).elim
    · cases y'; exact (((h.runs.roots _ _ _ y).2.2.2.1 _ _ u).not_ge (at' _ _ (rt u')).1).elim
    · exact h.runs.once _ _ _ _ _ _ _ _ _ y y' u u'
  · have n : rid ≠ x.rid := fun c => by rw [c, lookup_at] at v; cases v
    exact (lookup_ne n).trans (h.runs.unlisted rid ((lookup_ne n).symm.trans v))
  · refine List.nodup_cons.2 ⟨fun u => ?_, h.runs.single⟩
    obtain ⟨y, my, ey⟩ := List.mem_map.1 u
    have : (w.B.roots.lookup x.rid).isSome := List.lookup_isSome_iff.2 ⟨y, my, by simpa using ey.symm⟩
    rw [e] at this; cases this
  · rcases split v with ⟨rfl, u⟩ | ⟨-, u⟩
    · cases u; exact mk
    · exact h.runs.marked _ _ _ u
  · rw [dealing_eq, acts_then _ (acts_get ..), if_pos (by rw [e₁, e₂, e]; rfl), e₃, e₂, acts_then _ (acts_lift _ lst), acts_then _ (acts_lifts _ _ same),
      acts_then _ (acts_modify ..), e₁]
/-- The first process of a party under an identifier gives its run the reply to round 1. -/
theorem Inv.replied (hG : G.Ok) (sd : Sound w.g) {m₀} (h : w.Inv m₀) (A : Apart w.s.seen) (a : w.At i t x x.th []) {root roots z₀ u₀} (R : w.Rooted m t x root roots z₀ u₀) :
    ∃ dealt base z, dealt.lookup (x.rid, i) = some (w.msg t x []) ∧ (w.richer roots dealt base w.B.said z u₀).Inv m ∧
      ∀ (b : Books D) (c : Proc G), b.roots = roots → b.dealt = w.B.dealt → b.base = w.B.base → c.sown i = x →
        acts w.g (replying i c) b (z₀, u₀) = acts w.g (binding i c b) { b with dealt := dealt, base := base } (z, u₀) := by
  obtain ⟨rfl, hi, ad, td⟩ := id a
  have rt := R.rt
  have sw : Grows w.u.sown u₀.sown := R.sown ▸ .refl _
  have sown : ∀ y ∈ u₀.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th [] := R.sown ▸ h.static.sown
  rcases e : w.B.dealt.lookup (x.rid, x.i) with _ | y
  swap
  · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [e]; rfl))
    obtain ⟨t', root', x', v, H, a₁, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ hi eq
    cases rt.symm.trans (R.grows _ _ a₁)
    refine ⟨_, _, z₀, by rw [a₅, msg, msg, msgAt, msgAt, batch_nil ad a₃.1 a₄], h.more A R.grows (.refl _) (.refl _) sw R.stock R.z₂ R.tags R.good R.room sown
      (fun _ _ _ => .inl) (fun _ p r₁ sp k _ => R.twin p r₁ sp k) (fun _ _ _ => .inl) h.runs.dealt (fun rid t root u => ?_) R.once R.unlisted R.single R.marked,
      fun b c e₁ e₂ e₃ e₅ => ?_⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := R.all rid t root u
      exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈ (.inr (by rw [e]; rfl))⟩
    have r : c.rid = x.rid := by rw [← e₅]; rfl
    cases b; dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    rw [replying, acts_then _ (acts_get ..), r]; simp only [rt, e, Option.getD_some]
  obtain ⟨-, -, -, below, fr, tb, ls, -⟩ := R.all _ _ _ rt
  have keep : ∃ keep : KeyInfo → Bool, w.S.recs = z₀.2.stored.filter (keep ·.2.1) := R.z₂ ▸ h.static.keep
  obtain ⟨no, rn, fr⟩ := fr x.i (mem_sdiff.2 ⟨ad.2.2.1, hi⟩) (share_kept keep ad)
  obtain ⟨z, mv, moved, z₂, tb', tabs, mi⟩ := game_first (D := D) (K := w.K) (u := u₀) (rounds := x.i ∈ t.rounders ∧ t.attempts ≠ 0) hG sd R.good keep ad hi rn below (fr e) tb ls
  have nb : w.B.base.lookup (x.rid, x.i) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.runs.dealt _).2 u; rw [e] at this; cases this
  have known {t' x'} (k : w.Known t' x') (e₁ : x'.i = x.i) (e₂ : x'.rid = x.rid) : False := by have := k.1; rw [e₁, e₂, e] at this; cases this
  have other {rid t' root' j} (u : roots.lookup rid = some (t', root')) {c} (v : root' j = .inl c) (n : (rid, j) ≠ (x.rid, x.i)) : some c ≠ some no := fun y => by
    cases y; obtain ⟨rfl, rfl⟩ := R.once _ _ _ _ _ _ _ _ _ u rt v rn; exact n rfl
  have rm := R.room
  refine ⟨((x.rid, x.i), w.msg t x []) :: w.B.dealt, ((x.rid, x.i), ⟨no, x.i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: w.B.base, z, lookup_at,
    h.more A R.grows (.cons fun _ u => by rw [e] at u; cases u) (.refl _) sw R.stock (z₂.trans R.z₂) (List.Subset.trans R.tags moved.tags) moved.good
      (by have := moved.len; have := moved.leads; rw [z₂]; omega) sown (fun _ _ _ => .inl) (fun c q r₁ sp k eq mi => ?_) (fun rid j q eq => ?_) (fun c => ?_)
      (fun rid t' root' u => ?_) R.once R.unlisted R.single R.marked, fun b c e₁ e₂ e₃ e₅ => ?_⟩
  · obtain ⟨_, _, a₁, a₂⟩ := h.runs.based c.1 c.2 q eq
    exact (R.twin _ _ _ _ mi).moved moved (other (R.grows _ _ a₁) a₂ fun u => by rw [show c = (x.rid, x.i) from u, nb] at eq; cases eq) nofun
  · by_cases c : (rid, j) = (x.rid, x.i)
    swap; · exact .inl ((lookup_ne c).symm.trans eq)
    cases c; rw [lookup_at] at eq; cases eq
    refine .inr ⟨rfl, t, root, x, x.th, [], rt, rn, a, rfl, lookup_at, fun _ => ⟨.inl rfl, sent_nil ad, fun v' t' x' H' a' e' ne mj wh => ?_,
      fun v₀ t' x' th' H' c ts msg b n e' => known (h.known A b.1 b.2.2.2.2.2.2 (h.begun_said hi n)) b.1.1 e', mi.twin rfl⟩⟩
    obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 (wh x.i (mem_sdiff.2 ⟨mj, hi⟩))
    obtain ⟨t₀, x₀, r₀, H₀, b₁, -, b₃, -⟩ := h.records.view _ _ _ hi u
    obtain ⟨-, rfl, -⟩ := At.same A b₁ a'
    exact (known b₃ b₁.1 e').elim
  · by_cases u : c = (x.rid, x.i)
    · subst u; simp
    · rw [lookup_ne u, lookup_ne u]; exact h.runs.dealt c
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := R.all _ _ _ u
    refine ⟨a₁, a₂, a₃, moved.len ▸ a₄, fun j mj sh => ?_, ?_⟩
    · obtain ⟨c, u₁, u₂⟩ := a₅ j mj (z₂ ▸ sh)
      refine ⟨c, u₁, fun n => ?_⟩
      have ne : (rid, j) ≠ (x.rid, x.i) := fun y => by rw [y, lookup_at] at n; cases n
      rw [lookup_ne ne] at n
      exact (moved.early _ (other u u₁ ne)).trans (u₂ n)
    · by_cases c : rid = x.rid
      · subst c; cases rt.symm.trans u; exact ⟨tb'.1, a₇, tb'.2⟩
      · have e' := tabs (sidOf t' root' rid) fun y => c (congrArg (·.2.2) y)
        exact ⟨fun T v => a₆ T (by rwa [Option.mem_def, e'] at v), a₇, e' ▸ a₈ (.inl c)⟩
  · have r : c.rid = x.rid := by rw [← e₅]; rfl
    rw [replying, acts_then _ (acts_get ..), r, e₁, rt, e₂, e]
    simp only [Option.getD_some, rn, e₅]
    refine (acts_then _ (acts_lift _ (rights_each (v := fun j => if j ∈ G.corrupt then some (streams w.g w.K x.i x.rid j) else none) fun j => ?_))).trans
      ((acts_then _ (acts_lift _ mv)).trans ((acts_then _ (acts_modify ..)).trans (by rw [e₂, e₃, ← e₁]; rfl)))
    split_ifs with u
    · exact (rights_then _ (rights_openKey (K := w.K) hi h.static.fallen R.stock u)).trans ((rights_then _ (rights_ask ..)).trans (rights_then _ (rights_ask ..)))
    · rfl
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
