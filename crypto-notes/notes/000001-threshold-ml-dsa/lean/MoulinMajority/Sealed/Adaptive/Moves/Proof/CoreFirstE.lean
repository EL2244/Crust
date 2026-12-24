import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstD
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMore
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open Both
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_at lookup_ne lookup_mem)
variable {w : Both W} {m : ℕ} {g : Fix G} {i : Party G} {o : Origin G}

theorem acts_lifts {f : α → Deeds G β} (l : List α) (b : Books W) {v σ σ'} (h : rights g (l.mapM f) σ = .pure (v, σ')) :
    acts g (l.mapM fun a => (liftM (f a) : Work W β)) b σ = .pure ((v, b), σ') := by
  have (l : List α) : (l.mapM fun a => (liftM (f a) : Work W β)).run b = (·, b) <$> l.mapM f := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, List.mapM_cons, _root_.map_bind]
      show (f a >>= fun y => pure (y, b)) >>= _ = _
      rw [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      rw [pure_bind, _root_.map_bind]
      show (StateT.run (l.mapM fun a => (liftM (f a) : Work W β)) b >>= fun r => (pure (y :: r.1, r.2) : Deeds G _)) = _
      rw [ih, bind_map_left]; rfl
  rw [acts, this]; exact rights_map _ h
theorem root_task (h : w.Inv m) (A : w.s.seen.Apart) {j v H t root} (a : w.At j o v H) (e : w.B.roots.lookup o.x.rid = some (t, root)) : t = o.t := by
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ e
  obtain ⟨n', -, -, u', -⟩ := a.named
  exact (Hashed.rid.inj (A.eq u u')).1
/-- The game holds the shares of a sharing that an honest party stored. -/
theorem shares_held (h : w.Inv m) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) :
    (∀ j ∈ o.t.parties \ G.corrupt, (w.z.2.share o.t j).isSome) ∧ ∀ k ∈ keyIn o.t, k ∈ w.d.stored := by
  obtain ⟨-, hi, ok, -, ⟨κ, hd, -⟩, -⟩ := a
  have all {key} (k : keyIn o.t = some key) (sub : o.t.parties ⊆ G.members key.committee) (j) (mj : j ∈ o.t.parties \ G.corrupt) : ∃ x, (j, key, x) ∈ w.z.2.stored :=
    let ⟨_, mz, _⟩ := heldIn_mem hd hp k; (h.stores.game i hi _ mz).1 j (mem_sdiff.2 ⟨sub (mem_sdiff.1 mj).1, (mem_sdiff.1 mj).2⟩)
  have known {key} (k : keyIn o.t = some key) (sub : o.t.parties ⊆ G.members key.committee) : key ∈ w.d.stored :=
    let ⟨x, u⟩ := all k sub i (mem_sdiff.2 ⟨hp, hi⟩); h.static.tidy.stored ▸ List.mem_map.2 ⟨_, u, rfl⟩
  generalize o.t = t at ok all known
  cases t with
  | keygen => exact ⟨fun _ _ => rfl, nofun⟩
  | batch S key K =>
    refine ⟨fun j mj => ?_, fun k e => by cases e; exact known rfl ok.1⟩
    obtain ⟨x, u⟩ := all rfl ok.1 j mj
    simp only [State.share, (mem_sdiff.1 mj).1, if_true, Option.isSome_map, List.find?_isSome]
    exact ⟨_, u, by simp⟩
  | reshare S key ρ =>
    refine ⟨fun j mj => ?_, fun k e => by cases e; exact known rfl ok.1⟩
    obtain ⟨x, u⟩ := all rfl ok.1 j mj
    simp only [State.share, (mem_sdiff.1 mj).1, if_true, Option.isSome_map, List.find?_isSome]
    exact ⟨_, u, by simp⟩
theorem count_cons {L : List (Dig × Task G × Root G)} {rid t root} (n : L.lookup rid = none) (P : Task G → Prop) :
    {x | ∃ t' r, P t' ∧ ((rid, t, root) :: L).lookup x = some (t', r)}.ncard = {x | ∃ t' r, P t' ∧ L.lookup x = some (t', r)}.ncard + if P t then 1 else 0 := by
  have out : rid ∉ {x | ∃ t' r, P t' ∧ L.lookup x = some (t', r)} := fun ⟨_, _, _, e⟩ => by rw [n] at e; cases e
  split_ifs with c
  · rw [← Set.ncard_insert_of_notMem out]
    refine congrArg _ (Set.ext fun x => ?_)
    by_cases e : x = rid
    · subst e; simp [c]
    · simp only [Set.mem_ofPred_eq, lookup_ne e, Set.mem_insert_iff, e, false_or]
  · refine congrArg _ (Set.ext fun x => ?_)
    by_cases e : x = rid
    · subst e; exact iff_of_false (fun ⟨_, _, u, v⟩ => by rw [lookup_at] at v; cases v; exact c u) out
    · simp only [Set.mem_ofPred_eq, lookup_ne e]
theorem gens_eq (L : List (Dig × Task G × Root G)) : {rid | ∃ ρ root, L.lookup rid = some (.keygen ρ, root)} = {x | ∃ t r, t.cap.1 = 0 ∧ L.lookup x = some (t, r)} :=
  Set.ext fun _ => ⟨fun ⟨_, r, e⟩ => ⟨_, r, rfl, e⟩, fun ⟨t, r, c, e⟩ => by cases t <;> first | exact ⟨_, r, e⟩ | cases c⟩
theorem moves_eq (L : List (Dig × Task G × Root G)) : {rid | ∃ S key ρ root, L.lookup rid = some (.reshare S key ρ, root)} = {x | ∃ t r, t.cap.1 = 2 ∧ L.lookup x = some (t, r)} :=
  Set.ext fun _ => ⟨fun ⟨_, _, _, r, e⟩ => ⟨_, r, rfl, e⟩, fun ⟨t, r, c, e⟩ => by cases t <;> first | exact ⟨_, _, _, r, e⟩ | cases c⟩
/-- The runs of the game under the identifier of o have started. -/
structure Started (w : Both W) (m : ℕ) (o : Origin G) (roots : List (Dig × Task G × Root G)) (d : Dict G) (z : GameState G) (u : Shelf G) (root : Root G) : Prop where
  (rt : roots.lookup o.x.rid = some (o.t, root)) (ext : Extends w.B.roots roots) (other : ∀ rid ≠ o.x.rid, roots.lookup rid = w.B.roots.lookup rid)
  (single : (roots.map (·.1)).Nodup) (runs : ∃ new, z = ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2)) (tidy : Tidy d z) (sids : d.sids = w.d.sids)
  room : z.1.runs.length + min G.n 256 * m ≤ G.maxRuns ∧ leaders z.1 1 + m ≤ G.maxBatches ∧ spent z.2 + 32 * m ≤ G.maxAttempts
  caps : leaders z.1 0 ≤ {rid | ∃ ρ root, roots.lookup rid = some (.keygen ρ, root)}.ncard ∧
    leaders z.1 2 ≤ {rid | ∃ S key ρ root, roots.lookup rid = some (.reshare S key ρ, root)}.ncard
  (sown : u.sown = w.u.sown) (stock : Stocked (narrow w.g) w.s.names w.s.vault.fallen u) (listed : ∀ rid ≠ o.x.rid, u.listed.lookup rid = w.u.listed.lookup rid)
  lists : ∃ S, u.listed.lookup o.x.rid = some S ∧ S ⊆ everyone o.t ∧ everyone o.t \ G.corrupt ⊆ S
  below : ∀ j c, root j = .inl c → c < z.1.runs.length
  fresh : ∀ j ∈ everyone o.t \ G.corrupt, ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (o.x.rid, j) = none → z.1.runs[c]? = some (freshRun j o.t))
  rows : ∀ T, z.1.tables.lookup (sidOf o.t root o.x.rid) = some T → Rows w.g u o.t o.x.rid T
  once : ∀ rid t root j rid' t' root' j' c, roots.lookup rid = some (t, root) → roots.lookup rid' = some (t', root') → root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
theorem started_old (h : w.Inv m) {root} (e : w.B.roots.lookup o.x.rid = some (o.t, root)) : Started w m o w.B.roots w.d w.z w.u root := by
  obtain ⟨-, -, -, a₄, a₅, ⟨T, a₆, a₇⟩, a₈⟩ := h.runs.roots _ _ _ e
  exact ⟨e, .refl _, fun _ _ => rfl, h.runs.single, ⟨[], by rw [List.append_nil]⟩, h.static.tidy, rfl, h.static.room, h.static.caps, rfl, h.static.stock, fun _ _ => rfl, a₈, a₄, a₅,
    fun T' u => by cases a₆.symm.trans u; rw [Rows, h.static.stock.fallen]; exact a₇, h.runs.once⟩
/-- The first process under an identifier lists the parties and starts the runs of the game. -/
theorem started_new (hG : G.Ok) (h : w.Inv (m + 1)) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) (e : w.B.roots.lookup o.x.rid = none) :
    ∃ roots d z u root, Started w m o roots d z u root ∧ ∀ (b : Books W) (c : Proc G), b.roots = w.B.roots → c.rid = o.x.rid → c.t = o.t →
      acts w.g (starting c) b w.σ = .pure ((⟨⟩, { b with roots := roots }), d, z, u, w.used) := by
  have hi := a.2.1
  have rm := h.static.room
  let u : Shelf G := { w.u with listed := (o.x.rid, everyone o.t \ w.u.fallen.toFinset) :: w.u.listed }
  have fa (j) : j ∈ w.u.fallen ↔ j ∈ G.corrupt := h.static.stock.fallen ▸ h.static.fallen j
  obtain ⟨res, new, d, same, td, sids, len, ld, at', all⟩ := game_start (g := w.g) (u := u) (used := w.used) hG h.static.tidy a.2.2.1 (shares_held h a hp).1
    (shares_held h a hp).2 (by rw [Nat.mul_succ] at rm; omega)
  let root : Root G := fun j => (res.lookup j).getD (.inr 0)
  have rt {j c} (u : root j = .inl c) : res.lookup j = some (.inl c) := by
    rcases v : res.lookup j with _ | y <;> simp only [root, v, Option.getD] at u
    · cases u
    · rw [u]
  have split {rid y} (v : ((o.x.rid, o.t, root) :: w.B.roots).lookup rid = some y) : rid = o.x.rid ∧ y = (o.t, root) ∨ rid ≠ o.x.rid ∧ w.B.roots.lookup rid = some y := by
    by_cases c : rid = o.x.rid
    · subst c; rw [lookup_at] at v; cases v; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨c, (lookup_ne c).symm.trans v⟩
  have caps := h.static.caps
  refine ⟨_, d, _, u, root, ⟨lookup_at, .cons fun _ v => (nomatch e.symm.trans v), fun _ c => lookup_ne c,
    List.nodup_cons.2 ⟨fun c => ?_, h.runs.single⟩, ⟨new, rfl⟩, td, sids,
    ⟨by simp only [List.length_append]; rw [Nat.mul_succ] at rm; omega, by have := ld 1; dsimp only at this ⊢; split_ifs at this <;> omega, by have := rm.2.2; dsimp only; omega⟩,
    ?_, rfl, ⟨h.static.stock.1, h.static.stock.2, fun rid p nm l le op => ?_⟩, fun _ c => lookup_ne c,
    ⟨_, lookup_at, sdiff_subset, fun j m => mem_sdiff.2 ⟨(mem_sdiff.1 m).1, fun c => (mem_sdiff.1 m).2 ((fa j).1 (List.mem_toFinset.1 c))⟩⟩,
    fun j c u => (List.getElem?_eq_some_iff.1 (at' j c (rt u)).2).1, fun j mj => ?_, fun T v => ?_, fun rid t₁ r₁ j rid' t₂ r₂ j' c v v' u u' => ?_⟩, fun b c e₁ e₂ e₃ => ?_⟩
  · obtain ⟨y, m, q⟩ := List.mem_map.1 c
    exact bne_iff_ne.1 (List.lookup_eq_none_iff.1 e y m) q.symm
  · rw [gens_eq, moves_eq] at caps ⊢
    rw [count_cons e, count_cons e]
    have l₀ := ld 0; have l₂ := ld 2
    simp only [eq_comm (a := o.t.cap.1)]
    exact ⟨l₀.trans (Nat.add_le_add_right caps.1 _), l₂.trans (Nat.add_le_add_right caps.2 _)⟩
  · by_cases c : rid = o.x.rid
    · subst c
      obtain ⟨S, v, l₁, l₂⟩ := l
      cases (lookup_at (L := w.u.listed)).symm.trans v
      rw [← h.static.stock.fallen] at op
      exact (op.elim (fun x => (mem_sdiff.1 l₁).2 (List.mem_toFinset.2 x)) fun x => (mem_sdiff.1 l₂).2 (List.mem_toFinset.2 x)).elim
    · obtain ⟨S, v, l⟩ := l
      exact h.static.stock.out rid p nm ⟨S, (lookup_ne c).symm.trans v, l⟩ le op
  · obtain ⟨c, u⟩ := all j mj; exact ⟨c, by simp [root, u], fun _ => (at' j c u).2⟩
  · obtain ⟨c, hc⟩ := all i (mem_sdiff.2 ⟨a.2.2.2.1, hi⟩)
    have mi : i ∈ o.t.parties ∪ o.t.receivers := a.2.2.2.1
    exact ((h.static.tidy.tables _ (lookup_mem v) i c (by simp only [sidOf, mi, if_true, root, hc, Option.getD_some])).not_ge (at' _ _ hc).1).elim
  · rcases split v with ⟨rfl, y⟩ | ⟨-, y⟩ <;> rcases split v' with ⟨rfl, y'⟩ | ⟨-, y'⟩
    · cases y; cases y'
      have := (at' _ _ (rt u)).2.symm.trans (at' _ _ (rt u')).2
      exact ⟨rfl, congrArg (·.party) (Option.some.inj this)⟩
    · cases y; exact (((h.runs.roots _ _ _ y').2.2.2.1 _ _ u').not_ge (at' _ _ (rt u)).1).elim
    · cases y'; exact (((h.runs.roots _ _ _ y).2.2.2.1 _ _ u).not_ge (at' _ _ (rt u')).1).elim
    · exact h.runs.once _ _ _ _ _ _ _ _ _ y y' u u'
  · have ls : rights w.g (aid (.list o.x.rid (everyone o.t))) w.σ = .pure (⟨⟩, w.d, w.z, u, w.used) := by
      refine (rights_aid _).trans ?_
      simp only [Aid.under, Aid.serve, h.runs.unlisted _ e]; exact PMF.pure_map ..
    rw [starting, acts_then _ (acts_get ..), if_pos (by rw [e₁, e₂, e]; rfl), e₂, e₃, acts_then _ (acts_lift _ ls), acts_then _ (acts_lifts _ _ same), e₁]; exact acts_set ..
theorem new_batch {v H} (a : w.At i o v H) (bt : isBatch o.t) : o.ring.new = ∅ := a.new.trans (by generalize o.t = t at bt; cases t <;> first | rfl | cases bt)
/-- The run key of two standing parties of a batch is the key under its identifier. -/
theorem rk_key (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (bt : isBatch o.t) {j} (hj : j ∉ G.corrupt) :
    rk w.g w.K i o.ring o.x.rid j = cellAt w.g (.key o.x.rid (pairOf i j)) := by
  rw [rk_eq, new_batch a bt]; exact (h.hidden a.2.1 hj (a.1 ▸ (a.2.2.2.2.2 j).1)).2.2 _ (name_at h A a bt hj)
/-- The streams on which the run of the game deals. -/
def ground (w : Both W) (o : Origin G) : Streams G := if isBatch o.t then streams w.g w.K o else early w.K o.x.i o.x.rid
theorem ground_at (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (j) (hj : j ∉ G.corrupt) : ground w o j = if isBatch o.t then
    (base w.g (.streams (cellAt w.g (.key o.x.rid (pairOf o.x.i j))) (nums none ∅ o.x.i j)), base w.g (.streams (cellAt w.g (.key o.x.rid (pairOf o.x.i j))) (nums none ∅ j o.x.i)))
    else (extraAt w.g (.flow o.x.rid o.x.i j), extraAt w.g (.flow o.x.rid j o.x.i)) := by
  obtain rfl := a.1
  have f := a.2.2.2.2.2 j
  unfold ground; split_ifs with bt
  · rw [streams_batch bt, ← rk_key h A a bt hj]; rfl
  · have f := f.2; rw [if_neg bt] at f
    have n : w.s.toChest.Noted o.x.i j (o.ring j) o.x.rid := by_contra fun n => h.static.shut a.2.1 hj ((if_neg n).mp f.2).2.1
    have mk : Marked w.s.toChest o.x.rid (pairOf o.x.i j) := n.1.imp Option.isSome_of_eq_some fun u => ⟨_, u⟩
    exact Prod.ext (h.static.fits.ref _ _ _ mk) (h.static.fits.ref _ _ _ (pair_comm o.x.i j ▸ mk))
/-- The first process of a party under an identifier gives its run the reply to round 1. -/
theorem inv_replied (hG : G.Ok) {m'} (h : w.Inv m') (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) (ran : Ran w.S.log o.t o.x.rid)
    {roots d₁ z₁ u root} (st : Started w m o roots d₁ z₁ u root) (e : w.B.dealt.lookup (o.x.rid, i) = none) : ∃ dealt base d z used,
      dealt.lookup (o.x.rid, i) = some (dealtAt W w.g w.K o) ∧ (w.richer roots dealt base w.B.said d z u used).Inv m ∧
      ∀ (b : Books W) (c : Proc G), b.roots = roots → b.dealt = w.B.dealt → b.base = w.B.base → c.sown i = o.x →
        acts w.g (firstReply i c fun j => if j ∈ G.corrupt then some (ground w o j) else none) b (d₁, z₁, u, w.used) =
          .pure ((⟨⟩, { b with dealt := dealt, base := base }), d, z, u, used) := by
  obtain rfl := a.1
  have hi := a.2.1
  obtain ⟨n, -, -, nr, -⟩ := a.named
  obtain ⟨no, rn, fr⟩ := st.fresh o.x.i (mem_sdiff.2 ⟨a.mem, hi⟩)
  obtain ⟨new, rfl⟩ := st.runs
  let kr : Bool := ¬ o.t matches .batch ..
  have ek : kr = !isBatch o.t := by simp only [kr]; generalize o.t = t; cases t <;> rfl
  let rounds : Bool := o.x.i ∈ o.t.rounders ∧ o.t.attempts ≠ 0
  have er : rounds ↔ isBatch o.t ∧ o.x.i ∈ o.t.rounders := by
    have ok := a.2.2.1
    simp only [rounds, decide_eq_true_eq]; generalize o.t = t at ok ⊢
    cases t with
    | batch S key K => exact ⟨fun u => ⟨rfl, u.1⟩, fun u => ⟨u.2, Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) ok.2.2.2.1)⟩⟩
    | _ => exact ⟨fun u => (u.2 rfl).elim, fun u => nomatch u.1⟩
  have fa (j) : j ∈ u.fallen ↔ j ∈ G.corrupt := st.stock.fallen ▸ h.static.fallen j
  obtain ⟨y, d, z, mv, ey, moved, td, z₂, sids, tb', tabs, mi⟩ := game_first (W := W) (K := w.K) (u := u) (used := w.used) (rounds := rounds) hG st.tidy
    ⟨a.2.2.1, a.mem, hi⟩ ek rn st.below (fr e) (fun x v => by rw [st.sids, h.runs.sids] at v; cases st.rt.symm.trans (st.ext _ _ v); rfl) st.rows
    (st.lists.imp fun _ v => ⟨v.1, v.2.2⟩) fa (σ := ground w o) rfl (fun j v => ground_at h A a j (mem_sdiff.1 v).2) rfl
  have nb : w.B.base.lookup (o.x.rid, o.x.i) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.runs.dealt _).2 u; rw [e] at this; cases this
  have known {o' v H} (a' : w.At o.x.i o' v H) (k : w.Known o') (e₂ : o'.x.rid = o.x.rid) : False := by
    have := k.1 (by rw [a'.1, (a'.rid A a e₂).1]; exact hp); rw [a'.1, e₂, e] at this; cases this
  have other {rid t' root' j} (u : roots.lookup rid = some (t', root')) {c} (v : root' j = .inl c) (n : (rid, j) ≠ (o.x.rid, o.x.i)) : some c ≠ some no := fun y => by
    cases y; obtain ⟨rfl, rfl⟩ := st.once _ _ _ _ _ _ _ _ _ u st.rt v rn; exact n rfl
  have mir {r₁ sp p k} (mi : Mirror w.z r₁ sp p k) : Mirror ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2) r₁ sp p k := by
    unfold Mirror OnBytes.Core.Mirror at mi ⊢; split at mi
    · obtain ⟨l, a', ha, rest⟩ := mi
      exact ⟨l, a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, rest⟩
    all_goals exact mi
  have rm := st.room
  refine ⟨((o.x.rid, o.x.i), dealtAt W w.g w.K o) :: w.B.dealt, ((o.x.rid, o.x.i), ⟨no, rounds, none, false, none⟩) :: w.B.base, d, z,
    if kr then (o.x.i, o.x.s, o.x.rid) :: w.used else w.used, lookup_at,
    h.more A st.ext (.cons fun _ u => by rw [e] at u; cases u) (.refl _) (st.sown ▸ .refl _) st.stock z₂ moved.tags td
      (by have := moved.len; have := moved.leads 1; rw [z₂]; dsimp only at *; omega) ⟨(moved.leads 0).trans st.caps.1, (moved.leads 2).trans st.caps.2⟩
      (st.sown ▸ h.static.sown) (fun x u => ?_) (fun _ _ _ => .inl) (fun c q eq => ?_) (fun rid j q eq => ?_) (fun c => ?_)
      (fun rid t' root' v => ?_) (fun rid => ?_) st.once (fun rid v => ?_) st.single, fun b c e₁ e₂ e₃ e₅ => ?_⟩
  rotate_right
  · have r : c.rid = o.x.rid := by rw [← e₅]; rfl
    rw [firstReply, acts_then _ (acts_get ..), r, e₁, st.rt, e₂, e]
    simp only [rn]
    rw [show Proc.sown c o.x.i = o.x from e₅]
    refine Eq.trans (acts_then (a := (y, none)) (b' := b) _ (acts_lift _ mv)) ?_
    dsimp only; rw [ey, e₃]; exact acts_set ..
  · split_ifs at u
    exacts [(List.mem_cons.1 u).elim (fun u => .inr ⟨_, n, by rw [u]; exact nr⟩) .inl, .inl u]
  · obtain ⟨_, _, a₁, a₂⟩ := h.runs.based c.1 c.2 q eq
    have ne := other (st.ext _ _ a₁) a₂ fun u => by rw [show c = (o.x.rid, o.x.i) from u, nb] at eq; cases eq
    have ld : ∀ n ∈ q.load, some n ≠ none := nofun
    exact ⟨fun _ _ _ mi => (mir mi).moved moved (fun _ => ne) ld, fun _ _ dl => (mir dl).moved moved (fun _ => ne) ld⟩
  · by_cases c : (rid, j) = (o.x.rid, o.x.i)
    swap; · exact .inl ((lookup_ne c).symm.trans eq)
    cases c; rw [lookup_at] at eq; cases eq
    have sn := sent_nil (W := W) (g := w.g) (K := w.K) a.2.2.1 a.mem
    refine .inr ⟨rfl, o, root, o.x.th, [], st.rt, rn, a, rfl, lookup_at, er, fun _ => ⟨.inl rfl, sn, ?_, fun v' o' H' a' e' ne op _ => ?_, ?_⟩⟩
    · refine Option.not_isSome_iff_eq_none.1 fun u => ?_
      have := ((sn.stage a.2.2.1 a.mem).2.2.2.2.2.2.2.2.2.2.2.2.1 u).2
      unfold writeK at this; split at this <;> cases this
    · obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 (op.resolve_left ne).1
      obtain ⟨o₀, r₀, H₀, b₁, -, b₃, -⟩ := h.records.view _ _ _ hi u
      obtain ⟨rfl, -⟩ := At.same A h.static.seen b₁ a'
      exact (known b₁ b₃ e').elim
    · by_cases bt : isBatch o.t
      · rw [if_neg (not_not.2 bt)]; rw [if_pos bt] at mi
        exact (if_neg Bool.false_ne_true).mpr ⟨fun v₀ o' th' H' c ts msg b n e' => known b.1 (h.known A b.1 b.2.2.2.2.2.2.2 (h.begun_said hi n)) e', mi⟩
      · rw [if_pos bt]; rw [if_neg bt] at mi; exact ⟨rfl, (if_pos rfl).mpr mi⟩
  · by_cases u : c = (o.x.rid, o.x.i)
    · subst u; simp
    · rw [lookup_ne u, lookup_ne u]; exact h.runs.dealt c
  · have fresh {j c} (u₁ : root' j = .inl c) (n : (((o.x.rid, o.x.i), dealtAt W w.g w.K o) :: w.B.dealt).lookup (rid, j) = none) :
        w.B.dealt.lookup (rid, j) = none ∧ z.1.runs[c]? = (w.z.1.runs ++ new)[c]? := by
      have ne : (rid, j) ≠ (o.x.rid, o.x.i) := fun y => by rw [y, lookup_at] at n; cases n
      exact ⟨(lookup_ne ne).symm.trans n, moved.early _ (other v u₁ ne)⟩
    by_cases c : rid = o.x.rid
    · subst c; cases st.rt.symm.trans v
      obtain ⟨T, t₁, t₂⟩ := tb'
      refine ⟨⟨n, nr⟩, a.2.2.1, ran, moved.len ▸ st.below, fun j mj => ?_, ⟨T, t₁, by rw [Rows, st.stock.fallen] at t₂; exact t₂⟩, st.lists⟩
      obtain ⟨c, u₁, u₂⟩ := st.fresh j mj
      exact ⟨c, u₁, fun n => (fresh u₁ n).2.trans (u₂ (fresh u₁ n).1)⟩
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ⟨T, a₆, a₇⟩, S, a₈, a₉⟩ := h.runs.roots _ _ _ ((st.other _ c).symm.trans v)
    refine ⟨a₁, a₂, a₃, fun j c u => (a₄ j c u).trans_le (by rw [moved.len]; simp), fun j mj => ?_, ⟨T, moved.tables _ _ a₆, fun x y ⟨S', l₁, l₂⟩ =>
      a₇ x y ⟨S', (st.listed _ c).symm.trans l₁, l₂⟩⟩, S, (st.listed _ c).trans a₈, a₉⟩
    obtain ⟨c, u₁, u₂⟩ := a₅ j mj
    exact ⟨c, u₁, fun n => (fresh u₁ n).2.trans ((List.getElem?_append_left (a₄ j c u₁)).trans (u₂ (fresh u₁ n).1))⟩
  · rw [sids]
    by_cases c : rid = o.x.rid
    · subst c; rw [lookup_at, st.rt]
    · rw [lookup_ne c, st.sids, h.runs.sids, st.other _ c]
  · have c : rid ≠ o.x.rid := fun c => by rw [c, st.rt] at v; cases v
    rw [st.listed _ c]; exact h.runs.unlisted _ ((st.other _ c).symm.trans v)
/-- The start of the runs and the reply to round 1, each where it is due. -/
theorem inv_dealt (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) (ran : Ran w.S.log o.t o.x.rid) :
    ∃ roots d₁ z₁ u dealt base d z used, u.sown = w.u.sown ∧ dealt.lookup (o.x.rid, i) = some (dealtAt W w.g w.K o) ∧
      (w.richer roots dealt base w.B.said d z u used).Inv m ∧ (roots.lookup o.x.rid).isSome ∧ ∀ (b : Books W) (c : Proc G), b.roots = w.B.roots → b.dealt = w.B.dealt → b.base = w.B.base →
        c.t = o.t → c.sown i = o.x → acts w.g (starting c) b w.σ = .pure ((⟨⟩, { b with roots := roots }), d₁, z₁, u, w.used) ∧
        acts w.g (firstReply i c fun j => if j ∈ G.corrupt then some (ground w o j) else none) { b with roots := roots } (d₁, z₁, u, w.used) =
          .pure ((⟨⟩, { b with roots := roots, dealt := dealt, base := base }), d, z, u, used) := by
  have r {c : Proc G} (e : c.sown i = o.x) : c.rid = o.x.rid := by rw [← e]; rfl
  rcases e : w.B.roots.lookup o.x.rid with _ | ⟨t', root⟩
  · have dl : w.B.dealt.lookup (o.x.rid, i) = none := Option.not_isSome_iff_eq_none.1 fun u => by
      obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 u)
      obtain ⟨_, _, v, -⟩ := h.runs.based _ _ _ eq
      cases e.symm.trans v
    obtain ⟨roots, d₁, z₁, u, root, st, e₁⟩ := started_new hG h a hp e
    obtain ⟨dealt, base, d, z, used, x, I, e₂⟩ := inv_replied hG h A a hp ran st dl
    exact ⟨roots, d₁, z₁, u, dealt, base, d, z, used, st.sown, x, I, Option.isSome_of_eq_some st.rt, fun b c b₁ b₂ b₃ c₁ c₂ => ⟨e₁ b c b₁ (r c₂) c₁, e₂ _ c rfl b₂ b₃ c₂⟩⟩
  cases root_task h A a e
  have h' := h.mono (Nat.le_succ m)
  have no (b : Books W) (c : Proc G) (e₁ : b.roots = w.B.roots) (e₂ : c.rid = o.x.rid) : acts w.g (starting c) b w.σ = .pure ((⟨⟩, { b with roots := w.B.roots }), w.σ) := by
    rw [starting, acts_then _ (acts_get ..), if_neg (by rw [e₁, e₂, e]; simp), ← e₁]; exact acts_pure ..
  rcases dl : w.B.dealt.lookup (o.x.rid, i) with _ | y
  · obtain ⟨dealt, base, d, z, used, x, I, e₂⟩ := inv_replied hG h A a hp ran (started_old h' e) dl
    exact ⟨_, _, _, _, dealt, base, d, z, used, rfl, x, I, Option.isSome_of_eq_some e, fun b c b₁ b₂ b₃ c₁ c₂ => ⟨no b c b₁ (r c₂), e₂ _ c rfl b₂ b₃ c₂⟩⟩
  obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [dl]; rfl))
  obtain ⟨o', root', v, H, -, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ a.2.1 eq
  obtain ⟨et, es⟩ := a₃.rid A a a₄
  refine ⟨_, w.d, w.z, w.u, _, _, w.d, w.z, w.used, rfl, by rw [a₅, dealt_congr et (a₃.1.trans a.1.symm) a₄ fun b => ⟨((es rfl).2.2.2 (et ▸ b)).1, (es rfl).2.2.1⟩], h',
    Option.isSome_of_eq_some e, fun b c b₁ b₂ b₃ c₁ c₂ => ⟨no b c b₁ (r c₂), ?_⟩⟩
  cases b; dsimp only at b₁ b₂ b₃; subst b₁ b₂ b₃
  rw [firstReply, acts_then _ (acts_get ..), r c₂]; simp only [e, dl]; exact acts_pure ..
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
