import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStopFrame
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMark
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStopRun
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (places_round lockAt)
variable {g : Fix G} {K : Lens G} {o : Origin G} {x x₀ : Sown G} {i : Party G} {d : Dict G} {z : GameState G} {u : Shelf G} {used : Used G} {b : Books W} {rid : Dig}

theorem stop_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (d, z, u, used) =
    .pure (y c, d, z, { u with released := (x.i, x.rid, c) :: u.released }, used) := by
  refine (rights_aid _).trans ?_
  show PMF.map _ (fixed g (up ((Aid.showSeed x c).serve u))) = _
  simp only [Aid.serve, h]; exact PMF.pure_map ..
theorem stop_add {y y₀} (h : u.sown.lookup x = some y) (h₀ : u.sown.lookup x₀ = some y₀) (e : (x.i, x.rid) = (x₀.i, x₀.rid)) (c) :
    rights g (aid (.addSeeds x x₀ c)) (d, z, u, used) = .pure (fun n => y c n ^^^ y₀ c n, d, z, u, used) := by
  refine (rights_aid _).trans ?_
  show PMF.map _ (fixed g (up ((Aid.addSeeds x x₀ c).serve u))) = _
  simp only [Aid.serve, h, h₀, if_pos e]; exact PMF.pure_map ..
theorem under_chest {b' : Books W} (e : b'.chest = b.chest) (i j o R x) : b'.under i j o R x = b.under i j o R x := by
  unfold Books.under Chest.under Books.ask; rw [e]; cases x <;> rfl
theorem runKey_seen (κ : Ring G) (j : Party G) : OnBytes.Core.runKey (seenBy g K i κ) noKeys i j rid = K.tag i j (κ j) κ.new (.run rid (pairOf i j)) := by
  have : (if (pairOf i j).1 = i then (pairOf i j).2 else (pairOf i j).1) = j := by
    unfold pairOf; rcases le_total i j with u | u
    · simp [min_eq_left u, max_eq_right u]
    · simp only [min_eq_right u, max_eq_left u]; split_ifs with e <;> simp [*]
  simp only [OnBytes.Core.runKey, seenBy, this]
/-- The books with the chest c and the shelf u serve the run keys of party i under the names κ, for the batch t under rid. -/
structure Keyring (W : Gear G) (g : Fix G) (K : Lens G) (c : Chest G) (u : Shelf G) (i : Party G) (κ : Ring G) (t : Task G) (rid : Dig) : Prop where
  (stock : Stocked (narrow g) c.names u.fallen u) (lists : ∃ S, u.listed.lookup rid = some S ∧ t.parties \ G.corrupt ⊆ S)
  opened : ∀ j ∈ G.corrupt, ∀ (b : Books W) u' d z used, b.chest = c → Stocked (narrow g) c.names u.fallen u' →
    rights g (b.under i j (κ j) κ.new (.run rid (pairOf i j))) (d, z, u', used) = .pure (K.tag i j (κ j) κ.new (.run rid (pairOf i j)), d, z, u', used)
  shut : ∀ j ∈ t.parties, j ∉ G.corrupt → K.tag i j (κ j) κ.new (.run rid (pairOf i j)) = cellAt g (.key rid (pairOf i j))
theorem Keyring.grown {c κ t u'} (h : Keyring W g K c u i κ t rid) (e : OnBytes.Core.Grown (narrow g) u u') : Keyring W g K c u' i κ t rid :=
  ⟨e.fallen ▸ h.stock.grown e, e.listed ▸ h.lists, e.fallen ▸ h.opened, h.shut⟩
theorem stop_runKey {κ t} (st : Keyring W g K b.chest u i κ t rid) (hi : i ∉ G.corrupt) (mi : i ∈ t.parties) (f : (b.failed.lookup (rid, i)).isSome) {j}
    (mj : j ∈ t.parties) : ∃ u', (u'.sown = u.sown ∧ OnBytes.Core.Grown (narrow g) u u') ∧
    rights g (b.runKey i κ j rid) (d, z, u, used) = .pure (OnBytes.Core.runKey (seenBy g K i κ) noKeys i j rid, d, z, u', used) := by
  rw [runKey_seen]; unfold Books.runKey
  by_cases c : j ∈ G.corrupt
  · rw [if_pos (.inr c)]; exact ⟨u, ⟨rfl, .refl u⟩, st.opened j c b u d z used rfl st.stock⟩
  rw [if_neg (not_or.2 ⟨hi, c⟩), if_pos f, st.shut j mj c]
  obtain ⟨S, e, sub⟩ := st.lists
  have ls : u.Listed rid (pairOf i j) := ⟨S, e, (OnBytes.Core.pair_mem (P := (· ∈ S))).2 ⟨sub (mem_sdiff.2 ⟨mi, hi⟩), sub (mem_sdiff.2 ⟨mj, c⟩)⟩⟩
  refine ⟨{ u with keys := u.keys ++ [(rid, pairOf i j, cellAt g (.key rid (pairOf i j)))] }, ⟨rfl, rfl, rfl, List.subset_append_left .., fun y m =>
    (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]; rfl⟩, (rights_aid _).trans ?_⟩
  show PMF.map _ (fixed g (up ((Aid.showKey rid (pairOf i j)).serve u))) = _
  simp only [Aid.serve, if_pos ls]; exact PMF.pure_map ..
theorem Both.At.plain {w : Both W} {j o v H} (a : w.At j o v H) (b : isBatch o.t) : o.ring.new = ∅ := by
  rw [a.new]; generalize o.t = t at b; cases t <;> first | rfl | cases b
/-- Calls that show names on the shelf. -/
theorem acts_shelf {f : α → Deeds G β} {v : α → β} (b : Books W) (l : List α) (u₀ : Shelf G)
    (h : ∀ a ∈ l, ∀ u : Shelf G, u.sown = u₀.sown ∧ OnBytes.Core.Grown (narrow g) u₀ u → ∃ u', (u'.sown = u.sown ∧ OnBytes.Core.Grown (narrow g) u u') ∧
      rights g (f a) (d, z, u, used) = .pure (v a, d, z, u', used)) (u : Shelf G) (e : u.sown = u₀.sown ∧ OnBytes.Core.Grown (narrow g) u₀ u) :
    ∃ u', (u'.sown = u₀.sown ∧ OnBytes.Core.Grown (narrow g) u₀ u') ∧
      acts g (l.mapM fun a => (liftM (f a) : Work W β)) b (d, z, u, used) = .pure ((l.map v, b), d, z, u', used) := by
  induction l generalizing u with
  | nil => exact ⟨u, e, acts_pure ..⟩
  | cons a l ih =>
    obtain ⟨u₁, e₁, r₁⟩ := h a (.head _) u e
    obtain ⟨u₂, e₂, r₂⟩ := ih (fun c m => h c (.tail _ m)) u₁ ⟨e₁.1.trans e.1, e.2.trans e₁.2⟩
    rw [List.mapM_cons]
    exact ⟨u₂, e₂, (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ r₂).trans (acts_pure ..))⟩
/-- The disclosure of a seat. -/
def shownOf (g : Fix G) (K : Lens G) (j : Party G) (a : Seat G) : Bytes := disclosed g K ⟨a.proc.t, a.proc.sown j, a.ring, 0, fun _ => true, []⟩
theorem shownOf_eq {j a} (h : Both.Follows j o a) : shownOf g K j a = disclosed g K o := by
  obtain ⟨e₁, e₂, e₃⟩ := h
  simp only [shownOf, disclosed, e₁, e₂, e₃]
theorem acts_shownBy {a : Seat G} (st : Keyring W g K b.chest u i a.ring a.proc.t a.proc.rid) (hi : i ∉ G.corrupt) (mi : i ∈ a.proc.t.parties)
    (f : (b.failed.lookup (a.proc.rid, i)).isSome) (known : i ∈ a.proc.t.rounders → u.sown.lookup (a.proc.sown i) = some (seeds g (a.proc.sown i))) :
    ∃ u', (u'.sown = u.sown ∧ OnBytes.Core.Grown (narrow g) u u') ∧ acts g (shownBy i a) b (d, z, u, used) = .pure ((shownOf g K i a, b), d, z, u', used) := by
  obtain ⟨u₁, e₁, r₁⟩ := acts_shelf (g := g) (d := d) (z := z) (used := used) (v := seeds g (a.proc.sown i)) b (places a.proc.t i) u
    (f := fun c => if (b.failed.lookup (a.proc.rid, i)).isSome then aid (.showSeed (a.proc.sown i) c) else pure 0)
    (fun c m u' e => ⟨{ u' with released := (i, a.proc.rid, c) :: u'.released }, ⟨rfl, rfl, rfl, List.Subset.refl _, fun _ => .inl⟩, by
      rw [if_pos f]; exact stop_show (e.1 ▸ known (places_round m)) c⟩) u ⟨rfl, .refl u⟩
  obtain ⟨u₂, e₂, r₂⟩ := acts_shelf (g := g) (d := d) (z := z) (used := used) (v := fun j => OnBytes.Core.runKey (seenBy g K i a.ring) noKeys i j a.proc.rid) b
    (partners a.proc.t i) u (f := fun j => b.runKey i a.ring j a.proc.rid)
    (fun j m u' e => stop_runKey (g := g) (d := d) (z := z) (used := used) (st.grown e.2) hi mi f (OnBytes.Core.partners_sub m)) u₁ e₁
  exact ⟨u₂, e₂, (acts_then _ (acts_get ..)).trans ((acts_then _ r₁).trans ((acts_then _ r₂).trans (acts_pure ..)))⟩

/-! ## The two loops -/
theorem acts_ending (hG : G.Ok) (td : Tidy d z) {root H p} (st : Seated o) (bt : isBatch o.t)
    (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2) (s : Sent W g K o H) (early : H.length + 1 < lockAt o.t) :
    ∃ κ z', (∀ b : Books W, b.base.lookup (o.x.rid, o.x.i) = some p →
      acts g (ending o.x.rid o.x.i) b (d, z, u, used) = .pure ((⟨⟩, { b with failed := ((o.x.rid, o.x.i), κ) :: b.failed }), d, z', u, used)) ∧
      (∀ k ∈ o.t.parties, κ k = streams g K o k) ∧ Moved (some p.no) none z z' ∧ Tidy d z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  obtain ⟨κ, dith, z', r, tr, mv⟩ := game_abort (u := u) (used := used) hG td st bt mi s early
  refine ⟨κ, z', fun b e => ?_, tr, mv⟩
  unfold ending
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [e]
  refine (acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_lift (a := fun _ => ()) _ (rights_each fun k => ?_))).trans ?_)
  · split
    · exact rights_pure ..
    · exact (rights_then (a := ()) _ ((rights_aid _).trans (PMF.pure_map ..))).trans ((rights_aid _).trans (PMF.pure_map ..))
  refine (acts_then (σ' := (d, z', u, used)) _ (acts_lift (a := fun _ => ()) _ ?_)).trans (acts_modify ..)
  cases p.drawn.filter fun _ => p.rounds
  · exact rights_pure ..
  · exact rights_each fun k => (rights_aid _).trans (PMF.pure_map ..)
/-- The runs that the list L names end in turn. -/
theorem acts_endings (hG : G.Ok) {ι : Type} (L : List ι) (key : ι → Dig × Party G) (no : ι → ℕ) (P : ι → Streams G → Prop) (nd : (L.map key).Nodup)
    (inj : ∀ a ∈ L, ∀ c ∈ L, no a = no c → key a = key c) (td : Tidy d z) (bs : List ((Dig × Party G) × Base G)) (old : List ((Dig × Party G) × Streams G))
    (h : ∀ a ∈ L, ∃ o H p root, (o.x.rid, o.x.i) = key a ∧ Seated o ∧ isBatch o.t ∧ bs.lookup (key a) = some p ∧ p.no = no a ∧
      Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2 ∧ Sent W g K o H ∧ H.length + 1 < lockAt o.t ∧
      ∀ κ, (∀ k ∈ o.t.parties, κ k = streams g K o k) → P a κ) :
    ∃ E fd, (∀ b : Books W, b.base = bs → b.failed = old →
      acts g (forIn L PUnit.unit fun a _ => do ending (key a).1 (key a).2; pure (ForInStep.yield PUnit.unit)) b (d, z, u, used) =
        .pure ((⟨⟩, { b with failed := fd }), d, (E, z.2), u, used)) ∧
      Tidy d (E, z.2) ∧ E.runs.length = z.1.runs.length ∧ (∀ k, leaders E k ≤ leaders z.1 k) ∧ z.1.tags ⊆ E.tags ∧ E.tables = z.1.tables ∧
      (∀ e, E.runs[e]? = z.1.runs[e]? ∨ ∃ a ∈ L, no a = e) ∧ (∀ c, (∀ a ∈ L, key a ≠ c) → fd.lookup c = old.lookup c) ∧
      ∀ a ∈ L, ∃ κ, fd.lookup (key a) = some κ ∧ P a κ := by
  induction L generalizing z old with
  | nil => exact ⟨z.1, old, fun b _ e => e ▸ acts_pure .., td, rfl, fun _ => le_rfl, List.Subset.refl _, rfl, fun _ => .inl rfl, fun _ _ => rfl, nofun⟩
  | cons a L ih =>
    obtain ⟨o, H, p, root, ek, st, bt, e, n, mi, s, early, pa⟩ := h a (.head _)
    obtain ⟨κ, ⟨W₁, Z₁⟩, r₁, tr, mv, td₁, rfl, tb⟩ := acts_ending (u := u) (used := used) hG td st bt mi s early
    obtain ⟨na, nd⟩ := List.nodup_cons.1 (List.map_cons ▸ nd)
    have off {c} (m : c ∈ L) : key c ≠ key a := fun v => na (v ▸ List.mem_map_of_mem m)
    obtain ⟨E, fd, r, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := ih (z := (W₁, z.2)) nd (fun j m k m' => inj j (.tail _ m) k (.tail _ m')) td₁
      ((key a, κ) :: old) fun k m => by
        obtain ⟨o', H', p', root', e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h k (.tail _ m)
        exact ⟨o', H', p', root', e₁, e₂, e₃, e₄, e₅, e₆.moved mv (fun _ c =>
          off m (inj k (.tail _ m) _ (.head _) (e₅.symm.trans ((Option.some.inj c).trans n)))) nofun, e₇⟩
    refine ⟨E, fd, fun b eb ef => ?_, q₁, q₂.trans mv.len, fun k => (q₃ k).trans (mv.leads k), List.Subset.trans mv.tags q₄, q₅.trans tb, fun e => ?_,
      fun c v => ?_, fun c m => ?_⟩
    · rw [List.forIn_cons, ← ek]
      exact (acts_then (a := ForInStep.yield PUnit.unit) _ ((acts_then _ (r₁ b (by rw [eb, ek, e]))).trans (acts_pure ..))).trans
        (r { b with failed := ((o.x.rid, o.x.i), κ) :: b.failed } eb (by rw [ek, ef]))
    · rcases q₆ e with v | ⟨k, m, v⟩
      · by_cases c : e = p.no
        exacts [.inr ⟨_, .head _, n.symm.trans c.symm⟩, .inl (v.trans (mv.early e fun v => c (Option.some.inj v)))]
      · exact .inr ⟨k, .tail _ m, v⟩
    · exact (q₇ c fun k m => v k (.tail _ m)).trans (OnBytes.Core.lookup_ne (v a (.head _)).symm)
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨κ, (q₇ _ fun k m => off m).trans OnBytes.Core.lookup_at, pa κ tr⟩
      · exact q₈ c m
theorem acts_openings (S : Finset (Party G)) (L : List (Party G)) (f : Party G → Seat G) (shown : Shows g b K)
    (h : ∀ j ∈ L, Keyring W g K b.chest u j (f j).ring (f j).proc.t (f j).proc.rid ∧ Uses b.chest j (f j).ring ∧ j ∉ G.corrupt ∧
      j ∈ (f j).proc.t.parties ∧ (b.failed.lookup ((f j).proc.rid, j)).isSome ∧
      (j ∈ (f j).proc.t.rounders → u.sown.lookup ((f j).proc.sown j) = some (seeds g ((f j).proc.sown j)))) :
    ∃ u', (u'.sown = u.sown ∧ OnBytes.Core.Grown (narrow g) u u') ∧ acts g (forIn L PUnit.unit fun j _ => do
        let m ← shownBy j (f j); opening .failed rid S j (f j).ring m; pure (ForInStep.yield PUnit.unit)) b (d, z, u, used) =
      .pure ((⟨⟩, { b with pads := (L.map fun j => ((Label.failed, sum g K j (f j).ring .failed rid S, rid, j),
        shifted (cellAt g (.cover .failed rid j)) (List.replicate 48 0 ++ shownOf g K j (f j)))).reverse ++ b.pads }), d, z, u', used) := by
  induction L generalizing b u with
  | nil => exact ⟨u, ⟨rfl, .refl u⟩, acts_pure ..⟩
  | cons j L ih =>
    obtain ⟨h₀, en, h₁, h₁', h₂, h₃⟩ := h j (.head _)
    obtain ⟨u₁, e₁, r₁⟩ := acts_shownBy (d := d) (z := z) (used := used) h₀ h₁ h₁' h₂ h₃
    obtain ⟨u₂, e₂, r₂⟩ := ih (u := u₁) (b := { b with pads := ((Label.failed, sum g K j (f j).ring .failed rid S, rid, j),
      shifted (cellAt g (.cover .failed rid j)) (List.replicate 48 0 ++ shownOf g K j (f j))) :: b.pads }) shown
      fun k m => by rw [e₁.1]; exact ⟨(h k (.tail _ m)).1.grown e₁.2, (h k (.tail _ m)).2⟩
    refine ⟨u₂, ⟨e₂.1.trans e₁.1, e₁.2.trans e₂.2⟩, ?_⟩
    rw [List.forIn_cons]
    have op := acts_opening (g := g) shown en .failed rid S (shownOf g K j (f j)) (d, z, u₁, used)
    have one := (acts_then (fun m => do opening .failed rid S j (f j).ring m; pure (ForInStep.yield PUnit.unit)) r₁).trans
      ((acts_then (fun _ => pure (ForInStep.yield PUnit.unit)) op).trans (acts_pure ..))
    refine (acts_then _ one).trans (Eq.trans r₂ ?_)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
