import MoulinHelped.Adaptive.OnBytes.Witness.Run.MachTop
import MoulinHelped.Adaptive.OnBytes.Witness.Run.PathCoins
import MoulinHelped.Adaptive.OnBytes.Witness.Run.PathLap
import MoulinHelped.Adaptive.OnBytes.Witness.Run.PathStill
import MoulinHelped.Adaptive.OnBytes.Witness.Run.WireTop
import MoulinHelped.Adaptive.OnBytes.Witness.Falls
import MoulinHelped.Witness.OnBytes.RunScriptAll
import MoulinHelped.Witness.OnBytes.RunWalkAll
/-! # A key generation on bytes, and falls after it -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Witness (three three_fit three_members three_f three_home corrupt_at without_fallen without_runs)
open MoulinHelped.ByteMove.Run (Tri Sit)
open MoulinHelped.ByteMove.Run.OnBytes (Script Base RunAt)
open MoulinHelped.ByteMove.Run.OnBytes (Closed Seats begun' first_round' rounds' lap_fit')
variable {G : Setup}

theorem path_snoc {k : Kit G} {g : Tab k} {s s' s'' l x r} (p : Path k g s l s') (a : Answers k g s' x r s'') : Path k g s (l ++ [⟨x, r⟩]) s'' := by
  induction p with
  | nil s => exact .cons _ _ _ _ _ _ a (.nil _)
  | cons s x r s' l s'' b _ ih => exact .cons _ _ _ _ _ _ b (ih a)
theorem kit_ok : kit.Ok := ⟨three_fit, by decide, fun _ => rfl, MoulinHelped.ByteMove.Wit.plain_ok.2.2.2⟩
/-- Three parties have made a key, each in the run with its number. -/
def Made (z : Stand three) (key : KeyInfo) (v : Party three → Vals) : Prop := z.falls = [] ∧ z.opened = [] ∧
  (∀ (c : ℕ) a, z.w.runs[c]? = some a → a.party.val = c ∧ a.transcript.task = .keygen 0) ∧
  ∀ j, (j, key, v j) ∈ z.s.stored ∧ ∃ a ∈ z.s.runs, a.party = j
theorem made (W : WiresTied) (M : Machine) : ∃ (g : Tab kit) (pk : _) (s : St kit) (key : KeyInfo) (v : Party three → Vals),
    Fair kit g ∧ ReachedIn kit g pk 128 s ∧ s.wire.fallen = ∅ ∧ Made s.steps key v ∧ MoulinHelped.ByteMove.Run.Lined v := by
  obtain ⟨g, T, B, rid, wd, key, v, u, lined⟩ := MoulinHelped.ByteMove.Run.keyValues
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, -⟩ := id u
  obtain ⟨σ, tab, h, L, act, mover, low, fair, -, hr, tied, sd, co, ⟨pk, m, f, ky, c, rm⟩, s1, s2⟩ := M g T rid wd pl wide
  let Got (n : ℕ) (w : MoulinHelped.Wires Tri) (m : σ) : Prop := ∃ w', Rel w w' ∧ ReachedIn kit tab pk n ((w', (low m).1), (low m).2)
  have step {n x y x' y' w m w₁ m₁} (r : MoveRel x y x' y') (p : Plainly x') (a : Got n w m) (t : L.Makes x (w, m) y (w₁, m₁)) : Got (n + 1) w₁ m₁ := by
    obtain ⟨w', rel, s₀, l, b, e, len⟩ := a
    obtain ⟨w₁', t', rel'⟩ := W σ g h L act mover tied x y x' y' w m w₁ m₁ w' r rel t
    exact ⟨w₁', rel', s₀, _, b, path_snoc e (answers_of_walk kit tab ((w', (low m).1), (low m).2) x' y' w₁' (low m₁)
      (walk_of low sd (still_answer kit x' p w') t')), by simpa using len⟩
  have cl : Closed Got L := ⟨step (.committee _ _) trivial, fun j c e => step (.start j c _ e) trivial, step (.reply ..) trivial⟩
  obtain ⟨w, m, b⟩ := begun' MoulinHelped.ByteMove.Run.walks cl ky (Got := Got) ⟨{ pk := pk }, ⟨rfl, .nil, rfl, rfl, rfl, rfl⟩, _, [], f, .nil _, le_rfl⟩ c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round' u b
  obtain ⟨w, m, ⟨w', rel, s₀, l, a₀, got, len⟩, -, -, ⟨⟨A', ⟨⟨base, seats⟩, -, p'⟩, -⟩, -⟩, -⟩ :=
    rounds' ct MoulinHelped.ByteMove.Run.walks cl (lap_fit' ct _ ok ⟨s1, s2⟩ hr nu) ⟨w, m, r⟩ 31 le_rfl
  refine ⟨tab, pk, _, key.up, v, fair, ⟨s₀, l, a₀, got, len.trans (by simp)⟩, rel.fallen, ?_, lined⟩
  show Made (low m).1.2 _ _
  rw [co]
  refine ⟨rfl, rfl, fun c a e => ?_, fun j => ⟨List.mem_map.2 ⟨_, (p' j).2 rfl, rfl⟩, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans e)
    exact ⟨seats c x hx, congrArg (MoulinHelped.Task.up (G := three) (C := ∅)) (base.2.2.2.1 x (List.mem_of_getElem? hx))⟩
  · have := (p' j).1
    rcases e : A' j with c | c <;> rw [e] at this
    · exact absurd (show 31 < 23 from this.1) (by decide)
    · obtain ⟨-, x, hx, x1, -⟩ := this
      exact ⟨_, List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩, x1⟩
theorem capped {z : Stand three} {l : List (Party three × Task three)} (o : z.opened = [])
    (e : z.w.runs.map (fun a => (a.party, a.transcript.task)) = l) (h : ∀ (c : ℕ) y, l[c]? = some y → y.1.val = c ∧ y.2 = .keygen 0) : z.Capped := by
  refine fun D _ => ⟨fun t => ?_, by simp [o]⟩
  have q := congrArg (List.countP fun y : Party three × Task three => decide (@Task.IsLeader (Bad.of D) three y.2 y.1 ∧ y.2.cap.1 = t.cap.1)) e
  rw [List.countP_map] at q
  refine le_of_eq_of_le q (le_trans (b := 1) ?_ (by cases t <;> exact le_rfl))
  have nd : l.Nodup := List.nodup_iff_getElem?_ne_getElem?.2 fun i j lt hj u => by
    have a := List.getElem?_eq_getElem hj
    have := (h i _ (u.trans a)).1.symm.trans (h j _ a).1
    omega
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha.1; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb.1
  have ea := (h i a hi).2; have eb := (h j b hj).2
  have la := ha.2.1; have lb := hb.2.1
  rw [ea] at la; rw [eb] at lb
  exact Prod.ext (WithTop.coe_injective (la.symm.trans lb)) (ea.trans eb.symm)
theorem share_wins (g) {z : Stand three} {no j key v} (e : z.s.stored[no]? = some (j, key, v)) (c : z.Capped) (up : j ∉ z.fallen) :
    fixed g (stock true false (.shareModP no (both fun n => (v n).1)) z) = .pure true := by
  have : z.Counts (.shareModP no (both fun n => (v n).1)) := ⟨c, fun y m => by cases e.symm.trans m; exact up⟩
  simp only [stock, Stand.wins, if_pos this, adversaryWins, Win.Stock, e]
  simp
theorem places_eq (h : Party three) : kit.places h = {h} := by
  ext j; rw [mem_singleton]; exact (mem_filter.trans (and_iff_right (mem_univ _)))
theorem sized (M : ℕ) (h : M ≤ 2 ^ 72) : Sized three (moves kit M) := by
  refine ⟨three_fit, by decide, by decide, by decide, ?_⟩
  have : (univ.sup fun h => #(kit.places h)) ≤ 1 := Finset.sup_le fun h _ => by rw [places_eq, card_singleton]
  exact (Nat.mul_le_mul (Nat.add_le_add_left this _) (Nat.add_le_add_right h 2)).trans (by norm_num)
theorem fallAfterKey_of (W : WiresTied) (M : Machine) : FallAfterKey := by
  obtain ⟨g, pk, s, key, v, fair, got, none', ⟨nf, no, runs, held⟩, c, hc⟩ := made W M
  refine ⟨three, kit, g, pk, s, key, v, kit_ok, rfl, sized, fair, got, none', fun j => (held j).1, fun h => ?_⟩
  have ag : Agree s := ⟨by rw [none', Stand.fallen, nf]; rfl, by simp [none']⟩
  have be : three.Bears (s.wire.fallen ∪ kit.places h) := fun ρ => by
    rw [none', places_eq, empty_union, three_f]; exact (card_le_card inter_subset_right).trans (card_singleton h).le
  have fr : h ∉ s.wire.fallen := by simp [none']
  have dr := let ⟨s₀, l, a, p, _⟩ := got; drawn_reached ⟨s₀, l, a, p⟩
  obtain ⟨y, s', e, -, who, what, ag', fallen, -⟩ := served three kit g s h ag dr rfl fr be
  have st : s'.steps = ((kit.places h).sort (· ≤ ·)).foldl Stand.without s.steps := by
    have e' := e
    rw [host_fall kit s h ag dr rfl fr be] at e'
    have : (some y, s') ∈ (PMF.pure (some y, s')).support := (PMF.mem_support_pure_iff _ _).2 rfl
    rw [← e'] at this
    rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 this)).2]; rfl
  rw [places_eq, sort_singleton] at st; rw [none', places_eq, empty_union] at fallen
  replace st : s'.steps = s.steps.without h := st
  refine ⟨y, s', by unfold Answers; rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, ?_, fun h' => ?_, by rw [st, without_fallen]; exact mem_insert_self ..,
    fun i j ij hj ih => ?_⟩
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ((who h).2 rfl)
    obtain ⟨a, ma, pa⟩ := (held x.1).2
    refine ⟨x, mx, rfl, ?_, ((what x mx).1 _ _).2 (held _).1⟩
    rw [(what x mx).2]
    exact List.ne_nil_of_mem (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ma, decide_eq_true pa⟩, rfl⟩)
  · unfold Answers
    rw [refused three kit g s' h' (.inr ?_)]
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
    rw [fallen, places_eq]
    by_cases q : h' = h
    · exact .inl (mem_singleton.2 q)
    · refine .inr fun b => ?_
      have := b 0
      rw [three_members, univ_inter, three_f, ← insert_eq, card_pair (Ne.symm q)] at this
      omega
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (held j).1
    have x : through three.point {i, h} v (three.point j) = v j := by
      rw [show v = fun a => curve 1 c (three.point a) from funext hc]
      exact MoulinMajority.through_curve (fun a _ b _ => (by decide : ∀ a b : Party three, three.point a = three.point b → a = b) a b)
        (fun a _ => (three_fit.1 a).2) (by rw [card_pair ih]) c _
    have l (c : ℕ) (y) (e : (s.steps.w.runs.map fun a => (a.party, a.transcript.task))[c]? = some y) : y.1.val = c ∧ y.2 = .keygen 0 := by
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans e); exact runs c a ha
    refine ⟨n, fun z m => ?_⟩
    simp only [x]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact share_wins _ hn (capped no rfl l) (by simp [Stand.fallen, nf])
    · rw [st]
      exact share_wins _ hn (capped no (without_runs ..) l) (by rw [without_fallen]; simp [Stand.fallen, nf, Ne.symm hj])
theorem fallAfterKey : FallAfterKey := fallAfterKey_of wiresTied machine
end MoulinHelped.Adaptive.OnBytes.Witness.Run
