import Coordinator.GEnd
import Coordinator.GCode
/-! The premises can be met. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem mt_not {ty tau} (h : ∀ i, x.hon i) (f : x.Fair o True i j ty tau) : False :=
  ((f (zeros 64) ⟨List.length_replicate, Cf.zeros 64⟩).2.2.2.2 trivial (h i)).2 (h j)
theorem mt_calm (g : Ctx o x) (h : ∀ i, x.hon i) {b : Place → Bytes} {y : Y} {w : Bool} (s : (∀ j, Speaks x.c.R n j → Shut o x n j b y w) ∨ ∀ j, Speaks x.c.R n j → b j = []) :
    x.Calm o n b y w := fun i _ a l => by
  rcases s with s | s
  · obtain ⟨-, a2, a3⟩ := tag_at (b := b) g (fun j z => by obtain ⟨_, _, _, -, -, e⟩ := s j z; rw [e, (sealed_parts ..).1]; omega) a
    have v : ∀ j ∈ x.mates n i, x.vtag n b j i = derive o (x.key o i j) (.vtag j i y w) := fun j m => by
      obtain ⟨z, ne⟩ := g.mem.1 m
      obtain ⟨P, u, ks, p1, p2, p3⟩ := s j z
      rw [Mixed.vtag, p3, sealed, outOf, List.append_assoc, cut_tag (fun _ _ => (derive_vtag ..).1) _ (g.mem.2 ⟨a, ne.symm⟩), p1, p2,
        g.keys i (speaks_place a) j (rf_two g m) (h i) (h j)]
    unfold CalmT CalmS sumKey
    rw [g.start (speaks_place a)]
    exact ⟨fun _ => a2.trans (congrArg sumOf (List.map_congr_left v)), fun u j m _ => (a3 u j m).1.trans (v j (List.mem_of_getElem? m))⟩
  · have := (g.len a).2.1
    rw [Mixed.tags, List.flatMap_eq_nil_iff.2 fun j m => by rw [Mixed.vtag, s j (g.mem.1 m).1, cut, List.drop_nil, List.take_nil], List.length_nil] at l
    omega
section
variable (g : Ctx o x) (h : ∀ i, x.hon i) (b : ∀ m i, IsBytes (x.bad m i)) (hn : 2 ≤ n ∧ n ≤ 21)
  (p : ∀ m, 2 ≤ m → m < n → (x.Came o m ∧ x.Test o m) ∧ (3 ≤ m → x.Calm o m (x.msg o m) (x.rs o m).th false))
include g h b hn p
theorem mt_state : (∀ m, 2 ≤ m → m < n → Read o x m ∧ ∀ i, Speaks x.c.R m i → Heard o x m i) ∧ ∀ i, Speaks x.c.R n i →
    if n ≤ 20 then ∃ t, Sat o x n i (proc o x n i) t else x.msg o n i = [] ∧ x.told o n i = [] := by
  have st : ∀ m, 2 ≤ m → m ≤ n → State o x m := fun m u v => by
    have := walk g b hn.2 (fun m u v => (p m u v).1) (fun m u v => (p m (by omega) v).2 u) (m - 2) (by omega); rwa [show m - 2 + 2 = m by omega] at this
  have rd := fun m u (v : m < n) => (st m u (by omega)).read g b ⟨u, by omega⟩ (p m u v).1.1 (p m u v).2
  refine ⟨fun m u v => ⟨(rd m u v).1, fun i => (rd m u v).2 i (h i)⟩, fun i s => ?_⟩
  rcases st n hn.1 (Nat.le_refl _) i (h i) s with ⟨l, k⟩ | ⟨l, k, w, -⟩ | ⟨z, j, k⟩
  · exact (if_pos l).mpr k
  · exact (if_neg (by omega)).mpr ⟨k, w⟩
  · have r := rd (n - 1) (by omega) (by omega)
    exact (mt_not h (echo_fair g r.1 k.2.1 (r.2 j · (tags_at g k.2.1).2.2) fun _ => k)).elim
theorem mt_round : 3 ≤ n → x.Calm o n (x.msg o n) (x.rs o n).th false := fun l => mt_calm g h (by
  have s := (mt_state g h b hn p).2
  by_cases u : n ≤ 20
  · exact .inl fun j z => let ⟨_, k⟩ := (if_pos u).mp (s j z); k.shut l
  · exact .inr fun j z => ((if_neg u).mp (s j z)).1)
theorem mt_told (a : i ∈ x.c.R.places) : if n ≤ 17 then Shut o x 2 i (x.told o n) (x.rs o 2).rid true ∧ IsBytes (x.told o n i) else x.told o n i = [] := by
  obtain ⟨r, s⟩ := mt_state g h b hn p
  by_cases z : Speaks x.c.R n i
  · by_cases u : n ≤ 20
    · obtain ⟨_, k⟩ := (if_pos u).mp (s i z)
      have := k.close g hn.1 a (h i)
      dsimp only at this
      split at this
      · next l => exact (if_pos l).mpr ⟨this.1, this.2.1⟩
      · next l => exact (if_neg l).mpr this
    · exact (if_neg (by omega)).mpr ((if_neg u).mp (s i z)).2
  · exact (if_neg fun l => z ((g.speaks n i).2 (by rw [if_neg (by omega)]; exact a))).mpr
      (gone g a (h i) z fun l => ((r 18 (by decide) l).2 i ((g.speaks 18 i).2 a)).1)
theorem mt_pass (u : n ≤ 20) (e : x.Test o 19) (f : ¬ E2E.Hon.FewP x.c.R (om o x fun i => ⟨i, (proc o x 2 i).seeds, (proc o x 2 i).rk, zeroOm, []⟩).1) :
    x.Came o n ∧ x.Test o n := by
  obtain ⟨r, s⟩ := mt_state g h b hn p
  replace s := fun i z => (if_pos u).mp (s i z)
  have q := mt_round g h b hn p
  have two := fun i (a : i ∈ x.c.R.places) => first_step g a (h i)
  have c : x.Came o n := fun i z => by
    obtain ⟨_, k⟩ := s i z
    refine ⟨(k.bytes g z).2, k.formed g ⟨hn.1, u⟩ z (h i) q, fun l => ?_, fun l j m => ?_⟩
    · refine ((sealed_fair g (fun j _ z _ => let ⟨_, k⟩ := s j z; k.shut l) (q l) (fun j z => ?_) i z).2 (h i)).resolve_right fun ⟨_, _, w⟩ => mt_not h w
      obtain ⟨_, k⟩ := s j z
      obtain ⟨_, _, _, -, -, e⟩ := k.shut l
      rw [e, (sealed_parts ..).1, plain, List.length_append, List.length_append, List.length_replicate]; omega
    · obtain ⟨a, ne⟩ := g.mem.1 m
      obtain ⟨_, k1⟩ := two i (speaks_place z)
      obtain ⟨_, k2⟩ := two j (speaks_place a)
      rw [rf_hash g k1 (speaks_place z) m, rf_hash g k2 (speaks_place a) (g.mem.2 ⟨l ▸ z, ne.symm⟩), g.keys i (speaks_place z) j m (h i) (h j),
        Spec.runHash, Spec.runHash, (lo_comm i j).1, (lo_comm i j).2]
  have rn := State.read g b (fun i _ z => .inl ⟨u, s i z⟩) ⟨hn.1, u⟩ c q
  refine ⟨c, ?_⟩
  rcases (show n ≤ 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 by omega) with l | rfl | rfl | rfl
  · have ra := fun m (l : m + 2 ≤ n) => if z : m + 2 = n then z ▸ And.intro rn.1 fun i => rn.2 i (h i) else r (m + 2) (by omega) (by omega)
    refine ((differs g ⟨fun i j => derive o (x.key o i j) (.run (x.rs o 2).rid (lo i j) (hi i j)), fun i a => ?_⟩ f ⟨hn.1, l⟩ (fun m l => (ra m l).1)
      fun m u v => (p m u v).1.2).resolve_left fun ⟨i, a, w⟩ => meets g a l (fun m l => (ra m l).1) (fun m u v => (p m u v).1.2) (fun m v => ?_) w).1
    · obtain ⟨_, k⟩ := two i a
      exact ⟨fun j m => by dsimp only; rw [g.keys i a j m (h i) (h j), (lo_comm i j).1, (lo_comm i j).2], by rw [k.run.1], k.run.2⟩
    · obtain ⟨_, k⟩ := two i a
      have k' := ((ra m v).2 i ((g.speaks _ i).2 (by rw [if_neg (by omega)]; exact a))).1
      exact ⟨_, k', (k'.more (by omega)).2.2.2.1.symm, k.run.1.trans k'.run.1.symm⟩
  · exact test_18 g
  · exact e
  · unfold Mixed.Test
    dsimp only
    rw [if_neg (by decide), if_pos rfl]
    exact fun i a => (rn.2 i (h i) ((g.speaks 20 i).2 a)).1.last rfl
end
theorem mt_out (h : x.hon i) (a : i ∉ x.c.R.places) : x.told o n i = [] := by
  have e : ∀ m, (x.run o m).1 i = (x.C.start o x.c.U i).2 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Mixed.run]; simp only [if_neg fun z => a (hears_places z), Spec.still, ih]
  rw [Mixed.told, if_pos h, e]; rfl
end Threshold.Moulin.Out.G
namespace Threshold.Moulin.Out
open G Spec Hon
/-- **Control.** -/
theorem met : Met := by
  intro o x H n R rid z h ok kb hd nm sa b ks dr e f h2 h21
  have g : Ctx o x := ⟨ok, kb, hd, nm, sa, fun i a j m _ _ => ks i a j m, dr⟩
  replace b : ∀ m i, IsBytes (x.bad m i) := fun m i => b m i ▸ ib_nil
  have all : ∀ k, k ≤ 21 → ∀ m, 2 ≤ m → m < k → (x.Came o m ∧ x.Test o m) ∧ (3 ≤ m → x.Calm o m (x.msg o m) (x.rs o m).th false) := fun k => by
    induction k with
    | zero => exact fun _ _ _ => nofun
    | succ k ih => exact fun l m u v => if w : m = k then w ▸ ⟨mt_pass g h b ⟨by omega, by omega⟩ (ih (by omega)) (by omega) e f,
        mt_round g h b ⟨by omega, by omega⟩ (ih (by omega))⟩ else ih (by omega) m u (by omega)
  have r : z.run o = x.run o := funext fun m => by
    induction m with
    | zero => exact Prod.ext rfl (Prod.ext (funext fun i => iteInduction (motive := (· = _)) (fun _ => (if_pos (h i)).symm) fun _ => rfl) rfl)
    | succ m ih =>
      rw [Mixed.run, ih]
      exact Prod.ext rfl (Prod.ext (funext fun i => iteInduction (motive := (· = _)) (fun _ => (if_pos (h i)).symm) fun _ => rfl) rfl)
  have d : z.told o n = x.told o n := funext fun i => by
    rw [Mixed.told, r]; exact iteInduction (motive := (· = _)) (fun _ => (if_pos (h i)).symm) fun _ => rfl
  have t := fun i => mt_told (i := i) g h b ⟨h2, h21⟩ (all n h21)
  have ms : z.msg o = x.msg o := by unfold Mixed.msg; rw [r]
  have rs : z.rs o = x.rs o := by unfold Mixed.rs; rw [r]
  refine ⟨r, fun m i => ?_, fun i _ => ?_, fun m u v i _ => ?_, fun m u v => ?_⟩
  · show IsBytes ((if m = 0 then x.told o n else x.msg o m) i)
    split
    · by_cases a : i ∈ R.places
      · have := t i a
        split at this
        · exact this.2
        · exact this ▸ ib_nil
      · exact mt_out (h i) a ▸ ib_nil
    · exact (gc_bytes b _ i).1
  · rw [d]
    refine mt_calm g h (if l : n ≤ 17 then .inl fun j s => ((if_pos l).mp (t j (speaks_place s))).1 else .inr fun j s => (if_neg l).mp (t j (speaks_place s))) i (h i)
  · rw [ms, rs]
    exact mt_round g h b ⟨by omega, by omega⟩ (all m (by omega)) u i (h i)
  · have := (all n h21 m u v).1
    unfold Mixed.Came Mixed.Test Mixed.ledger Mixed.hash77 Mixed.binds Mixed.text at this ⊢
    rw [ms, rs]
    exact this
end Threshold.Moulin.Out
