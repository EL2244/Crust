import SeedEngine.Proof.Game.MidCloseSum
import SeedEngine.Proof.Game.MidWhole
/-! The distribution of the messages of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close

variable (G) in
abbrev Draw := (G.H → G.Ver) × (G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ)

/-- The messages of Verdict in the protocol. -/
def said (X : G.Profile) (m : Mid G) (i : G.H) (h : Past G) (u : G.Table) : G.H → G.Ver :=
  fun w => if w ∈ h.P.targets ∧ w ≠ i then h.L.toward X (tbl m u h.P) w i else 0

theorem unif_move {A Y : Type} [AddCommGroup A] [Fintype A] (a : A) (f : A → Y) :
    (unif A).map (fun δ => f (a + δ)) = (unif A).map f := ext_mean fun g => by
  rw [mean_map, mean_map]
  exact mean_unif_equiv (Equiv.addLeft a) fun x => g (f x)

/-- Uniform values, and blinded sums toward each holder. -/
def blinding (Δ : (c : G.Rg) → G.Tested → (G.ring c).Λ) : Draw G →+ (G.H → G.Ver) × (G.H → G.Ver) where
  toFun u := (u.1, fun w c => ∑ k, u.2 w c k * Δ c k)
  map_zero' := by ext <;> simp
  map_add' u u' := by ext <;> simp [add_mul, sum_add_distrib]

theorem mem_blinding (Δ : (c : G.Rg) → G.Tested → (G.ring c).Λ) (y : (G.H → G.Ver) × (G.H → G.Ver)) :
    y ∈ (blinding Δ).range ↔ ∀ w c, y.2 w c ∈ Ideal.span (Set.range (Δ c)) := by
  simp only [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨u, rfl⟩ w c
    exact ⟨u.2 w c, rfl⟩
  · intro k
    choose b hb using k
    exact ⟨(y.1, b), Prod.ext rfl (funext fun w => funext fun c => hb w c)⟩

theorem blinding_span {Δ Δ' : (c : G.Rg) → G.Tested → (G.ring c).Λ}
    (e : ∀ c, Ideal.span (Set.range (Δ c)) = Ideal.span (Set.range (Δ' c))) :
    (unif (Draw G)).map (blinding Δ) = (unif (Draw G)).map (blinding Δ') := by
  rw [Check.unif_map_range, Check.unif_map_range]
  simp only [mem_blinding, e]

theorem moveBy_apply (b : Blinds G) (q : Masks G) (u : G.Table) : moveBy b q u = moved b q u := rfl

theorem atPlus_zero {A : Type} [Zero A] : atPlus (G := G) (0 : A) = fun _ => 0 := funext fun _ => ite_self _

theorem one_pad {S : Finset G.H} {l : G.H} (hl : l ∈ S) (ne : l ≠ j) (hj : j ∉ G.corrupt) (hl' : l ∉ G.corrupt) {A : Type}
    [AddCommGroup A] (x : A) :
    ∑ l' ∈ S, signed j l' (if Quiet s(j, l') then (if s(j, l') = s(j, l) then signed j l x else 0) else 0) = x := by
  rw [sum_eq_single_of_mem l hl fun l' _ k => ?_]
  · rw [if_pos rfl, if_pos, Pad.signed_signed]
    intro y hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [hj, hl']
  · rw [if_neg (c := s(j, l') = s(j, l)) (by simp [k, ne.symm]), ite_self, Pad.signed_zero]

theorem law_open (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers)
    (ho : ¬ Others h.P.preparers i (m.1.told h.v.now)) :
    (post X m Γ).map (said X m i h) = sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F) := by
  obtain ⟨B, T', -, -, hr⟩ := hs.1.run i n h hh
  unfold Others at ho
  push Not at ho
  obtain ⟨l, hl, hn⟩ := ho
  obtain ⟨ne, hl⟩ := mem_erase.1 hl
  obtain ⟨l1, l2⟩ := mem_sdiff.1 hl
  let q (δ : Draw G) : Masks G := fun g w a c => if g = h.v.now then (if a = s(i, l) then signed i l (δ.1 w c) else 0) else 0
  refine given_moves hs.2 _ (fun δ => moveBy 0 (q δ)) (fun δ => matches_moved hs.1 fun j k h' hh' pj sl w _ _ c _ => ?_) _
    fun u _ => ?_
  · simp only [change, Pi.zero_apply, atPlus_zero, blinded_zero, zero_add]
    refine sum_eq_zero fun l' _ => ?_
    have : q δ h'.v.now w s(j, l') c = 0 := by
      by_cases e : h'.v.now = h.v.now
      · have ji := not_self hX hs.1 hh hh' (congrArg View.rid (same_view hX hs.1 hh hh' e).1) sl
        have jl : j ≠ l := by
          rintro rfl
          exact hn ((hs.1.told _ _).2 ⟨k, h', hh', pj, sl, e.symm⟩)
        simp only [q]
        rw [if_neg (c := s(j, l') = s(i, l)) (by simp [ji, jl]), ite_self]
      · exact if_neg e
    rw [this, ite_self, Pad.signed_zero]
  · rw [sendsVerdict]
    refine Eq.trans (congrArg (PMF.map · _) ?_) (unif_move ((fun w => h.L.toward X (tbl m u h.P) w i, 0) : Draw G) _)
    funext δ w c
    have no : ¬ Others (copy h.L).req.prog.preparers i (m.1.told (copy h.L).view.now) := fun k => hn (k l (mem_erase.2 ⟨ne, hl⟩))
    simp only [said, no, and_false, if_false, moveBy_apply]
    by_cases a : w ∈ h.P.targets ∧ w ≠ i
    · rw [if_pos a]
      rw [toward_moved hs.1.base hr.honest.2.1 h.L hp]
      by_cases b : c ∈ X.rings h.P
      · rw [if_pos b, if_pos (by exact ⟨hp, a.1, a.2, b⟩)]
        simp only [change, Pi.zero_apply, atPlus_zero, blinded_zero, zero_add, q, if_true]
        rw [one_pad (by rw [Program.ends, if_pos hp]; exact mem_erase.2 ⟨ne, mem_insert_of_mem l1⟩) ne hr.honest.1 l2]
        rfl
      · rw [if_neg b, if_neg fun k => b k.2.2.2, Live.toward, if_neg b, add_zero]
    · rw [if_neg a, if_neg fun k => a ⟨k.2.1, k.2.2.1⟩]; rfl

theorem law_full (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (hl : h.v.len = h.P.last) (hp : i ∈ h.P.preparers)
    (ho : Others h.P.preparers i (m.1.told h.v.now)) :
    (post X m Γ).map (said X m i h) = sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F) := by
  obtain ⟨B, T', hB, -, hr⟩ := hs.1.run i n h hh
  have hg : h.P.Good (M h.P) X := by have := hs.1.good hX hB; rwa [hr.record.2.1] at this
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hr.honest.2.1
  let b (δ : Draw G) : Blinds G := fun g _ w c => if g = h.rid ∧ w ∈ G.corrupt then δ.2 w c else 0
  let d (δ : Draw G) (j w : G.H) (c : G.Rg) : (G.ring c).Λ :=
    h.P.blinded c (some j) ((mate Γ h j).world (tbl m (m.1.table h.P) h.P)) h.v.seen (atPlus (δ.2 w c))
  let q (δ : Draw G) : Masks G := fun g w a c => if g = h.v.now then
    (if w ∈ G.corrupt then ∑ j ∈ (h.P.preparers \ G.corrupt).erase i, if a = s(j, i) then signed j i (-d δ j w c) else 0
      else if a = s(i, w) then signed i w (δ.1 w c) else 0) else 0
  have keeps (δ : Draw G) : ∀ u, Matches X m Γ (moved (b δ) (q δ) u) ↔ Matches X m Γ u :=
    matches_moved hs.1 fun j k' h' hh' pj sl w _ wj c _ => by
      by_cases e : h'.rid = h.rid
      · have ji := not_self hX hs.1 hh hh' e sl
        obtain ⟨_, _, -, -, r'⟩ := hs.1.run j k' h' hh'
        have hq : h'.L.req = h.L.req := (hs.1.same_req hh' hh e).2
        have mem : j ∈ h.P.preparers \ G.corrupt := mem_sdiff.2 ⟨by rw [Past.P, ← hq]; exact pj, r'.honest.1⟩
        obtain ⟨_, h₂, -, v₂, -, m₂, -⟩ := mates hX hs.1 hh ho mem
        have m₁ := mate_eq hX hs.1 hh' e
        have hv : h'.L.view = h.L.view := by rw [← m₁, m₂]; exact v₂
        simp only [change, hq, hv, b, q, true_and, if_true]
        by_cases wc : w ∈ G.corrupt
        · simp only [if_pos wc]
          have (l' : G.H) : (∑ j' ∈ (h.P.preparers \ G.corrupt).erase i, if s(j, l') = s(j', i) then signed j' i (-d δ j' w c) else 0) =
              if s(j, l') = s(j, i) then signed j i (-d δ j w c) else 0 :=
            sum_eq_single_of_mem j (mem_erase.2 ⟨ji, mem⟩) fun j' _ ne => if_neg (by simp [ji, ne.symm])
          simp only [this]
          rw [one_pad (by rw [Program.ends, if_pos (mem_sdiff.1 mem).1]; exact mem_erase.2 ⟨ji.symm, mem_insert_of_mem hp⟩)
            ji.symm r'.honest.1 hr.honest.1, ← m₁]
          exact add_neg_cancel _
        · simp only [if_neg wc, atPlus_zero, blinded_zero, zero_add]
          refine sum_eq_zero fun l' _ => ?_
          rw [if_neg (c := s(j, l') = s(i, w)) (by simp [ji, wj.symm]), ite_self, Pad.signed_zero]
      · have e' : h'.v.now ≠ h.v.now := fun k => e (congrArg View.rid (same_view hX hs.1 hh hh' k).1)
        simp only [change, b, q, if_neg e', if_neg fun k : h'.L.view.rid = h.rid ∧ w ∈ G.corrupt => e k.1, atPlus_zero,
          blinded_zero, ite_self, Pad.signed_zero, sum_const_zero, add_zero]
  let out (y : (G.H → G.Ver) × (G.H → G.Ver)) : G.H → G.Ver := fun w c =>
    if i ∈ h.P.preparers ∧ w ∈ h.P.targets ∧ w ≠ i ∧ c ∈ X.rings h.P then
      if w ∈ G.corrupt then y.2 w c + h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v w c - m.1.toward h.P h.v w i c
      else y.1 w c
    else 0
  have right : sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F) = (unif (Draw G)).map fun u => out (blinding (deltas m h B) u) := by
    have sp := generators_span ok hg (hs.1.whole ok hX hh ⟨hl, ho⟩ hB hT)
    have := congrArg (PMF.map out) (blinding_span (Δ' := deltas m h B) sp)
    rw [PMF.map_comp, PMF.map_comp] at this
    refine Eq.trans ?_ this
    rw [sendsVerdict]
    congr 1
    funext u w c
    have yes : Others (copy h.L).req.prog.preparers i (m.1.told (copy h.L).view.now) := ho
    simp only [yes, and_true]
    rfl
  refine given_moves hs.2 _ (fun δ => moveBy (b δ) (q δ)) keeps _ fun u hu => ?_
  rw [right]
  refine Eq.trans (congrArg (PMF.map · _) ?_) (unif_move ((fun w => h.L.toward X (tbl m u h.P) w i,
    fun w c k => ∑ U, (tbl m u h.P).blind h.rid U w c k) : Draw G) _)
  funext δ w c
  simp only [said, out, moveBy_apply]
  by_cases a : w ∈ h.P.targets ∧ w ≠ i
  · rw [if_pos a]
    by_cases hc : c ∈ X.rings h.P
    · rw [if_pos (c := _ ∧ _) ⟨hp, a.1, a.2, hc⟩]
      by_cases wc : w ∈ G.corrupt
      · rw [if_pos wc, completes ok hX hs.1 hh hB hT hp ho ((keeps δ u).2 hu) a.1 wc hc]
        congr 2
        refine sum_congr rfl fun t _ => ?_
        congr 1
        have (U : G.Sets) : (tbl m (moved (b δ) (q δ) u) h.P).blind h.rid U w c t =
            (tbl m u h.P).blind h.rid U w c t + if U = G.plus then δ.2 w c t else 0 := by
          simp only [tbl_blind hk]
          split_ifs <;> simp [moved, b, wc]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
        rfl
      · rw [if_neg wc, toward_moved hs.1.base hr.honest.2.1 h.L hp, if_pos hc]
        simp only [change, b, q, wc, and_false, if_false, if_true, atPlus_zero, blinded_zero, zero_add]
        rw [one_pad (by rw [Program.ends, if_pos hp]; exact mem_erase.2 ⟨a.2, mem_insert_self _ _⟩) a.2 hr.honest.1 wc]
        rfl
    · rw [if_neg fun k => hc k.2.2.2, Live.toward, if_neg hc]
  · rw [if_neg a, if_neg fun k => a ⟨k.2.1, k.2.2.1⟩]; rfl

theorem verdict_law (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (hl : h.v.len = h.P.last) (hp : i ∈ h.P.preparers) :
    (post X m Γ).map (said X m i h) = sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F) := by
  by_cases ho : Others h.P.preparers i (m.1.told h.v.now)
  exacts [law_full ok hX hs hh hT hl hp ho, law_open hX hs hh hp ho]

end Close
end SeedEngine.Proof.Game
