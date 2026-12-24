import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairRun
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawPairRest
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawPairRunHeard
-- A copy of `MoulinUnaided.Proof.Shared.RedrawPairRun`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {B : U.σ → U.σ → Prop}
theorem mode_exact (b : Bool) (c : ℕ) : (mode (F := F) ρ S π i u b).exact c = decide (c ≤ i) := by
  simp [hybrid, Nat.le_iff_lt_or_eq]
theorem mode_stops (b : Bool) : (mode (F := F) ρ S π i u b).stops =
    fun a κ => a.Leads ∧ ¬ (scene ρ (S a.dg.1) a.dg.1).Sound a.sums a.first a.rest κ := rfl
variable (ρ i u u') in
abbrev Beside {σ β : Type} (B : σ → σ → Prop) (r r' : (β × World G) × σ) : Prop :=
  Along ρ i u u' B (r.1.1, r.1.2, r.2) (r'.1.1, r'.1.2, r'.2)
section
variable {w w' : World G} {c : ℕ} {a : Run G} {b b' : Bool} {z z' : U.σ} {p p' : Steps G (Kept G)}
  (hA : Almost ρ i u u' c w w') (hz : B z z') (hk : a.kept = none)
include hA hz hk
theorem settle_same (hm : ¬ Moved i c a) (hU : a.Leads → ¬ Under i a.dg)
    (early : ¬ a.Leads → a.dg.2.length ≤ 1 → (∀ κ, ¬ Next p.run (.inl (some κ))) ∧ Mates ρ u u' a.dg.1 a.party p p) :
    Joint (lawU H U (w.settle (mode ρ S π i u b) c a p) z) (lawU H U (w'.settle (mode ρ S π i u' b') c a p) z')
      (Beside ρ i u u' B) := by
  rw [settle_eq, settle_eq, lawU_map, lawU_map, mode_exact, mode_exact]
  refine .map ((advance_same _ p.run z z').mono fun r hr r' hr' e => .inl ?_)
  obtain ⟨e1, hn⟩ := advance_support hr
  have := after_same (μ := mode (F := F) ρ S π i u b) (μ' := mode ρ S π i u' b') (y := r.1) hA hm hU hk
    (by rw [mode_stops, mode_stops]) fun l h1 => by
    obtain ⟨no, tw⟩ := early l h1
    rcases hy : r.1 with (_ | κ) | ⟨m, k⟩ <;> rw [hy] at hn
    · exact .inl rfl
    · exact absurd hn (no κ)
    · exact .inr ⟨m, k, rfl, tw.next hn⟩
  rw [← e]
  exact ⟨this.1, this.2, by rw [e1, (advance_support hr').1]; exact hz⟩
omit hz in
theorem settle_apart (hm : Moved i c a) (hl : a.Leads) (hs : ¬ Static ρ u u' a.dg.1) :
    Joint (lawU H U (w.settle (mode ρ S π i u b) c a p) z) (lawU H U (w'.settle (mode ρ S π i u' b') c a p') z')
      (Beside ρ i u u' B) := by
  have all (y : Halt G (Option (Kept G))) : Marked (Fails ρ u u' a.dg.1 a.party) y := by
    rcases y with o | y
    · exact fun κ _ t => hs (t.2 hl).1
    · exact fun _ _ _ κ _ t => hs (t.2 hl).1
  rw [settle_eq, settle_eq, lawU_map, lawU_map]
  exact .map (.all fun r _ r' _ => .inr ⟨after_lost hA.there hm hk (all _), after_lost (hA.length ▸ hA.there) hm hk (all _).symm⟩)
theorem settle_moved (hm : Moved i c a) {g : Dealt} {k₀}
    (hg : g = a.given + if 2 ≤ a.dg.2.length then shift ρ u u' a.dg.1 (some a.party) else 0)
    (hs : a.Leads → Static ρ u u' a.dg.1) (hU : ∀ m k, Next p.run (.inr (m, k)) → m.echo = some .one → a.Leads → Under i a.dg)
    (hσ : a.Leads → ∀ κ, Next p.run (.inl (some κ)) → ∀ v, κ.σ (.inl v) = u.1 v - cell (a.parts ρ (S a.dg.1) (.ph v.1)) v.2)
    (h : Mates ρ u u' a.dg.1 a.party p p') :
    Joint (lawU H U (w.settle (mode ρ S π i u b) c a p) z)
      (lawU H U (w'.settle (mode ρ S π i u' b') c { a with given := g, wait := k₀ } p') z') (Beside ρ i u u' B) := by
  rw [settle_eq, settle_eq, lawU_map, lawU_map, mode_exact, mode_exact]
  refine .map ((h.advance H U _ z z').mono fun r hr r' hr' ⟨e1, e2, t⟩ => ?_)
  have hn := (advance_support hr).2
  rcases t with t | t
  · have := after_meets (μ := mode (F := F) ρ S π i u b) (μ' := mode ρ S π i u' b') (k₀ := k₀) hA hm hg hk hs
      (fun m k e => hU m k (e ▸ hn)) (fun κ e _ ag => by
        rw [mode_stops, mode_stops]
        exact and_congr_right fun l => not_congr (sound_move (a := a) l ag (hσ l κ (e ▸ hn)))) t
    exact .inl ⟨this.1, this.2, by rw [e1, e2]; exact hz⟩
  · exact .inr ⟨after_lost hA.there hm hk t.1,
      after_lost (a := { a with given := g, wait := k₀ }) (hA.length ▸ hA.there) hm hk t.2.symm⟩
end
variable {y y' : World G × U.σ} {b b' : Bool} (C : Calm ρ i u u' H U B)
  (h : Reach ρ S (mode (F := F) ρ S π i u false) y.1) (hs : Linked ρ i u u' y.1 y'.1 ∧ B y.2 y'.2)
include C h hs
omit h in
theorem pair_start (j : Party G) (t : Moulin.Engine.Task G) : Joint (step ρ S π i u H U b (.start j t) y)
    (step ρ S π i u' H U b' (.start j t) y') (Along ρ i u u' B) := by
  refine .map ?_
  unfold lawMove
  by_cases st : y.1.Starts ρ j t
  swap
  · rw [answer_start_not ρ S _ st, answer_start_not ρ S _ (mt hs.1.starts.1 st)]; exact .pure (.inl ⟨rfl, hs⟩)
  rw [answer_start ρ S _ st, answer_start ρ S _ (hs.1.starts.2 st), lawU_bind, lawU_bind, (Quiet.drawn j).lawU,
    (Quiet.drawn j).lawU, PMF.bind_map, PMF.bind_map, hs.1.length, mode_exact, mode_exact]
  refine .draw _ fun x _ => ?_
  have hA := hs.1.push (.fresh j t x)
  by_cases l : (honest t.old).head? = some j
  · by_cases e : y.1.runs.length = i
    · have old : j ∈ t.old := (mem_sdiff.1 (Moulin.Base.head_honest l).1).1
      have p (u : Secrets) (b : Bool) : (mode (F := F) ρ S π i u b).steps ρ (S t) y.1.runs.length j t x =
        veil u (scene ρ (S t) t) j x := by simp [Mode.steps, l, hybrid, e, Option.filter]
      simp only [Function.comp, p]
      have ob := @Obeys.next _ _ _ _ _ _ (obeys_veil (ρ := ρ) (s := S t) (u := u) (C.rules t st.1) old x)
      by_cases hS : Static ρ u u' t
      · exact settle_moved (a := .fresh j t x) (g := 0) (k₀ := none) hA hs.2 rfl (.inl ⟨e, l⟩) (by simp [Run.fresh])
          (fun _ => hS) (fun m k n e1 => by simpa using (ob n).1.2.1.1 e1)
          (fun _ κ n => by obtain ⟨_, t, _⟩ := (ob n κ rfl).1; simp at t) (mates_veil (C.rules t st.1) l hS x)
      · exact settle_apart (a := .fresh j t x) hA rfl (.inl ⟨e, l⟩) l hS
    · have p (u : Secrets) (b : Bool) : (mode (F := F) ρ S π i u b).steps ρ (S t) y.1.runs.length j t x =
        (scene ρ (S t) t).party j x := by simp [Mode.steps, l, hybrid, e]
      simp only [Function.comp, p]
      exact settle_same (a := .fresh j t x) hA hs.2 rfl (fun m => m.elim (fun m => e m.1) fun m => by simpa [Run.fresh] using m.2)
        (fun _ ⟨_, t, _⟩ => by simp [Run.fresh] at t) fun n => absurd l n
  · have p (u : Secrets) (b : Bool) : (mode (F := F) ρ S π i u b).steps ρ (S t) y.1.runs.length j t x =
      if j ∈ t.old then (scene ρ (S t) t).party j x else newcomer j (t.to.getD 0) := if_neg l
    simp only [Function.comp, p]
    refine settle_same (a := .fresh j t x) hA hs.2 rfl (fun m => m.elim (fun m => l m.2) fun m => by simpa [Run.fresh] using m.2)
      (fun n => absurd n l) fun _ _ => ?_
    by_cases o : j ∈ t.old
    · rw [if_pos o]
      exact ⟨fun κ n => by obtain ⟨_, t, _⟩ := ((obeys_member (C.rules t st.1) o x).next n κ rfl).1; simp at t, mates_member (C.rules t st.1) l x⟩
    · have n : j ∈ t.new := (mem_union.1 (mem_sdiff.1 st.2.1).1).resolve_left o
      rw [if_neg o]
      exact ⟨fun κ k => by
        obtain ⟨_, t, _⟩ := ((obeys_newcomer (ρ := ρ) (s := S t) (mem_sdiff.2 ⟨n, o⟩) 0).next k κ rfl).1
        simp at t, mates_newcomer l n _⟩
omit C hs in
theorem pair_heard {c : ℕ} {a a' : Run G} {e k k' r} (held off g) {v v' : World G} {z z' : U.σ} (ha : y.1.runs[c]? = some a)
    (hw : a.wait = some (e, k)) (hw' : a'.wait = some (e, k')) (hr : y.1.Admits c a e r) (hv : v.runs = y.1.runs)
    (hr' : v.Admits c a e r) (hl : Linked ρ i u u' v v') (t : Redraw.Rel ρ i u u' c a a') (hz : B z z') :
    Joint (lawU H U (v.settle (mode ρ S π i u b) c (v.heard (mode (F := F) ρ S π i u b) a e r off)
        (k (v.got (mode (F := F) ρ S π i u b) a e r held off g))) z)
      (lawU H U (v'.settle (mode ρ S π i u' b') c (v'.heard (mode (F := F) ρ S π i u' b') a' e r off)
        (k' (v'.got (mode (F := F) ρ S π i u' b') a' e r held off g))) z') (Beside ρ i u u' B) := by
  have hA := hl.almost (hv ▸ ha)
  obtain ⟨one, next⟩ := wait_facts h ha hw
  have hk : a.kept = none := by
    by_contra n
    rw [h.sane.kept a (List.mem_of_getElem? ha) (Option.isSome_iff_ne_none.2 n)] at hw; cases hw
  have under := fun l => under_heard (i := i) h.sane ha hr l
  have mates (t : Shifted ρ u u' a a') := by have := t.wait; rw [hw, hw'] at this; cases this with | some t => exact t.2
  rw [got_eq (b := b) hl t hr', heard_eq (b := b) hl t hr']
  by_cases hm : Moved i c (v.heard (mode (F := F) ρ S π i u b) a e r off)
  · have hu (n : a.dg.2 ≠ []) : Under i a.dg := (under_cons (r := r) n).1 (hm.elim (fun m => (under m.2).2 m.1) (·.1))
    have sh : Shifted ρ u u' a a' := t.2 <| by
      rcases hm with m | m
      · exact .inl (.inl m)
      have two : 2 ≤ a.dg.2.length + 1 := m.2
      by_cases l : a.Leads
      · exact .inl (.inl ⟨(under l).1 m.1, l⟩)
      · by_cases n : 2 ≤ a.dg.2.length
        · exact .inl (.inr ⟨hu (List.ne_nil_of_length_pos (by omega)), n⟩)
        · exact .inr ⟨l, by omega⟩
    have hk' : a'.kept = (v.heard (mode (F := F) ρ S π i u b) a e r off).kept := by rw [sh.kept.1, hk]; exact hk.symm
    rw [hk']
    refine settle_moved (a := v.heard (mode (F := F) ρ S π i u b) a e r off) hA hz hk hm ?_ sh.static (fun _ _ _ _ l => (under l).2 (hm.elim (·.1) fun m => (under l).1 m.1))
      (fun l κ n => ?_) (mates sh _ _ ⟨rfl, fun e1 => ?_⟩)
    · by_cases e1 : e = some .one
      · have n := one.1 e1
        rw [if_pos e1, if_pos (hu (List.ne_nil_of_length_pos (by omega))), if_pos (by show 2 ≤ a.dg.2.length + 1; omega)]; rfl
      · have n := mt one.2 e1
        rw [if_neg e1, sh.given]
        simp only [World.heard, if_neg e1, List.length_cons]
        exact congrArg _ (if_congr (by omega) rfl rfl)
    · obtain ⟨ne, fr⟩ := (next _).2 κ n
      have : (v.heard (mode (F := F) ρ S π i u b) a e r off).parts ρ (S a.dg.1) = a.parts ρ (S a.dg.1) := by
        simp only [Run.parts, Run.sums, World.heard, if_neg ne, List.getLast?_cons_of_ne_nil ne]
      erw [this]; exact fr (hm.elim (·.1) fun m => (under l).1 m.1) l
    · have n := one.1 e1
      simp only [if_pos e1, if_pos (hu (List.ne_nil_of_length_pos (by omega)))]; rfl
  · have hm' : ¬ Moved i c a := fun m => hm <| m.imp id fun m =>
      ⟨(under_cons (List.ne_nil_of_length_pos (by have := m.2; omega))).2 m.1, Nat.le_succ_of_le m.2⟩
    obtain rfl := t.1 hm'
    cases hw.symm.trans hw'
    have : (if e = some .one then (v.heard (mode (F := F) ρ S π i u b) a' e r off).given +
        if Under i a'.dg then shift ρ u u' a'.dg.1 (some a'.party) else 0 else a'.given) =
        (v.heard (mode (F := F) ρ S π i u b) a' e r off).given := by
      by_cases e1 : e = some .one
      · have n := one.1 e1
        rw [if_pos e1, if_neg, add_zero]
        exact fun m => hm (.inr ⟨(under_cons (List.ne_nil_of_length_pos (by omega))).2 m, by show 2 ≤ a'.dg.2.length + 1; omega⟩)
      · simp only [World.heard, if_neg e1]
    rw [this]
    refine settle_same (a := v.heard (mode (F := F) ρ S π i u b) a' e r off) hA hz hk hm (fun l m => hm (.inl ⟨(under l).1 m, l⟩)) fun l n => ?_
    have n : a'.dg.2.length + 1 ≤ 1 := n
    exact ⟨fun κ x => ((next _).2 κ x).1 (List.length_eq_zero_iff.1 (by omega)),
      mates (t.2 (.inr ⟨l, by omega⟩)) _ _ ⟨rfl, fun e1 => by have := one.1 e1; omega⟩⟩
theorem pair_reply (c r held off) : Joint (step ρ S π i u H U b (.reply c r held off) y)
    (step ρ S π i u' H U b' (.reply c r held off) y') (Along ρ i u u' B) := by
  refine .map ?_
  unfold lawMove
  cases ha : y.1.runs[c]? with
  | none =>
    rw [answer_reply_idle ρ S _ r held off (by simp [ha]), answer_reply_idle ρ S _ r held off (by simp [hs.1.none ha])]
    exact .pure (.inl ⟨rfl, hs⟩)
  | some a =>
    obtain ⟨a', ha', -⟩ := hs.1.runs c a ha
    have t := hs.1.rel ha ha'; have ec := t.echo
    cases hw : a.wait with
    | none =>
      rw [hw, Option.map_none, Option.map_eq_none_iff] at ec
      rw [answer_reply_idle ρ S _ r held off (by simp [ha, hw]), answer_reply_idle ρ S _ r held off (by simp [ha', ec])]
      exact .pure (.inl ⟨rfl, hs⟩)
    | some x =>
      obtain ⟨e, k⟩ := x
      rw [hw, Option.map_some, Option.map_eq_some_iff] at ec
      obtain ⟨⟨e', k'⟩, hw', rfl⟩ := ec
      rw [answer_reply ρ S _ r held off ha hw, answer_reply ρ S _ r held off ha' hw']
      by_cases hr : y.1.Admits c a e' r
      swap
      · rw [if_neg hr, if_neg (mt (hs.1.admits t).1 hr)]; exact .pure (.inl ⟨rfl, hs.1.drop ha ha', hs.2⟩)
      rw [if_pos hr, if_pos ((hs.1.admits t).2 hr), lawU_bind, lawU_bind, t.dg]
      unfold World.fourFor
      by_cases e4 : e' = some .four
      · rw [if_pos e4, if_pos e4]
        refine (C.four _ _ _ _ _ _ _ hs.1 hs.2).bind fun x hx x' _ ⟨eg, hl, hz⟩ => ?_
        rw [← eg]
        rcases fourth_of_law hx with ⟨_, e⟩ | ⟨_, e⟩ <;>
          exact pair_heard h held off _ ha hw hw' hr (by rw [e]) (by rw [e]; exact hr) hl t hz
      · rw [if_neg e4, if_neg e4, lawU_pure, lawU_pure, PMF.pure_bind, PMF.pure_bind]
        exact pair_heard h held off _ ha hw hw' hr rfl hr hs.1 t hs.2
theorem pair_other {x : Move F} (hx : ∀ c v, x ≠ .pass c v) :
    Joint (step ρ S π i u H U b x y) (step ρ S π i u' H U b' x y') (Along ρ i u u' B) := by
  cases x with
  | base x => exact pair_base C hs x
  | start j t => exact pair_start C hs j t
  | audit c => exact pair_audit hs c
  | coin e d => exact pair_coin C hs e d
  | pass c v => exact absurd rfl (hx c v)
  | reply c r held off => exact pair_reply C h hs c r held off
  | look => exact pair_look hs
end MoulinUnaided.Engine.Shared.Redraw
