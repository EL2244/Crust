import Common.Tools.Mean
import MoulinHelped.Adaptive.Proof.WrapLateMove
/-! # Streams between parties outside C may be drawn late -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {P P' : SessionId G → Prop} {L L₀ : List (SessionId G × Table G)} {w : World G} {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G}
  {I : SessionId G} {x : Act G} {t : τ} {b : Bool}

/-! ## Drawing again -/
/-- The streams between parties outside C are drawn again in each session where P fails. -/
def redraw (C : Finset (Party G)) (P : SessionId G → Prop) : List (SessionId G × Table G) → PMF (List (SessionId G × Table G))
  | [] => PMF.pure []
  | y :: l => (if P y.1 then PMF.pure y.2 else (unif (Table G)).map (merge C y.2)).bind fun T => (redraw C P l).map ((y.1, T) :: ·)
theorem redraw_like : ∀ L₀ L, L ∈ (redraw C P L₀).support → Like C P L₀ L
  | [], L, h => by cases (PMF.mem_support_pure_iff _ _).1 h; exact .nil
  | y :: l, L, h => by
    obtain ⟨T, hT, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨l', hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine .cons ⟨rfl, fun a b hab => ?_⟩ (redraw_like l l' hl)
    split_ifs at hT with hP
    · cases (PMF.mem_support_pure_iff _ _).1 hT; rfl
    · obtain ⟨T', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
      exact if_pos (hab.resolve_left hP)
theorem redraw_congr : ∀ L₀ : List (SessionId G × Table G), (∀ I ∈ L₀.map (·.1), P I ↔ P' I) → redraw C P L₀ = redraw C P' L₀
  | [], _ => rfl
  | y :: l, h => by
    rw [redraw, redraw, redraw_congr l fun I hI => h I (List.mem_cons_of_mem _ hI), propext (h y.1 List.mem_cons_self)]
theorem merge_unif : (unif (Table G)).bind (fun T => (unif (Table G)).map (merge C T)) = unif (Table G) := by
  let e : Table G × Table G ≃ Table G × Table G :=
    { toFun y := (merge C y.1 y.2, merge C y.2 y.1), invFun y := (merge C y.1 y.2, merge C y.2 y.1)
      left_inv y := Prod.ext (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl)
      right_inv y := Prod.ext (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) }
  have fst : (unif (Table G × Table G)).map Prod.fst = unif (Table G) := by
    rw [Common.unif_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _)
  refine Eq.trans ?_ fst
  rw [← Common.unif_map_equiv e, PMF.map_comp, Common.unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl
theorem avg_seq {α β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem avg_swap {α β : Type} (p : PMF α) (p' : PMF β) (f : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => f a b) = avg p' fun b => avg p fun a => f a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..
theorem redraw_new : (unif (Table G)).bind (fun T => redraw C P ((I, T) :: L₀)) =
    (redraw C P L₀).bind fun L => (unif (Table G)).map fun T => (I, T) :: L := by
  have e : (unif (Table G)).bind (fun T => if P I then PMF.pure T else (unif (Table G)).map (merge C T)) = unif (Table G) := by
    split_ifs
    exacts [PMF.bind_pure _, merge_unif]
  simp only [redraw]
  rw [← PMF.bind_bind, e]
  exact PMF.bind_comm _ _ _
theorem lookup_absent (h : I ∉ L₀.map (·.1)) : L₀.lookup I = none := by
  rw [List.lookup_eq_none_iff]
  exact fun y hy => bne_iff_ne.2 fun e => h (e ▸ List.mem_map_of_mem hy)
theorem not_mem_of_lookup (h : L₀.lookup I = none) : I ∉ L₀.map (·.1) := fun e => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e
  exact bne_iff_ne.1 (List.lookup_eq_none_iff.1 h y hy) rfl
theorem redraw_open {T : Table G} (hP : ¬ P I) (hP' : ∀ J, P' J ↔ P J ∨ J = I) : ∀ L₀ : List (SessionId G × Table G), (L₀.map (·.1)).Nodup →
    L₀.lookup I = some T → redraw C P L₀ = (unif (Table G)).bind fun T' => redraw C P' (L₀.map fun y => if y.1 = I then (I, merge C T T') else y)
  | [], _, h => nomatch h
  | (J, T₀) :: l, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : J = I
    · subst e
      rw [List.lookup_cons_self] at h
      cases h
      have k (T' : Table G) : (l.map fun y => if y.1 = J then (J, merge C T T') else y) = l :=
        (List.map_congr_left fun y hy => if_neg fun e : y.1 = J => nd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hy)).trans (List.map_id l)
      have k' : redraw C P' l = redraw C P l :=
        redraw_congr l fun I hI => (hP' I).trans (or_iff_left fun e => nd.1 (e ▸ hI))
      simp only [List.map_cons, if_true, k, redraw, if_neg hP, if_pos ((hP' J).2 (.inr rfl)), PMF.pure_bind, k', PMF.bind_map]
      rfl
    · have : (I == J) = false := beq_false_of_ne (Ne.symm e)
      simp only [List.lookup_cons, this] at h
      simp only [List.map_cons, if_neg e, redraw, redraw_open hP hP' l nd.2 h, PMF.map_bind, propext ((hP' J).trans (or_iff_left e))]
      exact PMF.bind_comm _ _ _

/-! ## One act -/
/-- A party outside C has its streams in session I once the act x is answered. -/
def Reads (C : Finset (Party G)) (x : Act G) (z : Stand G) (I : SessionId G) : Prop :=
  Read C z.w I ∨ ∃ c r p, x = .move (.reply c r p) ∧ Opens C z c r p I
theorem read_put {a a' : PrepRun G} {W : World G} (ha : w.runs[c]? = some a) (e : W.runs = w.runs.set c a') (hp : a'.party = a.party)
    (hs : ∀ I, a.transcript.sid = some I → a'.transcript.sid = some I) :
    Read C W I ↔ Read C w I ∨ a.party ∉ C ∧ a'.transcript.sid = some I := by
  have lt : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  constructor
  · rintro ⟨y, hy, k, s⟩
    rcases List.mem_or_eq_of_mem_set (e ▸ hy) with hy | rfl
    exacts [.inl ⟨y, hy, k, s⟩, .inr ⟨hp ▸ k, s⟩]
  · have m : a' ∈ W.runs := e ▸ List.mem_set lt a'
    rintro (⟨y, hy, k, s⟩ | ⟨k, s⟩)
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
      by_cases h : c = n
      · subst h
        cases ha.symm.trans hn
        exact ⟨a', m, hp ▸ k, hs I s⟩
      · exact ⟨y, List.mem_of_getElem? (by rw [e, List.getElem?_set_ne h]; exact hn), k, s⟩
    · exact ⟨a', m, hp ▸ k, s⟩
theorem read_same {a a' : PrepRun G} {W : World G} (ha : w.runs[c]? = some a) (e : W.runs = w.runs.set c a') (hp : a'.party = a.party)
    (hs : a'.transcript = a.transcript) : Read C W I ↔ Read C w I :=
  (read_put ha e hp fun _ h => hs ▸ h).trans (or_iff_left_of_imp fun h => ⟨a, List.mem_of_getElem? ha, h.1, hs ▸ h.2⟩)
theorem took_sid {a : PrepRun G} (h : a.transcript.sid = some I) : (took a r).transcript.sid = some I := by
  obtain ⟨j, ⟨t, past⟩, _⟩ := a
  cases past with
  | nil => cases h
  | cons y l => rw [← h]; unfold took Transcript.sid; dsimp only; rw [List.getLast?_cons_cons]
theorem read_step {y} (hy : y ∈ (K.host g C x (z, t)).support) : Read C y.2.1.w I ↔ Reads C x z I := by
  let _ := Bad.of z.fallen
  have no {x : Act G} (h : ∀ c r p, x ≠ .move (.reply c r p)) : Read C z.w I ↔ Reads C x z I :=
    (or_iff_left fun ⟨c, r, p, e, _⟩ => h c r p e).symm
  have same (x : Move G) (h : ∀ c r p, x ≠ .reply c r p) (k : ∀ μ : Mode G Id, (answer Task.plan μ x z.w).2 = z.w) {y}
      (hy : y ∈ (K.through g C x (z, t)).support) : Read C y.2.1.w I ↔ Reads C (.move x) z I := by
    obtain ⟨μ, e⟩ := (through_moves x y hy).2.2
    rw [show y.2.1.w = z.w from (congrArg Prod.snd e).symm.trans (k μ)]
    exact no fun c r p e => h c r p (by cases e; rfl)
  match x with
  | .fall j =>
    rw [host_fall hy, ← no (x := .fall j) nofun]
    split_ifs
    · exact ⟨fun ⟨a, ha, e⟩ => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact ⟨b, hb, e⟩,
        fun ⟨a, ha, e⟩ => ⟨z.leave j a, List.mem_map_of_mem ha, e⟩⟩
    · rfl
  | .move (.start j t') =>
    cases (PMF.mem_support_pure_iff _ _).1 hy
    rw [← no (x := .move (.start j t')) nofun]
    split_ifs
    · refine ⟨fun ⟨a, ha, e⟩ => ?_, fun ⟨a, ha, e⟩ => ⟨a, List.mem_append_left _ ha, e⟩⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact ⟨a, ha, e⟩
      · cases List.mem_singleton.1 ha; cases e.2
    · rfl
  | .move (.online (.sign c ts msg)) =>
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact no nofun
  | .move .look => exact same .look nofun (fun _ => rfl) hy
  | .move (.online (.ora o)) => exact same (.online (.ora o)) nofun (fun _ => rfl) hy
  | .move (.online (.next c r p)) => exact same (.online (.next c r p)) nofun (fun _ => rfl) hy
  | .move (.online .look) => exact same (.online .look) nofun (fun _ => rfl) hy
  | .move (.online (.peek c r)) => exact same (.online (.peek c r)) nofun (fun _ => rfl) hy
  | .move (.online (.fastSign c ts msg v)) => rw [(brief_form (z := (z, t)) true c ts msg v y hy).2.1]; exact no nofun
  | .move (.online (.fastNext c r v)) => rw [(onward_form (z := (z, t)) true c r v y hy).2.1]; exact no nofun
  | .move (.abort c) =>
    obtain ⟨μ, e⟩ := (through_moves (.abort c) y hy).2.2
    rw [← no (x := .move (.abort c)) nofun, show y.2.1.w = _ from (congrArg Prod.snd e).symm, answer_stop]
    rcases ha : z.w.runs[c]? with _ | a
    · rfl
    · exact read_same (a' := { a with wait := none }) ha rfl rfl rfl
  | .move (.reply c r p) =>
    obtain ⟨μ, e⟩ := (through_moves (.reply c r (z.names c p)) y hy).2.2
    rw [show y.2.1.w = _ from (congrArg Prod.snd e).symm]
    have stop (h : ∀ q, hearsAt z c r (z.names c p) ≠ some (.inr q)) : Read C z.w I ↔ Reads C (.move (.reply c r p)) z I :=
      (or_iff_left fun ⟨_, _, _, e, o⟩ => by cases e; obtain ⟨a, -, -, ⟨q, hq⟩, -⟩ := o; exact h q hq).symm
    rcases hh : z.w.hears c r (z.names c p) with _ | (v | q)
    · rw [answer_reply_none _ μ z.w hh]
      exact stop fun q e => by cases hh.symm.trans e
    · obtain ⟨a, ha⟩ := hears_inl hh
      rw [answer_reply_word _ μ z.w ha hh]
      exact (read_same (a' := { a with wait := none }) ha rfl rfl rfl).trans (stop fun q e => by cases hh.symm.trans e)
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      rw [answer_reply_id μ ha hh]
      have k : (z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩).runs = z.w.runs := by
        unfold World.drawn; split
        · split_ifs <;> rfl
        · rfl
      have k' := (settle_form (c := c) (W := z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (b := heard a r (z.names c p)
        (if Draws a then μ.dither (z.w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) μ q).1
      rw [k] at k'
      have s (W b) : (finish W b q).transcript = b.transcript := by cases q <;> rfl
      rw [read_put ha k' (by cases q <;> rfl) fun I h => by rw [s]; exact took_sid h, s]
      refine ⟨fun h => Classical.byCases .inl fun n => .inr ⟨c, r, p, rfl, a, ha, (h.resolve_left n).1, ⟨q, hh⟩, (h.resolve_left n).2, n⟩,
        Or.imp_right fun ⟨_, _, _, e, o⟩ => ?_⟩
      cases e
      obtain ⟨a', ha', k, -, hI, -⟩ := o
      cases ha.symm.trans ha'
      exact ⟨k, hI⟩

theorem Like.refl (L : List (SessionId G × Table G)) : Like C P L L := List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩
variable (V : x.Reply × (Stand G × τ) × Bool → ℝ≥0∞)
/-- The mean of V over the streams that have not been read. -/
def spread (C : Finset (Party G)) (V : x.Reply × (Stand G × τ) × Bool → ℝ≥0∞) (y : x.Reply × (Stand G × τ) × Bool) : ℝ≥0∞ :=
  avg (redraw C (Read C y.2.1.1.w) y.2.1.1.w.tables) fun L => V (y.1, (tabled y.2.1.1 L, y.2.1.2), y.2.2)
theorem step_ready (fine : K.Fine g C) (ok : Primed C (Reads C x z) z x) :
    avg (redraw C (Reads C x z) z.w.tables) (fun L => avg (flagged (K.host g C) x ((tabled z L, t), b)) V) =
      avg (flagged (K.host g C) x ((z, t), b)) (spread C V) := by
  have keep : ∀ y ∈ (K.host g C x (z, t)).support, y.2.1.w.tables = z.w.tables := fun y hy => by
    have := host_like fine (Like.refl z.w.tables) (fun _ => .inl) ok t
    rw [show K.host g C x (z, t) = _ from this] at hy
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rfl
  have rd : ∀ y ∈ (K.host g C x (z, t)).support, Read C y.2.1.w = Reads C x z := fun y hy => funext fun I => propext (read_step hy)
  rw [avg_congr_on (F' := fun L => avg (K.host g C x (z, t)) fun y => V (y.1, (tabled y.2.1 L, y.2.2), b || decide (z.Spoils y.2.1))) fun L hL => ?_,
    avg_swap, flagged, avg_map]
  · exact avg_congr_on fun y hy => by simp only [spread, comp, rd y hy, keep y hy]
  · have h := redraw_like _ _ hL
    rw [flagged, avg_map]
    erw [host_like fine h (fun _ => .inl) ok t]
    rw [avg_map]
    refine avg_congr_on fun y hy => ?_
    simp only [comp, spoils_like (z := z) (L' := L) (P := Reads C x z) (keep y hy ▸ h) fun I e => rd y hy ▸ e]
theorem flagged_draws {a : PrepRun G} {q} (ha : z.w.runs[c]? = some a) (hq : hearsAt z c r (z.names c p) = some (.inr q))
    (hI : (took a r).transcript.sid = some I) (hl : z.w.tables.lookup I = none) (V) : avg (flagged (K.host g C) (.move (.reply c r p)) ((z, t), b)) V =
      avg (unif (Table G)) fun T => avg (flagged (K.host g C) (.move (.reply c r p)) ((tabled z ((I, T) :: z.w.tables), t), b)) V := by
  rw [flagged, host_draws ha hq hI hl, PMF.map_bind, avg_bind]
  rfl
theorem ready_at {a : PrepRun G} (ha : z.w.runs[c]? = some a) (hI : (took a r).transcript.sid = some I) (hl : (L.lookup I).isSome) :
    Primed C (Reads C (.move (.reply c r p)) z) (tabled z L) (.move (.reply c r p)) := by
  intro a' ha' q hq J hJ
  cases ha.symm.trans ha'
  cases hI.symm.trans hJ
  exact ⟨hl, fun k => Classical.byCases .inl fun n => .inr ⟨c, r, p, rfl, a, ha, k, ⟨q, hq⟩, hI, n⟩⟩
/-- A reply that draws the streams of its session. -/
theorem step_new (fine : K.Fine g C) {a : PrepRun G} {q} (ha : z.w.runs[c]? = some a) (hq : hearsAt z c r (z.names c p) = some (.inr q))
    (hI : (took a r).transcript.sid = some I) (hl : z.w.tables.lookup I = none) (V) :
    avg (redraw C (Reads C (.move (.reply c r p)) z) z.w.tables) (fun L => avg (flagged (K.host g C) (.move (.reply c r p)) ((tabled z L, t), b)) V) =
      avg (unif (Table G)) fun T => avg (flagged (K.host g C) (.move (.reply c r p)) ((tabled z ((I, T) :: z.w.tables), t), b)) (spread C V) := by
  have e (T : Table G) := step_ready (z := tabled z ((I, T) :: z.w.tables)) (t := t) (b := b) V fine
    (ready_at (p := p) ha hI (by rw [List.lookup_cons_self]; rfl))
  simp only [← e]
  refine Eq.trans ?_ (avg_seq (unif (Table G)) (fun T => redraw C (Reads C (.move (.reply c r p)) z) ((I, T) :: z.w.tables))
    fun L => avg (flagged (K.host g C) (.move (.reply c r p)) ((tabled z L, t), b)) V)
  rw [redraw_new, avg_seq]
  refine avg_congr_on fun L hL => ?_
  rw [avg_map]
  refine flagged_draws (z := tabled z L) ha hq hI ?_ V
  have := ((redraw_like _ _ hL).lookup I).1
  rwa [hl, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
theorem step_late (fine : K.Fine g C) (nd : (z.w.tables.map (·.1)).Nodup) (ok : ∀ j, x = .fall j → z.May j → j ∈ C) :
    avg (redraw C (Read C z.w) z.w.tables) (fun L => avg (flagged (K.host g C) x ((tabled z L, t), b)) V) =
      avg (flagged (K.lazy g C) x ((z, t), b)) (spread C V) := by
  have split : avg (flagged (K.lazy g C) x ((z, t), b)) (spread C V) =
      avg (fresh C x z) fun y => avg (flagged (K.host g C) x ((y, t), b)) (spread C V) := by
    rw [flagged, Kit.lazy, PMF.map_bind, avg_bind]
    refine avg_congr_on fun y hy => ?_
    rw [fresh_keeps hy]
    rfl
  rw [split]
  by_cases o : ∃ c r p I, x = .move (.reply c r p) ∧ Opens C z c r p I
  · obtain ⟨c, r, p, I', rfl, o'⟩ := o
    have h : ∃ I, Opens C z c r p I := ⟨I', o'⟩
    rw [fresh, dif_pos h]
    obtain ⟨a, ha, hC, ⟨q, hq⟩, hI, hr⟩ := h.choose_spec
    generalize h.choose = I at hI hr ⊢
    have hP (J) : Reads C (.move (.reply c r p)) z J ↔ Read C z.w J ∨ J = I := by
      refine or_congr_right' fun n => ⟨fun ⟨_, _, _, e, o⟩ => ?_, fun e => ⟨c, r, p, rfl, a, ha, hC, ⟨q, hq⟩, e ▸ hI, n⟩⟩
      cases e
      obtain ⟨a', ha', -, -, hJ, -⟩ := o
      cases ha.symm.trans ha'
      exact Option.some.inj (hJ.symm.trans hI)
    rcases hl : z.w.tables.lookup I with _ | T
    · rw [redraw_congr (P' := Reads C (.move (.reply c r p)) z) _ fun J hJ =>
        ((hP J).trans (or_iff_left fun e => not_mem_of_lookup hl (e ▸ hJ))).symm, step_new fine ha hq hI hl]
      conv_lhs => rw [← merge_unif (C := C)]
      simp only [Option.elim, bind, pure, avg_seq, avg_pure, avg_map, comp_def, retable, hl, Option.isSome_none, Bool.false_eq_true, if_false]
    · rw [redraw_open hr hP _ nd hl, avg_seq]
      simp only [Option.elim, bind, pure, avg_seq, avg_pure, retable, hl, Option.isSome_some, if_true]
      refine avg_congr_on fun T' _ => ?_
      refine step_ready (z := tabled z (z.w.tables.map fun y => if y.1 = I then (I, merge C T T') else y)) V fine (ready_at ha hI ?_)
      have := ((like_retable (C := C) (P := fun _ => False) T' nd hl id).lookup I).1
      simpa only [retable, hl, Option.isSome_some, if_true] using this
  · have hf : fresh C x z = PMF.pure z := by
      unfold fresh
      split
      · exact dif_neg fun ⟨I, h⟩ => o ⟨_, _, _, I, rfl, h⟩
      · rfl
    have hP : Read C z.w = Reads C x z := funext fun I => propext (or_iff_left fun ⟨c, r, p, e, h⟩ => o ⟨c, r, p, I, e, h⟩).symm
    rw [hf, avg_pure, hP]
    by_cases k : Primed C (Reads C x z) z x
    · exact step_ready V fine k
    · match x with
      | .fall j => exact (k (ok j rfl)).elim
      | .move (.reply c r p) =>
        simp only [Primed, Has, not_forall] at k
        obtain ⟨a, ha, q, hq, I, hI, k⟩ := k
        rcases hl : z.w.tables.lookup I with _ | T
        · rw [step_new fine ha hq hI hl, flagged_draws ha hq hI hl]
        · exact (k (ready_at (L := z.w.tables) ha hI (by rw [hl]; rfl) a ha q hq I hI)).elim
      | .move (.start ..) | .move (.abort _) | .move .look | .move (.online _) => exact (k trivial).elim

/-! ## All acts -/
omit V
section
variable {α : Type} (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
include h0
theorem val_out {h : Falling G (Stand G × τ)} (grows : ∀ x z, ∀ y ∈ (h x z).support, z.1.fallen ⊆ y.2.1.fallen) (A : Prog (Act G) Act.Reply α) :
    ∀ z : (Stand G × τ) × Bool, ¬ z.1.1.fallen ⊆ C → val (flagged h) (fun o z => if z.2 = false then pay o z.1 else 0) A z = 0 := by
  induction A with
  | ret o =>
    intro z hz
    rw [val_ret]
    split_ifs
    · exact _root_.by_contra fun e => hz (h0 o _ e).le
    · rfl
  | draw q k ih => intro z hz; rw [val_draw]; simp only [ih _ z hz, avg_const]
  | ask x k ih =>
    intro z hz
    rw [val_ask, avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ih _ _ fun s => hz ((grows x _ v hv).trans s)
theorem late_val (S : Set K g C)
    (hp : ∀ o (z : Stand G) w t, w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map (fun a => (a.party, a.transcript.task)) →
      pay o ({ z with w := w }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α) : ∀ (z : Stand G) t b, z.Sane →
    avg (redraw C (Read C z.w) z.w.tables) (fun L => val (flagged (K.host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((tabled z L, t), b)) =
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((z, t), b) := by
  induction A with
  | ret o =>
    intro z t b _
    simp only [val_ret]
    rw [avg_congr_on (F' := fun _ => if b = false then pay o (z, t) else 0) fun L _ => by rw [hp o z (withT z.w L) t rfl], avg_const]
  | draw q k ih =>
    intro z t b hz
    simp only [val_draw]
    rw [avg_swap]
    exact avg_congr_on fun y _ => ih y z t b hz
  | ask x k ih =>
    intro z t b hz
    simp only [val_ask]
    by_cases ok : ∀ j, x = .fall j → z.May j → j ∈ C
    · rw [step_late _ S.fine (@World.TidyF.tables G (Bad.of z.fallen) _ _ hz.tidy) ok]
      refine avg_congr_on fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ih _ _ _ _ (lazy_sane S.fit x hz v hv)
    · simp only [not_forall] at ok
      obtain ⟨j, rfl, may, hj⟩ := ok
      have out (z' : Stand G) (e : z'.falls = z.falls) {v} (hv : v ∈ (K.host g C (.fall j) (z', t)).support) : ¬ v.2.1.fallen ⊆ C := by
        rw [host_fall hv, if_pos (show z'.May j by unfold Stand.May Stand.fallen; rw [e]; exact may)]
        exact fun s => hj (s (by rw [Stand.fallen_without]; exact mem_insert_self _ _))
      rw [avg_congr_on (F' := fun _ => 0) fun L _ => ?_, avg_const, avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
      · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        rw [Kit.lazy, fresh] at hv
        · erw [PMF.pure_bind] at hv
          exact val_out pay h0 (fun x z y hy => (lazy_grows x y hy).1) _ _ (out z rfl hv)
        · nofun
      · rw [avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact val_out pay h0 (fun x z y hy => (host_grows x y hy).1) _ _ (out (tabled z L) rfl hv)
end
/-- The late draw does not change the value of a payoff that reads no stream and is 0 unless the final set is C. -/
theorem host_eq_lazy (S : Set K g C) {α : Type} (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
    (hp : ∀ o (z : Stand G) w t, w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map (fun a => (a.party, a.transcript.task)) →
      pay o ({ z with w := w }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α) (t : τ) :
    val (flagged (K.host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) =
      val (flagged (K.lazy g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  rw [← late_val pay h0 S hp A .init t false Stand.sane_init]
  exact (avg_pure [] fun L => val (flagged (K.host g C)) (fun o z => if z.2 = false then pay o z.1 else 0) A ((tabled .init L, t), false)).symm
end MoulinHelped.Adaptive.Wrap
