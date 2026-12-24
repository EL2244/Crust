import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayEnds
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayOps
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRead
import MoulinMajority.Counted.Proof.Programs.RelayHost
/-! # Run keys, tags and commitments -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
open MoulinMajority.Counted.Programs.Relay (spread)
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable (k : Kit G)

theorem big_of [L : Lends E G k β π] : Big (big β) := by have := L.large; unfold Big big; omega
theorem ev_room {i : ℕ} (h : Ev E v s (store β j p) c m) : Ev E v s (store β j (p + i)) c m :=
  h.as fun _ g => g.mono le_rfl (Nat.le_add_right ..) g.1.cap
abbrev tagCode : Code := let s : Code := .comp .fst (.comp .fst .fst)
  onTag (.comp .snd .fst) (putCode 19 s (ap .put (getCode 19 s) (.pair (.pair .snd (.comp .snd .fst)) (.num 1)))) s
theorem ev_tag {e : ℕ ⊕ Bytes} {y : Bytes} (h : Ev E v s (store β j p) c m) (h' : Ev E v e secret c' m') (h'' : Ev E v y (sized b) c'' m'') :
    Ev E v { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, y) } (store β j p) (.comp tagCode (.pair (.pair c c') c''))
      (m + m' + 1 + m'' + 1 + (2 * b + 700) + 1) := by
  refine ((h.two h').two h'').comp ?_
  rintro _ ⟨_, t, rfl, ⟨w, u, rfl, h, h'⟩, h''⟩
  have S (a : Val) : Ev E (pair (pair (pair w u) t) a) s (store β j p) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, h, le_rfl⟩
  refine (Ev.caseSum (fun e : ℕ ⊕ Bytes => ({ s with tagged := s.tagged ++ e.getLeft?.toList.map (·, y) } : HiddenStore G)) (Ev.soFar h')
    (m' := 2 * b + 660) (m'' := 5) (fun a => ?_) fun a => (S _).as fun _ g => by simpa using g).le (by omega)
  have K : Ev E (pair (pair (pair w u) t) a.w) (a.a, y) (sized (b + 293)) (.pair .snd (.comp .snd .fst)) 5 :=
    ⟨_, _, rfl, ⟨by rw [a.ok.1, h''.1]; rfl, by have := a.ok.2; have := h''.2; change a.w.size + t.size + 1 ≤ _; omega⟩, le_rfl⟩
  have T := Ev.insert (s := s.tagged) (s' := s.tagged ++ [(a.a, y)]) ((ev_slot 19 (S a.w)).as fun _ => id) K (by simp [or_comm])
  have U := ev_put 19 (ev_begin { s with tagged := s.tagged ++ [(a.a, y)] } (S a.w)) (T.as fun _ => id)
  exact (ev_done U { h.1 with } h.2.1).le (by omega)
theorem tag_made : Made 15000 (Light k (· matches .tag ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w hx hv hu h r => ?_, ?_⟩
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i, y⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases hx
    obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := hv
    have : Has _ z u := ⟨hu⟩; have : Has _ z.s w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has (strings (big β) 8) y u₂ := ⟨h₂⟩
    have g := big_of (E := E) k; have := g.1
    simp only [direct, HiddenStore.answer, via_map, via_prf hu.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair u w) u₁) u₂) (c' := spread 2) (k := 15) (e := rfl)
      apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro t ht
      have : Has _ y t := ⟨ht⟩
      apply exKeep (Ev.want (e := z.s.pairs.getD i (.inr [])) (r := secret))
      generalize z.s.pairs.getD i (.inr []) = e
      intro a ha
      have : Has _ e a := ⟨ha⟩
      apply exMap (r := front) (r' := Cost.both (sized 520) (store β j (p + 4))) (ex_prf inferInstance inferInstance inferInstance inferInstance (by omega))
      exact fun o => ev_both (r := sized 520) ((ev_half (ev_snd o.ok)).as fun _ => sized_le (by decide))
        (ev_room (ev_tag (s := z.s) inferInstance inferInstance inferInstance))
    · simp only [lay, Bool.false_eq_true, if_false]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made 15000 (Light k (· matches .check ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w hx hv hu h r => ?_, ?_⟩
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i, y, τ⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases hx
    obtain ⟨u₁, u₂, u₃, rfl, h₁, h₂, h₃⟩ := hv
    have : Has _ z u := ⟨hu⟩; have : Has _ z.s w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has (strings (big β) 8) y u₂ := ⟨h₂⟩
    have : Has (sized (big β)) τ u₃ := ⟨sized_le (by unfold big; omega) h₃⟩
    have g := big_of (E := E) k; have := g.1
    simp only [direct, HiddenStore.answer, via_ite, via_pure, via_map, via_prf hu.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair u w) u₁) u₂) u₃) (c' := spread 3) (k := 25) (e := rfl)
      apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro t ht
      have : Has _ y t := ⟨ht⟩
      apply exKeep (Ev.want (e := z.s.pairs.getD i (.inr [])) (r := secret))
      generalize z.s.pairs.getD i (.inr []) = e
      intro a ha
      have : Has _ e a := ⟨ha⟩
      apply exIte (r := Cost.both (sized 2) (store β j (p + 4))) (Ev.test (p := e.elim (fun c => c ∉ z.s.shownPairs.map (·.1) ∧ (c, y) ∉ z.s.tagged) fun _ => False)
        inferInstance (by cases e <;> simp))
      · exact fun _ => exPure (ev_both evCode (ev_room inferInstance))
      · intro _
        apply exMap (r := front) (ex_prf inferInstance inferInstance inferInstance inferInstance (by omega))
        intro o
        have := ev_half (E := E) (v := pair (pair (pair (pair (pair (pair (pair u w) u₁) u₂) u₃) t) a) o.w) (ev_snd o.ok)
        exact ev_both evCode (ev_room inferInstance)
    · simp only [lay, Bool.false_eq_true, if_false]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem commit_made : Made 17000 (Light k (· matches .commitHash ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w hx hv hu h r => ?_, ?_⟩
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i, o, y⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases hx
    obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := hv
    have : Has _ z u := ⟨hu⟩; have : Has _ z.s w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has (strings (big β) 8) y u₂ := ⟨h₂⟩
    have : Has (sized 2) o (code o) := ⟨rfl, Small.out o⟩
    have g := big_of (E := E) k; have := g.1; have := g.2
    simp only [direct, HiddenStore.answer, via_map, via_g hu.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair u w) u₁) (code o)) u₂) (c' := spread 3) (k := 25) (e := rfl)
      apply exMap (r := front) (ex_g inferInstance inferInstance inferInstance (ev_parts inferInstance g) (by omega) (by omega))
      exact fun a => ev_both ((ev_snd a.ok).comp (reads_made.spec E _)) (ev_room inferInstance)
    · simp only [lay, Bool.false_eq_true, if_false]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem made_made : Made 800 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) (x : ℕ × Bytes) (e : ℕ) w u y, store β j p s w → entry β x u →
    u = pair u.fst u.snd → hid e y → x.1 < s.cts.length → s.made.length < j →
    Ev E (pair w (pair u y)) { s with made := s.made ++ [(x, e)] } (store β j (p + 2)) g (4 * big β + 2 ^ 15) := by
  apply Exists.intro; refine ⟨fun G E β j p s x e w u y h h' q h'' l r => ?_, ?_⟩
  · have S : Ev E (pair w (pair u y)) s _ .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have X : Ev E (pair w (pair u y)) x (sized (big β + 2 ^ 12 + 293)) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨by
      change u = pair (code x.1) (code x.2); rw [q]; exact congrArg₂ pair h'.1.1 h'.2.1, by
      have := h'.1.2; have := h'.2.2; change u.size ≤ _; rw [q]; simp only [Val.size]; omega⟩, le_rfl⟩
    have Y : Ev E (pair w (pair u y)) e _ (.comp .snd .snd) 3 := ⟨_, _, rfl, h'', le_rfl⟩
    have D : Ev E (pair w (pair u y)) (some ((s.made.lookup x).getD e)) (maybe hid) _ _ := Ev.want
    have add (a) : madeOf { s with made := s.made ++ [(x, e)] } a = madeOf s a ++ if Ends s a x.1 then [(x, e)] else [] := by
      change (s.made ++ [(x, e)]).filter (Ends s a ·.1.1) = _
      rw [List.filter_append, List.filter_singleton]; split_ifs with o <;> simp [o, madeOf]
    have A := ev_write (g' := fun a => (s.made ++ [(x, e)]).lookup a) ((ev_slot 18 S).as (e' := fun a => s.made.lookup a) fun _ => id) X D
      fun a => lookup_add ..
    have B := ev_ends (g' := fun a => (madeOf { s with made := s.made ++ [(x, e)] } a).reverse) (y := (x, e)) (n := x.1) S
      ((ev_slot 31 S).as (e' := fun a => (madeOf s a).reverse) fun _ => id) (c'' := .comp .fst (.comp .fst .snd)) (m'' := 5) ⟨_, _, rfl, h'.1, le_rfl⟩
      (ev_snd ⟨h', h''⟩) fun a => by rw [add]; split_ifs <;> simp
    refine (ev_done (ev_put 31 (ev_put 18 (ev_begin { s with made := s.made ++ [(x, e)] } S) (A.as fun _ => id)) (B.as fun _ => id))
      { h.1 with few := ⟨h.1.few.1, by simpa using r⟩, made := fun a o => (List.mem_append.1 o).elim (h.1.made a) fun o => by rw [List.mem_singleton.1 o]; exact l }
      ((weight_ends (s := s) (s' := { s with made := s.made ++ [(x, e)] }) x.1 1 0 none rfl fun a => ?_).trans (Nat.add_le_add_right h.2.1 2))).le (by omega)
    unfold mass; rw [add]
    change (encsOf s a).length + (edgesOf s a).length + _ + (ownedBy s.pairs s.pairsOf a).length + (ownedBy s.names s.namesOf a).length +
      ((s.unopened a).map _).sum ≤ _
    split_ifs <;> simp <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem run_made : Made 20000 (Light k (· matches .run ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w hx hv hu h r => ?_, ?_⟩
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i, y⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases hx
    obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := hv
    have : Has _ z u := ⟨hu⟩; have : Has _ z.s w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has (strings (big β) 8) y u₂ := ⟨h₂⟩
    have g := big_of (E := E) k; have := g.1
    let add (e : ℕ ⊕ Bytes) : HiddenStore G := { z.s with names := z.s.names ++ [e], namesOf := z.s.namesOf ++ [z.s.pairsOf.getD i none] }
    have few : ∀ c, z.s.pairs.getD i (.inr []) = .inl c → c < z.s.cts.length := fun c e => h.1.pairs c (by
      rw [List.getD_eq_getElem?_getD] at e
      cases o : z.s.pairs[i]? <;> rw [o] at e <;> cases e
      exact List.mem_of_getElem? o)
    have D : direct k (.run i y) z = (z.s.pairs.getD i (.inr [])).elim (fun c => if c ∈ z.s.shownPairs.map (·.1) then
        (fun a => (z.s.names.length, add (.inr (a.read 0 64)))) <$> Stored.own z.s z.m (1, c, label "run", encode y)
        else let e := (z.s.made.lookup (c, encode y)).getD z.s.names.length
          pure (z.s.names.length, { add (.inl e) with made := z.s.made ++ [((c, encode y), e)] }))
        fun a => (fun a => (z.s.names.length, add (.inr (a.read 0 64)))) <$> z.prf 1 (.inr a) (label "run") (encode y) := by
      simp only [direct, HiddenStore.answer]
      cases z.s.pairs.getD i (.inr []) <;> simp only [Sum.elim_inl, Sum.elim_inr, via_map, via_ite, via_pure]
      · split_ifs
        exacts [by rw [← via_own hu.filled, Functor.map_map]; rfl, rfl]
      · rw [← via_prf hu.filled, Functor.map_map]; rfl
    rw [D]
    apply exLe
    · apply Ex.after (u := pair (pair (pair u w) u₁) u₂) (c' := spread 2) (k := 15) (e := rfl)
      apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro t ht
      have : Has _ y t := ⟨ht⟩
      apply exSum (r' := Cost.both cnt (store β j (p + 4))) (r := fun c a => hid c a ∧ c < z.s.cts.length) (s := sized 520)
        ((Ev.want (e := z.s.pairs.getD i (.inr [])) (r := secret)).as fun _ o => by
          generalize z.s.pairs.getD i (.inr []) = e at *; cases e; exacts [⟨o.1, o.2, few _ rfl⟩, o])
      · intro c
        have : Has hid c.a c.w := ⟨c.ok.1⟩
        apply exIte inferInstance
        · intro _
          apply exMap (r := front) (ex_own inferInstance Ev.wantCode (by norm_num [wd_eq, size_lit]; omega))
          exact fun a => ev_both evCode (ev_room (i := 3) (ev_name inferInstance (ev_open (ev_first (ev_snd a.ok))) inferInstance r.2.2.2.1))
        · intro _
          apply exPure
          apply Ev.keep (Ev.want (e := (z.s.made.lookup (c.a, y)).getD z.s.names.length) (r := hid))
          generalize (z.s.made.lookup (c.a, y)).getD z.s.names.length = e
          intro a ha
          have : Has _ e a := ⟨ha⟩
          refine ev_both evCode (ev_room (i := 1) (((ev_name (s := z.s) (e := .inl e) (o := z.s.pairsOf.getD i none) inferInstance (ev_hid inferInstance) inferInstance r.2.2.2.1).two
            (((Ev.want (e := c.a) (r := hid)).two (Ev.want (e := y) (r := sized (big β + 2 ^ 12)))).two (ev_snd ha))).comp
            (c' := made_made.code) (m' := 4 * big β + 2 ^ 15) ?_))
          rintro _ ⟨_, _, rfl, o₁, _, _, rfl, ⟨_, _, rfl, o₂, o₃⟩, o₄⟩
          exact made_made.spec G E β j _ _ (c.a, y) e _ _ _ o₁ ⟨o₂, o₃⟩ rfl o₄ c.ok.2 r.2.2.2.2.2.2
      · intro a
        apply exMap (r := front) (ex_prf inferInstance (ev_open (ev_snd a.ok)) inferInstance inferInstance (by omega))
        exact fun a => ev_both evCode (ev_room (i := 3) (ev_name inferInstance (ev_open (ev_first (ev_snd a.ok))) inferInstance r.2.2.2.1))
    · simp only [lay, Bool.false_eq_true, if_false]
      conv_lhs => norm_num only [wd_eq, size_lit, Nat.size_one]
      omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
