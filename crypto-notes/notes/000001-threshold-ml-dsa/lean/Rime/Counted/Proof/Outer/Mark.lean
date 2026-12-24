import Rime.Counted.Proof.Outer.MarkMove
import Rime.Counted.Proof.Outer.RelabelCert
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (Under Mid Mark Stage Sent Notes Move hashed wanted markReply markRec settle bare bad marker relay)
open Function (Injective)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {κ : Dues} {v w t : Val} {a j : ℕ}

abbrev runAt (x : Caps) (a : ℕ) : _root_.Cost.Rep (Option (Fin x.ρ.n × Stage x.ρ.n Bytes)) := maybe (both exact (staged a))
def noted (a j : ℕ) : _root_.Cost.Rep (Notes x.ρ x.W Bytes) := fun s t => t.fst = code (α := Fin x.ρ.n → Option (B 2592)) s.vk ∧
  maybe described s.params t.snd.fst ∧ upto j s.runs.length t.snd.snd.fst ∧ table (runAt x a) (fun m : ℕ => s.runs[m]?) t.snd.snd.snd
variable {s : Notes x.ρ x.W Bytes}
theorem noted.up (h : noted a j s t) : noted a (j + 1) s t := ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.trans (Nat.le_succ j)⟩, h.2.2.2⟩
theorem table_put {α : Type} {r : _root_.Cost.Rep α} {f g : ℕ → α} {m : ℕ} {y : α} {u : Val} (h : table r f w) (hy : r y u)
    (e : ∀ i, g i = if i = m then y else f i) : table r g (w.put (num m).path u) := fun i => by
  rw [e, show (code i).path = (num i).path from rfl, get_put]
  by_cases c : i = m
  · rw [if_pos c, if_pos (congrArg num c)]; exact hy
  · rw [if_neg c, if_neg fun e => c (num.inj e)]; exact h i
theorem ran {c : Code} {u u' : Val} {m : ℕ} (e : run E c v = pure (u, m)) (h : u = u') : run E c v = pure (u', m) := h ▸ e
theorem move_ex {y : Model.Move x.ρ x.W} {c : Code} {n : ℕ} (h : run E c v = pure (pair (num 1) (code y), n)) (hb : (code y).size ≤ φ.β) :
    _root_.Cost.Ex E δ (atop E (midPort x φ)) v (Shake.moved y : Marking x _) (moveReply y) (.comp .ask c) (n + φ.β + φ.req + 74) := by
  refine Ex.mono (ex_down (U := midPort x φ) (z := .inl (.inr y)) (a := ()) (s := φ.β + 3) (r := fun _ w => w = pair (num 1) (code y))
    (Ev.by h rfl le_rfl) ?_) (fun _ _ => id) (by simp only [midPort, port]; omega)
  rintro _ rfl
  exact ⟨⟨_, rfl, ⟨rfl, rfl, hb⟩, not_marked⟩, size_tag le_rfl hb⟩
abbrev atPar : Code := .comp .fst (.comp .snd .snd)
abbrev atLen : Code := .comp third .snd
abbrev atRuns : Code := .comp rest .snd
abbrev refuse : Code := .pair (.num 0) .snd
abbrev under' (c : Code) : Code := .comp c .fst
def nameTest (x : Caps) : Code := .ite (.ite atPar (.num 0) (.num 1)) (.ite (.ite (ap .sub (.num 256) (ap .shr (span (.comp .fst body')) (.num 3)))
  (.num 1) (.num 0)) (.comp (keyed_made x).code (.pair (.comp .fst .snd) (.comp .snd body'))) (.num 0)) (.num 0)
def goCode (x : Caps) : Code := .comp (.comp (.comp (.pair (.comp .fst .snd) (.comp (.pair (.comp .fst (.comp .snd .fst)) (.pair (under' atPar) (.pair (under' atLen)
      (ap .put (under' atRuns) (.pair (.comp .fst (under' body')) .snd))))) (.pair (.comp .fst (.comp .fst (.comp .fst .fst)))
        (.pair (.num 1) (.pair (.comp third (.comp .fst (.comp .fst .fst))) (.comp .snd .snd))))))
      (.pair .id (.comp settleCode (.pair (.pair (.comp third (.comp .fst .fst)) (.comp (.comp .snd body') (.comp .fst (.comp .fst .fst)))) .snd))))
      (.pair .id (.comp .ask (.pair (.num 1) (.pair (.num 2) (.pair (.comp (.comp .fst body') (.comp .fst .fst)) .snd))))))
      (.pair .id (.comp (replyCode x) (.pair (under' (.comp .snd atPar)) (.pair third (.pair rest (under' (.comp .snd body')))))))
def deliverCode (x : Caps) : Code := .ite (.comp .fst atPar) (.comp (.ite (.comp .fst .snd)
  (.ite (ap .eq (.comp .fst rest) (.num 2)) (under' refuse) (goCode x)) (under' refuse)) (.pair .id (ap .get atRuns (.comp .fst body')))) refuse
def markMoves (x : Caps) : List Code := [
  .comp (.pair (.num 0) (under' (.ite (nameTest x) (.pair (.comp .fst .snd) (.pair (.pair (.num 1) body') rest)) .snd))) (.pair .id (.comp .ask .fst)),
  .comp (pick (.comp .fst .snd) [under' refuse, .pair (.comp (pick (.comp .fst .snd) [.id, .id, .num 0, .id, .id, .num 0] 0) .snd)
    (under' (.pair (.comp .fst .snd) (.pair atPar (.pair (ap .add atLen (.num 1))
      (ap .put atRuns (.pair atLen (.pair (.num 1) (.pair body' (.pair (.num 0) (.num 0))))))))))] 0) (.pair .id (.comp .ask .fst)),
  deliverCode x,
  .ite (.comp .fst atPar) (.comp (.comp (.pair .snd (.comp .snd (.comp .fst .fst))) (.pair .id (.comp .ask (.pair (.num 1) (.pair (.num 3)
    (.pair (under' (.comp .fst body')) .snd)))))) (.pair .id (.comp (recCode x) (.pair (.comp .snd atPar) (.comp .snd body'))))) refuse,
  .comp (.ite (.comp .fst .snd) (.comp (.pair .snd (.comp .snd (.comp .fst .fst))) (.pair .id (wantCode (under' (.comp .fst body')) (.comp .snd .snd))))
    (under' refuse)) (.pair .id (.comp .ask .fst)),
  andKeep (.comp .ask .fst) .id]
def markHost (x : Caps) : Code := pick (.comp .fst (.comp .snd .fst)) (markMoves x) 0
def Plays (E : Library) (δ : ℝ≥0∞) (φ : Fees) (a : ℕ) (y : Move x.ρ x.W Bytes) (n : ℕ) : Prop := ∀ j s t, j < 2 ^ 290 → (code y).size ≤ a →
  noted a j s t → _root_.Cost.Ex E δ (atop E (midPort x φ)) (pair (pair (num 1) (code y)) t) (relay x.C x.S y s) (both (sized (2 ^ 24)) (noted a (j + 1)))
    (markHost x) n
theorem mark_pick {α : Type} {p : Marking x α} {r : _root_.Cost.Rep α} {c : Code} {n m : ℕ} (k : ℕ) (u : Val) (hc : (markMoves x)[k]? = some c)
    (h : _root_.Cost.Ex E δ (atop E (midPort x φ)) (pair (pair (num 1) (pair (num k) u)) t) p r c n) (hn : n + (k + 1) * (5 + 3 * k.size + 6) ≤ m) :
    _root_.Cost.Ex E δ (atop E (midPort x φ)) (pair (pair (num 1) (pair (num k) u)) t) p r (markHost x) m := (Ex.pick (m := 5) rfl hc h).mono (fun _ _ => id) hn
theorem refused {α : Type} [_root_.Cost.Data α] {y : α} {u : Val} (e : code y = num 0) (h : noted a j s t) :
    both (sized (2 ^ 24)) (noted a (j + 1)) (y, s) (pair (num 0) t) := ⟨⟨e.symm, show 1 ≤ _ by norm_num⟩, h.up⟩
variable [L : Lends E x φ] [A : Fact (a + 2 ^ 14 ≤ φ.β)]
theorem plays_name (p) : Plays E δ φ a (.name p : Move x.ρ x.W Bytes) (2 * φ.β + φ.req + 631000) := by
  intro j s t hj hb hs
  have := A.out; have := wd_le (k := 257) (j := a) (by have := L.long.2; omega)
  have h256 : wd 256 = 10 := by rw [wd_eq]; decide
  refine mark_pick 0 (code p) rfl (n := 2 * φ.β + φ.req + 630900) ?_ (by simp only [size_small]; omega)
  refine Ex.mono (ex_map (n' := 630800 + φ.β) (move_ex (y := .name p) rfl (hb.trans (by omega))) fun _ u _ => ?_) (fun _ _ => id) (by omega)
  let V := pair (pair (num 1) (pair (num 0) (code p))) t
  have := Var.by (v := V) (c := atPar) (fun _ => rfl) hs.2.1
  have := Var.by (v := V) (c := .comp .fst body') (a := p.name) (r := sized a) (fun _ => rfl) ⟨rfl, (le_pair (le_pair hb).2).1⟩
  have t₃ : Ev E V (Injective p.keys ∧ ∀ j ∉ x.W₀.C, s.vk j = some (p.keys j)) (sized 2) (.comp (keyed_made x).code (.pair (.comp .fst .snd)
      (.comp .snd body'))) (630000 + 11 + 1) := evAfter ((keyed_made x).spec E s.vk p.keys) (by rw [← hs.1]; rfl)
  have test := Ev.andThen (inferInstance : Ev E V (s.params = none) _ _ _) fun _ =>
    Ev.andThen (inferInstance : Ev E V (p.name.length < 256) (sized 2) _ _) fun _ => t₃
  have next (d) := test.branch (m' := 20) (m'' := 1) (r := noted a (j + 1)) (e := @ite _ (s.params = none ∧ p.name.length < 256 ∧
      Injective p.keys ∧ ∀ j ∉ x.W₀.C, s.vk j = some (p.keys j)) d { s with params := p } s)
    (c' := .pair (.comp .fst .snd) (.pair (.pair (.num 1) body') rest)) (c'' := .snd) (fun _ => test_zero)
    (fun h => by rw [if_pos h]; exact Ev.by rfl ⟨hs.1, ⟨rfl, ⟨rfl, params_size h.2.1⟩, h.2.1⟩, hs.up.2.2⟩)
    fun h => by rw [if_neg h]; exact Ev.by rfl hs.up
  exact (Ev.tag 0 (evAfter (c' := .fst) (next _) rfl) fun _ g => ⟨⟨rfl, show 1 ≤ _ by norm_num⟩, g⟩).le (by simp only [size_small]; omega)
omit L in
theorem plays_start (i) : Plays E δ φ a (.start i : Move x.ρ x.W Bytes) (φ.β + φ.req + 1300) := by
  intro j s t hj hb hs
  have := A.out
  refine mark_pick 1 (code i) rfl (n := 1 + φ.β + φ.req + 74 + 1100 + 3) (ex_map (move_ex (y := .start i) rfl (hb.trans (by omega)))
    fun o u hu => ?_) (by simp only [size_small]; omega)
  obtain ⟨⟨rfl, hu⟩, -⟩ := hu
  cases o with
  | none => exact (Ev.pick (k := 0) (m := 3) rfl rfl (Ev.by (n := 5) rfl (refused (u := t) rfl hs))).le (by decide)
  | some o =>
    have small : (code (some o)).size ≤ 2 ^ 24 := hu.trans (by norm_num)
    have shown : Ev E (code (some o)) (bare o : Option (Sent x.ρ x.W Bytes)) (sized (2 ^ 24))
        (pick (.comp .fst .snd) [.id, .id, .num 0, .id, .id, .num 0] 0) 110 := by
      cases o with
      | one => exact (Ev.pick (k := 1) (m := 3) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, small⟩)).le (by decide)
      | two => exact (Ev.pick (k := 2) (m := 3) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, show 1 ≤ _ by norm_num⟩)).le (by decide)
      | three => exact (Ev.pick (k := 3) (m := 3) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, small⟩)).le (by decide)
      | four => exact (Ev.pick (k := 4) (m := 3) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, small⟩)).le (by decide)
      | certification => exact (Ev.pick (k := 5) (m := 3) rfl rfl (Ev.by (n := 1) rfl ⟨rfl, show 1 ≤ _ by norm_num⟩)).le (by decide)
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hs
    have := Nat.size_le.2 (h4.trans_lt hj)
    have next : Ev E (pair (pair (num 1) (pair (num 1) (code i))) t) { s with runs := s.runs ++ [(i, .live)] } (noted a (j + 1))
        (.pair (.comp .fst .snd) (.pair atPar (.pair (ap .add atLen (.num 1))
          (ap .put atRuns (.pair atLen (.pair (.num 1) (.pair body' (.pair (.num 0) (.num 0))))))))) 950 := by
      refine Ev.by rfl ⟨h1, h2, ⟨?_, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩ ?_
      · change num (t.snd.snd.fst.nat + 1) = _; rw [h3, List.length_append]; rfl
      · change table _ _ (t.snd.snd.snd.put t.snd.snd.fst.path _)
        rw [h3]
        refine table_put (y := some (i, .live)) h5 ⟨rfl, rfl, rfl, nofun⟩ fun m => ?_
        simp only [List.getElem?_append]
        split_ifs with c e e
        · omega
        · rfl
        · simp [e]
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega), List.getElem?_eq_none (by omega)]
      · change _ + (_ + (_ + _ + 1 + (t.snd.snd.fst.nat.size + Nat.size 1 + 1) + 1 + (_ + 2 * t.snd.snd.fst.size + 1) + 1) + 1) + 1 ≤ _
        rw [h3]; simp only [Val.size, Val.nat, size_small]; omega
    exact (Ev.pick (k := 1) (m := 3) rfl rfl (((evAfter (c' := .snd) shown rfl).two (evAfter (c' := .fst) next rfl)).as
      fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩)).le (by decide)
omit L in
theorem plays_request (m y) : Plays E δ φ a (.request m y : Move x.ρ x.W Bytes) (φ.β + φ.req + 210) := by
  intro j s t hj hb hs
  have := A.out
  exact mark_pick 5 (code (m, y)) rfl (n := 1 + φ.β + φ.req + 74 + (1 + 6) + 3) (ex_map (n' := 1 + 6)
    (move_ex (y := .request m y) rfl (hb.trans (by omega))) fun o u hu => ev_keep (n := 1) (ev_id (sized_le (by norm_num) hu.1)) hs.up)
    (by simp only [size_small]; omega)
theorem plays_ack (i d) : Plays E δ φ a (.ack i d : Move x.ρ x.W Bytes) (φ.β + φ.req + φ.op + 1600) := by
  intro j s t hj hb hs
  have := A.out
  refine mark_pick 4 (code (i, d)) rfl (n := 1 + φ.β + φ.req + 74 + (φ.op + 1410) + 3) (ex_bind (n' := φ.op + 1410)
    (move_ex (y := .ack i d) rfl (hb.trans (by omega))) fun o u hu => ?_) (by simp only [size_small]; omega)
  obtain ⟨⟨rfl, -⟩, hm⟩ := hu
  cases o with
  | none => exact Ex.mono (ex_else (m := 3) (n := 5) rfl (Ex.pure (h := Ev.by rfl (refused (u := t) rfl hs)))) (fun _ _ => id) (by omega)
  | some mr => exact Ex.mono (ex_then (k := 0) (m := 3) rfl (ex_map (n' := 7) (want_ex hm rfl rfl) fun y u g =>
      Ev.by rfl ⟨sized_le (by norm_num) g, hs.up⟩)) (fun _ _ => id) (by omega)
variable [Scheme E x κ]
theorem plays_recover (i r) : Plays E δ φ a (.recover i r : Move x.ρ x.W Bytes) (certWork x κ φ a + φ.β + φ.req + 600) := by
  intro j s t hj hb hs
  have := A.out
  refine mark_pick 3 (code (i, r)) rfl (n := certWork x κ φ a + φ.β + φ.req + 530) ?_ (by simp only [size_small]; omega)
  have h := hs.2.1
  simp only [relay]
  cases e : s.params with
  | none =>
    rw [e] at h
    exact Ex.mono (ex_else (m := 7) (n := 3) (ran rfl (congrArg Val.fst h))
      (Ex.pure (h := Ev.by rfl (refused (u := t) rfl hs)))) (fun _ _ => id) (by omega)
  | some p =>
    rw [e] at h
    change (pair (num 3) (pair (code i) (code r))).size ≤ a at hb
    refine Ex.mono (ex_then (k := 0) (m := 7) (ran rfl h.1) (ex_bind (n' := 18 + φ.β + φ.req + 74 + 7 + 3)
      (ex_after 20 (rec_ex h.2.2 (le_pair (le_pair hb).2).2) (k := 15) (by rw [← h.2.1.1]; rfl)) fun y u g => ?_)) (fun _ _ => id) (by omega)
    obtain ⟨rfl, g⟩ := g
    exact ex_map (n' := 7) (move_ex (y := .recover i y) (n := 18) rfl (by
      change (pair (num 3) (pair (code i) (code y))).size ≤ _; simp only [Val.size] at *; omega)) fun b u g =>
        Ev.by rfl ⟨sized_le (by norm_num) g.1, hs.up⟩
theorem plays_deliver (m r) : Plays E δ φ a (.deliver m r : Move x.ρ x.W Bytes) (twoWork x κ φ a + 5 * φ.β + φ.req + φ.op + 2700) := by
  intro j s t hj hb hs
  have := A.out
  change (pair (num 2) (pair (num m) (code r))).size ≤ a at hb
  have hm := (le_pair (le_pair hb).2).1
  refine mark_pick 2 (pair (num m) (code r)) rfl (n := twoWork x κ φ a + 5 * φ.β + φ.req + φ.op + 2640) ?_ (by simp only [size_small]; omega)
  have h := hs.2.1; have cell := hs.2.2.2 m
  simp only [relay]
  cases e : s.params with
  | none =>
    rw [e] at h
    exact Ex.mono (ex_else (m := 7) (n := 3) (ran rfl (congrArg Val.fst h))
      (Ex.pure (h := Ev.by rfl (refused (u := t) rfl hs)))) (fun _ _ => id) (by omega)
  | some p =>
    rw [e] at h
    refine Ex.mono (ex_then (k := 0) (m := 7) (ran rfl h.1) (Ex.after
      (n := twoWork x κ φ a + 3 * φ.β + φ.req + φ.op + 2600) (u := pair _ (t.snd.snd.snd.get (num m).path)) (k := 1 + (15 + 2 * (num m).size + 1) + 1)
      ?_ rfl)) (fun _ _ => id) (by omega)
    generalize t.snd.snd.snd.get (code m).path = u at cell
    dsimp only at cell
    cases e' : s.runs[m]? with
    | none =>
      rw [e'] at cell
      obtain rfl : u = num 0 := cell
      exact Ex.mono (ex_else (m := 3) (n := 5) rfl (Ex.pure (h := Ev.by rfl (refused (u := t) rfl hs)))) (fun _ _ => id) (by omega)
    | some y =>
      obtain ⟨i, st⟩ := y
      rw [e'] at cell
      obtain ⟨c1, c2, c3⟩ := cell
      refine Ex.mono (ex_then (k := 0) (m := 3) (ran rfl c1) (n := twoWork x κ φ a + 3 * φ.β + φ.req + φ.op + 2590) ?_)
        (fun _ _ => id) (by omega)
      have test : Ev E (pair (pair (pair (num 1) (pair (num 2) (pair (num m) (code r)))) t) u) (st = .off) (sized 2)
          (ap .eq (.comp .fst rest) (.num 2)) 20 := by
        obtain ⟨k, hk, e₁, e₂⟩ : ∃ k, (code st).fst = num k ∧ k.size ≤ 2 ∧ (k = 2 ↔ st = .off) := by
          cases st; exacts [⟨0, rfl, by decide, by simp⟩, ⟨1, rfl, by decide, by simp⟩, ⟨2, rfl, by decide, by simp⟩]
        have : Ev E (pair (pair (pair (num 1) (pair (num 2) (pair (num m) (code r)))) t) u) k (sized 3) (.comp .fst rest) 7 :=
          Ev.by (ran rfl ((congrArg Val.fst c3.1).trans hk)) (sized_num.2 ⟨rfl, by omega⟩)
        exact ((inferInstance : Ev E _ (k = 2) (sized 2) _ _).test e₂).le (by simp only [wd_small]; decide)
      by_cases off : st = .off
      · simp only [if_pos off]
        exact Ex.mono (ex_yes test off (Ex.pure (h := Ev.by (n := 5) rfl (refused (u := t) rfl hs)))) (fun _ _ => id) (by omega)
      simp only [if_neg off]
      refine Ex.mono (ex_no test off (n' := twoWork x κ φ a + 3 * φ.β + φ.req + φ.op + 2550) ?_) (fun _ _ => id) (by omega)
      have hr := (le_pair (le_pair hb).2).2
      refine Ex.mono (ex_bind (n' := 3 * φ.β + φ.req + φ.op + 1990) ((reply_ex h.2.2 (c3.1 ▸ c3) hr).after (k := 31)
        (by rw [← h.2.1.1, ← show u.snd.fst = code i from c2, ← show u.snd.snd = code st from c3.1]; rfl)) fun r' w g => ?_) (fun _ _ => id) (by omega)
      obtain ⟨rfl, g⟩ := g
      refine Ex.mono (ex_bind (n' := 2 * φ.β + φ.op + 1880) (move_ex (y := .deliver m r') (n := 20) rfl (by
        change (pair (num 2) (pair (num m) (code r'))).size ≤ _; simp only [Val.size] at *; omega)) fun o w ho => ?_) (fun _ _ => id) (by omega)
      refine Ex.mono (ex_map (n' := 2 * φ.β + 120) ((settle_ex hr ho).after (k := 25) (by rw [← show u.snd.fst = code i from c2]; rfl))
        fun y w' g => Ev.by rfl ⟨g.1, hs.1, h, ⟨?len, ?cap⟩, table_put (y := some (i, y.2)) hs.2.2.2 ⟨rfl, c2, g.2⟩ fun n => ?cell⟩ ?steps)
        (fun _ _ => id) (by omega)
      case len => rw [List.length_set]; exact hs.2.2.1.1
      case cap => rw [List.length_set]; exact hs.up.2.2.1.2
      case cell =>
        have := (List.getElem?_eq_some_iff.1 e').1
        simp only [List.getElem?_set, eq_comm (a := m), this, if_true]
      case steps => simp only [Val.fst, Val.snd, size_small]; omega
end Rime.Counted.Outer
