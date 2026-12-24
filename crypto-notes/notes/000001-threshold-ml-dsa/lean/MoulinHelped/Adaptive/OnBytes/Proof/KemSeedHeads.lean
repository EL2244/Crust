import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import MoulinHelped.Proof.KemSeedBlank
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.TableName
/-! # Bytes read from a private stream are fresh, and the stream starts with them -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Function Shared.Games Common Common.Hop Common.Hop.Key
open scoped ENNReal
namespace Heads
abbrev Tb := Tab fun _ : SrcCell => Stream
abbrev law : (z : SrcCell) → PMF Stream := fun _ => unif Stream
def put (T : Tb) (z : SrcCell) (v : Stream) : Tb := fun y => if y = z then some v else T y
theorem update_eq {i : DecidableEq SrcCell} (T : Tb) (z v) : @update _ _ i T z (some v) = put T z v := by
  funext y; unfold put
  split_ifs with h
  · subst h; exact Moment.upd_self
  · exact Moment.upd_ne h
theorem put_self (T : Tb) (z v) : put T z v z = some v := if_pos rfl
theorem put_ne {T : Tb} {z y v} (h : y ≠ z) : put T z v y = T y := if_neg h
def fin {σ : Type} (a : Bool) (_ : σ) : ℝ≥0∞ := indB a
abbrev VM := lv law midHost fin
abbrev VL := lv law lateHost fin
theorem cell_eq (c : SrcCell) (T : Tb) (F : Stream → Tb → ℝ≥0∞) :
    Key.cell law c T F = (T c).elim (avg (unif Stream) fun v => F v (put T c v)) fun v => F v T := by
  unfold Key.cell; simp only [update_eq]
section
variable {σ : Type} (h : (x : Src) → σ → Sc (x.Reply × σ)) (x : Src) (k : x.Reply → Prog Src Src.Reply Bool) (s : σ) (T : Tb)
theorem now (r : x.Reply × σ) (e : h x s = .ret r) : lv law h fin (.ask x k) s T = lv law h fin (k r.1) r.2 T := lv_now k e
theorem coin {n : ℕ} (g : (Fin n → Fin 256) → x.Reply × σ) (e : h x s = .draw (unif (Fin n → Fin 256)) fun b => .ret (g b)) :
    lv law h fin (.ask x k) s T = avg (unif (Fin n → Fin 256)) fun b => lv law h fin (k (g b).1) (g b).2 T := lv_coin k e
theorem look (c : SrcCell) (g : Stream → x.Reply × σ) (e : h x s = .ask c fun y => .ret (g y)) : lv law h fin (.ask x k) s T =
    (T c).elim (avg (unif Stream) fun v => lv law h fin (k (g v).1) (g v).2 (put T c v)) fun v => lv law h fin (k (g v).1) (g v).2 T :=
  (lv_cell k e).trans (cell_eq ..)
end
theorem early_read (p : Prog Src Src.Reply Bool) (s : Late) {T : Tb} {z} (h : T z = none) :
    VL p s T = avg (unif Stream) fun v => VL p s (put T z v) := by
  unfold VL lv
  rw [← fill (ν := law) _ h, avg_bind']; simp only [update_eq]

/-- The bytes at the start of the stream at a cell. -/
def head (s : Late) : SrcCell → Option Bytes | .inr x => (s.calls[x.1]?.filter (·.1 = x.2)).map (·.2.2) | .inl _ => none
def tw (s : Late) (z : SrcCell) (u : Stream) : Stream := (head s z).elim u (headed u)
def tabOf (s : Late) (T : Tb) : Tb := fun z => (T z).map (tw s z)
def toMid (s : Late) (u : Stream) : Mid := ⟨s.calls.map (·.2.1), s.opened.map fun x => (x.1, x.2.1), ⟨u, s.pos, s.live⟩⟩
/-- All cells with a head are read, but for those that P spares. -/
structure Inv (s : Late) (T : Tb) (P : SrcCell → Prop) : Prop where
  read : ∀ z, (head s z).isSome → P z ∨ (T z).isSome
  fresh : ∀ i t, s.calls.length ≤ i → T (.inr (i, t)) = none
  opened : ∀ x ∈ s.opened, s.calls[x.2.1]? = some (x.2.2.1, some x.1, x.2.2.2)
/-- The last call is live, with the rest t and the bytes b read so far, and its cell is unread. -/
structure Live (s : Late) (T : Tb) (l : List (Bytes × Option Bytes × Bytes)) (t b : Bytes) : Prop where
  live : s.live = true
  calls : s.calls = l ++ [(t, none, b)]
  pos : b.length = s.pos
  unread : T (.inr (l.length, t)) = none
  inv : Inv s T (· = .inr (l.length, t))

theorem headed_nil (u : Stream) : headed u [] = u := funext fun _ => rfl
theorem headed_merge (v : Stream) (b : Bytes) : headed v b = MoulinHelped.KemSeed.merge (headed 0 b) v b.length := by
  funext i; unfold MoulinHelped.KemSeed.merge headed
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)]
theorem headed_patch (v : Stream) (b : Bytes) {n : ℕ} (c : Fin n → Fin 256) :
    headed (MoulinHelped.KemSeed.patch b.length n v c) b = headed v (b ++ List.ofFn c) := by
  funext i; unfold MoulinHelped.KemSeed.patch headed
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i.val < b.length
  · simp [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · rw [List.getElem?_eq_none (not_lt.1 h), List.getElem?_append_right (not_lt.1 h)]
    by_cases h' : i.val < b.length + n
    · rw [dif_pos ⟨not_lt.1 h, h'⟩, List.getElem?_eq_getElem (by simp; omega)]; simp
    · rw [dif_neg (by omega), List.getElem?_eq_none (by simp; omega)]
theorem avg_read (b : Bytes) {n : ℕ} (h : b.length + n ≤ 2 ^ 25) (Φ : Bytes → Stream → ℝ≥0∞) :
    avg (unif Stream) (fun v => Φ ((headed v b).read b.length n) (headed v b)) =
      avg (unif (Fin n → Fin 256)) fun c => avg (unif Stream) fun v => Φ (List.ofFn c) (headed v (b ++ List.ofFn c)) := by
  have := MoulinHelped.KemSeed.avg_merge_read (headed 0 b) h Φ
  simp only [← headed_merge, headed_patch] at this
  exact this

variable {s : Late} {T : Tb} {l : List (Bytes × Option Bytes × Bytes)} {t b : Bytes} {P : SrcCell → Prop}
theorem Live.head (h : Live s T l t b) : head s (.inr (l.length, t)) = some b := by simp [Heads.head, h.calls]
theorem tab_put (z v) : tabOf s (put T z v) = put (tabOf s T) z (tw s z v) := by
  funext y; unfold tabOf put; split_ifs with h
  · subst h; rfl
  · rfl
theorem put_comm {z z' v v'} (h : z ≠ z') : put (put T z v) z' v' = put (put T z' v') z v := by
  funext y; unfold put; split_ifs with a c
  · exact absurd (c.symm.trans a) h
  all_goals rfl
/-- Once the live cell is read, nothing is spared. -/
theorem Live.close (h : Live s T l t b) (v : Stream) : Inv s (put T (.inr (l.length, t)) v) fun _ => False where
  read z hz := .inr <| by
    by_cases e : z = .inr (l.length, t)
    · subst e; simp [put_self]
    · rw [put_ne e]; exact (h.inv.read z hz).resolve_left e
  fresh i t' hi := by
    rw [put_ne fun e => by simp only [Sum.inr.injEq, Prod.mk.injEq] at e; simp [h.calls] at hi; omega]
    exact h.inv.fresh i t' hi
  opened := h.inv.opened
/-- The point of a call of G, and what late makes of its value. -/
theorem ask_eq (i : Inv s T P) (y : Bytes) (u : Stream) : let z := pointOf (toMid s u).opened y
    lateHost (.ask y) s = .ask z (fun v => .ret (tw s z v, s)) ∧ (∀ j r, z = .inr (j, r) → ∃ c ∈ s.calls[j]?, c.2.1.isSome) := by
  simp only [lateHost, pointOf, toMid, List.find?_map]
  have e : ((fun x : Bytes × ℕ => decide (encode [x.1] <+: y)) ∘ fun x : Bytes × ℕ × Bytes × Bytes => (x.1, x.2.1)) =
    fun x => decide (encode [x.1] <+: y) := rfl
  rw [e]
  cases hx : s.opened.find? fun x => decide (encode [x.1] <+: y) with
  | none => exact ⟨rfl, nofun⟩
  | some x =>
    have o := i.opened x (List.mem_of_find?_eq_some hx)
    refine ⟨?_, fun j r q => ?_⟩
    · simp only [Option.map_some, Option.elim_some]
      refine congrArg _ (funext fun v => congrArg (fun w => Prog.ret (w, s)) ?_)
      simp only [tw, head, o, Option.filter_some]
      by_cases q : y.drop (encode [x.1]).length = x.2.2.1
      · simp [q]
      · simp [q, Ne.symm q]
    · simp only [Option.map_some, Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at q
      exact ⟨_, q.1 ▸ o, rfl⟩
theorem Inv.put (i : Inv s T P) {z} (hz : ∀ j r, z = .inr (j, r) → ∃ c ∈ s.calls[j]?, c.2.1.isSome) (v : Stream) : Inv s (put T z v) P where
  read y hy := (i.read y hy).imp_right fun q => by unfold Heads.put; split_ifs <;> simp [q]
  fresh j r hj := by
    rw [put_ne fun e => by obtain ⟨c, hc, -⟩ := hz j r e.symm; simp [List.getElem?_eq_none hj] at hc]
    exact i.fresh j r hj
  opened := i.opened
def started (s : Late) (t : Bytes) : Late := { s with calls := s.calls ++ [(t, none, [])], pos := 0, live := true }
theorem head_started (t : Bytes) {z} (h : ∀ r, z ≠ .inr (s.calls.length, r)) : head (started s t) z = head s z := by
  rcases z with y | ⟨j, r⟩
  · rfl
  · have : j ≠ s.calls.length := fun e => h r (by rw [e])
    simp only [head, started]
    rcases lt_or_gt_of_ne this with q | q
    · rw [List.getElem?_append_left q]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le]
theorem Inv.start (i : Inv s T fun _ => False) (t : Bytes) : Live (started s t) T s.calls t [] ∧ tabOf (started s t) T = tabOf s T := by
  refine ⟨⟨rfl, rfl, rfl, i.fresh _ _ le_rfl, fun z hz => ?_, fun j r hj => i.fresh j r (by simp [started] at hj; omega), fun x hx => ?_⟩, ?_⟩
  · by_cases e : ∃ r, z = .inr (s.calls.length, r)
    · obtain ⟨r, rfl⟩ := e
      left
      by_contra q
      have : t ≠ r := fun c => q (by rw [c])
      simp [head, started, this] at hz
    · rw [head_started t fun r c => e ⟨r, c⟩] at hz
      exact .inr ((i.read z hz).resolve_left id)
  · have := i.opened x hx
    show (s.calls ++ _)[_]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this]
  · funext z
    by_cases e : ∃ r, z = .inr (s.calls.length, r)
    · obtain ⟨r, rfl⟩ := e; simp only [tabOf, i.fresh _ r le_rfl, Option.map_none]
    · simp only [tabOf]; congr 1; funext u; simp only [tw, head_started t fun r c => e ⟨r, c⟩]
def longer (s : Late) (n : ℕ) (x : Bytes) : Late :=
  { s with pos := s.pos + n, calls := s.calls.modify (s.calls.length - 1) fun y => (y.1, y.2.1, y.2.2 ++ x) }
theorem Live.longer_calls (h : Live s T l t b) (n : ℕ) (x : Bytes) : (longer s n x).calls = l ++ [(t, none, b ++ x)] := by
  simp only [longer, h.calls, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [List.modify_eq_take_cons_drop (by simp)]; simp
theorem Live.head_longer (h : Live s T l t b) (n : ℕ) (x : Bytes) {z} (e : z ≠ .inr (l.length, t)) : Heads.head (longer s n x) z = Heads.head s z := by
  rcases z with y | ⟨j, r⟩
  · rfl
  · simp only [Heads.head, h.longer_calls, h.calls]
    rcases lt_trichotomy j l.length with q | q | q
    · rw [List.getElem?_append_left q, List.getElem?_append_left q]
    · subst q
      have : t ≠ r := fun c => e (by rw [c])
      simp [Option.filter_some, this]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
theorem Live.longer (h : Live s T l t b) {n : ℕ} (c : Fin n → Fin 256) :
    Live (longer s n (List.ofFn c)) T l t (b ++ List.ofFn c) ∧ tabOf (longer s n (List.ofFn c)) T = tabOf s T := by
  refine ⟨⟨h.live, h.longer_calls _ _, by simp [Heads.longer, h.pos], h.unread, fun z hz => ?_, fun j r hj => h.inv.fresh j r ?_, fun x hx => ?_⟩, ?_⟩
  · by_cases e : z = .inr (l.length, t)
    · exact .inl e
    · rw [h.head_longer _ _ e] at hz; exact h.inv.read z hz
  · simpa [Heads.longer] using hj
  · have o := h.inv.opened x hx
    rw [h.longer_calls]; rw [h.calls] at o
    have q : x.2.1 < l.length := by
      by_contra q
      rw [List.getElem?_append_right (not_lt.1 q)] at o
      rcases d : x.2.1 - l.length with _ | m <;> simp [d] at o
    rwa [List.getElem?_append_left q] at o ⊢
  · funext z
    by_cases e : z = .inr (l.length, t)
    · subst e; simp only [tabOf, h.unread, Option.map_none]
    · simp only [tabOf]; congr 1; funext u; simp only [tw, h.head_longer _ _ e]
def told (s : Late) (i : ℕ) (t c b : Bytes) : Late := { s with live := false, calls := s.calls.set i (t, some c, b), opened := s.opened ++ [(c, i, t, b)] }
theorem head_told {i : ℕ} (h : s.calls[i]? = some (t, none, b)) (c : Bytes) : head (told s i t c b) = head s := by
  funext z
  rcases z with y | ⟨j, r⟩
  · rfl
  · simp only [head, told]
    by_cases e : i = j
    · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h]; simp only [Option.filter_some]; split_ifs <;> rfl
    · rw [List.getElem?_set_ne e]
theorem Inv.tell (u : Inv s T P) {i : ℕ} (h : s.calls[i]? = some (t, none, b)) (c : Bytes) :
    Inv (told s i t c b) T P ∧ tabOf (told s i t c b) T = tabOf s T := by
  refine ⟨⟨fun z hz => u.read z (head_told h c ▸ hz), fun j r hj => u.fresh j r (by simpa [told] using hj), fun x hx => ?_⟩, ?_⟩
  · show (s.calls.set ..)[_]? = _
    rcases List.mem_append.1 hx with m | m
    · have o := u.opened x m
      rw [List.getElem?_set_ne fun e => by rw [← e, h] at o; simp at o, o]
    · rw [List.mem_singleton.1 m, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1]
  · unfold tabOf tw; rw [head_told h]

/-- The claim at states with no live stream, and at states with one. -/
def Dead (p : Prog Src Src.Reply Bool) : Prop := ∀ s T u, s.live = false → Inv s T (fun _ => False) → VM p (toMid s u) (tabOf s T) ≤ VL p s T
def Alive (p : Prog Src Src.Reply Bool) : Prop := ∀ s T l t b, Live s T l t b →
  avg (unif Stream) (fun v => VM p (toMid s (headed v b)) (put (tabOf s T) (.inr (l.length, t)) (headed v b))) ≤ VL p s T
/-- A step that ends the live stream may be shown with its cell read. -/
theorem alive_of {p : Prog Src Src.Reply Bool} (h : ∀ s T u, Inv s T (fun _ => False) → VM p (toMid s u) (tabOf s T) ≤ VL p s T) : Alive p := by
  intro s T l t b q
  rw [early_read p s q.unread]
  refine avg_mono _ fun v => le_trans (le_of_eq ?_) (h s _ (headed v b) (q.close v))
  rw [tab_put, tw, q.head]; rfl
theorem start_step {t} {k : Unit → Prog Src Src.Reply Bool} (ih : Alive (k ())) (s T u) (i : Inv s T fun _ => False) :
    VM (.ask (.start t) k) (toMid s u) (tabOf s T) ≤ VL (.ask (.start t) k) s T := by
  obtain ⟨q, e⟩ := i.start t
  have := ih _ _ _ _ _ q
  rw [e] at this
  unfold VM VL
  rw [look midHost (.start t) k _ _ (.inr (s.calls.length, t)) (fun u => ((), toMid (started s t) u)) (by simp [midHost, toMid, started]),
    now lateHost (.start t) k _ _ ((), started s t) rfl]
  simp only [tabOf, i.fresh _ t le_rfl, Option.map_none, Option.elim_none]
  simpa only [headed_nil, tabOf] using this
theorem tell_step {i} {k : Bytes → Prog Src Src.Reply Bool} (ih : ∀ y, Dead (k y)) (s T u) (q : Inv s T fun _ => False) :
    VM (.ask (.tell i) k) (toMid s u) (tabOf s T) ≤ VL (.ask (.tell i) k) s T := by
  have q0 : Inv { s with live := false } T fun _ => False := ⟨q.read, q.fresh, q.opened⟩
  unfold VM VL
  rcases h : s.calls[i]? with _ | ⟨t, _ | c, b⟩
  · rw [now midHost (.tell i) k _ _ ([], toMid { s with live := false } u) (by simp [midHost, toMid, h]),
      now lateHost (.tell i) k _ _ ([], { s with live := false }) (by simp [lateHost, h])]
    exact ih _ _ _ u rfl q0
  · rw [coin midHost (.tell i) k _ _ (n := 64) (fun c => (List.ofFn c, toMid (told s i t (List.ofFn c) b) u))
        (by simp only [midHost, toMid, List.getElem?_map, h, Option.map_some, told, List.map_set, List.map_append]; rfl),
      coin lateHost (.tell i) k _ _ (n := 64) (fun c => (List.ofFn c, told s i t (List.ofFn c) b))
        (by simp only [lateHost, h]; rfl)]
    refine avg_mono _ fun c => ?_
    obtain ⟨a, e⟩ := q.tell h (List.ofFn c)
    rw [← e]
    exact ih _ _ _ u rfl a
  · rw [now midHost (.tell i) k _ _ (c, toMid { s with live := false } u) (by simp [midHost, toMid, h]),
      now lateHost (.tell i) k _ _ (c, { s with live := false }) (by simp [lateHost, h])]
    exact ih _ _ _ u rfl q0
theorem dead_alive (p : Prog Src Src.Reply Bool) : Dead p ∧ Alive p := by
  induction p with
  | ret a => exact ⟨fun _ _ _ _ _ => by simp only [lv_ret, fin, le_refl], fun _ _ _ _ _ _ => by simp only [lv_ret, fin, Key.avg_const, le_refl]⟩
  | draw d k ih =>
    refine ⟨fun s T u a q => ?_, fun s T l t b q => ?_⟩
    · simp only [lv_draw]; exact avg_mono _ fun x => (ih x).1 s T u a q
    · simp only [lv_draw]; rw [avg_comm]; exact avg_mono _ fun x => (ih x).2 s T l t b q
  | ask x k ih =>
    cases x with
    | start t => exact ⟨fun s T u _ q => start_step (ih ()).2 s T u q, alive_of (start_step (ih ()).2)⟩
    | tell i => exact ⟨fun s T u _ q => tell_step (fun y => (ih y).1) s T u q, alive_of (tell_step fun y => (ih y).1)⟩
    | read n =>
      refine ⟨fun s T u a q => ?_, fun s T l t b q => ?_⟩
      · unfold VM VL
        rw [now midHost (.read n) k _ _ ([], toMid s u) (by simp [midHost, toMid, Tape.read, a]),
          now lateHost (.read n) k _ _ ([], s) (by simp [lateHost, a])]
        exact (ih _).1 s T u a q
      · unfold VM VL
        by_cases c : s.pos + n ≤ 2 ^ 25
        · rw [coin lateHost (.read n) k _ _ (n := n) (fun x => (List.ofFn x, longer s n (List.ofFn x)))
            (by rw [lateHost, if_pos ⟨q.live, c⟩]; rfl)]
          have e (u : Stream) (U : Tb) : lv law midHost fin (.ask (.read n) k) (toMid s u) U =
              VM (k (u.read b.length n)) (toMid (longer s n []) u) U :=
            now midHost (.read n) k _ _ (u.read b.length n, toMid (longer s n []) u) (by
              have a : (longer s n []).live = true := q.live
              simp only [midHost, toMid, Tape.read, q.live, a, c, and_self, if_true, q.pos, q.longer_calls, q.calls, List.map_append]; rfl)
          simp only [e]
          rw [avg_read b (q.pos ▸ c) fun x u => VM (k x) (toMid (longer s n []) u) (put (tabOf s T) (.inr (l.length, t)) u)]
          refine avg_mono _ fun x => ?_
          obtain ⟨a, e'⟩ := q.longer x
          have := (ih (List.ofFn x)).2 _ _ _ _ _ a
          rw [e'] at this
          refine le_trans (le_of_eq (congrArg _ (funext fun v => ?_))) this
          simp only [toMid, q.longer_calls, List.map_append]; rfl
        · rw [now lateHost (.read n) k _ _ ([], s) (by rw [lateHost, if_neg fun a => c a.2])]
          refine le_trans (le_of_eq (congrArg _ (funext fun v => ?_))) ((ih []).2 s T l t b q)
          exact now midHost (.read n) k _ _ ([], toMid s (headed v b)) (by simp only [midHost, toMid, Tape.read, c, and_false, if_false])
    | ask y =>
      refine ⟨fun s T u a q => ?_, fun s T l t b q => ?_⟩
      · obtain ⟨e, hz⟩ := ask_eq q y u
        unfold VM VL
        rw [look midHost (.ask y) k _ _ (pointOf (toMid s u).opened y) (fun v => (v, toMid s u)) rfl, look lateHost (.ask y) k _ _ _ _ e]
        generalize pointOf (toMid s u).opened y = z at hz
        cases hT : T z with
        | some v => simp only [tabOf, hT, Option.map_some, Option.elim_some]; exact (ih _).1 s T u a q
        | none =>
          have n : head s z = none := by simpa [hT] using not_imp_not.2 (q.read z)
          simp only [tabOf, hT, Option.map_none, Option.elim_none]
          refine avg_mono _ fun v => ?_
          have := (ih v).1 s _ u a (q.put hz v)
          rw [tab_put] at this
          simpa only [tw, n, Option.elim_none, tabOf] using this
      · obtain ⟨e, hz⟩ := ask_eq q.inv y 0
        unfold VM VL
        rw [look lateHost (.ask y) k _ _ _ _ e]
        have m (u : Stream) (U : Tb) := look midHost (.ask y) k (toMid s u) U (pointOf (toMid s 0).opened y) (fun v => (v, toMid s u)) rfl
        simp only [m]
        clear m e
        generalize pointOf (toMid s 0).opened y = z at hz
        have ne : z ≠ .inr (l.length, t) := fun c => by obtain ⟨d, hd, w⟩ := hz _ _ c; simp [q.calls] at hd; simp [← hd] at w
        simp only [put_ne ne]
        cases hT : T z with
        | some v => simp only [tabOf, hT, Option.map_some, Option.elim_some]; exact (ih _).2 s T l t b q
        | none =>
          have n : head s z = none := by simpa [hT, ne] using not_imp_not.2 (q.inv.read z)
          simp only [tabOf, hT, Option.map_none, Option.elim_none]
          rw [avg_comm]
          refine avg_mono _ fun v => ?_
          have := (ih v).2 s (put T z v) l t b ⟨q.live, q.calls, q.pos, (put_ne ne.symm).trans q.unread, q.inv.put hz v⟩
          rw [tab_put] at this
          simp only [put_comm ne.symm]
          simpa only [tw, n, Option.elim_none, tabOf] using this
end Heads
open Heads in
theorem midLate : MidLate := fun B => by
  unfold mid late
  rw [Moment.chance_box, Moment.chance_box]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  unfold Moment.rest
  simp only [decide_true, Bool.and_true]
  refine (lazy_end (B ()) fun a _ => a).trans_le (le_trans ?_ (lazy_end (B ()) fun a _ => a).ge)
  exact (dead_alive (B ())).1 {} (fun _ => none) 0 rfl ⟨fun z hz => by cases z <;> simp [head] at hz, fun _ _ _ => rfl, nofun⟩
end MoulinHelped.Adaptive.OnBytes.KemSeed
