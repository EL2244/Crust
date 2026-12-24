import Refine.GyreHelpedBatch.Statement.RelayKeys
import Refine.GyreHelpedBatch.Proof.RelayDelivers
import Refine.GyreHelpedBatch.Proof.RelayFinal
import Refine.GyreHelpedBatch.Proof.ServicePair
import Refine.GyreHelpedBatch.Proof.KeygenHand
/-! # The relay on the replies of the parties of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

variable {B : ℕ → Bytes} {c : Committee}
def tagged (B : ℕ → Bytes) (c : Committee) (k : ℕ) (r : Option (List Bytes)) : Option (List (Option Bytes)) :=
  if Tagged B c.parties k then r.map fun l => l.map some ++ List.replicate (c.parties - l.length) none else none
theorem gets_of {k r l q P} (e : relayKeys B c = tagged B c k r) (ht : Tagged B c.parties k) (hr : r = some l) (hl : l.length ≤ c.parties)
    (hq : q < l.length) (hP : P l[q]) : Gets B c q P :=
  ⟨_, l[q], by rw [e, tagged, if_pos ht, hr]; rfl, by simp; omega, by rw [List.getElem?_append_left (by simpa using hq)]; simp [hq], hP⟩
theorem tag_all {n k : ℕ} {t : Fin 256} (hk : 0 < k) (h : ∀ p < k, (B p).head? = some t) (hs : ∀ p, k ≤ p → p < n → B p = []) :
    Tagged B n k ∧ (B 0).head?.map (·.val) = some t.val :=
  ⟨fun p hp => by split_ifs with g; exacts [by rw [h p g, h 0 hk], hs p (by omega) hp], by rw [h 0 hk]; rfl⟩
theorem tag_helpers {t : Fin 256} {r : Fin c.M → Bytes} (h0 : 0 < c.M) (h : HelpersSend B c fun a => t :: r a) :
    Tagged B c.parties c.M ∧ (B 0).head?.map (·.val) = some t.val ∧ ∀ a : Fin c.M, (B a).tail = r a :=
  have := tag_all (n := c.parties) h0 (fun p hp => by rw [h.1 ⟨p, hp⟩]; rfl) h.2
  ⟨this.1, this.2, fun a => by rw [h.1 a]; rfl⟩
theorem cut_part {w a n : ℕ} {f : ℕ → Bytes} {l : List ℕ} {p : ℕ} (h : ∀ i ∈ l, (f i).length = w) (hp : p ∈ l) (ha : a + n ≤ w) :
    cut (l.flatMap f) (w * l.idxOf p + a) n = cut (f p) a n := by
  obtain ⟨rest, e⟩ := Service.flat_part h hp
  have := h p hp
  rw [cut, ← List.drop_drop, e, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem cut_skip (x y : Bytes) {k : ℕ} (hk : x.length = k) (a n : ℕ) : cut (x ++ y) (k + a) n = cut y a n := by
  rw [cut, ← List.drop_drop, List.drop_left' hk, cut]
theorem cut_head (x y : Bytes) {k : ℕ} (hk : x.length = k) : cut (x ++ y) 0 k = x := List.take_left' hk
theorem cut_all (x : Bytes) {k : ℕ} (hk : x.length = k) : cut x 0 k = x := by simpa using cut_head x [] hk
theorem flat_length {w : ℕ} {f : ℕ → Bytes} {l : List ℕ} (h : ∀ i ∈ l, (f i).length = w) : (l.flatMap f).length = l.length * w := by
  rw [List.length_flatMap, List.map_congr_left h]; simp
theorem skip_own (n q : ℕ) (f : ℕ → Bytes) : ((List.range n).flatMap fun p => if p = q then [] else f p) = (others n q).flatMap f := by
  unfold others
  induction List.range n with
  | nil => rfl
  | cons a l ih => by_cases e : a = q <;> simp [e, ih]
theorem others_length {n p : ℕ} (h : p < n) : (others n p).length = n - 1 := (before_length p n).trans (if_pos h)
/-- One step of the links: each reply has a head and a part of w bytes for each other party. -/
theorem links_get {y : Linking} {len : ℕ} {piece : ℕ → ℕ → Bytes} {g : ℕ → Bytes} {k r} {P : Bytes → Prop} (hn : y.n = c.parties) (hm : y.me < y.n)
    (e : relayKeys B c = tagged B c k r) (ht : Tagged B c.parties k) (hr : r = relayLinks B y.n len piece) (hl : ∀ p < y.n, (B p).length = len)
    (hg : ∀ p ∈ y.peers, piece p ((others y.n p).idxOf y.me) = g p) (hP : P (y.peers.flatMap g)) : Gets B c y.me P := by
  refine gets_of e ht (hr.trans (if_pos hl)) (by simp [hn]) (by simpa using hm) ?_
  rw [List.getElem_map, List.getElem_range, skip_own]
  refine (congrArg P (List.flatMap_congr fun p hp => ?_)).mpr hP
  rw [← hg p hp, show (others y.n p).idxOf y.me = _ from before_idx (Service.mem_peers.1 hp).2.symm y.n hm]
theorem links_hold (w : Member) : DeliversLinks B w.c := by
  intro y x t hn hm hx
  have mem {p} (hp : p ∈ y.peers) : y.me ∈ others y.n p := mem_before.2 ⟨hm, (Service.mem_peers.1 hp).2.symm⟩
  have len : y.peers.length = y.n - 1 := others_length hm
  refine ⟨fun e h => ?_, fun ht h => ?_⟩
  · obtain ⟨t1, t2⟩ := tag_all (B := B) (n := w.c.parties) (k := w.c.parties) (t := 16) (by omega) (fun p hp => by rw [(h p (hn ▸ hp)).2]; rfl)
      fun _ a b => by omega
    have cell (p) (hp : p ∈ y.peers) : (e p ++ x p y.me).length = 3136 := by rw [List.length_append, (h p (Service.mem_peers.1 hp).1).1, hx]
    refine links_get (g := fun p => e p ++ x p y.me) hn hm (by unfold relayKeys; simp only [t2]; rfl) t1 (by rw [hn]; rfl) (fun p hp => ?_)
      (fun p hp => ?_) ⟨by rw [flat_length cell, len], fun p hp => ?_⟩
    · rw [(h p hp).2, List.length_append, List.length_cons, (h p hp).1, flat_length fun i _ => hx p i, others_length hp]; omega
    · have lt := (Service.mem_peers.1 hp).1
      rw [(h p lt).2, show 1 + 1568 + _ * 1568 = 1569 + (1568 * (others y.n p).idxOf y.me + 0) by ring,
        cut_skip _ _ (by rw [List.length_cons, (h p lt).1]), cut_part (fun i _ => hx p i) (mem hp) le_rfl, cut_all _ (hx _ _)]
      exact congrArg (· ++ _) ((cut_skip [16] _ rfl 0 _).trans (cut_head _ _ (h p lt).1))
    · have a := (h p (Service.mem_peers.1 hp).1).1
      exact ⟨(cut_part cell hp (by omega)).trans (cut_head _ _ a),
        (cut_part cell hp le_rfl).trans ((cut_skip _ _ a 0 _).trans (cut_all _ (hx _ _)))⟩
  · obtain ⟨t1, t2⟩ := tag_all (B := B) (n := w.c.parties) (k := w.c.parties) (t := 17) (by omega) (fun p hp => by rw [h p (hn ▸ hp)]; rfl)
      fun _ a b => by omega
    have cell (p q) : (x p q ++ t p q).length = 1600 := by rw [List.length_append, hx, ht]
    refine links_get (g := fun p => x p y.me ++ t p y.me) hn hm (by unfold relayKeys; simp only [t2]; rfl) t1 (by rw [hn]; rfl) (fun p hp => ?_)
      (fun p hp => ?_) ⟨by rw [flat_length fun p _ => cell p _, len], fun p hp => ?_⟩
    · rw [h p hp, List.length_cons, flat_length fun i _ => cell p i, others_length hp]; omega
    · rw [h p (Service.mem_peers.1 hp).1, show 1 + _ * 1600 = 1 + (1600 * (others y.n p).idxOf y.me + 0) by ring]
      exact (cut_skip [17] _ rfl _ _).trans ((cut_part (fun i _ => cell p i) (mem hp) le_rfl).trans (cut_all _ (cell _ _)))
    · exact ⟨(cut_part (fun p _ => cell p _) hp (by omega)).trans (cut_head _ _ (hx _ _)),
        (cut_part (fun p _ => cell p _) hp le_rfl).trans ((cut_skip _ _ (hx _ _) 0 _).trans (cut_all _ (ht _ _)))⟩

theorem form_length (O) (w : Member) (y : Party w.c) (p : ℕ) (v) (b : Fin w.c.M) : (y.sent O w p v b).length = w.c.due p b := by
  rw [Committee.due, (helper_iff ..).2 rfl, Option.map_some, Option.getD_some, Party.sent, Deal.formSent]
  simp only [helper_iff, or_comm]
  split_ifs <;> simp [List.length_flatMap, Deal.forms, mul_comm]
theorem forms_hold (O) (w : Member) (y : Party w.c) : DeliversForms B O w y := by
  have bd := w.bounds
  refine ⟨fun b => ?_, fun v j h => ?_⟩
  · cases e : w.c.helper b with
    | none => simp [Committee.due, e]
    | some j => rw [(helper_iff ..).1 e]; exact form_length ..
  obtain ⟨t1, t2⟩ := tag_all (B := B) (n := w.c.parties) (k := w.c.parties) (t := 18) (by omega) (fun p hp => by rw [(h p hp).2]; rfl)
    fun _ a b => by omega
  have fx (p) : Fixed fun b (x : Cell) => x.1.length = w.c.due p b ∧ x.2 = [] := fun b x z hx hz =>
    ⟨by have := due_le w.c p b; unfold GyreHelped.Small; omega, by rw [hx.2, hz.2]⟩
  have one (p) (hp : p < w.c.parties) : readAs (le 4 w.c.parties ++ cells ·) (Laid w.c.parties fun b x => x.1.length = w.c.due p b ∧ x.2 = [])
      (B p).tail = some ((List.range w.c.parties).map fun b => (v p b, [])) := by
    have := readAs_rest (((fx p).apart w.c.parties).pre (le 4 w.c.parties)) (x := (List.range w.c.parties).map fun b => (v p b, []))
      ⟨by simp, fun i hi => by simpa using (h p hp).1 i⟩ []
    rw [List.append_nil, if_pos rfl, cells_map] at this
    simpa [(h p hp).2] using this
  refine gets_of (by unfold relayKeys; simp only [t2]; rfl) t1 (congrArg (Option.map _) (every_some fun p hp => by rw [one p hp]; rfl))
    (by simp [crossed]; omega) (by simp [crossed]) ?_
  have e : (List.range w.c.parties).flatMap (fun p => wire (v p j)) = (ofFn fun p : Fin w.c.parties => wire (v p j)).flatten := flat_fin _
  simp only [crossed, List.getElem_map, List.getElem_range, cells_map, readDealings]
  rw [List.flatMap_congr (g := fun p => wire (v p j)) fun p hp => by
    rw [one p (List.mem_range.1 hp), Option.getD_some, List.getD_eq_getElem _ _ (by simp; omega)]; simp, e,
    read_enc (enc := fun x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent O w p 0 j).length} =>
      (ofFn fun p => wire (x.1 p)).flatten) (x := ⟨fun p => v p j, fun p => by rw [form_length, (h p p.2).1]⟩) fun z e => ?_]
  · rfl
  have sm (u : Fin w.c.parties → List Fq) (hu : ∀ p : Fin w.c.parties, (u p).length = (y.sent O w p 0 j).length) (z) (hz : z ∈ ofFn u) :
      GyreHelped.Small z := by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz
    have := due_le w.c a j
    rw [GyreHelped.Small, hu, form_length]; omega
  have := (flat_inj wire GyreHelped.Small (fun _ _ _ _ hx hy e => wire_append_inj hx hy e) _ _ [] [] (sm _ z.2)
    (sm (fun p => v p j) fun p => by rw [form_length, (h p p.2).1]) (by simp)
    (by simpa only [List.append_nil, List.flatMap_def, List.map_ofFn, Function.comp_def] using e)).1
  rw [List.take_of_length_le (by simp)] at this
  exact Subtype.ext (List.ofFn_injective this)

theorem idx_range {n j : ℕ} (h : j < n) : (List.range n).idxOf j = j := by
  have := List.nodup_range.idxOf_getElem j (by simpa using h)
  rwa [List.getElem_range] at this
theorem tag_at {M : ℕ} {t : ℕ → Bytes} (h : ∀ b, (t b).length = 32) {j : ℕ} (hj : j < M) (rest : Bytes) :
    cut ((List.range M).flatMap t ++ rest) (32 * j) 32 = t j := by
  have := cut_part (a := 0) (n := 32) (l := List.range M) (fun i _ => h i) (List.mem_range.2 hj) le_rfl
  rw [idx_range hj, add_zero, cut_all _ (h j)] at this
  have l := flat_length (l := List.range M) fun i _ => h i
  rw [List.length_range] at l
  rw [← this, cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem holds_tags {t : Fin c.M → ℕ → Bytes} (h : ∀ a b, (t a b).length = 32) {r : Fin c.M → Bytes} {body : ℕ → Bytes}
    (hb : ∀ a : Fin c.M, body a = (List.range c.M).flatMap (t a) ++ r a) (j : Fin c.M) :
    HoldsTags c t j ((List.range c.M).flatMap fun a => cut (body a) (32 * j) 32) := by
  have one (a : Fin c.M) : cut (body a) (32 * j) 32 = t a j := by rw [hb, tag_at (h a) j.2]
  have l (i) (hi : i ∈ List.range c.M) : (cut (body i) (32 * j) 32).length = 32 := by rw [one ⟨i, List.mem_range.1 hi⟩, h]
  refine ⟨by rw [flat_length l, List.length_range, mul_comm], fun a => ?_⟩
  have := cut_part (a := 0) (n := 32) l (List.mem_range.2 a.2) le_rfl
  rwa [idx_range a.2, add_zero, cut_all _ (l _ (List.mem_range.2 a.2)), one] at this
theorem batch_length {g : Geometry} {l} (h : relayBatch B g = some l) : l.length = g.M ∧ (∀ i < g.M, (B i).head? = (B 0).head?) ∧
    ∃ k ∈ [1, 2, 3, 4], (B 0).head?.map (·.val) = some k := by
  unfold relayBatch at h
  dsimp only at h
  by_cases c1 : ∀ i < g.M, (B i).head? = (B 0).head?
  swap
  · rw [if_pos c1] at h; cases h
  rw [if_neg (not_not.2 c1)] at h
  split at h
  · split_ifs at h; cases h; exact ⟨by simp, c1, 1, by simp, ‹_›⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨by simp [crossed], c1, 2, by simp, ‹_›⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨by simp, c1, 3, by simp, ‹_›⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨by simp, c1, 4, by simp, ‹_›⟩
  · cases h
theorem lists_hold (w : Member) : DeliversLists B w.c := by
  intro j n v t hv ht
  have bd := w.bounds
  have h0 : 0 < w.c.M := by omega
  have rep (b : Bytes) (h) : (List.replicate w.c.M b)[j.val]'h = b := List.getElem_replicate _
  refine ⟨fun l hl hs => ?_, fun hn h => ?_, fun hn h => ?_, fun sh h => ?_⟩
  · obtain ⟨a, b, k, hk, e⟩ := batch_length hl
    replace a : l.length = w.c.M := a
    refine gets_of (k := w.c.M) ?_ (fun p hp => by split_ifs with g; exacts [b p g, hs p (by omega) hp]) hl (by omega) (by rw [a]; exact j.2) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> unfold relayKeys <;> simp only [e] <;> rfl
  · obtain ⟨t1, t2, t3⟩ := tag_helpers h0 h
    obtain ⟨L, e, hL⟩ := sameLists_wire (body := fun i => (B i).tail) h0 v hv hn (by norm_num) t3
    refine gets_of (by unfold relayKeys; simp only [t2]; rfl) t1 (congrArg (Option.map _) e) (by simp; omega) (by simp) ?_
    rw [rep, flat_fin]
    simp only [hL]
    exact readLists_wire v hv (by omega)
  · obtain ⟨t1, t2, t3⟩ := tag_helpers (r := fun a => wire (v a) ++ (List.range w.c.M).flatMap (t a)) h0 h
    have n2 : n ≤ 1536 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; omega
    have fx : Fixed fun _ (x : Cell) => x.1.length ∈ [0, 32, 1536] ∧ x.2.length = 32 * w.c.M := fun _ x z hx hz =>
      ⟨by have := hx.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; unfold GyreHelped.Small; omega, hx.2.trans hz.2.symm⟩
    have one (a : Fin w.c.M) : readAs (fun x : Cell => wire x.1 ++ x.2) (fun x => x.1.length ∈ [0, 32, 1536] ∧ x.2.length = 32 * w.c.M) (B a).tail =
        some (v a, (List.range w.c.M).flatMap (t a)) := by
      have := readAs_rest (fx.one 0) (x := (v a, (List.range w.c.M).flatMap (t a)))
        ⟨hv a ▸ hn, by rw [flat_length fun i _ => ht a i, List.length_range, mul_comm]⟩ []
      rwa [List.append_nil, if_pos rfl, ← t3] at this
    let X (a : ℕ) : Cell := (readAs (fun x : Cell => wire x.1 ++ x.2) (fun x => x.1.length ∈ [0, 32, 1536] ∧ x.2.length = 32 * w.c.M) (B a).tail).getD default
    refine gets_of (l := (List.range w.c.M).map fun b => cells ((List.range w.c.M).map fun a => ((X a).1, cut (X a).2 (32 * b) 32)))
      (by unfold relayKeys; simp only [t2]; rfl) t1 ?_ (by simp; omega) (by simp) ?_
    · rw [every_some fun a ha => by rw [one ⟨a, ha⟩]; rfl, Option.filter_some, if_pos (decide_eq_true fun a ha => by
        beta_reduce; rw [one ⟨a, ha⟩, one ⟨0, h0⟩]; exact (hv _).trans (hv _).symm)]
      rfl
    rw [List.getElem_map, List.getElem_range, cells_map, flat_fin]
    simp only [X, one, Option.getD_some, fun a => (List.append_nil _ ▸ tag_at (ht a) j.2 [] : cut ((List.range w.c.M).flatMap (t a)) _ _ = _)]
    have := readDelivery_routed v (t · j) fun a => ⟨by rw [hv]; omega, ht a j⟩
    rwa [funext hv] at this
  · obtain ⟨t1, t2, t3⟩ := tag_helpers h0 h
    refine gets_of (by unfold relayKeys; simp only [t2]; rfl) t1 ((if_pos sh).trans (if_pos fun a ha => by
      rw [t3 ⟨a, ha⟩, flat_length fun i _ => ht _ i, List.length_range, mul_comm])) (by simp; omega) (by simp) ?_
    rw [List.getElem_map, List.getElem_range]
    exact holds_tags ht (r := fun _ => []) (fun a => by rw [t3, List.append_nil]) j
theorem last_holds (w : Member) : DeliversLast B w.c := by
  intro t rho τ d v m s sh ht hv hm h
  have bd := w.bounds
  have h0 : 0 < w.c.M := by omega
  have pn : w.c.parties = w.c.M + w.c.N := by simp [Committee.parties, sh]
  obtain ⟨t1, t2, t3⟩ := tag_helpers (r := fun a => (List.range w.c.M).flatMap (t a) ++ (ofFn (rho a) ++ wire (ofFn (τ a)) ++ ofFn (d a) ++ wire (v a) ++
    (List.finRange w.c.N).flatMap fun i => wire (m a i) ++ ofFn (s a i))) h0 h
  have tl (a) : ((List.range w.c.M).flatMap (t a)).length = 32 * w.c.M := by rw [flat_length fun i _ => ht a i, List.length_range, mul_comm]
  let x (a : Fin w.c.M) : List Cell := (ofFn (τ a), ofFn (d a)) :: (v a, []) :: ofFn fun i => (m a i, ofFn (s a i))
  have xl (a) : (x a).length = w.c.N + 2 := by rw [List.length_cons, List.length_cons, List.length_ofFn]
  have one (a : Fin w.c.M) : (if 32 * w.c.M + 32 ≤ (B a).tail.length then
      readAs cells (Laid (w.c.N + 2) (w.c.Last a)) ((B a).tail.drop (32 * w.c.M + 32)) else none) = some (x a) := by
    have := readAs_rest ((last_fixed w a).apart (w.c.N + 2)) (x := x a) ⟨xl a, fun i hi => match i with
      | 0 => by rw [List.getElem_cons_zero, Committee.Last]; dsimp only; rw [List.length_ofFn, List.length_ofFn]; exact ⟨by norm_num, by norm_num⟩
      | 1 => ⟨hv a, rfl⟩
      | i + 2 => by
        have lt : i < w.c.N := by have := xl a; omega
        simp only [x, List.getElem_cons_succ, List.getElem_ofFn, Committee.Last, hm, List.length_ofFn, and_true]
        exact if_congr ⟨fun g => ⟨_, g, rfl⟩, fun ⟨k, g, e⟩ => by cases Fin.ext (a := k) (b := ⟨i, lt⟩) e; exact g⟩ rfl rfl⟩ []
    rw [List.append_nil, if_pos rfl] at this
    rw [t3, if_pos (by simp only [List.length_append, tl, List.length_ofFn]; omega), ← List.drop_drop, List.drop_left' (tl a), ← this]
    simp only [List.append_assoc]
    rw [List.drop_left' List.length_ofFn, cells_cons, cells_cons, cells, List.ofFn_eq_map (f := fun i => (m a i, ofFn (s a i))), List.flatMap_map]
    simp only [List.append_assoc, List.nil_append]
  have got {q P} (hq : q < w.c.M + w.c.N) := fun hP => gets_of (B := B) (c := w.c) (q := q) (P := P) (by unfold relayKeys; simp only [t2]; rfl) t1
    ((if_neg (by simp [sh])).trans (congrArg (Option.map _) (every_some fun a ha => by rw [one ⟨a, ha⟩]; rfl))) (by simp [pn]) (by simpa using hq) hP
  refine ⟨fun j => got (by omega) ?_, fun i z hz => got (by omega) ?_⟩
  · rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
    exact holds_tags ht t3 j
  · obtain rfl : z = ⟨0, h0⟩ := Fin.ext hz
    let z : Party.Handed w.c i := ⟨rho ⟨0, h0⟩, τ ⟨0, h0⟩, d ⟨0, h0⟩, v, (m · i), (s · i), fun a => ⟨hv a, hm a i⟩⟩
    refine ⟨z, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [List.getElem_append_right (by simp), List.getElem_map, List.getElem_range, Option.mem_def,
      ← read_enc (enc := Party.Handed.bytes (i := i)) (x := z) fun z' e => (handed_inj (w := w) z z' (rest := []) (by rw [e, List.append_nil])).1]
    congr 1
    rw [Party.Handed.bytes, flat_fin]
    simp only [one, Option.getD_some, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    congr 1
    · rw [t3 ⟨0, h0⟩, ← add_zero (32 * w.c.M), cut_skip _ _ (tl _), List.append_assoc _ (wire (v _))]
      exact cut_head _ _ (by simp only [List.length_append, List.length_ofFn, wire_length])
    · congr 1
      congr 1
      funext a
      simp only [x, z, List.getD_cons_succ, List.getD_cons_zero]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn, cells_cons, cells_cons]
      simp only [cells, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem skips (w : Member) : Skips B w.c := by
  intro l t p h ht hn hp hq
  have key {k r} (e : relayKeys B w.c = tagged B w.c k r) (hr : ∀ x ∈ r, x.length = w.c.M) : l[p]? = some none := by
    rw [h, tagged] at e
    split_ifs at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e.symm
    have := hr x hx
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate, if_pos (by simp; omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 4 exact key (r := relayBatch B w.c.geo) (by unfold relayKeys; simp only [ht]; rfl) fun x hx => (batch_length hx).1
  all_goals
    refine key (by unfold relayKeys; simp only [ht]; rfl) fun x hx => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    simp [crossed]
theorem deliversKeys_hold : DeliversKeys := fun O w y _ => ⟨links_hold w, forms_hold O w y, lists_hold w, last_holds w, skips w⟩
end Refine.GyreHelpedBatch.Relay
