import MoulinHelped.Proof.Fast.BoxAll
import MoulinHelped.Proof.Fast.BoxPads
import MoulinHelped.Witness.ReleaseControls.Spec
open Common.Hop Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief.Ablation
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup}

/-- One phase on attempt 0 at the lone honest signer j, with the shift e on v and the shift f on w. -/
structure Lie (G : Setup) where (t : Task G) (j : Party G) (e : Fp) (f : Fq) (hot : ℕ → ℕ → Fp) (gv : Fp) (verdict withheld : Bool) (msg : Bytes := [])
variable (p : Lie G)
def d0 : Transcript G := ⟨p.t, [{ request := ([0], p.msg), fast := true }]⟩
def d1 : Transcript G := ⟨p.t, { sum := ofQ (Pi.single 0 p.f) } :: (d0 p).past⟩
def d2 (y : Vals) : Transcript G := ⟨p.t, { sum := y + ofP (Pi.single 0 p.e) } :: (d1 p).past⟩
def d3 (y z : Vals) : Transcript G := ⟨p.t, { sum := fun k => ((z k).1, -(z k).2) } :: (d2 p y).past⟩
def mine (k : ℕ) : Prop := k < 8 * #p.t.signers * 1 ∧ k % #p.t.signers = (p.t.signers.sort (· ≤ ·)).idxOf p.j
def show2 (v : Vals) : Vals := if p.withheld then fun k => ((v k).1, if mine p k then 0 else (v k).2) else v
def c0 : Call G := ⟨0, p.j, d0 p, fun _ => True, id, .w 0 0, 0, 0, 0, 0, p.hot⟩
def c1 : Call G := ⟨0, p.j, d1 p, fun _ => True, id, .testValue fun _ => some 0, 0, 0, 0, 0, p.hot⟩
def c2 (y : Vals) : Call G := ⟨0, p.j, d2 p y, fun _ => True, show2 p, .accept fun _ => some p.gv, 0, 0, 0, 0, p.hot⟩
def c3 (y z : Vals) : Call G := ⟨0, p.j, d3 p y z, if p.verdict then fun v => ∀ k, mine p k → -(z k).2 + (v k).2 = 0 else fun _ => True, id,
  .release fun _ => some p.gv, 0, 0, 0, 0, p.hot⟩
/-- The first three rounds, and the last round on the reported sum z, which wins if no cover is left. -/
def three (k : Vals → Vals → Caller G Bool) : Caller G Bool :=
  .ask (.inr (c0 p)) fun _ => .ask (.inr (c1 p)) fun y => .ask (.inr (c2 p (y.getD 0))) fun z => k (y.getD 0) (z.getD 0)
def fourth (y z : Vals) : Caller G Bool := .ask (.inr (c3 p y z)) fun r => .ret (r.elim false fun v => decide ((v 0).1 = 0))
def script : Caller G Bool := .ask (.inl 0) fun _ => three p (fourth p)

theorem live1 : (c1 p).live = [0] := by simp [Call.live, Call.ts, c1, d1, d0, stage, names]
theorem live2 (y) : (c2 p y).live = [0] := by simp [Call.live, Call.ts, c2, d2, d1, d0, stage, names]
theorem live3 (y z) : (c3 p y z).live = [0] := by simp [Call.live, Call.ts, c3, d3, d2, d1, d0, stage, names]
theorem own2 (y k) : (c2 p y).Own k ↔ mine p k := by rw [Call.Own, live2]; rfl
theorem own3 (y z k) : (c3 p y z).Own k ↔ mine p k := by rw [Call.Own, live3]; rfl
theorem apart {d d' : Transcript G} (h : d.past.length ≠ d'.past.length) : d ≠ d' := fun e => h (by rw [e])

variable (lone : p.t.signers \ G.corrupt = {p.j}) (few : #p.t.signers ≤ 128) {fresh : Bool}
theorem beside {c x : Call G} (ne : x.dg.past.length ≠ c.dg.past.length) (t : x.dg.task = c.dg.task) (h : x.hot = c.hot) (f : x.first = c.first)
    (s : stage x.step < stage c.step) : BesideF c fresh x := ⟨fun e => absurd e (apart ne), fun _ => ⟨t, h⟩, fun _ _ => by rw [if_pos f]; exact s⟩
theorem one_try : ([0] : List ℕ).Pairwise (· < ·) ∧ ∀ τ ∈ ([0] : List ℕ), τ < 32 := by simp
/-- The trail after three rounds. -/
abbrev trail (y : Vals) (l : Trail G) : Trail G := (.inr (c2 p y), true) :: (.inr (c1 p), true) :: (.inr (c0 p), true) :: l
include lone few in
theorem ruled_three {l : Trail G} {k} (o : ∃ r, (.inl 0, r) ∈ l) (old : ∀ x r, (.inr x, r) ∈ l → ∀ c : Call G, c.first = d0 p → c.hot = p.hot → BesideF c fresh x)
    (next : ∀ y z, Ruled (OkF p.verdict p.withheld fresh) (k y z) (trail p y l)) : Ruled (OkF p.verdict p.withheld fresh) (three p k) l := by
  have seat : p.j ∈ p.t.signers \ G.corrupt := by rw [lone]; exact mem_singleton_self _
  obtain ⟨r, o⟩ := o
  refine ⟨⟨⟨⟨seat, few⟩, by simp [c0, d0, stage], one_try, by simp [c0, stage], by simp [c0, stage], by simp [c0]⟩, ⟨_, o⟩, fun x y h => old x y h _ rfl rfl,
    by simp [c0, stage]⟩, fun r1 h1 => ?_⟩
  obtain ⟨y0, rfl⟩ := Option.isSome_iff_exists.1 (h1 (by simp [c0, stage]))
  refine ⟨⟨⟨⟨seat, few⟩, by simp [c1, d1, d0, stage], one_try, by simp [c1, stage], by simp [c1, stage], by simp [c1]⟩, ⟨_, List.mem_cons_of_mem _ o⟩, ?_,
    fun _ => ⟨c0 p, List.mem_cons_self, rfl, rfl, rfl, rfl, by simp [c1, stage], nofun⟩⟩, fun r2 h2 => ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq]
    rintro x y (⟨rfl, -⟩ | h)
    exacts [beside (by simp [c0, c1, d1, d0]) rfl rfl rfl (by simp [c0, c1, stage]), old x y h _ rfl rfl]
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (h2 (by simp [c1, stage]))
  refine ⟨⟨⟨⟨seat, few⟩, by simp [c2, d2, d1, d0, stage], one_try, by simp [c2, stage], fun w _ v v' h => ?_, by simp [c2]⟩,
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ o)⟩, ?_,
    fun _ => ⟨c1 p, List.mem_cons_self, rfl, rfl, rfl, rfl, fun _ => (live1 p).trans (live2 p _).symm, nofun⟩⟩, fun r3 h3 => ?_⟩
  · show show2 p v = show2 p v'
    simp only [show2, if_pos w]; funext k
    refine Prod.ext (h k).1 ?_
    dsimp only; split_ifs with m
    exacts [rfl, (h k).2 fun o => m ((own2 p _ k).1 o)]
  · simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq]
    rintro x y' (⟨rfl, -⟩ | ⟨rfl, -⟩ | h)
    · exact beside (by simp [c2, c1, d2, d1, d0]) rfl rfl rfl (by simp [c2, c1, stage])
    · exact beside (by simp [c2, c0, d2, d1, d0]) rfl rfl rfl (by simp [c2, c0, stage])
    · exact old x y' h _ rfl rfl
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 (h3 (by simp [c2, stage]))
  exact next y z
include lone few in
theorem ruled_fourth {l : Trail G} (o : ∃ r, (.inl 0, r) ∈ l) (old : ∀ x r, (.inr x, r) ∈ l → ∀ c : Call G, c.first = d0 p → c.hot = p.hot → BesideF c fresh x)
    (y z : Vals) : Ruled (OkF p.verdict p.withheld fresh) (fourth p y z) (trail p y l) := by
  have seat : p.j ∈ p.t.signers \ G.corrupt := by rw [lone]; exact mem_singleton_self _
  obtain ⟨r, o⟩ := o
  refine ⟨⟨⟨⟨seat, few⟩, by simp [c3, d3, d2, d1, d0, stage], one_try, ?_, by simp [c3, stage], by simp [c3]⟩,
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ o))⟩, ?_,
    fun _ => ⟨c2 p y, List.mem_cons_self, rfl, rfl, rfl, rfl, fun _ => (live2 p _).trans (live3 p _ _).symm, fun _ h => by cases h; rfl⟩⟩, fun _ _ => trivial⟩
  · simp only [own3]
    cases h : p.verdict
    · simp [c3, h]
    · simp only [c3, h, stage]; rfl
  · simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq]
    rintro x y' (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h)
    · exact beside (by simp [c3, c2, d3, d2, d1, d0]) rfl rfl rfl (by simp [c3, c2, stage])
    · exact beside (by simp [c3, c1, d3, d2, d1, d0]) rfl rfl rfl (by simp [c3, c1, stage])
    · exact beside (by simp [c3, c0, d3, d2, d1, d0]) rfl rfl rfl (by simp [c3, c0, stage])
    · exact old x y' h _ rfl rfl
include lone few in
theorem ruled (one : 0 < G.maxRuns) : Ruled (OkF p.verdict p.withheld fresh) (script p) [] :=
  ⟨⟨one, by simp⟩, fun _ _ => ruled_three p lone few ⟨_, List.mem_cons_self⟩ (by simp) (ruled_fourth p lone few ⟨_, List.mem_cons_self⟩ (by simp))⟩

/-- The box after the lone honest signer has sent v. -/
def after (c : Call G) (b : Box G) (v : Vals) : Box G := { b with
  pads := update b.pads c.dg (some (update ((b.pads c.dg).getD 0) c.seat v)), notes := update b.notes c.dg v
  marks := update b.marks c.seat (update (b.marks c.seat) c.dg (some v)) }
theorem sends_lone {c : Call G} (h : honest c.dg = {c.seat}) (z : c.all = 0 ∧ c.true' = 0 ∧ c.named = 0) (b : Box G) (u v : Vals) :
    b.sends c u v = (some (c.shown v), after c b v) := by
  have l : b.Last c := by simp [Box.Last, h]
  simp [Box.sends, Box.formed, after, l, h, z.1, z.2.1, z.2.2]
variable (V : Call G → Box G → Vals → Vals) (b : Box G) (u1 u2 w : Vals)
def b1 : Box G := after (c0 p) b 0
def v1 : Vals := V (c1 p) (b1 p b) u1
def b2 : Box G := after (c1 p) (b1 p b) (v1 p V b u1)
def v2 : Vals := V (c2 p (v1 p V b u1)) (b2 p V b u1) u2
def b3 : Box G := after (c2 p (v1 p V b u1)) (b2 p V b u1) (v2 p V b u1 u2)
def last : Call G := c3 p (v1 p V b u1) w
abbrev pays : Bool → Box G → ℝ≥0∞ := fun a _ => indB a
theorem val_open (k : Caller G Bool) : worth (lazy V) indB (.ask (.inl 0) fun _ => k) =
    avg (unif Guards) fun g => val (lazy V) pays k { guards := update 0 0 (nth g) } := by rw [worth, val_ask, lazy, Up.mean_map]
include lone in
theorem val_three (h0 : ∀ b u, V (c0 p) b u = 0) (k) : val (lazy V) pays (three p k) b = avg (unif Flat) fun _ => avg (unif Flat) fun u1 => avg (unif Flat) fun u2 =>
    val (lazy V) pays (k (v1 p V b (nth u1)) (show2 p (v2 p V b (nth u1) (nth u2)))) (b3 p V b (nth u1) (nth u2)) := by
  rw [three, val_ask, lazy, if_pos (show (c0 p).holds _ from trivial), Up.mean_map]
  refine Up.mean_congr _ fun u0 _ => ?_
  rw [sends_lone (c := c0 p) lone ⟨rfl, rfl, rfl⟩, h0, val_ask, lazy, if_pos (show (c1 p).holds _ from trivial), Up.mean_map]
  refine Up.mean_congr _ fun u1 _ => ?_
  rw [sends_lone (c := c1 p) lone ⟨rfl, rfl, rfl⟩, val_ask, lazy, if_pos (show (c2 p _).holds _ from trivial), Up.mean_map]
  refine Up.mean_congr _ fun u2 _ => ?_
  rw [sends_lone (c := c2 p _) lone ⟨rfl, rfl, rfl⟩]; rfl
include lone in
theorem val_fourth : val (lazy V) pays (fourth p (v1 p V b u1) w) (b3 p V b u1 u2) = if (last p V b u1 w).holds (v2 p V b u1 u2) then
    avg (unif Flat) fun u3 => indB (decide ((V (last p V b u1 w) (b3 p V b u1 u2) (nth u3) 0).1 = 0)) else 0 := by
  have l : (b3 p V b u1 u2).last (last p V b u1 w) = v2 p V b u1 u2 := by
    have e : back (last p V b u1 w).dg 1 = d2 p (v1 p V b u1) := rfl
    rw [Box.last, e]; simp [b3, after, c2, last, c3]
  rw [fourth, val_ask, lazy, ← l]
  refine (apply_ite (avg · _) ..).trans (ite_congr rfl (fun _ => ?_) fun _ => ?_)
  · rw [Up.mean_map]
    refine Up.mean_congr _ fun u3 _ => ?_
    rw [sends_lone (c := c3 p _ _) lone ⟨rfl, rfl, rfl⟩, val_ret]; rfl
  · exact (avg_pure _ _).trans (val_ret ..)

theorem note0 : (b1 p b).notes (d0 p) = 0 := by simp [b1, after, c0]
theorem note1 : (b2 p V b u1).notes (d1 p) = v1 p V b u1 := by simp [b2, after, c1]
theorem err1 : (b1 p b).err (c1 p) 0 = ofQ (Pi.single 0 p.f) := by
  show _ - (b1 p b).notes (d0 p) = _
  rw [note0, sub_zero]; rfl
theorem err2 : (b2 p V b u1).err (c2 p (v1 p V b u1)) 0 = ofP (Pi.single 0 p.e) := by
  show (v1 p V b u1 + _) - (b2 p V b u1).notes (d1 p) = _
  rw [note1, add_sub_cancel_left]
theorem err31 : (b3 p V b u1 u2).err (last p V b u1 w) 1 = ofP (Pi.single 0 p.e) := by
  show (v1 p V b u1 + _) - update (b2 p V b u1).notes (d2 p _) _ (d1 p) = _
  rw [update_of_ne (apart (by simp [d2])), note1, add_sub_cancel_left]
theorem err32 : (b3 p V b u1 u2).err (last p V b u1 w) 2 = ofQ (Pi.single 0 p.f) := by
  show _ - update (update (b1 p b).notes (d1 p) _) (d2 p _) _ (d0 p) = _
  rw [update_of_ne (apart (by simp [d2, d1, d0])), update_of_ne (apart (by simp [d1])), note0, sub_zero]; rfl

theorem cut_one' {n : ℕ × ℕ} {k : ℕ} {x : Vals} (h : k < n.1) : (cut n x k).1 = (x k).1 := if_pos h
theorem first_at (x : Fp) : avg (unif Flat) (fun u => indB (decide ((nth u 0).1 = x))) ≤ (Moulin.P : ℝ≥0∞)⁻¹ := by
  let f : Flat →+ Fp := (AddMonoidHom.fst Fp Fq).comp (Pi.evalAddMonoidHom (fun _ => Twin) ⟨0, by norm_num⟩)
  have := Up.mean_unif_onto f (fun x => ⟨fun _ => (x, 0), rfl⟩) fun a => if a = x then 1 else 0
  have two := Up.mean_unif_point x
  rw [ZMod.card] at two
  refine le_of_eq (Eq.trans (Up.mean_congr _ fun u _ => ?_) (this.trans (Eq.trans (Up.mean_congr _ fun a _ => by congr) two)))
  have e : (nth u 0).1 = f u := rfl
  simp [indB, e]
include lone in
theorem ideal_fourth (lie : p.e ≠ 0 ∨ p.f ≠ 0) : val boxI pays (fourth p (v1 p ideal b u1) w) (b3 p ideal b u1 u2) ≤ (Moulin.P : ℝ≥0∞)⁻¹ := by
  rw [val_fourth p lone]
  split_ifs
  swap; · exact zero_le
  refine le_of_eq_of_le (Up.mean_congr _ fun u3 _ => ?_) (first_at 0)
  congr 3
  have l : (last p ideal b u1 w).live = [0] := live3 ..
  have no : ¬ ((b3 p ideal b u1 u2).True (last p ideal b u1 w) 0 ∧ ((b3 p ideal b u1 u2).err (last p ideal b u1 w) 1 0).1 = 0) := fun ⟨x, y⟩ => by
    have x := x 0 (by norm_num)
    rw [show stage (last p ideal b u1 w).step - 1 = 2 from rfl, err32, show (last p ideal b u1 w).ts = [0] from rfl] at x
    rw [err31] at y
    simp [ofP, ofQ] at x y
    exact lie.elim (· y) (· x)
  show (cut (1280 * (last p ideal b u1 w).live.length, 0) _ 0).1 = _
  rw [l, cut_one' (by simp)]
  exact congrArg Prod.fst (if_neg fun h => no ⟨h.1, h.2.1⟩)
include lone in
theorem ideal_le (lie : p.e ≠ 0 ∨ p.f ≠ 0) : worth boxI indB (script p) ≤ (Moulin.P : ℝ≥0∞)⁻¹ := by
  rw [script, val_open]
  refine Up.mean_le _ fun g _ => ?_
  rw [val_three p lone ideal _ fun _ _ => rfl]
  exact Up.mean_le _ fun _ _ => Up.mean_le _ fun u1 _ => Up.mean_le _ fun u2 _ => ideal_fourth p lone _ _ _ _ lie

theorem rows_one' (n : ℕ × ℕ) (x : ℕ → Vals) : rows [0] n x = cut n (x 0) := funext fun k => Prod.ext
  (by rw [rows_fst]; simp only [List.length_singleton, mul_one, cut]; split_ifs with h
      exacts [by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl, rfl])
  (by rw [rows_snd]; simp only [List.length_singleton, mul_one, cut]; split_ifs with h
      exacts [by rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl, rfl])
theorem element_head (v : Vals) : MacField.element v 0 = MacField.wide v := congrArg MacField.wide (funext fun k => by simp [skip])
variable (z : Bool)
/-- The masks φ and φ_w of attempt 0. -/
abbrev mask : K × MacField.Kq := MacField.wide (macOf p.t 0 fun _ => b.guards 0)
theorem v1_eq : v1 p (realF · · z) b u1 = cut (0, 8) (inner (b.guards 0) (skip (0, 0) (-ofQ (Pi.single 0 p.f))) - macOf p.t 0 fun _ => b.guards 0) := by
  show rows (c1 p).live (0, 8) (fun τ => inner (b.guards 0) (skip (0, 1536 * [0].idxOf τ) (-(b1 p b).err (c1 p) 0)) - macOf p.t τ fun _ => b.guards 0) = _
  rw [live1, rows_one', err1]; rfl
theorem v2_eq : let y := v1 p (realF · · z) b u1
    v2 p (realF · · z) b u1 u2 = cut (4, 8 * #p.t.signers) (MacField.narrow ((MacField.wide (b.guards 0)).1 * gapF (c2 p y) z (fun _ => some p.gv) p.e 0 - (mask p b).1, 0) +
      ofQ fun k => (macTimes p.t 0 (fun _ => b.guards 0) (mask p b + MacField.wide (y + ofP (Pi.single 0 p.e))) k).2) := by
  intro y
  show rows (c2 p y).live (4, 8 * #p.t.signers) (fun τ => MacField.narrow ((MacField.wide (b.guards 0)).1 * gapF (c2 p y) z (fun _ => some p.gv)
    ((b2 p (realF · · z) b u1).err (c2 p y) 0 ((c2 p y).live.idxOf τ)).1 τ - (MacField.wide (macOf p.t τ fun _ => b.guards 0)).1, 0) +
    ofQ fun k => (macTimes p.t τ (fun _ => b.guards 0) (MacField.wide (macOf p.t τ fun _ => b.guards 0) +
      MacField.element (y + ofP (Pi.single 0 p.e)) ((c2 p y).live.idxOf τ)) k).2) = _
  rw [live2, rows_one', err2, show [0].idxOf 0 = 0 from rfl, element_head]
  simp [ofP]
theorem show_fst (v : Vals) (k : ℕ) : (show2 p v k).1 = (v k).1 := by unfold show2; split_ifs <;> rfl
theorem wide_fst {v : Vals} {x : K} (h : ∀ a : Fin 4, (v a).1 = (MacField.narrow (x, 0) a).1) : (MacField.wide v).1 = x :=
  (congrArg ofCoords (funext h)).trans (congrArg Prod.fst (MacField.wide_narrow (x, 0)))
/-- Round 3 shows the MAC key times the gap, less φ. -/
theorem shown_fst : (MacField.wide (show2 p (v2 p (realF · · z) b u1 u2))).1 =
    (MacField.wide (b.guards 0)).1 * gapF (c2 p (v1 p (realF · · z) b u1)) z (fun _ => some p.gv) p.e 0 - (mask p b).1 :=
  wide_fst fun a => by rw [show_fst, v2_eq, cut_one' a.2]; exact add_zero _
/-- A report of -φ removes the cover. -/
theorem opens (h : (MacField.wide w).1 = -(mask p b).1) (u3 : Vals) : (realF (last p (realF · · z) b u1 w) (b3 p (realF · · z) b u1 u2) z u3 0).1 = 0 := by
  show (rows (last p (realF · · z) b u1 w).live (1280, 0) (fun τ => macTimes p.t τ (fun _ => b.guards 0)
    (MacField.wide (macOf p.t τ fun _ => b.guards 0) + MacField.element (fun k => ((w k).1, -(w k).2)) ((last p (realF · · z) b u1 w).live.idxOf τ))) 0).1 = 0
  rw [show (last p (realF · · z) b u1 w).live = [0] from live3 .., rows_one', cut_one' (by simp), show [0].idxOf 0 = 0 from rfl, element_head,
    guarded_fst _ _ (by norm_num), Prod.fst_add, show (MacField.wide fun k => ((w k).1, -(w k).2)).1 = _ from h, add_neg_cancel, zero_mul, map_zero, nth_nil]
/-- On a true w the own verdict is 0. -/
theorem verdict_zero (f0 : p.f = 0) {k : ℕ} (hk : k < 8 * #p.t.signers) : (v2 p (realF · · z) b u1 u2 k).2 = 0 := by
  have e : (MacField.wide (v1 p (realF · · z) b u1 + ofP (Pi.single 0 p.e))).2 = -(mask p b).2 := by
    show MacField.coordsq.symm _ = -MacField.coordsq.symm _
    rw [← map_neg]
    refine congrArg _ (funext fun a => ?_)
    have i0 : inner (b.guards 0) (skip (0, 0) (-ofQ (Pi.single 0 p.f))) = 0 := by
      have : skip (0, 0) (-ofQ (Pi.single 0 p.f)) = 0 := by funext k; simp [skip, ofQ, f0]
      have z (e : ℕ) : (MacField.element (0 : Vals) e).2 = 0 := (element_zero2 0 e).2 fun _ _ => rfl
      rw [this, inner]; funext k; simp [z, MacField.narrow, nth_nil]
    rw [v1_eq, i0]
    simp [cut, ofP]
  rw [v2_eq]
  refine (if_pos hk).trans ?_
  rw [narrow_ofQ]; dsimp only
  rw [guarded_snd _ _ hk, Prod.snd_add, e, add_neg_cancel, zero_mul, map_zero, nth_nil]
include lone in
theorem real_fourth (h : (MacField.wide w).1 = -(mask p b).1) (h' : ∀ k, (w k).2 = (show2 p (v2 p (realF · · z) b u1 u2) k).2)
    (pass : p.verdict = false ∨ p.withheld = false ∨ p.f = 0) :
    val (lazy (realF · · z)) pays (fourth p (v1 p (realF · · z) b u1) w) (b3 p (realF · · z) b u1 u2) = 1 := by
  rw [val_fourth p lone, if_pos]
  · exact (Up.mean_congr _ fun u3 _ => by rw [opens p _ _ _ _ z h]; simp [indB]).trans (Up.mean_const _ 1)
  · simp only [last, c3]
    split_ifs with e
    · intro k m
      rw [h']
      by_cases o : p.withheld
      · rw [verdict_zero p _ _ _ z ((pass.resolve_left (by simp [e])).resolve_left (by simp [o])) (by simpa using m.1)]
        simp [show2, o, m]
      · simp [show2, o]
    · trivial
theorem sure {α : Type} (d : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a = 1) : avg d g = 1 := (Up.mean_congr _ fun a _ => h a).trans (Up.mean_const _ 1)
include lone in
theorem real_eq_one (gap : ∀ y, gapF (c2 p y) z (fun _ => some p.gv) p.e 0 = 0) (pass : p.verdict = false ∨ p.withheld = false ∨ p.f = 0) :
    worth (lazy (realF · · z)) indB (script p) = 1 := by
  rw [script, val_open]
  refine sure _ fun g => ?_
  rw [val_three p lone _ _ fun _ _ => rfl]
  exact sure _ fun _ => sure _ fun u1 => sure _ fun u2 => real_fourth p lone _ _ _ _ z (by rw [shown_fst, gap, mul_zero, zero_sub]) (fun _ => rfl) pass

abbrev duo : Setup := ⟨3, 1, 1, 1, 0, 32, {0}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
abbrev task : Task duo := .batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 0, 0, {1, 2}⟩
theorem duo_on (ρ : ℕ) : duo.members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, h, eq_comm]
theorem duo_ok : duo.Ok := by
  refine ⟨fun j => ⟨by simp, by simp; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, ?_, ?_⟩⟩
  · exact (card_le_card inter_subset_right).trans (by simp)
  · rw [duo_on]; by_cases h : ρ = 0
    · right; simp [h, Setup.minBatch]
    · left; simp [h]
theorem signers_eq : task.signers = {0, 1} := by decide
theorem small {Z : Finset ℕ} (h : #Z = 2 ∧ Z ⊆ (univ : Finset (Party duo)).image duo.point) : Small (G := duo) (.batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 0, 0, Z⟩) :=
  ⟨rfl, ⟨by simp [Task.parties, Task.committee, duo_on], by simp [Task.parties], ⟨by simp [Setup.minBatch], h⟩, by simp⟩, rfl, rfl⟩
theorem bare_three {p : Lie G} (s : Small p.t) (lone : p.t.signers \ G.corrupt = {p.j}) {k} (h : ∀ y z, Uncovers (k y z)) : Uncovers (three p k) :=
  ⟨⟨s, lone, rfl, rfl, rfl⟩, (if_neg (by simp [c0, stage])).mpr fun _ => ⟨⟨s, lone, rfl, rfl, rfl⟩, (if_neg (by simp [c1, stage])).mpr fun _ =>
    ⟨⟨s, lone, rfl, rfl, rfl⟩, (if_neg (by simp [c2, stage])).mpr fun _ => h _ _⟩⟩⟩
theorem bare_fourth {p : Lie G} (s : Small p.t) (lone : p.t.signers \ G.corrupt = {p.j}) (y z) : Uncovers (fourth p y z) :=
  ⟨⟨s, lone, rfl, rfl, rfl⟩, (if_pos rfl).mpr ⟨rfl, fun _ => rfl⟩⟩
theorem task_small : Small task := small (by decide)
theorem opens_of (e f hot gv v w z) (lie : e ≠ 0 ∨ f ≠ 0) (pass : v = false ∨ w = false ∨ f = 0)
    (gap : ∀ y, gapF (c2 (⟨task, 1, e, f, hot, gv, v, w, []⟩ : Lie duo) y) z (fun _ => some gv) e 0 = 0) : Opens z v w true :=
  let p : Lie duo := ⟨task, 1, e, f, hot, gv, v, w, []⟩
  have lone : p.t.signers \ duo.corrupt = {p.j} := by show task.signers \ duo.corrupt = {1}; rw [signers_eq]; decide
  ⟨duo, script p, duo_ok, rfl, fun _ => bare_three task_small lone (bare_fourth task_small lone), ruled p lone (by show #task.signers ≤ _; rw [signers_eq]; decide) one_pos, real_eq_one p lone z gap pass, ideal_le p lone lie⟩
/-- A test value that admits cell 0. -/
def admits : Fp := ((1341888974713 + 2 ^ 37 - 1 : ℕ) : Fp)
theorem admitted : Admitted Class.c32.row admits 0 := by unfold Admitted admits; decide +kernel
theorem accepted (f v w y) : (c2 (⟨task, 1, 0, f, fun _ j => if j = 0 then 1 else 0, admits, v, w, []⟩ : Lie duo) y).acc (fun _ => some admits) 0 = 1 := by
  show ∑ j ∈ range 120 with Admitted Class.c32.row admits j, (if j = 0 then (1 : Fp) else 0) = 1
  rw [sum_ite_eq', if_pos (mem_filter.2 ⟨by simp, admitted⟩)]
theorem noFactor : Opens false true true true := opens_of (-1) 0 0 0 _ _ _ (.inl (by simp)) (by simp) fun y => by simp [gapF, Call.acc, c2]
theorem noVerdict : Opens true false true true := opens_of 0 1 _ _ _ _ _ (.inr one_ne_zero) (by simp) fun y => by rw [gapF, accepted]; simp
theorem notWithheld : Opens true true false true := opens_of 0 1 _ _ _ _ _ (.inr one_ne_zero) (by simp) fun y => by rw [gapF, accepted]; simp
/-- Two phases on attempt 0, which the test rejects. The second shifts v by 1, so the two sums of round 3 differ by the MAC key. -/
def once : Lie duo := ⟨task, 1, 0, 0, 0, 0, true, true, []⟩
def twice : Lie duo := ⟨task, 1, 1, 0, 0, 0, true, true, [0]⟩
def report (x x' : Vals) : Vals := fun k =>
  ((MacField.narrow ((MacField.wide x).1 + AdjoinRoot.root _ * ((MacField.wide x).1 - (MacField.wide x').1), 0) k).1, (x' k).2)
def again : Caller duo Bool := .ask (.inl 0) fun _ => three once fun _ x => three twice fun y x' => fourth twice y (report x x')
theorem notFresh : Opens true true true false := by
  have lone : task.signers \ duo.corrupt = {1} := by rw [signers_eq]; decide
  have few : #task.signers ≤ 128 := by rw [signers_eq]; decide
  have ne : d0 once ≠ d0 twice := fun e => by simpa [d0, once, twice] using congrArg (fun d => (d.past.headD {}).request.2) e
  have old (y r) : ∀ x s, (.inr x, s) ∈ trail once y [(.inl 0, r)] → ∀ c : Call duo, c.first = d0 twice → c.hot = twice.hot → BesideF c false x := by
    intro x s h c first hot
    have far : x.first = d0 once ∧ x.hot = 0 := by
      simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, false_and, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩
    have tail {a : Call duo} {l : Lie duo} (h : a.first = d0 l) : a.dg.past.getLast? = (d0 l).past.getLast? := by
      have e : a.dg.past.drop (stage a.step) = (d0 l).past := congrArg (·.past) h
      rw [← List.take_append_drop (stage a.step) a.dg.past, e]; simp [d0]
    refine ⟨fun e => absurd ?_ ne, fun _ => ⟨(congrArg (·.task) far.1).trans (congrArg (·.task) first).symm, far.2.trans hot.symm⟩,
      fun _ _ => by rw [if_neg (by rw [far.1, first]; exact ne)]; nofun⟩
    have := (tail far.1).symm.trans (e ▸ tail first)
    simp [d0, once, twice] at this
  refine ⟨duo, again, duo_ok, rfl, fun _ => bare_three (p := once) task_small lone fun _ _ => bare_three (p := twice) task_small lone fun _ _ => bare_fourth (p := twice) task_small lone _ _, ⟨⟨one_pos, by simp⟩, fun r _ => ruled_three once lone few ⟨_, List.mem_cons_self⟩ (by simp) fun y x =>
    ruled_three twice lone few ⟨_, by simp; rfl⟩ (old y _) fun y' x' => ruled_fourth twice lone few ⟨_, by simp; rfl⟩ (old y _) _ _⟩, ?_, ?_⟩
  · rw [again, val_open]
    refine sure _ fun g => ?_
    rw [val_three once lone _ _ fun _ _ => rfl]
    refine sure _ fun _ => sure _ fun u1 => sure _ fun u2 => ?_
    rw [val_three twice lone _ _ fun _ _ => rfl]
    refine sure _ fun _ => sure _ fun u1' => sure _ fun u2' => real_fourth twice lone _ _ _ _ true ?_ (fun _ => rfl) (.inr (.inr rfl))
    rw [wide_fst (v := report _ _) fun _ => rfl, shown_fst, shown_fst]
    simp only [gapF, Call.acc, c2, once, twice, mask, b3, b2, b1, after, Pi.zero_apply, sum_const_zero, map_zero, neg_zero, map_neg, map_one, if_true]
    ring
  · rw [again, val_open]
    refine Up.mean_le _ fun g _ => ?_
    rw [val_three once lone ideal _ fun _ _ => rfl]
    refine Up.mean_le _ fun _ _ => Up.mean_le _ fun u1 _ => Up.mean_le _ fun u2 _ => ?_
    rw [val_three twice lone ideal _ fun _ _ => rfl]
    exact Up.mean_le _ fun _ _ => Up.mean_le _ fun u1 _ => Up.mean_le _ fun u2 _ => ideal_fourth twice lone _ _ _ _ (.inl one_ne_zero)
theorem fails {z v w r : Bool} : Opens z v w r → ¬ VeilsF z v w r := fun ⟨G, A, _, one, _, R, real, ideal⟩ h => by
  have := (h G Bool indB A (fun a => by cases a <;> simp [indB]) R).trans (add_le_add_left ideal _)
  rw [real, one] at this
  have a : (Moulin.P : ℝ≥0∞)⁻¹ ≤ 4⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast (by decide +kernel : 4 ≤ Moulin.P))
  have b : ((1 : ℕ) : ℝ≥0∞) / 2 ^ 169 ≤ 4⁻¹ := by
    rw [Nat.cast_one, one_div]; exact ENNReal.inv_le_inv.2 (by exact_mod_cast (by norm_num : (4 : ℕ) ≤ 2 ^ 169))
  have := ENNReal.toReal_mono (by simp) (this.trans (add_le_add a b))
  rw [ENNReal.toReal_add (by simp) (by simp)] at this
  norm_num at this
theorem formed_iff (c : Call G) : FormedF c true true ↔ c.Formed :=
  ⟨fun h => ⟨h.seat, h.stage, h.ts, by simpa using h.holds, h.shown rfl, h.plain⟩, fun h => ⟨h.seat, h.stage, h.ts, by simpa using h.holds, fun _ => h.shown, h.plain⟩⟩
theorem beside_iff (c x : Call G) : BesideF c true x ↔ c.Beside x :=
  ⟨fun h => ⟨h.same, h.batch, by simpa using h.chain⟩, fun h => ⟨h.same, h.batch, by simpa using h.chain⟩⟩
theorem same : VeilsF true true true true ↔ Veils := by
  have e (G : Setup) : (OkF true true true : Trail G → Ask G → Prop) = Ok := by
    funext l x; cases x
    · rfl
    · simp only [OkF, Ok, formed_iff, beside_iff]
  simp only [VeilsF, Veils, e]; rfl
/-- Two honest signers, of which one sends its first two messages. -/
def pair : Lie duo := ⟨.batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 0, 0, {2, 3}⟩, 1, 0, 0, 0, 0, true, true, []⟩
def both : Caller duo Bool := .ask (.inl 0) fun _ => .ask (.inr (c0 pair)) fun x => .ask (.inr (c1 pair)) fun y => .ret (decide ((y.getD 0 0).1 = (x.getD 0 0).1))
theorem repeats : Repeats := by
  have s : pair.t.signers = {1, 2} := by decide
  have seat : pair.j ∈ pair.t.signers \ duo.corrupt ∧ #pair.t.signers ≤ 128 := by rw [s]; decide
  have cut0 : (0 : Vals) = cut (2 ^ 21, 2 ^ 21) 0 := by funext k; simp [cut]; rfl
  have other {d : Transcript duo} (h : d.task = pair.t) : (2 : Party duo) ∈ (honest d).erase 1 := by rw [honest, h, s]; decide
  refine ⟨duo, c0 pair, c1 pair, duo_ok, small (by decide), by show #(pair.t.signers \ duo.corrupt) = 2; rw [s]; decide, rfl, rfl, rfl, rfl, by simp [c0, c1], ?_⟩
  show Ruled _ both [] ∧ worth _ _ both = 1 ∧ worth _ _ both ≤ _
  refine ⟨⟨⟨⟨one_pos, by simp⟩, trivial⟩, fun r _ => ⟨⟨⟨(formed_iff _).1 ⟨seat, by simp [c0, d0, stage], one_try, by simp [c0, stage],
    by simp [c0, stage], by simp [c0]⟩, ⟨_, List.mem_cons_self⟩, by simp, by simp [c0, stage]⟩, cut0, fun x h => by simpa using (h 2 (other rfl)).1⟩, fun r1 h1 => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨y0, rfl⟩ := Option.isSome_iff_exists.1 (h1 (by simp [c0, stage]))
    refine ⟨⟨⟨(formed_iff _).1 ⟨seat, by simp [c1, d1, d0, stage], one_try, by simp [c1, stage], by simp [c1, stage], by simp [c1]⟩,
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_, fun _ => ⟨c0 pair, List.mem_cons_self, rfl, rfl, rfl, rfl, by simp [c1, stage], nofun⟩⟩, cut0, fun x h => ?_⟩,
      fun _ _ => trivial⟩
    · simp only [List.mem_cons, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, false_and, List.not_mem_nil, or_false]
      rintro x y ⟨rfl, -⟩; exact (beside_iff ..).1 (beside (by simp [c0, c1, d1, d0]) rfl rfl rfl (by simp [c0, c1, stage]))
    · obtain ⟨m, e, -⟩ := h 2 (other rfl)
      have m : x 2 = c0 pair := by simpa using m
      rw [m] at e; exact absurd e (by decide)
  · rw [both, worth, val_ask, eagerF, Up.mean_pure', val_ask, eagerF, if_pos (show (c0 pair).holds _ from trivial), Up.mean_map]
    refine sure _ fun v => ?_
    have e : (c1 pair).first = (c0 pair).first := rfl
    rw [val_ask, eagerF, if_pos (show (c1 pair).holds _ from trivial)]
    simp only [Box.formed, e, if_false, Bool.false_eq_true, update_self, Option.elim]
    simp [val_ret, indB, c0, c1]
  · rw [both, val_open]
    refine Up.mean_le _ fun g _ => ?_
    rw [val_ask, lazy, if_pos (show (c0 pair).holds _ from trivial), Up.mean_map]
    refine Up.mean_le _ fun u0 _ => ?_
    rw [val_ask, lazy, if_pos (show (c1 pair).holds _ from trivial), Up.mean_map]
    refine le_of_eq_of_le (Up.mean_congr _ fun u1 _ => ?_)
      (first_at ((Box.sends (c0 pair) { guards := update 0 0 (nth g) } (nth u0) 0).1.getD 0 0).1)
    have n : ¬ (Box.sends (c0 pair) { guards := update 0 0 (nth g) } (nth u0) 0).2.Last (c1 pair) := fun h => by
      simpa [Box.sends, Box.formed, c0, pair] using h 2 (other rfl)
    have e (b : Box duo) (h : ¬ b.Last (c1 pair)) : (b.sends (c1 pair) (nth u1) 0).1 = some (nth u1) := by
      simp only [Box.sends, Box.formed, if_neg h]; simp [c1]
    rw [val_ret, e _ n]; rfl
theorem padsSame : PadsF true ↔ Pads := by
  have e (G : Setup) : (eagerF true : Host G) = eager := by funext x b; cases x <;> rfl
  simp only [PadsF, Pads, e]
theorem padsFail : ¬ PadsF false := fun h => by
  obtain ⟨G, c, c', -, -, -, -, -, -, -, -, R, real, ideal⟩ := repeats
  rw [← h G Bool indB _ R, real] at ideal
  exact absurd (ENNReal.le_inv_iff_le_inv.1 ideal) (by rw [inv_one]; exact_mod_cast (by decide +kernel : ¬ Moulin.P ≤ 1))
theorem controls : Controls := ⟨same, same.2 veils, ⟨noFactor, noVerdict, notWithheld, notFresh⟩, 
  ⟨fails noFactor, fails noVerdict, fails notWithheld, fails notFresh⟩, padsSame, padsSame.2 pads, repeats, padsFail⟩
end MoulinHelped.Brief.Ablation
