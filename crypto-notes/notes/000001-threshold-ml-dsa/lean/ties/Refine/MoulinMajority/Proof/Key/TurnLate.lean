import Refine.MoulinMajority.Proof.Key.Turn
open Common MoulinMajority
/-! # One round of key generation past the commit point, and the calls at its ends -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} {X : Tables} {role : Role} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y : Bytes}
  {s : keygen.KeyGen} {H : Here G} {sid : Dig} {keep : OutputShares}

theorem names_fault (f : Fault) (l : Line) : Names (faultOf f) (.failed f) l := by cases f <;> rfl
theorem LateGoes.answered {s0 f r} (h : LateGoes X role ρ y sid keep s0 H f r) : LateGoes X role ρ y sid keep s0 H (Key.answered X f) r := by
  cases f with
  | ask => exact h.2.elim
  | _ => exact h
theorem Stores.turn {s0 f r} (h : Stores X role y keep s0 H f r) (cl : Closed s0.ch) (st : H.l.start = 0) :
    LateTurn X role ρ y sid keep H (answered X f) r := by
  cases f with
  | fail => exact ⟨h.1, show Closed r.2.ch from h.2 ▸ cl⟩
  | ask z k =>
    cases z with
    | store key share =>
      obtain ⟨a, b, x, v, q1, q2, q3, q4, q5, q6⟩ := h
      exact ⟨a, b, x, v, q1, q2, q3, q6.more, q4, q5, q6.flies, q6.back, st⟩
    | _ => exact h.elim
  | _ => exact h.elim
/-- A round past the commit point. A follower gets no piece of the spread, so for it lst is then any row of values that fit. -/
theorem late_turn {k} (h : LateAt X role ρ y sid keep s H k) (w : Waiting' X role s H) (inc : Slice U8) (seed : Array U8 64#usize) {x}
    (p : Passes X role H (unframe (bytes inc.val)) x) (o : Host) {lst : Party G → Vals}
    (hl : if role = .follower ∧ H.l.n = 25 then (fit G.point H.l.task.parties H.l.task.f lst).isSome = true
      else lst = (H.landingAt X x (unframe (bytes inc.val)).1).lst) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ let z := (unframe (bytes inc.val)).1
      LateTurn X role ρ y sid keep (H.afterAt X o x z) (answered X (k (H.landingAt X x z).r lst)) ⦄ := by
  have L := land_spec h.ch w (fun n => absurd n h.past) inc
  generalize unframe (bytes inc.val) = z at p L hl ⊢
  obtain ⟨z, z'⟩ := z
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, T⟩
  obtain ⟨d, rfl, hd, hc⟩ := takes_of T h.runs p
  have rd : c.round.val = H.l.n + 2 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := w.start; omega
  have st : (H.afterAt X o x z).l.start = 0 := (after_link (X := X) (H := H) o x z).2.2.2.2.1.trans w.start
  have hn : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases h.stage with q | q | q | q <;> have := q.1 <;> omega
  have hc' := hc.afterAt h.past o
  have rv := rows_val
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split
  · omega
  · omega
  · omega
  · omega
  · have n : H.l.n = 23 := by omega
    simp only [Std.lift, bind_tc_ok, secret_deref]
    refine spec_bind (sums_spec (X := X) h hd n).1 fun v hv => spec_bind (sums_spec (X := X) h hd n).2 fun v1 hv1 =>
      spec_bind (min_spec _ _) fun i hi => spec_bind (seeds_spec h (by rw [hi, rv]; simp)) fun q hq =>
      spec_bind (list_seeds_spec h hc' n rfl hq hv hv1 lst) fun m u => spec_bind (u.answered.send st) fun ⟨v, c2⟩ q => (spec_ok _).2 q
  · obtain rfl : lst = _ := (if_neg (by omega)).mp hl
    refine spec_bind (open_image_spec h hd hc' (by omega)) ?_
    rintro ⟨_ | _, s1⟩ u
    · simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]; exact spec_bind (u.send st) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (u.stop cl)
  · have n : H.l.n = 25 := by omega
    refine spec_bind (list_image_spec h hd hc' n (lst := lst) (by simpa only [n, and_true] using hl)) ?_
    rintro (_ | _) u
    · simp only [try_ok, bind_tc_ok]; exact spec_bind (u.answered.send st) fun ⟨v, c2⟩ q => (spec_ok _).2 q
    · simp only [try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 (u.answered.stop cl)
  · obtain rfl : lst = _ := (if_neg (by omega)).mp hl
    exact spec_mono (store_spec h hd hc' (by omega)) fun r u => u.turn cl st
  · have : c.round.val ≠ 25 ∧ c.round.val ≠ 26 ∧ c.round.val ≠ 27 ∧ c.round.val ≠ 28 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    omega
/-- A round after the share is stored takes the reply and then refuses. -/
theorem stored_turn (hc : ChannelIs role false 0 s.ch H) (w : Waiting' X role s H) (hn : H.l.n = 27) (hr : role ≠ .replay) (inc : Slice U8) (seed) {x}
    (p : Passes X role H (unframe (bytes inc.val)) x) : keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => r.1 = .Err .OutOfTurn ∧ Ended r.2 ⦄ := by
  have L := land_spec hc w (fun n => by omega) inc
  unfold keygen.KeyGen.round
  refine spec_bind L ?_
  rintro ⟨r, _⟩ ⟨c, rfl, cl, T⟩
  obtain ⟨d, rfl, hd, hc⟩ := takes_of T hr p
  have rd : c.round.val = 29 := by have : c.round.val + H.l.start = H.l.n + 1 + 1 + 0 := hc.round; have := w.start; omega
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  split <;> try omega
  rw [if_pos (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac), if_neg (by scalar_tac)]
  exact (spec_ok _).2 ⟨rfl, cl⟩
/-- The state in which the first message has left. -/
theorem new_spec (hw : System.Platform.numBits = 64) (L : Laid G) {c : committee.Committee} (hc : CommitteeIs (G := G) c ρ y) {ch g m}
    (ht : H.l.task = .keygen ρ) (hp : H.l.parts = taskParts X y [] [] (.keygen ρ : MoulinMajority.Task G)) (h0 : H.l.n = 0 ∧ H.l.attempts = 0 ∧ H.l.start = 0 ∧ H.past = [])
    (hr : role ≠ .replay) (hch : ChannelIs role false 0 ch H) (hm : MessageIs X role H H.l.last m) (hz : role ≠ .follower → H.Sized X)
    (hg : role = .live → GreetingIs g kem H ∧ ∀ j, H.keys j = []) (hs : H.spread = false ∧ H.lists = false) :
    keygen.KeyGen.new (X := X.ext) c ch g m ⦃ r => bytes r.2.val = sentAt X role H H.l.last ∧
      EarlyAt X role kem C ρ y r.1 H (fun _ _ => afterFirst H.l.task H.l.party) ∧ Waiting' X role r.1 H ⦄ := by
  have fl := first_flies role hch.group.sound h0.1 h0.2.1
  unfold keygen.KeyGen.new
  simp only [committee_clone, form_eq, bind_tc_ok, secret_new, keygen.secret, deal_none]
  refine spec_bind (hch.send_spec fl.1 hz hm) ?_
  rintro ⟨v, _⟩ ⟨q, rfl⟩
  refine spec_bind (keygen_spec X hw L hc) fun tk htk => spec_bind (extra_spec hc.2.2.2.1 0#usize (by simp)) fun a ha =>
    spec_bind (sizes_spec (G := G) (ρ := ρ)) fun sz hz => spec_bind (pair_at ha).1 fun x1 w1 => spec_bind (pair_at ha).2 fun x2 w2 =>
    spec_bind (sizes_spec (G := G) (ρ := ρ)) fun s1 h1 => spec_bind (pair_at h1.kept).1 fun i hi => ?_
  have hi : i.val = 10147 := hi
  step as ⟨i1, e1⟩
  refine spec_bind (sizes_spec (G := G) (ρ := ρ)) fun s2 h2 => spec_bind (pair_at h2.kept).2 fun j hj => ?_
  have hj : j.val = 1301 := hj
  step as ⟨j1, e2⟩
  refine spec_bind (engine_new _ (P := H.l.task.plan) (ht ▸ ⟨hz.signs, hz.masks, ?_, hz.first, hz.products⟩)) fun en hen =>
    spec_bind program_default fun pr hpr => spec_bind (Pₘ := fun _ => True) (by simp [key.Opened.Insts.CoreDefaultDefault.default,
      core.default.DefaultArray.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun op _ => (spec_ok _).2 ⟨q, ⟨⟨hr, L, ht, h0.2.1, h0.2.2.1,
        ht ▸ hp ▸ htk, hc, ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, fun n => absurd h0.1 n, fun _ n => absurd h0.1 n, by rw [h0.2.2.2, h0.1]; rfl,
        fun n => absurd h0.1 n⟩, by rw [h0.1]; exact hch.fields .., .greet h0.1 hen hpr hg, hs.1⟩,
      ⟨hm, fun e => by rw [e] at fl; cases fl.2⟩, fl.1, fun _ => back_of_quiet X hs.2, h0.2.2.1⟩
  show [i1.val, j1.val] = [10147, 1301]
  rw [show i1.val = 10147 by omega, show j1.val = 1301 by omega]
end Refine.Moulin.Key
