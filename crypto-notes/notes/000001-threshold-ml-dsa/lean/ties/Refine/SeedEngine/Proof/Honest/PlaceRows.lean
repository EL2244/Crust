import Refine.SeedEngine.Statement.PlaceRows
import Refine.SeedEngine.Proof.Honest.Replies
import Refine.SeedEngine.Proof.Honest.WholePrepare
import Refine.SeedEngine.Proof.Honest.WholeTake
import Refine.SeedEngine.Proof.Run.SafeReply
/-! # The rows of kept and open places -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Places
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Check
open Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Whole Refine.SeedEngine.Batch.Proof.Replies
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {r : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}

theorem unique (h : OnFields P) {ring : Ring} {n s S d : ℕ} {Y : ℕ → Vec} {v v' : Vec} (lt : ∀ j ∈ members S, j < P.terms.n.val)
    (hd : d < (members S).card) (a : Shares P ring n s S d Y v) (b : Shares P ring n s S d Y v') : v = v' := by
  refine a.1.ext b.1 (fun i _ => ?_) (fun i _ => ?_) fun i _ => ?_
  · have e := fun a ha b hb => apartE h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).1.interp e hd).symm.trans ((b.2.2 i).1.interp e hd)
  · have e := fun a ha b hb => apartF h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).2.1.interp e hd).symm.trans ((b.2.2 i).2.1.interp e hd)
  · have e := fun a ha b hb => apartQ h.terms (lt a ha) (lt b hb)
    exact ((a.2.2 i).2.2.interp e hd).symm.trans ((b.2.2 i).2.2.interp e hd)

/-- A place with a form is kept or open. -/
theorem form_kind (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) {f : Form} (hf : (step P p).form = some f) :
    ((step P p).kind = .Kept ∧ ∃ a o, (step P p).mask = some a ∧ (step P p).out = some o) ∨
      ((step P p).kind = .Open ∧ (step P p).mask = none ∧ (step P p).out = none ∧ (step P p).public.isSome) := by
  have kd := (h.stepsF p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases e : (step P p).kind <;> simp only [e, hf] at kd
  case Kept => obtain ⟨⟨a, o, u, a1, a2, -⟩, -⟩ := kd; exact .inl ⟨rfl, a, o, a1, a2⟩
  case Open => exact .inr ⟨rfl, kd.1⟩
  all_goals simp at kd
theorem senders_sub (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) : members (step P p).senders.val ⊆ members (preparers P) := fun j hj => by
  simp only [members, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, h.sender_prepares hp hj.2⟩
/-- The mask and the wires of a form are shared in the slot of its place. -/
theorem wires (h : OnFields P) (pa : Panels P) (sh : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w) {p : ℕ} (hp : p < P.steps.val.length)
    {f : Form} (hf : (step P p).form = some f) : ∀ w ∈ (step P p).mask.toList.map (·.val) ++ (step P p).form.elim [] formWires,
      Shares P (step P p).ring (step P p).count.val (step P p).slot.val (preparers P) P.terms.f.val (T.points · w) (T.values w) := by
  intro w hw
  rw [hf, Option.elim] at hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -, -, fo, -⟩ := h.stepsF p hp
  have wire : IsWire P w (step P p).ring (step P p).count.val := by
    rcases List.mem_append.1 hw with c | c
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c
      exact (hm a (by simpa using ha)).1
    · exact (fo f hf).1.2.2 w c
  obtain ⟨e, ns⟩ := (pa _ (Safe.step_mem hp) f hf).1 w hw
  have := sh w wire.1 ns
  rwa [Table.Shares, wire.2.1, wire.2.2, e] at this

/-- What all targets read at a place with a form. -/
theorem reads (pa : Panels P) (sh : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w) (S : Sending aes P k r g x x' m) (hr : r ≤ rounds P)
    (cov : ∀ j ∈ allTargets P, T.Covers j (x j).mem) {u c} (co : coordinate P ⟨g, some r, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map reply), c))
    {i : ℕ} (hi : i < (places P r).length) {f : Form} (hf : (step P (places P r)[i]!).form = some f) {j : ℕ} (hj : j ∈ allTargets P) :
    (x' j).openedAt (reply j) i = some (T.shown P (places P r)[i]!, .none) := by
  obtain ⟨reply', c', e, co', -, he, -⟩ := Honest.roundPasses_of padsCancel_holds aes P k r g x x' m u S hr
  have same : reply j = reply' j := List.map_inj_left.1 (Except.ok.inj (Prod.mk.inj (co.symm.trans co')).1) j hj
  have hp : (places P r)[i]! ∈ places P r := by rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem hi
  have lt := (place_facts S hr hp).2
  have kd : (step P (places P r)[i]!).kind = .Kept ∨ (step P (places P r)[i]!).kind = .Open := (form_kind S.plain lt hf).imp (·.1) (·.1)
  have nc : ∀ c, (step P (places P r)[i]!).kind ≠ .Cut c := fun c => by rcases kd with e | e <;> rw [e] <;> nofun
  have nl : ¬ IsLoose (step P (places P r)[i]!) := by rintro ⟨t, ht⟩; rcases kd with e | e <;> rw [e] at ht <;> cases ht
  rw [same, (he i hi).2 j hj fun c => absurd c nl, (he i hi).1 nc]
  congr 2
  split
  · rename_i pk
    refine bundlesOpen_holds aes P k r g x x' m (T.shown P) S hr (fun p hp => ?_) i hi pk
    intro s pk
    have lt := (place_facts S hr hp).2
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 pk
    obtain ⟨-, -, e1, e2, -, e3⟩ := (S.plain.stepsF p lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b eb
    have hw : Weighted (step P p) := e3.elim .inl fun c => .inr (.inl c)
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 e2
    have := masked_shares S hr cov hp hw (d := 2 * P.terms.f.val) (by omega)
      (fun w hw => (wires S.plain pa sh lt ef w hw).subset (senders_sub S.plain lt)) (by rw [ef]; exact fun _ => le_rfl)
    rw [e1] at this
    exact this.congr (fun j _ => masked_congr (fun _ => S.plain.no_star lt) (S.plain.bare lt).1 (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun c => by rw [ef] at c; cases c) rfl
  · have hw : Weighted (step P (places P r)[i]!) := kd.elim .inl fun c => .inr (.inl c)
    obtain ⟨-, d1, d2⟩ := pa _ (Safe.step_mem lt) f hf
    exact termsAdd_holds P x _ (if f.products.val = [] then P.terms.f.val else 2 * P.terms.f.val) S.plain _ lt hw
      (fun j hj => have t := (sender_target S.plain lt hj).1; ⟨(S.state j t).1, S.me t⟩) (by split; exacts [d1, d2 (.inl ‹_›)])
      (masked_shares S hr cov hp hw (by split <;> omega) (fun w hw => (wires S.plain pa sh lt hf w hw).subset (senders_sub S.plain lt))
        (by rw [hf]; exact fun c => by rw [if_neg c]))

/-- The wire and the public vector of a place after a reply from which e is read. -/
theorem after (pl : Placed P) (S : Sending aes P k r g z x' m) (hr : r ≤ rounds P) {j : ℕ} (hj : j ∈ allTargets P) {b : Bytes}
    (all : ∀ i < (places P r).length, (x' j).openedAt b i ≠ none) {i : ℕ} (hi : i < (places P r).length) {e : Vec}
    (op : (x' j).openedAt b i = some (e, .none)) : let s := step P (places P r)[i]!
    (∀ a ∈ s.mask, ∀ o ∈ s.out, ((x' j).afterReply b).points o.val = ((z j).mem.points a.val).add e) ∧
    (s.mask = none → ∀ u ∈ s.public, ((x' j).afterReply b).publics u.val = e) := by
  intro s
  have hP := S.plain
  have h1 := Bundles.round_pos S
  have lt : ∀ n < (places P r).length, (places P r)[n]! < P.steps.val.length := fun n hn => place_lt hP h1 hr hn
  obtain ⟨w, r1, r2⟩ := S.round hj hr
  obtain ⟨s1, s2, -⟩ := S.state j hj
  obtain ⟨-, -, -, parts, -, -, r3⟩ := Party.round_ok (s1 ▸ hP) (by rw [s1]; omega) r1
  have t1 : (x' j).plan = P := by rw [r2, r3]; exact s1
  have t2 : (x' j).done + 1 = r := by rw [r2, r3]; exact s2
  have t3 : ∀ a, a ∉ dropsAt P (r - 1) → (x' j).mem.points a = (z j).mem.points a := fun a ha => by
    rw [r2, r3]; exact if_neg ha
  obtain ⟨l, el, hl⟩ := range_split hi
  rw [Party.afterReply, t1, t2, List.takeWhile_eq_self_iff.2 fun n hn =>
    Option.isSome_iff_ne_none.2 (all n (List.mem_range.1 hn)), el, List.foldl_append, List.foldl_cons, op, Option.getD_some]
  have ne := fun n hn e => places_ne hP h1 hr hi hn (e : i ≠ n)
  refine ⟨fun a ha o ho => ?_, fun nm b hb => ?_⟩
  · have wa : a.val ∈ wiresOf s := by simp [wiresOf, show s.mask = some a from ha]
    have wo : o.val ∈ wiresOf s := by simp [wiresOf, show s.out = some o from ho]
    rw [fold_skip (·.points o.val) _ l fun n hn _ => shows_points S.plain (apart_steps pl.apart.1 (lt i hi) (lt n (hl n hn).2)
        (ne n (hl n hn).2 (hl n hn).1.ne) wo) _ _, shows_out ha ho (S.plain.also _),
      fold_skip (·.points a.val) _ _ fun n hn _ => shows_points S.plain (apart_steps pl.apart.1 (lt i hi) (lt n ((List.mem_range.1 hn).trans hi))
        (ne n ((List.mem_range.1 hn).trans hi) (List.mem_range.1 hn).ne') wa) _ _, t3]
    intro d
    have d1 : lastRead P a.val = r - 1 := by simpa using (List.mem_filter.1 d).2
    have d2 := Safe.read_mask (Safe.step_mem (lt i hi)) ha
    have d3 := hP.lengths.2.2.2.2.2.1
    have d5 : 4294967295 ≤ Usize.max := by scalar_tac
    rw [cap_eq] at d3
    omega
  · have wb : b.val ∈ shownOf s := by simp [shownOf, show s.public = some b from hb]
    rw [fold_skip (·.publics b.val) _ l fun n hn _ => shows_publics (apart_steps pl.apart.2 (lt i hi) (lt n (hl n hn).2)
        (ne n (hl n hn).2 (hl n hn).1.ne) wb) _ _]
    have hb : (step P (places P r)[i]!).public = some b := hb
    have nm : (step P (places P r)[i]!).mask = none := nm
    unfold Party.shows
    simp only [hb, nm, Option.isSome_none, Bool.false_eq_true, false_and, and_false, if_false, reduceCtorEq, put, Option.elim,
      Function.update_self]

/-- The table holds the value of the form of a place. -/
def Holds (T : Table) (s : Step) : Prop := ∀ f ∈ s.form, (∀ o ∈ s.out, T.values o.val = evaluate T.values s.ring s.count.val f) ∧
  (s.out = none → ∀ u ∈ s.public, T.publics u.val = evaluate T.values s.ring s.count.val f)

theorem form_fills (h : OnFields P) (pa : Panels P) (sh : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w) {p : ℕ}
    (hp : p < P.steps.val.length) {f : Form} (hf : (step P p).form = some f) :
    (evaluate T.values (step P p).ring (step P p).count.val f).Fills (deg P) 1 (step P p).ring (step P p).count.val :=
  (evaluate_shares h.degree (h.step_ring hp) f (h.no_star hp hf) (d := 2 * P.terms.f.val) (by omega) (fun _ => le_rfl)
    fun w hw => wires h pa sh hp hf w (List.mem_append_right _ (by rw [hf]; exact hw))).1

theorem round_holds (pl : Placed P) (pa : Panels P) (sh : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w)
    (S : Sending aes P k r g z x' m) (hr : r ≤ rounds P) (cov : ∀ j ∈ allTargets P, T.Covers j (z j).mem) {u c}
    (co : coordinate P ⟨g, some r, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map reply), c))
    (took : ∀ j ∈ allTargets P, (x' j).take aes (k j) (reply j) = .ok (.ok (), y j) ∧ T.Covers j (y j).mem)
    {p : ℕ} (hp : p ∈ places P r) : Holds T (step P p) := by
  intro f hf
  have h := S.plain
  have lt := (place_facts S hr hp).2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [← getElem!_pos (places P r) i hi] at *
  have aft : ∀ j ∈ allTargets P, let s := step P (places P r)[i]!
      (∀ a ∈ s.mask, ∀ o ∈ s.out, (y j).mem.points o.val = ((z j).mem.points a.val).add (T.shown P (places P r)[i]!)) ∧
      (s.mask = none → ∀ u ∈ s.public, (y j).mem.publics u.val = T.shown P (places P r)[i]!) := fun j hj => by
    obtain ⟨w, r1, r2⟩ := S.round hj hr
    obtain ⟨s1, s2, -⟩ := S.state j hj
    obtain ⟨-, -, -, parts, -, -, r3⟩ := Party.round_ok (s1 ▸ h) (by rw [s1]; omega) r1
    have t1 : (x' j).plan = P := by rw [r2, r3]; exact s1
    obtain ⟨all, link, cs, n, -, -, e⟩ := took_facts (t1 ▸ h.unguarded) (by rw [r2]) (took j hj).1
    have t2 : (x' j).done + 1 = r := by rw [r2, r3]; exact s2
    rw [t1, t2] at all
    rw [e]
    exact after pl S hr hj all hi (reads pa sh S hr cov co hi hf hj)
  have fv := form_fills h pa sh lt hf
  have d1 := (pa _ (Safe.step_mem lt) f hf).2.1
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) d1)
  rcases form_kind h lt hf with ⟨kd, a, o, ea, eo⟩ | ⟨kd, ea, eo, -⟩
  · have sv : T.shown P (places P r)[i]! = (evaluate T.values (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val f).sub (T.values a.val) := by
      simp only [Table.shown, kd, masked, show (step P (places P r)[i]!).form = some f from hf, ea, Option.elim, h.pointsAt lt]
    refine ⟨fun o' ho => ?_, fun c => by rw [eo] at c; cases c⟩
    obtain rfl : o = o' := Option.some.inj (eo.symm.trans ho)
    have sa := (wires h pa sh lt hf a.val (List.mem_append_left _ (by rw [ea]; exact List.mem_singleton.2 rfl))).subset (senders_sub h lt)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ho', -⟩ := h.stepsF _ lt
    have wo := ho' o eo
    have shown : (node P o.val).op = .Shown := (Safe.out_facts (h.steps _ lt) eo).2.2.1
    have so := sh o.val wo.1 fun c => by have := (pl.sums _ wo.1).2.2.1 c; rw [shown] at this; cases this
    rw [Table.Shares, wo.2.1, wo.2.2, (pl.masks _ (Safe.step_mem lt) a ea).1 o eo,
      ((pa _ (Safe.step_mem lt) f hf).1 a.val (List.mem_append_left _ (by rw [ea]; exact List.mem_singleton.2 rfl))).1] at so
    have fs := fv.sub h.degree (.inl rfl) sa.1
    refine unique h (fun j hj => sender_lt h lt hj) d1 (so.subset (senders_sub h lt))
      ((sa.add h.degree (.const h.degree fs ..)).congr (fun j hj => ?_) (add_sub_self h.degree sa.1 fv))
    obtain ⟨t, s⟩ := sender_target h lt hj
    obtain ⟨-, o2, o3⟩ := owed S hr t hp s
    have th : ((z j).mem.points a.val).There := by
      unfold Party.Owed at o2
      rw [(S.state j t).1] at o2
      cases e : (step P (places P r)[i]!).packed with
      | some b => exact o2.1 (by simp only [e, Option.isSome_some]) a ea
      | none =>
        have := o2.2 (o3 e)
        simp only [kd] at this
        exact this.1 a ea
    have e := (aft j t).1 a ea o eo
    rw [(cov j t).points _ th, sv] at e
    exact e.symm.trans ((took j t).2.points _ (by rw [e]; exact ((sa.2.1 j hj).add h.degree (.inr rfl) (fs.up h.degree)).there))
  · have sv : T.shown P (places P r)[i]! = evaluate T.values (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val f := by
      simp only [Table.shown, kd, masked, show (step P (places P r)[i]!).form = some f from hf, ea, Option.elim, h.pointsAt lt]
    refine ⟨fun o ho => (by rw [eo] at ho; cases ho), fun _ u hu => ?_⟩
    have t := (sender_target h lt hj0).1
    have e := (aft j0 t).2 ea u hu
    rw [sv] at e
    exact ((took j0 t).2.publics _ (by rw [e]; exact fv.there)).symm.trans e

theorem join_done {key s q held a b n} (e1 : start key s q held P = .ok (a, n)) (e2 : a.take aes key a.kept = .ok (.ok (), b)) : b.done = 0 := by
  have st : a.done = 0 ∧ a.stage = .Joined := by
    unfold start at e1
    split at e1
    · rw [← (Prod.mk.inj (Except.ok.inj e1)).1]; exact ⟨rfl, rfl⟩
    · cases e1
  obtain ⟨d, e3, e4⟩ := halts_map.1 e2
  obtain ⟨e5, e6⟩ := Prod.mk.inj (Party.ends_ok e4)
  rw [← e6]
  split at e3
  · unfold Party.joined at e3
    split at e3
    · rw [← halts_pure.1 e3] at e5; cases e5
    split at e3
    · rw [← halts_pure.1 e3] at e5; cases e5
    dsimp only at e3
    split at e3
    · rw [← halts_pure.1 (need_bind.1 e3).2]; exact st.1
    · rw [← halts_pure.1 e3]; exact st.1
  · rw [if_neg (by rw [st.2]; simp)] at e3
    rw [← halts_pure.1 e3] at e5; cases e5
theorem prepare_done {a b : Party} (e : a.prepare = .ok (.ok (), b)) : b.done = a.done := by
  obtain ⟨u, w, s, e1, -, rfl⟩ := prepare_parts e
  rw [← s.1.done]
  split at e1
  · unfold Party.weighRows at e1
    split at e1
    · rw [← halts_pure.1 e1]
    · obtain ⟨_, -, e2⟩ := draws_bind.1 (need_bind.1 e1).2
      rw [← halts_pure.1 e2]
  · rw [← halts_pure.1 e1]

theorem going_holds (h : OnFields P) (pl : Placed P) (pa : Panels P) (sh : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w) {c}
    (go : Going aes P k T x c) : ∃ d, c.next = some (d + 1) ∧ (∀ j ∈ allTargets P, (x j).done = d) ∧
      ∀ p < P.steps.val.length, (step P p).round.val ≤ d → Holds T (step P p) := by
  have upd {x : ℕ → Party} {d j : ℕ} {a : Party} (e : a.done = (x j).done) (hx : ∀ l ∈ allTargets P, (x l).done = d) :
      ∀ l ∈ allTargets P, (Function.update x j a l).done = d := fun l hl => by
    by_cases c : l = j
    · subst c; rw [Function.update_self, e, hx l hl]
    · rw [Function.update_of_ne c, hx l hl]
  induction go with
  | join s q held x m y u e _ =>
    exact ⟨0, rfl, fun j hj => join_done (e j hj).1 (e j hj).2, fun p hp c => by have := (h.stepsF p hp).2.2.2.1; omega⟩
  | gift x c j y _ e ih => exact ih.imp fun d i => ⟨i.1, upd (by cases e <;> rfl) i.2.1, i.2.2⟩
  | settle x c j _ e ih =>
    refine ih.imp fun d i => ⟨i.1, upd ?_ i.2.1, i.2.2⟩
    unfold Party.settle at e ⊢
    split
    · rfl
    · rename_i n; rw [if_neg n] at e; cases e
  | round x c z x' y m reply c' r _ e S hr ec took ih =>
    obtain ⟨d, i1, i2, i3⟩ := ih
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h.preparers_card)
    obtain rfl : r = d + 1 := by rw [← (S.state j (target_of hj)).2.1, prepare_done (e j (target_of hj)).1, i2 j (target_of hj)]
    obtain ⟨g, nx, u⟩ := c
    obtain rfl : nx = some (d + 1) := i1
    obtain ⟨reply', c'', -, co, nx, -, tk⟩ := Honest.roundPasses_of padsCancel_holds aes P k _ g z x' m u S hr
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (ec.symm.trans co)
    refine ⟨d + 1, nx, fun j hj => ?_, fun p hp c => ?_⟩
    · exact (tk j hj _ (List.map_inj_left.1 (Except.ok.inj e1) j hj ▸ (took j hj).1)).2.1
    · rcases Nat.lt_or_eq_of_le c with c | c
      · exact i3 p hp (by omega)
      · exact round_holds pl pa sh S hr (fun j hj => (e j hj).2) ec took ((h.mem_places (by omega) hr).2 ⟨hp, c⟩)

/-- The lanes of a form. -/
theorem lanes {n c : ℕ} (hm : Degree n) {ring : Ring} (hr : PlainRing ring) {v : ℕ → Vec} {f : Form} (hs : f.star = none)
    (h : ∀ w ∈ formWires f, (v w).Fills n 1 ring c) (i : ℕ) : let e := evaluate v ring c f
    e.ks.getD i 0 = (f.products.val.map fun p => (v p.1.val).ks.getD i 0 * (v p.2.val).ks.getD i 0).sum + f.linear.elim 0 (fun a => (v a.val).ks.getD i 0) ∧
    e.fs.getD i 0 = (f.products.val.map fun p => (v p.1.val).fs.getD i 0 * (v p.2.val).fs.getD i 0).sum + f.linear.elim 0 (fun a => (v a.val).fs.getD i 0) ∧
    e.qs.getD i 0 = (f.products.val.map fun p => (v p.1.val).qs.getD i 0 * (v p.2.val).qs.getD i 0).sum + f.linear.elim 0 fun a => (v a.val).qs.getD i 0 := by
  have both : ∀ p ∈ f.products.val, (v p.1.val).Fills n 1 ring c ∧ (v p.2.val).Fills n 1 ring c := fun p hp =>
    ⟨h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)), h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩
  have st : (f.linear.elim (.zero ring c) fun a => v a.val).Fills n 1 ring c := by
    cases e : f.linear with
    | none => exact .zero _ _ hr c
    | some a => exact h _ (by simp [formWires, e])
  obtain ⟨e1, e2, e3⟩ := (Vec.Fills.foldl hm (.inl rfl) f.products.val (g := fun p => (v p.1.val).mul (v p.2.val))
    (fun p hp => (both p hp).1.mul hm (.inl rfl) (both p hp).2) st).2 i
  rw [Terms.evaluate_plain hs]
  intro e
  refine ⟨(e1.trans (add_comm ..)).trans (congrArg₂ _ ?_ ?_), (e2.trans (add_comm ..)).trans (congrArg₂ _ ?_ ?_),
    (e3.trans (add_comm ..)).trans (congrArg₂ _ ?_ ?_)⟩
  · exact congrArg _ (List.map_congr_left fun p hp => ((both p hp).1.mul_at (both p hp).2 i).1)
  · cases f.linear; exacts [(Vec.zero_at ..).1, rfl]
  · exact congrArg _ (List.map_congr_left fun p hp => ((both p hp).1.mul_at (both p hp).2 i).2.1)
  · cases f.linear; exacts [(Vec.zero_at ..).2.1, rfl]
  · exact congrArg _ (List.map_congr_left fun p hp => ((both p hp).1.mul_at (both p hp).2 i).2.2)
  · cases f.linear; exacts [(Vec.zero_at ..).2.2, rfl]

theorem row_zero {R : Type} [CommRing R] (C : Checks R) {L : Line} {v : Mem} {e : Vec} (i : ℕ) (hs : L.form.star = none)
    (he : entry C L e i = (L.form.products.val.map fun p => entry C L (v.points p.1.val) i * entry C L (v.points p.2.val) i).sum +
      L.form.linear.elim 0 fun a => entry C L (v.points a.val) i)
    (h : (∃ o, L.wire = some o ∧ L.public = none ∧ v.points o.val = e) ∨ ∃ u, L.wire = none ∧ L.public = some u ∧ v.publics u.val = e) :
    row C v L i = 0 := by
  rcases h with ⟨o, h1, h2, h3⟩ | ⟨o, h1, h2, h3⟩ <;> simp only [row, plain, h1, h2, h3, he, hs, Option.elim] <;> ring

theorem _root_.Refine.SeedEngine.Batch.Proof.placeRows_holds : PlaceRows := by
  intro aes P k T x c r h pl pa sh go nx s hs hr
  obtain ⟨p, hp, rfl⟩ := Safe.exists_step hs
  obtain ⟨d, e1, -, e2⟩ := going_holds h pl pa sh go
  have ho := e2 p hp (by rw [nx] at e1; have := Option.some.inj e1; omega)
  refine ⟨ho, fun L ⟨r1, r2, r3, r4⟩ i => ?_⟩
  obtain ⟨o1, o2⟩ := ho _ r1
  have side : (∃ o, L.wire = some o ∧ L.public = none ∧ T.mem.points o.val = evaluate T.values (step P p).ring (step P p).count.val L.form) ∨
      ∃ u, L.wire = none ∧ L.public = some u ∧ T.mem.publics u.val = evaluate T.values (step P p).ring (step P p).count.val L.form := by
    rcases form_kind h hp r1 with ⟨-, a, o, -, eo⟩ | ⟨-, -, eo, eu⟩
    · exact .inl ⟨o, r3.trans eo, by rw [r4, if_neg (by rw [eo]; nofun)], o1 o eo⟩
    · obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 eu
      exact .inr ⟨u, r3.trans eo, by rw [r4, if_pos eo, eu], o2 eo u eu⟩
  obtain ⟨l1, l2, l3⟩ := lanes h.degree (h.step_ring hp) (v := T.values) (f := L.form) (h.no_star hp r1)
    (fun w hw => (wires h pa sh hp r1 w (List.mem_append_right _ (by rw [r1]; exact hw))).1) i
  refine ⟨row_zero _ i (h.no_star hp r1) ?_ side, row_zero _ i (h.no_star hp r1) ?_ side⟩
  · have q (v : Vec) : entry checkK L v i = v.ks.getD i 0 := by unfold entry; split <;> rfl
    simpa only [q, Table.mem] using l1
  · have q (v : Vec) : (v.qs.map inF).getD i 0 = toF (v.qs.getD i 0) := by
      rw [← toF.map_zero]; exact List.getD_map ..
    by_cases c : L.ring = .Residue
    · simp only [entry, checkF, c, if_true, Table.mem, q, l3, map_add, map_list_sum, List.map_map, Function.comp_def, map_mul]
      congr 1
      cases L.form.linear; exacts [map_zero _, rfl]
    · simpa only [entry, checkF, c, if_false, Table.mem] using l2

end Refine.SeedEngine.Batch.Proof.Places
